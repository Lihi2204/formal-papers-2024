module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Poe, Enrique Mallada, Rene Vidal,
   "Invertibility of Discrete-Time Linear Systems with Sparse Inputs", arXiv:2403.20294,
   https://arxiv.org/abs/2403.20294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Real.Cardinality

/-!
# Finite Subspace Arrangements and Dimensional Order

This module develops the theory of finite subspace arrangements over `ℝ`, their minimal cover size,
dimension vectors, colexicographic dimensional order, strict monotonicity under proper inclusion,
descending-chain stabilization, algebraic closure properties, and uncountable-field ascending-chain
stabilization.

## Main declarations

* `Papers.arxiv_2403_20294.exists_le_of_subset_iUnion_finite`: finite subspace avoidance for a
  real submodule covered by finitely many submodules.
* `Papers.arxiv_2403_20294.exists_le_of_subset_biUnion_finset`: `Finset`-indexed finite subspace
  avoidance over `ℝ`.
* `Papers.arxiv_2403_20294.exists_le_of_subset_iUnion_countable`: countable subspace avoidance
  for a finite-dimensional real submodule covered by countably many submodules.
* `Papers.arxiv_2403_20294.exists_le_of_subset_iUnion_nat`: `ℕ`-indexed countable subspace
  avoidance for a finite-dimensional real submodule.
* `Papers.arxiv_2403_20294.IsFiniteSubmoduleUnion`: predicate asserting that a subset of a real
  module is a finite union of linear subspaces.
* `Papers.arxiv_2403_20294.IsFiniteSubspaceArrangement`: predicate asserting that a subset of
  `Fin n → ℝ` is a finite subspace arrangement.
* `Papers.arxiv_2403_20294.arrangementSize`: minimal number of subspaces `c(A)` whose union is
  the finite subspace arrangement `A`.
* `Papers.arxiv_2403_20294.minimal_cover_unique_perm`: uniqueness of minimal subspace covers up
  to permutation of indices.
* `Papers.arxiv_2403_20294.arrangementSize_eq_of_irredundant_cover`: characterization of
  `arrangementSize` as the cardinality of any pairwise-incomparable subspace cover.
* `Papers.arxiv_2403_20294.dimCount`, `Papers.arxiv_2403_20294.dimVector`: number of minimal
  constituent subspaces of dimension `k`, and the dimension vector `d(A) ∈ ℕ^n`.
* `Papers.arxiv_2403_20294.DimOrderLt`, `Papers.arxiv_2403_20294.DimOrderLe`: colexicographic
  strict and weak dimensional order on `Fin n → ℕ`, with `wellFounded_dimOrderLt`.
* `Papers.arxiv_2403_20294.ArrangementLt`, `Papers.arxiv_2403_20294.ArrangementLe`: dimensional
  order on finite subspace arrangements in `Fin n → ℝ`.
* `Papers.arxiv_2403_20294.arrangementLt_of_ssubset`: strict monotonicity `A ⊂ B → d(A) ≺ d(B)`
  for nonempty finite subspace arrangements.
* `Papers.arxiv_2403_20294.exists_eq_succ_of_antitone_arrangement`: stabilization of antitone
  chains of nonempty finite subspace arrangements.
* `Papers.arxiv_2403_20294.isFiniteSubspaceArrangement_iUnion_nat_iff`: characterization of when
  the union of a monotone `ℕ`-indexed sequence of finite subspace arrangements is again a finite
  subspace arrangement.

## Source correspondence

* Section II.C, Definition of finite subspace arrangement and
  size `c(A)` (`IsFiniteSubspaceArrangement`, `arrangementSize`).
* Section II.C, Definition of dimension vector `d(A)` (`dimCount`, `dimVector`,
  `dimVector_subspace`, `eq_zero_singleton_of_dimVector_eq_zero`).
* Section II.C, Definition of dimensional order `≼` and `≺` (`DimOrderLe`, `DimOrderLt`,
  `ArrangementLe`, `ArrangementLt`, `dimOrderLe_iff_le_at_max_ne`, `dimOrderLt_iff_lt_at_max_ne`).
* Section II.C, closure of finite subspace arrangements under products, unions, intersections,
  Minkowski sums, linear images, and linear preimages (`IsFiniteSubmoduleUnion`,
  `IsFiniteSubspaceArrangement`).
* Section III.A, strict inclusion monotonicity `A ⊂ B → d(A) ≺ d(B)` and
  antitone chain stabilization (`arrangementLt_of_ssubset`,
  `exists_eq_succ_of_antitone_arrangement`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2403_20294

/-! ### Subspace avoidance over `ℝ` -/

section SubspaceAvoidance

/-- Finite subspace avoidance over `ℝ`: if a real submodule `W` is contained in the union of a
finite family of submodules `U i`, then `W` is contained in `U i` for some index `i`. -/
theorem exists_le_of_subset_iUnion_finite {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    {W : Submodule ℝ E} {U : ι → Submodule ℝ E} (hW : (W : Set E) ⊆ ⋃ i, (U i : Set E)) :
    ∃ i, W ≤ U i := by
  by_contra! hnot
  let p : ι → Submodule ℝ W := fun i ↦ (U i).comap W.subtype
  have hp : ∀ i, p i ≠ ⊤ := fun i htop ↦ hnot i fun x hx ↦ by
    have hxtop : (⟨x, hx⟩ : W) ∈ p i := htop ▸ Submodule.mem_top
    simpa [p] using hxtop
  obtain ⟨x, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top p hp
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hW x.2)
  exact hx i (by simpa [p] using hi)

/-- `Finset`-indexed finite subspace avoidance over `ℝ`: if a real submodule `W` is contained in
`⋃ i ∈ s, U i`, then `W ≤ U i` for some `i ∈ s`. -/
theorem exists_le_of_subset_biUnion_finset {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    {s : Finset ι} {W : Submodule ℝ E} {U : ι → Submodule ℝ E}
    (hW : (W : Set E) ⊆ ⋃ i ∈ s, (U i : Set E)) : ∃ i ∈ s, W ≤ U i := by
  have hW' : (W : Set E) ⊆ ⋃ j : ↥s, (U j.1 : Set E) := fun x hx ↦ by
    obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp (hW hx)
    exact Set.mem_iUnion.mpr ⟨⟨i, his⟩, hxi⟩
  obtain ⟨⟨i, his⟩, hle⟩ := exists_le_of_subset_iUnion_finite hW'
  exact ⟨i, his, hle⟩

private theorem exists_le_of_subset_iUnion_countable_aux {E ι : Type*} [AddCommGroup E]
    [Module ℝ E] [Countable ι] {U : ι → Submodule ℝ E} :
    ∀ (d : ℕ) (W : Submodule ℝ E) [Module.Finite ℝ W],
      Module.finrank ℝ W = d → (W : Set E) ⊆ ⋃ i, (U i : Set E) → ∃ i, W ≤ U i := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro W hWfin hd hW
    rcases d with _ | _ | m
    · have hbot : W = ⊥ := Submodule.finrank_eq_zero.mp hd
      obtain ⟨i, _⟩ := Set.mem_iUnion.mp (hW W.zero_mem)
      exact ⟨i, hbot ▸ bot_le⟩
    · let b : Module.Basis (Fin 1) ℝ W := Module.finBasisOfFinrankEq ℝ W hd
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hW (b 0).2)
      refine ⟨i, fun x hx ↦ ?_⟩
      have hrepr : (⟨x, hx⟩ : W) = b.repr ⟨x, hx⟩ 0 • b 0 := by
        simpa [Fin.sum_univ_one] using (b.sum_repr ⟨x, hx⟩).symm
      have hreprE : x = b.repr ⟨x, hx⟩ 0 • (b 0 : E) := congr_arg Subtype.val hrepr
      rw [hreprE]
      exact (U i).smul_mem _ hi
    · let b : Module.Basis (Fin (m + 2)) ℝ W := Module.finBasisOfFinrankEq ℝ W hd
      let f : ℝ → Fin (m + 1) → E := fun t ↦
        Fin.cases ((b 0 : E) + t • (b (Fin.last (m + 1)) : E))
          (fun j : Fin m ↦ (b j.succ.castSucc : E))
      let H : ℝ → Submodule ℝ E := fun t ↦ Submodule.span ℝ (Set.range (f t))
      have hHW : ∀ t : ℝ, H t ≤ W := fun t ↦ Submodule.span_le.mpr <| by
        rintro _ ⟨k, rfl⟩
        exact Fin.cases (W.add_mem (b 0).2 (W.smul_mem t (b (Fin.last (m + 1))).2))
          (fun j ↦ (b j.succ.castSucc).2) k
      have hHcov : ∀ t : ℝ, ∃ i, H t ≤ U i := fun t ↦ by
        have hfinHt : Module.Finite ℝ (H t) :=
          Module.Finite.span_of_finite ℝ (Set.finite_range (f t))
        have hle : Module.finrank ℝ (H t) ≤ Fintype.card (Fin (m + 1)) :=
          finrank_range_le_card (f t)
        have hcard : Fintype.card (Fin (m + 1)) = m + 1 := Fintype.card_fin (m + 1)
        exact ih (Module.finrank ℝ (H t)) (by omega) (H t) rfl
          ((SetLike.coe_subset_coe.mpr (hHW t)).trans hW)
      choose κ hκ using hHcov
      have hnotinj : ¬ Function.Injective κ := fun hinj ↦ by
        have hcnt : Countable ℝ := Function.Injective.countable hinj
        exact Cardinal.not_countable_real Set.countable_univ
      rw [Function.not_injective_iff] at hnotinj
      obtain ⟨t₁, t₂, hκeq, htne⟩ := hnotinj
      have h₁ : H t₁ ≤ U (κ t₁) := hκ t₁
      have h₂ : H t₂ ≤ U (κ t₁) := hκeq.symm ▸ hκ t₂
      have hv₁ : (b 0 : E) + t₁ • (b (Fin.last (m + 1)) : E) ∈ U (κ t₁) :=
        h₁ (Submodule.subset_span ⟨0, rfl⟩)
      have hv₂ : (b 0 : E) + t₂ • (b (Fin.last (m + 1)) : E) ∈ U (κ t₁) :=
        h₂ (Submodule.subset_span ⟨0, rfl⟩)
      have hdiff : (t₁ - t₂) • (b (Fin.last (m + 1)) : E) ∈ U (κ t₁) := by
        convert (U (κ t₁)).sub_mem hv₁ hv₂ using 1; module
      have hlast : (b (Fin.last (m + 1)) : E) ∈ U (κ t₁) := by
        simpa [inv_smul_smul₀ (sub_ne_zero.mpr htne)] using
          (U (κ t₁)).smul_mem (t₁ - t₂)⁻¹ hdiff
      have hzero : (b 0 : E) ∈ U (κ t₁) := by
        simpa using (U (κ t₁)).sub_mem hv₁ ((U (κ t₁)).smul_mem t₁ hlast)
      have hbasis : ∀ r : Fin (m + 2), (b r : E) ∈ U (κ t₁) := fun r ↦
        Fin.lastCases hlast (fun k ↦ Fin.cases (by simpa using hzero)
          (fun j ↦ h₁ (Submodule.subset_span ⟨j.succ, rfl⟩)) k) r
      refine ⟨κ t₁, fun x hx ↦ ?_⟩
      have hreprE : x = ∑ r : Fin (m + 2), b.repr ⟨x, hx⟩ r • (b r : E) :=
        (congr_arg W.subtype (b.sum_repr ⟨x, hx⟩).symm).trans (map_sum W.subtype _ _)
      rw [hreprE]
      exact (U (κ t₁)).sum_mem fun r _ ↦ (U (κ t₁)).smul_mem _ (hbasis r)

/-- Countable subspace avoidance for finite-dimensional subspaces over `ℝ`: if `W` is a
finite-dimensional real submodule covered by a countable family of submodules `U i`, then `W ≤ U i`
for some index `i`. -/
theorem exists_le_of_subset_iUnion_countable {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Countable ι] {W : Submodule ℝ E} [Module.Finite ℝ W] {U : ι → Submodule ℝ E}
    (hW : (W : Set E) ⊆ ⋃ i, (U i : Set E)) : ∃ i, W ≤ U i :=
  exists_le_of_subset_iUnion_countable_aux (Module.finrank ℝ W) W rfl hW

/-- `ℕ`-indexed countable subspace avoidance for finite-dimensional subspaces over `ℝ`: if a
finite-dimensional submodule `W` satisfies `W ⊆ ⋃ k : ℕ, U k`, then `W ≤ U k` for some `k : ℕ`. -/
theorem exists_le_of_subset_iUnion_nat {E : Type*} [AddCommGroup E] [Module ℝ E]
    {W : Submodule ℝ E} [Module.Finite ℝ W] {U : ℕ → Submodule ℝ E}
    (hW : (W : Set E) ⊆ ⋃ k : ℕ, (U k : Set E)) : ∃ k : ℕ, W ≤ U k :=
  exists_le_of_subset_iUnion_countable hW

end SubspaceAvoidance

/-! ### Finite submodule unions in general real vector spaces -/

section SubmoduleUnion

/-- A subset `A` of a real vector space `E` is a finite submodule union if `A` can be written as
`⋃ i : Fin c, U i` for some `c : ℕ` and submodules `U : Fin c → Submodule ℝ E`. -/
def IsFiniteSubmoduleUnion {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) : Prop :=
  ∃ (c : ℕ) (U : Fin c → Submodule ℝ E), A = ⋃ i : Fin c, (U i : Set E)

theorem isFiniteSubmoduleUnion_def {E : Type*} [AddCommGroup E] [Module ℝ E] (A : Set E) :
    IsFiniteSubmoduleUnion A =
      ∃ (c : ℕ) (U : Fin c → Submodule ℝ E), A = ⋃ i : Fin c, (U i : Set E) := rfl

theorem isFiniteSubmoduleUnion_iff {E : Type*} [AddCommGroup E] [Module ℝ E] {A : Set E} :
    IsFiniteSubmoduleUnion A ↔
      ∃ (c : ℕ) (U : Fin c → Submodule ℝ E), A = ⋃ i : Fin c, (U i : Set E) := Iff.rfl

/-- Any union of submodules indexed by a `Finite` type is a finite submodule union. -/
theorem isFiniteSubmoduleUnion_iUnion_submodules {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    [Finite ι] (U : ι → Submodule ℝ E) : IsFiniteSubmoduleUnion (⋃ i, (U i : Set E)) := by
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  refine ⟨c, fun j ↦ U (e.symm j), ?_⟩
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨e i, by simpa using hi⟩, fun ⟨j, hj⟩ ↦ ⟨e.symm j, hj⟩⟩

/-- Any `Finset`-indexed union of submodules is a finite submodule union. -/
theorem isFiniteSubmoduleUnion_biUnion_submodules {E ι : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset ι) (U : ι → Submodule ℝ E) :
    IsFiniteSubmoduleUnion (⋃ i ∈ s, (U i : Set E)) := by
  have heq : (⋃ i ∈ s, (U i : Set E)) = ⋃ j : ↥s, (U j.1 : Set E) := by ext x; simp
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules fun j : ↥s ↦ U j.1

@[simp]
theorem isFiniteSubmoduleUnion_empty {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsFiniteSubmoduleUnion (∅ : Set E) :=
  ⟨0, Fin.elim0, by simp⟩

@[simp]
theorem isFiniteSubmoduleUnion_submodule {E : Type*} [AddCommGroup E] [Module ℝ E]
    (X : Submodule ℝ E) : IsFiniteSubmoduleUnion (X : Set E) :=
  ⟨1, fun _ ↦ X, by ext x; simp⟩

@[simp]
theorem isFiniteSubmoduleUnion_singleton_zero {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsFiniteSubmoduleUnion ({0} : Set E) := by
  simpa using isFiniteSubmoduleUnion_submodule (⊥ : Submodule ℝ E)

@[simp]
theorem isFiniteSubmoduleUnion_univ {E : Type*} [AddCommGroup E] [Module ℝ E] :
    IsFiniteSubmoduleUnion (Set.univ : Set E) := by
  simpa using isFiniteSubmoduleUnion_submodule (⊤ : Submodule ℝ E)

/-- Finite submodule unions are closed under binary set union. -/
theorem IsFiniteSubmoduleUnion.union {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E}
    (hA : IsFiniteSubmoduleUnion A) (hB : IsFiniteSubmoduleUnion B) :
    IsFiniteSubmoduleUnion (A ∪ B) := by
  obtain ⟨cA, U, rfl⟩ := hA
  obtain ⟨cB, W, rfl⟩ := hB
  have heq : (⋃ i : Fin cA, (U i : Set E)) ∪ (⋃ j : Fin cB, (W j : Set E)) =
      ⋃ s : Fin cA ⊕ Fin cB, ((Sum.elim U W s : Submodule ℝ E) : Set E) := by
    ext x; simp [Sum.exists]
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules (Sum.elim U W)

/-- Finite submodule unions are closed under finite indexed unions. -/
theorem IsFiniteSubmoduleUnion.iUnion {E ι : Type*} [AddCommGroup E] [Module ℝ E] [Finite ι]
    {A : ι → Set E} (hA : ∀ i, IsFiniteSubmoduleUnion (A i)) :
    IsFiniteSubmoduleUnion (⋃ i, A i) := by
  choose c U hU using hA
  have heq : (⋃ i, A i) = ⋃ p : Σ i : ι, Fin (c i), (U p.1 p.2 : Set E) := by
    ext x; simp [hU, Sigma.exists]
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules fun p : Σ i : ι, Fin (c i) ↦ U p.1 p.2

/-- Finite submodule unions are closed under `Finset`-indexed unions. -/
theorem IsFiniteSubmoduleUnion.biUnion {E ι : Type*} [AddCommGroup E] [Module ℝ E] {s : Finset ι}
    {A : ι → Set E} (hA : ∀ i ∈ s, IsFiniteSubmoduleUnion (A i)) :
    IsFiniteSubmoduleUnion (⋃ i ∈ s, A i) := by
  have heq : (⋃ i ∈ s, A i) = ⋃ j : ↥s, A j.1 := by ext x; simp
  rw [heq]
  exact IsFiniteSubmoduleUnion.iUnion fun j : ↥s ↦ hA j.1 j.2

/-- Finite submodule unions are closed under binary intersection. -/
theorem IsFiniteSubmoduleUnion.inter {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E}
    (hA : IsFiniteSubmoduleUnion A) (hB : IsFiniteSubmoduleUnion B) :
    IsFiniteSubmoduleUnion (A ∩ B) := by
  obtain ⟨cA, U, rfl⟩ := hA
  obtain ⟨cB, W, rfl⟩ := hB
  have heq : (⋃ i : Fin cA, (U i : Set E)) ∩ (⋃ j : Fin cB, (W j : Set E)) =
      ⋃ p : Fin cA × Fin cB, ((U p.1 ⊓ W p.2 : Submodule ℝ E) : Set E) := by
    ext x; simp [Prod.exists]
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules fun p : Fin cA × Fin cB ↦ U p.1 ⊓ W p.2

/-- Finite submodule unions are closed under pointwise set addition. -/
theorem IsFiniteSubmoduleUnion.add {E : Type*} [AddCommGroup E] [Module ℝ E] {A B : Set E}
    (hA : IsFiniteSubmoduleUnion A) (hB : IsFiniteSubmoduleUnion B) :
    IsFiniteSubmoduleUnion (A + B) := by
  obtain ⟨cA, U, rfl⟩ := hA
  obtain ⟨cB, W, rfl⟩ := hB
  have heq : (⋃ i : Fin cA, (U i : Set E)) + (⋃ j : Fin cB, (W j : Set E)) =
      ⋃ p : Fin cA × Fin cB, ((U p.1 ⊔ W p.2 : Submodule ℝ E) : Set E) := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_sup, Prod.exists]
    exact ⟨fun ⟨y, ⟨i, hy⟩, z, ⟨j, hz⟩, h⟩ ↦ ⟨i, j, y, hy, z, hz, h⟩,
      fun ⟨i, j, y, hy, z, hz, h⟩ ↦ ⟨y, ⟨i, hy⟩, z, ⟨j, hz⟩, h⟩⟩
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules fun p : Fin cA × Fin cB ↦ U p.1 ⊔ W p.2

/-- Finite submodule unions are closed under images by linear maps. -/
theorem IsFiniteSubmoduleUnion.image {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {A : Set E} (hA : IsFiniteSubmoduleUnion A) (f : E →ₗ[ℝ] F) :
    IsFiniteSubmoduleUnion (f '' A) := by
  obtain ⟨c, U, rfl⟩ := hA
  exact ⟨c, fun i ↦ (U i).map f, by ext y; simp [Set.image_iUnion]⟩

/-- Finite submodule unions are closed under preimages by linear maps. -/
theorem IsFiniteSubmoduleUnion.preimage {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {B : Set F} (hB : IsFiniteSubmoduleUnion B) (f : E →ₗ[ℝ] F) :
    IsFiniteSubmoduleUnion (f ⁻¹' B) := by
  obtain ⟨c, W, rfl⟩ := hB
  exact ⟨c, fun j ↦ (W j).comap f, by ext x; simp [Set.preimage_iUnion]⟩

/-- Finite submodule unions are closed under binary Cartesian products. -/
theorem IsFiniteSubmoduleUnion.prod {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {A : Set E} {B : Set F}
    (hA : IsFiniteSubmoduleUnion A) (hB : IsFiniteSubmoduleUnion B) :
    IsFiniteSubmoduleUnion (A ×ˢ B) := by
  obtain ⟨cA, U, rfl⟩ := hA
  obtain ⟨cB, W, rfl⟩ := hB
  have heq : (⋃ i : Fin cA, (U i : Set E)) ×ˢ (⋃ j : Fin cB, (W j : Set F)) =
      ⋃ p : Fin cA × Fin cB, (((U p.1).prod (W p.2) : Submodule ℝ (E × F)) : Set (E × F)) := by
    ext ⟨x, y⟩; simp [Prod.exists]
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules fun p : Fin cA × Fin cB ↦ (U p.1).prod (W p.2)

/-- Finite submodule unions are closed under finite indexed Pi products. -/
theorem isFiniteSubmoduleUnion_pi {ι : Type*} [Finite ι] {E : ι → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] {A : ∀ i, Set (E i)}
    (hA : ∀ i, IsFiniteSubmoduleUnion (A i)) :
    IsFiniteSubmoduleUnion (Set.univ.pi A) := by
  choose c U hU using hA
  let P : (∀ i : ι, Fin (c i)) → Submodule ℝ (∀ i, E i) :=
    fun f ↦ Submodule.pi Set.univ fun i ↦ U i (f i)
  have heq : Set.univ.pi A = ⋃ f : ∀ i : ι, Fin (c i), (P f : Set (∀ i, E i)) := by
    ext x
    simp only [Set.mem_univ_pi, hU, Set.mem_iUnion, SetLike.mem_coe, P, Submodule.mem_pi,
      Set.mem_univ, forall_const]
    exact ⟨fun hx ↦ by choose f hf using hx; exact ⟨f, hf⟩, fun ⟨f, hf⟩ i ↦ ⟨f i, hf i⟩⟩
  rw [heq]
  exact isFiniteSubmoduleUnion_iUnion_submodules P

end SubmoduleUnion

/-! ### Finite subspace arrangements in `Fin n → ℝ` and minimal size -/

section SubspaceArrangement

/-- A subset `A ⊆ (Fin n → ℝ)` is a finite subspace arrangement if it is the union of a finite
tuple of real linear subspaces of `Fin n → ℝ`. -/
def IsFiniteSubspaceArrangement {n : ℕ} (A : Set (Fin n → ℝ)) : Prop :=
  ∃ (c : ℕ) (U : Fin c → Submodule ℝ (Fin n → ℝ)), A = ⋃ i : Fin c, (U i : Set (Fin n → ℝ))

theorem isFiniteSubspaceArrangement_def {n : ℕ} (A : Set (Fin n → ℝ)) :
    IsFiniteSubspaceArrangement A =
      ∃ (c : ℕ) (U : Fin c → Submodule ℝ (Fin n → ℝ)),
        A = ⋃ i : Fin c, (U i : Set (Fin n → ℝ)) := rfl

theorem isFiniteSubspaceArrangement_iff {n : ℕ} {A : Set (Fin n → ℝ)} :
    IsFiniteSubspaceArrangement A ↔
      ∃ (c : ℕ) (U : Fin c → Submodule ℝ (Fin n → ℝ)),
        A = ⋃ i : Fin c, (U i : Set (Fin n → ℝ)) := Iff.rfl

/-- On `Fin n → ℝ`, `IsFiniteSubspaceArrangement` coincides with `IsFiniteSubmoduleUnion`. -/
theorem isFiniteSubspaceArrangement_iff_isFiniteSubmoduleUnion {n : ℕ} {A : Set (Fin n → ℝ)} :
    IsFiniteSubspaceArrangement A ↔ IsFiniteSubmoduleUnion A := Iff.rfl

/-- Any union of subspaces of `Fin n → ℝ` indexed by a `Finite` type is a finite subspace
arrangement. -/
theorem isFiniteSubspaceArrangement_iUnion {n : ℕ} {ι : Type*} [Finite ι]
    (U : ι → Submodule ℝ (Fin n → ℝ)) :
    IsFiniteSubspaceArrangement (⋃ i, (U i : Set (Fin n → ℝ))) :=
  isFiniteSubmoduleUnion_iUnion_submodules U

/-- Any `Finset`-indexed union of subspaces of `Fin n → ℝ` is a finite subspace arrangement. -/
theorem isFiniteSubspaceArrangement_biUnion {n : ℕ} {ι : Type*} (s : Finset ι)
    (U : ι → Submodule ℝ (Fin n → ℝ)) :
    IsFiniteSubspaceArrangement (⋃ i ∈ s, (U i : Set (Fin n → ℝ))) :=
  isFiniteSubmoduleUnion_biUnion_submodules s U

@[simp] theorem isFiniteSubspaceArrangement_empty {n : ℕ} :
    IsFiniteSubspaceArrangement (∅ : Set (Fin n → ℝ)) := isFiniteSubmoduleUnion_empty

@[simp] theorem isFiniteSubspaceArrangement_subspace {n : ℕ} (X : Submodule ℝ (Fin n → ℝ)) :
    IsFiniteSubspaceArrangement (X : Set (Fin n → ℝ)) := isFiniteSubmoduleUnion_submodule X

@[simp] theorem isFiniteSubspaceArrangement_singleton_zero {n : ℕ} :
    IsFiniteSubspaceArrangement ({0} : Set (Fin n → ℝ)) := isFiniteSubmoduleUnion_singleton_zero

@[simp] theorem isFiniteSubspaceArrangement_univ {n : ℕ} :
    IsFiniteSubspaceArrangement (Set.univ : Set (Fin n → ℝ)) := isFiniteSubmoduleUnion_univ

/-- Every nonempty finite subspace arrangement in `Fin n → ℝ` contains the zero vector. -/
theorem zero_mem_of_nonempty {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hne : A.Nonempty) : (0 : Fin n → ℝ) ∈ A := by
  obtain ⟨c, U, rfl⟩ := hA
  obtain ⟨x, hx⟩ := hne
  obtain ⟨i, _⟩ := Set.mem_iUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨i, (U i).zero_mem⟩

/-- The size `c(A)` of a finite subspace arrangement `A ⊆ (Fin n → ℝ)` is the smallest natural
number `c` such that `A` is the union of `c` linear subspaces of `Fin n → ℝ`, and `0` if `A` is not
a finite subspace arrangement. -/
noncomputable def arrangementSize {n : ℕ} (A : Set (Fin n → ℝ)) : ℕ := by
  classical exact if h : IsFiniteSubspaceArrangement A then Nat.find h else 0

theorem arrangementSize_of_not_isFiniteSubspaceArrangement {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : ¬ IsFiniteSubspaceArrangement A) : arrangementSize A = 0 := by
  classical simp [arrangementSize, hA]

/-- Every finite subspace arrangement `A` admits a minimal cover by `arrangementSize A` subspaces
of `Fin n → ℝ`. -/
theorem exists_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)} (hA : IsFiniteSubspaceArrangement A) :
    ∃ U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ),
      A = ⋃ i, (U i : Set (Fin n → ℝ)) := by
  classical
  have heq : arrangementSize A = Nat.find hA := by simp [arrangementSize, hA]
  exact heq ▸ Nat.find_spec hA

/-- Any subspace cover of `A` of cardinality `c` has size at least `arrangementSize A`. -/
theorem arrangementSize_le {n c : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin c → Submodule ℝ (Fin n → ℝ)} (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) :
    arrangementSize A ≤ c := by
  classical
  have hA : IsFiniteSubspaceArrangement A := ⟨c, U, hU⟩
  have heq : arrangementSize A = Nat.find hA := by simp [arrangementSize, hA]
  exact heq ▸ Nat.find_min' hA ⟨U, hU⟩

@[simp, grind =] theorem arrangementSize_empty {n : ℕ} :
    arrangementSize (∅ : Set (Fin n → ℝ)) = 0 :=
  Nat.eq_zero_of_le_zero (arrangementSize_le (U := Fin.elim0) (by simp))

/-- A finite subspace arrangement has size `0` if and only if it is empty. -/
theorem arrangementSize_eq_zero_iff {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) : arrangementSize A = 0 ↔ A = ∅ := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ arrangementSize_empty⟩
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  rw [hU]; ext x
  simp only [Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_exists]
  exact fun i ↦ Fin.elim0 (h0 ▸ i)

/-- Every nonempty finite subspace arrangement has strictly positive size. -/
theorem arrangementSize_pos_of_nonempty {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hne : A.Nonempty) : 0 < arrangementSize A :=
  Nat.pos_of_ne_zero fun h0 ↦ hne.ne_empty ((arrangementSize_eq_zero_iff hA).mp h0)

@[simp, grind =] theorem arrangementSize_subspace {n : ℕ} (X : Submodule ℝ (Fin n → ℝ)) :
    arrangementSize (X : Set (Fin n → ℝ)) = 1 := by
  have hle : arrangementSize (X : Set (Fin n → ℝ)) ≤ 1 :=
    arrangementSize_le (U := fun _ : Fin 1 ↦ X) (by ext x; simp)
  have hpos : 0 < arrangementSize (X : Set (Fin n → ℝ)) :=
    arrangementSize_pos_of_nonempty (isFiniteSubspaceArrangement_subspace X) ⟨0, X.zero_mem⟩
  omega

@[simp, grind =] theorem arrangementSize_singleton_zero {n : ℕ} :
    arrangementSize ({0} : Set (Fin n → ℝ)) = 1 := by
  simpa using arrangementSize_subspace (⊥ : Submodule ℝ (Fin n → ℝ))

@[simp, grind =] theorem arrangementSize_univ {n : ℕ} :
    arrangementSize (Set.univ : Set (Fin n → ℝ)) = 1 := by
  simpa using arrangementSize_subspace (⊤ : Submodule ℝ (Fin n → ℝ))

/-- Irredundancy of minimal covers: distinct subspaces in a minimal cover of `A` are incomparable
under inclusion. -/
theorem not_le_of_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) {i j : Fin (arrangementSize A)} (hij : i ≠ j) :
    ¬ U i ≤ U j := by
  intro hle
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'
  let e : Fin (arrangementSize A) ≃ Fin (m + 1) := finCongr hm
  let i' : Fin (m + 1) := e i
  have hij' : e j ≠ i' := fun h ↦ hij (e.injective h.symm)
  obtain ⟨r₀, hr₀⟩ := Fin.exists_succAbove_eq hij'
  let U' : Fin m → Submodule ℝ (Fin n → ℝ) := fun r ↦ U (e.symm (i'.succAbove r))
  have hU' : A = ⋃ r : Fin m, (U' r : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, U']
    refine ⟨fun hxA ↦ ?_, fun ⟨r, hxr⟩ ↦ ?_⟩
    · rw [hU] at hxA
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxA
      by_cases hki : k = i
      · refine ⟨r₀, ?_⟩
        have hidx : e.symm (i'.succAbove r₀) = j := hr₀.symm ▸ e.symm_apply_apply j
        simpa [hidx] using hle (hki ▸ hxk)
      · obtain ⟨r, hr⟩ := Fin.exists_succAbove_eq (fun h : e k = i' ↦ hki (e.injective h))
        have hidx : e.symm (i'.succAbove r) = k := hr.symm ▸ e.symm_apply_apply k
        exact ⟨r, by simpa [hidx] using hxk⟩
    · rw [hU]
      exact Set.mem_iUnion.mpr ⟨e.symm (i'.succAbove r), hxr⟩
  have hle_m : arrangementSize A ≤ m := arrangementSize_le hU'
  omega

/-- Any minimal cover `U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)` is injective. -/
theorem injective_of_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) : Function.Injective U := by
  intro i j heq
  by_contra hij
  exact not_le_of_minimal_cover hU hij heq.le

/-- If `A ≠ {0}`, every constituent subspace in a minimal cover of `A` is nontrivial (`≠ ⊥`). -/
theorem ne_bot_of_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) (hA0 : A ≠ {0})
    (i : Fin (arrangementSize A)) : U i ≠ ⊥ := by
  intro hbot
  by_cases hc1 : arrangementSize A = 1
  · refine hA0 ?_
    rw [hU]
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun ⟨k, hxk⟩ ↦ ?_, fun hx ↦ ⟨i, hx ▸ (U i).zero_mem⟩⟩
    have hki : k = i := Fin.ext (by omega)
    rw [hki, hbot] at hxk
    simpa using hxk
  · have hpos : 0 < arrangementSize A := Fin.pos i
    let j : Fin (arrangementSize A) := if (i : ℕ) = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hij : i ≠ j := fun heq ↦ by
      have hval := congr_arg Fin.val heq
      by_cases hi0 : (i : ℕ) = 0 <;> simp [j, hi0] at hval
    exact not_le_of_minimal_cover hU hij (hbot ▸ bot_le)

/-- If `A ≠ {0}`, every constituent subspace in a minimal cover of `A` has strictly positive
dimension. -/
theorem finrank_pos_of_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) (hA0 : A ≠ {0})
    (i : Fin (arrangementSize A)) : 0 < Module.finrank ℝ (U i) := by
  have hnt : Nontrivial (U i) :=
    Submodule.nontrivial_iff_ne_bot.mpr (ne_bot_of_minimal_cover hU hA0 i)
  exact Module.finrank_pos

/-- Variant of `finrank_pos_of_minimal_cover` assuming an explicit nonzero element in `A`. -/
theorem finrank_pos_of_minimal_cover_of_exists_ne_zero {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) (hx : ∃ x ∈ A, x ≠ 0)
    (i : Fin (arrangementSize A)) : 0 < Module.finrank ℝ (U i) := by
  refine finrank_pos_of_minimal_cover hU (fun hA0 ↦ ?_) i
  obtain ⟨x, hxA, hx0⟩ := hx
  exact hx0 (by simpa [hA0] using hxA)

/-- Any subspace cover of `A` whose members are pairwise incomparable under inclusion has
cardinality equal to `arrangementSize A`. -/
theorem arrangementSize_eq_of_irredundant_cover {n c : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin c → Submodule ℝ (Fin n → ℝ)} (hU : A = ⋃ i, (U i : Set (Fin n → ℝ)))
    (hirr : ∀ i j, i ≠ j → ¬ U i ≤ U j) : arrangementSize A = c := by
  obtain ⟨W, hW⟩ := exists_minimal_cover ⟨c, U, hU⟩
  have hUw : ∀ i : Fin c, ∃ j : Fin (arrangementSize A), U i ≤ W j := fun i ↦
    exists_le_of_subset_iUnion_finite <| by
      rw [← hW, hU]; exact Set.subset_iUnion (fun k ↦ (U k : Set (Fin n → ℝ))) i
  have hWu : ∀ j : Fin (arrangementSize A), ∃ i : Fin c, W j ≤ U i := fun j ↦
    exists_le_of_subset_iUnion_finite <| by
      rw [← hU, hW]; exact Set.subset_iUnion (fun k ↦ (W k : Set (Fin n → ℝ))) j
  choose φ hφ using hUw
  choose ψ hψ using hWu
  have hleft : Function.LeftInverse ψ φ := fun i ↦ by
    by_contra hne
    exact hirr i (ψ (φ i)) (Ne.symm hne) ((hφ i).trans (hψ (φ i)))
  have hcle : c ≤ arrangementSize A := by
    simpa using Fintype.card_le_of_injective φ hleft.injective
  exact le_antisymm (arrangementSize_le hU) hcle

/-- Minimal covers of a finite subspace arrangement are unique up to a permutation of indices. -/
theorem minimal_cover_unique_perm {n : ℕ} {A : Set (Fin n → ℝ)}
    {U W : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) (hW : A = ⋃ j, (W j : Set (Fin n → ℝ))) :
    ∃ e : Fin (arrangementSize A) ≃ Fin (arrangementSize A), ∀ i, U i = W (e i) := by
  have hUw : ∀ i, ∃ j, U i ≤ W j := fun i ↦ exists_le_of_subset_iUnion_finite <| by
    rw [← hW, hU]; exact Set.subset_iUnion (fun k ↦ (U k : Set (Fin n → ℝ))) i
  have hWu : ∀ j, ∃ i, W j ≤ U i := fun j ↦ exists_le_of_subset_iUnion_finite <| by
    rw [← hU, hW]; exact Set.subset_iUnion (fun k ↦ (W k : Set (Fin n → ℝ))) j
  choose φ hφ using hUw
  choose ψ hψ using hWu
  have hψφ : ∀ i, ψ (φ i) = i := fun i ↦ by
    by_contra hne; exact not_le_of_minimal_cover hU (Ne.symm hne) ((hφ i).trans (hψ (φ i)))
  have hφψ : ∀ j, φ (ψ j) = j := fun j ↦ by
    by_contra hne; exact not_le_of_minimal_cover hW (Ne.symm hne) ((hψ j).trans (hφ (ψ j)))
  refine ⟨⟨φ, ψ, hψφ, hφψ⟩, fun i ↦ le_antisymm (hφ i) ?_⟩
  simpa [hψφ i] using hψ (φ i)

/-- Pigeonhole principle on minimal covers: among any `arrangementSize A + 1` vectors in a finite
subspace arrangement `A` with cover `U`, two distinct time indices `t₀ < t₁` lie in the same
constituent subspace `U i`. -/
theorem exists_lt_mem_same_subspace_of_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ)))
    {x : Fin (arrangementSize A + 1) → Fin n → ℝ} (hx : ∀ t, x t ∈ A) :
    ∃ (i : Fin (arrangementSize A)) (t₀ t₁ : Fin (arrangementSize A + 1)),
      t₀ < t₁ ∧ x t₀ ∈ U i ∧ x t₁ ∈ U i := by
  have hx' : ∀ t, ∃ i, x t ∈ U i := fun t ↦ by
    have hxt := hx t; rw [hU] at hxt; exact Set.mem_iUnion.mp hxt
  choose κ hκ using hx'
  have hcard : Fintype.card (Fin (arrangementSize A)) <
      Fintype.card (Fin (arrangementSize A + 1)) := by simp
  obtain ⟨t₀, t₁, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt κ hcard
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨κ t₀, t₀, t₁, hlt, hκ t₀, heq ▸ hκ t₁⟩
  · exact ⟨κ t₁, t₁, t₀, hgt, hκ t₁, heq.symm ▸ hκ t₀⟩

end SubspaceArrangement

/-! ### Dimension counts and dimension vectors -/

section DimensionVector

/-- For a finite subspace arrangement `A ⊆ (Fin n → ℝ)` and `k : ℕ`, `dimCount A k` is the number
of subspaces of dimension `k` in a minimal subspace cover of `A` (and `0` if `A` is not a finite
subspace arrangement). -/
noncomputable def dimCount {n : ℕ} (A : Set (Fin n → ℝ)) (k : ℕ) : ℕ := by
  classical exact
    if hA : IsFiniteSubspaceArrangement A then
      let U := (exists_minimal_cover hA).choose
      (Finset.univ.filter (fun i : Fin (arrangementSize A) ↦ Module.finrank ℝ (U i) = k)).card
    else 0

theorem dimCount_of_not_isFiniteSubspaceArrangement {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : ¬ IsFiniteSubspaceArrangement A) (k : ℕ) : dimCount A k = 0 := by
  classical simp [dimCount, hA]

/-- `dimCount A k` agrees with the count of `k`-dimensional subspaces in any minimal cover of
`A`. -/
theorem dimCount_eq_of_minimal_cover {n : ℕ} {A : Set (Fin n → ℝ)}
    {U : Fin (arrangementSize A) → Submodule ℝ (Fin n → ℝ)}
    (hU : A = ⋃ i, (U i : Set (Fin n → ℝ))) (k : ℕ) :
    dimCount A k =
      (Finset.univ.filter (fun i : Fin (arrangementSize A) ↦ Module.finrank ℝ (U i) = k)).card := by
  classical
  have hA : IsFiniteSubspaceArrangement A := ⟨arrangementSize A, U, hU⟩
  let U₀ := (exists_minimal_cover hA).choose
  have hU₀ : A = ⋃ i, (U₀ i : Set (Fin n → ℝ)) := (exists_minimal_cover hA).choose_spec
  obtain ⟨e, he⟩ := minimal_cover_unique_perm hU₀ hU
  have hd : dimCount A k =
      (Finset.univ.filter (fun i : Fin (arrangementSize A) ↦
        Module.finrank ℝ (U₀ i) = k)).card := by
    simp [dimCount, hA, U₀]
  rw [hd]
  refine Finset.card_bij (fun i _ ↦ e i) (fun i hi ↦ ?_) (fun _ _ _ _ heq ↦ e.injective heq)
    (fun j hj ↦ ⟨e.symm j, ?_, e.apply_symm_apply j⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rwa [← he i]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    rw [he (e.symm j), e.apply_symm_apply j]
    exact hj

@[simp, grind =]
theorem dimCount_empty {n : ℕ} (k : ℕ) : dimCount (∅ : Set (Fin n → ℝ)) k = 0 := by
  let U : Fin (arrangementSize (∅ : Set (Fin n → ℝ))) → Submodule ℝ (Fin n → ℝ) :=
    fun j ↦ Fin.elim0 (arrangementSize_empty ▸ j)
  have hU : (∅ : Set (Fin n → ℝ)) = ⋃ i, (U i : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_empty_iff_false, Set.mem_iUnion, false_iff, not_exists]
    exact fun i ↦ Fin.elim0 (arrangementSize_empty ▸ i)
  rw [dimCount_eq_of_minimal_cover hU, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun i ↦ Fin.elim0 (arrangementSize_empty ▸ i)

/-- For any subspace `X ≤ (Fin n → ℝ)`, `dimCount X k` is `1` at `k = finrank X` and `0`
otherwise. -/
theorem dimCount_subspace {n : ℕ} (X : Submodule ℝ (Fin n → ℝ)) (k : ℕ) :
    dimCount (X : Set (Fin n → ℝ)) k = if Module.finrank ℝ X = k then 1 else 0 := by
  classical
  have hsz : arrangementSize (X : Set (Fin n → ℝ)) = 1 := arrangementSize_subspace X
  let U : Fin (arrangementSize (X : Set (Fin n → ℝ))) → Submodule ℝ (Fin n → ℝ) := fun _ ↦ X
  have hU : (X : Set (Fin n → ℝ)) = ⋃ i, (U i : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_iUnion, SetLike.mem_coe, U]
    exact ⟨fun hx ↦ ⟨⟨0, by omega⟩, hx⟩, fun ⟨_, hx⟩ ↦ hx⟩
  rw [dimCount_eq_of_minimal_cover hU]
  by_cases hk : Module.finrank ℝ X = k <;> simp [U, hk, Finset.card_univ, hsz]

@[simp, grind =]
theorem dimCount_singleton_zero {n : ℕ} (k : ℕ) :
    dimCount ({0} : Set (Fin n → ℝ)) k = if k = 0 then 1 else 0 := by
  simpa [eq_comm] using dimCount_subspace (⊥ : Submodule ℝ (Fin n → ℝ)) k

/-- `dimCount A k` vanishes whenever `k > n`. -/
theorem dimCount_gt_eq_zero {n k : ℕ} (A : Set (Fin n → ℝ)) (hk : n < k) :
    dimCount A k = 0 := by
  by_cases hA : IsFiniteSubspaceArrangement A
  · obtain ⟨U, hU⟩ := exists_minimal_cover hA
    rw [dimCount_eq_of_minimal_cover hU, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _
    have hle : Module.finrank ℝ (U i) ≤ n :=
      (U i).finrank_le.trans_eq (Module.finrank_fin_fun (R := ℝ))
    omega
  · exact dimCount_of_not_isFiniteSubspaceArrangement hA k

/-- Summing `dimCount A k` over `0 ≤ k ≤ n` recovers `arrangementSize A`. -/
theorem sum_dimCount_eq_arrangementSize {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) :
    ∑ k ∈ Finset.Icc 0 n, dimCount A k = arrangementSize A := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  simp_rw [dimCount_eq_of_minimal_cover hU]
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin (arrangementSize A))),
      Module.finrank ℝ (U i) ∈ Finset.Icc 0 n := fun i _ ↦ by
    simp only [Finset.mem_Icc, zero_le, true_and]
    exact (U i).finrank_le.trans_eq (Module.finrank_fin_fun (R := ℝ))
  rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem hmaps,
    Finset.card_univ, Fintype.card_fin]

/-- The dimension vector `d(A) = (d_1(A), …, d_n(A)) ∈ (Fin n → ℕ)` of a finite subspace
arrangement `A ⊆ (Fin n → ℝ)`, indexed by `0`-based `Fin n` via `j ↦ dimCount A (j + 1)`. -/
noncomputable def dimVector {n : ℕ} (A : Set (Fin n → ℝ)) : Fin n → ℕ :=
  fun j ↦ dimCount A ((j : ℕ) + 1)

theorem dimVector_def {n : ℕ} (A : Set (Fin n → ℝ)) :
    dimVector A = fun j : Fin n ↦ dimCount A ((j : ℕ) + 1) := rfl

@[simp, grind =]
theorem dimVector_apply {n : ℕ} (A : Set (Fin n → ℝ)) (j : Fin n) :
    dimVector A j = dimCount A ((j : ℕ) + 1) := rfl

@[simp, grind =]
theorem dimVector_empty {n : ℕ} : dimVector (∅ : Set (Fin n → ℝ)) = 0 := by ext j; simp

@[simp, grind =]
theorem dimVector_zero_singleton {n : ℕ} : dimVector ({0} : Set (Fin n → ℝ)) = 0 := by ext j; simp

/-- For any nontrivial subspace `X ≤ (Fin n → ℝ)`, `finrank X - 1 < n`. -/
theorem finrank_subspace_sub_one_lt {n : ℕ} {X : Submodule ℝ (Fin n → ℝ)} (hX : X ≠ ⊥) :
    Module.finrank ℝ X - 1 < n := by
  have hnt : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hX
  have hpos : 0 < Module.finrank ℝ X := Module.finrank_pos
  have hle : Module.finrank ℝ X ≤ n := X.finrank_le.trans_eq (Module.finrank_fin_fun (R := ℝ))
  omega

/-- Every nontrivial subspace `X ≤ (Fin n → ℝ)` has dimension `1 ≤ finrank X ≤ n`, and its
dimension vector is the standard basis vector `Pi.single ⟨finrank X - 1, _⟩ 1`. -/
theorem dimVector_subspace {n : ℕ} (X : Submodule ℝ (Fin n → ℝ)) (hX : X ≠ ⊥) :
    dimVector (X : Set (Fin n → ℝ)) =
      Pi.single ⟨Module.finrank ℝ X - 1, finrank_subspace_sub_one_lt hX⟩ 1 := by
  have hnt : Nontrivial X := Submodule.nontrivial_iff_ne_bot.mpr hX
  have hpos : 0 < Module.finrank ℝ X := Module.finrank_pos
  let idx : Fin n := ⟨Module.finrank ℝ X - 1, finrank_subspace_sub_one_lt hX⟩
  ext j
  rw [dimVector_apply, dimCount_subspace]
  split_ifs with hjeq
  · have hj : j = idx := Fin.ext (by dsimp only [idx]; omega)
    rw [hj, Pi.single_eq_same]
  · have hj : j ≠ idx := fun h ↦ hjeq (by rw [h]; dsimp only [idx]; omega)
    rw [Pi.single_eq_of_ne hj]

/-- For `n > 0`, the full space `Set.univ : Set (Fin n → ℝ)` has dimension vector
`Pi.single ⟨n - 1, _⟩ 1`. -/
theorem dimVector_univ {n : ℕ} (hn : 0 < n) :
    dimVector (Set.univ : Set (Fin n → ℝ)) =
      Pi.single ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ 1 := by
  have htop : (⊤ : Submodule ℝ (Fin n → ℝ)) ≠ ⊥ := fun h ↦ by
    have hfr := congr_arg (fun S : Submodule ℝ (Fin n → ℝ) ↦ Module.finrank ℝ S) h
    simp only [finrank_top, Module.finrank_fin_fun, finrank_bot] at hfr
    omega
  have hd := dimVector_subspace (⊤ : Submodule ℝ (Fin n → ℝ)) htop
  have hfr : Module.finrank ℝ (⊤ : Submodule ℝ (Fin n → ℝ)) = n := by
    rw [finrank_top, Module.finrank_fin_fun]
  simpa [hfr] using hd

/-- For any finite subspace arrangement `A ≠ {0}`, the sum of the entries of `dimVector A` equals
`arrangementSize A`. -/
theorem sum_dimVector_eq_arrangementSize {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hA0 : A ≠ {0}) :
    ∑ j : Fin n, dimVector A j = arrangementSize A := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  simp_rw [dimVector_apply, dimCount_eq_of_minimal_cover hU]
  have hmaps : ∀ i : Fin (arrangementSize A),
      1 ≤ Module.finrank ℝ (U i) ∧ Module.finrank ℝ (U i) ≤ n := fun i ↦
    ⟨finrank_pos_of_minimal_cover hU hA0 i,
      (U i).finrank_le.trans_eq (Module.finrank_fin_fun (R := ℝ))⟩
  let g : Fin (arrangementSize A) → Fin n := fun i ↦
    ⟨Module.finrank ℝ (U i) - 1, by have := hmaps i; omega⟩
  have hcard : ∀ j : Fin n,
      (Finset.univ.filter (fun i : Fin (arrangementSize A) ↦
        Module.finrank ℝ (U i) = (j : ℕ) + 1)).card =
      (Finset.univ.filter (fun i : Fin (arrangementSize A) ↦ g i = j)).card := fun j ↦ by
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, g, Fin.ext_iff]
    have := hmaps i; omega
  simp_rw [hcard]
  simpa using Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset (Fin (arrangementSize A))) Finset.univ g

/-- A finite subspace arrangement containing `0` whose dimension vector is zero must equal `{0}`. -/
theorem eq_zero_singleton_of_dimVector_eq_zero {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (h0 : (0 : Fin n → ℝ) ∈ A) (hd : dimVector A = 0) :
    A = {0} := by
  by_contra hA0
  have hpos : 0 < arrangementSize A := arrangementSize_pos_of_nonempty hA ⟨0, h0⟩
  have hsum : ∑ j : Fin n, dimVector A j = arrangementSize A :=
    sum_dimVector_eq_arrangementSize hA hA0
  simp only [hd, Pi.zero_apply, Finset.sum_const_zero] at hsum
  omega

/-- For a nonempty finite subspace arrangement `A`, `dimVector A = 0` if and only if `A = {0}`. -/
theorem dimVector_eq_zero_iff_eq_zero_singleton {n : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hne : A.Nonempty) :
    dimVector A = 0 ↔ A = {0} :=
  ⟨eq_zero_singleton_of_dimVector_eq_zero hA (zero_mem_of_nonempty hA hne),
    fun h ↦ h ▸ dimVector_zero_singleton⟩

end DimensionVector

/-! ### Dimensional order, well-foundedness, and strict inclusion monotonicity -/

section DimensionalOrder

/-- Strict colexicographic dimensional order on `Fin n → ℕ`: `a ≺ b` holds when `a j < b j` at
some coordinate `j` and `a i = b i` for all higher coordinates `i > j`. -/
def DimOrderLt {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  ∃ j : Fin n, a j < b j ∧ ∀ i : Fin n, j < i → a i = b i

/-- Weak colexicographic dimensional order on `Fin n → ℕ`: `a ≼ b` holds when `a = b` or `a ≺ b`. -/
def DimOrderLe {n : ℕ} (a b : Fin n → ℕ) : Prop :=
  a = b ∨ DimOrderLt a b

theorem dimOrderLt_def {n : ℕ} (a b : Fin n → ℕ) :
    DimOrderLt a b = (∃ j : Fin n, a j < b j ∧ ∀ i : Fin n, j < i → a i = b i) := rfl

theorem dimOrderLt_iff {n : ℕ} {a b : Fin n → ℕ} :
    DimOrderLt a b ↔ ∃ j : Fin n, a j < b j ∧ ∀ i : Fin n, j < i → a i = b i := Iff.rfl

theorem dimOrderLe_def {n : ℕ} (a b : Fin n → ℕ) :
    DimOrderLe a b = (a = b ∨ DimOrderLt a b) := rfl

theorem dimOrderLe_iff {n : ℕ} {a b : Fin n → ℕ} :
    DimOrderLe a b ↔ a = b ∨ DimOrderLt a b := Iff.rfl

/-- Whenever `a ≠ b` in `Fin n → ℕ`, the set of coordinates where `a` and `b` differ is nonempty. -/
theorem diffIndices_nonempty_of_ne {n : ℕ} {a b : Fin n → ℕ} (hne : a ≠ b) :
    (Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
  refine hne (funext fun i ↦ ?_)
  by_contra hnei
  exact hemp (Finset.mem_univ i) hnei

/-- Characterization of `DimOrderLt a b` for `a ≠ b` via the largest coordinate `j` with
`a j ≠ b j`. -/
theorem dimOrderLt_iff_lt_at_max_ne {n : ℕ} {a b : Fin n → ℕ} (hne : a ≠ b) :
    DimOrderLt a b ↔
      a ((Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)).max'
          (diffIndices_nonempty_of_ne hne)) <
        b ((Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)).max'
          (diffIndices_nonempty_of_ne hne)) := by
  set S := Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)
  set m := S.max' (diffIndices_nonempty_of_ne hne)
  have hmS : m ∈ S := Finset.max'_mem S (diffIndices_nonempty_of_ne hne)
  have hne_m : a m ≠ b m := (Finset.mem_filter.mp hmS).2
  have hgt_eq : ∀ i : Fin n, m < i → a i = b i := fun i hmi ↦ by
    by_contra hnei
    exact not_le_of_gt hmi (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnei⟩))
  refine ⟨fun ⟨j, hjlt, hjeq⟩ ↦ ?_, fun hlt ↦ ⟨m, hlt, hgt_eq⟩⟩
  have hjm : j ≤ m := Finset.le_max' S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjlt.ne⟩)
  rcases lt_or_eq_of_le hjm with hlt | rfl
  · exact absurd (hjeq m hlt) hne_m
  · exact hjlt

/-- Characterization of `DimOrderLe a b` for `a ≠ b` via the largest coordinate `j` with
`a j ≠ b j`. -/
theorem dimOrderLe_iff_le_at_max_ne {n : ℕ} {a b : Fin n → ℕ} (hne : a ≠ b) :
    DimOrderLe a b ↔
      a ((Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)).max'
          (diffIndices_nonempty_of_ne hne)) ≤
        b ((Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)).max'
          (diffIndices_nonempty_of_ne hne)) := by
  set S := Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)
  set m := S.max' (diffIndices_nonempty_of_ne hne)
  have hne_m : a m ≠ b m := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
  rw [dimOrderLe_iff, or_iff_right hne, dimOrderLt_iff_lt_at_max_ne hne]
  exact ⟨Nat.le_of_lt, fun hle ↦ Nat.lt_of_le_of_ne hle hne_m⟩

@[simp]
theorem dimOrderLt_irrefl {n : ℕ} (a : Fin n → ℕ) : ¬ DimOrderLt a a :=
  fun ⟨j, hjlt, _⟩ ↦ Nat.lt_irrefl (a j) hjlt

/-- `DimOrderLt` is transitive. -/
theorem dimOrderLt_trans {n : ℕ} {a b c : Fin n → ℕ}
    (hab : DimOrderLt a b) (hbc : DimOrderLt b c) : DimOrderLt a c := by
  obtain ⟨j₁, hj₁, heq₁⟩ := hab
  obtain ⟨j₂, hj₂, heq₂⟩ := hbc
  rcases lt_trichotomy j₁ j₂ with hlt | rfl | hgt
  · exact ⟨j₂, (heq₁ j₂ hlt).symm ▸ hj₂, fun i hi ↦ (heq₁ i (hlt.trans hi)).trans (heq₂ i hi)⟩
  · exact ⟨j₁, hj₁.trans hj₂, fun i hi ↦ (heq₁ i hi).trans (heq₂ i hi)⟩
  · exact ⟨j₁, heq₂ j₁ hgt ▸ hj₁, fun i hi ↦ (heq₁ i hi).trans (heq₂ i (hgt.trans hi))⟩

/-- `DimOrderLt` is asymmetric. -/
theorem dimOrderLt_asymm {n : ℕ} {a b : Fin n → ℕ} (hab : DimOrderLt a b) : ¬ DimOrderLt b a :=
  fun hba ↦ dimOrderLt_irrefl a (dimOrderLt_trans hab hba)

/-- `DimOrderLt` is trichotomous on `Fin n → ℕ`. -/
theorem dimOrderLt_trichotomy {n : ℕ} (a b : Fin n → ℕ) :
    a = b ∨ DimOrderLt a b ∨ DimOrderLt b a := by
  by_cases h : a = b
  · exact Or.inl h
  · set S := Finset.univ.filter (fun i : Fin n ↦ a i ≠ b i)
    set m := S.max' (diffIndices_nonempty_of_ne h)
    have hne_m : a m ≠ b m := (Finset.mem_filter.mp (Finset.max'_mem S _)).2
    rcases lt_or_gt_of_ne hne_m with hlt | hgt
    · exact Or.inr (Or.inl ((dimOrderLt_iff_lt_at_max_ne h).mpr hlt))
    · refine Or.inr (Or.inr ((dimOrderLt_iff_lt_at_max_ne (Ne.symm h)).mpr ?_))
      have hSsymm : Finset.univ.filter (fun i : Fin n ↦ b i ≠ a i) = S := by
        ext i; simp [S, ne_comm]
      simpa [hSsymm, m] using hgt

@[simp]
theorem dimOrderLe_refl {n : ℕ} (a : Fin n → ℕ) : DimOrderLe a a := Or.inl rfl

/-- `DimOrderLe` is antisymmetric. -/
theorem dimOrderLe_antisymm {n : ℕ} {a b : Fin n → ℕ}
    (hab : DimOrderLe a b) (hba : DimOrderLe b a) : a = b := by
  rcases hab with rfl | hlt
  · rfl
  · rcases hba with rfl | hgt
    · rfl
    · exact absurd hgt (dimOrderLt_asymm hlt)

/-- `DimOrderLe` is transitive. -/
theorem dimOrderLe_trans {n : ℕ} {a b c : Fin n → ℕ}
    (hab : DimOrderLe a b) (hbc : DimOrderLe b c) : DimOrderLe a c := by
  rcases hab with rfl | hab'
  · exact hbc
  · rcases hbc with rfl | hbc'
    · exact Or.inr hab'
    · exact Or.inr (dimOrderLt_trans hab' hbc')

/-- `DimOrderLe` is total on `Fin n → ℕ`. -/
theorem dimOrderLe_total {n : ℕ} (a b : Fin n → ℕ) : DimOrderLe a b ∨ DimOrderLe b a := by
  rcases dimOrderLt_trichotomy a b with rfl | hlt | hgt
  · exact Or.inl (Or.inl rfl)
  · exact Or.inl (Or.inr hlt)
  · exact Or.inr (Or.inr hgt)

theorem dimOrderLt_iff_dimOrderLe_and_ne {n : ℕ} {a b : Fin n → ℕ} :
    DimOrderLt a b ↔ DimOrderLe a b ∧ a ≠ b :=
  ⟨fun hlt ↦ ⟨Or.inr hlt, fun heq ↦ dimOrderLt_irrefl a (heq ▸ hlt)⟩,
    fun ⟨h, hne⟩ ↦ h.resolve_left hne⟩

@[simp]
theorem zero_dimOrderLe {n : ℕ} (a : Fin n → ℕ) : DimOrderLe 0 a := by
  rcases dimOrderLt_trichotomy 0 a with heq | hlt | ⟨j, hjlt, _⟩
  · exact Or.inl heq
  · exact Or.inr hlt
  · exact absurd hjlt (Nat.not_lt_zero _)

@[simp, grind =]
theorem dimOrderLe_zero_iff {n : ℕ} (a : Fin n → ℕ) : DimOrderLe a 0 ↔ a = 0 :=
  ⟨fun h ↦ dimOrderLe_antisymm h (zero_dimOrderLe a), fun h ↦ by rw [h]; exact dimOrderLe_refl 0⟩

/-- The strict colexicographic dimensional order `DimOrderLt` on `Fin n → ℕ` is well-founded. -/
theorem wellFounded_dimOrderLt {n : ℕ} : WellFounded (@DimOrderLt n) := by
  induction n with
  | zero => exact WellFounded.intro fun a ↦ Acc.intro a fun b ⟨j, _⟩ ↦ Fin.elim0 j
  | succ n ih =>
    let split : (Fin (n + 1) → ℕ) → ℕ × (Fin n → ℕ) :=
      fun a ↦ (a (Fin.last n), fun i : Fin n ↦ a i.castSucc)
    have hwfLex : WellFounded (Prod.Lex (· < ·) (@DimOrderLt n)) :=
      WellFounded.prod_lex Nat.lt_wfRel.wf ih
    refine Subrelation.wf ?_ (InvImage.wf split hwfLex)
    intro a b ⟨j, hjlt, hjeq⟩
    refine Fin.lastCases (fun hlt _ ↦ Prod.Lex.left _ _ hlt) (fun k hlt hkeq ↦ ?_) j hjlt hjeq
    have hlast : a (Fin.last n) = b (Fin.last n) :=
      hkeq (Fin.last n) (Fin.castSucc_lt_last k)
    have htail : DimOrderLt (fun i : Fin n ↦ a i.castSucc) (fun i : Fin n ↦ b i.castSucc) :=
      ⟨k, hlt, fun i hki ↦ hkeq i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hki)⟩
    change Prod.Lex (· < ·) (@DimOrderLt n) (split a) (split b)
    dsimp only [split]
    rw [hlast]
    exact Prod.Lex.right _ htail

/-- Weak dimensional order on subsets of `Fin n → ℝ`: `A ≼ B` if `dimVector A ≼ dimVector B`. -/
def ArrangementLe {n : ℕ} (A B : Set (Fin n → ℝ)) : Prop :=
  DimOrderLe (dimVector A) (dimVector B)

/-- Strict dimensional order on subsets of `Fin n → ℝ`: `A ≺ B` if `dimVector A ≺ dimVector B`. -/
def ArrangementLt {n : ℕ} (A B : Set (Fin n → ℝ)) : Prop :=
  DimOrderLt (dimVector A) (dimVector B)

theorem arrangementLe_def {n : ℕ} (A B : Set (Fin n → ℝ)) :
    ArrangementLe A B = DimOrderLe (dimVector A) (dimVector B) := rfl

theorem arrangementLe_iff {n : ℕ} {A B : Set (Fin n → ℝ)} :
    ArrangementLe A B ↔ DimOrderLe (dimVector A) (dimVector B) := Iff.rfl

theorem arrangementLt_def {n : ℕ} (A B : Set (Fin n → ℝ)) :
    ArrangementLt A B = DimOrderLt (dimVector A) (dimVector B) := rfl

theorem arrangementLt_iff {n : ℕ} {A B : Set (Fin n → ℝ)} :
    ArrangementLt A B ↔ DimOrderLt (dimVector A) (dimVector B) := Iff.rfl

@[simp]
theorem arrangementLe_refl {n : ℕ} (A : Set (Fin n → ℝ)) : ArrangementLe A A :=
  dimOrderLe_refl (dimVector A)

@[simp]
theorem arrangementLt_irrefl {n : ℕ} (A : Set (Fin n → ℝ)) : ¬ ArrangementLt A A :=
  dimOrderLt_irrefl (dimVector A)

theorem arrangementLt_trans {n : ℕ} {A B C : Set (Fin n → ℝ)}
    (hAB : ArrangementLt A B) (hBC : ArrangementLt B C) : ArrangementLt A C :=
  dimOrderLt_trans hAB hBC

theorem arrangementLe_trans {n : ℕ} {A B C : Set (Fin n → ℝ)}
    (hAB : ArrangementLe A B) (hBC : ArrangementLe B C) : ArrangementLe A C :=
  dimOrderLe_trans hAB hBC

/-- The strict dimensional order `ArrangementLt` on subsets of `Fin n → ℝ` is well-founded. -/
theorem wellFounded_arrangementLt {n : ℕ} : WellFounded (@ArrangementLt n) :=
  InvImage.wf dimVector wellFounded_dimOrderLt

/-- Strict monotonicity of the dimension vector under proper set inclusion: if `A` and `B` are
finite subspace arrangements in `Fin n → ℝ`, `A` is nonempty, and `A ⊂ B`, then `A ≺ B`. -/
theorem arrangementLt_of_ssubset {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B)
    (hne : A.Nonempty) (hsub : A ⊂ B) : ArrangementLt A B := by
  classical
  have h0A : (0 : Fin n → ℝ) ∈ A := zero_mem_of_nonempty hA hne
  obtain ⟨y, hyB, hyA⟩ := Set.exists_of_ssubset hsub
  have hy0 : y ≠ 0 := fun h ↦ hyA (h ▸ h0A)
  have hB0 : B ≠ {0} := fun h ↦ hy0 (by simpa [h] using hyB)
  by_cases hA0 : A = {0}
  · rw [ArrangementLt, hA0, dimVector_zero_singleton]
    have hdB : dimVector B ≠ 0 := fun hd ↦
      hB0 (eq_zero_singleton_of_dimVector_eq_zero hB (hsub.subset h0A) hd)
    exact dimOrderLt_iff_dimOrderLe_and_ne.mpr ⟨zero_dimOrderLe (dimVector B), hdB.symm⟩
  · obtain ⟨U, hU⟩ := exists_minimal_cover hA
    obtain ⟨W, hW⟩ := exists_minimal_cover hB
    let SA : Fin n → Finset (Submodule ℝ (Fin n → ℝ)) := fun j ↦
      (Finset.univ.filter (fun i : Fin (arrangementSize A) ↦
        Module.finrank ℝ (U i) = (j : ℕ) + 1)).image U
    let SB : Fin n → Finset (Submodule ℝ (Fin n → ℝ)) := fun j ↦
      (Finset.univ.filter (fun r : Fin (arrangementSize B) ↦
        Module.finrank ℝ (W r) = (j : ℕ) + 1)).image W
    have hcardA : ∀ j : Fin n, (SA j).card = dimVector A j := fun j ↦ by
      rw [dimVector_apply, dimCount_eq_of_minimal_cover hU]
      exact Finset.card_image_of_injective _ (injective_of_minimal_cover hU)
    have hcardB : ∀ j : Fin n, (SB j).card = dimVector B j := fun j ↦ by
      rw [dimVector_apply, dimCount_eq_of_minimal_cover hW]
      exact Finset.card_image_of_injective _ (injective_of_minimal_cover hW)
    have hne_SAB : ∃ j : Fin n, SA j ≠ SB j := by
      by_contra! hall
      refine hsub.not_subset (fun x hxB ↦ ?_)
      rw [hW] at hxB
      obtain ⟨r, hxr⟩ := Set.mem_iUnion.mp hxB
      have hpos : 0 < Module.finrank ℝ (W r) := finrank_pos_of_minimal_cover hW hB0 r
      have hle : Module.finrank ℝ (W r) ≤ n :=
        (W r).finrank_le.trans_eq (Module.finrank_fin_fun (R := ℝ))
      let j : Fin n := ⟨Module.finrank ℝ (W r) - 1, by omega⟩
      have hWrB : W r ∈ SB j := Finset.mem_image.mpr
        ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, by dsimp only [j]; omega⟩, rfl⟩
      rw [← hall j] at hWrB
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hWrB
      rw [hU]
      exact Set.mem_iUnion.mpr ⟨i, hi ▸ hxr⟩
    let D := Finset.univ.filter (fun j : Fin n ↦ SA j ≠ SB j)
    have hDne : D.Nonempty := by
      obtain ⟨j, hj⟩ := hne_SAB
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
    let jstar := D.max' hDne
    have hne_star : SA jstar ≠ SB jstar := (Finset.mem_filter.mp (Finset.max'_mem D hDne)).2
    have hgt_eq : ∀ j : Fin n, jstar < j → SA j = SB j := fun j hj ↦ by
      by_contra hnej
      exact not_le_of_gt hj (Finset.le_max' D j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnej⟩))
    have hsub_star : SA jstar ⊆ SB jstar := by
      intro S hS
      obtain ⟨i, hi_filt, rfl⟩ := Finset.mem_image.mp hS
      have hdimU : Module.finrank ℝ (U i) = (jstar : ℕ) + 1 := (Finset.mem_filter.mp hi_filt).2
      have hUi_sub : (U i : Set (Fin n → ℝ)) ⊆ ⋃ r, (W r : Set (Fin n → ℝ)) := fun x hx ↦ by
        have hxA : x ∈ A := hU ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
        exact hW ▸ hsub.subset hxA
      obtain ⟨r, hrle⟩ := exists_le_of_subset_iUnion_finite hUi_sub
      have hdim_le_Wr : (jstar : ℕ) + 1 ≤ Module.finrank ℝ (W r) :=
        hdimU ▸ Submodule.finrank_mono hrle
      have hWr_le_n : Module.finrank ℝ (W r) ≤ n :=
        (W r).finrank_le.trans_eq (Module.finrank_fin_fun (R := ℝ))
      let jr : Fin n := ⟨Module.finrank ℝ (W r) - 1, by omega⟩
      have hdimWr : Module.finrank ℝ (W r) = (jr : ℕ) + 1 := by dsimp only [jr]; omega
      have hjstar_le_jr : jstar ≤ jr := by rw [Fin.le_iff_val_le_val]; omega
      rcases lt_or_eq_of_le hjstar_le_jr with hlt_jr | heq_jr
      · have hWrB : W r ∈ SB jr :=
          Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, hdimWr⟩, rfl⟩
        rw [← hgt_eq jr hlt_jr] at hWrB
        obtain ⟨i', hi'_filt, hi'eq⟩ := Finset.mem_image.mp hWrB
        have hdimUi' : Module.finrank ℝ (U i') = (jr : ℕ) + 1 := (Finset.mem_filter.mp hi'_filt).2
        have hii' : i ≠ i' := fun heq ↦ by
          subst heq
          have : (jstar : ℕ) + 1 = (jr : ℕ) + 1 := hdimU.symm.trans hdimUi'
          exact hlt_jr.ne (Fin.ext (by omega))
        exact False.elim (not_le_of_minimal_cover hU hii' (hi'eq ▸ hrle))
      · have hUW_eq : U i = W r :=
          Submodule.eq_of_le_of_finrank_eq hrle (by rw [hdimU, hdimWr, heq_jr])
        exact Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, heq_jr ▸ hdimWr⟩, hUW_eq.symm⟩
    refine ⟨jstar, ?_, fun j hj ↦ by rw [← hcardA j, ← hcardB j, hgt_eq j hj]⟩
    rw [← hcardA jstar, ← hcardB jstar]
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_star, hne_star⟩)

/-- Weak monotonicity of the dimension vector under set inclusion for finite subspace arrangements
in `Fin n → ℝ`. -/
theorem arrangementLe_of_subset {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B)
    (hsub : A ⊆ B) : ArrangementLe A B := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp [ArrangementLe]
  · rcases eq_or_ssubset_of_subset hsub with rfl | hssub
    · exact arrangementLe_refl A
    · exact Or.inr (arrangementLt_of_ssubset hA hB hne hssub)

/-- Every antitone sequence of nonempty finite subspace arrangements in `Fin n → ℝ` eventually
stabilizes completely. -/
theorem exists_forall_ge_eq_of_antitone_arrangement {n : ℕ} (A : ℕ → Set (Fin n → ℝ))
    (hA : ∀ k, IsFiniteSubspaceArrangement (A k)) (hne : ∀ k, (A k).Nonempty)
    (hanti : Antitone A) : ∃ N : ℕ, ∀ k ≥ N, A k = A N := by
  obtain ⟨M, ⟨N, rfl⟩, hmin⟩ := wellFounded_arrangementLt.has_min (Set.range A) ⟨A 0, 0, rfl⟩
  refine ⟨N, fun k hk ↦ ?_⟩
  rcases eq_or_ssubset_of_subset (hanti hk) with heq | hssub
  · exact heq
  · exact False.elim (hmin (A k) ⟨k, rfl⟩ (arrangementLt_of_ssubset (hA k) (hA N) (hne k) hssub))

/-- Descending chain stabilization: any antitone sequence `A : ℕ → Set (Fin n → ℝ)` of nonempty
finite subspace arrangements satisfies `A N = A (N + 1)` for some `N : ℕ`. -/
theorem exists_eq_succ_of_antitone_arrangement {n : ℕ} (A : ℕ → Set (Fin n → ℝ))
    (hA : ∀ k, IsFiniteSubspaceArrangement (A k)) (hne : ∀ k, (A k).Nonempty)
    (hanti : Antitone A) : ∃ N : ℕ, A N = A (N + 1) := by
  obtain ⟨N, hN⟩ := exists_forall_ge_eq_of_antitone_arrangement A hA hne hanti
  exact ⟨N, (hN (N + 1) (Nat.le_succ N)).symm⟩

end DimensionalOrder

/-! ### Closure properties, size bounds, and ascending chains in `Fin n → ℝ` -/

section ClosureAndChains

/-- Size bound for a `Finset`-indexed union of subspaces of `Fin n → ℝ`. -/
theorem arrangementSize_biUnion_subspaces_le {n : ℕ} {ι : Type*} (s : Finset ι)
    (U : ι → Submodule ℝ (Fin n → ℝ)) :
    arrangementSize (⋃ i ∈ s, (U i : Set (Fin n → ℝ))) ≤ s.card := by
  classical
  let e : ↥s ≃ Fin s.card := s.equivFin
  refine arrangementSize_le (U := fun j ↦ U (e.symm j).1) ?_
  ext x
  simp only [Set.mem_iUnion, SetLike.mem_coe]
  exact ⟨fun ⟨i, his, hxi⟩ ↦ ⟨e ⟨i, his⟩, by simpa using hxi⟩,
    fun ⟨j, hxj⟩ ↦ ⟨(e.symm j).1, (e.symm j).2, hxj⟩⟩

/-- Size bound for a `Fintype`-indexed union of subspaces of `Fin n → ℝ`. -/
theorem arrangementSize_iUnion_subspaces_le {n : ℕ} {ι : Type*} [Fintype ι]
    (U : ι → Submodule ℝ (Fin n → ℝ)) :
    arrangementSize (⋃ i, (U i : Set (Fin n → ℝ))) ≤ Fintype.card ι := by
  have heq : (⋃ i, (U i : Set (Fin n → ℝ))) =
      ⋃ i ∈ (Finset.univ : Finset ι), (U i : Set (Fin n → ℝ)) := by ext x; simp
  rw [heq]
  simpa using arrangementSize_biUnion_subspaces_le (Finset.univ : Finset ι) U

/-- Finite subspace arrangements in `Fin n → ℝ` are closed under binary union. -/
theorem IsFiniteSubspaceArrangement.union {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    IsFiniteSubspaceArrangement (A ∪ B) :=
  IsFiniteSubmoduleUnion.union hA hB

/-- Subadditivity of `arrangementSize` under binary union. -/
theorem arrangementSize_union_le {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    arrangementSize (A ∪ B) ≤ arrangementSize A + arrangementSize B := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  obtain ⟨W, hW⟩ := exists_minimal_cover hB
  have heq : A ∪ B = ⋃ s : Fin (arrangementSize A) ⊕ Fin (arrangementSize B),
      ((Sum.elim U W s : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Sum.exists, Sum.elim_inl, Sum.elim_inr,
      SetLike.mem_coe]
    exact ⟨fun hx ↦ hx.elim (fun hxA ↦ Or.inl (by rw [hU] at hxA; simpa using hxA))
        (fun hxB ↦ Or.inr (by rw [hW] at hxB; simpa using hxB)),
      fun hx ↦ hx.elim (fun ⟨i, hi⟩ ↦ Or.inl (hU ▸ Set.mem_iUnion.mpr ⟨i, hi⟩))
        (fun ⟨j, hj⟩ ↦ Or.inr (hW ▸ Set.mem_iUnion.mpr ⟨j, hj⟩))⟩
  rw [heq]
  simpa using arrangementSize_iUnion_subspaces_le (Sum.elim U W)

/-- Finite subspace arrangements in `Fin n → ℝ` are closed under finite indexed unions. -/
theorem IsFiniteSubspaceArrangement.iUnion {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i, IsFiniteSubspaceArrangement (A i)) :
    IsFiniteSubspaceArrangement (⋃ i, A i) :=
  IsFiniteSubmoduleUnion.iUnion hA

/-- Finite subspace arrangements in `Fin n → ℝ` are closed under `Finset`-indexed unions. -/
theorem IsFiniteSubspaceArrangement.biUnion {n : ℕ} {ι : Type*} {s : Finset ι}
    {A : ι → Set (Fin n → ℝ)} (hA : ∀ i ∈ s, IsFiniteSubspaceArrangement (A i)) :
    IsFiniteSubspaceArrangement (⋃ i ∈ s, A i) :=
  IsFiniteSubmoduleUnion.biUnion hA

/-- Finite subspace arrangements in `Fin n → ℝ` are closed under binary intersection. -/
theorem IsFiniteSubspaceArrangement.inter {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    IsFiniteSubspaceArrangement (A ∩ B) :=
  IsFiniteSubmoduleUnion.inter hA hB

/-- Submultiplicativity of `arrangementSize` under binary intersection. -/
theorem arrangementSize_inter_le {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    arrangementSize (A ∩ B) ≤ arrangementSize A * arrangementSize B := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  obtain ⟨W, hW⟩ := exists_minimal_cover hB
  have heq : A ∩ B = ⋃ p : Fin (arrangementSize A) × Fin (arrangementSize B),
      ((U p.1 ⊓ W p.2 : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_inf, Prod.exists]
    refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, fun ⟨i, j, hi, hj⟩ ↦ ?_⟩
    · rw [hU] at hxA; rw [hW] at hxB
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxA
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hxB
      exact ⟨i, j, hi, hj⟩
    · exact ⟨hU ▸ Set.mem_iUnion.mpr ⟨i, hi⟩, hW ▸ Set.mem_iUnion.mpr ⟨j, hj⟩⟩
  rw [heq]
  simpa using arrangementSize_iUnion_subspaces_le
    (fun p : Fin (arrangementSize A) × Fin (arrangementSize B) ↦ U p.1 ⊓ W p.2)

/-- Finite subspace arrangements in `Fin n → ℝ` are closed under Minkowski addition `A + B`. -/
theorem IsFiniteSubspaceArrangement.add {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    IsFiniteSubspaceArrangement (A + B) :=
  IsFiniteSubmoduleUnion.add hA hB

/-- Submultiplicativity of `arrangementSize` under Minkowski addition `A + B`. -/
theorem arrangementSize_add_le {n : ℕ} {A B : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    arrangementSize (A + B) ≤ arrangementSize A * arrangementSize B := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  obtain ⟨W, hW⟩ := exists_minimal_cover hB
  have heq : A + B = ⋃ p : Fin (arrangementSize A) × Fin (arrangementSize B),
      ((U p.1 ⊔ W p.2 : Submodule ℝ (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
    ext x
    simp only [Set.mem_add, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_sup, Prod.exists]
    refine ⟨fun ⟨y, hyA, z, hzB, h⟩ ↦ ?_, fun ⟨i, j, y, hy, z, hz, h⟩ ↦ ?_⟩
    · rw [hU] at hyA; rw [hW] at hzB
      obtain ⟨i, hy⟩ := Set.mem_iUnion.mp hyA
      obtain ⟨j, hz⟩ := Set.mem_iUnion.mp hzB
      exact ⟨i, j, y, hy, z, hz, h⟩
    · exact ⟨y, hU ▸ Set.mem_iUnion.mpr ⟨i, hy⟩, z, hW ▸ Set.mem_iUnion.mpr ⟨j, hz⟩, h⟩
  rw [heq]
  simpa using arrangementSize_iUnion_subspaces_le
    (fun p : Fin (arrangementSize A) × Fin (arrangementSize B) ↦ U p.1 ⊔ W p.2)

/-- Finite subspace arrangements are closed under images by linear maps
`(Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)`. -/
theorem IsFiniteSubspaceArrangement.image {n m : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsFiniteSubspaceArrangement (f '' A) :=
  IsFiniteSubmoduleUnion.image hA f

/-- Linear images do not increase `arrangementSize`. -/
theorem arrangementSize_image_le {n m : ℕ} {A : Set (Fin n → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    arrangementSize (f '' A) ≤ arrangementSize A := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  refine arrangementSize_le (U := fun i ↦ (U i).map f) ?_
  ext y
  simp only [Set.mem_image, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_map]
  refine ⟨fun ⟨x, hxA, hxy⟩ ↦ ?_, fun ⟨i, x, hx, hxy⟩ ↦ ⟨x, hU ▸ Set.mem_iUnion.mpr ⟨i, hx⟩, hxy⟩⟩
  rw [hU] at hxA
  obtain ⟨i, hx⟩ := Set.mem_iUnion.mp hxA
  exact ⟨i, x, hx, hxy⟩

/-- Finite subspace arrangements are closed under preimages by linear maps
`(Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)`. -/
theorem IsFiniteSubspaceArrangement.preimage {n m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : IsFiniteSubspaceArrangement B) (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    IsFiniteSubspaceArrangement (f ⁻¹' B) :=
  IsFiniteSubmoduleUnion.preimage hB f

/-- Linear preimages do not increase `arrangementSize`. -/
theorem arrangementSize_preimage_le {n m : ℕ} {B : Set (Fin m → ℝ)}
    (hB : IsFiniteSubspaceArrangement B) (f : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ)) :
    arrangementSize (f ⁻¹' B) ≤ arrangementSize B := by
  obtain ⟨W, hW⟩ := exists_minimal_cover hB
  refine arrangementSize_le (U := fun j ↦ (W j).comap f) ?_
  ext x
  simp only [Set.mem_preimage, Set.mem_iUnion, SetLike.mem_coe, Submodule.mem_comap]
  exact ⟨fun hfx ↦ by rw [hW] at hfx; exact Set.mem_iUnion.mp hfx,
    fun ⟨j, hj⟩ ↦ hW ▸ Set.mem_iUnion.mpr ⟨j, hj⟩⟩

/-- Canonical linear equivalence concatenating `(Fin n → ℝ) × (Fin m → ℝ)` into
`Fin (n + m) → ℝ` via `Fin.append`. -/
def finAppendLinearEquiv (n m : ℕ) : ((Fin n → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (n + m) → ℝ) where
  toFun p := Fin.append p.1 p.2
  map_add' p q := by
    ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
      simp [Fin.append_left, Fin.append_right]
  map_smul' r p := by
    ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
      simp [Fin.append_left, Fin.append_right]
  invFun v := (fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd n j))
  left_inv p := by ext i <;> simp [Fin.append_left, Fin.append_right]
  right_inv v := by
    ext k
    rcases finSumFinEquiv.surjective k with ⟨i | j, rfl⟩ <;>
      simp [Fin.append_left, Fin.append_right]

@[simp, grind =]
theorem finAppendLinearEquiv_apply (n m : ℕ) (p : (Fin n → ℝ) × (Fin m → ℝ)) :
    finAppendLinearEquiv n m p = Fin.append p.1 p.2 := rfl

@[simp, grind =]
theorem finAppendLinearEquiv_symm_apply (n m : ℕ) (v : Fin (n + m) → ℝ) :
    (finAppendLinearEquiv n m).symm v =
      (fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd n j)) := rfl

/-- Product of two subsets `A ⊆ (Fin n → ℝ)` and `B ⊆ (Fin m → ℝ)` viewed in `Fin (n + m) → ℝ`
via `finAppendLinearEquiv`. -/
def arrangementProd {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)) :
    Set (Fin (n + m) → ℝ) :=
  finAppendLinearEquiv n m '' (A ×ˢ B)

theorem arrangementProd_def {n m : ℕ} (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)) :
    arrangementProd A B = finAppendLinearEquiv n m '' (A ×ˢ B) := rfl

@[simp, grind =]
theorem mem_arrangementProd_iff {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {v : Fin (n + m) → ℝ} :
    v ∈ arrangementProd A B ↔
      (fun i ↦ v (Fin.castAdd m i)) ∈ A ∧ (fun j ↦ v (Fin.natAdd n j)) ∈ B := by
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
    simpa [Fin.append_left, Fin.append_right] using And.intro hx hy
  · rintro ⟨hx, hy⟩
    exact ⟨(fun i ↦ v (Fin.castAdd m i), fun j ↦ v (Fin.natAdd n j)), ⟨hx, hy⟩,
      (finAppendLinearEquiv n m).apply_symm_apply v⟩

/-- Concatenation membership characterization for `arrangementProd`. -/
@[grind =]
theorem finAppend_mem_arrangementProd_iff {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    {x : Fin n → ℝ} {y : Fin m → ℝ} :
    Fin.append x y ∈ arrangementProd A B ↔ x ∈ A ∧ y ∈ B := by
  simp [Fin.append_left, Fin.append_right]

/-- Finite subspace arrangements are closed under `arrangementProd`. -/
theorem IsFiniteSubspaceArrangement.prod {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    IsFiniteSubspaceArrangement (arrangementProd A B) :=
  IsFiniteSubmoduleUnion.image (IsFiniteSubmoduleUnion.prod hA hB)
    (finAppendLinearEquiv n m).toLinearMap

/-- Exact multiplicativity of `arrangementSize` under `arrangementProd`. -/
theorem arrangementSize_prod_eq {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    arrangementSize (arrangementProd A B) = arrangementSize A * arrangementSize B := by
  obtain ⟨U, hU⟩ := exists_minimal_cover hA
  obtain ⟨W, hW⟩ := exists_minimal_cover hB
  let e := finProdFinEquiv (m := arrangementSize A) (n := arrangementSize B)
  let P : Fin (arrangementSize A * arrangementSize B) → Submodule ℝ (Fin (n + m) → ℝ) :=
    fun r ↦ ((U (e.symm r).1).prod (W (e.symm r).2)).map (finAppendLinearEquiv n m).toLinearMap
  have hP : arrangementProd A B = ⋃ r, (P r : Set (Fin (n + m) → ℝ)) := by
    ext v
    simp only [mem_arrangementProd_iff, Set.mem_iUnion, SetLike.mem_coe, P, Submodule.mem_map]
    refine ⟨fun ⟨hvA, hvB⟩ ↦ ?_, fun ⟨r, ⟨x, y⟩, hp, hv⟩ ↦ ?_⟩
    · rw [hU] at hvA; rw [hW] at hvB
      obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hvA
      obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hvB
      refine ⟨e (i, j), (finAppendLinearEquiv n m).symm v, ?_,
        (finAppendLinearEquiv n m).apply_symm_apply v⟩
      simpa [e.symm_apply_apply] using And.intro hi hj
    · subst hv
      simp only [Submodule.mem_prod] at hp
      have hxA : (fun i ↦ Fin.append x y (Fin.castAdd m i)) ∈ A := by
        simpa [Fin.append_left] using (hU ▸ Set.mem_iUnion.mpr ⟨(e.symm r).1, hp.1⟩)
      have hyB : (fun j ↦ Fin.append x y (Fin.natAdd n j)) ∈ B := by
        simpa [Fin.append_right] using (hW ▸ Set.mem_iUnion.mpr ⟨(e.symm r).2, hp.2⟩)
      exact ⟨hxA, hyB⟩
  refine arrangementSize_eq_of_irredundant_cover hP fun r₁ r₂ hr hle ↦ ?_
  have hprod_le :
      (U (e.symm r₁).1).prod (W (e.symm r₁).2) ≤ (U (e.symm r₂).1).prod (W (e.symm r₂).2) := by
    intro p hp
    obtain ⟨q, hq, hqp⟩ := Submodule.mem_map.mp (hle (Submodule.mem_map_of_mem hp))
    exact (finAppendLinearEquiv n m).injective hqp ▸ hq
  have hUle : U (e.symm r₁).1 ≤ U (e.symm r₂).1 := fun x hx ↦ by
    have hp0 : (x, (0 : Fin m → ℝ)) ∈ (U (e.symm r₁).1).prod (W (e.symm r₁).2) :=
      Submodule.mem_prod.mpr ⟨hx, (W _).zero_mem⟩
    exact (Submodule.mem_prod.mp (hprod_le hp0)).1
  have hWle : W (e.symm r₁).2 ≤ W (e.symm r₂).2 := fun y hy ↦ by
    have hp0 : ((0 : Fin n → ℝ), y) ∈ (U (e.symm r₁).1).prod (W (e.symm r₁).2) :=
      Submodule.mem_prod.mpr ⟨(U _).zero_mem, hy⟩
    exact (Submodule.mem_prod.mp (hprod_le hp0)).2
  have hne_pair : e.symm r₁ ≠ e.symm r₂ := fun h ↦ hr (e.symm.injective h)
  by_cases h1 : (e.symm r₁).1 = (e.symm r₂).1
  · exact not_le_of_minimal_cover hW (fun h2 ↦ hne_pair (Prod.ext h1 h2)) hWle
  · exact not_le_of_minimal_cover hU h1 hUle

/-- Size bound for `arrangementProd A B`. -/
theorem arrangementSize_prod_le {n m : ℕ} {A : Set (Fin n → ℝ)} {B : Set (Fin m → ℝ)}
    (hA : IsFiniteSubspaceArrangement A) (hB : IsFiniteSubspaceArrangement B) :
    arrangementSize (arrangementProd A B) ≤ arrangementSize A * arrangementSize B :=
  (arrangementSize_prod_eq hA hB).le

/-- Preimage of a Minkowski sum under a linear map when the first summand lies in the range:
`f ⁻¹' (B + C) = f ⁻¹' B + f ⁻¹' C`. -/
theorem preimage_add_eq_of_subset_range {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ₗ[ℝ] F) {B C : Set F} (hB : B ⊆ Set.range f) :
    f ⁻¹' (B + C) = f ⁻¹' B + f ⁻¹' C := by
  ext x
  simp only [Set.mem_preimage, Set.mem_add]
  refine ⟨fun ⟨b, hb, c, hc, hbc⟩ ↦ ?_, fun ⟨x₁, hx₁, x₂, hx₂, h⟩ ↦
    ⟨f x₁, hx₁, f x₂, hx₂, h ▸ (map_add f x₁ x₂).symm⟩⟩
  obtain ⟨x₁, rfl⟩ := hB hb
  refine ⟨x₁, hb, x - x₁, ?_, add_sub_cancel x₁ x⟩
  have hfx : f (x - x₁) = c := by rw [map_sub, ← hbc, add_sub_cancel_left]
  exact hfx ▸ hc

/-- Ascending-chain characterization over `ℝ`: for a monotone sequence `A : ℕ → Set E` of finite
submodule unions in a finite-dimensional real vector space `E`, the countable union `⋃ k : ℕ, A k`
is a finite submodule union if and only if the sequence eventually stabilizes. -/
theorem isFiniteSubmoduleUnion_iUnion_nat_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    [Module.Finite ℝ E] {A : ℕ → Set E}
    (hA : ∀ k, IsFiniteSubmoduleUnion (A k)) (hmono : Monotone A) :
    IsFiniteSubmoduleUnion (⋃ k : ℕ, A k) ↔ ∃ N : ℕ, ∀ k ≥ N, A k = A N := by
  constructor
  · rintro ⟨c, W, hW⟩
    choose m U hU using hA
    have hcov : ∀ i : Fin c, (W i : Set E) ⊆ ⋃ p : Σ k : ℕ, Fin (m k), (U p.1 p.2 : Set E) := by
      intro i x hx
      have hxU : x ∈ ⋃ k : ℕ, A k := hW ▸ Set.mem_iUnion.mpr ⟨i, hx⟩
      obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hxU
      rw [hU k] at hxk
      obtain ⟨j, hxj⟩ := Set.mem_iUnion.mp hxk
      exact Set.mem_iUnion.mpr ⟨⟨k, j⟩, hxj⟩
    choose p hp using fun i ↦ exists_le_of_subset_iUnion_countable (hcov i)
    let N : ℕ := Finset.univ.sup fun i : Fin c ↦ (p i).1
    have hUN : (⋃ k : ℕ, A k) ⊆ A N := by
      rw [hW]
      refine Set.iUnion_subset fun i ↦ ?_
      have hWi : (W i : Set E) ⊆ A (p i).1 := by
        rw [hU (p i).1]
        exact (SetLike.coe_subset_coe.mpr (hp i)).trans
          (Set.subset_iUnion (fun j ↦ (U (p i).1 j : Set E)) (p i).2)
      have hleN : (p i).1 ≤ N := Finset.le_sup (f := fun j : Fin c ↦ (p j).1) (Finset.mem_univ i)
      exact hWi.trans (hmono hleN)
    exact ⟨N, fun k hk ↦ Set.Subset.antisymm ((Set.subset_iUnion A k).trans hUN) (hmono hk)⟩
  · rintro ⟨N, hN⟩
    have heq : (⋃ k : ℕ, A k) = A N := by
      refine Set.Subset.antisymm (Set.iUnion_subset fun k ↦ ?_) (Set.subset_iUnion A N)
      rcases le_or_gt k N with hle | hgt
      · exact hmono hle
      · exact (hN k hgt.le).le
    exact heq ▸ hA N

/-- Ascending-chain characterization for finite subspace arrangements in `Fin n → ℝ`: the union
`⋃ k : ℕ, A k` of a monotone sequence of finite subspace arrangements is a finite subspace
arrangement if and only if the sequence eventually stabilizes. -/
theorem isFiniteSubspaceArrangement_iUnion_nat_iff {n : ℕ} {A : ℕ → Set (Fin n → ℝ)}
    (hA : ∀ k, IsFiniteSubspaceArrangement (A k)) (hmono : Monotone A) :
    IsFiniteSubspaceArrangement (⋃ k : ℕ, A k) ↔ ∃ N : ℕ, ∀ k ≥ N, A k = A N :=
  isFiniteSubmoduleUnion_iUnion_nat_iff hA hmono

end ClosureAndChains

end Papers.arxiv_2403_20294

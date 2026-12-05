module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ricardo Fraiman, Leonardo Moreno, Thomas
   Ransford, "A Cramér–Wold theorem for mixtures", arXiv:2410.22038 (arXiv:2410.22038v2),
   https://arxiv.org/abs/2410.22038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Order.RelIso.Basic

import PaperLib.Analysis.Analytic.ZeroSet
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Symmetric-Matrix Uniqueness Sets and Strong SM-Uniqueness Sets

This module formalizes symmetric-matrix uniqueness sets (sm-uniqueness sets) and strong
sm-uniqueness sets in $\mathbb{R}^d$, their quadratic upper-triangular lift characterization,
and the topological and measure-theoretic genericity of strong sm-uniqueness tuples in Lean with
standard axioms.

## Main declarations

* `Papers.«arxiv-2410.22038».symMatrixDim`: the dimension `(d ^ 2 + d) / 2` of the space of real
  `d × d` symmetric matrices, with `two_mul_symMatrixDim` and `card_upperTriIndices`.
* `Papers.«arxiv-2410.22038».IsSMUniquenessSet`: symmetric-matrix uniqueness sets in
  `EuclideanSpace ℝ (Fin d)`, with `inner_toEuclideanLin_eq_dotProduct` and
  `isSMUniquenessSet_iff_inner_toEuclideanLin`.
* `Papers.«arxiv-2410.22038».IsStrongSMUniquenessSet`: strong symmetric-matrix uniqueness sets in
  `EuclideanSpace ℝ (Fin d)`, formulated via `Set.encard` to avoid `Set.ncard` truncation on
  infinite sets, together with `isStrongSMUniquenessSet_iff_ncard`.
* `Papers.«arxiv-2410.22038».upperTriIndexEquiv`, `Papers.«arxiv-2410.22038».upperTriLift`,
  `Papers.«arxiv-2410.22038».upperTriBlockMatrix`, `Papers.«arxiv-2410.22038».symMatrixLinearEquiv`:
  the upper-triangular quadratic lift `x̂` and its duality with real symmetric `d × d` matrices.
* `Papers.«arxiv-2410.22038».isSMUniquenessSet_iff_span_upperTriLift_eq_top`,
  `Papers.«arxiv-2410.22038».encard_ge_symMatrixDim_of_isSMUniquenessSet`,
  `Papers.«arxiv-2410.22038».span_eq_top_of_isSMUniquenessSet`,
  `Papers.«arxiv-2410.22038».isSMUniquenessSet_stdSMUniquenessSet`: span characterization,
  cardinality lower bound `(d ^ 2 + d) / 2`, ambient spanning property, and the canonical
  `{e_i + e_j | i ≤ j}` witness.
* `Papers.«arxiv-2410.22038».isSMUniquenessSet_range_iff_linearIndependent`,
  `Papers.«arxiv-2410.22038».isSMUniquenessSet_range_iff_det_ne_zero`: linear-independence and
  determinant criteria for `D`-element tuples.
* `Papers.«arxiv-2410.22038».zero_notMem_of_isStrongSMUniquenessSet`,
  `Papers.«arxiv-2410.22038».eq_of_span_singleton_eq_of_isStrongSMUniquenessSet`,
  `Papers.«arxiv-2410.22038».isSMUniquenessSet_of_three_pairwise_linearIndependent_fin_two`,
  `Papers.«arxiv-2410.22038».isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear`:
  non-collinearity properties and the planar three-vector criterion.
* `Papers.«arxiv-2410.22038».strongSMUniquenessTupleSet`,
  `Papers.«arxiv-2410.22038».distinctStrongSMUniquenessTupleSet`,
  `Papers.«arxiv-2410.22038».isOpen_distinctStrongSMUniquenessTupleSet`,
  `Papers.«arxiv-2410.22038».volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero`,
  `Papers.«arxiv-2410.22038».volume_compl_strongSMUniquenessTupleSet_eq_zero`,
  `Papers.«arxiv-2410.22038».exists_strongSMUniquenessSet_encard_eq`: unconditional conullness of
  strong sm-uniqueness tuples, openness and conullness of pairwise-distinct strong sm-uniqueness
  tuples, and existence of finite strong sm-uniqueness sets of every cardinality `k ≥ D`.
* `Papers.«arxiv-2410.22038».not_isOpen_strongSMUniquenessTupleSet_two_four`,
  `Papers.«arxiv-2410.22038».not_isOpen_encard_ge_and_strongSMUniquenessTupleSet_two_four`:
  counterexample showing that the literal tuple set `V` in `arXiv:2410.22038v2` fails to be open
  when repeated coordinates collide (`d = 2`, `k = 4`).

## Source correspondence

* Section 4.2 (`arXiv_R1.tex`, lines 461–475) and Section 1.2 (lines 181–186):
  `symMatrixDim`, `IsSMUniquenessSet`, `IsStrongSMUniquenessSet`,
  `encard_ge_symMatrixDim_of_isSMUniquenessSet`, `span_eq_top_of_isSMUniquenessSet`,
  `stdSMUniquenessSet`, `isSMUniquenessSet_stdSMUniquenessSet`.
* Section 4.4 (`\label{S:strongsmu}`, lines 554–609):
  - Lemma 4.4 (`\label{L:smu}`, lines 584–595):
    `isSMUniquenessSet_range_iff_linearIndependent`, `isSMUniquenessSet_range_iff_det_ne_zero`.
  - Theorem 4.3 (`\label{T:ssmu}`, lines 561–608):
    `volume_compl_strongSMUniquenessTupleSet_eq_zero`,
    `distinctStrongSMUniquenessTupleSet_eq_compl`,
    `isOpen_distinctStrongSMUniquenessTupleSet`,
    `volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero`,
    `exists_strongSMUniquenessSet_encard_eq`.
* Section 4.5 (lines 666–670):
  `isSMUniquenessSet_of_three_pairwise_linearIndependent_fin_two`,
  `isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2410_22038

/-! ### Dimension `(d ^ 2 + d) / 2` of real symmetric matrices -/

/-- Number of degrees of freedom `(d ^ 2 + d) / 2` of a real `d × d` symmetric matrix. -/
def symMatrixDim (d : ℕ) : ℕ :=
  (d ^ 2 + d) / 2

theorem symMatrixDim_def (d : ℕ) : symMatrixDim d = (d ^ 2 + d) / 2 := by
  rfl

@[simp, grind =]
theorem symMatrixDim_zero : symMatrixDim 0 = 0 := by
  rfl

@[simp, grind =]
theorem symMatrixDim_one : symMatrixDim 1 = 1 := by
  rfl

@[simp, grind =]
theorem symMatrixDim_two : symMatrixDim 2 = 3 := by
  rfl

private theorem symMatrixDim_succ (d : ℕ) : symMatrixDim (d + 1) = symMatrixDim d + (d + 1) := by
  have h : (d + 1) ^ 2 + (d + 1) = (d ^ 2 + d) + 2 * (d + 1) := by ring
  rw [symMatrixDim_def, symMatrixDim_def, h]
  exact Nat.add_mul_div_left (d ^ 2 + d) (d + 1) (by omega)

/-- Twice the symmetric-matrix dimension `symMatrixDim d` equals `d ^ 2 + d`. -/
theorem two_mul_symMatrixDim (d : ℕ) : 2 * symMatrixDim d = d ^ 2 + d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [symMatrixDim_succ, Nat.mul_add, ih]
    ring

private theorem symMatrixDim_mono : Monotone symMatrixDim :=
  monotone_nat_of_le_succ fun d ↦ by
    rw [symMatrixDim_succ]
    omega

/-- For `1 ≤ d`, `symMatrixDim d` is at least `1`. -/
theorem symMatrixDim_pos {d : ℕ} (hd : 1 ≤ d) : 1 ≤ symMatrixDim d :=
  symMatrixDim_one ▸ symMatrixDim_mono hd

private theorem three_le_symMatrixDim {d : ℕ} (hd : 2 ≤ d) : 3 ≤ symMatrixDim d :=
  symMatrixDim_two ▸ symMatrixDim_mono hd

private theorem symMatrixDim_sub_one_eq {d : ℕ} (hd : 1 ≤ d) :
    symMatrixDim d - 1 = (d ^ 2 + d - 2) / 2 := by
  have htwo := two_mul_symMatrixDim d
  have hpos := symMatrixDim_pos hd
  omega

private lemma upperTri_swap (d : ℕ) :
    Finset.image Prod.swap (Finset.univ.filter fun p : Fin d × Fin d ↦ p.1 ≤ p.2) =
      Finset.univ.filter fun p : Fin d × Fin d ↦ p.2 ≤ p.1 := by
  ext ⟨i, j⟩
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun ⟨a, b, hab, hb, ha⟩ ↦ ha ▸ hb ▸ hab, fun hji ↦ ⟨j, i, hji, rfl, rfl⟩⟩

/-- The number of upper-triangular index pairs `(i, j)` in `Fin d × Fin d` with `i ≤ j` equals
`symMatrixDim d`. -/
theorem card_upperTriIndices (d : ℕ) :
    Fintype.card {p : Fin d × Fin d // p.1 ≤ p.2} = symMatrixDim d := by
  let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hL_card : L.card = U.card := by
    dsimp only [U, L]
    rw [← upperTri_swap d, Finset.card_image_of_injective _ Prod.swap_injective]
  have hunion : U ∪ L = Finset.univ := by ext ⟨i, j⟩; simp [U, L, le_total]
  have hinter : U ∩ L = Finset.image (fun i : Fin d ↦ (i, i)) Finset.univ := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, Prod.mk.injEq, ← le_antisymm_iff]
    exact ⟨fun hij ↦ ⟨i, rfl, hij⟩, fun ⟨k, hk1, hk2⟩ ↦ hk1 ▸ hk2 ▸ rfl⟩
  have hunion_card : (U ∪ L).card = d ^ 2 := by
    rw [hunion, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
  have hinter_card : (U ∩ L).card = d := by
    rw [hinter, Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hsum := Finset.card_union_add_card_inter U L
  rw [hunion_card, hinter_card, hL_card, ← two_mul_symMatrixDim d] at hsum
  have hU : U.card = symMatrixDim d := by omega
  simpa [U, Fintype.card_subtype] using hU

/-! ### Symmetric-matrix uniqueness sets and strong sm-uniqueness sets -/

/-- A set `S` of vectors in `ℝ^d` is a *symmetric-matrix uniqueness set* (*sm-uniqueness set*) if
the zero matrix is the only real symmetric `d × d` matrix `A` satisfying `xᵀ A x = 0` for all
`x ∈ S`. -/
def IsSMUniquenessSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm →
    (∀ x ∈ S, dotProduct x.ofLp (A.mulVec x.ofLp) = 0) → A = 0

theorem isSMUniquenessSet_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsSMUniquenessSet S =
      (∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm →
        (∀ x ∈ S, dotProduct x.ofLp (A.mulVec x.ofLp) = 0) → A = 0) := by
  rfl

@[simp, grind =]
theorem isSMUniquenessSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSMUniquenessSet S ↔
      ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm →
        (∀ x ∈ S, dotProduct x.ofLp (A.mulVec x.ofLp) = 0) → A = 0 := by
  rfl

/-- Euclidean inner-product expression `⟪x, A x⟫_ℝ = xᵀ A x` for a `d × d` real matrix `A`. -/
theorem inner_toEuclideanLin_eq_dotProduct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, A.toEuclideanLin x⟫_ℝ = dotProduct x.ofLp (A.mulVec x.ofLp) := by
  simp [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- Inner-product reformulation of `IsSMUniquenessSet` via `Matrix.toEuclideanLin`. -/
theorem isSMUniquenessSet_iff_inner_toEuclideanLin {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSMUniquenessSet S ↔
      ∀ A : Matrix (Fin d) (Fin d) ℝ, A.IsSymm →
        (∀ x ∈ S, ⟪x, A.toEuclideanLin x⟫_ℝ = 0) → A = 0 := by
  simp_rw [isSMUniquenessSet_iff, inner_toEuclideanLin_eq_dotProduct]

/-- Any superset of an sm-uniqueness set is an sm-uniqueness set. -/
theorem IsSMUniquenessSet.mono {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hST : S ⊆ T) (hS : IsSMUniquenessSet S) : IsSMUniquenessSet T :=
  fun A hA hT ↦ hS A hA fun x hx ↦ hT x (hST hx)

private lemma dotProduct_smul_mulVec_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    dotProduct (c • x).ofLp (A.mulVec (c • x).ofLp) =
      c ^ 2 * dotProduct x.ofLp (A.mulVec x.ofLp) := by
  change dotProduct (c • x.ofLp) (A.mulVec (c • x.ofLp)) =
    c ^ 2 * dotProduct x.ofLp (A.mulVec x.ofLp)
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Removing `0` does not change whether a set is an sm-uniqueness set. -/
theorem isSMUniquenessSet_diff_zero_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSMUniquenessSet (S \ {0}) ↔ IsSMUniquenessSet S := by
  refine ⟨fun h ↦ h.mono sdiff_subset, fun h A hA h0 ↦ h A hA fun x hx ↦ ?_⟩
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · exact h0 x ⟨hx, hx0⟩

/-- Nonzero uniform scalar multiplication preserves `IsSMUniquenessSet`. -/
theorem isSMUniquenessSet_image_smul_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {c : ℝ} (hc : c ≠ 0) :
    IsSMUniquenessSet ((c • ·) '' S) ↔ IsSMUniquenessSet S := by
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  constructor
  · intro h A hA hS
    refine h A hA ?_
    rintro _ ⟨x, hx, rfl⟩
    rw [dotProduct_smul_mulVec_smul, hS x hx, mul_zero]
  · intro h A hA himg
    refine h A hA fun x hx ↦ ?_
    have hcx := himg (c • x) (mem_image_of_mem _ hx)
    rw [dotProduct_smul_mulVec_smul] at hcx
    exact (mul_eq_zero.mp hcx).resolve_left hc2

/-- `IsSMUniquenessSet` depends only on the lines spanned by nonzero vectors in `S`: if every
nonzero vector in an sm-uniqueness set `S` lies in the line spanned by some vector of `T`, then `T`
is an sm-uniqueness set. -/
theorem IsSMUniquenessSet.of_span_subset {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsSMUniquenessSet S)
    (hlines : ∀ x ∈ S, x ≠ 0 →
      ∃ y ∈ T, (ℝ ∙ x : Submodule ℝ (EuclideanSpace ℝ (Fin d))) ≤ (ℝ ∙ y)) :
    IsSMUniquenessSet T := by
  intro A hA hT
  refine hS A hA fun x hx ↦ ?_
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · obtain ⟨y, hyT, hxy⟩ := hlines x hx hx0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hxy (Submodule.mem_span_singleton_self x))
    rw [dotProduct_smul_mulVec_smul, hT y hyT, mul_zero]

/-- A set `S` of vectors in `ℝ^d` is a *strong sm-uniqueness set* if every subset `T ⊆ S` of
cardinality `(d ^ 2 + d) / 2` is an sm-uniqueness set. -/
def IsStrongSMUniquenessSet {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ T ⊆ S, T.encard = (symMatrixDim d : ENat) → IsSMUniquenessSet T

theorem isStrongSMUniquenessSet_def {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) :
    IsStrongSMUniquenessSet S =
      (∀ T ⊆ S, T.encard = (symMatrixDim d : ENat) → IsSMUniquenessSet T) := by
  rfl

@[simp, grind =]
theorem isStrongSMUniquenessSet_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsStrongSMUniquenessSet S ↔
      ∀ T ⊆ S, T.encard = (symMatrixDim d : ENat) → IsSMUniquenessSet T := by
  rfl

/-- Characterization of `IsStrongSMUniquenessSet` using `Set.ncard` on finite subsets. -/
theorem isStrongSMUniquenessSet_iff_ncard {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsStrongSMUniquenessSet S ↔
      ∀ T ⊆ S, T.Finite → T.ncard = symMatrixDim d → IsSMUniquenessSet T := by
  constructor
  · intro h T hTS hTfin hTncard
    exact h T hTS (by rw [← hTfin.cast_ncard_eq, hTncard])
  · intro h T hTS hTencard
    have hTfin : T.Finite := finite_of_encard_eq_coe hTencard
    refine h T hTS hTfin ?_
    exact Nat.cast_injective (R := ENat) (hTfin.cast_ncard_eq.trans hTencard)

/-- Any subset of a strong sm-uniqueness set is a strong sm-uniqueness set. -/
theorem IsStrongSMUniquenessSet.mono {d : ℕ} {S T : Set (EuclideanSpace ℝ (Fin d))}
    (hST : S ⊆ T) (hT : IsStrongSMUniquenessSet T) : IsStrongSMUniquenessSet S :=
  fun U hUS hUcard ↦ hT U (hUS.trans hST) hUcard

/-- Every strong sm-uniqueness set of cardinality at least `(d ^ 2 + d) / 2` is an sm-uniqueness
set. -/
theorem IsStrongSMUniquenessSet.isSMUniquenessSet {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hcard : (symMatrixDim d : ENat) ≤ S.encard) (hS : IsStrongSMUniquenessSet S) :
    IsSMUniquenessSet S := by
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_encard_eq hcard
  exact (hS T hTS hTcard).mono hTS

private lemma encard_biUnion_finset_le {α ι : Type*} (s : Finset ι) (f : ι → Set α) :
    (⋃ i ∈ s, f i).encard ≤ ∑ i ∈ s, (f i).encard := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (encard_union_le _ _).trans (add_le_add_right ih _)

/-- Pigeonhole principle for strong sm-uniqueness sets: if `S` is a strong sm-uniqueness set of
cardinality at least `n * (symMatrixDim d - 1) + 1` (with `1 ≤ d`) covered by `n` sets `P i`,
then at least one intersection `S ∩ P i` is an sm-uniqueness set. -/
theorem IsStrongSMUniquenessSet.exists_inter_isSMUniquenessSet {d n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} {P : Fin n → Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hS : IsStrongSMUniquenessSet S)
    (hcard : ((n * (symMatrixDim d - 1) + 1 : ℕ) : ENat) ≤ S.encard)
    (hcov : S ⊆ ⋃ i : Fin n, P i) :
    ∃ i : Fin n, IsSMUniquenessSet (S ∩ P i) := by
  by_contra! hnone
  have hD : 1 ≤ symMatrixDim d := symMatrixDim_pos hd
  have hlt : ∀ i : Fin n, (S ∩ P i).encard ≤ ((symMatrixDim d - 1 : ℕ) : ENat) := by
    intro i
    by_contra! hge
    have hge' : (symMatrixDim d : ENat) ≤ (S ∩ P i).encard := by
      have h1 : ((symMatrixDim d - 1 : ℕ) : ENat) + 1 ≤ (S ∩ P i).encard :=
        Order.add_one_le_of_lt hge
      have h2 : ((symMatrixDim d - 1 : ℕ) : ENat) + 1 = (symMatrixDim d : ENat) := by
        norm_cast
        omega
      rwa [h2] at h1
    exact hnone i ((hS.mono inter_subset_left).isSMUniquenessSet hge')
  have hsub : S ⊆ ⋃ i ∈ (Finset.univ : Finset (Fin n)), S ∩ P i := fun x hx ↦ by
    rcases mem_iUnion.mp (hcov hx) with ⟨i, hxi⟩
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_univ i, hx, hxi⟩
  have hbound : S.encard ≤ ((n * (symMatrixDim d - 1) : ℕ) : ENat) := by
    calc
      S.encard ≤ (⋃ i ∈ (Finset.univ : Finset (Fin n)), S ∩ P i).encard := encard_mono hsub
      _ ≤ ∑ i : Fin n, (S ∩ P i).encard := encard_biUnion_finset_le Finset.univ _
      _ ≤ ∑ _i : Fin n, ((symMatrixDim d - 1 : ℕ) : ENat) := Finset.sum_le_sum fun i _ ↦ hlt i
      _ = ((n * (symMatrixDim d - 1) : ℕ) : ENat) := by simp
  have hcontra : ((n * (symMatrixDim d - 1) + 1 : ℕ) : ENat) ≤
      ((n * (symMatrixDim d - 1) : ℕ) : ENat) := hcard.trans hbound
  exact absurd (Nat.cast_le.mp hcontra) (by omega)

/-! ### Upper-triangular quadratic lift `x̂`, symmetric-matrix duality, and determinant criterion -/

/-- Canonical equivalence between upper-triangular matrix index pairs `{(i, j) | i ≤ j}` in
`Fin d × Fin d` and `Fin (symMatrixDim d)`. -/
noncomputable def upperTriIndexEquiv (d : ℕ) :
    {p : Fin d × Fin d // p.1 ≤ p.2} ≃ Fin (symMatrixDim d) :=
  Fintype.equivOfCardEq ((card_upperTriIndices d).trans (Fintype.card_fin (symMatrixDim d)).symm)

/-- Upper-triangular quadratic lift `x̂ ∈ ℝ^D` (`D = (d ^ 2 + d) / 2`) of `x ∈ ℝ^d`, with entries
`x_i x_j` indexed by `i ≤ j` via `upperTriIndexEquiv d`. -/
noncomputable def upperTriLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    Fin (symMatrixDim d) → ℝ :=
  fun k ↦
    let p := (upperTriIndexEquiv d).symm k
    x p.1.1 * x p.1.2

theorem upperTriLift_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    upperTriLift x = fun k ↦
      let p := (upperTriIndexEquiv d).symm k
      x p.1.1 * x p.1.2 := by
  rfl

@[simp, grind =]
theorem upperTriLift_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin (symMatrixDim d)) :
    upperTriLift x k =
      x ((upperTriIndexEquiv d).symm k).1.1 * x ((upperTriIndexEquiv d).symm k).1.2 := by
  rfl

@[simp]
theorem upperTriLift_zero {d : ℕ} :
    upperTriLift (0 : EuclideanSpace ℝ (Fin d)) = 0 := by
  ext k
  simp

private theorem upperTriLift_smul {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    upperTriLift (c • x) = (c ^ 2) • upperTriLift x := by
  ext k
  simp only [upperTriLift_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- The `D × D` matrix `(x̂₁ | x̂₂ | ⋯ | x̂_D)` whose columns are the upper-triangular lifts
`upperTriLift (x c)`. -/
noncomputable def upperTriBlockMatrix {d : ℕ}
    (x : Fin (symMatrixDim d) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin (symMatrixDim d)) (Fin (symMatrixDim d)) ℝ :=
  Matrix.of fun r c ↦ upperTriLift (x c) r

theorem upperTriBlockMatrix_def {d : ℕ}
    (x : Fin (symMatrixDim d) → EuclideanSpace ℝ (Fin d)) :
    upperTriBlockMatrix x = Matrix.of fun r c ↦ upperTriLift (x c) r := by
  rfl

@[simp, grind =]
theorem upperTriBlockMatrix_apply {d : ℕ}
    (x : Fin (symMatrixDim d) → EuclideanSpace ℝ (Fin d))
    (r c : Fin (symMatrixDim d)) :
    upperTriBlockMatrix x r c = upperTriLift (x c) r := by
  rfl

/-- Submodule of real symmetric `d × d` matrices inside `Matrix (Fin d) (Fin d) ℝ`. -/
def symMatrixSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | A.IsSymm}
  add_mem' hA hB := hA.add hB
  zero_mem' := Matrix.isSymm_zero
  smul_mem' c _ hA := hA.smul c

@[simp, grind =]
theorem mem_symMatrixSubmodule_iff {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} :
    A ∈ symMatrixSubmodule d ↔ A.IsSymm := by
  rfl

/-- Weighted upper-triangular coordinate vector of a `d × d` matrix `A`, scaling off-diagonal
entries `i < j` by `2` so that its Euclidean dot product with `upperTriLift x` equals `xᵀ A x` for
symmetric `A`. -/
noncomputable def symToUpperTri {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    Fin (symMatrixDim d) → ℝ :=
  fun k ↦
    let p := (upperTriIndexEquiv d).symm k
    (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * A p.1.1 p.1.2

@[simp, grind =]
theorem symToUpperTri_apply {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (k : Fin (symMatrixDim d)) :
    symToUpperTri A k =
      (if ((upperTriIndexEquiv d).symm k).1.1 = ((upperTriIndexEquiv d).symm k).1.2
        then (1 : ℝ) else 2) *
        A ((upperTriIndexEquiv d).symm k).1.1 ((upperTriIndexEquiv d).symm k).1.2 := by
  rfl

/-- Reconstruction of a real symmetric `d × d` matrix from its weighted upper-triangular coordinate
vector. -/
private noncomputable def upperTriToSym {d : ℕ} (w : Fin (symMatrixDim d) → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦
    (if i = j then (1 : ℝ) else 1 / 2) *
      w (upperTriIndexEquiv d ⟨(min i j, max i j), min_le_max⟩)

private lemma isSymm_upperTriToSym {d : ℕ} (w : Fin (symMatrixDim d) → ℝ) :
    (upperTriToSym w).IsSymm := by
  refine Matrix.IsSymm.ext fun i j ↦ ?_
  simp only [upperTriToSym, Matrix.of_apply, min_comm j i, max_comm j i]
  by_cases hij : i = j
  · subst hij
    rfl
  · have hji : j ≠ i := Ne.symm hij
    simp [hij, hji]

private lemma symToUpperTri_upperTriToSym {d : ℕ} (w : Fin (symMatrixDim d) → ℝ) :
    symToUpperTri (upperTriToSym w) = w := by
  ext k
  set p := (upperTriIndexEquiv d).symm k with hp
  have hpair : (⟨(min p.1.1 p.1.2, max p.1.1 p.1.2), min_le_max⟩ :
      {q : Fin d × Fin d // q.1 ≤ q.2}) = p := by
    ext <;> simp [min_eq_left p.2, max_eq_right p.2]
  have hk : upperTriIndexEquiv d ⟨(min p.1.1 p.1.2, max p.1.1 p.1.2), min_le_max⟩ = k := by
    rw [hpair, hp, Equiv.apply_symm_apply]
  simp only [symToUpperTri_apply, ← hp, upperTriToSym, Matrix.of_apply, hk]
  split_ifs <;> ring

private lemma upperTriToSym_symToUpperTri {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) : upperTriToSym (symToUpperTri A) = A := by
  ext i j
  simp only [upperTriToSym, Matrix.of_apply, symToUpperTri_apply, Equiv.symm_apply_apply]
  rcases le_total i j with hij | hji
  · simp only [min_eq_left hij, max_eq_right hij]
    split_ifs <;> ring
  · simp only [min_eq_right hji, max_eq_left hji]
    by_cases heq : i = j
    · subst heq
      simp
    · have hne' : j ≠ i := Ne.symm heq
      simp only [heq, hne', ↓reduceIte, hA.apply i j]
      ring

/-- Linear isomorphism between the submodule `symMatrixSubmodule d` of real symmetric `d × d`
matrices and `Fin (symMatrixDim d) → ℝ` via weighted upper-triangular coordinates. -/
noncomputable def symMatrixLinearEquiv (d : ℕ) :
    symMatrixSubmodule d ≃ₗ[ℝ] (Fin (symMatrixDim d) → ℝ) where
  toFun A := symToUpperTri A.1
  map_add' A B := by
    ext k
    change symToUpperTri (A.1 + B.1) k = symToUpperTri A.1 k + symToUpperTri B.1 k
    simp only [Matrix.add_apply, symToUpperTri_apply]
    ring
  map_smul' c A := by
    ext k
    change symToUpperTri (c • A.1) k = c * symToUpperTri A.1 k
    simp only [Matrix.smul_apply, symToUpperTri_apply, smul_eq_mul]
    ring
  invFun w := ⟨upperTriToSym w, isSymm_upperTriToSym w⟩
  left_inv A := Subtype.ext (upperTriToSym_symToUpperTri A.2)
  right_inv w := symToUpperTri_upperTriToSym w

@[simp]
theorem symMatrixLinearEquiv_apply {d : ℕ} (A : symMatrixSubmodule d) :
    symMatrixLinearEquiv d A = symToUpperTri A.1 := by
  rfl

/-- Quadratic-form duality: for any symmetric `d × d` matrix `A` and `x ∈ ℝ^d`, `xᵀ A x` equals the
Euclidean dot product of `symToUpperTri A` and `upperTriLift x`. -/
theorem dotProduct_mulVec_eq_sum_symToUpperTri_mul_upperTriLift {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    dotProduct x.ofLp (A.mulVec x.ofLp) =
      ∑ k : Fin (symMatrixDim d), symToUpperTri A k * upperTriLift x k := by
  let f : Fin d × Fin d → ℝ := fun p ↦ A p.1 p.2 * (x p.1 * x p.2)
  let U : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.1 ≤ p.2
  let L : Finset (Fin d × Fin d) := Finset.univ.filter fun p ↦ p.2 ≤ p.1
  have hquad : dotProduct x.ofLp (A.mulVec x.ofLp) = ∑ p : Fin d × Fin d, f p := by
    simp only [dotProduct, Matrix.mulVec, f, Finset.mul_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hunion : U ∪ L = Finset.univ := by ext ⟨i, j⟩; simp [U, L, le_total]
  have hinter : U ∩ L = U.filter (fun p ↦ p.1 = p.2) := by
    ext ⟨i, j⟩
    simp only [U, L, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, le_antisymm h1 h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.ge⟩⟩
  have hsumL : ∑ p ∈ L, f p = ∑ p ∈ U, f p := by
    dsimp only [U, L]
    rw [← upperTri_swap d, Finset.sum_image (fun a _ b _ h ↦ Prod.swap_injective h)]
    refine Finset.sum_congr rfl fun ⟨i, j⟩ _ ↦ ?_
    simp only [Prod.swap_prod_mk, f, hA.apply i j]
    ring
  have hsumInter : ∑ p ∈ U ∩ L, f p = ∑ p ∈ U, if p.1 = p.2 then f p else 0 := by
    rw [hinter, Finset.sum_filter]
  have hunion_inter := Finset.sum_union_inter (s₁ := U) (s₂ := L) (f := f)
  rw [hunion, hsumInter, hsumL] at hunion_inter
  have hU_eq : ∑ p : Fin d × Fin d, f p =
      ∑ p ∈ U, (if p.1 = p.2 then (1 : ℝ) else 2) * f p := by
    have hdiff : ∑ p : Fin d × Fin d, f p =
        (∑ p ∈ U, f p + ∑ p ∈ U, f p) - ∑ p ∈ U, (if p.1 = p.2 then f p else 0) := by
      linarith
    rw [hdiff, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  rw [hquad, hU_eq]
  have hsub : ∑ p ∈ U, (if p.1 = p.2 then (1 : ℝ) else 2) * f p =
      ∑ p : {p : Fin d × Fin d // p.1 ≤ p.2},
        (if p.1.1 = p.1.2 then (1 : ℝ) else 2) * f p.1 := by
    rw [← Finset.sum_coe_sort U]
    refine Fintype.sum_equiv
      (Equiv.subtypeEquivRight fun p ↦ by simp [U]) _ _ fun _ ↦ rfl
  rw [hsub, ← (upperTriIndexEquiv d).symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [symToUpperTri_apply, upperTriLift_apply, f]
  ring

private lemma exists_mem_ne_zero_of_submodule_ne_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {K : Submodule ℝ E} (hK : K ≠ ⊥) : ∃ u ∈ K, u ≠ 0 := by
  by_contra! hall
  exact hK ((Submodule.eq_bot_iff K).mpr hall)

/-- A subset `S ⊆ ℝ^d` is an sm-uniqueness set if and only if its quadratic lift `upperTriLift '' S`
spans `ℝ^D` (`D = symMatrixDim d`). -/
theorem isSMUniquenessSet_iff_span_upperTriLift_eq_top {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} :
    IsSMUniquenessSet S ↔ Submodule.span ℝ (upperTriLift '' S) = ⊤ := by
  let D := symMatrixDim d
  let e : (Fin D → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin D) :=
    (WithLp.linearEquiv 2 ℝ (Fin D → ℝ)).symm
  constructor
  · intro hS
    by_contra hne
    let K : Submodule ℝ (EuclideanSpace ℝ (Fin D)) :=
      Submodule.map e.toLinearMap (Submodule.span ℝ (upperTriLift '' S))
    have hK_ne_top : K ≠ ⊤ := by
      intro htop
      apply hne
      apply Submodule.map_injective_of_injective e.injective
      rw [Submodule.map_top, LinearEquiv.range]
      exact htop
    have horth_ne : Kᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hK_ne_top
    obtain ⟨u, hu_mem, hu_ne⟩ := exists_mem_ne_zero_of_submodule_ne_bot horth_ne
    let ASub : symMatrixSubmodule d := (symMatrixLinearEquiv d).symm u.ofLp
    have hASub_ne : ASub.1 ≠ 0 := by
      intro hA0
      apply hu_ne
      have hsub0 : ASub = 0 := Subtype.ext hA0
      have h0 : symMatrixLinearEquiv d ASub = 0 := by rw [hsub0, map_zero]
      have hu0 : u.ofLp = 0 := by simpa [ASub] using h0
      exact WithLp.ofLp_injective 2 hu0
    refine hASub_ne (hS ASub.1 ASub.2 fun x hx ↦ ?_)
    rw [dotProduct_mulVec_eq_sum_symToUpperTri_mul_upperTriLift ASub.2 x]
    have hcoeff : symToUpperTri ASub.1 = u.ofLp :=
      (symMatrixLinearEquiv d).apply_symm_apply u.ofLp
    rw [hcoeff]
    have hxK : e (upperTriLift x) ∈ K :=
      Submodule.mem_map_of_mem (Submodule.subset_span (mem_image_of_mem _ hx))
    have hinner : ⟪e (upperTriLift x), u⟫_ℝ = 0 := (Submodule.mem_orthogonal K u).mp hu_mem _ hxK
    simpa [e, PiLp.inner_apply, mul_comm] using hinner
  · intro hspan A hA hzero
    have hlin : ∀ v ∈ Submodule.span ℝ (upperTriLift '' S),
        dotProduct (symToUpperTri A) v = 0 := by
      let φ : (Fin D → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun v ↦ dotProduct (symToUpperTri A) v
          map_add' := fun u v ↦ dotProduct_add _ u v
          map_smul' := fun c v ↦ by simp [dotProduct_smul] }
      intro v hv
      have hle : Submodule.span ℝ (upperTriLift '' S) ≤ LinearMap.ker φ := by
        rw [Submodule.span_le]
        rintro _ ⟨x, hx, rfl⟩
        change ∑ k : Fin D, symToUpperTri A k * upperTriLift x k = 0
        rw [← dotProduct_mulVec_eq_sum_symToUpperTri_mul_upperTriLift hA x]
        exact hzero x hx
      exact hle hv
    have hself : dotProduct (symToUpperTri A) (symToUpperTri A) = 0 :=
      hlin _ (hspan ▸ Submodule.mem_top)
    have hcoord0 : symToUpperTri A = 0 := by
      ext k
      have hsum : ∑ i : Fin D, symToUpperTri A i * symToUpperTri A i = 0 := hself
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg _).mp hsum
      exact mul_self_eq_zero.mp (hall k (Finset.mem_univ k))
    have hA_sub : (⟨A, hA⟩ : symMatrixSubmodule d) = 0 :=
      (symMatrixLinearEquiv d).injective
        (by rw [symMatrixLinearEquiv_apply, map_zero]; exact hcoord0)
    exact congrArg Subtype.val hA_sub

/-- Every sm-uniqueness set in `ℝ^d` has cardinality at least `(d ^ 2 + d) / 2`. -/
theorem encard_ge_symMatrixDim_of_isSMUniquenessSet {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsSMUniquenessSet S) :
    (symMatrixDim d : ENat) ≤ S.encard := by
  classical
  by_contra! hlt
  have hfin : S.Finite := encard_lt_top_iff.mp (hlt.trans_le le_top)
  have himg_fin : (upperTriLift '' S).Finite := hfin.image upperTriLift
  let _ : Fintype ↑(upperTriLift '' S) := himg_fin.fintype
  have hspan : Submodule.span ℝ (upperTriLift '' S) = ⊤ :=
    isSMUniquenessSet_iff_span_upperTriLift_eq_top.mp hS
  have hdim : symMatrixDim d ≤ (upperTriLift '' S).toFinset.card := by
    calc
      symMatrixDim d = Module.finrank ℝ (Fin (symMatrixDim d) → ℝ) :=
        (Module.finrank_fin_fun ℝ).symm
      _ = Module.finrank ℝ (⊤ : Submodule ℝ (Fin (symMatrixDim d) → ℝ)) :=
        (finrank_top ℝ _).symm
      _ = Module.finrank ℝ (Submodule.span ℝ (upperTriLift '' S)) := by rw [hspan]
      _ ≤ (upperTriLift '' S).toFinset.card := finrank_span_le_card (upperTriLift '' S)
  have hencard_le : (symMatrixDim d : ENat) ≤ S.encard := by
    calc
      (symMatrixDim d : ENat) ≤ ((upperTriLift '' S).toFinset.card : ENat) :=
        Nat.cast_le.mpr hdim
      _ = (upperTriLift '' S).encard := (encard_eq_coe_toFinset_card (upperTriLift '' S)).symm
      _ ≤ S.encard := encard_image_le upperTriLift S
  exact not_lt_of_ge hencard_le hlt

/-- Any set of strictly fewer than `(d ^ 2 + d) / 2` vectors in `ℝ^d` fails to be an sm-uniqueness
set. -/
theorem not_isSMUniquenessSet_of_encard_lt {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hlt : S.encard < (symMatrixDim d : ENat)) : ¬ IsSMUniquenessSet S :=
  fun hS ↦ not_le_of_gt hlt (encard_ge_symMatrixDim_of_isSMUniquenessSet hS)

/-- Every sm-uniqueness set in `ℝ^d` spans `ℝ^d`. -/
theorem span_eq_top_of_isSMUniquenessSet {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS : IsSMUniquenessSet S) : Submodule.span ℝ S = ⊤ := by
  by_contra hne
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := Submodule.span ℝ S
  have horth_ne : Kᗮ ≠ ⊥ := mt Submodule.orthogonal_eq_bot_iff.mp hne
  obtain ⟨u, hu_mem, hu_ne⟩ := exists_mem_ne_zero_of_submodule_ne_bot horth_ne
  let A : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j ↦ u i * u j
  have hA_symm : A.IsSymm := Matrix.IsSymm.ext fun i j ↦ by simp [A, mul_comm]
  have hA_zero : A = 0 := by
    refine hS A hA_symm fun x hx ↦ ?_
    have hinner : ⟪x, u⟫_ℝ = 0 :=
      (Submodule.mem_orthogonal K u).mp hu_mem x (Submodule.subset_span hx)
    have hsum0 : ∑ i : Fin d, u i * x i = 0 := by
      simpa [PiLp.inner_apply] using hinner
    have hquad : dotProduct x.ofLp (A.mulVec x.ofLp) = (∑ i : Fin d, u i * x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, A, Matrix.of_apply, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad, hsum0, zero_pow (by omega)]
  apply hu_ne
  ext i
  have hii : u i * u i = 0 := by
    simpa [A] using congrFun (congrFun hA_zero i) i
  simpa using mul_self_eq_zero.mp hii

/-- Canonical `(d ^ 2 + d) / 2`-element symmetric-matrix uniqueness set
`{e_i + e_j | i ≤ j}` in `ℝ^d`. -/
noncomputable def stdSMUniquenessSet (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {EuclideanSpace.single p.1.1 (1 : ℝ) + EuclideanSpace.single p.1.2 (1 : ℝ) |
    p : {p : Fin d × Fin d // p.1 ≤ p.2}}

/-- The standard pairwise-sum basis set `{e_i + e_j | i ≤ j}` is an sm-uniqueness set in `ℝ^d`. -/
theorem isSMUniquenessSet_stdSMUniquenessSet (d : ℕ) :
    IsSMUniquenessSet (stdSMUniquenessSet d) := by
  intro A hA h0
  have hpair : ∀ {i j : Fin d}, i ≤ j → A i i + A i j + A j i + A j j = 0 := by
    intro i j hij
    have hmem : EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ) ∈
        stdSMUniquenessSet d := ⟨⟨(i, j), hij⟩, rfl⟩
    have hval := h0 _ hmem
    have hcalc : dotProduct
        (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)).ofLp
        (A.mulVec (EuclideanSpace.single i (1 : ℝ) + EuclideanSpace.single j (1 : ℝ)).ofLp) =
        A i i + A i j + A j i + A j j := by
      change dotProduct (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))
          (A.mulVec (Pi.single i (1 : ℝ) + Pi.single j (1 : ℝ))) =
          A i i + A i j + A j i + A j j
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add, single_dotProduct,
        Matrix.mulVec_single_one, Matrix.col_apply, one_mul]
      ring
    rwa [hcalc] at hval
  have hdiag : ∀ i : Fin d, A i i = 0 := fun i ↦ by
    have h := hpair (le_rfl : i ≤ i)
    linarith
  ext i j
  simp only [Matrix.zero_apply]
  rcases le_total i j with hij | hji
  · have h := hpair hij
    have hsym := hA.apply i j
    have hi := hdiag i
    have hj := hdiag j
    linarith
  · have h := hpair hji
    have hsym := hA.apply i j
    have hi := hdiag i
    have hj := hdiag j
    linarith

/-- The standard sm-uniqueness set `stdSMUniquenessSet d` has exact cardinality `symMatrixDim d`. -/
theorem encard_stdSMUniquenessSet (d : ℕ) :
    (stdSMUniquenessSet d).encard = (symMatrixDim d : ENat) := by
  refine le_antisymm ?_ (encard_ge_symMatrixDim_of_isSMUniquenessSet
    (isSMUniquenessSet_stdSMUniquenessSet d))
  let g : {p : Fin d × Fin d // p.1 ≤ p.2} → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ EuclideanSpace.single p.1.1 (1 : ℝ) + EuclideanSpace.single p.1.2 (1 : ℝ)
  have himg : stdSMUniquenessSet d = g '' Set.univ := by
    ext x
    simp [stdSMUniquenessSet, g]
  calc
    (stdSMUniquenessSet d).encard = (g '' Set.univ).encard := by rw [himg]
    _ ≤ (Set.univ : Set {p : Fin d × Fin d // p.1 ≤ p.2}).encard := encard_image_le g Set.univ
    _ = (symMatrixDim d : ENat) := by
      rw [encard_univ, ENat.card_eq_coe_fintype_card, card_upperTriIndices]

/-- Linear-independence criterion for `D`-element tuples: for `x : Fin (symMatrixDim d) → ℝ^d`,
`Set.range x` is an sm-uniqueness set if and only if the lifted vectors `upperTriLift (x j)` are
linearly independent over `ℝ`. -/
theorem isSMUniquenessSet_range_iff_linearIndependent {d : ℕ}
    (x : Fin (symMatrixDim d) → EuclideanSpace ℝ (Fin d)) :
    IsSMUniquenessSet (Set.range x) ↔
      LinearIndependent ℝ (fun j ↦ upperTriLift (x j)) := by
  rw [isSMUniquenessSet_iff_span_upperTriLift_eq_top, ← range_comp, Function.comp_def,
    linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
  constructor
  · intro htop
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · intro hfin
    exact Submodule.eq_top_of_finrank_eq (hfin.symm.trans (Module.finrank_fin_fun ℝ).symm)

/-- Determinant criterion for `D`-element tuples: `Set.range x` is an sm-uniqueness set if and only
if the `D × D` block matrix `upperTriBlockMatrix x = (x̂₁ | ⋯ | x̂_D)` has nonzero determinant. -/
theorem isSMUniquenessSet_range_iff_det_ne_zero {d : ℕ}
    (x : Fin (symMatrixDim d) → EuclideanSpace ℝ (Fin d)) :
    IsSMUniquenessSet (Set.range x) ↔ (upperTriBlockMatrix x).det ≠ 0 := by
  rw [isSMUniquenessSet_range_iff_linearIndependent]
  have hcol : (upperTriBlockMatrix x).col = fun j ↦ upperTriLift (x j) := rfl
  rw [← hcol, Matrix.linearIndependent_col_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero]

/-! ### Non-collinearity, line injectivity, and the planar three-vector criterion -/

/-- No strong sm-uniqueness set of cardinality at least `symMatrixDim d` (for `1 ≤ d`) contains the
zero vector. -/
theorem zero_notMem_of_isStrongSMUniquenessSet {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 1 ≤ d) (hS : IsStrongSMUniquenessSet S)
    (hcard : (symMatrixDim d : ENat) ≤ S.encard) :
    (0 : EuclideanSpace ℝ (Fin d)) ∉ S := by
  intro h0
  have hD : 1 ≤ symMatrixDim d := symMatrixDim_pos hd
  have hsplit : S = insert 0 (S \ {0}) := (insert_sdiff_singleton.trans (insert_eq_of_mem h0)).symm
  have h0notS : (0 : EuclideanSpace ℝ (Fin d)) ∉ S \ {0} := by simp
  have hcard' : ((symMatrixDim d - 1 : ℕ) : ENat) ≤ (S \ {0}).encard := by
    have h1 : ((symMatrixDim d - 1 : ℕ) : ENat) + 1 ≤ (S \ {0}).encard + 1 := by
      have hcast : ((symMatrixDim d - 1 : ℕ) : ENat) + 1 = (symMatrixDim d : ENat) := by
        norm_cast
        omega
      rw [hcast, ← encard_insert_of_notMem h0notS, ← hsplit]
      exact hcard
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp h1
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_encard_eq hcard'
  have h0not : (0 : EuclideanSpace ℝ (Fin d)) ∉ T' := fun hx ↦ h0notS (hT'sub hx)
  let T : Set (EuclideanSpace ℝ (Fin d)) := insert 0 T'
  have hTS : T ⊆ S := insert_subset h0 (hT'sub.trans sdiff_subset)
  have hTcard : T.encard = (symMatrixDim d : ENat) := by
    rw [encard_insert_of_notMem h0not, hT'card]
    norm_cast
    omega
  have hTsm : IsSMUniquenessSet T := hS T hTS hTcard
  have hTdiff : T \ {0} = T' := by
    simp [T, h0not]
  have hT'sm : IsSMUniquenessSet T' := hTdiff ▸ isSMUniquenessSet_diff_zero_iff.mpr hTsm
  refine not_isSMUniquenessSet_of_encard_lt ?_ hT'sm
  rw [hT'card]
  exact Nat.cast_lt.mpr (by omega)

private lemma exists_superset_pair_encard_eq {α : Type*} {S : Set α} {x y : α} {m : ℕ}
    (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (hm : 2 ≤ m) (hcard : (m : ENat) ≤ S.encard) :
    ∃ T ⊆ S, x ∈ T ∧ y ∈ T ∧ T.encard = (m : ENat) ∧
      (T \ {x}).encard = ((m - 1 : ℕ) : ENat) := by
  let S' : Set α := S \ {x, y}
  have hxnot : x ∉ insert y S' := by simp [S', hxy]
  have hynot : y ∉ S' := by simp [S']
  have hS_eq : insert x (insert y S') = S := by
    ext z
    simp only [S', mem_insert_iff, Set.mem_sdiff, mem_singleton_iff]
    by_cases hzx : z = x
    · subst hzx; simp [hx]
    · by_cases hzy : z = y
      · subst hzy; simp [hy]
      · simp [hzx, hzy]
  have hcardS' : ((m - 2 : ℕ) : ENat) ≤ S'.encard := by
    have h1 : ((m - 2 : ℕ) : ENat) + 1 + 1 ≤ S'.encard + 1 + 1 := by
      have hcast : ((m - 2 : ℕ) : ENat) + 1 + 1 = (m : ENat) := by norm_cast; omega
      rw [hcast, ← encard_insert_of_notMem hynot, ← encard_insert_of_notMem hxnot, hS_eq]
      exact hcard
    exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp
      ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h1)
  obtain ⟨T', hT'sub, hT'card⟩ := exists_subset_encard_eq hcardS'
  have hxT' : x ∉ insert y T' := fun hmem ↦ by
    rcases mem_insert_iff.mp hmem with rfl | hxmem
    · exact hxy rfl
    · exact (hT'sub hxmem).2 (Or.inl rfl)
  have hyT' : y ∉ T' := fun hymem ↦ (hT'sub hymem).2 (Or.inr rfl)
  let T : Set α := insert x (insert y T')
  have hTdiff : T \ {x} = insert y T' := by
    ext z
    simp only [T, Set.mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun ⟨hz, hzx⟩ ↦ hz.resolve_left hzx,
      fun hz ↦ ⟨Or.inr hz, fun hzx ↦ hxT' (hzx ▸ hz)⟩⟩
  refine ⟨T, insert_subset hx (insert_subset hy (hT'sub.trans sdiff_subset)),
    mem_insert x _, mem_insert_of_mem x (mem_insert y T'), ?_, ?_⟩
  · rw [encard_insert_of_notMem hxT', encard_insert_of_notMem hyT', hT'card]
    norm_cast; omega
  · rw [hTdiff, encard_insert_of_notMem hyT', hT'card]
    norm_cast; omega

/-- Distinct vectors in a strong sm-uniqueness set of cardinality at least `symMatrixDim d`
(when `2 ≤ d`) cannot be scalar multiples of one another. -/
theorem ne_smul_of_isStrongSMUniquenessSet {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    (hd : 2 ≤ d) (hS : IsStrongSMUniquenessSet S)
    (hcard : (symMatrixDim d : ENat) ≤ S.encard)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S) (hxy : x ≠ y) (c : ℝ) :
    x ≠ c • y := by
  intro hcol
  have hD : 3 ≤ symMatrixDim d := three_le_symMatrixDim hd
  obtain ⟨T, hTS, _, hyT, hTcard, hTdiff_card⟩ :=
    exists_superset_pair_encard_eq hx hy hxy (by omega) hcard
  have hTsm : IsSMUniquenessSet T := hS T hTS hTcard
  have hsub_sm : IsSMUniquenessSet (T \ {x}) := by
    intro A hA h0
    refine hTsm A hA fun z hz ↦ ?_
    by_cases hzx : z = x
    · rw [hzx, hcol, dotProduct_smul_mulVec_smul, h0 y ⟨hyT, hxy.symm⟩, mul_zero]
    · exact h0 z ⟨hz, hzx⟩
  refine not_isSMUniquenessSet_of_encard_lt ?_ hsub_sm
  rw [hTdiff_card]
  exact Nat.cast_lt.mpr (by omega)

/-- Injectivity of the line map `x ↦ ℝ ∙ x` on any strong sm-uniqueness set of cardinality at least
`symMatrixDim d` when `2 ≤ d`. -/
theorem eq_of_span_singleton_eq_of_isStrongSMUniquenessSet {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hd : 2 ≤ d) (hS : IsStrongSMUniquenessSet S)
    (hcard : (symMatrixDim d : ENat) ≤ S.encard)
    {x y : EuclideanSpace ℝ (Fin d)} (hx : x ∈ S) (hy : y ∈ S)
    (hspan : (ℝ ∙ x : Submodule ℝ (EuclideanSpace ℝ (Fin d))) = (ℝ ∙ y)) :
    x = y := by
  by_contra hne
  obtain ⟨c, hc⟩ :=
    Submodule.mem_span_singleton.mp (hspan ▸ Submodule.mem_span_singleton_self x)
  exact ne_smul_of_isStrongSMUniquenessSet hd hS hcard hx hy hne c hc.symm

private lemma det2_ne_zero_of_not_collinear {x y : EuclideanSpace ℝ (Fin 2)}
    (hy0 : y ≠ 0) (hncol : ∀ c : ℝ, x ≠ c • y) :
    x 0 * y 1 - x 1 * y 0 ≠ 0 := by
  intro hdet
  by_cases hy00 : y 0 ≠ 0
  · refine hncol (x 0 / y 0) ?_
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
      field_simp [hy00]
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hy00
      calc
        x 1 * y 0 = x 0 * y 1 := by linarith
        _ = x 0 / y 0 * y 1 * y 0 := by field_simp [hy00]
  · push Not at hy00
    have hy01 : y 1 ≠ 0 := by
      intro hy01
      apply hy0
      ext i
      fin_cases i <;> simp [hy00, hy01]
    refine hncol (x 1 / y 1) ?_
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
      apply mul_right_cancel₀ hy01
      calc
        x 0 * y 1 = x 1 * y 0 := by linarith
        _ = x 1 / y 1 * y 0 * y 1 := by field_simp [hy01]
    · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
      field_simp [hy01]

private lemma isSMUniquenessSet_triple_of_det2_ne_zero {x y z : EuclideanSpace ℝ (Fin 2)}
    (hxy : x 0 * y 1 - x 1 * y 0 ≠ 0)
    (hxz : x 0 * z 1 - x 1 * z 0 ≠ 0)
    (hyz : y 0 * z 1 - y 1 * z 0 ≠ 0) :
    IsSMUniquenessSet ({x, y, z} : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro A hA h0
  have hquad : ∀ u : EuclideanSpace ℝ (Fin 2),
      dotProduct u.ofLp (A.mulVec u.ofLp) =
        A 0 0 * u 0 ^ 2 + 2 * A 0 1 * (u 0 * u 1) + A 1 1 * u 1 ^ 2 := by
    intro u
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hA.apply 0 1]
    ring
  have hx0 : A 0 0 * x 0 ^ 2 + 2 * A 0 1 * (x 0 * x 1) + A 1 1 * x 1 ^ 2 = 0 :=
    hquad x ▸ h0 x (by simp)
  have hy0 : A 0 0 * y 0 ^ 2 + 2 * A 0 1 * (y 0 * y 1) + A 1 1 * y 1 ^ 2 = 0 :=
    hquad y ▸ h0 y (by simp)
  have hz0 : A 0 0 * z 0 ^ 2 + 2 * A 0 1 * (z 0 * z 1) + A 1 1 * z 1 ^ 2 = 0 :=
    hquad z ▸ h0 z (by simp)
  let Δ : ℝ := (x 0 * y 1 - x 1 * y 0) * (x 0 * z 1 - x 1 * z 0) * (y 0 * z 1 - y 1 * z 0)
  have hΔ : Δ ≠ 0 := mul_ne_zero (mul_ne_zero hxy hxz) hyz
  have hA00 : A 0 0 = 0 := by
    have hmul : Δ * A 0 0 = 0 := by
      dsimp only [Δ]
      linear_combination
        ((y 0 * y 1) * z 1 ^ 2 - y 1 ^ 2 * (z 0 * z 1)) * hx0 -
          ((x 0 * x 1) * z 1 ^ 2 - x 1 ^ 2 * (z 0 * z 1)) * hy0 +
          ((x 0 * x 1) * y 1 ^ 2 - x 1 ^ 2 * (y 0 * y 1)) * hz0
    exact (mul_eq_zero.mp hmul).resolve_left hΔ
  have hA01 : A 0 1 = 0 := by
    have hmul : (2 * Δ) * A 0 1 = 0 := by
      dsimp only [Δ]
      linear_combination
        -(y 0 ^ 2 * z 1 ^ 2 - y 1 ^ 2 * z 0 ^ 2) * hx0 +
          (x 0 ^ 2 * z 1 ^ 2 - x 1 ^ 2 * z 0 ^ 2) * hy0 -
          (x 0 ^ 2 * y 1 ^ 2 - x 1 ^ 2 * y 0 ^ 2) * hz0
    exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero hΔ)
  have hA11 : A 1 1 = 0 := by
    have hmul : Δ * A 1 1 = 0 := by
      dsimp only [Δ]
      linear_combination
        (y 0 ^ 2 * (z 0 * z 1) - (y 0 * y 1) * z 0 ^ 2) * hx0 -
          (x 0 ^ 2 * (z 0 * z 1) - (x 0 * x 1) * z 0 ^ 2) * hy0 +
          (x 0 ^ 2 * (y 0 * y 1) - (x 0 * x 1) * y 0 ^ 2) * hz0
    exact (mul_eq_zero.mp hmul).resolve_left hΔ
  have hA10 : A 1 0 = 0 := (hA.apply 0 1).trans hA01
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hA00, hA01, hA10, hA11]

/-- Planar three-vector criterion: any set `T` of three nonzero vectors in `ℝ²`, no two of which
are scalar multiples of one another, is an sm-uniqueness set. -/
theorem isSMUniquenessSet_of_three_pairwise_linearIndependent_fin_two
    {T : Set (EuclideanSpace ℝ (Fin 2))} (hcard : T.encard = 3)
    (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ T)
    (hncol : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ∀ c : ℝ, x ≠ c • y) :
    IsSMUniquenessSet T := by
  have hcard' : T.encard = ((3 : ℕ) : ENat) := hcard
  have hfin : T.Finite := finite_of_encard_eq_coe hcard'
  have hcard_fin : hfin.toFinset.card = 3 :=
    Nat.cast_injective (R := ENat) (hfin.encard_eq_coe_toFinset_card.symm.trans hcard')
  obtain ⟨x, y, z, hxy, hxz, hyz, hset⟩ := Finset.card_eq_three.mp hcard_fin
  have hT_eq : T = {x, y, z} := by
    rw [← hfin.coe_toFinset, hset]
    simp
  have hxT : x ∈ T := hT_eq ▸ by simp
  have hyT : y ∈ T := hT_eq ▸ by simp
  have hzT : z ∈ T := hT_eq ▸ by simp
  rw [hT_eq]
  exact isSMUniquenessSet_triple_of_det2_ne_zero
    (det2_ne_zero_of_not_collinear (fun hy0 ↦ h0 (hy0 ▸ hyT)) (hncol x hxT y hyT hxy))
    (det2_ne_zero_of_not_collinear (fun hz0 ↦ h0 (hz0 ▸ hzT)) (hncol x hxT z hzT hxz))
    (det2_ne_zero_of_not_collinear (fun hz0 ↦ h0 (hz0 ▸ hzT)) (hncol y hyT z hzT hyz))

/-- Any subset `S ⊆ ℝ²` not containing `0` whose distinct elements have nonzero `2 × 2` determinant
`x₀ y₁ - x₁ y₀ ≠ 0` is a strong sm-uniqueness set. -/
theorem isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear
    {S : Set (EuclideanSpace ℝ (Fin 2))} (h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∉ S)
    (hdet : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x 0 * y 1 - x 1 * y 0 ≠ 0) :
    IsStrongSMUniquenessSet S := by
  intro T hTS hTcard
  rw [symMatrixDim_two] at hTcard
  refine isSMUniquenessSet_of_three_pairwise_linearIndependent_fin_two hTcard
    (fun h0T ↦ h0 (hTS h0T)) fun x hx y hy hxy c hcol ↦ ?_
  refine hdet x (hTS hx) y (hTS hy) hxy ?_
  rw [hcol]
  simp only [PiLp.smul_apply, smul_eq_mul]
  ring

/-! ### Genericity of strong sm-uniqueness tuples and non-openness counterexample -/

/-- Tuple locus `V = {(v₁, …, v_k) ∈ (ℝ^d)^k | {v₁, …, v_k} is a strong sm-uniqueness set}`. -/
def strongSMUniquenessTupleSet (d k : ℕ) : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
  {v | IsStrongSMUniquenessSet (Set.range v)}

theorem strongSMUniquenessTupleSet_def (d k : ℕ) :
    strongSMUniquenessTupleSet d k = {v | IsStrongSMUniquenessSet (Set.range v)} := by
  rfl

@[simp, grind =]
theorem mem_strongSMUniquenessTupleSet_iff {d k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin d)} :
    v ∈ strongSMUniquenessTupleSet d k ↔ IsStrongSMUniquenessSet (Set.range v) := by
  rfl

/-- Tuple locus of `k`-tuples of pairwise distinct vectors in `ℝ^d` whose range is a strong
sm-uniqueness set. -/
def distinctStrongSMUniquenessTupleSet (d k : ℕ) : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
  {v | Function.Injective v ∧ IsStrongSMUniquenessSet (Set.range v)}

theorem distinctStrongSMUniquenessTupleSet_def (d k : ℕ) :
    distinctStrongSMUniquenessTupleSet d k =
      {v | Function.Injective v ∧ IsStrongSMUniquenessSet (Set.range v)} := by
  rfl

@[simp, grind =]
theorem mem_distinctStrongSMUniquenessTupleSet_iff {d k : ℕ}
    {v : Fin k → EuclideanSpace ℝ (Fin d)} :
    v ∈ distinctStrongSMUniquenessTupleSet d k ↔
      Function.Injective v ∧ IsStrongSMUniquenessSet (Set.range v) := by
  rfl

private theorem distinctStrongSMUniquenessTupleSet_subset (d k : ℕ) :
    distinctStrongSMUniquenessTupleSet d k ⊆ strongSMUniquenessTupleSet d k :=
  fun _ hv ↦ hv.2

/-- Sub-determinant zero locus
`⋃ (emb : Fin (symMatrixDim d) ↪o Fin k), {v | det (upperTriBlockMatrix (v ∘ emb)) = 0}`. -/
noncomputable def subdetZeroSet (d k : ℕ) : Set (Fin k → EuclideanSpace ℝ (Fin d)) :=
  ⋃ emb : Fin (symMatrixDim d) ↪o Fin k,
    {v : Fin k → EuclideanSpace ℝ (Fin d) | (upperTriBlockMatrix (v ∘ emb)).det = 0}

private lemma analyticAt_finset_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∏ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (v := (1 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma analyticAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, AnalyticAt ℝ (f i) x) :
    AnalyticAt ℝ (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const (v := (0 : ℝ)))
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- For each order embedding `emb : Fin (symMatrixDim d) ↪o Fin k`, the sub-determinant polynomial
`v ↦ (upperTriBlockMatrix (v ∘ emb)).det` is real-analytic everywhere on `(ℝ^d)^k`. -/
theorem analyticOnNhd_det_upperTriBlockMatrix_comp {d k : ℕ}
    (emb : Fin (symMatrixDim d) ↪o Fin k) :
    AnalyticOnNhd ℝ
      (fun v : Fin k → EuclideanSpace ℝ (Fin d) ↦ (upperTriBlockMatrix (v ∘ emb)).det)
      Set.univ := by
  intro v _
  have hcoord : ∀ (idx : Fin k) (c : Fin d),
      AnalyticAt ℝ (fun w : Fin k → EuclideanSpace ℝ (Fin d) ↦ w idx c) v := by
    intro idx c
    let L : (Fin k → EuclideanSpace ℝ (Fin d)) →L[ℝ] ℝ :=
      (EuclideanSpace.proj (𝕜 := ℝ) c).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ EuclideanSpace ℝ (Fin d)) idx)
    exact L.analyticAt v
  have hfun : (fun w : Fin k → EuclideanSpace ℝ (Fin d) ↦ (upperTriBlockMatrix (w ∘ emb)).det) =
      fun w ↦ ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (symMatrixDim d)))),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) *
          ∏ j ∈ (Finset.univ : Finset (Fin (symMatrixDim d))),
            upperTriBlockMatrix (w ∘ emb) (σ j) j := by
    ext w
    simp [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [hfun]
  refine analyticAt_finset_sum Finset.univ fun σ _ ↦ analyticAt_const.mul ?_
  refine analyticAt_finset_prod Finset.univ fun j _ ↦ ?_
  simp only [upperTriBlockMatrix_apply, Function.comp_apply, upperTriLift_apply]
  exact (hcoord (emb j) _).mul (hcoord (emb j) _)

private lemma exists_det_upperTriBlockMatrix_comp_ne_zero {d k : ℕ}
    (emb : Fin (symMatrixDim d) ↪o Fin k) :
    ∃ v : Fin k → EuclideanSpace ℝ (Fin d), (upperTriBlockMatrix (v ∘ emb)).det ≠ 0 := by
  classical
  let stdTuple : Fin (symMatrixDim d) → EuclideanSpace ℝ (Fin d) := fun j ↦
    let p := (upperTriIndexEquiv d).symm j
    EuclideanSpace.single p.1.1 (1 : ℝ) + EuclideanSpace.single p.1.2 (1 : ℝ)
  have hrange : Set.range stdTuple = stdSMUniquenessSet d := by
    ext x
    simp only [stdTuple, stdSMUniquenessSet, mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨(upperTriIndexEquiv d).symm j, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨upperTriIndexEquiv d p, by simp⟩
  have hdet_std : (upperTriBlockMatrix stdTuple).det ≠ 0 := by
    rw [← isSMUniquenessSet_range_iff_det_ne_zero, hrange]
    exact isSMUniquenessSet_stdSMUniquenessSet d
  let v : Fin k → EuclideanSpace ℝ (Fin d) := Function.extend emb stdTuple 0
  have hcomp : v ∘ emb = stdTuple := by
    funext j
    exact emb.injective.extend_apply stdTuple 0 j
  exact ⟨v, hcomp ▸ hdet_std⟩

/-- The sub-determinant zero locus `subdetZeroSet d k` is closed and has Lebesgue measure zero. -/
theorem isClosed_and_volume_subdetZeroSet_eq_zero (d k : ℕ) :
    IsClosed (subdetZeroSet d k) ∧
      (volume : Measure (Fin k → EuclideanSpace ℝ (Fin d))) (subdetZeroSet d k) = 0 := by
  have : Finite (Fin (symMatrixDim d) ↪o Fin k) :=
    Finite.of_injective (fun emb : Fin (symMatrixDim d) ↪o Fin k ↦ (emb : _ → _))
      DFunLike.coe_injective
  constructor
  · refine isClosed_iUnion_of_finite fun emb ↦ ?_
    have hcont : Continuous
        (fun v : Fin k → EuclideanSpace ℝ (Fin d) ↦ (upperTriBlockMatrix (v ∘ emb)).det) :=
      continuous_iff_continuousAt.mpr fun v ↦
        (analyticOnNhd_det_upperTriBlockMatrix_comp emb v trivial).continuousAt
    exact isClosed_eq hcont continuous_const
  · refine measure_iUnion_null fun emb ↦ ?_
    obtain ⟨v₀, hv₀⟩ := exists_det_upperTriBlockMatrix_comp_ne_zero emb
    have hset : {v : Fin k → EuclideanSpace ℝ (Fin d) |
        (upperTriBlockMatrix (v ∘ emb)).det = 0} =
        {v ∈ (Set.univ : Set (Fin k → EuclideanSpace ℝ (Fin d))) |
          (upperTriBlockMatrix (v ∘ emb)).det = 0} := by
      ext v
      simp
    rw [hset]
    exact (analyticOnNhd_det_upperTriBlockMatrix_comp emb).measure_setOf_eq_zero
      isPreconnected_univ ⟨v₀, mem_univ v₀, hv₀⟩

/-- For `2 ≤ d` and `symMatrixDim d ≤ k`, a `k`-tuple has pairwise distinct entries forming a
strong sm-uniqueness set if and only if all its `D × D` upper-triangular sub-determinants are
nonzero. -/
theorem distinctStrongSMUniquenessTupleSet_eq_compl {d k : ℕ}
    (hd : 2 ≤ d) (hk : symMatrixDim d ≤ k) :
    distinctStrongSMUniquenessTupleSet d k = (subdetZeroSet d k)ᶜ := by
  classical
  ext v
  simp only [mem_distinctStrongSMUniquenessTupleSet_iff, subdetZeroSet, mem_compl_iff, mem_iUnion,
    mem_ofPred_eq, not_exists]
  constructor
  · rintro ⟨hvinj, hvstrong⟩ emb
    change (upperTriBlockMatrix (v ∘ emb)).det ≠ 0
    rw [← isSMUniquenessSet_range_iff_det_ne_zero]
    have hsub : Set.range (v ∘ emb) ⊆ Set.range v := range_comp_subset_range emb v
    have hcard : (Set.range (v ∘ emb)).encard = (symMatrixDim d : ENat) := by
      rw [(hvinj.comp emb.injective).encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    exact hvstrong _ hsub hcard
  · intro hdet
    have hD3 : 3 ≤ symMatrixDim d := three_le_symMatrixDim hd
    have hvinj : Function.Injective v := by
      intro a b hab
      by_contra hne
      have huniv_card : (symMatrixDim d : ENat) ≤ (Set.univ : Set (Fin k)).encard := by
        rw [encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
        exact Nat.cast_le.mpr hk
      obtain ⟨I, _, haI, hbI, hIcard, _⟩ :=
        exists_superset_pair_encard_eq (mem_univ a) (mem_univ b) hne (by omega) huniv_card
      have hs_card : I.toFinset.card = symMatrixDim d := by
        refine Nat.cast_injective (R := ENat) ?_
        rw [← encard_eq_coe_toFinset_card I, hIcard]
      let emb : Fin (symMatrixDim d) ↪o Fin k := I.toFinset.orderEmbOfFin hs_card
      have hrange_emb : Set.range emb = I := by
        rw [Finset.range_orderEmbOfFin, Set.coe_toFinset]
      obtain ⟨i, hi⟩ : a ∈ Set.range emb := hrange_emb.symm ▸ haI
      obtain ⟨j, hj⟩ : b ∈ Set.range emb := hrange_emb.symm ▸ hbI
      have hij : i ≠ j := fun heq ↦ hne (hi ▸ hj ▸ congrArg emb heq)
      refine hdet emb (Matrix.det_zero_of_column_eq hij fun r ↦ ?_)
      simp [Function.comp_apply, hi, hj, hab]
    refine ⟨hvinj, fun T hTS hTcard ↦ ?_⟩
    let I : Set (Fin k) := v ⁻¹' T
    have hIcard : I.encard = (symMatrixDim d : ENat) := by
      rw [encard_preimage_of_injective_subset_range hvinj hTS, hTcard]
    have hs_card : I.toFinset.card = symMatrixDim d := by
      refine Nat.cast_injective (R := ENat) ?_
      rw [← encard_eq_coe_toFinset_card I, hIcard]
    let emb : Fin (symMatrixDim d) ↪o Fin k := I.toFinset.orderEmbOfFin hs_card
    have hrange_eq : Set.range (v ∘ emb) = T := by
      rw [range_comp, Finset.range_orderEmbOfFin, Set.coe_toFinset,
        image_preimage_eq_of_subset hTS]
    rw [← hrange_eq, isSMUniquenessSet_range_iff_det_ne_zero]
    exact hdet emb

/-- For `2 ≤ d` and `symMatrixDim d ≤ k`, the locus `distinctStrongSMUniquenessTupleSet d k` of
pairwise-distinct strong sm-uniqueness `k`-tuples is an open subset of `(ℝ^d)^k`. -/
theorem isOpen_distinctStrongSMUniquenessTupleSet {d k : ℕ}
    (hd : 2 ≤ d) (hk : symMatrixDim d ≤ k) :
    IsOpen (distinctStrongSMUniquenessTupleSet d k) := by
  rw [distinctStrongSMUniquenessTupleSet_eq_compl hd hk]
  exact (isClosed_and_volume_subdetZeroSet_eq_zero d k).1.isOpen_compl

/-- For `2 ≤ d` and `symMatrixDim d ≤ k`, the complement of `distinctStrongSMUniquenessTupleSet d k`
in `(ℝ^d)^k` has Lebesgue measure zero. -/
theorem volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero {d k : ℕ}
    (hd : 2 ≤ d) (hk : symMatrixDim d ≤ k) :
    (volume : Measure (Fin k → EuclideanSpace ℝ (Fin d)))
      (distinctStrongSMUniquenessTupleSet d k)ᶜ = 0 := by
  rw [distinctStrongSMUniquenessTupleSet_eq_compl hd hk, compl_compl]
  exact (isClosed_and_volume_subdetZeroSet_eq_zero d k).2

/-- Unconditional measure-zero genericity of strong sm-uniqueness tuples: for `2 ≤ d` and
`symMatrixDim d ≤ k`, the complement `(strongSMUniquenessTupleSet d k)ᶜ` in `(ℝ^d)^k` has Lebesgue
measure zero. -/
theorem volume_compl_strongSMUniquenessTupleSet_eq_zero {d k : ℕ}
    (hd : 2 ≤ d) (hk : symMatrixDim d ≤ k) :
    (volume : Measure (Fin k → EuclideanSpace ℝ (Fin d)))
      (strongSMUniquenessTupleSet d k)ᶜ = 0 :=
  measure_mono_null
    (compl_subset_compl.mpr (distinctStrongSMUniquenessTupleSet_subset d k))
    (volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero hd hk)

/-- Existence of finite strong sm-uniqueness sets of every cardinality `k ≥ symMatrixDim d` in
`ℝ^d` (`1 ≤ d`). -/
theorem exists_strongSMUniquenessSet_encard_eq {d k : ℕ}
    (hd : 1 ≤ d) (hk : symMatrixDim d ≤ k) :
    ∃ S : Set (EuclideanSpace ℝ (Fin d)),
      S.Finite ∧ S.encard = (k : ENat) ∧ IsStrongSMUniquenessSet S := by
  rcases eq_or_lt_of_le hd with rfl | hd2
  · let v : Fin k → EuclideanSpace ℝ (Fin 1) := fun j ↦ EuclideanSpace.single 0 ((j : ℝ) + 1)
    have hvinj : Function.Injective v := by
      intro i j hij
      have h0 : (v i).ofLp 0 = (v j).ofLp 0 := congrArg (fun u ↦ u.ofLp 0) hij
      change ((i : ℝ) + 1) = ((j : ℝ) + 1) at h0
      exact Fin.ext (Nat.cast_injective (R := ℝ) (by linarith))
    refine ⟨Set.range v, finite_range v, ?_, ?_⟩
    · rw [hvinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    · intro T hTS hTcard
      rw [symMatrixDim_one, Nat.cast_one, encard_eq_one] at hTcard
      obtain ⟨x, rfl⟩ := hTcard
      obtain ⟨j, rfl⟩ : x ∈ Set.range v := hTS (mem_singleton x)
      intro A _ h0
      have hval := h0 (v j) (mem_singleton _)
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, v] at hval
      have hjpos : (v j).ofLp 0 ≠ 0 := by
        change ((j : ℝ) + 1) ≠ 0
        positivity
      have hA00 : A 0 0 = 0 := by
        have hmul : (v j).ofLp 0 * (A 0 0 * (v j).ofLp 0) = 0 := hval
        rcases mul_eq_zero.mp hmul with h1 | h2
        · exact absurd h1 hjpos
        · exact (mul_eq_zero.mp h2).resolve_right hjpos
      ext r c
      fin_cases r
      fin_cases c
      exact hA00
  · have hd2' : 2 ≤ d := hd2
    have hnonemp : (distinctStrongSMUniquenessTupleSet d k).Nonempty := by
      by_contra hemp
      rw [not_nonempty_iff_eq_empty] at hemp
      have hvol0 := volume_compl_distinctStrongSMUniquenessTupleSet_eq_zero hd2' hk
      rw [hemp, compl_empty] at hvol0
      exact Measure.IsOpenPosMeasure.open_pos Set.univ isOpen_univ Set.univ_nonempty hvol0
    obtain ⟨v, hvinj, hvstrong⟩ := hnonemp
    refine ⟨Set.range v, finite_range v, ?_, hvstrong⟩
    rw [hvinj.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-! ### Counterexample to openness of the literal tuple set `V` (`d = 2`, `k = 4`) -/

private noncomputable def counterexampleBaseTuple : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

private noncomputable def counterexamplePerturbedTuple (n : ℕ) :
    Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![WithLp.toLp 2 ![1, 0], WithLp.toLp 2 ![(1 : ℝ) + 1 / ((n : ℝ) + 1), 0],
    WithLp.toLp 2 ![0, 1], WithLp.toLp 2 ![1, 1]]

private lemma encard_and_strong_counterexampleBaseTuple :
    (symMatrixDim 2 : ENat) ≤ (Set.range counterexampleBaseTuple).encard ∧
      IsStrongSMUniquenessSet (Set.range counterexampleBaseTuple) := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let e₁₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hrange : Set.range counterexampleBaseTuple = {e₀, e₁, e₁₁} := by
    ext x
    simp only [mem_range, Fin.exists_fin_succ, Fin.isValue, counterexampleBaseTuple,
      Matrix.cons_val_zero, Matrix.cons_val_succ, IsEmpty.exists_iff, or_false, mem_insert_iff,
      mem_singleton_iff, e₀, e₁, e₁₁]
    tauto
  have he01 : e₀ ≠ e₁ := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [e₀, e₁] at h0
  have he011 : e₀ ≠ e₁₁ := fun h ↦ by
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
    norm_num [e₀, e₁₁] at h1
  have he111 : e₁ ≠ e₁₁ := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
    norm_num [e₁, e₁₁] at h0
  rw [hrange]
  constructor
  · have hnot1 : e₀ ∉ ({e₁, e₁₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp [he01, he011]
    have hnot2 : e₁ ∉ ({e₁₁} : Set (EuclideanSpace ℝ (Fin 2))) := by
      simp [he111]
    rw [encard_insert_of_notMem hnot1, encard_insert_of_notMem hnot2, encard_singleton,
      symMatrixDim_two]
    rfl
  · refine isStrongSMUniquenessSet_fin_two_of_pairwise_not_collinear ?_ ?_
    · simp only [mem_insert_iff, mem_singleton_iff, not_or]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
      · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
        norm_num [e₀] at h0
      · have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h
        norm_num [e₁] at h1
      · have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h
        norm_num [e₁₁] at h0
    · intro x hx y hy hxy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · norm_num [e₀, e₁]
      · norm_num [e₀, e₁₁]
      · norm_num [e₁, e₀]
      · exact absurd rfl hxy
      · norm_num [e₁, e₁₁]
      · norm_num [e₁₁, e₀]
      · norm_num [e₁₁, e₁]
      · exact absurd rfl hxy

private lemma tendsto_counterexamplePerturbedTuple :
    Tendsto counterexamplePerturbedTuple atTop (𝓝 counterexampleBaseTuple) := by
  rw [tendsto_pi_nhds]
  intro idx
  fin_cases idx
  · exact tendsto_const_nhds
  · simp only [Fin.mk_one, counterexamplePerturbedTuple, counterexampleBaseTuple,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    let toEuc : (Fin 2 → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (EuclideanSpace.equiv (Fin 2) ℝ).symm
    change Tendsto (fun n : ℕ ↦ toEuc ![(1 : ℝ) + 1 / ((n : ℝ) + 1), 0]) atTop (𝓝 (toEuc ![1, 0]))
    refine (toEuc.continuous.continuousAt.tendsto).comp ?_
    rw [tendsto_pi_nhds]
    intro c
    fin_cases c
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · exact tendsto_const_nhds
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

private lemma not_isStrongSMUniquenessSet_counterexamplePerturbedTuple (n : ℕ) :
    ¬ IsStrongSMUniquenessSet (Set.range (counterexamplePerturbedTuple n)) := by
  intro hstrong
  let t : ℝ := (1 : ℝ) + 1 / ((n : ℝ) + 1)
  have ht : 1 < t := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let u₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![t, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  let T : Set (EuclideanSpace ℝ (Fin 2)) := {e₀, u₁, e₁}
  have hT_sub : T ⊆ Set.range (counterexamplePerturbedTuple n) := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have he0u1 : e₀ ≠ u₁ := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    simp only [e₀, u₁, Matrix.cons_val_zero] at h0
    linarith
  have he0e1 : e₀ ≠ e₁ := fun h ↦ by
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h
    norm_num [e₀, e₁] at h0
  have hu1e1 : u₁ ≠ e₁ := fun h ↦ by
    have h1 := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h
    norm_num [u₁, e₁] at h1
  have hT_card : T.encard = (symMatrixDim 2 : ENat) := by
    have hnot1 : e₀ ∉ ({u₁, e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by simp [he0u1, he0e1]
    have hnot2 : u₁ ∉ ({e₁} : Set (EuclideanSpace ℝ (Fin 2))) := by simp [hu1e1]
    rw [encard_insert_of_notMem hnot1, encard_insert_of_notMem hnot2, encard_singleton,
      symMatrixDim_two]
    rfl
  have hTsm : IsSMUniquenessSet T := hstrong T hT_sub hT_card
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 1], ![1, 0]]
  have hAsymm : A.IsSymm := Matrix.IsSymm.ext fun i j ↦ by
    fin_cases i <;> fin_cases j <;> rfl
  have hA0 : A = 0 := by
    refine hTsm A hAsymm ?_
    rintro x (rfl | rfl | rfl) <;>
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, A, e₀, u₁, e₁]
  have hA01 : (1 : ℝ) = 0 := by
    simpa [A] using congrFun (congrFun hA0 0) 1
  norm_num at hA01

/-- Counterexample showing that even after restricting to tuples whose range has cardinality at
least `symMatrixDim 2 = 3`, the set of strong sm-uniqueness `4`-tuples in `ℝ²` is not open. -/
theorem not_isOpen_encard_ge_and_strongSMUniquenessTupleSet_two_four :
    ¬ IsOpen {v : Fin 4 → EuclideanSpace ℝ (Fin 2) |
        (symMatrixDim 2 : ENat) ≤ (Set.range v).encard ∧
          IsStrongSMUniquenessSet (Set.range v)} := by
  intro hopen
  have hev := tendsto_counterexamplePerturbedTuple.eventually
    (hopen.mem_nhds encard_and_strong_counterexampleBaseTuple)
  obtain ⟨n, hn⟩ := hev.exists
  exact not_isStrongSMUniquenessSet_counterexamplePerturbedTuple n hn.2

/-- Counterexample showing that the literal tuple set `strongSMUniquenessTupleSet 2 4` (`d = 2`,
`k = 4`) is not open in `(ℝ²)⁴`. -/
theorem not_isOpen_strongSMUniquenessTupleSet_two_four :
    ¬ IsOpen (strongSMUniquenessTupleSet 2 4) := by
  intro hopen
  have hev := tendsto_counterexamplePerturbedTuple.eventually
    (hopen.mem_nhds encard_and_strong_counterexampleBaseTuple.2)
  obtain ⟨n, hn⟩ := hev.exists
  exact not_isStrongSMUniquenessSet_counterexamplePerturbedTuple n hn

end Papers.arxiv_2410_22038

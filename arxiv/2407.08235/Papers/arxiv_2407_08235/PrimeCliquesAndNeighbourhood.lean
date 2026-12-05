module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumi Basu, Bedanta Bose, "Zero-Set
   Intersection Graph On C+(X)", arXiv:2407.08235, https://arxiv.org/abs/2407.08235. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Topology.ContinuousMap.ZeroSetGraph.Basic

import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Prime Cliques and Neighbourhood Properties of $\Gamma(C_+(X))$

This module formalizes Sections 3.2 and 3.3 of Soumi Basu and Bedanta Bose,
*Zero-Set Intersection Graph on $C_+(X)$* (`arXiv:2407.08235`), establishing the prime ideal and
prime clique correspondence and closed neighbourhood properties of $\Gamma(C_+(X))$ in Lean with
standard axioms:

1. **Prime ideals and prime cliques (Section 3.2)**:
   - Squaring map `nnrealSqRealVertex` sending a nonunit $u \in C(X, \mathbb{R})$ to
     $u^2 \in C(X, \mathbb{R}_{\ge 0})$ with identical zero set.
   - Repaired restriction theorem `isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed`
     (via the more general zero-set domination version
     `isPrimeClique_preimage_nnrealToRealGraphEmb_of_zeroSet_dom`) showing that if a prime clique
     $P$ of $\Gamma(C(X))$ is closed under squaring (or zero-set dominated in $C_+(X)$), then
     $P \cap C_+(X)$ is a prime clique of $\Gamma(C_+(X))$.
   - Every prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$ induces a prime clique in
     $\Gamma(C_+(X))$ (`isPrimeClique_nnrealIdealVertices_of_isPrime`) and is contained in a unique
     maximal clique (`existsUnique_maximal_isClique_superset_of_isPrime_nnreal`).
   - Repaired construction of $O^+_{M'}$ (`nonnegPrimeCliqueOfMaximal`) via canonical lifting
     `realLiftOfMaximalClique` of maximal cliques and proper ideals (rather than maximal ideals),
     yielding a prime clique contained in $M'$ (`nonnegPrimeCliqueOfMaximal_subset`,
     `isPrimeClique_nonnegPrimeCliqueOfMaximal`), with a non-ideal witness on `Fin 3`.
2. **Neighbourhood properties (Section 3.3)**:
   - Closed neighbourhood containment characterizes zero-set inclusion in $\Gamma(C_+(X))$ for any
     topological space (`closedNeighborSet_nnrealZeroSetGraph_subset_iff`), without requiring
     complete regularity, and is preserved and reflected by graph isomorphisms
     (`nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso`).
   - Characterization of simplicial vertices in $\Gamma(C_+(X))$ for first-countable Tychonoff
     spaces as functions with singleton zero sets (`isSimplicial_nnrealZeroSetGraph_iff_singleton`).
   - Unique maximal clique containing a prime clique $P$ expressed as $\bigcap_{f \in P} N[f]$
     (`closedCommonNeighbors_nnreal_eq_biInter`,
     `maximal_isClique_closedCommonNeighbors_of_isPrimeClique`).

## Main declarations

- `Papers.«arxiv-2407.08235».nnrealSqRealVertex`
- `Papers.«arxiv-2407.08235».isPrimeClique_preimage_nnrealToRealGraphEmb_of_zeroSet_dom`
- `Papers.«arxiv-2407.08235».isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed`
- `Papers.«arxiv-2407.08235».isPrimeClique_nnrealIdealVertices_of_isPrime`
- `Papers.«arxiv-2407.08235».existsUnique_maximal_isClique_superset_of_isPrime_nnreal`
- `Papers.«arxiv-2407.08235».realLiftOfMaximalClique`
- `Papers.«arxiv-2407.08235».maximal_isClique_realLiftOfMaximalClique`
- `Papers.«arxiv-2407.08235».nonnegPrimeCliqueOfMaximal`
- `Papers.«arxiv-2407.08235».isPrimeClique_nonnegPrimeCliqueOfMaximal`
- `Papers.«arxiv-2407.08235».closedNeighborSet_nnrealZeroSetGraph_subset_iff`
- `Papers.«arxiv-2407.08235».nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».nnrealZeroSet_eq_iff_of_nnrealZeroSetGraph_iso`
- `Papers.«arxiv-2407.08235».isSimplicial_iff_isClique_closedNeighborSet`
- `Papers.«arxiv-2407.08235».exists_nnrealZeroSet_eq_singleton_of_firstCountable`
- `Papers.«arxiv-2407.08235».isSimplicial_nnrealZeroSetGraph_iff_singleton`
- `Papers.«arxiv-2407.08235».closedCommonNeighbors_nnreal_eq_biInter`
- `Papers.«arxiv-2407.08235».maximal_isClique_closedCommonNeighbors_of_isPrimeClique`

## Source correspondence

- `main.tex`:
  - Section 3.2 (`\label{max4}`, `\label{def. of prime clique}`, `\label{prime clique in C+(X)}`
    repaired, `\label{prime2}`, repaired $O^+_{M'}$ and `\label{prime clique example}`):
    `existsUnique_maximal_isClique_superset_of_isPrime_nnreal`,
    `isPrimeClique_nnrealZeroSetGraph_iff`,
    `isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed`,
    `isPrimeClique_nnrealIdealVertices_of_isPrime`, `realLiftOfMaximalClique`,
    `nonnegPrimeCliqueOfMaximal`, `isPrimeClique_nonnegPrimeCliqueOfMaximal`.
  - Section 3.3 (`\label{neighbourhood property}`, `\label{4.2}`, simpliciality theorem, common
    neighbourhood theorem): `closedNeighborSet_nnrealZeroSetGraph_subset_iff`,
    `nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso`,
    `nnrealZeroSet_eq_iff_of_nnrealZeroSetGraph_iso`,
    `isSimplicial_nnrealZeroSetGraph_iff_singleton`, `closedCommonNeighbors_nnreal_eq_biInter`,
    `maximal_isClique_closedCommonNeighbors_of_isPrimeClique`.
-/

@[expose] public section

open Filter Set Topology
open scoped NNReal

namespace Papers.arxiv_2407_08235

/-! ### 1. Prime ideals and prime cliques in $\Gamma(C_+(X))$ -/

section PrimeCliques

variable {X : Type*} [TopologicalSpace X]

/-- Squaring a nonunit $u \in C(X, \mathbb{R})$ produces a nonunit vertex
$u^2 \in C(X, \mathbb{R}_{\ge 0})$ with the same zero set as $u$. -/
def nnrealSqRealVertex (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    {f : C(X, ℝ≥0) // ¬ IsUnit f} :=
  ⟨⟨fun x ↦ ⟨u.1 x ^ 2, sq_nonneg (u.1 x)⟩, (u.1.continuous.pow 2).subtype_mk _⟩, by
    rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty]
    have hzero :
        (⟨fun x ↦ ⟨u.1 x ^ 2, sq_nonneg (u.1 x)⟩,
          (u.1.continuous.pow 2).subtype_mk _⟩ : C(X, ℝ≥0)).nnrealZeroSet = u.1.zeroSet := by
      ext x
      rw [ContinuousMap.mem_nnrealZeroSet_iff, ContinuousMap.mem_zeroSet_iff,
        ← NNReal.coe_eq_zero]
      exact sq_eq_zero_iff
    rw [hzero, ← ContinuousMap.isUnit_iff_zeroSet_eq_empty]
    exact u.2⟩

/-- Pointwise evaluation of `nnrealSqRealVertex`. -/
@[simp, grind =]
theorem nnrealSqRealVertex_apply (u : {f : C(X, ℝ) // ¬ IsUnit f}) (x : X) :
    ((nnrealSqRealVertex u).1 x : ℝ) = u.1 x ^ 2 :=
  rfl

/-- Embedding `nnrealSqRealVertex u` into $C(X, \mathbb{R})$ gives $u^2$. -/
@[simp, grind =]
theorem nnrealToRealHom_nnrealSqRealVertex (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    ContinuousMap.nnrealToRealHom (nnrealSqRealVertex u).1 = u.1 ^ 2 := by
  ext x
  rfl

/-- The nonnegative zero set of `nnrealSqRealVertex u` equals `u.1.zeroSet`. -/
@[simp, grind =]
theorem nnrealZeroSet_nnrealSqRealVertex (u : {f : C(X, ℝ) // ¬ IsUnit f}) :
    (nnrealSqRealVertex u).1.nnrealZeroSet = u.1.zeroSet := by
  ext x
  rw [ContinuousMap.mem_nnrealZeroSet_iff, ContinuousMap.mem_zeroSet_iff, ← NNReal.coe_eq_zero]
  exact sq_eq_zero_iff

/-- Characterization of prime cliques in $\Gamma(C_+(X))$: a clique $P$ such that any two
distinct vertices outside $P$ adjacent to every vertex in $P$ are mutually adjacent. -/
theorem isPrimeClique_nnrealZeroSetGraph_iff
    {P : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}} :
    (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique P ↔
      (ContinuousMap.nnrealZeroSetGraph X).IsClique P ∧
        ∀ ⦃u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}⦄, u ∉ P → v ∉ P → u ≠ v →
          (∀ w ∈ P, (ContinuousMap.nnrealZeroSetGraph X).Adj u w) →
          (∀ w ∈ P, (ContinuousMap.nnrealZeroSetGraph X).Adj v w) →
          (ContinuousMap.nnrealZeroSetGraph X).Adj u v :=
  SimpleGraph.isPrimeClique_iff

/-- Repaired restriction of prime cliques from $\Gamma(C(X))$ to $\Gamma(C_+(X))$ under
zero-set domination: if $P$ is a prime clique of $\Gamma(C(X))$ and every $u \in P$ has a
nonnegative member $v \in P \cap C_+(X)$ with $Z_+(v) \subseteq Z(u)$, then $P \cap C_+(X)$ is
a prime clique of $\Gamma(C_+(X))$. -/
theorem isPrimeClique_preimage_nnrealToRealGraphEmb_of_zeroSet_dom
    {P : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hP : (ContinuousMap.zeroSetGraph X).IsPrimeClique P)
    (hdom : ∀ u ∈ P, ∃ v ∈ ContinuousMap.nnrealToRealGraphEmb X ⁻¹' P,
      v.1.nnrealZeroSet ⊆ u.1.zeroSet) :
    (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique
      (ContinuousMap.nnrealToRealGraphEmb X ⁻¹' P) := by
  let emb := ContinuousMap.nnrealToRealGraphEmb X
  refine ⟨fun u hu v hv huv ↦ ?_, fun u v hu hv huv hau hav ↦ ?_⟩
  · exact emb.map_adj_iff.mp (hP.isClique hu hv (emb.injective.ne huv))
  · have h_adj_P : ∀ f : {g : C(X, ℝ≥0) // ¬ IsUnit g},
        f ∉ emb ⁻¹' P → (∀ w ∈ emb ⁻¹' P, (ContinuousMap.nnrealZeroSetGraph X).Adj f w) →
        ∀ z ∈ P, (ContinuousMap.zeroSetGraph X).Adj (emb f) z := by
      intro f hfP haf z hzP
      refine ⟨fun heq ↦ hfP (by change emb f ∈ P; rw [heq]; exact hzP), ?_⟩
      obtain ⟨w, hwP, hsub⟩ := hdom z hzP
      obtain ⟨x, hfx, hwx⟩ := (haf w hwP).2
      refine ⟨x, ?_, hsub hwx⟩
      rw [ContinuousMap.mem_zeroSet_iff, ContinuousMap.nnrealToRealGraphEmb_apply,
        ContinuousMap.nnrealToRealHom_apply, NNReal.coe_eq_zero]
      exact hfx
    exact emb.map_adj_iff.mp
      (hP.2 hu hv (emb.injective.ne huv) (h_adj_P u hu hau) (h_adj_P v hv hav))

/-- Repaired restriction of prime cliques from $\Gamma(C(X))$ to $\Gamma(C_+(X))$ under
square-closedness: if $P$ is a prime clique of $\Gamma(C(X))$ closed under $u \mapsto u^2$,
then $P \cap C_+(X)$ is a prime clique of $\Gamma(C_+(X))$. -/
theorem isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed
    {P : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    (hP : (ContinuousMap.zeroSetGraph X).IsPrimeClique P)
    (hsq : ∀ u ∈ P, ContinuousMap.nnrealToRealGraphEmb X (nnrealSqRealVertex u) ∈ P) :
    (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique
      (ContinuousMap.nnrealToRealGraphEmb X ⁻¹' P) :=
  isPrimeClique_preimage_nnrealToRealGraphEmb_of_zeroSet_dom hP fun u hu ↦
    ⟨nnrealSqRealVertex u, hsq u hu, (nnrealZeroSet_nnrealSqRealVertex u).subset⟩

/-- For every prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$, its nonunit elements form a prime
clique in $\Gamma(C_+(X))$. -/
theorem isPrimeClique_nnrealIdealVertices_of_isPrime {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique
      {u : {f : C(X, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ Q} := by
  let P := ContinuousMap.nnrealIdealExtend Q hQ
  have hP : P.IsPrime := ContinuousMap.isPrime_nnrealIdealExtend hQ
  have hpre : ContinuousMap.nnrealToRealGraphEmb X ⁻¹'
      ContinuousMap.realIdealVertices P hP.ne_top =
      {u : {f : C(X, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ Q} := by
    ext u
    rw [Set.mem_preimage, ContinuousMap.mem_realIdealVertices_iff,
      ContinuousMap.nnrealToRealGraphEmb_apply]
    change u.1 ∈ P.comap ContinuousMap.nnrealToRealHom ↔ u.1 ∈ Q
    rw [ContinuousMap.comap_nnrealIdealExtend]
  rw [← hpre]
  refine isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed
    (ContinuousMap.isPrimeClique_realIdealVertices_of_isPrime hP) fun u hu ↦ ?_
  rw [ContinuousMap.mem_realIdealVertices_iff, ContinuousMap.nnrealToRealGraphEmb_apply,
    nnrealToRealHom_nnrealSqRealVertex, sq]
  exact P.mul_mem_left u.1 hu

/-- Every prime ideal $Q$ of $C(X, \mathbb{R}_{\ge 0})$ is contained in a unique maximal clique
in $\Gamma(C_+(X))$. -/
theorem existsUnique_maximal_isClique_superset_of_isPrime_nnreal
    {Q : Ideal C(X, ℝ≥0)} (hQ : Q.IsPrime) :
    ∃! M : Set {f : C(X, ℝ≥0) // ¬ IsUnit f},
      Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M ∧
      {u : {f : C(X, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ Q} ⊆ M :=
  SimpleGraph.existsUnique_maximal_isClique_superset_of_isPrimeClique
    (isPrimeClique_nnrealIdealVertices_of_isPrime hQ)

private lemma mem_of_nnrealZeroSet_subset_of_maximal_isClique
    {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M')
    {u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}} (hu : u ∈ M')
    (hsub : u.1.nnrealZeroSet ⊆ v.1.nnrealZeroSet) : v ∈ M' := by
  by_contra hv
  have hclique : (ContinuousMap.nnrealZeroSetGraph X).IsClique (insert v M') := by
    refine hM'.1.insert fun w hw hvw ↦ ⟨hvw, ?_⟩
    by_cases hwu : w = u
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
        (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty u.1).mpr u.2)
      exact ⟨x, hsub hx, hwu ▸ hx⟩
    · obtain ⟨x, hwx, hux⟩ := (hM'.1 hw hu hwu).2
      exact ⟨x, hsub hux, hwx⟩
  exact hv (hM'.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _))

/-- Canonical lift of a vertex set $M' \subseteq V(\Gamma(C_+(X)))$ to $V(\Gamma(C(X)))$
consisting of all nonunits $u \in C(X, \mathbb{R})$ whose square $u^2$ lies in $M'$. -/
def realLiftOfMaximalClique (M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    Set {f : C(X, ℝ) // ¬ IsUnit f} :=
  {u | nnrealSqRealVertex u ∈ M'}

/-- Definitional unfolding of `realLiftOfMaximalClique`. -/
lemma realLiftOfMaximalClique_def (M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    realLiftOfMaximalClique M' = {u | nnrealSqRealVertex u ∈ M'} :=
  rfl

/-- Membership characterization for `realLiftOfMaximalClique`. -/
@[simp, grind =]
theorem mem_realLiftOfMaximalClique_iff {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    {u : {f : C(X, ℝ) // ¬ IsUnit f}} :
    u ∈ realLiftOfMaximalClique M' ↔ nnrealSqRealVertex u ∈ M' :=
  Iff.rfl

/-- Preimage of `realLiftOfMaximalClique M'` under `ContinuousMap.nnrealToRealGraphEmb X`
recovers $M'$ whenever $M'$ is a maximal clique of $\Gamma(C_+(X))$. -/
theorem preimage_realLiftOfMaximalClique {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M') :
    ContinuousMap.nnrealToRealGraphEmb X ⁻¹' realLiftOfMaximalClique M' = M' := by
  ext v
  have hzero : (nnrealSqRealVertex (ContinuousMap.nnrealToRealGraphEmb X v)).1.nnrealZeroSet =
      v.1.nnrealZeroSet := by
    rw [nnrealZeroSet_nnrealSqRealVertex, ContinuousMap.nnrealToRealGraphEmb_apply,
      ContinuousMap.zeroSet_nnrealToRealHom]
  refine ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩
  · exact mem_of_nnrealZeroSet_subset_of_maximal_isClique hM' hv hzero.subset
  · exact mem_of_nnrealZeroSet_subset_of_maximal_isClique hM' hv hzero.symm.subset

/-- For every maximal clique $M'$ in $\Gamma(C_+(X))$, `realLiftOfMaximalClique M'` is a maximal
clique in $\Gamma(C(X))$. -/
theorem maximal_isClique_realLiftOfMaximalClique {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M') :
    Maximal (ContinuousMap.zeroSetGraph X).IsClique (realLiftOfMaximalClique M') := by
  refine ⟨fun u hu v hv huv ↦ ⟨huv, ?_⟩, fun T hT hsub u huT ↦ ?_⟩
  · by_cases hsq : nnrealSqRealVertex u = nnrealSqRealVertex v
    · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
        (mt (ContinuousMap.isUnit_iff_zeroSet_eq_empty u.1).mpr u.2)
      refine ⟨x, hx, ?_⟩
      rw [← nnrealZeroSet_nnrealSqRealVertex v, ← hsq, nnrealZeroSet_nnrealSqRealVertex]
      exact hx
    · obtain ⟨x, hux, hvx⟩ := (hM'.1 hu hv hsq).2
      rw [nnrealZeroSet_nnrealSqRealVertex] at hux hvx
      exact ⟨x, hux, hvx⟩
  · rw [mem_realLiftOfMaximalClique_iff]
    have hclique :
        (ContinuousMap.nnrealZeroSetGraph X).IsClique (insert (nnrealSqRealVertex u) M') := by
      refine hM'.1.insert fun w hw hne ↦ ⟨hne, ?_⟩
      have hwLift : ContinuousMap.nnrealToRealGraphEmb X w ∈ realLiftOfMaximalClique M' := by
        rw [← Set.mem_preimage, preimage_realLiftOfMaximalClique hM']
        exact hw
      have hwT : ContinuousMap.nnrealToRealGraphEmb X w ∈ T := hsub hwLift
      by_cases hwu : ContinuousMap.nnrealToRealGraphEmb X w = u
      · obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
          (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty w.1).mpr w.2)
        refine ⟨x, ?_, hx⟩
        rw [nnrealZeroSet_nnrealSqRealVertex, ← hwu, ContinuousMap.nnrealToRealGraphEmb_apply,
          ContinuousMap.zeroSet_nnrealToRealHom]
        exact hx
      · obtain ⟨x, hux, hwx⟩ := (hT huT hwT (Ne.symm hwu)).2
        rw [ContinuousMap.nnrealToRealGraphEmb_apply,
          ContinuousMap.zeroSet_nnrealToRealHom] at hwx
        rw [nnrealZeroSet_nnrealSqRealVertex]
        exact ⟨x, hux, hwx⟩
    exact hM'.2 hclique (Set.subset_insert _ _) (Set.mem_insert _ _)

/-- Any maximal clique $M$ in $\Gamma(C(X))$ whose restriction $M \cap C_+(X)$ equals $M'$
coincides with `realLiftOfMaximalClique M'`. -/
theorem eq_realLiftOfMaximalClique_of_preimage {M : Set {f : C(X, ℝ) // ¬ IsUnit f}}
    {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM : Maximal (ContinuousMap.zeroSetGraph X).IsClique M)
    (hpre : ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M = M') :
    M = realLiftOfMaximalClique M' := by
  ext u
  rw [mem_realLiftOfMaximalClique_iff, ← hpre, Set.mem_preimage]
  have hzero : (ContinuousMap.nnrealToRealGraphEmb X (nnrealSqRealVertex u)).1.zeroSet =
      u.1.zeroSet := by
    rw [ContinuousMap.nnrealToRealGraphEmb_apply, ContinuousMap.zeroSet_nnrealToRealHom,
      nnrealZeroSet_nnrealSqRealVertex]
  exact ⟨fun hu ↦ ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM hu hzero.symm.subset,
    fun hu ↦ ContinuousMap.mem_of_zeroSet_subset_of_maximal_isClique hM hu hzero.subset⟩

/-- Every maximal clique $M'$ in $\Gamma(C_+(X))$ lifts to a unique maximal clique $M$ in
$\Gamma(C(X))$ with $M \cap C_+(X) = M'$, namely `realLiftOfMaximalClique M'`. -/
theorem existsUnique_maximal_isClique_lift {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M') :
    ∃! M : Set {f : C(X, ℝ) // ¬ IsUnit f},
      Maximal (ContinuousMap.zeroSetGraph X).IsClique M ∧
      ContinuousMap.nnrealToRealGraphEmb X ⁻¹' M = M' :=
  ⟨realLiftOfMaximalClique M',
    ⟨maximal_isClique_realLiftOfMaximalClique hM', preimage_realLiftOfMaximalClique hM'⟩,
    fun _ ⟨hM, hpre⟩ ↦ eq_realLiftOfMaximalClique_of_preimage hM hpre⟩

/-- Repaired prime clique $O^+_{M'}$ associated to a maximal clique $M'$ in $\Gamma(C_+(X))$,
defined as the restriction of `ContinuousMap.primeCliqueOfMaximal (realLiftOfMaximalClique M')`
(built over all proper ideals rather than only maximal ideals). -/
def nonnegPrimeCliqueOfMaximal (M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    Set {f : C(X, ℝ≥0) // ¬ IsUnit f} :=
  ContinuousMap.nnrealToRealGraphEmb X ⁻¹'
    ContinuousMap.primeCliqueOfMaximal (realLiftOfMaximalClique M')

/-- Definitional unfolding of `nonnegPrimeCliqueOfMaximal`. -/
lemma nonnegPrimeCliqueOfMaximal_def (M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    nonnegPrimeCliqueOfMaximal M' =
      ContinuousMap.nnrealToRealGraphEmb X ⁻¹'
        ContinuousMap.primeCliqueOfMaximal (realLiftOfMaximalClique M') :=
  rfl

/-- Membership characterization for `nonnegPrimeCliqueOfMaximal` in terms of proper ideals of
$C(X, \mathbb{R})$ and Stone--Čech germ ideals. -/
theorem mem_nonnegPrimeCliqueOfMaximal_iff
    {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    {v : {f : C(X, ℝ≥0) // ¬ IsUnit f}} :
    v ∈ nonnegPrimeCliqueOfMaximal M' ↔
      ∃ N : Ideal C(X, ℝ), N ≠ ⊤ ∧ (∀ u, u.1 ∈ N → nnrealSqRealVertex u ∈ M') ∧
        ∀ p : StoneCech X, N ≤ ContinuousMap.stoneCechMaximalIdeal p →
          ContinuousMap.nnrealToRealHom v.1 ∈ ContinuousMap.stoneCechGermIdeal p :=
  ContinuousMap.mem_primeCliqueOfMaximal_iff

/-- Membership characterization for `nonnegPrimeCliqueOfMaximal` when $M'$ is a maximal clique,
expressed directly via proper ideals of $C(X, \mathbb{R}_{\ge 0})$, `stoneCechNonnegMaximalIdeal`,
and `stoneCechGermIdeal`. -/
theorem mem_nonnegPrimeCliqueOfMaximal_iff_of_maximal
    {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M')
    {v : {f : C(X, ℝ≥0) // ¬ IsUnit f}} :
    v ∈ nonnegPrimeCliqueOfMaximal M' ↔
      ∃ N : Ideal C(X, ℝ≥0), N ≠ ⊤ ∧ (∀ u, u.1 ∈ N → u ∈ M') ∧
        ∀ p : StoneCech X, N ≤ ContinuousMap.stoneCechNonnegMaximalIdeal p →
          ContinuousMap.nnrealToRealHom v.1 ∈ ContinuousMap.stoneCechGermIdeal p := by
  rw [mem_nonnegPrimeCliqueOfMaximal_iff]
  refine ⟨fun ⟨I, hI_ne, hIM, hv⟩ ↦ ?_, fun ⟨N, hN_ne, hNM, hv⟩ ↦ ?_⟩
  · refine ⟨I.comap ContinuousMap.nnrealToRealHom, fun htop ↦ hI_ne ?_, fun u hu ↦ ?_,
      fun p hp ↦ hv p fun f hfI ↦ ?_⟩
    · have h1 : (1 : C(X, ℝ≥0)) ∈ I.comap ContinuousMap.nnrealToRealHom :=
        htop ▸ Submodule.mem_top
      exact Ideal.eq_top_of_isUnit_mem I h1 isUnit_one
    · exact (preimage_realLiftOfMaximalClique hM').subset (hIM _ hu)
    · have hsq : f ^ 2 ∈ I := by rw [sq]; exact I.mul_mem_left f hfI
      have hf2 : f.absToNNReal ^ 2 ∈ I.comap ContinuousMap.nnrealToRealHom := by
        rw [Ideal.mem_comap, map_pow, ContinuousMap.nnrealToRealHom_absToNNReal_sq]
        exact hsq
      have hM2 : f ^ 2 ∈ ContinuousMap.stoneCechMaximalIdeal p := by
        rw [← ContinuousMap.nnrealToRealHom_absToNNReal_sq, ← map_pow]
        exact hp hf2
      rw [sq] at hM2
      exact ((ContinuousMap.isMaximal_stoneCechMaximalIdeal p).isPrime.mem_or_mem hM2).elim id id
  · let I : Ideal C(X, ℝ) :=
      { carrier := {f : C(X, ℝ) | ∃ q ∈ N, q.nnrealZeroSet ⊆ f.zeroSet}
        zero_mem' := ⟨0, N.zero_mem, fun _ _ ↦ rfl⟩
        add_mem' := by
          rintro f₁ f₂ ⟨q₁, hq₁, hsub₁⟩ ⟨q₂, hq₂, hsub₂⟩
          refine ⟨q₁ + q₂, N.add_mem hq₁ hq₂, fun x hx ↦ ?_⟩
          rw [ContinuousMap.nnrealZeroSet_add] at hx
          change f₁ x + f₂ x = 0
          rw [show f₁ x = 0 from hsub₁ hx.1, show f₂ x = 0 from hsub₂ hx.2, add_zero]
        smul_mem' := by
          rintro r f ⟨q, hq, hsub⟩
          refine ⟨q, hq, fun x hx ↦ ?_⟩
          change (r * f) x = 0
          rw [ContinuousMap.mul_apply, show f x = 0 from hsub hx, mul_zero] }
    have hI_ne : I ≠ ⊤ := fun htop ↦ hN_ne <| by
      obtain ⟨q, hqN, hqsub⟩ := (htop ▸ Submodule.mem_top : (1 : C(X, ℝ)) ∈ I)
      have hunit : IsUnit q := (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty q).mpr <|
        Set.eq_empty_of_subset_empty fun x hx ↦ by
          have h1 : (1 : C(X, ℝ)) x = 0 := hqsub hx
          exact one_ne_zero h1
      exact Ideal.eq_top_of_isUnit_mem N hqN hunit
    refine ⟨I, hI_ne, fun u hu ↦ ?_, fun p hIp ↦ hv p fun q hqN ↦ ?_⟩
    · obtain ⟨q, hqN, hqsub⟩ := hu
      have hq_nu : ¬ IsUnit q := fun hunit ↦ hN_ne (Ideal.eq_top_of_isUnit_mem N hqN hunit)
      have hsub : q.nnrealZeroSet ⊆ (nnrealSqRealVertex u).1.nnrealZeroSet := by
        rw [nnrealZeroSet_nnrealSqRealVertex]
        exact hqsub
      exact mem_of_nnrealZeroSet_subset_of_maximal_isClique hM' (hNM ⟨q, hq_nu⟩ hqN) hsub
    · exact hIp ⟨q, hqN, (ContinuousMap.zeroSet_nnrealToRealHom q).ge⟩

/-- For every maximal clique $M'$ in $\Gamma(C_+(X))$, `nonnegPrimeCliqueOfMaximal M'` is
contained in $M'$. -/
theorem nonnegPrimeCliqueOfMaximal_subset {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M') :
    nonnegPrimeCliqueOfMaximal M' ⊆ M' := by
  have hsub : ContinuousMap.primeCliqueOfMaximal (realLiftOfMaximalClique M') ⊆
      realLiftOfMaximalClique M' :=
    ContinuousMap.primeCliqueOfMaximal_subset_of_maximal
      (maximal_isClique_realLiftOfMaximalClique hM')
  calc
    nonnegPrimeCliqueOfMaximal M'
      = ContinuousMap.nnrealToRealGraphEmb X ⁻¹'
          ContinuousMap.primeCliqueOfMaximal (realLiftOfMaximalClique M') := rfl
    _ ⊆ ContinuousMap.nnrealToRealGraphEmb X ⁻¹' realLiftOfMaximalClique M' :=
        Set.preimage_mono hsub
    _ = M' := preimage_realLiftOfMaximalClique hM'

/-- For every maximal clique $M'$ in $\Gamma(C_+(X))$, `nonnegPrimeCliqueOfMaximal M'` is a
prime clique in $\Gamma(C_+(X))$. -/
theorem isPrimeClique_nonnegPrimeCliqueOfMaximal {M' : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hM' : Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique M') :
    (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique (nonnegPrimeCliqueOfMaximal M') := by
  have hM : Maximal (ContinuousMap.zeroSetGraph X).IsClique (realLiftOfMaximalClique M') :=
    maximal_isClique_realLiftOfMaximalClique hM'
  refine isPrimeClique_preimage_nnrealToRealGraphEmb_of_sq_closed
    (ContinuousMap.isPrimeClique_primeCliqueOfMaximal hM) fun u hu ↦ ?_
  rw [ContinuousMap.mem_primeCliqueOfMaximal_iff] at hu ⊢
  obtain ⟨N, hN_ne, hNM, hv⟩ := hu
  refine ⟨N, hN_ne, hNM, fun p hNp ↦ ?_⟩
  rw [ContinuousMap.nnrealToRealGraphEmb_apply, nnrealToRealHom_nnrealSqRealVertex, sq]
  exact (ContinuousMap.stoneCechGermIdeal p).mul_mem_left u.1 (hv p hNp)

/-- Concrete witness on `Fin 3` showing that `nonnegPrimeCliqueOfMaximal M'` need not arise from
any ideal of $C_+(X)$. -/
theorem exists_maximal_isClique_nonnegPrimeCliqueOfMaximal_not_ideal_fin_three :
    ∃ M' : Set {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f},
      Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique M' ∧
      (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsPrimeClique (nonnegPrimeCliqueOfMaximal M') ∧
      ¬ ∃ I : Ideal C(Fin 3, ℝ≥0),
        {u : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ I} = nonnegPrimeCliqueOfMaximal M' := by
  classical
  let M' : Set {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} :=
    {u | (u.1 0 = 0 ∧ u.1 1 = 0) ∨ (u.1 1 = 0 ∧ u.1 2 = 0) ∨ (u.1 0 = 0 ∧ u.1 2 = 0)}
  have hM'_clique : (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique M' := by
    intro u hu v hv huv
    refine ⟨huv, ?_⟩
    rcases hu with ⟨hu0, hu1⟩ | ⟨hu1, hu2⟩ | ⟨hu0, hu2⟩ <;>
      rcases hv with ⟨hv0, hv1⟩ | ⟨hv1, hv2⟩ | ⟨hv0, hv2⟩
    · exact ⟨0, hu0, hv0⟩
    · exact ⟨1, hu1, hv1⟩
    · exact ⟨0, hu0, hv0⟩
    · exact ⟨1, hu1, hv1⟩
    · exact ⟨1, hu1, hv1⟩
    · exact ⟨2, hu2, hv2⟩
    · exact ⟨0, hu0, hv0⟩
    · exact ⟨2, hu2, hv2⟩
    · exact ⟨0, hu0, hv0⟩
  let e01 : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 2 then 1 else 0, continuous_of_discreteTopology⟩
  let e12 : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 0 then 1 else 0, continuous_of_discreteTopology⟩
  let e02 : C(Fin 3, ℝ≥0) := ⟨fun i ↦ if i = 1 then 1 else 0, continuous_of_discreteTopology⟩
  have he01_nu : ¬ IsUnit e01 := by
    rw [ContinuousMap.isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨0, by simp [e01]⟩
  have he12_nu : ¬ IsUnit e12 := by
    rw [ContinuousMap.isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨1, by simp [e12]⟩
  have he02_nu : ¬ IsUnit e02 := by
    rw [ContinuousMap.isUnit_nnreal_iff_forall_ne_zero]; push Not; exact ⟨0, by simp [e02]⟩
  let v01 : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e01, he01_nu⟩
  let v12 : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e12, he12_nu⟩
  let v02 : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e02, he02_nu⟩
  have hv01_M' : v01 ∈ M' := Or.inl ⟨by simp [v01, e01], by simp [v01, e01]⟩
  have hv12_M' : v12 ∈ M' := Or.inr (Or.inl ⟨by simp [v12, e12], by simp [v12, e12]⟩)
  have hv02_M' : v02 ∈ M' := Or.inr (Or.inr ⟨by simp [v02, e02], by simp [v02, e02]⟩)
  have hM' : Maximal (ContinuousMap.nnrealZeroSetGraph (Fin 3)).IsClique M' := by
    refine ⟨hM'_clique, fun T hT hsub u huT ↦ ?_⟩
    by_contra huM'
    have hnot_pair : ∀ a b : Fin 3, a ≠ b → ¬ (u.1 a = 0 ∧ u.1 b = 0) := by
      intro a b hab ⟨ha, hb⟩
      fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab)
      · exact huM' (Or.inl ⟨ha, hb⟩)
      · exact huM' (Or.inr (Or.inr ⟨ha, hb⟩))
      · exact huM' (Or.inl ⟨hb, ha⟩)
      · exact huM' (Or.inr (Or.inl ⟨ha, hb⟩))
      · exact huM' (Or.inr (Or.inr ⟨hb, ha⟩))
      · exact huM' (Or.inr (Or.inl ⟨hb, ha⟩))
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty u.1).mpr u.2)
    have hdisj : ∀ (w : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f}) (a b : Fin 3),
        a ≠ b → (∀ i : Fin 3, w.1 i = 0 ↔ i = a ∨ i = b) →
        u.1 a ≠ 0 → u.1 b ≠ 0 → False := by
      intro w a b hab hw ha_ne hb_ne
      have hwM' : w ∈ M' := by
        fin_cases a <;> fin_cases b <;> (try exact absurd rfl hab)
        · exact Or.inl ⟨(hw 0).mpr (.inl rfl), (hw 1).mpr (.inr rfl)⟩
        · exact Or.inr (Or.inr ⟨(hw 0).mpr (.inl rfl), (hw 2).mpr (.inr rfl)⟩)
        · exact Or.inl ⟨(hw 0).mpr (.inr rfl), (hw 1).mpr (.inl rfl)⟩
        · exact Or.inr (Or.inl ⟨(hw 1).mpr (.inl rfl), (hw 2).mpr (.inr rfl)⟩)
        · exact Or.inr (Or.inr ⟨(hw 0).mpr (.inr rfl), (hw 2).mpr (.inl rfl)⟩)
        · exact Or.inr (Or.inl ⟨(hw 1).mpr (.inr rfl), (hw 2).mpr (.inl rfl)⟩)
      have hne : u ≠ w := fun heq ↦ huM' (heq ▸ hwM')
      obtain ⟨x, hux, hwx⟩ := (hT huT (hsub hwM') hne).2
      rcases (hw x).mp hwx with rfl | rfl
      · exact ha_ne hux
      · exact hb_ne hux
    fin_cases x₀
    · have h1 : u.1 1 ≠ 0 := fun h1 ↦ hnot_pair 0 1 (by decide) ⟨hx₀, h1⟩
      have h2 : u.1 2 ≠ 0 := fun h2 ↦ hnot_pair 0 2 (by decide) ⟨hx₀, h2⟩
      exact hdisj v12 1 2 (by decide)
        (fun i ↦ by fin_cases i <;> simp [v12, e12]) h1 h2
    · have h0 : u.1 0 ≠ 0 := fun h0 ↦ hnot_pair 0 1 (by decide) ⟨h0, hx₀⟩
      have h2 : u.1 2 ≠ 0 := fun h2 ↦ hnot_pair 1 2 (by decide) ⟨hx₀, h2⟩
      exact hdisj v02 0 2 (by decide)
        (fun i ↦ by fin_cases i <;> simp [v02, e02]) h0 h2
    · have h0 : u.1 0 ≠ 0 := fun h0 ↦ hnot_pair 0 2 (by decide) ⟨h0, hx₀⟩
      have h1 : u.1 1 ≠ 0 := fun h1 ↦ hnot_pair 1 2 (by decide) ⟨h1, hx₀⟩
      exact hdisj v01 0 1 (by decide)
        (fun i ↦ by fin_cases i <;> simp [v01, e01]) h0 h1
  have hclopen_germ : ∀ (f : C(Fin 3, ℝ≥0)) (p : StoneCech (Fin 3)),
      f ∈ ContinuousMap.stoneCechNonnegMaximalIdeal p →
      ContinuousMap.nnrealToRealHom f ∈ ContinuousMap.stoneCechGermIdeal p := by
    intro f p hf
    rw [ContinuousMap.mem_stoneCechNonnegMaximalIdeal_iff] at hf
    rw [ContinuousMap.mem_stoneCechGermIdeal_iff, ContinuousMap.zeroSet_nnrealToRealHom]
    let ind : Fin 3 → unitInterval := fun i ↦ if i ∈ f.nnrealZeroSet then 0 else 1
    let hc_ind : Continuous ind := continuous_of_discreteTopology
    let g : StoneCech (Fin 3) → unitInterval := stoneCechExtend hc_ind
    have hg_cont : Continuous g := continuous_stoneCechExtend hc_ind
    have hrange : ∀ q : StoneCech (Fin 3), g q = 0 ∨ g q = 1 := fun q ↦ by
      have hmem : q ∈ closure (Set.range (stoneCechUnit (α := Fin 3))) := by
        rw [denseRange_stoneCechUnit.closure_range]
        exact Set.mem_univ q
      have hcl : closure (Set.range (stoneCechUnit (α := Fin 3))) ⊆
          g ⁻¹' ({(0 : unitInterval), 1} : Set unitInterval) := by
        refine closure_minimal ?_ ((isClosed_singleton.union isClosed_singleton).preimage hg_cont)
        rintro _ ⟨i, rfl⟩
        change g (stoneCechUnit i) ∈ ({(0 : unitInterval), 1} : Set unitInterval)
        dsimp only [g]
        rw [stoneCechExtend_stoneCechUnit]
        dsimp only [ind]
        split_ifs <;> simp
      exact hcl hmem
    have hopen : IsOpen (g ⁻¹' {(0 : unitInterval)}) := by
      have heq_set : g ⁻¹' {(0 : unitInterval)} = g ⁻¹' ({(1 : unitInterval)}ᶜ) := by
        ext r
        rcases hrange r with hr | hr <;> simp [hr, zero_ne_one]
      rw [heq_set]
      exact isClosed_singleton.isOpen_compl.preimage hg_cont
    have hsub : g ⁻¹' {(0 : unitInterval)} ⊆ closure (stoneCechUnit '' f.nnrealZeroSet) := by
      intro q hq
      refine closure_mono ?_ (denseRange_stoneCechUnit.open_subset_closure_inter hopen hq)
      rintro _ ⟨hq0, ⟨i, rfl⟩⟩
      refine ⟨i, ?_, rfl⟩
      have hi : g (stoneCechUnit i) = (0 : unitInterval) := hq0
      dsimp only [g] at hi
      rw [stoneCechExtend_stoneCechUnit] at hi
      dsimp only [ind] at hi
      split_ifs at hi
      · assumption
      · exact absurd hi one_ne_zero
    have hcl_sub : closure (stoneCechUnit '' f.nnrealZeroSet) ⊆ g ⁻¹' {(0 : unitInterval)} := by
      refine closure_minimal ?_ (isClosed_singleton.preimage hg_cont)
      rintro _ ⟨i, hi, rfl⟩
      change g (stoneCechUnit i) = (0 : unitInterval)
      dsimp only [g]
      rw [stoneCechExtend_stoneCechUnit]
      dsimp only [ind]
      split_ifs
      rfl
    exact mem_interior.mpr ⟨g ⁻¹' {(0 : unitInterval)}, hsub, hopen, hcl_sub hf⟩
  have hv01_prime : v01 ∈ nonnegPrimeCliqueOfMaximal M' := by
    rw [mem_nonnegPrimeCliqueOfMaximal_iff_of_maximal hM']
    let N : Ideal C(Fin 3, ℝ≥0) :=
      { carrier := {f : C(Fin 3, ℝ≥0) | f 0 = 0 ∧ f 1 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ⟨hf0, hf1⟩ ⟨hg0, hg1⟩ ↦ ⟨by simp [hf0, hg0], by simp [hf1, hg1]⟩
        smul_mem' := fun r _ ⟨hf0, hf1⟩ ↦ ⟨by simp [hf0], by simp [hf1]⟩ }
    refine ⟨N, fun htop ↦ ?_, fun u hu ↦ Or.inl hu, fun p hNp ↦ hclopen_germ e01 p (hNp ?_)⟩
    · have h1 : (1 : C(Fin 3, ℝ≥0)) ∈ N := htop ▸ Submodule.mem_top
      exact one_ne_zero h1.1
    · exact ⟨by simp [e01], by simp [e01]⟩
  have hv12_prime : v12 ∈ nonnegPrimeCliqueOfMaximal M' := by
    rw [mem_nonnegPrimeCliqueOfMaximal_iff_of_maximal hM']
    let N : Ideal C(Fin 3, ℝ≥0) :=
      { carrier := {f : C(Fin 3, ℝ≥0) | f 1 = 0 ∧ f 2 = 0}
        zero_mem' := ⟨rfl, rfl⟩
        add_mem' := fun ⟨hf1, hf2⟩ ⟨hg1, hg2⟩ ↦ ⟨by simp [hf1, hg1], by simp [hf2, hg2]⟩
        smul_mem' := fun r _ ⟨hf1, hf2⟩ ↦ ⟨by simp [hf1], by simp [hf2]⟩ }
    refine ⟨N, fun htop ↦ ?_, fun u hu ↦ Or.inr (Or.inl hu),
      fun p hNp ↦ hclopen_germ e12 p (hNp ?_)⟩
    · have h1 : (1 : C(Fin 3, ℝ≥0)) ∈ N := htop ▸ Submodule.mem_top
      exact one_ne_zero h1.1
    · exact ⟨by simp [e12], by simp [e12]⟩
  refine ⟨M', hM', isPrimeClique_nonnegPrimeCliqueOfMaximal hM', ?_⟩
  rintro ⟨I, hI⟩
  have h1 : e01 ∈ I := by
    have : v01 ∈ {u : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ I} := hI ▸ hv01_prime
    exact this
  have h2 : e12 ∈ I := by
    have : v12 ∈ {u : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} | u.1 ∈ I} := hI ▸ hv12_prime
    exact this
  have hsum_nu : ¬ IsUnit (e01 + e12) := by
    rw [ContinuousMap.isUnit_nnreal_iff_forall_ne_zero]
    push Not
    exact ⟨1, by simp [e01, e12]⟩
  let vsum : {f : C(Fin 3, ℝ≥0) // ¬ IsUnit f} := ⟨e01 + e12, hsum_nu⟩
  have hvsum_mem : vsum ∈ nonnegPrimeCliqueOfMaximal M' := by
    rw [← hI]
    exact I.add_mem h1 h2
  have hvsum_M' : vsum ∈ M' := nonnegPrimeCliqueOfMaximal_subset hM' hvsum_mem
  rcases hvsum_M' with ⟨h0, _⟩ | ⟨_, h2'⟩ | ⟨h0, _⟩
  · simp [vsum, e01, e12] at h0
  · simp [vsum, e01, e12] at h2'
  · simp [vsum, e01, e12] at h0

end PrimeCliques

/-! ### 2. Neighbourhood properties of $\Gamma(C_+(X))$ -/

section NeighbourhoodProperties

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Containment of closed neighbourhoods in $\Gamma(C_+(X))$ characterizes inclusion of zero
sets: $N[u] \subseteq N[v] \iff Z_+(u) \subseteq Z_+(v)$, for any topological space $X$. -/
theorem closedNeighborSet_nnrealZeroSetGraph_subset_iff
    (u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet u ⊆
      (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet v ↔
      u.1.nnrealZeroSet ⊆ v.1.nnrealZeroSet := by
  refine ⟨fun hsub x₀ hx₀ ↦ ?_, fun hsub w hw ↦ ?_⟩
  · have hu_in_v : u ∈ (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet v :=
      hsub ((ContinuousMap.nnrealZeroSetGraph X).self_mem_closedNeighborSet u)
    have huv_ne : (u.1.nnrealZeroSet ∩ v.1.nnrealZeroSet).Nonempty := by
      rcases ((ContinuousMap.nnrealZeroSetGraph X).mem_closedNeighborSet v u).mp hu_in_v with
        huv | hadj
      · rw [huv, Set.inter_self]
        exact Set.nonempty_iff_ne_empty.mpr
          (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty v.1).mpr v.2)
      · exact Set.inter_comm _ _ ▸ hadj.2
    by_contra hx₀v
    have hv_pos : (0 : ℝ) < (v.1 x₀ : ℝ) :=
      NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hx₀v)
    let w0 : C(X, ℝ≥0) :=
      ⟨fun x ↦ Real.toNNReal ((v.1 x₀ : ℝ) / 2 - (v.1 x : ℝ)),
        continuous_real_toNNReal.comp
          (continuous_const.sub (NNReal.continuous_coe.comp v.1.continuous))⟩
    have hw0_x₀ : w0 x₀ = 0 := by
      change Real.toNNReal ((v.1 x₀ : ℝ) / 2 - (v.1 x₀ : ℝ)) = 0
      exact Real.toNNReal_of_nonpos (by linarith)
    have hw0_nu : ¬ IsUnit w0 := by
      rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty]
      intro he
      have hx : x₀ ∈ w0.nnrealZeroSet := hw0_x₀
      rw [he] at hx
      exact hx
    let w : {f : C(X, ℝ≥0) // ¬ IsUnit f} := ⟨w0, hw0_nu⟩
    have hw_disj : v.1.nnrealZeroSet ∩ w0.nnrealZeroSet = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, ContinuousMap.mem_nnrealZeroSet_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hvy hwy
      have h0 : Real.toNNReal ((v.1 x₀ : ℝ) / 2 - (v.1 y : ℝ)) = 0 := hwy
      rw [hvy, NNReal.coe_zero, sub_zero, Real.toNNReal_eq_zero] at h0
      linarith
    have hw_in_u : w ∈ (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet u := by
      by_cases hwu : w = u
      · subst hwu; simp
      · refine Or.inr ⟨Ne.symm hwu, ⟨x₀, hx₀, hw0_x₀⟩⟩
    rcases ((ContinuousMap.nnrealZeroSetGraph X).mem_closedNeighborSet v w).mp
        (hsub hw_in_u) with hwv | hadj
    · obtain ⟨y, _, hyw⟩ := huv_ne
      have hy_w0 : y ∈ w0.nnrealZeroSet := by
        change w.1 y = 0
        rw [hwv]
        exact hyw
      have : y ∈ v.1.nnrealZeroSet ∩ w0.nnrealZeroSet := ⟨hyw, hy_w0⟩
      rw [hw_disj] at this
      exact this
    · obtain ⟨y, hy⟩ := hadj.2
      rw [hw_disj] at hy
      exact hy
  · rcases ((ContinuousMap.nnrealZeroSetGraph X).mem_closedNeighborSet u w).mp hw with
      hwu | hadj
    · by_cases huv : u = v
      · rw [hwu, huv]; simp
      · refine Or.inr ⟨fun h ↦ huv (h.trans hwu).symm, ?_⟩
        obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr
          (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty u.1).mpr u.2)
        exact ⟨x, hsub hx, hwu ▸ hx⟩
    · by_cases hwv : w = v
      · subst hwv; simp
      · obtain ⟨x, hux, hwx⟩ := hadj.2
        exact Or.inr ⟨Ne.symm hwv, ⟨x, hsub hux, hwx⟩⟩

/-- Every graph isomorphism $\varphi \colon \Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$
preserves and reflects zero-set inclusion:
$Z_+(u) \subseteq Z_+(v) \iff Z_+(\varphi(u)) \subseteq Z_+(\varphi(v))$. -/
theorem nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    u.1.nnrealZeroSet ⊆ v.1.nnrealZeroSet ↔
      (φ u).1.nnrealZeroSet ⊆ (φ v).1.nnrealZeroSet := by
  rw [← closedNeighborSet_nnrealZeroSetGraph_subset_iff,
    ← closedNeighborSet_nnrealZeroSetGraph_subset_iff,
    ← φ.image_closedNeighborSet u, ← φ.image_closedNeighborSet v,
    Set.image_subset_image_iff φ.injective]

/-- Every graph isomorphism $\varphi \colon \Gamma(C_+(X)) \simeq_{\mathrm{g}} \Gamma(C_+(Y))$
preserves and reflects equality of zero sets. -/
theorem nnrealZeroSet_eq_iff_of_nnrealZeroSetGraph_iso
    (φ : ContinuousMap.nnrealZeroSetGraph X ≃g ContinuousMap.nnrealZeroSetGraph Y)
    (u v : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    u.1.nnrealZeroSet = v.1.nnrealZeroSet ↔
      (φ u).1.nnrealZeroSet = (φ v).1.nnrealZeroSet := by
  simp only [Set.Subset.antisymm_iff, nnrealZeroSet_subset_iff_of_nnrealZeroSetGraph_iso φ]

/-- A vertex $v$ in a simple graph $G$ is simplicial iff its closed neighbourhood $N[v]$ is a
clique in $G$. -/
theorem isSimplicial_iff_isClique_closedNeighborSet {V : Type*} (G : SimpleGraph V) (v : V) :
    G.IsSimplicial v ↔ G.IsClique (G.closedNeighborSet v) := by
  rw [SimpleGraph.isSimplicial_iff, SimpleGraph.closedNeighborSet_def, SimpleGraph.isClique_insert]
  exact ⟨fun h ↦ ⟨h, fun _ hw _ ↦ hw⟩, fun h ↦ h.1⟩

/-- In a first-countable Tychonoff space $X$, every point $p \in X$ is the exact zero set of
some $g \in C(X, \mathbb{R}_{\ge 0})$. -/
theorem exists_nnrealZeroSet_eq_singleton_of_firstCountable
    [T35Space X] [FirstCountableTopology X] (p : X) :
    ∃ g : C(X, ℝ≥0), g.nnrealZeroSet = {p} := by
  classical
  obtain ⟨U, hU⟩ := Filter.exists_antitone_basis (𝓝 p)
  choose φ hφ using fun n : ℕ ↦
    CompletelyRegularSpace.completely_regular_isOpen p (interior (U n)) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr (hU.mem n))
  let term : ℕ → X → ℝ := fun n x ↦ ((1 : ℝ) / 2) ^ n * (φ n x : ℝ)
  have hterm_cont : ∀ n : ℕ, Continuous (term n) := fun n ↦
    continuous_const.mul (continuous_subtype_val.comp (hφ n).1)
  have hterm_bound : ∀ n : ℕ, ∀ x : X, ‖term n x‖ ≤ ((1 : ℝ) / 2) ^ n := fun n x ↦ by
    have h01 : 0 ≤ (φ n x : ℝ) ∧ (φ n x : ℝ) ≤ 1 := (φ n x).2
    have hnonneg : 0 ≤ term n x := mul_nonneg (by positivity) h01.1
    rw [Real.norm_of_nonneg hnonneg]
    exact mul_le_of_le_one_right (by positivity) h01.2
  have hG_cont : Continuous fun x : X ↦ ∑' n : ℕ, term n x :=
    continuous_tsum hterm_cont summable_geometric_two hterm_bound
  have hG_nonneg : ∀ x : X, 0 ≤ ∑' n : ℕ, term n x := fun x ↦
    tsum_nonneg fun n ↦ mul_nonneg (by positivity) (φ n x).2.1
  let gFun : X → ℝ≥0 := fun x ↦ ⟨∑' n : ℕ, term n x, hG_nonneg x⟩
  let g : C(X, ℝ≥0) := ⟨gFun, continuous_induced_rng.mpr hG_cont⟩
  refine ⟨g, ?_⟩
  ext x
  rw [ContinuousMap.mem_nnrealZeroSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne
    have hmem : {x}ᶜ ∈ 𝓝 p := isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hne)
    obtain ⟨n, hn⟩ := hU.mem_iff.mp hmem
    have hx_not_int : x ∉ interior (U n) := fun hxin ↦
      (hn (interior_subset hxin)) rfl
    have hφ1 : (φ n x : ℝ) = 1 := congrArg Subtype.val ((hφ n).2.2 hx_not_int)
    have hsum : Summable (fun k : ℕ ↦ term k x) :=
      Summable.of_norm_bounded summable_geometric_two fun k ↦ hterm_bound k x
    have hle : term n x ≤ ∑' k : ℕ, term k x :=
      hsum.le_tsum n fun k _ ↦ mul_nonneg (by positivity) (φ k x).2.1
    have hpos : (0 : ℝ) < term n x := by
      change 0 < ((1 : ℝ) / 2) ^ n * (φ n x : ℝ)
      rw [hφ1, mul_one]
      positivity
    have hx_val : (g x : ℝ) = 0 := congrArg Subtype.val hx
    change ∑' k : ℕ, term k x = 0 at hx_val
    linarith
  · apply NNReal.coe_injective
    change ∑' n : ℕ, term n x = 0
    rw [hx]
    have hzero : ∀ n : ℕ, term n p = 0 := fun n ↦ by
      change ((1 : ℝ) / 2) ^ n * (φ n p : ℝ) = 0
      simp [congrArg Subtype.val (hφ n).2.1]
    simp [hzero]

/-- In a first-countable Tychonoff space $X$, a vertex $u$ in $\Gamma(C_+(X))$ is simplicial iff
its zero set $Z_+(u)$ is a singleton. -/
theorem isSimplicial_nnrealZeroSetGraph_iff_singleton
    [T35Space X] [FirstCountableTopology X] (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealZeroSetGraph X).IsSimplicial u ↔
      ∃ p : X, u.1.nnrealZeroSet = {p} := by
  rw [isSimplicial_iff_isClique_closedNeighborSet]
  refine ⟨fun hcl ↦ ?_, ?_⟩
  · obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr
      (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty u.1).mpr u.2)
    refine ⟨p, ?_⟩
    ext q
    refine ⟨fun hq ↦ ?_, fun hq ↦ (Set.mem_singleton_iff.mp hq) ▸ hp⟩
    by_contra hqp
    obtain ⟨g, hg⟩ := exists_nnrealZeroSet_eq_singleton_of_firstCountable p
    obtain ⟨h, hh⟩ := exists_nnrealZeroSet_eq_singleton_of_firstCountable q
    have hg_nu : ¬ IsUnit g := by
      rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty, hg]
      exact Set.singleton_ne_empty p
    have hh_nu : ¬ IsUnit h := by
      rw [ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty, hh]
      exact Set.singleton_ne_empty q
    let vg : {f : C(X, ℝ≥0) // ¬ IsUnit f} := ⟨g, hg_nu⟩
    let vh : {f : C(X, ℝ≥0) // ¬ IsUnit f} := ⟨h, hh_nu⟩
    have hvg_in : vg ∈ (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet u := by
      by_cases heq : vg = u
      · subst heq; simp
      · refine Or.inr ⟨Ne.symm heq, ⟨p, hp, ?_⟩⟩
        change p ∈ g.nnrealZeroSet
        rw [hg]
        exact Set.mem_singleton p
    have hvh_in : vh ∈ (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet u := by
      by_cases heq : vh = u
      · subst heq; simp
      · refine Or.inr ⟨Ne.symm heq, ⟨q, hq, ?_⟩⟩
        change q ∈ h.nnrealZeroSet
        rw [hh]
        exact Set.mem_singleton q
    have hne : vg ≠ vh := fun heq ↦ by
      have hz := congrArg (fun z : {f : C(X, ℝ≥0) // ¬ IsUnit f} ↦ z.1.nnrealZeroSet) heq
      change g.nnrealZeroSet = h.nnrealZeroSet at hz
      rw [hg, hh] at hz
      have hp_mem : p ∈ ({q} : Set X) := hz ▸ Set.mem_singleton p
      exact hqp (Set.mem_singleton_iff.mp hp_mem).symm
    obtain ⟨r, hr1, hr2⟩ := (hcl hvg_in hvh_in hne).2
    change r ∈ g.nnrealZeroSet at hr1
    change r ∈ h.nnrealZeroSet at hr2
    rw [hg, Set.mem_singleton_iff] at hr1
    rw [hh, Set.mem_singleton_iff] at hr2
    exact hqp (hr1.symm.trans hr2).symm
  · rintro ⟨p, hp⟩ v hv w hw hvw
    refine ⟨hvw, ⟨p, ?_, ?_⟩⟩
    · rcases ((ContinuousMap.nnrealZeroSetGraph X).mem_closedNeighborSet u v).mp hv with
        rfl | hadj
      · rw [hp]; exact Set.mem_singleton p
      · obtain ⟨x, hux, hvx⟩ := hadj.2
        rw [hp, Set.mem_singleton_iff] at hux
        exact hux ▸ hvx
    · rcases ((ContinuousMap.nnrealZeroSetGraph X).mem_closedNeighborSet u w).mp hw with
        rfl | hadj
      · rw [hp]; exact Set.mem_singleton p
      · obtain ⟨x, hux, hwx⟩ := hadj.2
        rw [hp, Set.mem_singleton_iff] at hux
        exact hux ▸ hwx

/-- Equivalent subsingleton formulation of simpliciality in $\Gamma(C_+(X))$ for first-countable
Tychonoff spaces. -/
theorem isSimplicial_nnrealZeroSetGraph_iff_subsingleton
    [T35Space X] [FirstCountableTopology X] (u : {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealZeroSetGraph X).IsSimplicial u ↔ u.1.nnrealZeroSet.Subsingleton := by
  rw [isSimplicial_nnrealZeroSetGraph_iff_singleton]
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ Set.subsingleton_singleton, fun hsub ↦ ?_⟩
  obtain ⟨p, hp⟩ := Set.nonempty_iff_ne_empty.mpr
    (mt (ContinuousMap.isUnit_nnreal_iff_nnrealZeroSet_eq_empty u.1).mpr u.2)
  exact ⟨p, hsub.eq_singleton_of_mem hp⟩

/-- The closed common neighbourhood of a vertex set $P$ in $\Gamma(C_+(X))$ equals the indexed
intersection $\bigcap_{f \in P} N[f]$ (including at $P = \emptyset$, where both equal `Set.univ`).
-/
theorem closedCommonNeighbors_nnreal_eq_biInter
    (P : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}) :
    (ContinuousMap.nnrealZeroSetGraph X).closedCommonNeighbors P =
      ⋂ f ∈ P, (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet f := by
  ext v
  simp [SimpleGraph.mem_closedCommonNeighbors_iff]

/-- Every prime clique $P$ in $\Gamma(C_+(X))$ is contained in a maximal clique given by its
closed common neighbourhood `(ContinuousMap.nnrealZeroSetGraph X).closedCommonNeighbors P`. -/
theorem maximal_isClique_closedCommonNeighbors_of_isPrimeClique
    {P : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hP : (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique P) :
    Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique
      ((ContinuousMap.nnrealZeroSetGraph X).closedCommonNeighbors P) ∧
      P ⊆ (ContinuousMap.nnrealZeroSetGraph X).closedCommonNeighbors P :=
  ⟨SimpleGraph.maximal_isClique_closedCommonNeighbors hP,
    hP.isClique.subset_closedCommonNeighbors⟩

/-- Intersection-of-closed-neighbourhoods phrasing of the maximal clique containing a prime
clique $P$ in $\Gamma(C_+(X))$. -/
theorem maximal_isClique_biInter_closedNeighborSet_of_isPrimeClique
    {P : Set {f : C(X, ℝ≥0) // ¬ IsUnit f}}
    (hP : (ContinuousMap.nnrealZeroSetGraph X).IsPrimeClique P) :
    Maximal (ContinuousMap.nnrealZeroSetGraph X).IsClique
      (⋂ f ∈ P, (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet f) ∧
      P ⊆ ⋂ f ∈ P, (ContinuousMap.nnrealZeroSetGraph X).closedNeighborSet f := by
  rw [← closedCommonNeighbors_nnreal_eq_biInter]
  exact maximal_isClique_closedCommonNeighbors_of_isPrimeClique hP

end NeighbourhoodProperties

end Papers.arxiv_2407_08235

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Brennan, Susan Morey, "Regular
   Edges, Matchings and Hilbert Series", arXiv:2412.10335, https://arxiv.org/abs/2412.10335,
   DOI: https://doi.org/10.1007/s10801-025-01495-3. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10335.Defs
public import Papers.arxiv_2412_10335.HilbertSeries
public import Papers.arxiv_2412_10335.RegularEdges
public import Papers.arxiv_2412_10335.RegularSequences

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2412_10335.AssociatedPrimes
import TauCeti.RingTheory.MvPolynomial.Noetherian

/-!
# Example 7.9: Non-Edge Linear Binomial Regular Sequence (Section 7)

This module formalizes the concluding worked example (Example 7.9) of Brennan and Morey,
*Regular Edges, Matchings and Hilbert Series* (`arXiv:2412.10335`):

- `example79Graph`: the 6-vertex tree with edge ideal
  `(x₁x₂, x₂x₃, x₂x₄, x₄x₅, x₄x₆)`.
- `example79Contracted`: the 3-vertex triangle on `{x₁, x₃, x₄}` with loops at `{x₁, x₄}`
  corresponding to `R / (I, x₁ + x₂, x₄ + x₆, x₃ + x₅)`.
- `example79Polarized`: its 5-vertex polarization (triangle with whiskers `{x₁, x₂}` and
  `{x₄, x₆}`).
- `example79Graph_isRegular_and_hVector`: proves that `[x₁ + x₂, x₄ + x₆, x₃ + x₅]` is a
  regular sequence on `example79Graph.EdgeRing k`, that all three graphs share the `h`-series
  `1 + 2t - 2t²`, and that their common `h`-vector is `(1, 2, -2)`.
-/

open MvPolynomial

namespace Papers.arxiv_2412_10335

public section

/-- Decidable adjacency function for the 6-vertex tree of Example 7.9. -/
private def example79Adj (u v : Fin 6) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 1 && v == 2) || (u == 2 && v == 1) ||
  (u == 1 && v == 3) || (u == 3 && v == 1) || (u == 3 && v == 4) || (u == 4 && v == 3) ||
  (u == 3 && v == 5) || (u == 5 && v == 3)

/-- The 6-vertex tree of Example 7.9 on `Fin 6` (`i = x_{i+1}`), with edges
`x₁x₂, x₂x₃, x₂x₄, x₄x₅, x₄x₆`. -/
def example79Graph : SimpleGraph (Fin 6) where
  Adj u v := example79Adj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Local decidability of adjacency in `example79Graph`. -/
private local instance instDecidableRelExample79Graph : DecidableRel example79Graph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (example79Adj u v = true))

/-- Adjacency in `example79Graph`. -/
@[simp]
theorem example79Graph_adj (u v : Fin 6) :
    example79Graph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) ∨
      (u = 3 ∧ v = 5) ∨ (u = 5 ∧ v = 3) := by
  fin_cases u <;> fin_cases v <;> decide

/-- The 3-vertex contracted loop-graph of Example 7.9 on `Fin 3` (`0 = x₁, 1 = x₃, 2 = x₄`):
a triangle with loops at `x₁` and `x₄` (and no loop at `x₃`). -/
def example79Contracted : LoopGraph (Fin 3) where
  base := ⊤
  loops := {0, 2}

/-- Adjacency in the underlying simple graph of `example79Contracted` (complete graph `K₃`). -/
@[simp]
theorem example79Contracted_base_adj (u v : Fin 3) :
    example79Contracted.base.Adj u v ↔ u ≠ v := by
  rfl

/-- Loop membership in `example79Contracted`. -/
@[simp]
theorem mem_example79Contracted_loops (v : Fin 3) :
    v ∈ example79Contracted.loops ↔ v = 0 ∨ v = 2 := by
  rfl

/-- Decidable adjacency function for the 5-vertex polarization of Example 7.9. -/
private def example79PolarizedAdj (u v : Fin 5) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) || (u == 0 && v == 2) || (u == 2 && v == 0) ||
  (u == 0 && v == 3) || (u == 3 && v == 0) || (u == 2 && v == 3) || (u == 3 && v == 2) ||
  (u == 3 && v == 4) || (u == 4 && v == 3)

/-- The 5-vertex polarization of `example79Contracted` depicted in Example 7.9 on `Fin 5`
(`0 = x₁, 1 = x₂, 2 = x₃, 3 = x₄, 4 = x₆`): a triangle `{x₁, x₃, x₄}` with whiskers
`{x₁, x₂}` and `{x₄, x₆}`. -/
def example79Polarized : SimpleGraph (Fin 5) where
  Adj u v := example79PolarizedAdj u v = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

/-- Local decidability of adjacency in `example79Polarized`. -/
private local instance instDecidableRelExample79Polarized : DecidableRel example79Polarized.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (example79PolarizedAdj u v = true))

/-- Adjacency in `example79Polarized`. -/
@[simp]
theorem example79Polarized_adj (u v : Fin 5) :
    example79Polarized.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
      (u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨
      (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
  fin_cases u <;> fin_cases v <;> decide

private lemma liftₐ_mk' {R A B : Type*} [CommSemiring R] [Ring A] [Algebra R A]
    [Semiring B] [Algebra R B] (I : Ideal A) [I.IsTwoSided] (f : A →ₐ[R] B)
    (hI : ∀ a ∈ I, f a = 0) (x : A) :
    Ideal.Quotient.liftₐ I f hI (Ideal.Quotient.mk I x) = f x := by
  rw [← Ideal.Quotient.mkₐ_eq_mk R I, ← AlgHom.comp_apply, Ideal.Quotient.liftₐ_comp]

private lemma edgeRingVar_mul_zero {V R : Type*} [CommRing R] (G : LoopGraph V) {u v : V}
    (huv : G.Adj u v) : G.edgeRingVar R u * G.edgeRingVar R v = 0 := by
  rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingVar_def, ← map_mul, LoopGraph.edgeRingMk_def]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (G.mul_X_mem_edgeIdeal_of_adj R huv)

private noncomputable def contractPairPolyHom {V : Type*} (R : Type*) [CommRing R]
    {x y : V} (hxy : x ≠ y) : MvPolynomial V R →ₐ[R] MvPolynomial {v : V // v ≠ y} R := by
  classical
  exact MvPolynomial.aeval fun v ↦
    if hv : v = y then -(X ⟨x, hxy⟩ : MvPolynomial {v : V // v ≠ y} R) else X ⟨v, hv⟩

private lemma contractPairPolyHom_X_right {V : Type*} (R : Type*) [CommRing R]
    {x y : V} (hxy : x ≠ y) :
    contractPairPolyHom R hxy (X y) = -(X ⟨x, hxy⟩ : MvPolynomial {v : V // v ≠ y} R) := by
  classical
  simp [contractPairPolyHom]

private lemma contractPairPolyHom_X_of_ne {V : Type*} (R : Type*) [CommRing R]
    {x y v : V} (hxy : x ≠ y) (hv : v ≠ y) :
    contractPairPolyHom R hxy (X v) = (X ⟨v, hv⟩ : MvPolynomial {v : V // v ≠ y} R) := by
  classical
  simp [contractPairPolyHom, hv]

private lemma contractPair_phi_ker {V : Type*} (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) :
    ∀ p ∈ G.edgeIdeal R,
      (((G.contractEdge x y).edgeRingMk R).comp (contractPairPolyHom R hxy)) p = 0 := by
  classical
  let G' := G.contractEdge x y
  intro p hp
  change G'.edgeRingMk R (contractPairPolyHom R hxy p) = 0
  rw [LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
  have hle : G.edgeIdeal R ≤ Ideal.comap (contractPairPolyHom R hxy) (G'.edgeIdeal R) := by
    rw [G.edgeIdeal_eq_span_adj R, Ideal.span_le]
    rintro q ⟨u, v, huv, rfl⟩
    simp only [SetLike.mem_coe, Ideal.mem_comap, map_mul]
    by_cases hu : u = y <;> by_cases hv : v = y
    · rw [hu, hv, contractPairPolyHom_X_right, neg_mul_neg]
      rw [hu, hv] at huv
      have hy : y ∈ G.loops := (G.adj_self_iff y).mp huv
      exact LoopGraph.mul_X_mem_edgeIdeal_of_adj R
        ((G.contractEdge_adj_iff x y ⟨x, hxy⟩ ⟨x, hxy⟩).mpr
          (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hy⟩))))
    · rw [hu, contractPairPolyHom_X_right, contractPairPolyHom_X_of_ne R hxy hv, neg_mul]
      refine neg_mem ?_
      rw [hu] at huv
      exact LoopGraph.mul_X_mem_edgeIdeal_of_adj R
        ((G.contractEdge_adj_iff x y ⟨x, hxy⟩ ⟨v, hv⟩).mpr
          (Or.inr (Or.inr (Or.inl ⟨rfl, huv.symm⟩))))
    · rw [hv, contractPairPolyHom_X_of_ne R hxy hu, contractPairPolyHom_X_right, mul_neg]
      refine neg_mem ?_
      rw [hv] at huv
      exact LoopGraph.mul_X_mem_edgeIdeal_of_adj R
        ((G.contractEdge_adj_iff x y ⟨u, hu⟩ ⟨x, hxy⟩).mpr
          (Or.inr (Or.inl ⟨rfl, huv⟩)))
    · rw [contractPairPolyHom_X_of_ne R hxy hu, contractPairPolyHom_X_of_ne R hxy hv]
      exact LoopGraph.mul_X_mem_edgeIdeal_of_adj R
        ((G.contractEdge_adj_iff x y ⟨u, hu⟩ ⟨v, hv⟩).mpr (Or.inl huv))
  exact hle hp

private noncomputable def contractPairFwd {V : Type*} (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) :
    (G.EdgeRing R ⧸ Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) →ₐ[R]
      (G.contractEdge x y).EdgeRing R := by
  let φ₁ := Ideal.Quotient.liftₐ (G.edgeIdeal R)
    (((G.contractEdge x y).edgeRingMk R).comp (contractPairPolyHom R hxy))
    (contractPair_phi_ker R G hxy)
  have hsum : φ₁ (G.edgeRingVar R x + G.edgeRingVar R y) = 0 := by
    rw [map_add, LoopGraph.edgeRingVar_def, LoopGraph.edgeRingVar_def,
      LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
    dsimp only [φ₁]
    rw [liftₐ_mk', liftₐ_mk']
    simp only [AlgHom.comp_apply, contractPairPolyHom_X_of_ne R hxy hxy,
      contractPairPolyHom_X_right, map_neg, add_neg_cancel]
  exact Ideal.Quotient.liftₐ _ φ₁ (fun a ha ↦ by
    rw [Ideal.mem_span_singleton] at ha
    rcases ha with ⟨c, rfl⟩
    rw [map_mul, hsum, zero_mul])

private lemma contractPairFwd_mk {V : Type*} (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (hxy : x ≠ y) (p : MvPolynomial V R) :
    contractPairFwd R G hxy
        (Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingMk R p)) =
      (G.contractEdge x y).edgeRingMk R (contractPairPolyHom R hxy p) := by
  rw [contractPairFwd, liftₐ_mk']
  conv_lhs => arg 2; rw [LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]
  rw [liftₐ_mk']
  rfl

private noncomputable def contractPairBwd {V : Type*} (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} :
    (G.contractEdge x y).EdgeRing R →ₐ[R]
      (G.EdgeRing R ⧸ Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) := by
  let G' := G.contractEdge x y
  let J : Ideal (G.EdgeRing R) := Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}
  let ψ : MvPolynomial {v : V // v ≠ y} R →ₐ[R] G.EdgeRing R ⧸ J :=
    ((Ideal.Quotient.mkₐ R J).comp (G.edgeRingMk R)).comp
      (MvPolynomial.aeval fun a : {v : V // v ≠ y} ↦ (X a.1 : MvPolynomial V R))
  have hxy_zero : Ideal.Quotient.mk J (G.edgeRingVar R x) +
      Ideal.Quotient.mk J (G.edgeRingVar R y) = 0 := by
    rw [← map_add]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
  refine Ideal.Quotient.liftₐ (G'.edgeIdeal R) ψ ?_
  have hle : G'.edgeIdeal R ≤ RingHom.ker ψ.toRingHom := by
    rw [G'.edgeIdeal_eq_span_adj R, Ideal.span_le]
    rintro q ⟨a, b, hab, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      ψ, AlgHom.comp_apply, map_mul, aeval_X, ← LoopGraph.edgeRingVar_def,
      Ideal.Quotient.mkₐ_eq_mk]
    rcases (G.contractEdge_adj_iff x y a b).mp hab with
      h1 | ⟨hb, h2⟩ | ⟨ha, h3⟩ | ⟨ha, hb, hyl⟩
    · rw [← map_mul, edgeRingVar_mul_zero G h1, map_zero]
    · rw [hb, eq_neg_of_add_eq_zero_left hxy_zero, mul_neg, ← map_mul,
        edgeRingVar_mul_zero G h2, map_zero, neg_zero]
    · rw [ha, eq_neg_of_add_eq_zero_left hxy_zero, neg_mul, ← map_mul,
        edgeRingVar_mul_zero G h3.symm, map_zero, neg_zero]
    · rw [ha, hb, eq_neg_of_add_eq_zero_left hxy_zero, neg_mul_neg, ← map_mul,
        edgeRingVar_mul_zero G ((G.adj_self_iff y).mpr hyl), map_zero]
  exact fun q hq ↦ RingHom.mem_ker.mp (hle hq)

private lemma contractPairBwd_var {V : Type*} (R : Type*) [CommRing R] (G : LoopGraph V)
    {x y : V} (a : {v : V // v ≠ y}) :
    contractPairBwd R G ((G.contractEdge x y).edgeRingVar R a) =
      Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
        (G.edgeRingVar R a.1) := by
  rw [contractPairBwd]
  conv_lhs => arg 2; rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def,
    Ideal.Quotient.mkₐ_eq_mk]
  rw [liftₐ_mk']
  simp only [AlgHom.comp_apply, aeval_X, ← LoopGraph.edgeRingVar_def, Ideal.Quotient.mkₐ_eq_mk]

/-- Graded `R`-algebra isomorphism `(G.EdgeRing R ⧸ ⟨x + y⟩) ≃ₐ[R] (G.contractEdge x y).EdgeRing R`
for any two distinct vertices `x ≠ y` (including non-edges). -/
private noncomputable def quotientContractPairEquiv {V : Type*} (R : Type*) [CommRing R]
    (G : LoopGraph V) {x y : V} (hxy : x ≠ y) :
    (G.EdgeRing R ⧸ Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) ≃ₐ[R]
      (G.contractEdge x y).EdgeRing R := by
  refine AlgEquiv.ofAlgHom (contractPairFwd R G hxy) (contractPairBwd R G) ?_ ?_
  · apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro a
    simp only [AlgHom.comp_apply, AlgHom.id_apply, ← LoopGraph.edgeRingMk_def,
      ← LoopGraph.edgeRingVar_def]
    rw [contractPairBwd_var, LoopGraph.edgeRingVar_def R G a.1, contractPairFwd_mk,
      contractPairPolyHom_X_of_ne R hxy a.2, LoopGraph.edgeRingVar_def]
  · apply Ideal.Quotient.algHom_ext
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro v
    simp only [AlgHom.comp_apply, AlgHom.id_apply, Ideal.Quotient.mkₐ_eq_mk,
      ← LoopGraph.edgeRingMk_def]
    rw [contractPairFwd_mk]
    by_cases hv : v = y
    · rw [hv, contractPairPolyHom_X_right, map_neg, map_neg, ← LoopGraph.edgeRingVar_def,
        contractPairBwd_var]
      have hxy_zero : Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingVar R x) +
          Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingVar R y) = 0 := by
        rw [← map_add]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))
      rw [eq_neg_of_add_eq_zero_left hxy_zero, neg_neg, LoopGraph.edgeRingVar_def,
        LoopGraph.edgeRingVar_def]
    · rw [contractPairPolyHom_X_of_ne R hxy hv, ← LoopGraph.edgeRingVar_def,
        contractPairBwd_var, LoopGraph.edgeRingVar_def, LoopGraph.edgeRingVar_def,
        LoopGraph.edgeRingVar_def]

/-- `quotientContractPairEquiv` preserves the standard `ℕ`-grading in every degree `n`. -/
private theorem quotientContractPairEquiv_map_grade {V : Type*} (R : Type*) [CommRing R]
    (G : LoopGraph V) {x y : V} (hxy : x ≠ y) (n : ℕ) :
    (TauCeti.GradedAlgebra.quotientPiece (G.edgeRingGrading R)
        (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y}) n).map
      (quotientContractPairEquiv R G hxy).toLinearMap =
      (G.contractEdge x y).edgeRingGrading R n := by
  classical
  let ψ : MvPolynomial {v : V // v ≠ y} R →ₐ[R] MvPolynomial V R :=
    MvPolynomial.aeval fun a ↦ (X a.1 : MvPolynomial V R)
  have hφ_hom : ∀ p : MvPolynomial V R, p.IsHomogeneous n →
      (contractPairPolyHom R hxy p).IsHomogeneous n := fun p hp ↦ by
    have hEq : contractPairPolyHom R hxy = MvPolynomial.aeval fun v ↦
        if hv : v = y then -(X ⟨x, hxy⟩ : MvPolynomial {v : V // v ≠ y} R) else X ⟨v, hv⟩ := by
      apply MvPolynomial.algHom_ext; intro v
      by_cases hv : v = y
      · rw [hv, contractPairPolyHom_X_right]; simp
      · rw [contractPairPolyHom_X_of_ne R hxy hv]; simp [hv]
    rw [hEq]
    simpa only [one_mul] using hp.aeval (n := 1) _ fun v ↦ by
      split_ifs
      · exact (MvPolynomial.isHomogeneous_X R (⟨x, hxy⟩ : {v : V // v ≠ y})).neg
      · exact MvPolynomial.isHomogeneous_X R _
  have hψ_hom : ∀ q : MvPolynomial {v : V // v ≠ y} R,
      q.IsHomogeneous n → (ψ q).IsHomogeneous n := fun q hq ↦ by
    simpa only [one_mul] using hq.aeval (n := 1) _ fun a ↦ MvPolynomial.isHomogeneous_X R a.1
  let e := quotientContractPairEquiv R G hxy
  have he_fwd : ∀ p : MvPolynomial V R,
      e (Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingMk R p)) = (G.contractEdge x y).edgeRingMk R (contractPairPolyHom R hxy p) :=
    fun p ↦ contractPairFwd_mk R G hxy p
  have he_bwd : ∀ q : MvPolynomial {v : V // v ≠ y} R,
      e.symm ((G.contractEdge x y).edgeRingMk R q) =
        Ideal.Quotient.mk (Ideal.span {G.edgeRingVar R x + G.edgeRingVar R y})
          (G.edgeRingMk R (ψ q)) := by
    intro q; apply e.injective
    rw [AlgEquiv.apply_symm_apply, he_fwd]
    have hcomp : contractPairPolyHom R hxy (ψ q) = q := by
      induction q using MvPolynomial.induction_on with
      | C c => simp [ψ]
      | add p₁ p₂ ih₁ ih₂ => simp [ih₁, ih₂]
      | mul_X p a ih =>
        simp only [map_mul, ψ, aeval_X, ih, contractPairPolyHom_X_of_ne R hxy a.2]
    rw [hcomp]
  ext z
  simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply,
    TauCeti.GradedAlgebra.mem_quotientPiece_iff, LoopGraph.edgeRingGrading_def,
    MvPolynomial.mem_homogeneousSubmodule]
  constructor
  · rintro ⟨w, ⟨a, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
    refine ⟨contractPairPolyHom R hxy p, hφ_hom p hp, ?_⟩
    have h := he_fwd p
    rw [LoopGraph.edgeRingMk_def, LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.mkₐ_eq_mk] at h
    exact h.symm
  · rintro ⟨q, hq, rfl⟩
    refine ⟨e.symm ((G.contractEdge x y).edgeRingMk R q), ?_, ?_⟩
    · rw [he_bwd]
      exact ⟨G.edgeRingMk R (ψ q), ⟨ψ q, hψ_hom q hq, by simp [LoopGraph.edgeRingMk_def]⟩, rfl⟩
    · calc e (e.symm ((G.contractEdge x y).edgeRingMk R q))
          = (G.contractEdge x y).edgeRingMk R q := e.apply_symm_apply _
        _ = Ideal.Quotient.mk ((G.contractEdge x y).edgeIdeal R) q := by
          rw [LoopGraph.edgeRingMk_def, Ideal.Quotient.mkₐ_eq_mk]

/-- An isomorphism of loop-graphs induces a graded `k`-algebra isomorphism of edge rings, hence
equal Hilbert series, Krull dimensions, and `h`-series. -/
private theorem loopGraph_hSeries_eq_of_iso {V W : Type*} [Finite V] [Finite W]
    (k : Type*) [Field k] {G : LoopGraph V} {H : LoopGraph W}
    (e : V ≃ W)
    (hbase : ∀ u v : V, G.base.Adj u v ↔ H.base.Adj (e u) (e v))
    (hloops : ∀ v : V, v ∈ G.loops ↔ e v ∈ H.loops) :
    G.edgeRingHilbertSeries k = H.edgeRingHilbertSeries k ∧
      G.krullDimNat = H.krullDimNat ∧
      G.hSeries k = H.hSeries k := by
  have hadj : ∀ u v : V, G.Adj u v ↔ H.Adj (e u) (e v) := by
    intro u v
    rw [G.adj_iff, H.adj_iff, hbase, hloops, e.injective.eq_iff]
  let φ : MvPolynomial V k ≃ₐ[k] MvPolynomial W k := MvPolynomial.renameEquiv k e
  have hmap : H.edgeIdeal k = Ideal.map φ (G.edgeIdeal k) := by
    rw [G.edgeIdeal_eq_span_adj k, H.edgeIdeal_eq_span_adj k, Ideal.map_span]
    congr 1; ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨a, b, hab, rfl⟩
      refine ⟨X (e.symm a) * X (e.symm b), ⟨e.symm a, e.symm b, ?_, rfl⟩, by simp [φ]⟩
      rw [hadj, e.apply_symm_apply, e.apply_symm_apply]; exact hab
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      exact ⟨e u, e v, (hadj u v).mp huv, by simp [φ]⟩
  let eR : G.EdgeRing k ≃ₐ[k] H.EdgeRing k :=
    Ideal.quotientEquivAlg (G.edgeIdeal k) (H.edgeIdeal k) φ hmap
  have heR_grade : ∀ n : ℕ,
      (G.edgeRingGrading k n).map eR.toLinearMap = H.edgeRingGrading k n := by
    intro n; ext z
    simp only [Submodule.mem_map, AlgEquiv.toLinearMap_apply, LoopGraph.edgeRingGrading_def,
      TauCeti.GradedAlgebra.mem_quotientPiece_iff, MvPolynomial.mem_homogeneousSubmodule]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨φ p, ?_, rfl⟩
      have hren : φ.toAlgHom = MvPolynomial.aeval (fun v ↦ (X (e v) : MvPolynomial W k)) :=
        MvPolynomial.algHom_ext fun v ↦ by simp [φ]
      change (φ.toAlgHom p).IsHomogeneous n
      rw [hren]
      simpa only [one_mul] using hp.aeval (n := 1) _ fun v ↦ MvPolynomial.isHomogeneous_X k (e v)
    · rintro ⟨q, hq, rfl⟩
      refine ⟨Ideal.Quotient.mk (G.edgeIdeal k) (φ.symm q), ⟨φ.symm q, ?_, rfl⟩, ?_⟩
      · have hren : φ.symm.toAlgHom =
            MvPolynomial.aeval (fun w ↦ (X (e.symm w) : MvPolynomial V k)) :=
          MvPolynomial.algHom_ext fun w ↦ by simp [φ]
        change (φ.symm.toAlgHom q).IsHomogeneous n
        rw [hren]
        simpa only [one_mul] using
          hq.aeval (n := 1) _ fun w ↦ MvPolynomial.isHomogeneous_X k (e.symm w)
      · change Ideal.Quotient.mk (H.edgeIdeal k) (φ (φ.symm q)) = _
        rw [φ.apply_symm_apply]
  have hHS : G.edgeRingHilbertSeries k = H.edgeRingHilbertSeries k := by
    rw [LoopGraph.edgeRingHilbertSeries_def, LoopGraph.edgeRingHilbertSeries_def]
    ext n
    rw [GradedAlgebra.coeff_hilbertSeries, GradedAlgebra.coeff_hilbertSeries]
    have hfin : Module.finrank k (G.edgeRingGrading k n) =
        Module.finrank k (H.edgeRingGrading k n) := by
      rw [← heR_grade n, eR.toLinearEquiv.finrank_map_eq]
    exact congrArg Nat.cast hfin
  have hdim : G.krullDimNat = H.krullDimNat := by
    rw [LoopGraph.krullDimNat_def, LoopGraph.krullDimNat_def]
    let eS : ({v : V | v ∉ G.loops} : Set V) ≃ ({w : W | w ∉ H.loops} : Set W) :=
      { toFun := fun a ↦ ⟨e a.1, fun h ↦ a.2 ((hloops a.1).mpr h)⟩
        invFun := fun b ↦ ⟨e.symm b.1, fun h ↦ b.2 (by simpa [hloops] using h)⟩
        left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
        right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }
    have hiso : (G.base.induce G.loopsᶜ) ≃g (H.base.induce H.loopsᶜ) :=
      { toEquiv := eS
        map_rel_iff' := fun {a b} ↦ (hbase a.1 b.1).symm }
    let _ : Fintype (G.loopsᶜ : Set V) := Fintype.ofFinite _
    let _ : Fintype (H.loopsᶜ : Set W) := Fintype.ofFinite _
    apply le_antisymm
    · obtain ⟨S, hS_ind, hS_card⟩ := (G.base.induce G.loopsᶜ).exists_isNIndepSet_indepNum
      rw [← hS_card]
      have hT : (H.base.induce H.loopsᶜ).IsIndepSet
          ((S.map hiso.toEquiv.toEmbedding : Finset _) : Set _) := by
        intro x hx y hy hxy hadj'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        exact hS_ind ha hb (fun h ↦ hxy (congrArg _ h)) (hiso.map_rel_iff.mp hadj')
      simpa [Finset.card_map] using hT.card_le_indepNum
    · obtain ⟨T, hT_ind, hT_card⟩ := (H.base.induce H.loopsᶜ).exists_isNIndepSet_indepNum
      rw [← hT_card]
      have hS : (G.base.induce G.loopsᶜ).IsIndepSet
          ((T.map hiso.symm.toEquiv.toEmbedding : Finset _) : Set _) := by
        intro x hx y hy hxy hadj'
        obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
        exact hT_ind ha hb (fun h ↦ hxy (congrArg _ h)) (hiso.symm.map_rel_iff.mp hadj')
      simpa [Finset.card_map] using hS.card_le_indepNum
  refine ⟨hHS, hdim, ?_⟩
  rw [LoopGraph.hSeries_def, LoopGraph.hSeries_def, hHS, hdim]

/-- `example79Contracted.hSeries k = 1 + 2t - 2t²`. -/
private theorem example79Contracted_hSeries (k : Type*) [Field k] :
    example79Contracted.hSeries k = 1 + 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2 := by
  have hloops_C : example79Contracted.loops = ({(1 : Fin 3)} : Set (Fin 3))ᶜ := by
    ext v; fin_cases v <;> simp
  have hind_C : ∀ S : Finset (Fin 3),
      example79Contracted.base.IsIndepSet (S : Set (Fin 3)) ↔
        S = ∅ ∨ S = {0} ∨ S = {1} ∨ S = {2} := by
    intro S
    constructor
    · intro hS
      by_cases h0 : (0 : Fin 3) ∈ S
      · right; left; ext x; simp only [Finset.mem_singleton]
        refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h0⟩
        by_contra hne; exact hS hx h0 hne hne
      · by_cases h1 : (1 : Fin 3) ∈ S
        · right; right; left; ext x; simp only [Finset.mem_singleton]
          refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ h1⟩
          by_contra hne; exact hS hx h1 hne hne
        · by_cases h2 : (2 : Fin 3) ∈ S
          · right; right; right; ext x; fin_cases x <;> simp [h0, h1, h2]
          · left; ext x; fin_cases x <;> simp [h0, h1, h2]
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hfaces : example79Contracted.base.indepLowerSet.ofSetLowerSet.facesFinset =
      {∅, {0}, {1}, {2}} := by
    ext S
    rw [LowerSet.mem_facesFinset, LowerSet.mem_ofSetLowerSet,
      SimpleGraph.mem_indepLowerSet_iff, hind_C]
    simp only [Finset.mem_insert, Finset.mem_singleton]
  have hfilt : example79Contracted.base.indepLowerSet.ofSetLowerSet.facesFinset.filter
      ((1 : Fin 3) ∉ ·) = {∅, {0}, {2}} := by
    rw [hfaces]; decide
  rw [example79Contracted.hSeries_of_loops_eq_compl_singleton k hloops_C]
  rw [hfilt, hfaces]
  have h1 : (∑ σ ∈ ({∅, {0}, {1}, {2}} : Finset (Finset (Fin 3))),
      (PowerSeries.X : PowerSeries ℤ) ^ σ.card) = 1 + 3 * PowerSeries.X := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]; ring
  have h2 : (∑ σ ∈ ({∅, {0}, {2}} : Finset (Finset (Fin 3))),
      (PowerSeries.X : PowerSeries ℤ) ^ σ.card) = 1 + 2 * PowerSeries.X := by
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [Finset.card_empty, pow_zero, Finset.card_singleton, pow_one]; ring
  rw [h1, h2]; ring

/-- `example79Polarized` has the same `h`-series as `example79Contracted`. -/
private theorem example79Polarized_hSeries (k : Type*) [Field k] :
    (LoopGraph.ofSimpleGraph example79Polarized).hSeries k =
      example79Contracted.hSeries k := by
  let LP := LoopGraph.ofSimpleGraph example79Polarized
  let esP : List (Fin 5 × Fin 5) := [(0, 1), (3, 4)]
  have hesP : LP.IsDisjointEdgeList esP := by
    rw [LoopGraph.isDisjointEdgeList_iff]
    refine ⟨fun e he ↦ ?_, by decide⟩
    simp only [esP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide)
  have hregP : ∀ e ∈ esP, LP.IsRegularEdge k e.1 e.2 := by
    intro e he
    rw [loopGraph_isRegularEdge_ofSimpleGraph_iff, isRegularEdge_iff_hasPropertyP,
      hasPropertyP_iff]
    simp only [esP, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      (refine ⟨by decide, fun a b ha hb ↦ ?_⟩;
        fin_cases a <;> fin_cases b <;>
          first
          | exact ⟨by decide, by decide⟩
          | exact absurd ha (by decide)
          | exact absurd hb (by decide))
  have hsepP : LP.IsSeparableEdgeList esP := by
    rw [LoopGraph.isSeparableEdgeList_iff]
    intro ⟨i, hi⟩ hi0
    have hi' : i < 2 := hi
    have hi0' : 0 < i := hi0
    interval_cases i
    right
    rw [Set.eq_empty_iff_forall_notMem]
    intro v ⟨hvN, hvU⟩
    rw [LoopGraph.mem_neighborSet, LoopGraph.adj_ofSimpleGraph_iff] at hvN
    simp only [LP, LoopGraph.loops_ofSimpleGraph, Set.union_empty, Set.mem_iUnion,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hvU
    obtain ⟨⟨j, hj⟩, hji, hvj⟩ := hvU
    have hji' : j < 1 := hji
    interval_cases j
    change example79Polarized.Adj v 4 at hvN
    change v = 0 ∨ v = 1 at hvj
    rcases hvj with rfl | rfl <;> exact absurd hvN (by decide)
  let WP := {v : Fin 5 // v ∉ LoopGraph.removedVerts esP}
  have hremP : ∀ a : Fin 5, a ∈ LoopGraph.removedVerts esP ↔ a = 1 ∨ a = 4 := by
    intro a; simp [LoopGraph.mem_removedVerts_iff, esP]
  let p0 : WP := ⟨0, by rw [hremP]; decide⟩
  let p2 : WP := ⟨2, by rw [hremP]; decide⟩
  let p3 : WP := ⟨3, by rw [hremP]; decide⟩
  have hp02 : p0 ≠ p2 := fun h ↦ by
    have h' : (0 : Fin 5) = 2 := congrArg Subtype.val h; exact absurd h' (by decide)
  have hp03 : p0 ≠ p3 := fun h ↦ by
    have h' : (0 : Fin 5) = 3 := congrArg Subtype.val h; exact absurd h' (by decide)
  have hp23 : p2 ≠ p3 := fun h ↦ by
    have h' : (2 : Fin 5) = 3 := congrArg Subtype.val h; exact absurd h' (by decide)
  have hcmP : ∀ v : Fin 5, LoopGraph.collapseMap esP v =
      if v = 1 then 0 else if v = 4 then 3 else v := by
    intro v; fin_cases v <;> simp [esP]
  have hcmP_eq_2 : ∀ v : Fin 5, LoopGraph.collapseMap esP v = 2 ↔ v = 2 := by
    intro v; rw [hcmP]; fin_cases v <;> decide
  have hallWP : ∀ a : WP, a = p0 ∨ a = p2 ∨ a = p3 := by
    rintro ⟨a, ha⟩
    rw [hremP] at ha
    fin_cases a <;> simp_all [p0, p2, p3]
  let eP : WP ≃ Fin 3 :=
    { toFun := fun a ↦ if a = p0 then 0 else if a = p2 then 1 else 2
      invFun := fun i ↦ match i with | 0 => p0 | 1 => p2 | 2 => p3
      left_inv := fun a ↦ by
        rcases hallWP a with rfl | rfl | rfl
        · rfl
        · simp [hp02.symm]
        · simp [hp03.symm, hp23.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hp02.symm, hp03.symm, hp23.symm] }
  have heP0 : eP p0 = 0 := by simp [eP]
  have heP2 : eP p2 = 1 := by simp [eP, hp02.symm]
  have heP3 : eP p3 = 2 := by simp [eP, hp03.symm, hp23.symm]
  rw [← LP.hSeries_contractEdges k hesP hregP hsepP]
  refine (loopGraph_hSeries_eq_of_iso k eP (fun a b ↦ ?_) (fun a ↦ ?_)).2.2
  · rcases hallWP a with rfl | rfl | rfl <;> rcases hallWP b with rfl | rfl | rfl
    all_goals simp only [LoopGraph.contractEdges_base_adj_iff, example79Contracted_base_adj,
      heP0, heP2, heP3]
    any_goals exact ⟨fun ⟨h, _⟩ ↦ absurd rfl h, fun h ↦ absurd rfl h⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun h ↦ hp02 (Subtype.ext h), 0, 2,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun h ↦ hp03 (Subtype.ext h), 0, 3,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun h ↦ hp02.symm (Subtype.ext h), 0, 2,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun h ↦ hp23 (Subtype.ext h), 2, 3,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun h ↦ hp03.symm (Subtype.ext h), 0, 3,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩⟩
    · exact ⟨fun _ ↦ by decide, fun _ ↦ ⟨fun h ↦ hp23.symm (Subtype.ext h), 2, 3,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩⟩
  · rcases hallWP a with rfl | rfl | rfl <;>
      rw [LoopGraph.mem_contractEdges_loops_iff, mem_example79Contracted_loops]
    · rw [heP0]
      exact ⟨fun _ ↦ Or.inl rfl,
        fun _ ↦ ⟨0, 1, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
          by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩
    · rw [heP2]
      refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun h ↦ by simp at h⟩
      exfalso
      have huv' : example79Polarized.Adj u v := (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv
      change LoopGraph.collapseMap esP u = 2 at hu
      change LoopGraph.collapseMap esP v = 2 at hv
      rw [hcmP_eq_2] at hu hv
      subst hu; subst hv
      exact example79Polarized.loopless.irrefl 2 huv'
    · rw [heP3]
      exact ⟨fun _ ↦ Or.inr rfl,
        fun _ ↦ ⟨3, 4, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
          by rw [hcmP]; rfl, by rw [hcmP]; rfl⟩⟩

private def example79Es12 : List (Fin 6 × Fin 6) := [(0, 1), (3, 5)]

private lemma example79Es12_spec (k : Type*) [Field k] :
    let LG := LoopGraph.ofSimpleGraph example79Graph
    LG.IsDisjointEdgeList example79Es12 ∧
      (∀ e ∈ example79Es12, LG.IsRegularEdge k e.1 e.2) ∧
      LG.IsSeparableEdgeList example79Es12 := by
  intro LG
  have hes12 : LG.IsDisjointEdgeList example79Es12 := by
    rw [LoopGraph.isDisjointEdgeList_iff]
    refine ⟨fun e he ↦ ?_, by decide⟩
    simp only [example79Es12, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> exact (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide)
  have hP12 : ∀ e ∈ example79Es12, HasPropertyP example79Graph e.1 e.2 := by
    intro e he
    simp only [example79Es12, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;>
      (rw [hasPropertyP_iff]; refine ⟨by decide, fun a b ha hb ↦ ?_⟩;
        fin_cases a <;> fin_cases b <;>
          first
          | exact ⟨by decide, by decide⟩
          | exact absurd ha (by decide)
          | exact absurd hb (by decide))
  have hreg12 : ∀ e ∈ example79Es12, LG.IsRegularEdge k e.1 e.2 := fun e he ↦
    (loopGraph_isRegularEdge_ofSimpleGraph_iff k example79Graph e.1 e.2).mpr
      ((isRegularEdge_iff_hasPropertyP k example79Graph e.1 e.2).mpr (hP12 e he))
  have hsep12 : LG.IsSeparableEdgeList example79Es12 := by
    rw [LoopGraph.isSeparableEdgeList_iff]
    intro ⟨i, hi⟩ hi0
    have hi' : i < 2 := hi
    have hi0' : 0 < i := hi0
    interval_cases i
    right
    rw [Set.eq_empty_iff_forall_notMem]
    intro v ⟨hvN, hvU⟩
    rw [LoopGraph.mem_neighborSet, LoopGraph.adj_ofSimpleGraph_iff] at hvN
    simp only [LG, LoopGraph.loops_ofSimpleGraph, Set.union_empty, Set.mem_iUnion,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hvU
    obtain ⟨⟨j, hj⟩, hji, hvj⟩ := hvU
    have hji' : j < 1 := hji
    interval_cases j
    change example79Graph.Adj v 5 at hvN
    change v = 0 ∨ v = 1 at hvj
    rcases hvj with rfl | rfl <;> exact absurd hvN (by decide)
  exact ⟨hes12, hreg12, hsep12⟩

private abbrev Example79W2 := {v : Fin 6 // v ∉ LoopGraph.removedVerts example79Es12}

private lemma mem_removedVerts_example79Es12 (a : Fin 6) :
    a ∈ LoopGraph.removedVerts example79Es12 ↔ a = 1 ∨ a = 5 := by
  simp [LoopGraph.mem_removedVerts_iff, example79Es12]

private def ex79u0 : Example79W2 := ⟨0, by rw [mem_removedVerts_example79Es12]; decide⟩
private def ex79u2 : Example79W2 := ⟨2, by rw [mem_removedVerts_example79Es12]; decide⟩
private def ex79u3 : Example79W2 := ⟨3, by rw [mem_removedVerts_example79Es12]; decide⟩
private def ex79u4 : Example79W2 := ⟨4, by rw [mem_removedVerts_example79Es12]; decide⟩

private lemma ex79u0_ne_u2 : ex79u0 ≠ ex79u2 := fun h ↦ by
  have h' : (0 : Fin 6) = 2 := congrArg Subtype.val h; exact absurd h' (by decide)
private lemma ex79u0_ne_u3 : ex79u0 ≠ ex79u3 := fun h ↦ by
  have h' : (0 : Fin 6) = 3 := congrArg Subtype.val h; exact absurd h' (by decide)
private lemma ex79u0_ne_u4 : ex79u0 ≠ ex79u4 := fun h ↦ by
  have h' : (0 : Fin 6) = 4 := congrArg Subtype.val h; exact absurd h' (by decide)
private lemma ex79u2_ne_u3 : ex79u2 ≠ ex79u3 := fun h ↦ by
  have h' : (2 : Fin 6) = 3 := congrArg Subtype.val h; exact absurd h' (by decide)
private lemma ex79u2_ne_u4 : ex79u2 ≠ ex79u4 := fun h ↦ by
  have h' : (2 : Fin 6) = 4 := congrArg Subtype.val h; exact absurd h' (by decide)
private lemma ex79u3_ne_u4 : ex79u3 ≠ ex79u4 := fun h ↦ by
  have h' : (3 : Fin 6) = 4 := congrArg Subtype.val h; exact absurd h' (by decide)

private lemma example79W2_cases (a : Example79W2) :
    a = ex79u0 ∨ a = ex79u2 ∨ a = ex79u3 ∨ a = ex79u4 := by
  rcases a with ⟨a, ha⟩
  rw [mem_removedVerts_example79Es12] at ha
  fin_cases a <;> simp_all [ex79u0, ex79u2, ex79u3, ex79u4]

private def example79G2 : LoopGraph Example79W2 :=
  (LoopGraph.ofSimpleGraph example79Graph).contractEdges example79Es12

private lemma example79G2_loops (a : Example79W2) :
    a ∈ example79G2.loops ↔ a = ex79u0 ∨ a = ex79u3 := by
  have hcm12 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v =
      if v = 1 then 0 else if v = 5 then 3 else v := by
    intro v; fin_cases v <;> simp [example79Es12]
  have hcm12_2 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v = 2 ↔ v = 2 := by
    intro v; rw [hcm12]; fin_cases v <;> decide
  have hcm12_4 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v = 4 ↔ v = 4 := by
    intro v; rw [hcm12]; fin_cases v <;> decide
  rcases example79W2_cases a with rfl | rfl | rfl | rfl <;>
    rw [example79G2, LoopGraph.mem_contractEdges_loops_iff]
  · exact ⟨fun _ ↦ Or.inl rfl,
      fun _ ↦ ⟨0, 1, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩
  · refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
    · exfalso
      have huv' : example79Graph.Adj u v := (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv
      change LoopGraph.collapseMap example79Es12 u = 2 at hu
      change LoopGraph.collapseMap example79Es12 v = 2 at hv
      rw [hcm12_2] at hu hv; subst hu; subst hv
      exact example79Graph.loopless.irrefl 2 huv'
    · rcases h with h | h
      · exact absurd h ex79u0_ne_u2.symm
      · exact absurd h ex79u2_ne_u3
  · exact ⟨fun _ ↦ Or.inr rfl,
      fun _ ↦ ⟨3, 5, (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩
  · refine ⟨fun ⟨u, v, huv, hu, hv⟩ ↦ ?_, fun h ↦ ?_⟩
    · exfalso
      have huv' : example79Graph.Adj u v := (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv
      change LoopGraph.collapseMap example79Es12 u = 4 at hu
      change LoopGraph.collapseMap example79Es12 v = 4 at hv
      rw [hcm12_4] at hu hv; subst hu; subst hv
      exact example79Graph.loopless.irrefl 4 huv'
    · rcases h with h | h
      · exact absurd h ex79u0_ne_u4.symm
      · exact absurd h ex79u3_ne_u4.symm

private lemma example79G2_base_adj (a b : Example79W2) :
    example79G2.base.Adj a b ↔
      (a = ex79u0 ∧ b = ex79u2) ∨ (a = ex79u2 ∧ b = ex79u0) ∨
      (a = ex79u0 ∧ b = ex79u3) ∨ (a = ex79u3 ∧ b = ex79u0) ∨
      (a = ex79u3 ∧ b = ex79u4) ∨ (a = ex79u4 ∧ b = ex79u3) := by
  have hcm12 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v =
      if v = 1 then 0 else if v = 5 then 3 else v := by
    intro v; fin_cases v <;> simp [example79Es12]
  have hcm12_0 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v = 0 ↔ v = 0 ∨ v = 1 := by
    intro v; rw [hcm12]; fin_cases v <;> decide
  have hcm12_2 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v = 2 ↔ v = 2 := by
    intro v; rw [hcm12]; fin_cases v <;> decide
  have hcm12_3 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v = 3 ↔ v = 3 ∨ v = 5 := by
    intro v; rw [hcm12]; fin_cases v <;> decide
  have hcm12_4 : ∀ v : Fin 6, LoopGraph.collapseMap example79Es12 v = 4 ↔ v = 4 := by
    intro v; rw [hcm12]; fin_cases v <;> decide
  have hno04 : ∀ u v : Fin 6, example79Graph.Adj u v →
      ¬ ((LoopGraph.collapseMap example79Es12 u = 0 ∧
          LoopGraph.collapseMap example79Es12 v = 4) ∨
         (LoopGraph.collapseMap example79Es12 u = 4 ∧
          LoopGraph.collapseMap example79Es12 v = 0)) := by
    intro u v huv h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hcm12_0] at hu; rw [hcm12_4] at hv
      rcases hu with rfl | rfl <;> subst hv <;> exact absurd huv (by decide)
    · rw [hcm12_4] at hu; rw [hcm12_0] at hv
      subst hu; rcases hv with rfl | rfl <;> exact absurd huv (by decide)
  have hno23 : ∀ u v : Fin 6, example79Graph.Adj u v →
      ¬ ((LoopGraph.collapseMap example79Es12 u = 2 ∧
          LoopGraph.collapseMap example79Es12 v = 3) ∨
         (LoopGraph.collapseMap example79Es12 u = 3 ∧
          LoopGraph.collapseMap example79Es12 v = 2)) := by
    intro u v huv h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hcm12_2] at hu; rw [hcm12_3] at hv
      subst hu; rcases hv with rfl | rfl <;> exact absurd huv (by decide)
    · rw [hcm12_3] at hu; rw [hcm12_2] at hv
      subst hv; rcases hu with rfl | rfl <;> exact absurd huv (by decide)
  have hno24 : ∀ u v : Fin 6, example79Graph.Adj u v →
      ¬ ((LoopGraph.collapseMap example79Es12 u = 2 ∧
          LoopGraph.collapseMap example79Es12 v = 4) ∨
         (LoopGraph.collapseMap example79Es12 u = 4 ∧
          LoopGraph.collapseMap example79Es12 v = 2)) := by
    intro u v huv h
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [hcm12_2] at hu; rw [hcm12_4] at hv; subst hu; subst hv; exact absurd huv (by decide)
    · rw [hcm12_4] at hu; rw [hcm12_2] at hv; subst hu; subst hv; exact absurd huv (by decide)
  rcases example79W2_cases a with rfl | rfl | rfl | rfl <;>
    rcases example79W2_cases b with rfl | rfl | rfl | rfl
  all_goals rw [example79G2, LoopGraph.contractEdges_base_adj_iff]
  any_goals exact ⟨fun ⟨h, _⟩ ↦ absurd rfl h,
    fun h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | exact absurd (h1.symm.trans h2) ex79u0_ne_u2 |
        exact absurd (h1.symm.trans h2) ex79u0_ne_u3 |
        exact absurd (h1.symm.trans h2) ex79u3_ne_u4 |
        exact absurd (h2.symm.trans h1) ex79u0_ne_u2 |
        exact absurd (h2.symm.trans h1) ex79u0_ne_u3 |
        exact absurd (h2.symm.trans h1) ex79u3_ne_u4⟩
  · exact ⟨fun _ ↦ Or.inl ⟨rfl, rfl⟩, fun _ ↦ ⟨fun h ↦ ex79u0_ne_u2 (Subtype.ext h), 1, 2,
      (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
      Or.inl ⟨by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      fun _ ↦ ⟨fun h ↦ ex79u0_ne_u3 (Subtype.ext h), 1, 3,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩⟩
  · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
      absurd h (hno04 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
      by simp [ex79u0_ne_u2, ex79u0_ne_u3, ex79u0_ne_u4, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm,
        ex79u3_ne_u4.symm]⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩),
      fun _ ↦ ⟨fun h ↦ ex79u0_ne_u2.symm (Subtype.ext h), 1, 2,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩⟩
  · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
      absurd h (hno23 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
      by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u3_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u3.symm,
        ex79u2_ne_u3.symm]⟩
  · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
      absurd h (hno24 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
      by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm,
        ex79u3_ne_u4.symm]⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))),
      fun _ ↦ ⟨fun h ↦ ex79u0_ne_u3.symm (Subtype.ext h), 1, 3,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩⟩
  · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
      absurd (Or.symm h) (hno23 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
      by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u3_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u3.symm,
        ex79u2_ne_u3.symm]⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))),
      fun _ ↦ ⟨fun h ↦ ex79u3_ne_u4 (Subtype.ext h), 3, 4,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inl ⟨by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩⟩
  · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
      absurd (Or.symm h) (hno04 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
      by simp [ex79u0_ne_u2, ex79u0_ne_u3, ex79u0_ne_u4, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm,
        ex79u3_ne_u4.symm]⟩
  · exact ⟨fun ⟨_, u, v, huv, h⟩ ↦
      absurd (Or.symm h) (hno24 u v ((LoopGraph.adj_ofSimpleGraph_iff _ _ _).mp huv)),
      by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm,
        ex79u3_ne_u4.symm]⟩
  · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))),
      fun _ ↦ ⟨fun h ↦ ex79u3_ne_u4.symm (Subtype.ext h), 3, 4,
        (LoopGraph.adj_ofSimpleGraph_iff _ _ _).mpr (by decide),
        Or.inr ⟨by rw [hcm12]; rfl, by rw [hcm12]; rfl⟩⟩⟩

private lemma example79G2_isSMulRegular_u24 (k : Type*) [Field k] :
    IsSMulRegular (example79G2.EdgeRing k)
      (example79G2.edgeRingVar k ex79u2 + example79G2.edgeRingVar k ex79u4) := by
  have : IsNoetherianRing (MvPolynomial Example79W2 k) :=
    MvPolynomial.isNoetherianRing_iff.mpr ⟨inferInstance, inferInstance⟩
  rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingVar_def, ← map_add]
  have heq : (fun z : example79G2.EdgeRing k ↦
      example79G2.edgeRingMk k (X ex79u2 + X ex79u4) • z) =
      (fun z : example79G2.EdgeRing k ↦
        (X ex79u2 + X ex79u4 : MvPolynomial Example79W2 k) • z) := by
    funext z; rw [LoopGraph.edgeRingMk_def]
    induction z using Submodule.Quotient.induction_on with | _ p => rfl
  change IsSMulRegular (example79G2.EdgeRing k) (example79G2.edgeRingMk k (X ex79u2 + X ex79u4))
  simp only [IsSMulRegular, heq]
  have hbi := biUnion_associatedPrimes_eq_compl_regular (R := MvPolynomial Example79W2 k)
    (M := example79G2.EdgeRing k)
  have hmem : (X ex79u2 + X ex79u4 : MvPolynomial Example79W2 k) ∈
      (⋃ P ∈ associatedPrimes (MvPolynomial Example79W2 k) (example79G2.EdgeRing k),
        (P : Set _))ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_iUnion, SetLike.mem_coe, exists_prop, not_exists,
      not_and]
    intro P hP
    obtain ⟨C, rfl, S, hS_ind, hC_eq, _⟩ :=
      (example79G2.mem_associatedPrimes_edgeRing_iff (k := k) P).mp hP
    rw [X_add_X_mem_coordVarIdeal_iff ex79u2_ne_u4]
    rintro ⟨hu2C, hu4C⟩
    rw [hC_eq] at hu2C hu4C
    have hu2_ne : ex79u2 ∉ example79G2.loops := by
      rw [example79G2_loops]; simp [ex79u0_ne_u2.symm, ex79u2_ne_u3]
    have hu4_ne : ex79u4 ∉ example79G2.loops := by
      rw [example79G2_loops]; simp [ex79u0_ne_u4.symm, ex79u3_ne_u4.symm]
    have hu2_S : ∃ a ∈ S, example79G2.base.Adj ex79u2 a := by
      rcases hu2C with ⟨_, hl⟩ | ⟨a, ha, hadj⟩
      · exact absurd hl hu2_ne
      · exact ⟨a, ha, hadj⟩
    have hu4_S : ∃ b ∈ S, example79G2.base.Adj ex79u4 b := by
      rcases hu4C with ⟨_, hl⟩ | ⟨b, hb, hadj⟩
      · exact absurd hl hu4_ne
      · exact ⟨b, hb, hadj⟩
    obtain ⟨a, haS, ha_adj⟩ := hu2_S
    obtain ⟨b, hbS, hb_adj⟩ := hu4_S
    have ha_eq : a = ex79u0 := by
      rw [example79G2_base_adj] at ha_adj
      rcases example79W2_cases a with rfl | rfl | rfl | rfl
      · rfl
      · exact absurd ha_adj (by simp [ex79u0_ne_u2.symm, ex79u2_ne_u3, ex79u2_ne_u4])
      · exact absurd ha_adj (by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u3_ne_u4, ex79u0_ne_u2.symm,
          ex79u0_ne_u3.symm, ex79u2_ne_u3.symm])
      · exact absurd ha_adj (by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u0_ne_u2.symm,
          ex79u0_ne_u4.symm, ex79u2_ne_u4.symm, ex79u3_ne_u4.symm])
    have hb_eq : b = ex79u3 := by
      rw [example79G2_base_adj] at hb_adj
      rcases example79W2_cases b with rfl | rfl | rfl | rfl
      · exact absurd hb_adj (by simp [ex79u0_ne_u2, ex79u0_ne_u3, ex79u0_ne_u4, ex79u0_ne_u4.symm,
          ex79u2_ne_u4.symm, ex79u3_ne_u4.symm])
      · exact absurd hb_adj (by simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u0_ne_u2.symm,
          ex79u0_ne_u4.symm, ex79u2_ne_u4.symm, ex79u3_ne_u4.symm])
      · rfl
      · exact absurd hb_adj (by simp [ex79u0_ne_u4.symm, ex79u2_ne_u4.symm, ex79u3_ne_u4.symm])
    subst ha_eq; subst hb_eq
    exact hS_ind haS hbS ex79u0_ne_u3
      ((example79G2_base_adj ex79u0 ex79u3).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  rw [hbi, compl_compl] at hmem
  exact hmem

private lemma example79Graph_isRegular (k : Type*) [Field k] :
    RingTheory.Sequence.IsRegular (example79Graph.EdgeRing k)
      [example79Graph.edgeRingVar k 0 + example79Graph.edgeRingVar k 1,
       example79Graph.edgeRingVar k 3 + example79Graph.edgeRingVar k 5,
       example79Graph.edgeRingVar k 2 + example79Graph.edgeRingVar k 4] := by
  let LG := LoopGraph.ofSimpleGraph example79Graph
  obtain ⟨hes12, hreg12, hsep12⟩ := example79Es12_spec k
  have hreg_seq12 :=
    LG.isRegular_edgeSums_of_isSeparableEdgeList k example79Es12 hes12 hreg12 hsep12
  have hreg_u24 := example79G2_isSMulRegular_u24 k
  have hweak12 : RingTheory.Sequence.IsWeaklyRegular (LG.EdgeRing k)
      [LG.edgeRingVar k 0 + LG.edgeRingVar k 1, LG.edgeRingVar k 3 + LG.edgeRingVar k 5] := by
    simpa [example79Es12] using hreg_seq12.1
  have hsmul_quot : IsSMulRegular
      (LG.EdgeRing k ⧸ Ideal.ofList
        [LG.edgeRingVar k 0 + LG.edgeRingVar k 1, LG.edgeRingVar k 3 + LG.edgeRingVar k 5])
      (LG.edgeRingVar k 2 + LG.edgeRingVar k 4) := by
    have hlist : ([LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
        LG.edgeRingVar k 3 + LG.edgeRingVar k 5] : List (LG.EdgeRing k)) =
        example79Es12.map fun e ↦ LG.edgeRingVar k e.1 + LG.edgeRingVar k e.2 := rfl
    let eMap : (LG.EdgeRing k ⧸ Ideal.ofList
        [LG.edgeRingVar k 0 + LG.edgeRingVar k 1, LG.edgeRingVar k 3 + LG.edgeRingVar k 5]) ≃ₐ[k]
        (LG.EdgeRing k ⧸ Ideal.ofList
          (example79Es12.map fun e ↦ LG.edgeRingVar k e.1 + LG.edgeRingVar k e.2)) :=
      Ideal.quotientEquivAlgOfEq k (congrArg Ideal.ofList hlist)
    let e12 := eMap.trans (LG.quotientContractEdgesEquiv k hes12)
    have hsmul_e : ∀ z, e12 ((LG.edgeRingVar k 2 + LG.edgeRingVar k 4) • z) =
        ((LG.contractEdges example79Es12).edgeRingVar k ex79u2 +
          (LG.contractEdges example79Es12).edgeRingVar k ex79u4) • e12 z := by
      intro z
      induction z using Submodule.Quotient.induction_on with | _ r =>
      change e12 (Ideal.Quotient.mk _ ((LG.edgeRingVar k 2 + LG.edgeRingVar k 4) * r)) =
        ((LG.contractEdges example79Es12).edgeRingVar k ex79u2 +
          (LG.contractEdges example79Es12).edgeRingVar k ex79u4) *
          e12 (Ideal.Quotient.mk _ r)
      have hsplit : Ideal.Quotient.mk
          (Ideal.ofList [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
            LG.edgeRingVar k 3 + LG.edgeRingVar k 5])
          ((LG.edgeRingVar k 2 + LG.edgeRingVar k 4) * r) =
          (Ideal.Quotient.mk _ (LG.edgeRingVar k 2) + Ideal.Quotient.mk _ (LG.edgeRingVar k 4)) *
            Ideal.Quotient.mk _ r := by
        rw [← map_add, ← map_mul]
      rw [hsplit, map_mul, map_add]
      have hmk : ∀ v (hv : v ∉ LoopGraph.removedVerts example79Es12),
          e12 (Ideal.Quotient.mk _ (LG.edgeRingVar k v)) =
            (LG.contractEdges example79Es12).edgeRingVar k ⟨v, hv⟩ := fun v hv ↦ by
        change (LG.quotientContractEdgesEquiv k hes12)
          (Ideal.quotientEquivAlgOfEq k (congrArg Ideal.ofList hlist)
            (Ideal.Quotient.mk _ (LG.edgeRingVar k v))) = _
        rw [Ideal.quotientEquivAlgOfEq_mk]
        exact LG.quotientContractEdgesEquiv_mk_var_of_notMem k hes12 hv
      rw [hmk 2 ex79u2.2, hmk 4 ex79u4.2]
      rfl
    intro a b hab
    dsimp only at hab
    have hreg' : IsSMulRegular ((LG.contractEdges example79Es12).EdgeRing k)
        ((LG.contractEdges example79Es12).edgeRingVar k ex79u2 +
          (LG.contractEdges example79Es12).edgeRingVar k ex79u4) := hreg_u24
    apply e12.injective
    exact hreg' (by dsimp only; rw [← hsmul_e a, ← hsmul_e b, hab])
  have hweak3 : RingTheory.Sequence.IsWeaklyRegular (LG.EdgeRing k)
      [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
       LG.edgeRingVar k 3 + LG.edgeRingVar k 5,
       LG.edgeRingVar k 2 + LG.edgeRingVar k 4] := by
    have h := RingTheory.Sequence.isWeaklyRegular_append_iff
      (R := LG.EdgeRing k) (M := LG.EdgeRing k)
      [LG.edgeRingVar k 0 + LG.edgeRingVar k 1, LG.edgeRingVar k 3 + LG.edgeRingVar k 5]
      [LG.edgeRingVar k 2 + LG.edgeRingVar k 4]
    rw [List.cons_append, List.cons_append, List.nil_append] at h
    refine h.mpr ⟨hweak12, ?_⟩
    rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
    refine ⟨?_, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩
    let eTop : (LG.EdgeRing k ⧸ Ideal.ofList
        [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
         LG.edgeRingVar k 3 + LG.edgeRingVar k 5]) ≃ₗ[LG.EdgeRing k]
        (LG.EdgeRing k ⧸ (Ideal.ofList
          [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
           LG.edgeRingVar k 3 + LG.edgeRingVar k 5] •
            (⊤ : Submodule (LG.EdgeRing k) (LG.EdgeRing k)))) :=
      Submodule.quotEquivOfEq _ _ (by simp)
    exact (eTop.isSMulRegular_congr (LG.edgeRingVar k 2 + LG.edgeRingVar k 4)).mp hsmul_quot
  have hreg_3_LG : RingTheory.Sequence.IsRegular (LG.EdgeRing k)
      [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
       LG.edgeRingVar k 3 + LG.edgeRingVar k 5,
       LG.edgeRingVar k 2 + LG.edgeRingVar k 4] := by
    refine ⟨hweak3, ?_⟩
    intro htop
    have htop' : Ideal.ofList
        [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
         LG.edgeRingVar k 3 + LG.edgeRingVar k 5,
         LG.edgeRingVar k 2 + LG.edgeRingVar k 4] = ⊤ := by
      simpa only [smul_eq_mul, Ideal.mul_top] using htop.symm
    have hmem1 : (1 : LG.EdgeRing k) ∈ Ideal.ofList
        [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
         LG.edgeRingVar k 3 + LG.edgeRingVar k 5,
         LG.edgeRingVar k 2 + LG.edgeRingVar k 4] := by
      rw [htop']; trivial
    let aug : LG.EdgeRing k →ₐ[k] k :=
      Ideal.Quotient.liftₐ (LG.edgeIdeal k) (MvPolynomial.aeval fun _ : Fin 6 ↦ (0 : k))
        (fun p hp ↦ by
          have hle : LG.edgeIdeal k ≤
              RingHom.ker (MvPolynomial.aeval fun _ : Fin 6 ↦ (0 : k)).toRingHom := by
            rw [LG.edgeIdeal_eq_span_adj k, Ideal.span_le]
            rintro q ⟨u, v, _, rfl⟩; simp
          exact RingHom.mem_ker.mp (hle hp))
    have haug_le : Ideal.ofList
        [LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
         LG.edgeRingVar k 3 + LG.edgeRingVar k 5,
         LG.edgeRingVar k 2 + LG.edgeRingVar k 4] ≤ RingHom.ker aug.toRingHom := by
      rw [Ideal.ofList, Ideal.span_le]
      intro z hz
      simp only [Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl <;>
        simp [aug, LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def]
    have h0 : aug 1 = 0 := RingHom.mem_ker.mp (haug_le hmem1)
    simp at h0
  let eEq : LG.EdgeRing k ≃ₐ[k] example79Graph.EdgeRing k :=
    Ideal.quotientEquivAlgOfEq k (LoopGraph.edgeIdeal_ofSimpleGraph k example79Graph)
  have heEq_var : ∀ v : Fin 6, eEq (LG.edgeRingVar k v) = example79Graph.edgeRingVar k v :=
    fun v ↦ by
      rw [LoopGraph.edgeRingVar_def, LoopGraph.edgeRingMk_def, SimpleGraph.edgeRingVar_def,
        SimpleGraph.edgeRingMk_def]
      exact Ideal.quotientEquivAlgOfEq_mk k
        (LoopGraph.edgeIdeal_ofSimpleGraph k example79Graph) (X v)
  have hreg_map : RingTheory.Sequence.IsRegular (example79Graph.EdgeRing k)
      ([LG.edgeRingVar k 0 + LG.edgeRingVar k 1,
        LG.edgeRingVar k 3 + LG.edgeRingVar k 5,
        LG.edgeRingVar k 2 + LG.edgeRingVar k 4].map eEq) := by
    refine (AddEquiv.isRegular_congr (e := eEq.toAddEquiv) ?_).mp hreg_3_LG
    exact List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun r _ m ↦ map_mul eEq r m)
  simpa only [List.map_cons, List.map_nil, map_add, heEq_var] using hreg_map

private lemma example79Graph_hSeries (k : Type*) [Field k] :
    (LoopGraph.ofSimpleGraph example79Graph).hSeries k = example79Contracted.hSeries k := by
  let LG := LoopGraph.ofSimpleGraph example79Graph
  obtain ⟨hes12, hreg12, hsep12⟩ := example79Es12_spec k
  have hreg_u24 := example79G2_isSMulRegular_u24 k
  let G3 := example79G2.contractEdge ex79u2 ex79u4
  have hHS_G2_G3 : example79G2.edgeRingHilbertSeries k * (1 - PowerSeries.X) =
      G3.edgeRingHilbertSeries k := by
    let _ := example79G2.instGradedAlgebraEdgeRing k
    have hlin : ∀ z ∈ ([example79G2.edgeRingVar k ex79u2 +
        example79G2.edgeRingVar k ex79u4] : List (example79G2.EdgeRing k)),
        z ∈ example79G2.edgeRingGrading k 1 := fun z hz ↦ by
      rw [List.mem_singleton.mp hz]
      exact (example79G2.edgeRingGrading k 1).add_mem
        (example79G2.edgeRingVar_mem_edgeRingGrading_one k ex79u2)
        (example79G2.edgeRingVar_mem_edgeRingGrading_one k ex79u4)
    have hquot := GradedAlgebra.hilbertSeries_quotient_linear_isWeaklyRegular (k := k)
      (example79G2.edgeRingGrading k)
      [example79G2.edgeRingVar k ex79u2 + example79G2.edgeRingVar k ex79u4] hlin
      ((RingTheory.Sequence.isWeaklyRegular_cons_iff _ _ _).mpr
        ⟨hreg_u24, RingTheory.Sequence.IsWeaklyRegular.nil _ _⟩)
    simp only [List.length_singleton, pow_one] at hquot
    rw [← LoopGraph.edgeRingHilbertSeries_def] at hquot
    rw [← hquot]; ext n
    rw [LoopGraph.coeff_edgeRingHilbertSeries, GradedAlgebra.coeff_hilbertSeries]; congr 1
    generalize hI_eq :
      Ideal.ofList ([example79G2.edgeRingVar k ex79u2 +
        example79G2.edgeRingVar k ex79u4] : List (example79G2.EdgeRing k)) = I
    have hI : I = Ideal.span
        {example79G2.edgeRingVar k ex79u2 + example79G2.edgeRingVar k ex79u4} :=
      hI_eq.symm.trans (by simp [Ideal.ofList])
    subst hI
    rw [← quotientContractPairEquiv_map_grade k example79G2 ex79u2_ne_u4 n,
      (quotientContractPairEquiv k example79G2 ex79u2_ne_u4).toLinearEquiv.finrank_map_eq]
  let e3 : {a : Example79W2 // a ≠ ex79u4} ≃ Fin 3 :=
    { toFun := fun a ↦ if a.1 = ex79u0 then 0 else if a.1 = ex79u2 then 1 else 2
      invFun := fun i ↦ match i with
        | 0 => ⟨ex79u0, ex79u0_ne_u4⟩
        | 1 => ⟨ex79u2, ex79u2_ne_u4⟩
        | 2 => ⟨ex79u3, ex79u3_ne_u4⟩
      left_inv := fun ⟨a, ha⟩ ↦ by
        rcases example79W2_cases a with rfl | rfl | rfl | rfl
        · rfl
        · simp [ex79u0_ne_u2.symm]
        · simp [ex79u0_ne_u3.symm, ex79u2_ne_u3.symm]
        · exact absurd rfl ha
      right_inv := fun i ↦ by fin_cases i <;> simp [ex79u0_ne_u2.symm, ex79u0_ne_u3.symm,
        ex79u2_ne_u3.symm] }
  have hG3_iso : G3.edgeRingHilbertSeries k = example79Contracted.edgeRingHilbertSeries k ∧
      G3.krullDimNat = example79Contracted.krullDimNat ∧
      G3.hSeries k = example79Contracted.hSeries k := by
    refine loopGraph_hSeries_eq_of_iso k e3 (fun a b ↦ ?_) (fun a ↦ ?_)
    · rcases a with ⟨a, ha⟩; rcases b with ⟨b, hb⟩
      rcases example79W2_cases a with rfl | rfl | rfl | rfl <;>
        rcases example79W2_cases b with rfl | rfl | rfl | rfl
      all_goals try exact absurd rfl ha
      all_goals try exact absurd rfl hb
      all_goals simp [G3, e3, example79G2_base_adj, ex79u0_ne_u2, ex79u0_ne_u3, ex79u0_ne_u4,
        ex79u2_ne_u3, ex79u2_ne_u4, ex79u3_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u3.symm,
        ex79u0_ne_u4.symm, ex79u2_ne_u3.symm, ex79u2_ne_u4.symm, ex79u3_ne_u4.symm]
    · rcases a with ⟨a, ha⟩
      rcases example79W2_cases a with rfl | rfl | rfl | rfl
      · simp [G3, e3, example79G2_loops]
      · simp [G3, e3, example79G2_loops, LoopGraph.adj_iff, example79G2_base_adj, ex79u2_ne_u3,
          ex79u2_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm, ex79u3_ne_u4.symm]
      · simp [G3, e3, example79G2_loops, ex79u0_ne_u3.symm, ex79u2_ne_u3.symm]
      · exact absurd rfl ha
  have hdim_G3 : G3.krullDimNat = 1 := by
    rw [hG3_iso.2.1]
    exact example79Contracted.krullDimNat_of_loops_eq_compl_singleton (w := (1 : Fin 3))
      (by ext v; fin_cases v <;> simp)
  have hdim_G2 : example79G2.krullDimNat = 2 := by
    rw [LoopGraph.krullDimNat_def]
    let S : Finset (example79G2.loopsᶜ : Set Example79W2) :=
      {⟨ex79u2, by simp [example79G2_loops, ex79u0_ne_u2.symm, ex79u2_ne_u3]⟩,
       ⟨ex79u4, by simp [example79G2_loops, ex79u0_ne_u4.symm, ex79u3_ne_u4.symm]⟩}
    have hSind : (example79G2.base.induce example79G2.loopsᶜ).IsIndepSet (S : Set _) := by
      intro x hx y hy hxy hadj
      simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hxy rfl
      · change example79G2.base.Adj ex79u2 ex79u4 at hadj
        rw [example79G2_base_adj] at hadj
        simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm,
          ex79u3_ne_u4.symm] at hadj
      · change example79G2.base.Adj ex79u4 ex79u2 at hadj
        rw [example79G2_base_adj] at hadj
        simp [ex79u2_ne_u3, ex79u2_ne_u4, ex79u0_ne_u2.symm, ex79u0_ne_u4.symm, ex79u2_ne_u4.symm,
          ex79u3_ne_u4.symm] at hadj
      · exact hxy rfl
    have hcardS : S.card = 2 :=
      Finset.card_pair (by intro h; exact ex79u2_ne_u4 (congrArg Subtype.val h))
    have hle : 2 ≤ (example79G2.base.induce example79G2.loopsᶜ).indepNum :=
      hcardS ▸ hSind.card_le_indepNum
    have hge : (example79G2.base.induce example79G2.loopsᶜ).indepNum ≤ 2 := by
      classical
      obtain ⟨T, _, hTcard⟩ :=
        (example79G2.base.induce example79G2.loopsᶜ).exists_isNIndepSet_indepNum
      rw [← hTcard]
      have hsub : T ⊆ S := by
        intro ⟨x, hx⟩ _
        rcases example79W2_cases x with rfl | rfl | rfl | rfl
        · exact absurd ((example79G2_loops ex79u0).mpr (Or.inl rfl)) hx
        · exact Finset.mem_insert_self _ _
        · exact absurd ((example79G2_loops ex79u3).mpr (Or.inr rfl)) hx
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      exact (Finset.card_le_card hsub).trans_eq hcardS
    omega
  have h1 := LG.hSeries_contractEdges k hes12 hreg12 hsep12
  change example79G2.hSeries k = LG.hSeries k at h1
  rw [← h1, LoopGraph.hSeries_def, hdim_G2, ← hG3_iso.2.2, LoopGraph.hSeries_def, hdim_G3]
  rw [show (2 : ℕ) = 1 + 1 by rfl, pow_succ', ← mul_assoc, hHS_G2_G3]

/-- Verification of Example 7.9: on the 6-vertex tree `example79Graph`,
`[x₁ + x₂, x₄ + x₆, x₃ + x₅]` is a regular sequence of linear binomials (where `{x₃, x₅}` is a
non-edge), `example79Graph`, `example79Contracted`, and `example79Polarized` share the same
`h`-series `1 + 2t - 2t²`, and their common `h`-vector is `(1, 2, -2)` (`h_j = 0` for `j ≥ 3`). -/
theorem example79Graph_isRegular_and_hVector (k : Type*) [Field k] :
    RingTheory.Sequence.IsRegular (example79Graph.EdgeRing k)
        [example79Graph.edgeRingVar k 0 + example79Graph.edgeRingVar k 1,
         example79Graph.edgeRingVar k 3 + example79Graph.edgeRingVar k 5,
         example79Graph.edgeRingVar k 2 + example79Graph.edgeRingVar k 4] ∧
      (LoopGraph.ofSimpleGraph example79Graph).hSeries k =
        example79Contracted.hSeries k ∧
      (LoopGraph.ofSimpleGraph example79Polarized).hSeries k =
        example79Contracted.hSeries k ∧
      example79Contracted.hSeries k = 1 + 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2 ∧
      edgeRingHVector k example79Graph 0 = 1 ∧
      edgeRingHVector k example79Graph 1 = 2 ∧
      edgeRingHVector k example79Graph 2 = -2 ∧
      (∀ j ≥ 3, edgeRingHVector k example79Graph j = 0) := by
  have hreg_3 := example79Graph_isRegular k
  have hHS_LG_G3 := example79Graph_hSeries k
  have hHS_LP := example79Polarized_hSeries k
  have hseries_C := example79Contracted_hSeries k
  have hv_eq : ∀ j : ℕ, edgeRingHVector k example79Graph j =
      PowerSeries.coeff j (1 + 2 * PowerSeries.X - 2 * PowerSeries.X ^ 2 : PowerSeries ℤ) := by
    intro j
    rw [edgeRingHVector_def, LoopGraph.hVector_def, hHS_LG_G3, hseries_C]
  refine ⟨hreg_3, hHS_LG_G3, hHS_LP, hseries_C, ?_, ?_, ?_, ?_⟩
  · rw [hv_eq 0]; simp
  · rw [hv_eq 1]; simp
  · rw [hv_eq 2]; simp [PowerSeries.coeff_X, PowerSeries.coeff_X_pow]
  · intro j hj
    have hX : (2 * PowerSeries.X : PowerSeries ℤ) = (2 : ℤ) • PowerSeries.X := by
      simp [zsmul_eq_mul]
    have hX2 : (2 * PowerSeries.X ^ 2 : PowerSeries ℤ) = (2 : ℤ) • PowerSeries.X ^ 2 := by
      simp [zsmul_eq_mul]
    rw [hv_eq j, hX, hX2, map_sub, map_add, map_zsmul, map_zsmul,
      PowerSeries.coeff_one, PowerSeries.coeff_X, PowerSeries.coeff_X_pow,
      ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega),
      ite_eq_right_iff.mpr (by omega)]
    simp

end

end Papers.arxiv_2412_10335

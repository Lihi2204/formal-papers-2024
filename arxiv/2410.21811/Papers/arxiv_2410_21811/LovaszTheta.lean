module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zongbo Bao, Philippe van Dordrecht, Jonas
   Helsen, "Tolerant testing of stabilizer states with a polynomial gap via a generalized
   uncertainty relation", arXiv:2410.21811, https://arxiv.org/abs/2410.21811. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.LovaszTheta
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.StrongProduct
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Lovász Theta Function: Primal SDP, Strong Duality, and Graph Operations

This module formalizes Section 2.1 of arXiv:2410.21811 (graph-theoretic notions and the Lovász
theta function `ϑ(Γ)`).

## Main definitions

* `Papers.arxiv_2410_21811.allOnesMatrix`: the all-ones real matrix `𝕁`.
* `Papers.arxiv_2410_21811.disjointUnionGraph`: disjoint union `Γ₁ ⊔ Γ₂` on `V₁ ⊕ V₂`.
* `Papers.arxiv_2410_21811.IsLovaszFeasible`: feasibility predicate for the primal Lovász SDP
  (`ρ ≥ 0`, `Tr(ρ) = 1`, `ρ_{jk} = 0` for adjacent `{j, k}`).
* `Papers.arxiv_2410_21811.lovaszThetaSDP`: the primal SDP definition of `ϑ(Γ)` from
  Section 2.1 (`main.tex:385-399`).

## Main results

* `Papers.arxiv_2410_21811.exists_lovaszFeasible_eq_lovaszThetaSDP`: attainment of the SDP
  maximum on nonempty finite graphs.
* `Papers.arxiv_2410_21811.lovaszThetaSDP_le_of_rep` and
  `Papers.arxiv_2410_21811.exists_isOrthonormalRep_of_gt_lovaszThetaSDP`: weak and strong SDP
  duality connecting `lovaszThetaSDP` to `CslibFrontier`'s
  `SimpleGraph.IsOrthonormalRepresentation`.
* `Papers.arxiv_2410_21811.lovaszThetaSDP_anti_of_le`: monotonicity under subgraph inclusion
  (`fact:theta-mono`, `main.tex:417-422`).
* `Papers.arxiv_2410_21811.lovaszThetaSDP_disjointUnion`: additivity under disjoint union
  (`fact:theta-sum`, `main.tex:410-415`).
* `Papers.arxiv_2410_21811.lovaszThetaSDP_strongProd`: multiplicativity under strong product
  (`fact:theta-product`, `main.tex:403-408`).
-/

public section

noncomputable section

open scoped Finset Matrix Kronecker RealInnerProductSpace
open SimpleGraph

namespace Papers.arxiv_2410_21811

section BasicDefs

variable {V V₁ V₂ : Type*}

/-- The all-ones matrix `𝕁 ∈ ℝ^{V × V}`. -/
def allOnesMatrix (V : Type*) : Matrix V V ℝ :=
  Matrix.of fun _ _ ↦ (1 : ℝ)

@[simp]
theorem allOnesMatrix_apply (i j : V) : allOnesMatrix V i j = 1 := by
  rfl

/-- Disjoint union `Γ₁ ⊔ Γ₂` of simple graphs on `V₁ ⊕ V₂` (`main.tex:365-368`). -/
def disjointUnionGraph (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    SimpleGraph (V₁ ⊕ V₂) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G₁.Adj u v
    | Sum.inr u, Sum.inr v => G₂.Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by cases x <;> cases y <;> simp_all [SimpleGraph.adj_comm]⟩
  loopless := ⟨fun x ↦ by cases x <;> simp⟩

@[simp]
theorem disjointUnionGraph_adj_inl_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u v : V₁) : (disjointUnionGraph G₁ G₂).Adj (Sum.inl u) (Sum.inl v) ↔ G₁.Adj u v := by
  rfl

@[simp]
theorem disjointUnionGraph_adj_inr_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u v : V₂) : (disjointUnionGraph G₁ G₂).Adj (Sum.inr u) (Sum.inr v) ↔ G₂.Adj u v := by
  rfl

@[simp]
theorem disjointUnionGraph_adj_inl_inr (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) : ¬ (disjointUnionGraph G₁ G₂).Adj (Sum.inl u) (Sum.inr v) := by
  intro h; exact h

@[simp]
theorem disjointUnionGraph_adj_inr_inl (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u : V₂) (v : V₁) : ¬ (disjointUnionGraph G₁ G₂).Adj (Sum.inr u) (Sum.inl v) := by
  intro h; exact h

/-- Primal feasibility predicate for the Lovász theta SDP (`main.tex:389-396`):
`ρ ≥ 0` (positive semidefinite), `Tr(ρ) = 1`, and `ρ_{jk} = 0` for all edges `{j, k} ∈ E(G)`. -/
structure IsLovaszFeasible [Fintype V] (G : SimpleGraph V) (ρ : Matrix V V ℝ) : Prop where
  /-- `ρ` is real symmetric positive semidefinite. -/
  posSemidef : ρ.PosSemidef
  /-- `ρ` has unit trace. -/
  trace_eq_one : ρ.trace = 1
  /-- `ρ` vanishes on every edge of `G`. -/
  zero_on_adj : ∀ ⦃j k : V⦄, G.Adj j k → ρ j k = 0

/-- Primal SDP value of the Lovász theta function (`main.tex:385-399`):
`ϑ(G) = sup { Tr(ρ 𝕁) | ρ ≥ 0, Tr(ρ) = 1, ρ_{jk} = 0 ∀ {j, k} ∈ E(G) }`. -/
def lovaszThetaSDP [Fintype V] (G : SimpleGraph V) : ℝ :=
  sSup {t : ℝ | ∃ ρ : Matrix V V ℝ, IsLovaszFeasible G ρ ∧ t = (ρ * allOnesMatrix V).trace}

end BasicDefs

section PSDHelpers

variable {V : Type*}

/-- Entry-sum formula for `Tr(A 𝕁)`. -/
theorem trace_mul_allOnes [Fintype V] (A : Matrix V V ℝ) :
    (A * allOnesMatrix V).trace = ∑ i : V, ∑ j : V, A i j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, allOnesMatrix_apply]

/-- Trace of the product of two real positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg_of_posSemidef [Fintype V] {A B : Matrix V V ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (A * B).trace := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hA
  rw [Finset.sum_mul, Matrix.trace_sum]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hterm : (Matrix.vecMulVec (v i) (star (v i)) * B).trace =
      star (v i) ⬝ᵥ (B *ᵥ v i) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hterm]
  exact hB.dotProduct_mulVec_nonneg (v i)

private theorem posSemidef_diag_nonneg [Finite V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (i : V) : 0 ≤ A i i := by
  classical
  have := Fintype.ofFinite V
  have h := hA.dotProduct_mulVec_nonneg (Pi.single i (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec, Pi.single_apply] using h

private theorem posSemidef_two_by_two [Finite V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (i j : V) : (A i j) ^ 2 ≤ A i i * A j j := by
  classical
  have := Fintype.ofFinite V
  have hsymm : A j i = A i j := by
    have := congrFun (congrFun hA.isHermitian.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  have hquad : ∀ t : ℝ, 0 ≤ A i i * t ^ 2 + 2 * A i j * t + A j j := fun t ↦ by
    let ei : V → ℝ := Pi.single i (1 : ℝ)
    let ej : V → ℝ := Pi.single j (1 : ℝ)
    let x : V → ℝ := t • ei + ej
    have hx := hA.dotProduct_mulVec_nonneg x
    have hcalc : star x ⬝ᵥ (A *ᵥ x) = A i i * t ^ 2 + 2 * A i j * t + A j j := by
      have h1 : ei ⬝ᵥ (A *ᵥ ei) = A i i := by simp [ei, dotProduct, Matrix.mulVec, Pi.single_apply]
      have h2 : ej ⬝ᵥ (A *ᵥ ej) = A j j := by simp [ej, dotProduct, Matrix.mulVec, Pi.single_apply]
      have h3 : ei ⬝ᵥ (A *ᵥ ej) = A i j := by
        simp [ei, ej, dotProduct, Matrix.mulVec, Pi.single_apply]
      have h4 : ej ⬝ᵥ (A *ᵥ ei) = A i j := by
        simp [ei, ej, dotProduct, Matrix.mulVec, Pi.single_apply, hsymm]
      simp only [star_trivial, x, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, h1, h2, h3, h4]
      ring
    linarith
  have hii : 0 ≤ A i i := posSemidef_diag_nonneg hA i
  have hjj : 0 ≤ A j j := posSemidef_diag_nonneg hA j
  by_cases hi0 : A i i = 0
  · have hlin : ∀ t : ℝ, 0 ≤ 2 * A i j * t + A j j := fun t ↦ by
      have := hquad t; rw [hi0, zero_mul, zero_add] at this; exact this
    have hij0 : A i j = 0 := by
      by_contra hne
      have h1 := hlin (-(A j j + 1) / (2 * A i j))
      have h2 : 2 * A i j * (-(A j j + 1) / (2 * A i j)) + A j j = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hi0, hij0]
  · have hii_pos : 0 < A i i := lt_of_le_of_ne hii (Ne.symm hi0)
    have hmin := hquad (-A i j / A i i)
    have hsimp : A i i * (-A i j / A i i) ^ 2 + 2 * A i j * (-A i j / A i i) + A j j =
        (A i i * A j j - (A i j) ^ 2) / A i i := by
      field_simp [hi0]; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private theorem posSemidef_cauchy_schwarz [Fintype V] {A : Matrix V V ℝ}
    (hA : A.PosSemidef) (x y : V → ℝ) :
    (x ⬝ᵥ (A *ᵥ y)) ^ 2 ≤ (x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) := by
  have hsymm : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ (A *ᵥ y) := by
    have hA' : Aᵀ = A := by simpa [Matrix.IsHermitian] using hA.isHermitian
    calc y ⬝ᵥ (A *ᵥ x) = (Aᵀ *ᵥ y) ⬝ᵥ x := by
          rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
      _ = x ⬝ᵥ (A *ᵥ y) := by rw [hA', dotProduct_comm]
  have hquad : ∀ t : ℝ, 0 ≤ (x ⬝ᵥ (A *ᵥ x)) * t ^ 2 + 2 * (x ⬝ᵥ (A *ᵥ y)) * t +
      (y ⬝ᵥ (A *ᵥ y)) := fun t ↦ by
    have h := hA.dotProduct_mulVec_nonneg (t • x + y)
    have hexp : star (t • x + y) ⬝ᵥ (A *ᵥ (t • x + y)) =
        (x ⬝ᵥ (A *ᵥ x)) * t ^ 2 + 2 * (x ⬝ᵥ (A *ᵥ y)) * t + (y ⬝ᵥ (A *ᵥ y)) := by
      simp only [star_trivial, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
        add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsymm]
      ring
    linarith
  have hxx : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_nonneg x
  by_cases hx0 : x ⬝ᵥ (A *ᵥ x) = 0
  · have hxy0 : x ⬝ᵥ (A *ᵥ y) = 0 := by
      by_contra hne
      have h1 := hquad (-(y ⬝ᵥ (A *ᵥ y) + 1) / (2 * (x ⬝ᵥ (A *ᵥ y))))
      rw [hx0, zero_mul, zero_add] at h1
      have h2 : 2 * (x ⬝ᵥ (A *ᵥ y)) * (-(y ⬝ᵥ (A *ᵥ y) + 1) / (2 * (x ⬝ᵥ (A *ᵥ y)))) +
          y ⬝ᵥ (A *ᵥ y) = -1 := by
        field_simp [hne]; ring
      linarith
    simp [hx0, hxy0]
  · have hxx_pos : 0 < x ⬝ᵥ (A *ᵥ x) := lt_of_le_of_ne hxx (Ne.symm hx0)
    have hmin := hquad (-(x ⬝ᵥ (A *ᵥ y)) / (x ⬝ᵥ (A *ᵥ x)))
    have hsimp : (x ⬝ᵥ (A *ᵥ x)) * (-(x ⬝ᵥ (A *ᵥ y)) / (x ⬝ᵥ (A *ᵥ x))) ^ 2 +
        2 * (x ⬝ᵥ (A *ᵥ y)) * (-(x ⬝ᵥ (A *ᵥ y)) / (x ⬝ᵥ (A *ᵥ x))) + (y ⬝ᵥ (A *ᵥ y)) =
        ((x ⬝ᵥ (A *ᵥ x)) * (y ⬝ᵥ (A *ᵥ y)) - (x ⬝ᵥ (A *ᵥ y)) ^ 2) / (x ⬝ᵥ (A *ᵥ x)) := by
      field_simp [hx0]; ring
    rw [hsimp, div_nonneg_iff] at hmin
    rcases hmin with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

private theorem isLovaszFeasible_inv_card_one [Fintype V] [Nonempty V] [DecidableEq V]
    (G : SimpleGraph V) :
    IsLovaszFeasible G (((Fintype.card V : ℝ)⁻¹) • (1 : Matrix V V ℝ)) where
  posSemidef := Matrix.PosSemidef.one.smul (by positivity)
  trace_eq_one := by
    have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [Matrix.trace_smul, Matrix.trace_one, hcard]
  zero_on_adj j k hjk := by
    simp [Matrix.smul_apply, Matrix.one_apply_ne hjk.ne]

private theorem lovaszFeasible_entry_abs_le_one [Fintype V] {G : SimpleGraph V}
    {ρ : Matrix V V ℝ} (hρ : IsLovaszFeasible G ρ) (i j : V) : |ρ i j| ≤ 1 := by
  have hdiag_le : ∀ k : V, ρ k k ≤ 1 := fun k ↦ by
    have hle : ρ k k ≤ ∑ u : V, ρ u u :=
      Finset.single_le_sum (fun u _ ↦ posSemidef_diag_nonneg hρ.posSemidef u) (Finset.mem_univ k)
    simpa [Matrix.trace, Matrix.diag] using hle.trans_eq hρ.trace_eq_one
  have hsq : (ρ i j) ^ 2 ≤ 1 := by
    calc (ρ i j) ^ 2 ≤ ρ i i * ρ j j := posSemidef_two_by_two hρ.posSemidef i j
      _ ≤ 1 * 1 := mul_le_mul (hdiag_le i) (hdiag_le j)
          (posSemidef_diag_nonneg hρ.posSemidef j) zero_le_one
      _ = 1 := one_mul 1
  nlinarith [sq_abs (ρ i j), abs_nonneg (ρ i j)]

private theorem bddAbove_lovaszSDPSet [Fintype V] (G : SimpleGraph V) :
    BddAbove {t : ℝ | ∃ ρ : Matrix V V ℝ, IsLovaszFeasible G ρ ∧
      t = (ρ * allOnesMatrix V).trace} := by
  refine ⟨(Fintype.card V : ℝ) ^ 2, ?_⟩
  rintro t ⟨ρ, hρ, rfl⟩
  rw [trace_mul_allOnes]
  calc ∑ i : V, ∑ j : V, ρ i j
      ≤ ∑ i : V, ∑ j : V, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        exact (le_abs_self _).trans (lovaszFeasible_entry_abs_le_one hρ i j)
    _ = (Fintype.card V : ℝ) ^ 2 := by simp [sq]

private theorem isCompact_psd_trace_one [Fintype V] :
    IsCompact {ρ : Matrix V V ℝ | ρ.PosSemidef ∧ ρ.trace = 1} := by
  let box : Set (Matrix V V ℝ) := Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun _ ↦ Set.Icc (-1) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hclosed_psd : IsClosed {ρ : Matrix V V ℝ | ρ.PosSemidef} :=
    isClosed_setOfPred_posSemidef
  have hcont_tr : Continuous (fun ρ : Matrix V V ℝ ↦ ρ.trace) := by
    simp only [Matrix.trace, Matrix.diag]
    fun_prop
  have hclosed_tr : IsClosed {ρ : Matrix V V ℝ | ρ.trace = 1} :=
    isClosed_eq hcont_tr continuous_const
  refine hbox.of_isClosed_subset (hclosed_psd.inter hclosed_tr) ?_
  rintro ρ ⟨hpsd, htr⟩ i _ j _
  have hfeas : IsLovaszFeasible (⊥ : SimpleGraph V) ρ := ⟨hpsd, htr, fun _ _ h ↦ h.elim⟩
  exact abs_le.mp (lovaszFeasible_entry_abs_le_one hfeas i j)

private theorem isCompact_lovaszFeasible [Fintype V] (G : SimpleGraph V) :
    IsCompact {ρ : Matrix V V ℝ | IsLovaszFeasible G ρ} := by
  have hclosed_edge : IsClosed {ρ : Matrix V V ℝ | ∀ j k : V, G.Adj j k → ρ j k = 0} := by
    have heq : {ρ : Matrix V V ℝ | ∀ j k : V, G.Adj j k → ρ j k = 0} =
        ⋂ (p : {p : V × V // G.Adj p.1 p.2}), {ρ : Matrix V V ℝ | ρ p.1.1 p.1.2 = 0} := by
      ext ρ; simp
    rw [heq]
    refine isClosed_iInter fun p ↦ isClosed_eq
      ((continuous_apply p.1.2).comp (continuous_apply p.1.1)) continuous_const
  have hset : {ρ : Matrix V V ℝ | IsLovaszFeasible G ρ} =
      {ρ : Matrix V V ℝ | ρ.PosSemidef ∧ ρ.trace = 1} ∩
        {ρ : Matrix V V ℝ | ∀ j k : V, G.Adj j k → ρ j k = 0} := by
    ext ρ
    exact ⟨fun h ↦ ⟨⟨h.posSemidef, h.trace_eq_one⟩, fun _ _ hadj ↦ h.zero_on_adj hadj⟩,
      fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨h1, h2, fun _ _ hadj ↦ h3 _ _ hadj⟩⟩
  rw [hset]
  exact isCompact_psd_trace_one.inter_right hclosed_edge

/-- Attainment of the primal Lovász SDP maximum on any nonempty finite graph. -/
theorem exists_lovaszFeasible_eq_lovaszThetaSDP [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    ∃ ρ : Matrix V V ℝ, IsLovaszFeasible G ρ ∧ (ρ * allOnesMatrix V).trace = lovaszThetaSDP G := by
  classical
  have hne : ({ρ : Matrix V V ℝ | IsLovaszFeasible G ρ}).Nonempty :=
    ⟨_, isLovaszFeasible_inv_card_one G⟩
  have hcont : Continuous (fun ρ : Matrix V V ℝ ↦ (ρ * allOnesMatrix V).trace) := by
    simp_rw [trace_mul_allOnes]
    fun_prop
  obtain ⟨ρ₀, hρ₀, hmax⟩ := (isCompact_lovaszFeasible G).exists_isMaxOn hne hcont.continuousOn
  refine ⟨ρ₀, hρ₀, le_antisymm ?_ ?_⟩
  · exact le_csSup (bddAbove_lovaszSDPSet G) ⟨ρ₀, hρ₀, rfl⟩
  · refine csSup_le ⟨_, ⟨ρ₀, hρ₀, rfl⟩⟩ ?_
    rintro t ⟨ρ, hρ, rfl⟩
    exact hmax hρ

theorem lovaszThetaSDP_eq_zero_of_isEmpty [Fintype V] [IsEmpty V] (G : SimpleGraph V) :
    lovaszThetaSDP G = 0 := by
  have hempty : {t : ℝ | ∃ ρ : Matrix V V ℝ, IsLovaszFeasible G ρ ∧
      t = (ρ * allOnesMatrix V).trace} = ∅ := by
    ext t; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro ρ hρ _
    have htr : ρ.trace = 0 := by simp [Matrix.trace]
    linarith [hρ.trace_eq_one]
  rw [lovaszThetaSDP, hempty, Real.sSup_empty]

theorem lovaszThetaSDP_nonneg [Fintype V] (G : SimpleGraph V) : 0 ≤ lovaszThetaSDP G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [lovaszThetaSDP_eq_zero_of_isEmpty]
  · obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G
    rw [← hval, trace_mul_allOnes]
    have h1 : (1 : V → ℝ) ⬝ᵥ (ρ *ᵥ (1 : V → ℝ)) = ∑ i : V, ∑ j : V, ρ i j := by
      simp [dotProduct, Matrix.mulVec]
    rw [← h1]
    simpa using hρ.posSemidef.dotProduct_mulVec_nonneg (1 : V → ℝ)

theorem trace_mul_allOnes_le_lovaszThetaSDP [Fintype V] {G : SimpleGraph V} {ρ : Matrix V V ℝ}
    (hρ : IsLovaszFeasible G ρ) : (ρ * allOnesMatrix V).trace ≤ lovaszThetaSDP G :=
  le_csSup (bddAbove_lovaszSDPSet G) ⟨ρ, hρ, rfl⟩

theorem lovaszThetaSDP_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) :
    0 < lovaszThetaSDP G := by
  classical
  have hfeas := isLovaszFeasible_inv_card_one G
  have hcard : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hval : ((((Fintype.card V : ℝ)⁻¹) • (1 : Matrix V V ℝ)) * allOnesMatrix V).trace = 1 := by
    rw [trace_mul_allOnes]
    simp [Matrix.smul_apply, Matrix.one_apply, hcard]
  linarith [trace_mul_allOnes_le_lovaszThetaSDP hfeas]

private theorem lovaszThetaSDP_le_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    lovaszThetaSDP G₁ ≤ lovaszThetaSDP G₂ := by
  rcases isEmpty_or_nonempty V₁ with hA | hA
  · have : IsEmpty V₂ := e.toEquiv.symm.isEmpty
    simp [lovaszThetaSDP_eq_zero_of_isEmpty]
  · obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G₁
    let ρ' : Matrix V₂ V₂ ℝ := ρ.submatrix e.symm e.symm
    have hfeas' : IsLovaszFeasible G₂ ρ' := by
      refine ⟨hρ.posSemidef.submatrix e.symm, ?_, ?_⟩
      · have htr := Fintype.sum_equiv e.toEquiv.symm (fun b ↦ ρ (e.symm b) (e.symm b))
          (fun a ↦ ρ a a) (fun _ ↦ rfl)
        simpa [Matrix.trace, Matrix.diag, ρ'] using htr.trans hρ.trace_eq_one
      · intro j k hjk
        exact hρ.zero_on_adj (e.symm.map_rel_iff.mpr hjk)
    have hval' : (ρ' * allOnesMatrix V₂).trace = (ρ * allOnesMatrix V₁).trace := by
      rw [trace_mul_allOnes, trace_mul_allOnes]
      refine Fintype.sum_equiv e.toEquiv.symm _ _ fun b ↦ ?_
      exact Fintype.sum_equiv e.toEquiv.symm _ _ fun _ ↦ rfl
    rw [← hval, ← hval']
    exact trace_mul_allOnes_le_lovaszThetaSDP hfeas'

/-- Graph-isomorphism invariance of the primal SDP Lovász theta function. -/
theorem lovaszThetaSDP_eq_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) :
    lovaszThetaSDP G₁ = lovaszThetaSDP G₂ :=
  le_antisymm (lovaszThetaSDP_le_of_iso e) (lovaszThetaSDP_le_of_iso e.symm)

end PSDHelpers

section StrongDuality

variable {V : Type*} [Fintype V]

/-- Weak duality: any orthonormal representation `u` of `G` with unit handle `c` satisfying
`1 ≤ t ⟪c, u v⟫²` for all `v` bounds `lovaszThetaSDP G ≤ t`. -/
theorem lovaszThetaSDP_le_of_rep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {G : SimpleGraph V} {u : V → E} (hu : G.IsOrthonormalRepresentation u) {c : E}
    (hc : ‖c‖ = 1) {t : ℝ} (ht : 0 < t) (hbound : ∀ v : V, 1 ≤ t * ⟪c, u v⟫ ^ 2) :
    lovaszThetaSDP G ≤ t := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [lovaszThetaSDP_eq_zero_of_isEmpty]; exact ht.le
  · obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G
    rw [← hval]
    let w : V → E := fun v ↦ (⟪c, u v⟫)⁻¹ • u v - c
    let W : Matrix V V ℝ := Matrix.of fun j k ↦ ⟪w j, w k⟫
    have hW_psd : W.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
      · ext j k; simp [W, Matrix.conjTranspose_apply, real_inner_comm]
      · intro x
        have hcalc : star x ⬝ᵥ (W *ᵥ x) = ‖∑ j : V, x j • w j‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, sum_inner]
          simp only [inner_sum, inner_smul_left, inner_smul_right, star_trivial, dotProduct,
            Matrix.mulVec, W, Matrix.of_apply, Finset.mul_sum, RCLike.conj_to_real]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hcalc]
        exact sq_nonneg _
    have hc_ne : ∀ v : V, ⟪c, u v⟫ ≠ 0 := fun v h0 ↦ by
      have hv := hbound v; rw [h0] at hv; norm_num at hv
    have hW_diag : ∀ j : V, W j j + 1 ≤ t := fun j ↦ by
      have hj : W j j = (⟪c, u j⟫ ^ 2)⁻¹ - 1 := by
        simp only [W, Matrix.of_apply, w, inner_sub_left, inner_sub_right, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hu.norm_eq_one,
          hc, one_pow, real_inner_comm c (u j)]
        have hne0 := hc_ne j
        field_simp [hne0]
        ring
      rw [hj, sub_add_cancel]
      have hsq_pos : 0 < ⟪c, u j⟫ ^ 2 := sq_pos_of_ne_zero (hc_ne j)
      rw [inv_le_iff_one_le_mul₀ hsq_pos]
      exact hbound j
    have hW_nonadj : ∀ j k : V, j ≠ k → ¬ G.Adj j k → W j k + 1 = 0 := fun j k hjk hna ↦ by
      have horth : ⟪u j, u k⟫ = 0 := hu.inner_eq_zero hjk hna
      simp only [W, Matrix.of_apply, w, inner_sub_left, inner_sub_right, inner_smul_left,
        inner_smul_right, RCLike.conj_to_real, horth, mul_zero, real_inner_self_eq_norm_sq,
        hc, one_pow, real_inner_comm c (u j)]
      have hj := hc_ne j
      have hk := hc_ne k
      field_simp [hj, hk]
      ring
    have htr_W : 0 ≤ (ρ * W).trace := trace_mul_nonneg_of_posSemidef hρ.posSemidef hW_psd
    have htr_sum : (ρ * (W + allOnesMatrix V)).trace = ∑ j : V, ρ j j * (W j j + 1) := by
      rw [Matrix.trace]
      simp only [Matrix.diag, Matrix.mul_apply, Matrix.add_apply, allOnesMatrix_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      refine Finset.sum_eq_single j (fun k _ hkj ↦ ?_) (fun h ↦ absurd (Finset.mem_univ j) h)
      by_cases hadj : G.Adj j k
      · rw [hρ.zero_on_adj hadj, zero_mul]
      · rw [hW_nonadj k j hkj (fun h ↦ hadj h.symm), mul_zero]
    calc (ρ * allOnesMatrix V).trace
        ≤ (ρ * W).trace + (ρ * allOnesMatrix V).trace := by linarith
      _ = (ρ * (W + allOnesMatrix V)).trace := by rw [Matrix.mul_add, Matrix.trace_add]
      _ = ∑ j : V, ρ j j * (W j j + 1) := htr_sum
      _ ≤ ∑ j : V, ρ j j * t := by
          refine Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hW_diag j) (posSemidef_diag_nonneg hρ.posSemidef j)
      _ = ρ.trace * t := by rw [← Finset.sum_mul, Matrix.trace]; rfl
      _ = t := by rw [hρ.trace_eq_one, one_mul]

/-- Dual PSD certificate from Hahn–Banach separation on `Matrix V V ℝ`:
for any `t > lovaszThetaSDP G`, there exists a PSD matrix `W` with `W_{jj} = t - 1` and
`W_{jk} = -1` for all non-adjacent `j ≠ k`. -/
private theorem exists_dual_psd_of_gt_lovaszThetaSDP [Nonempty V] (G : SimpleGraph V)
    {t : ℝ} (ht : lovaszThetaSDP G < t) :
    ∃ W : Matrix V V ℝ, W.PosSemidef ∧ (∀ j : V, W j j = t - 1) ∧
      (∀ j k : V, j ≠ k → ¬ G.Adj j k → W j k = -1) := by
  classical
  let K : Set (Matrix V V ℝ) := {ρ | ρ.PosSemidef ∧ ρ.trace = 1}
  let L : Set (Matrix V V ℝ) :=
    {X | X.IsSymm ∧ (∀ j k : V, G.Adj j k → X j k = 0) ∧ t ≤ (X * allOnesMatrix V).trace}
  have hK_conv : Convex ℝ K := by
    rintro ρ₁ ⟨h1, ht1⟩ ρ₂ ⟨h2, ht2⟩ a b ha hb hab
    refine ⟨(h1.smul ha).add (h2.smul hb), ?_⟩
    simp [Matrix.trace_add, Matrix.trace_smul, ht1, ht2, hab]
  have hK_comp : IsCompact K := isCompact_psd_trace_one
  have hL_conv : Convex ℝ L := by
    rintro X₁ ⟨hs1, he1, ht1⟩ X₂ ⟨hs2, he2, ht2⟩ a b ha hb hab
    refine ⟨by simp [Matrix.IsSymm, hs1.eq, hs2.eq], fun j k hjk ↦ by
      simp [he1 j k hjk, he2 j k hjk], ?_⟩
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left ht1 ha
    have h2 := mul_le_mul_of_nonneg_left ht2 hb
    calc t = (a + b) * t := by rw [hab, one_mul]
      _ = a * t + b * t := add_mul a b t
      _ ≤ a * (X₁ * allOnesMatrix V).trace + b * (X₂ * allOnesMatrix V).trace := add_le_add h1 h2
  have hL_closed : IsClosed L := by
    have h1 : IsClosed {X : Matrix V V ℝ | X.IsSymm} := by
      have heq : {X : Matrix V V ℝ | X.IsSymm} =
          ⋂ (p : V × V), {X : Matrix V V ℝ | X p.2 p.1 = X p.1 p.2} := by
        ext X
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Matrix.IsSymm, Prod.forall]
        refine ⟨fun h a b ↦ ?_, fun h ↦ by ext a b; exact h a b⟩
        have := congrFun (congrFun h a) b
        simpa [Matrix.transpose_apply] using this
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_eq
        ((continuous_apply p.1).comp (continuous_apply p.2))
        ((continuous_apply p.2).comp (continuous_apply p.1))
    have h2 : IsClosed {X : Matrix V V ℝ | ∀ j k : V, G.Adj j k → X j k = 0} := by
      have heq : {X : Matrix V V ℝ | ∀ j k : V, G.Adj j k → X j k = 0} =
          ⋂ (p : {p : V × V // G.Adj p.1 p.2}), {X : Matrix V V ℝ | X p.1.1 p.1.2 = 0} := by
        ext X; simp
      rw [heq]
      exact isClosed_iInter fun p ↦ isClosed_eq
        ((continuous_apply p.1.2).comp (continuous_apply p.1.1)) continuous_const
    have h3 : IsClosed {X : Matrix V V ℝ | t ≤ (X * allOnesMatrix V).trace} := by
      have hcont : Continuous (fun X : Matrix V V ℝ ↦ (X * allOnesMatrix V).trace) := by
        simp_rw [trace_mul_allOnes]
        fun_prop
      exact isClosed_le continuous_const hcont
    have hL_eq : L = ({X : Matrix V V ℝ | X.IsSymm} ∩
        {X : Matrix V V ℝ | ∀ j k : V, G.Adj j k → X j k = 0}) ∩
        {X : Matrix V V ℝ | t ≤ (X * allOnesMatrix V).trace} := by
      ext X; simp [L, and_assoc]
    rw [hL_eq]
    exact (h1.inter h2).inter h3
  have hdisj : Disjoint K L := by
    rw [Set.disjoint_left]
    rintro ρ ⟨hpsd, htr⟩ ⟨_, hedge, hge⟩
    have hfeas : IsLovaszFeasible G ρ := ⟨hpsd, htr, fun _ _ hadj ↦ hedge _ _ hadj⟩
    linarith [trace_mul_allOnes_le_lovaszThetaSDP hfeas]
  have : LocallyConvexSpace ℝ (Matrix V V ℝ) := by
    have h1 : LocallyConvexSpace ℝ (V → ℝ) :=
      Pi.locallyConvexSpace (𝕜 := ℝ) (ι := V) (X := fun _ ↦ ℝ)
    have h2 : LocallyConvexSpace ℝ (V → V → ℝ) :=
      Pi.locallyConvexSpace (𝕜 := ℝ) (ι := V) (X := fun _ ↦ V → ℝ)
    exact @Topology.IsInducing.locallyConvexSpace ℝ (Matrix V V ℝ) (V → V → ℝ) _ _ _ _ _ _
      Pi.topologicalSpace h2 inferInstance
      (LinearMap.id : Matrix V V ℝ →ₗ[ℝ] (V → V → ℝ)) Topology.IsInducing.id
  obtain ⟨f, u, v, hfu, huv, hfv⟩ :=
    geometric_hahn_banach_compact_closed hK_conv hK_comp hL_conv hL_closed hdisj
  let H₀ : Matrix V V ℝ := Matrix.of fun j k ↦ f (Matrix.single j k 1)
  let H : Matrix V V ℝ := (1 / 2 : ℝ) • (H₀ + H₀ᵀ)
  have hf_eq : ∀ A : Matrix V V ℝ, f A = ∑ j : V, ∑ k : V, H₀ j k * A j k := fun A ↦ by
    have hdecomp : A = ∑ j : V, ∑ k : V, A j k • Matrix.single j k (1 : ℝ) := by
      ext i l
      simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul, mul_ite,
        mul_one, mul_zero]
      rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single l]
        · simp
        · intro k _ hkl; simp [hkl]
        · intro h; exact absurd (Finset.mem_univ l) h
      · intro j _ hji
        refine Finset.sum_eq_zero fun k _ ↦ by simp [hji]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_lhs => rw [hdecomp]
    simp only [map_sum, map_smul, smul_eq_mul, H₀, Matrix.of_apply]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hf_symm : ∀ A : Matrix V V ℝ, A.IsSymm → f A = (H * A).trace := fun A hA ↦ by
    rw [hf_eq A, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, H, Matrix.smul_apply, Matrix.add_apply,
      Matrix.transpose_apply, smul_eq_mul]
    have hAs : ∀ j k, A k j = A j k := fun j k ↦ by
      have := congrFun (congrFun hA.eq j) k; simpa [Matrix.transpose_apply] using this
    have hswap : (∑ j : V, ∑ k : V, H₀ k j * A k j) = ∑ j : V, ∑ k : V, H₀ j k * A j k :=
      Finset.sum_comm
    calc ∑ j : V, ∑ k : V, H₀ j k * A j k
        = (1 / 2 : ℝ) * ((∑ j : V, ∑ k : V, H₀ j k * A j k) +
            (∑ j : V, ∑ k : V, H₀ k j * A k j)) := by rw [hswap]; ring
      _ = ∑ j : V, ∑ k : V, (1 / 2 : ℝ) * (H₀ j k + H₀ k j) * A k j := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hAs j k]; ring
  have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
  let X₀ : Matrix V V ℝ := (t / Fintype.card V : ℝ) • (1 : Matrix V V ℝ)
  have hX₀_mem : X₀ ∈ L := by
    refine ⟨by simp [X₀, Matrix.IsSymm], fun j k hjk ↦ by
      simp [X₀, Matrix.smul_apply, Matrix.one_apply_ne hjk.ne], ?_⟩
    rw [trace_mul_allOnes]
    have hsum : (∑ i : V, ∑ j : V, X₀ i j) = t := by
      simp only [X₀, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      exact mul_div_cancel₀ t hcard_pos.ne'
    linarith
  have hf_zero_of_dir : ∀ D : Matrix V V ℝ, D.IsSymm →
      (∀ j k : V, G.Adj j k → D j k = 0) → (D * allOnesMatrix V).trace = 0 → f D = 0 := by
    intro D hDs hDe hDt
    have hmem : ∀ α : ℝ, X₀ + α • D ∈ L := fun α ↦ by
      refine ⟨by simp [Matrix.IsSymm, hX₀_mem.1.eq, hDs.eq], fun j k hjk ↦ by
        simp [hX₀_mem.2.1 j k hjk, hDe j k hjk], ?_⟩
      have hD0 : ((α • D) * allOnesMatrix V).trace = 0 := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, hDt, mul_zero]
      rw [Matrix.add_mul, Matrix.trace_add, hD0, add_zero]
      exact hX₀_mem.2.2
    by_contra hne
    have hlt := hfv (X₀ + ((v - f X₀) / f D) • D) (hmem _)
    rw [map_add, map_smul f ((v - f X₀) / f D) D, smul_eq_mul, div_mul_cancel₀ _ hne] at hlt
    linarith
  have hsum_single : ∀ j k : V, (Matrix.single j k (1 : ℝ) * allOnesMatrix V).trace = 1 :=
    fun j k ↦ by
      rw [trace_mul_allOnes]
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hbk; simp [Ne.symm hbk]
        · intro h; exact absurd (Finset.mem_univ k) h
      · intro a _ haj
        refine Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm haj]
      · intro h; exact absurd (Finset.mem_univ j) h
  have htr_single : ∀ j k : V, (H * Matrix.single j k (1 : ℝ)).trace = H k j := fun j k ↦ by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro a _ haj; simp [Ne.symm haj]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro b _ hbk
      refine Finset.sum_eq_zero fun a _ ↦ by simp [Ne.symm hbk]
    · intro h; exact absurd (Finset.mem_univ k) h
  have hH_diag_eq : ∀ j k : V, H j j = H k k := fun j k ↦ by
    let D : Matrix V V ℝ := Matrix.single j j 1 - Matrix.single k k 1
    have hDs : D.IsSymm := by
      rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_single, Matrix.transpose_single]
    have hDe : ∀ a b : V, G.Adj a b → D a b = 0 := fun a b hab ↦ by
      have h1 : ¬ (j = a ∧ j = b) := fun h ↦ hab.ne (h.1.symm.trans h.2)
      have h2 : ¬ (k = a ∧ k = b) := fun h ↦ hab.ne (h.1.symm.trans h.2)
      simp [D, h1, h2]
    have hDt : (D * allOnesMatrix V).trace = 0 := by
      simp only [D, Matrix.sub_mul, Matrix.trace_sub, hsum_single, sub_self]
    have hfD := hf_zero_of_dir D hDs hDe hDt
    rw [hf_symm D hDs] at hfD
    have htrD : (H * D).trace = H j j - H k k := by
      simp only [D, Matrix.mul_sub, Matrix.trace_sub, htr_single]
    linarith
  obtain ⟨v₀⟩ := ‹Nonempty V›
  set c : ℝ := H v₀ v₀
  have hH_diag : ∀ j : V, H j j = c := fun j ↦ hH_diag_eq j v₀
  have hH_symm : H.IsSymm := by
    ext a b; simp [H, Matrix.transpose_apply, add_comm]
  have hH_nonadj : ∀ j k : V, j ≠ k → ¬ G.Adj j k → H j k = c := fun j k hjk hna ↦ by
    let D : Matrix V V ℝ := Matrix.single j k 1 + Matrix.single k j 1 -
      Matrix.single j j 1 - Matrix.single k k 1
    have hDs : D.IsSymm := by
      simp only [D, Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_add,
        Matrix.transpose_single, add_comm (Matrix.single k j (1 : ℝ))]
    have hDe : ∀ a b : V, G.Adj a b → D a b = 0 := fun a b hab ↦ by
      have hab_ne : a ≠ b := hab.ne
      have h1 : ¬ (j = a ∧ k = b) := by rintro ⟨rfl, rfl⟩; exact hna hab
      have h2 : ¬ (k = a ∧ j = b) := by rintro ⟨rfl, rfl⟩; exact hna hab.symm
      have h3 : ¬ (j = a ∧ j = b) := by rintro ⟨rfl, h⟩; exact hab_ne h
      have h4 : ¬ (k = a ∧ k = b) := by rintro ⟨rfl, h⟩; exact hab_ne h
      simp [D, h1, h2, h3, h4]
    have hDt : (D * allOnesMatrix V).trace = 0 := by
      simp only [D, Matrix.sub_mul, Matrix.add_mul, Matrix.trace_sub, Matrix.trace_add, hsum_single]
      ring
    have hfD := hf_zero_of_dir D hDs hDe hDt
    rw [hf_symm D hDs] at hfD
    have hHkj : H k j = H j k := by
      have := congrFun (congrFun hH_symm.eq j) k; simpa [Matrix.transpose_apply] using this
    have htrD : (H * D).trace = H j k + H k j - H j j - H k k := by
      simp only [D, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, htr_single]
      ring
    rw [htrD, hHkj, hH_diag j, hH_diag k] at hfD
    linarith
  have hf_one : f (1 : Matrix V V ℝ) = (Fintype.card V : ℝ) * c := by
    rw [hf_symm 1 Matrix.isSymm_one, Matrix.mul_one, Matrix.trace]
    simp [Matrix.diag, hH_diag]
  have hc_nonneg : 0 ≤ c := by
    by_contra hc_lt
    push Not at hc_lt
    have hmem : ∀ β : ℝ, 0 ≤ β → X₀ + β • (1 : Matrix V V ℝ) ∈ L := fun β hβ ↦ by
      refine ⟨by simp [Matrix.IsSymm, hX₀_mem.1.eq], fun j k hjk ↦ by
        simp [hX₀_mem.2.1 j k hjk, Matrix.one_apply_ne hjk.ne], ?_⟩
      have hβ_tr : ((β • (1 : Matrix V V ℝ)) * allOnesMatrix V).trace = β * Fintype.card V := by
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, trace_mul_allOnes]
        simp [Matrix.one_apply]
      rw [Matrix.add_mul, Matrix.trace_add, hβ_tr]
      nlinarith [hX₀_mem.2.2]
    let β : ℝ := max 0 ((f X₀ - v + 1) / (-((Fintype.card V : ℝ) * c)))
    have hpos : 0 < -((Fintype.card V : ℝ) * c) := by nlinarith
    have hlt := hfv (X₀ + β • (1 : Matrix V V ℝ)) (hmem β (le_max_left _ _))
    rw [map_add, map_smul f β 1, smul_eq_mul, hf_one] at hlt
    have hβge : (f X₀ - v + 1) / (-((Fintype.card V : ℝ) * c)) ≤ β := le_max_right _ _
    have hmul : f X₀ - v + 1 ≤ β * (-((Fintype.card V : ℝ) * c)) :=
      (div_le_iff₀ hpos).mp hβge
    linarith
  have hc_pos : 0 < c := by
    rcases hc_nonneg.eq_or_lt with h0 | hpos
    · exfalso
      have hX₀_val : f X₀ = 0 := by simp [X₀, map_smul, hf_one, ← h0]
      have hI_mem : ((Fintype.card V : ℝ)⁻¹) • (1 : Matrix V V ℝ) ∈ K :=
        ⟨(isLovaszFeasible_inv_card_one G).posSemidef,
          (isLovaszFeasible_inv_card_one G).trace_eq_one⟩
      have hI_val : f (((Fintype.card V : ℝ)⁻¹) • (1 : Matrix V V ℝ)) = 0 := by
        simp [map_smul, hf_one, ← h0]
      linarith [hfu _ hI_mem, hfv _ hX₀_mem]
    · exact hpos
  have hfX₀ : f X₀ = c * t := by
    simp only [X₀, map_smul, smul_eq_mul, hf_one]
    field_simp [hcard_pos.ne']
  have huct : u < c * t := by linarith [hfv _ hX₀_mem]
  let W : Matrix V V ℝ := t • (1 : Matrix V V ℝ) - c⁻¹ • H
  refine ⟨W, ?_, ?_, ?_⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
    · rw [Matrix.isHermitian_iff_isSymm]
      simp [W, Matrix.IsSymm, hH_symm.eq]
    · intro x
      by_cases hx : x = 0
      · simp [hx]
      · have hnorm_pos : 0 < x ⬝ᵥ x := by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
          have hle : x i * x i ≤ ∑ j : V, x j * x j :=
            Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
          exact lt_of_lt_of_le (mul_self_pos.mpr hi) hle
        let ρ : Matrix V V ℝ := (x ⬝ᵥ x)⁻¹ • Matrix.vecMulVec x x
        have hρ_K : ρ ∈ K := by
          refine ⟨(Matrix.posSemidef_vecMulVec_self_star x).smul (by positivity), ?_⟩
          have htr : (Matrix.vecMulVec x x).trace = x ⬝ᵥ x := by
            simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct]
          rw [Matrix.trace_smul, smul_eq_mul, htr, inv_mul_cancel₀ hnorm_pos.ne']
        have hρ_symm : ρ.IsSymm := by
          ext a b; simp [ρ, Matrix.transpose_apply, Matrix.vecMulVec_apply, mul_comm]
        have hfρ : (H * ρ).trace < c * t := by
          rw [← hf_symm ρ hρ_symm]; exact (hfu ρ hρ_K).trans huct
        have htr_Wρ : (W * ρ).trace = (x ⬝ᵥ x)⁻¹ * (x ⬝ᵥ (W *ᵥ x)) := by
          simp only [ρ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
          congr 1
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
            dotProduct, Matrix.mulVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        have htr_Wρ_eq : (W * ρ).trace = t - c⁻¹ * (H * ρ).trace := by
          simp only [W, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.one_mul,
            Matrix.trace_smul, smul_eq_mul, hρ_K.2, mul_one]
        have htr_nonneg : 0 ≤ (W * ρ).trace := by
          rw [htr_Wρ_eq]
          have hdiv : c⁻¹ * (H * ρ).trace < t := by
            rw [inv_mul_lt_iff₀ hc_pos]; exact hfρ
          linarith
        rw [htr_Wρ] at htr_nonneg
        have hdot : 0 ≤ x ⬝ᵥ (W *ᵥ x) :=
          nonneg_of_mul_nonneg_right htr_nonneg (inv_pos.mpr hnorm_pos)
        simpa using hdot
  · intro j
    simp [W, hH_diag j, inv_mul_cancel₀ hc_pos.ne']
  · intro j k hjk hna
    simp [W, Matrix.one_apply_ne hjk, hH_nonadj j k hjk hna, inv_mul_cancel₀ hc_pos.ne']

/-- **Strong SDP duality**: for any `t > lovaszThetaSDP G` on a nonempty finite graph, there exists
an orthonormal representation `u` of `G` and unit handle `c` certifying `1 ≤ t ⟪c, u v⟫²`. -/
theorem exists_isOrthonormalRep_of_gt_lovaszThetaSDP [Nonempty V] (G : SimpleGraph V)
    {t : ℝ} (ht : lovaszThetaSDP G < t) :
    ∃ (d : ℕ) (u : V → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d)),
      G.IsOrthonormalRepresentation u ∧ ‖c‖ = 1 ∧ ∀ v : V, 1 ≤ t * ⟪c, u v⟫ ^ 2 := by
  have ht_pos : 0 < t := lt_of_le_of_lt (lovaszThetaSDP_nonneg G) ht
  obtain ⟨W, hW_psd, hW_diag, hW_nonadj⟩ := exists_dual_psd_of_gt_lovaszThetaSDP G ht
  obtain ⟨m, v, hW_sum⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hW_psd
  let c : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single 0 1
  let u : V → EuclideanSpace ℝ (Fin (m + 1)) := fun j ↦
    WithLp.toLp 2 (Fin.cons ((Real.sqrt t)⁻¹) fun i : Fin m ↦ (Real.sqrt t)⁻¹ * v i j)
  have hinner_u : ∀ j k : V, ⟪u j, u k⟫ = t⁻¹ * (1 + W j k) := fun j k ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [u, star_trivial, dotProduct, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
    have hWjk : W j k = ∑ i : Fin m, v i j * v i k := by
      rw [hW_sum]; simp [Matrix.sum_apply, Matrix.vecMulVec_apply]
    rw [hWjk]
    have hsq : (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ = t⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt ht_pos.le]
    calc (Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹ +
          ∑ i : Fin m, ((Real.sqrt t)⁻¹ * v i k) * ((Real.sqrt t)⁻¹ * v i j)
        = t⁻¹ + ∑ i : Fin m, t⁻¹ * (v i j * v i k) := by
          rw [hsq]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
          calc ((Real.sqrt t)⁻¹ * v i k) * ((Real.sqrt t)⁻¹ * v i j)
              = ((Real.sqrt t)⁻¹ * (Real.sqrt t)⁻¹) * (v i j * v i k) := by ring
            _ = t⁻¹ * (v i j * v i k) := by rw [hsq]
      _ = t⁻¹ * (1 + ∑ i : Fin m, v i j * v i k) := by rw [← Finset.mul_sum]; ring
  refine ⟨m + 1, u, c, ?_, by simp [c], fun j ↦ ?_⟩
  · refine ⟨fun j ↦ ?_, fun j k hjk hna ↦ ?_⟩
    · have hsq : ‖u j‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, hinner_u j j, hW_diag j, add_sub_cancel,
          inv_mul_cancel₀ ht_pos.ne']
      nlinarith [norm_nonneg (u j)]
    · rw [hinner_u j k, hW_nonadj j k hjk hna]; ring
  · have hcu : ⟪c, u j⟫ = (Real.sqrt t)⁻¹ := by
      simp [c, u, EuclideanSpace.inner_single_left]
    rw [hcu, inv_pow, Real.sq_sqrt ht_pos.le, mul_inv_cancel₀ ht_pos.ne']

/-- Link to `CslibFrontier`'s `SimpleGraph.lovaszTheta`: `G.lovaszTheta ≤ lovaszThetaSDP G`. -/
theorem lovaszTheta_le_lovaszThetaSDP (G : SimpleGraph V) :
    G.lovaszTheta ≤ lovaszThetaSDP G := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [lovaszThetaSDP_eq_zero_of_isEmpty, SimpleGraph.lovaszTheta_eq_zero_of_isEmpty]
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have ht : lovaszThetaSDP G < lovaszThetaSDP G + ε := lt_add_of_pos_right _ hε
    have ht_pos : 0 < lovaszThetaSDP G + ε := lt_of_le_of_lt (lovaszThetaSDP_nonneg G) ht
    obtain ⟨_, u, c, hu, hc, hb⟩ := exists_isOrthonormalRep_of_gt_lovaszThetaSDP G ht
    exact SimpleGraph.lovaszTheta_le_of_rep hu hc ht_pos hb

end StrongDuality

section GraphProperties

variable {V V₁ V₂ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂]

/-- **Fact 5** (`fact:theta-mono`, `main.tex:417-422`): monotonicity of the Lovász theta function
under subgraph inclusion: if `G₁ ≤ G₂`, then `ϑ(G₁) ≥ ϑ(G₂)`. -/
theorem lovaszThetaSDP_anti_of_le {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    lovaszThetaSDP G₂ ≤ lovaszThetaSDP G₁ := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [lovaszThetaSDP_eq_zero_of_isEmpty]
  · obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G₂
    rw [← hval]
    exact trace_mul_allOnes_le_lovaszThetaSDP
      ⟨hρ.posSemidef, hρ.trace_eq_one, fun _ _ hadj ↦ hρ.zero_on_adj (h hadj)⟩

/-- **Fact 4** (`fact:theta-sum`, `main.tex:410-415`, Section 18 of Knuth 1993):
additivity of the Lovász theta function under disjoint union:
`ϑ(Γ₁ ⊔ Γ₂) = ϑ(Γ₁) + ϑ(Γ₂)`. -/
theorem lovaszThetaSDP_disjointUnion (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    lovaszThetaSDP (disjointUnionGraph G₁ G₂) = lovaszThetaSDP G₁ + lovaszThetaSDP G₂ := by
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · rcases isEmpty_or_nonempty V₂ with hV₂ | hV₂
    · have : IsEmpty (V₁ ⊕ V₂) := instIsEmptySum
      simp [lovaszThetaSDP_eq_zero_of_isEmpty]
    · rw [lovaszThetaSDP_eq_zero_of_isEmpty G₁, zero_add]
      let e : disjointUnionGraph G₁ G₂ ≃g G₂ :=
        { toEquiv := Equiv.emptySum V₁ V₂
          map_rel_iff' := by
            rintro (a | a) (b | b)
            · exact isEmptyElim a
            · exact isEmptyElim a
            · exact isEmptyElim b
            · rfl }
      exact lovaszThetaSDP_eq_of_iso e
  rcases isEmpty_or_nonempty V₂ with hV₂ | hV₂
  · rw [lovaszThetaSDP_eq_zero_of_isEmpty G₂, add_zero]
    let e : disjointUnionGraph G₁ G₂ ≃g G₁ :=
      { toEquiv := Equiv.sumEmpty V₁ V₂
        map_rel_iff' := by
          rintro (a | a) (b | b)
          · rfl
          · exact isEmptyElim b
          · exact isEmptyElim a
          · exact isEmptyElim a }
    exact lovaszThetaSDP_eq_of_iso e
  have hθ₁_pos : 0 < lovaszThetaSDP G₁ := lovaszThetaSDP_pos G₁
  have hθ₂_pos : 0 < lovaszThetaSDP G₂ := lovaszThetaSDP_pos G₂
  refine le_antisymm ?_ ?_
  · obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP (disjointUnionGraph G₁ G₂)
    rw [← hval]
    let ρ₁₁ : Matrix V₁ V₁ ℝ := ρ.submatrix Sum.inl Sum.inl
    let ρ₂₂ : Matrix V₂ V₂ ℝ := ρ.submatrix Sum.inr Sum.inr
    have hρ₁₁_psd : ρ₁₁.PosSemidef := hρ.posSemidef.submatrix Sum.inl
    have hρ₂₂_psd : ρ₂₂.PosSemidef := hρ.posSemidef.submatrix Sum.inr
    set t₁ : ℝ := ρ₁₁.trace
    set t₂ : ℝ := ρ₂₂.trace
    have ht₁_nn : 0 ≤ t₁ := Finset.sum_nonneg fun i _ ↦ posSemidef_diag_nonneg hρ₁₁_psd i
    have ht₂_nn : 0 ≤ t₂ := Finset.sum_nonneg fun i _ ↦ posSemidef_diag_nonneg hρ₂₂_psd i
    have ht_sum : t₁ + t₂ = 1 := by
      have htr := hρ.trace_eq_one
      simpa [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, t₁, t₂, ρ₁₁, ρ₂₂] using htr
    let e₁ : V₁ ⊕ V₂ → ℝ := fun x ↦ match x with | Sum.inl _ => 1 | Sum.inr _ => 0
    let e₂ : V₁ ⊕ V₂ → ℝ := fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1
    set s₁ : ℝ := e₁ ⬝ᵥ (ρ *ᵥ e₁)
    set s₂ : ℝ := e₂ ⬝ᵥ (ρ *ᵥ e₂)
    set s₁₂ : ℝ := e₁ ⬝ᵥ (ρ *ᵥ e₂)
    have hs₁_eq : s₁ = (ρ₁₁ * allOnesMatrix V₁).trace := by
      simp [s₁, e₁, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, trace_mul_allOnes, ρ₁₁]
    have hs₂_eq : s₂ = (ρ₂₂ * allOnesMatrix V₂).trace := by
      simp [s₂, e₂, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, trace_mul_allOnes, ρ₂₂]
    have hs₁_nn : 0 ≤ s₁ := by simpa [s₁] using hρ.posSemidef.dotProduct_mulVec_nonneg e₁
    have hs₂_nn : 0 ≤ s₂ := by simpa [s₂] using hρ.posSemidef.dotProduct_mulVec_nonneg e₂
    have hcs : s₁₂ ^ 2 ≤ s₁ * s₂ := posSemidef_cauchy_schwarz hρ.posSemidef e₁ e₂
    have hs₁₂_le : s₁₂ ≤ Real.sqrt s₁ * Real.sqrt s₂ := by
      rw [← Real.sqrt_mul hs₁_nn]
      exact Real.le_sqrt_of_sq_le hcs
    have hs₁_le : s₁ ≤ t₁ * lovaszThetaSDP G₁ := by
      rw [hs₁_eq]
      rcases ht₁_nn.eq_or_lt with h0 | hpos
      · have hdiag0 : ∀ i : V₁, ρ₁₁ i i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            posSemidef_diag_nonneg hρ₁₁_psd j).mp h0.symm i (Finset.mem_univ i)
        have hzero : ρ₁₁ = 0 := by
          ext i j
          simp only [Matrix.zero_apply]
          have hsq := posSemidef_two_by_two hρ₁₁_psd i j
          rw [hdiag0 i, zero_mul] at hsq
          nlinarith [sq_nonneg (ρ₁₁ i j)]
        simp [← h0, hzero]
      · have hfeas₁ : IsLovaszFeasible G₁ (t₁⁻¹ • ρ₁₁) :=
          ⟨hρ₁₁_psd.smul (by positivity),
            by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne'],
            fun j k hjk ↦ by
              simp [ρ₁₁, hρ.zero_on_adj ((disjointUnionGraph_adj_inl_inl G₁ G₂ j k).mpr hjk)]⟩
        have hle := trace_mul_allOnes_le_lovaszThetaSDP hfeas₁
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_le_iff₀ hpos] at hle
        exact hle
    have hs₂_le : s₂ ≤ t₂ * lovaszThetaSDP G₂ := by
      rw [hs₂_eq]
      rcases ht₂_nn.eq_or_lt with h0 | hpos
      · have hdiag0 : ∀ i : V₂, ρ₂₂ i i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
            posSemidef_diag_nonneg hρ₂₂_psd j).mp h0.symm i (Finset.mem_univ i)
        have hzero : ρ₂₂ = 0 := by
          ext i j
          simp only [Matrix.zero_apply]
          have hsq := posSemidef_two_by_two hρ₂₂_psd i j
          rw [hdiag0 i, zero_mul] at hsq
          nlinarith [sq_nonneg (ρ₂₂ i j)]
        simp [← h0, hzero]
      · have hfeas₂ : IsLovaszFeasible G₂ (t₂⁻¹ • ρ₂₂) :=
          ⟨hρ₂₂_psd.smul (by positivity),
            by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ hpos.ne'],
            fun j k hjk ↦ by
              simp [ρ₂₂, hρ.zero_on_adj ((disjointUnionGraph_adj_inr_inr G₁ G₂ j k).mpr hjk)]⟩
        have hle := trace_mul_allOnes_le_lovaszThetaSDP hfeas₂
        rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, inv_mul_le_iff₀ hpos] at hle
        exact hle
    have htotal : (ρ * allOnesMatrix (V₁ ⊕ V₂)).trace = s₁ + 2 * s₁₂ + s₂ := by
      have hsymm_s : e₂ ⬝ᵥ (ρ *ᵥ e₁) = s₁₂ := by
        have hA' : ρᵀ = ρ := by simpa [Matrix.IsHermitian] using hρ.posSemidef.isHermitian
        calc e₂ ⬝ᵥ (ρ *ᵥ e₁) = (ρᵀ *ᵥ e₂) ⬝ᵥ e₁ := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
          _ = s₁₂ := by rw [hA', dotProduct_comm]
      have hsum : (e₁ + e₂) = (1 : V₁ ⊕ V₂ → ℝ) := by
        ext x; cases x <;> simp [e₁, e₂]
      calc (ρ * allOnesMatrix (V₁ ⊕ V₂)).trace
          = (1 : V₁ ⊕ V₂ → ℝ) ⬝ᵥ (ρ *ᵥ (1 : V₁ ⊕ V₂ → ℝ)) := by
              simp [trace_mul_allOnes, dotProduct, Matrix.mulVec]
        _ = (e₁ + e₂) ⬝ᵥ (ρ *ᵥ (e₁ + e₂)) := by rw [hsum]
        _ = s₁ + 2 * s₁₂ + s₂ := by
              simp only [Matrix.mulVec_add, dotProduct_add, add_dotProduct, hsymm_s, s₁, s₂, s₁₂]
              ring
    rw [htotal]
    have hsq_le : (Real.sqrt s₁ + Real.sqrt s₂) ^ 2 ≤
        (t₁ + t₂) * (lovaszThetaSDP G₁ + lovaszThetaSDP G₂) := by
      have h1 : Real.sqrt s₁ ≤ Real.sqrt (t₁ * lovaszThetaSDP G₁) := Real.sqrt_le_sqrt hs₁_le
      have h2 : Real.sqrt s₂ ≤ Real.sqrt (t₂ * lovaszThetaSDP G₂) := Real.sqrt_le_sqrt hs₂_le
      have hcs2 : (Real.sqrt (t₁ * lovaszThetaSDP G₁) + Real.sqrt (t₂ * lovaszThetaSDP G₂)) ^ 2 ≤
          (t₁ + t₂) * (lovaszThetaSDP G₁ + lovaszThetaSDP G₂) := by
        have hsq1 : Real.sqrt (t₁ * lovaszThetaSDP G₁) ^ 2 = t₁ * lovaszThetaSDP G₁ :=
          Real.sq_sqrt (mul_nonneg ht₁_nn hθ₁_pos.le)
        have hsq2 : Real.sqrt (t₂ * lovaszThetaSDP G₂) ^ 2 = t₂ * lovaszThetaSDP G₂ :=
          Real.sq_sqrt (mul_nonneg ht₂_nn hθ₂_pos.le)
        have hdiff : 0 ≤ (Real.sqrt (t₁ * lovaszThetaSDP G₂) -
            Real.sqrt (t₂ * lovaszThetaSDP G₁)) ^ 2 := sq_nonneg _
        have hsq3 : Real.sqrt (t₁ * lovaszThetaSDP G₂) ^ 2 = t₁ * lovaszThetaSDP G₂ :=
          Real.sq_sqrt (mul_nonneg ht₁_nn hθ₂_pos.le)
        have hsq4 : Real.sqrt (t₂ * lovaszThetaSDP G₁) ^ 2 = t₂ * lovaszThetaSDP G₁ :=
          Real.sq_sqrt (mul_nonneg ht₂_nn hθ₁_pos.le)
        have hprod_eq : Real.sqrt (t₁ * lovaszThetaSDP G₁) * Real.sqrt (t₂ * lovaszThetaSDP G₂) =
            Real.sqrt (t₁ * lovaszThetaSDP G₂) * Real.sqrt (t₂ * lovaszThetaSDP G₁) := by
          rw [← Real.sqrt_mul (mul_nonneg ht₁_nn hθ₁_pos.le),
            ← Real.sqrt_mul (mul_nonneg ht₁_nn hθ₂_pos.le)]
          congr 1; ring
        nlinarith
      have hnn : 0 ≤ Real.sqrt s₁ + Real.sqrt s₂ := by positivity
      have hstep : (Real.sqrt s₁ + Real.sqrt s₂) ^ 2 ≤
          (Real.sqrt (t₁ * lovaszThetaSDP G₁) + Real.sqrt (t₂ * lovaszThetaSDP G₂)) ^ 2 := by
        nlinarith
      exact hstep.trans hcs2
    rw [ht_sum, one_mul] at hsq_le
    nlinarith [Real.sq_sqrt hs₁_nn, Real.sq_sqrt hs₂_nn]
  · obtain ⟨ρ₁, hρ₁, hval₁⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G₁
    obtain ⟨ρ₂, hρ₂, hval₂⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G₂
    set θ₁ := lovaszThetaSDP G₁
    set θ₂ := lovaszThetaSDP G₂
    set lam : ℝ := θ₁ / (θ₁ + θ₂)
    have hsum_pos : 0 < θ₁ + θ₂ := by linarith
    have hlam_pos : 0 < lam := div_pos hθ₁_pos hsum_pos
    have h1mlam_eq : 1 - lam = θ₂ / (θ₁ + θ₂) := by
      simp only [lam]; field_simp [hsum_pos.ne']; ring
    have h1mlam_pos : 0 < 1 - lam := by rw [h1mlam_eq]; exact div_pos hθ₂_pos hsum_pos
    let r₁ : V₁ → ℝ := ρ₁ *ᵥ (1 : V₁ → ℝ)
    let r₂ : V₂ → ℝ := ρ₂ *ᵥ (1 : V₂ → ℝ)
    let coeff : ℝ := Real.sqrt (lam * (1 - lam)) / Real.sqrt (θ₁ * θ₂)
    let ρ : Matrix (V₁ ⊕ V₂) (V₁ ⊕ V₂) ℝ := Matrix.of fun x y ↦ match x, y with
      | Sum.inl i, Sum.inl j => lam * ρ₁ i j
      | Sum.inr i, Sum.inr j => (1 - lam) * ρ₂ i j
      | Sum.inl i, Sum.inr j => coeff * (r₁ i * r₂ j)
      | Sum.inr i, Sum.inl j => coeff * (r₂ i * r₁ j)
    have hρ_feas : IsLovaszFeasible (disjointUnionGraph G₁ G₂) ρ := by
      refine ⟨?_, ?_, ?_⟩
      · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
        · rw [Matrix.isHermitian_iff_isSymm]
          have h1s : ρ₁ᵀ = ρ₁ := by simpa [Matrix.IsHermitian] using hρ₁.posSemidef.isHermitian
          have h2s : ρ₂ᵀ = ρ₂ := by simpa [Matrix.IsHermitian] using hρ₂.posSemidef.isHermitian
          ext x y
          cases x with
          | inl i => cases y with
            | inl j =>
              have h := congrFun (congrFun h1s i) j
              simpa [ρ, Matrix.transpose_apply] using congrArg (lam * ·) h
            | inr j => simp [ρ, Matrix.transpose_apply, mul_comm]
          | inr i => cases y with
            | inl j => simp [ρ, Matrix.transpose_apply, mul_comm]
            | inr j =>
              have h := congrFun (congrFun h2s i) j
              simpa [ρ, Matrix.transpose_apply] using congrArg ((1 - lam) * ·) h
        · intro z
          let x : V₁ → ℝ := z ∘ Sum.inl
          let y : V₂ → ℝ := z ∘ Sum.inr
          set q₁ : ℝ := x ⬝ᵥ (ρ₁ *ᵥ x)
          set q₂ : ℝ := y ⬝ᵥ (ρ₂ *ᵥ y)
          have hq₁_nn : 0 ≤ q₁ := by simpa [q₁] using hρ₁.posSemidef.dotProduct_mulVec_nonneg x
          have hq₂_nn : 0 ≤ q₂ := by simpa [q₂] using hρ₂.posSemidef.dotProduct_mulVec_nonneg y
          have h1dot : (1 : V₁ → ℝ) ⬝ᵥ (ρ₁ *ᵥ (1 : V₁ → ℝ)) = θ₁ := by
            simpa [dotProduct, Matrix.mulVec, trace_mul_allOnes] using hval₁
          have h2dot : (1 : V₂ → ℝ) ⬝ᵥ (ρ₂ *ᵥ (1 : V₂ → ℝ)) = θ₂ := by
            simpa [dotProduct, Matrix.mulVec, trace_mul_allOnes] using hval₂
          have hcs1 : (x ⬝ᵥ r₁) ^ 2 ≤ q₁ * θ₁ := by
            rw [← h1dot]; exact posSemidef_cauchy_schwarz hρ₁.posSemidef x 1
          have hcs2 : (y ⬝ᵥ r₂) ^ 2 ≤ q₂ * θ₂ := by
            rw [← h2dot]; exact posSemidef_cauchy_schwarz hρ₂.posSemidef y 1
          have hcross_sq : ((x ⬝ᵥ r₁) * (y ⬝ᵥ r₂)) ^ 2 ≤ (q₁ * θ₁) * (q₂ * θ₂) := by
            rw [mul_pow]
            exact mul_le_mul hcs1 hcs2 (sq_nonneg _) (mul_nonneg hq₁_nn hθ₁_pos.le)
          have hcross_abs : |coeff * ((x ⬝ᵥ r₁) * (y ⬝ᵥ r₂))| ≤
              Real.sqrt (lam * q₁) * Real.sqrt ((1 - lam) * q₂) := by
            have hcoeff_nn : 0 ≤ coeff := by positivity
            rw [abs_mul, abs_of_nonneg hcoeff_nn]
            have habs : |(x ⬝ᵥ r₁) * (y ⬝ᵥ r₂)| ≤ Real.sqrt (q₁ * θ₁ * (q₂ * θ₂)) :=
              Real.abs_le_sqrt hcross_sq
            calc coeff * |(x ⬝ᵥ r₁) * (y ⬝ᵥ r₂)|
                ≤ coeff * Real.sqrt (q₁ * θ₁ * (q₂ * θ₂)) :=
                  mul_le_mul_of_nonneg_left habs hcoeff_nn
              _ = Real.sqrt (lam * q₁) * Real.sqrt ((1 - lam) * q₂) := by
                  simp only [coeff]
                  rw [← Real.sqrt_mul (mul_nonneg hlam_pos.le hq₁_nn)]
                  have hθ_prod_pos : 0 < Real.sqrt (θ₁ * θ₂) :=
                    Real.sqrt_pos.mpr (mul_pos hθ₁_pos hθ₂_pos)
                  rw [div_mul_eq_mul_div, div_eq_iff hθ_prod_pos.ne',
                    ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
                  congr 1; ring
          have hquad : star z ⬝ᵥ (ρ *ᵥ z) =
              lam * q₁ + (1 - lam) * q₂ + 2 * (coeff * ((x ⬝ᵥ r₁) * (y ⬝ᵥ r₂))) := by
            simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type, ρ,
              Matrix.of_apply, mul_add, Finset.sum_add_distrib, q₁, q₂, x, y, Function.comp_apply]
            have hA : (∑ i : V₁, z (Sum.inl i) * ∑ j : V₁, lam * ρ₁ i j * z (Sum.inl j)) =
                lam * ∑ i : V₁, z (Sum.inl i) * ∑ j : V₁, ρ₁ i j * z (Sum.inl j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc, mul_comm lam, mul_assoc]; congr 1
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hB : (∑ i : V₂, z (Sum.inr i) * ∑ j : V₂, (1 - lam) * ρ₂ i j * z (Sum.inr j)) =
                (1 - lam) * ∑ i : V₂, z (Sum.inr i) * ∑ j : V₂, ρ₂ i j * z (Sum.inr j) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [← mul_assoc, mul_comm (1 - lam), mul_assoc]; congr 1
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hC : (∑ i : V₁, z (Sum.inl i) * ∑ j : V₂, coeff * (r₁ i * r₂ j) * z (Sum.inr j)) =
                coeff * ((∑ i : V₁, z (Sum.inl i) * r₁ i) * (∑ j : V₂, z (Sum.inr j) * r₂ j)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            have hD : (∑ i : V₂, z (Sum.inr i) * ∑ j : V₁, coeff * (r₂ i * r₁ j) * z (Sum.inl j)) =
                coeff * ((∑ i : V₁, z (Sum.inl i) * r₁ i) * (∑ j : V₂, z (Sum.inr j) * r₂ j)) := by
              rw [mul_comm (∑ i : V₁, _), Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hA, hB, hC, hD]; ring
          rw [hquad]
          have hge := neg_abs_le (coeff * ((x ⬝ᵥ r₁) * (y ⬝ᵥ r₂)))
          have hsq1 := Real.sq_sqrt (mul_nonneg hlam_pos.le hq₁_nn)
          have hsq2 := Real.sq_sqrt (mul_nonneg h1mlam_pos.le hq₂_nn)
          nlinarith [sq_nonneg (Real.sqrt (lam * q₁) - Real.sqrt ((1 - lam) * q₂))]
      · simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, ρ, Matrix.of_apply,
          ← Finset.mul_sum]
        have h1 : (∑ i : V₁, ρ₁ i i) = 1 := hρ₁.trace_eq_one
        have h2 : (∑ i : V₂, ρ₂ i i) = 1 := hρ₂.trace_eq_one
        rw [h1, h2]; ring
      · rintro (i | i) (j | j) hij
        · simp [ρ, hρ₁.zero_on_adj hij]
        · exact hij.elim
        · exact hij.elim
        · simp [ρ, hρ₂.zero_on_adj hij]
    have hval_ρ : (ρ * allOnesMatrix (V₁ ⊕ V₂)).trace = θ₁ + θ₂ := by
      rw [trace_mul_allOnes]
      simp only [Fintype.sum_sum_type, ρ, Matrix.of_apply, Finset.sum_add_distrib]
      have h1 : (∑ i : V₁, ∑ j : V₁, lam * ρ₁ i j) = lam * θ₁ := by
        simp only [← Finset.mul_sum]; rw [← trace_mul_allOnes, hval₁]
      have h2 : (∑ i : V₂, ∑ j : V₂, (1 - lam) * ρ₂ i j) = (1 - lam) * θ₂ := by
        simp only [← Finset.mul_sum]; rw [← trace_mul_allOnes, hval₂]
      have hr1 : (∑ i : V₁, r₁ i) = θ₁ := by
        simpa [r₁, Matrix.mulVec, dotProduct, trace_mul_allOnes] using hval₁
      have hr2 : (∑ j : V₂, r₂ j) = θ₂ := by
        simpa [r₂, Matrix.mulVec, dotProduct, trace_mul_allOnes] using hval₂
      have h3 : (∑ i : V₁, ∑ j : V₂, coeff * (r₁ i * r₂ j)) = coeff * (θ₁ * θ₂) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hr1, hr2]
      have h4 : (∑ i : V₂, ∑ j : V₁, coeff * (r₂ i * r₁ j)) = coeff * (θ₁ * θ₂) := by
        simp only [← Finset.mul_sum, ← Finset.sum_mul, hr1, hr2]; ring
      rw [h1, h2, h3, h4]
      have hcoeff_prod : coeff * (θ₁ * θ₂) = θ₁ * θ₂ / (θ₁ + θ₂) := by
        simp only [coeff, lam, h1mlam_eq]
        have hsqrt_eq : Real.sqrt (θ₁ / (θ₁ + θ₂) * (θ₂ / (θ₁ + θ₂))) =
            Real.sqrt (θ₁ * θ₂) / (θ₁ + θ₂) := by
          rw [show θ₁ / (θ₁ + θ₂) * (θ₂ / (θ₁ + θ₂)) = (θ₁ * θ₂) / (θ₁ + θ₂) ^ 2 by
                rw [div_mul_div_comm, sq],
            Real.sqrt_div (mul_nonneg hθ₁_pos.le hθ₂_pos.le), Real.sqrt_sq hsum_pos.le]
        rw [hsqrt_eq]
        have hsq_pos : 0 < Real.sqrt (θ₁ * θ₂) := Real.sqrt_pos.mpr (mul_pos hθ₁_pos hθ₂_pos)
        field_simp [hsq_pos.ne', hsum_pos.ne']
      rw [hcoeff_prod]
      simp only [lam, h1mlam_eq]
      field_simp [hsum_pos.ne']
    rw [← hval_ρ]
    exact trace_mul_allOnes_le_lovaszThetaSDP hρ_feas

/-- **Fact 3** (`fact:theta-product`, `main.tex:403-408`, Theorem 7 of Lovász 1979):
multiplicativity of the Lovász theta function under the strong product:
`ϑ(Γ₁ ⊠ Γ₂) = ϑ(Γ₁) · ϑ(Γ₂)`. -/
theorem lovaszThetaSDP_strongProd (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    lovaszThetaSDP (G₁ ⊠ G₂) = lovaszThetaSDP G₁ * lovaszThetaSDP G₂ := by
  rcases isEmpty_or_nonempty V₁ with hV₁ | hV₁
  · have : IsEmpty (V₁ × V₂) := Function.isEmpty Prod.fst
    simp [lovaszThetaSDP_eq_zero_of_isEmpty]
  rcases isEmpty_or_nonempty V₂ with hV₂ | hV₂
  · have : IsEmpty (V₁ × V₂) := Function.isEmpty Prod.snd
    simp [lovaszThetaSDP_eq_zero_of_isEmpty]
  refine le_antisymm ?_ ?_
  · -- Upper bound via strong duality and tensor products of orthonormal representations.
    have hθ₁_pos : 0 < lovaszThetaSDP G₁ := lovaszThetaSDP_pos G₁
    have hθ₂_pos : 0 < lovaszThetaSDP G₂ := lovaszThetaSDP_pos G₂
    have hprod_le : ∀ t₁ t₂ : ℝ, lovaszThetaSDP G₁ < t₁ → lovaszThetaSDP G₂ < t₂ →
        lovaszThetaSDP (G₁ ⊠ G₂) ≤ t₁ * t₂ := by
      intro t₁ t₂ ht₁ ht₂
      obtain ⟨_, u₁, c₁, hu₁, hc₁, hb₁⟩ := exists_isOrthonormalRep_of_gt_lovaszThetaSDP G₁ ht₁
      obtain ⟨_, u₂, c₂, hu₂, hc₂, hb₂⟩ := exists_isOrthonormalRep_of_gt_lovaszThetaSDP G₂ ht₂
      refine lovaszThetaSDP_le_of_rep (hu₁.tmul hu₂) (c := c₁ ⊗ₜ[ℝ] c₂)
        (by rw [TensorProduct.norm_tmul, hc₁, hc₂, one_mul])
        (mul_pos (hθ₁_pos.trans ht₁) (hθ₂_pos.trans ht₂)) fun x ↦ ?_
      rw [TensorProduct.inner_tmul, mul_pow]
      calc (1 : ℝ) = 1 * 1 := (mul_one 1).symm
        _ ≤ (t₁ * ⟪c₁, u₁ x.1⟫ ^ 2) * (t₂ * ⟪c₂, u₂ x.2⟫ ^ 2) :=
            mul_le_mul (hb₁ x.1) (hb₂ x.2) zero_le_one (zero_le_one.trans (hb₁ x.1))
        _ = t₁ * t₂ * (⟪c₁, u₁ x.1⟫ ^ 2 * ⟪c₂, u₂ x.2⟫ ^ 2) := by ring
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set δ : ℝ := min 1 (ε / (lovaszThetaSDP G₁ + lovaszThetaSDP G₂ + 1))
    have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
    have hδ_le1 : δ ≤ 1 := min_le_left _ _
    have hδ_le : δ ≤ ε / (lovaszThetaSDP G₁ + lovaszThetaSDP G₂ + 1) := min_le_right _ _
    have h1 := hprod_le (lovaszThetaSDP G₁ + δ) (lovaszThetaSDP G₂ + δ)
      (lt_add_of_pos_right _ hδ_pos) (lt_add_of_pos_right _ hδ_pos)
    have hmul : δ * (lovaszThetaSDP G₁ + lovaszThetaSDP G₂ + 1) ≤ ε :=
      (le_div_iff₀ (by linarith)).mp hδ_le
    nlinarith
  · -- Lower bound via Kronecker product of optimal primal SDP matrices.
    obtain ⟨ρ₁, hρ₁, hval₁⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G₁
    obtain ⟨ρ₂, hρ₂, hval₂⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP G₂
    have hfeas : IsLovaszFeasible (G₁ ⊠ G₂) (ρ₁ ⊗ₖ ρ₂) := by
      refine ⟨hρ₁.posSemidef.kronecker hρ₂.posSemidef, ?_, ?_⟩
      · rw [Matrix.trace_kronecker, hρ₁.trace_eq_one, hρ₂.trace_eq_one, mul_one]
      · intro x y hxy
        rw [SimpleGraph.strongProd_adj] at hxy
        rcases hxy with ⟨hne, h1, h2⟩
        change ρ₁ x.1 y.1 * ρ₂ x.2 y.2 = 0
        rcases h1 with h1eq | h1adj
        · rcases h2 with h2eq | h2adj
          · exact absurd (Prod.ext h1eq h2eq) hne
          · rw [hρ₂.zero_on_adj h2adj, mul_zero]
        · rw [hρ₁.zero_on_adj h1adj, zero_mul]
    have hval_kron : ((ρ₁ ⊗ₖ ρ₂) * allOnesMatrix (V₁ × V₂)).trace =
        lovaszThetaSDP G₁ * lovaszThetaSDP G₂ := by
      rw [← hval₁, ← hval₂, trace_mul_allOnes, trace_mul_allOnes, trace_mul_allOnes]
      simp only [Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Finset.sum_mul_sum]
    rw [← hval_kron]
    exact trace_mul_allOnes_le_lovaszThetaSDP hfeas

end GraphProperties

/-- Lovász theta of the empty graph `K̄_m = ⊥` equals the number of vertices (`main.tex:681`). -/
theorem lovaszThetaSDP_bot (V : Type*) [Fintype V] :
    lovaszThetaSDP (⊥ : SimpleGraph V) = (Fintype.card V : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [lovaszThetaSDP_eq_zero_of_isEmpty]
  · refine le_antisymm ?_ ?_
    · classical
      let k : ℕ := Fintype.card V
      have hk : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos (α := V)
      let e : V ≃ Fin k := Fintype.equivFin V
      refine lovaszThetaSDP_le_of_rep (u := fun v ↦ EuclideanSpace.single (e v) (1 : ℝ))
        ⟨fun v ↦ by simp, fun v w hvw _ ↦ by
          rw [EuclideanSpace.inner_single_left]; simp [e.injective.ne hvw]⟩
        (c := WithLp.toLp 2 fun _ : Fin k ↦ (Real.sqrt (k : ℝ))⁻¹) ?_ hk fun v ↦ ?_
      · rw [EuclideanSpace.norm_eq]
        simp only [Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt hk.le, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_inv_cancel₀ hk.ne', Real.sqrt_one]
      · rw [EuclideanSpace.inner_single_right]
        simp only [one_mul, RCLike.conj_to_real, inv_pow, Real.sq_sqrt hk.le]
        rw [show (Fintype.card V : ℝ) = k from rfl, mul_inv_cancel₀ hk.ne']
    · have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
      let ρ : Matrix V V ℝ := (Fintype.card V : ℝ)⁻¹ • allOnesMatrix V
      have hfeas : IsLovaszFeasible (⊥ : SimpleGraph V) ρ := by
        refine ⟨?_, ?_, fun _ _ h ↦ h.elim⟩
        · have heq : allOnesMatrix V = Matrix.vecMulVec (1 : V → ℝ) (star (1 : V → ℝ)) := by
            ext i j; simp [allOnesMatrix, Matrix.vecMulVec_apply]
          rw [show ρ = (Fintype.card V : ℝ)⁻¹ • Matrix.vecMulVec (1 : V → ℝ) (star (1 : V → ℝ)) by
            rw [← heq]]
          exact (Matrix.posSemidef_vecMulVec_self_star _).smul (by positivity)
        · simp [ρ, Matrix.trace, Matrix.diag, hcard_pos.ne']
      have hval : (ρ * allOnesMatrix V).trace = Fintype.card V := by
        rw [trace_mul_allOnes]
        simp [ρ, Matrix.smul_apply, hcard_pos.ne']
      rw [← hval]
      exact trace_mul_allOnes_le_lovaszThetaSDP hfeas

/-- Lovász theta of the complete graph `K_m = ⊤` on a nonempty finite vertex set is `1`. -/
theorem lovaszThetaSDP_top (V : Type*) [Fintype V] [Nonempty V] :
    lovaszThetaSDP (⊤ : SimpleGraph V) = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · obtain ⟨ρ, hρ, hval⟩ := exists_lovaszFeasible_eq_lovaszThetaSDP (⊤ : SimpleGraph V)
    rw [← hval, trace_mul_allOnes]
    have hdiag : (∑ i : V, ∑ j : V, ρ i j) = ∑ i : V, ρ i i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun h ↦ absurd (Finset.mem_univ i) h)
      exact hρ.zero_on_adj hji.symm
    rw [hdiag]
    exact hρ.trace_eq_one.le
  · have hfeas := isLovaszFeasible_inv_card_one (⊤ : SimpleGraph V)
    have hcard_pos : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos (α := V)
    have hval : ((((Fintype.card V : ℝ)⁻¹) • (1 : Matrix V V ℝ)) * allOnesMatrix V).trace = 1 := by
      rw [trace_mul_allOnes]
      simp [Matrix.smul_apply, Matrix.one_apply, hcard_pos.ne']
    rw [← hval]
    exact trace_mul_allOnes_le_lovaszThetaSDP hfeas

end Papers.arxiv_2410_21811

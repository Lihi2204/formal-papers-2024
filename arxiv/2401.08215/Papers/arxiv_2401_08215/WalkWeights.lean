module

/- Source paper attribution (adapted work):
   Adapted from: Hongsheng Hu, "On exterior powers of reflection representations, II",
   arXiv:2401.08215, https://arxiv.org/abs/2401.08215 (also published in Canadian Journal of
   Mathematics, 2025, DOI: https://doi.org/10.4153/s0008414x25000215).
   Copyright (c) 2025 Hongsheng Hu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original author is implied.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Irreducible
public import Papers.arxiv_2401_08215.DigraphCoincidence
public import Papers.arxiv_2401_08215.ExteriorPowers
public import Papers.arxiv_2401_08215.MainTheorem1
public import Papers.arxiv_2401_08215.Preliminaries

import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Edge Ratios, Walk Weights, and Linear Space Reconstruction

This module formalizes Section 5.4 of Hongsheng Hu, "On exterior powers of
reflection representations, II" (`arXiv:2401.08215`), over an arbitrary field `F`
(characteristic-free):

1. **Edge ratios `z_{ij}`**: along each undirected edge of the induced associated digraph `G_I`,
   the nonzero scalar `Papers.arxiv_2401_08215.edgeRatio` compares the corresponding reflection
   coefficients of `ρ₁` and `ρ₂`, satisfies antisymmetric inversion (`edgeRatio_symm`), and equals
   the ratio of isomorphism ratio coefficients (`edgeRatio_eq_div_isoRatioCoeff`).
2. **Walk weights**: `Papers.arxiv_2401_08215.walkRatio` multiplies `edgeRatio` along any
   undirected walk in `G_I`, respecting concatenation and reversal.
3. **Telescoping walk formula (Lemma 5.11)**: for `2 ≤ d ≤ Module.finrank F V₁ - 1` and any basis
   subset `I ⊆ S`, `Papers.arxiv_2401_08215.walkRatio_eq_div_isoRatioCoeff` identifies `walkRatio`
   along any walk `u ↝ v` with the ratio `ζ_{v, f} / ζ_{u, f}` for any `(d - 1)`-tuple `f` in
   `I \ {u, v}`.
4. **Path independence and linear isomorphism (Proposition 5.12)**: when `G_I` is weakly connected,
   `walkRatio` depends only on the endpoints (`Papers.arxiv_2401_08215.walkRatio_eq_of_walk`),
   yielding well-defined nonzero vertex weights `Papers.arxiv_2401_08215.vertexRatio` (`z_i`)
   satisfying `x_{ih} z_h = z_i y_{ih}` (`Papers.arxiv_2401_08215.reflCoeff_mul_vertexRatio_eq`)
   and the candidate linear isomorphism `Papers.arxiv_2401_08215.reconstructedLinearEquiv :
   V₁ ≃ₗ[F] V₂` sending `α_i ↦ z_i • β_i`.

## Main declarations

- `Papers.arxiv_2401_08215.edgeRatio`, `Papers.arxiv_2401_08215.edgeRatio_def`,
  `Papers.arxiv_2401_08215.edgeRatio_of_adj_forward`,
  `Papers.arxiv_2401_08215.edgeRatio_of_adj_backward`,
  `Papers.arxiv_2401_08215.edgeRatio_ne_zero`, `Papers.arxiv_2401_08215.edgeRatio_symm`,
  `Papers.arxiv_2401_08215.edgeRatio_eq_div_isoRatioCoeff`
- `Papers.arxiv_2401_08215.walkRatio`, `Papers.arxiv_2401_08215.walkRatio_nil`,
  `Papers.arxiv_2401_08215.walkRatio_cons`, `Papers.arxiv_2401_08215.walkRatio_append`,
  `Papers.arxiv_2401_08215.walkRatio_concat`, `Papers.arxiv_2401_08215.walkRatio_ne_zero`,
  `Papers.arxiv_2401_08215.walkRatio_reverse`
- `Papers.arxiv_2401_08215.walkRatio_eq_div_isoRatioCoeff`,
  `Papers.arxiv_2401_08215.walkRatio_eq_of_walk`
- `Papers.arxiv_2401_08215.vertexRatio`, `Papers.arxiv_2401_08215.vertexRatio_def`,
  `Papers.arxiv_2401_08215.vertexRatio_eq_walkRatio`,
  `Papers.arxiv_2401_08215.vertexRatio_self`, `Papers.arxiv_2401_08215.vertexRatio_ne_zero`,
  `Papers.arxiv_2401_08215.vertexRatio_adj`,
  `Papers.arxiv_2401_08215.reflCoeff_mul_vertexRatio_eq`
- `Papers.arxiv_2401_08215.reconstructedLinearEquiv`,
  `Papers.arxiv_2401_08215.reconstructedLinearEquiv_apply_basis`,
  `Papers.arxiv_2401_08215.reconstructedLinearEquiv_apply_alpha`

## Source correspondence

- `ext-powers-II.tex`:
  - Section 5.4: `edgeRatio`, `walkRatio`, `vertexRatio`,
    `reconstructedLinearEquiv`.
  - `\label{lem-prod-zij}`: `walkRatio_eq_div_isoRatioCoeff`.
  - `\label{prop-zi}`: `walkRatio_eq_of_walk`, `vertexRatio_eq_walkRatio`.
  - `\eqref{eq-W-map-1}`: `reflCoeff_mul_vertexRatio_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08215

section PrivateHelpers

private lemma cons_injective_aux {α : Type*} {m : ℕ} {x : α} {f : Fin m → α}
    (hf : Function.Injective f) (hxf : ∀ k, f k ≠ x) :
    Function.Injective (Fin.cons x f : Fin (m + 1) → α) := by
  intro a b
  refine Fin.cases ?_ (fun k₁ ↦ ?_) a <;> refine Fin.cases ?_ (fun k₂ ↦ ?_) b <;> intro h <;>
    simp only [Fin.cons_zero, Fin.cons_succ] at h
  · rfl
  · exact absurd h.symm (hxf k₂)
  · exact absurd h (hxf k₁)
  · exact congrArg Fin.succ (hf h)

private lemma linearIndependent_cons_of_basis {F V S : Type*} [Field F] [AddCommGroup V]
    [Module F V] {α : S → V} {I : Finset S}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    {m : ℕ} {u : I} {f : Fin m → I} (hf : Function.Injective f) (hfu : ∀ k, f k ≠ u) :
    LinearIndependent F (α ∘ Fin.cons u.1 (Subtype.val ∘ f)) := by
  have hcomp : (α ∘ Fin.cons u.1 (Subtype.val ∘ f)) =
      (fun i : I ↦ α i.1) ∘ (Fin.cons u f : Fin (m + 1) → I) := by
    ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
  rw [hcomp]
  exact hind.comp _ (cons_injective_aux hf hfu)

private lemma linearIndependent_cons_cons_of_basis {F V S : Type*} [Field F] [AddCommGroup V]
    [Module F V] {α : S → V} {I : Finset S}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    {m : ℕ} {u v : I} (huv : u ≠ v) {f : Fin m → I}
    (hf : Function.Injective f) (hfu : ∀ k, f k ≠ u) (hfv : ∀ k, f k ≠ v) :
    LinearIndependent F (α ∘ Fin.cons u.1 (Fin.cons v.1 (Subtype.val ∘ f))) := by
  have hcomp : (α ∘ Fin.cons u.1 (Fin.cons v.1 (Subtype.val ∘ f))) =
      (fun i : I ↦ α i.1) ∘ (Fin.cons u (Fin.cons v f) : Fin (m + 2) → I) := by
    ext r; refine Fin.cases rfl (fun r₁ ↦ Fin.cases rfl (fun _ ↦ rfl) r₁) r
  rw [hcomp]
  exact hind.comp _ (cons_injective_aux (cons_injective_aux hf hfv)
    (fun r ↦ Fin.cases huv.symm hfu r))

private lemma isoRatioCoeff_cons_swap_zero_one {F W V₁ V₂ : Type*} [Field F] [Group W]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
    {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {m : ℕ} (hd_hi : m + 2 ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower (m + 2)).Equiv (ρ₂.exteriorPower (m + 2)))
    (a b : S) (g : Fin m → S) :
    isoRatioCoeff α β ψ (Fin.cons a (Fin.cons b g)) =
      isoRatioCoeff α β ψ (Fin.cons b (Fin.cons a g)) := by
  let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (Fin.succ 0)
  have hcomp : (Fin.cons a (Fin.cons b g) : Fin (m + 2) → S) =
      (Fin.cons b (Fin.cons a g) : Fin (m + 2) → S) ∘ τ := by
    ext r
    refine Fin.cases ?_ (fun r₁ ↦ ?_) r
    · simp [τ]
    · refine Fin.cases ?_ (fun k ↦ ?_) r₁
      · simp [τ]
      · have hne0 : k.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
        have hne1 : k.succ.succ ≠ Fin.succ 0 :=
          fun h ↦ Fin.succ_ne_zero k (Fin.succ_injective _ h)
        have hfix : τ k.succ.succ = k.succ.succ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
        simp only [Function.comp_apply, hfix, Fin.cons_succ]
  rw [hcomp]
  exact isoRatioCoeff_comp_equiv hS_gen hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ _ τ

private lemma isoRatioCoeff_cons_perm_tail {F W V₁ V₂ : Type*} [Field F] [Group W]
    [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
    {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {m : ℕ} (hd_hi : m + 1 ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower (m + 1)).Equiv (ρ₂.exteriorPower (m + 1)))
    (a : S) (g : Fin m → S) (σ : Equiv.Perm (Fin m)) :
    isoRatioCoeff α β ψ (Fin.cons a (g ∘ σ)) = isoRatioCoeff α β ψ (Fin.cons a g) := by
  let τ : Equiv.Perm (Fin (m + 1)) :=
    { toFun := Fin.cases 0 (fun k ↦ (σ k).succ)
      invFun := Fin.cases 0 (fun k ↦ (σ.symm k).succ)
      left_inv := fun r ↦ Fin.cases rfl (fun k ↦ by simp) r
      right_inv := fun r ↦ Fin.cases rfl (fun k ↦ by simp) r }
  have hcomp : (Fin.cons a (g ∘ σ) : Fin (m + 1) → S) = (Fin.cons a g : Fin (m + 1) → S) ∘ τ := by
    ext r; refine Fin.cases rfl (fun k ↦ rfl) r
  rw [hcomp]
  exact isoRatioCoeff_comp_equiv hS_gen hρ₁ hρ₂ hα hβ (Nat.succ_pos m) hd_hi ψ _ τ

end PrivateHelpers

/-! ### Edge ratios `z_{ij}` -/

section EdgeRatio

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- The edge weight `z_{ij} ∈ F` attached to an ordered pair of vertices `(i, j)` in the induced
associated digraph `G_I`: it equals `y_{ij} / x_{ij}` if `i → j` is an arrow, `x_{ji} / y_{ji}` if
`j → i` is an arrow (and `i → j` is not), and `0` otherwise. -/
noncomputable def edgeRatio {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) (i j : I) : F := by
  classical
  exact
    if ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj i j then
      reflCoeff hρ₂ hβ i.1 j.1 / reflCoeff hρ₁ hα i.1 j.1
    else if ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj j i then
      reflCoeff hρ₁ hα j.1 i.1 / reflCoeff hρ₂ hβ j.1 i.1
    else 0

/-- Definitional unfolding of `Papers.arxiv_2401_08215.edgeRatio`. -/
lemma edgeRatio_def {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) (i j : I) :
    edgeRatio hρ₁ hρ₂ hα hβ I i j =
      @ite _ (((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj i j)
        (Classical.propDecidable _)
        (reflCoeff hρ₂ hβ i.1 j.1 / reflCoeff hρ₁ hα i.1 j.1)
        (@ite _ (((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj j i)
          (Classical.propDecidable _)
          (reflCoeff hρ₁ hα j.1 i.1 / reflCoeff hρ₂ hβ j.1 i.1)
          0) := by rfl

/-- Along a forward arrow `i → j` in `G_I`, `edgeRatio` equals `y_{ij} / x_{ij}`. -/
theorem edgeRatio_of_adj_forward {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {I : Finset S} {i j : I}
    (hij : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj i j) :
    edgeRatio hρ₁ hρ₂ hα hβ I i j = reflCoeff hρ₂ hβ i.1 j.1 / reflCoeff hρ₁ hα i.1 j.1 := by
  rw [edgeRatio_def, ite_eq_left hij]

section IrreducibleEdgeRatio

variable [FiniteDimensional F V₁] [FiniteDimensional F V₂]
variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))

include hS_gen hd_lo hd_hi ψ in
/-- Along a backward arrow `j → i` in `G_I`, `edgeRatio` equals `x_{ji} / y_{ji}` even when the
forward arrow `i → j` is also present. -/
theorem edgeRatio_of_adj_backward {I : Finset S} {i j : I}
    (hji : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj j i) :
    edgeRatio hρ₁ hρ₂ hα hβ I i j = reflCoeff hρ₁ hα j.1 i.1 / reflCoeff hρ₂ hβ j.1 i.1 := by
  by_cases hij : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj i j
  · rw [edgeRatio_of_adj_forward hρ₁ hρ₂ hα hβ hij]
    obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    obtain ⟨f, h1, h2⟩ := exists_extending_tuple hS_gen hρ₁ hα hd_hi i.1 j.1
    have hxij : reflCoeff hρ₁ hα i.1 j.1 ≠ 0 :=
      ((assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα i.1 j.1).mp (Digraph.induce_adj.mp hij)).2
    have hxji : reflCoeff hρ₁ hα j.1 i.1 ≠ 0 :=
      ((assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα j.1 i.1).mp (Digraph.induce_adj.mp hji)).2
    have hyji : reflCoeff hρ₂ hβ j.1 i.1 ≠ 0 :=
      (reflCoeff_ne_zero_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ j.1 i.1).mp hxji
    have hboth := div_reflCoeff_eq_div_isoRatioCoeff hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ h1 h2 hxij hyji
    exact hboth.1.trans hboth.2
  · rw [edgeRatio_def, ite_eq_right hij, ite_eq_left hji]

include hS_gen hd_lo hd_hi ψ in
/-- Every undirected edge in `G_I` carries a nonzero `edgeRatio`. -/
theorem edgeRatio_ne_zero {I : Finset S} {i j : I}
    (hadj : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj i j) :
    edgeRatio hρ₁ hρ₂ hα hβ I i j ≠ 0 := by
  rcases ((SimpleGraph.fromRel_adj _ i j).mp hadj).2 with hij | hji
  · rw [edgeRatio_of_adj_forward hρ₁ hρ₂ hα hβ hij]
    have hx : reflCoeff hρ₁ hα i.1 j.1 ≠ 0 :=
      ((assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα i.1 j.1).mp (Digraph.induce_adj.mp hij)).2
    have hy : reflCoeff hρ₂ hβ i.1 j.1 ≠ 0 :=
      (reflCoeff_ne_zero_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ i.1 j.1).mp hx
    exact div_ne_zero hy hx
  · rw [edgeRatio_of_adj_backward hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hji]
    have hx : reflCoeff hρ₁ hα j.1 i.1 ≠ 0 :=
      ((assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα j.1 i.1).mp (Digraph.induce_adj.mp hji)).2
    have hy : reflCoeff hρ₂ hβ j.1 i.1 ≠ 0 :=
      (reflCoeff_ne_zero_iff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ j.1 i.1).mp hx
    exact div_ne_zero hx hy

include hS_gen hd_lo hd_hi ψ in
/-- Reversing an undirected edge in `G_I` inverts `edgeRatio`: `z_{ji} = z_{ij}⁻¹`. -/
theorem edgeRatio_symm {I : Finset S} {i j : I}
    (hadj : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj i j) :
    edgeRatio hρ₁ hρ₂ hα hβ I j i = (edgeRatio hρ₁ hρ₂ hα hβ I i j)⁻¹ := by
  rcases ((SimpleGraph.fromRel_adj _ i j).mp hadj).2 with hij | hji
  · rw [edgeRatio_of_adj_forward hρ₁ hρ₂ hα hβ hij,
      edgeRatio_of_adj_backward hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hij, inv_div]
  · rw [edgeRatio_of_adj_backward hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hji,
      edgeRatio_of_adj_forward hρ₁ hρ₂ hα hβ hji, inv_div]

include hS_gen in
private lemma edgeRatio_eq_div_isoRatioCoeff_succ {I : Finset S}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d' : ℕ} (hd'_hi : d' + 1 ≤ Module.finrank F V₁ - 1)
    (ψ' : (ρ₁.exteriorPower (d' + 1)).Equiv (ρ₂.exteriorPower (d' + 1)))
    {u v : I}
    (hadj : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj u v)
    {f : Fin d' → I} (hf : Function.Injective f)
    (hfu : ∀ k, f k ≠ u) (hfv : ∀ k, f k ≠ v) :
    edgeRatio hρ₁ hρ₂ hα hβ I u v =
      isoRatioCoeff α β ψ' (Fin.cons v.1 (Subtype.val ∘ f)) /
        isoRatioCoeff α β ψ' (Fin.cons u.1 (Subtype.val ∘ f)) := by
  have huv : u ≠ v := hadj.ne
  have h1 : LinearIndependent F ![α u.1, α v.1] →
      LinearIndependent F (α ∘ Fin.cons u.1 (Fin.cons v.1 (Subtype.val ∘ f))) :=
    fun _ ↦ linearIndependent_cons_cons_of_basis hind huv hf hfu hfv
  have h2 : ¬ LinearIndependent F ![α u.1, α v.1] →
      LinearIndependent F (α ∘ Fin.cons u.1 (Subtype.val ∘ f)) :=
    fun _ ↦ linearIndependent_cons_of_basis hind hf hfu
  rcases ((SimpleGraph.fromRel_adj _ u v).mp hadj).2 with huv_adj | hvu_adj
  · rw [edgeRatio_of_adj_forward hρ₁ hρ₂ hα hβ huv_adj]
    have hx : reflCoeff hρ₁ hα u.1 v.1 ≠ 0 :=
      ((assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα u.1 v.1).mp
        (Digraph.induce_adj.mp huv_adj)).2
    exact div_reflCoeff_eq_div_isoRatioCoeff_of_forward hS_gen hρ₁ hρ₂ hα hβ hd'_hi ψ' h1 h2 hx
  · rw [edgeRatio_of_adj_backward hS_gen hρ₁ hρ₂ hα hβ (Nat.succ_pos d') hd'_hi ψ' hvu_adj]
    have hx : reflCoeff hρ₁ hα v.1 u.1 ≠ 0 :=
      ((assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα v.1 u.1).mp
        (Digraph.induce_adj.mp hvu_adj)).2
    have hy : reflCoeff hρ₂ hβ v.1 u.1 ≠ 0 :=
      (reflCoeff_ne_zero_iff hS_gen hρ₁ hρ₂ hα hβ (Nat.succ_pos d') hd'_hi ψ' v.1 u.1).mp hx
    exact div_reflCoeff_eq_div_isoRatioCoeff_of_backward hS_gen hρ₁ hρ₂ hα hβ hd'_hi ψ' h1 h2 hy

include hS_gen hd_lo hd_hi ψ in
/-- Single-step ratio formula: along any undirected edge `(u, v)` of `G_I` and for any injective
`(d - 1)`-tuple `f` in `I \ {u, v}`, `edgeRatio u v = ζ_{v, f} / ζ_{u, f}`. -/
theorem edgeRatio_eq_div_isoRatioCoeff {I : Finset S}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    {u v : I}
    (hadj : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj u v)
    {f : Fin (d - 1) → I} (hf : Function.Injective f)
    (hfu : ∀ k, f k ≠ u) (hfv : ∀ k, f k ≠ v) :
    edgeRatio hρ₁ hρ₂ hα hβ I u v =
      isoRatioCoeff α β ψ (Fin.cons v.1 (Subtype.val ∘ f) ∘
          finCongr (by omega : d = (d - 1) + 1)) /
        isoRatioCoeff α β ψ (Fin.cons u.1 (Subtype.val ∘ f) ∘
          finCongr (by omega : d = (d - 1) + 1)) := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  simpa using edgeRatio_eq_div_isoRatioCoeff_succ hS_gen hρ₁ hρ₂ hα hβ hind hd_hi ψ hadj hf hfu hfv

end IrreducibleEdgeRatio

end EdgeRatio

/-! ### Walk weights along undirected walks in `G_I` -/

section WalkRatio

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]

/-- Product of `edgeRatio` weights along an undirected walk `p` in `G_I`. -/
noncomputable def walkRatio {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) :
    ∀ {u v : I},
      ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v → F
  | _, _, .nil => 1
  | u, _, @SimpleGraph.Walk.cons _ _ _ v _ _ q =>
      edgeRatio hρ₁ hρ₂ hα hβ I u v * walkRatio hρ₁ hρ₂ hα hβ I q

@[simp]
lemma walkRatio_nil {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) (u : I) :
    walkRatio hρ₁ hρ₂ hα hβ I
      (@SimpleGraph.Walk.nil _
        ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive u) =
      1 := by rw [walkRatio]

@[simp]
lemma walkRatio_cons {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) {u v w : I}
    (h : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj u v)
    (q : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk v w) :
    walkRatio hρ₁ hρ₂ hα hβ I (.cons h q) =
      edgeRatio hρ₁ hρ₂ hα hβ I u v * walkRatio hρ₁ hρ₂ hα hβ I q := by rw [walkRatio]

/-- `walkRatio` is multiplicative under walk concatenation (`append`). -/
theorem walkRatio_append {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) {u v w : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v)
    (q : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk v w) :
    walkRatio hρ₁ hρ₂ hα hβ I (p.append q) =
      walkRatio hρ₁ hρ₂ hα hβ I p * walkRatio hρ₁ hρ₂ hα hβ I q := by
  induction p with
  | nil => rw [SimpleGraph.Walk.nil_append, walkRatio_nil, one_mul]
  | cons hab p' ih =>
    rw [SimpleGraph.Walk.cons_append, walkRatio_cons, walkRatio_cons, ih, mul_assoc]

/-- `walkRatio` multiplies by `edgeRatio v w` when appending a single edge `v — w` via `concat`. -/
theorem walkRatio_concat {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    (I : Finset S) {u v w : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v)
    (h : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj v w) :
    walkRatio hρ₁ hρ₂ hα hβ I (p.concat h) =
      walkRatio hρ₁ hρ₂ hα hβ I p * edgeRatio hρ₁ hρ₂ hα hβ I v w := by
  rw [SimpleGraph.Walk.concat_eq_append, walkRatio_append, walkRatio_cons, walkRatio_nil, mul_one]

section IrreducibleWalkRatio

variable [FiniteDimensional F V₁] [FiniteDimensional F V₂]
variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 1 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))

include hS_gen hd_lo hd_hi ψ in
/-- Every undirected walk in `G_I` has a nonzero `walkRatio`. -/
theorem walkRatio_ne_zero {I : Finset S} {u v : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v) :
    walkRatio hρ₁ hρ₂ hα hβ I p ≠ 0 := by
  induction p with
  | nil => exact one_ne_zero
  | cons hab q ih =>
    exact mul_ne_zero (edgeRatio_ne_zero hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hab) ih

include hS_gen hd_lo hd_hi ψ in
/-- Reversing an undirected walk in `G_I` inverts its `walkRatio`. -/
theorem walkRatio_reverse {I : Finset S} {u v : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v) :
    walkRatio hρ₁ hρ₂ hα hβ I p.reverse = (walkRatio hρ₁ hρ₂ hα hβ I p)⁻¹ := by
  induction p with
  | nil => rw [SimpleGraph.Walk.reverse_nil, walkRatio_nil, inv_one]
  | cons hab q ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkRatio_append, ih, walkRatio_cons, walkRatio_cons,
      walkRatio_nil, mul_one,
      edgeRatio_symm hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hab, mul_inv_rev]

end IrreducibleWalkRatio

end WalkRatio

/-! ### Lemma 5.11: Telescoping walk ratio identity -/

section WalkRatioLemma

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
variable [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]

private lemma walkRatio_eq_div_isoRatioCoeff_aux
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
    {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {m : ℕ} (hd_hi : m + 2 ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower (m + 2)).Equiv (ρ₂.exteriorPower (m + 2)))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    {u v : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v) :
    ∀ {f : Fin (m + 1) → I}, Function.Injective f → (∀ k, f k ≠ u) → (∀ k, f k ≠ v) →
      walkRatio hρ₁ hρ₂ hα hβ I p =
        isoRatioCoeff α β ψ (Fin.cons v.1 (Subtype.val ∘ f)) /
          isoRatioCoeff α β ψ (Fin.cons u.1 (Subtype.val ∘ f)) := by
  classical
  have hd_lo : 1 ≤ m + 2 := by omega
  have hI_card : I.card = Module.finrank F V₁ := card_eq_finrank_of_basis_subset hind hspan
  induction p with
  | @nil x =>
    intro f hf hfx _
    have hli : LinearIndependent F (α ∘ Fin.cons x.1 (Subtype.val ∘ f)) :=
      linearIndependent_cons_of_basis hind hf hfx
    have hζ : isoRatioCoeff α β ψ (Fin.cons x.1 (Subtype.val ∘ f)) ≠ 0 :=
      isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hli
    rw [walkRatio_nil, div_self hζ]
  | @cons a b c hab q ih =>
    intro f hf hfa hfc
    have hab_ne : a ≠ b := hab.ne
    by_cases hb_mem : ∃ k₀ : Fin (m + 1), f k₀ = b
    · obtain ⟨k₀, hk₀⟩ := hb_mem
      let σ : Equiv.Perm (Fin (m + 1)) := Equiv.swap 0 k₀
      let f' : Fin (m + 1) → I := f ∘ σ
      have hf'_inj : Function.Injective f' := hf.comp σ.injective
      have hf'0 : f' 0 = b := by simp [f', σ, hk₀]
      let g : Fin m → I := fun k ↦ f' k.succ
      have hg_inj : Function.Injective g := hf'_inj.comp (Fin.succ_injective _)
      have hgb : ∀ k, g k ≠ b := fun k h ↦
        Fin.succ_ne_zero k (hf'_inj (h.trans hf'0.symm))
      have hga : ∀ k, g k ≠ a := fun k ↦ hfa (σ k.succ)
      have hgc : ∀ k, g k ≠ c := fun k ↦ hfc (σ k.succ)
      have hf'_eq : (Subtype.val ∘ f' : Fin (m + 1) → S) =
          Fin.cons b.1 (Subtype.val ∘ g) := by
        ext r; refine Fin.cases ?_ (fun k ↦ rfl) r
        simp [hf'0]
      have hperm_c : isoRatioCoeff α β ψ (Fin.cons c.1 (Subtype.val ∘ f)) =
          isoRatioCoeff α β ψ (Fin.cons c.1 (Fin.cons b.1 (Subtype.val ∘ g))) := by
        rw [← hf'_eq]
        exact (isoRatioCoeff_cons_perm_tail hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ c.1
          (Subtype.val ∘ f) σ).symm
      have hperm_a : isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f)) =
          isoRatioCoeff α β ψ (Fin.cons a.1 (Fin.cons b.1 (Subtype.val ∘ g))) := by
        rw [← hf'_eq]
        exact (isoRatioCoeff_cons_perm_tail hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ a.1
          (Subtype.val ∘ f) σ).symm
      by_cases hac : a = c
      · subst hac
        have hli_a : LinearIndependent F (α ∘ Fin.cons a.1 (Subtype.val ∘ f)) :=
          linearIndependent_cons_of_basis hind hf hfa
        have hζa : isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f)) ≠ 0 :=
          isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hli_a
        rw [div_self hζa, walkRatio_cons]
        let used : Finset I := insert a (Finset.univ.image f)
        have hused_lt : used.card < (Finset.univ : Finset I).card := by
          have h1 : used.card ≤ (Finset.univ.image f).card + 1 :=
            Finset.card_insert_le a (Finset.univ.image f)
          have h2 : (Finset.univ.image f).card ≤ m + 1 :=
            (Finset.card_image_le).trans (by simp)
          rw [Finset.card_univ, Fintype.card_coe, hI_card]; omega
        obtain ⟨j, -, hj_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hused_lt
        have hja : j ≠ a := fun h ↦ hj_not (h ▸ Finset.mem_insert_self a _)
        have hjb : j ≠ b := fun h ↦
          hj_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨k₀, Finset.mem_univ _,
            hk₀.trans h.symm⟩))
        have hgj : ∀ k, g k ≠ j := fun k h ↦
          hj_not (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨σ k.succ, Finset.mem_univ _, h⟩))
        let f_j : Fin (m + 1) → I := Fin.cons j g
        have hfj_inj : Function.Injective f_j := cons_injective_aux hg_inj hgj
        have hfj_a : ∀ k, f_j k ≠ a := fun k ↦ Fin.cases hja hga k
        have hfj_b : ∀ k, f_j k ≠ b := fun k ↦ Fin.cases hjb hgb k
        have hstep1 : edgeRatio hρ₁ hρ₂ hα hβ I a b =
            isoRatioCoeff α β ψ (Fin.cons b.1 (Subtype.val ∘ f_j)) /
              isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f_j)) :=
          edgeRatio_eq_div_isoRatioCoeff_succ hS_gen hρ₁ hρ₂ hα hβ hind hd_hi ψ hab hfj_inj
            hfj_a hfj_b
        have hstep2 : walkRatio hρ₁ hρ₂ hα hβ I q =
            isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f_j)) /
              isoRatioCoeff α β ψ (Fin.cons b.1 (Subtype.val ∘ f_j)) :=
          ih hfj_inj hfj_b hfj_a
        have hζa_j : isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f_j)) ≠ 0 :=
          isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
            (linearIndependent_cons_of_basis hind hfj_inj hfj_a)
        have hζb_j : isoRatioCoeff α β ψ (Fin.cons b.1 (Subtype.val ∘ f_j)) ≠ 0 :=
          isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
            (linearIndependent_cons_of_basis hind hfj_inj hfj_b)
        rw [hstep1, hstep2]
        field_simp [hζa_j, hζb_j]
      · have hbc_ne : b ≠ c := fun h ↦ hfc k₀ (hk₀.trans h)
        let f_c : Fin (m + 1) → I := Fin.cons c g
        have hfc_inj : Function.Injective f_c := cons_injective_aux hg_inj hgc
        have hfc_a : ∀ k, f_c k ≠ a := fun k ↦ Fin.cases (Ne.symm hac) hga k
        have hfc_b : ∀ k, f_c k ≠ b := fun k ↦ Fin.cases (Ne.symm hbc_ne) hgb k
        let f_a : Fin (m + 1) → I := Fin.cons a g
        have hfa_inj : Function.Injective f_a := cons_injective_aux hg_inj hga
        have hfa_b : ∀ k, f_a k ≠ b := fun k ↦ Fin.cases hab_ne hgb k
        have hfa_c : ∀ k, f_a k ≠ c := fun k ↦ Fin.cases hac hgc k
        have hfc_val : (Subtype.val ∘ f_c : Fin (m + 1) → S) =
            Fin.cons c.1 (Subtype.val ∘ g) := by
          ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
        have hfa_val : (Subtype.val ∘ f_a : Fin (m + 1) → S) =
            Fin.cons a.1 (Subtype.val ∘ g) := by
          ext r; refine Fin.cases rfl (fun _ ↦ rfl) r
        have hstep1 : edgeRatio hρ₁ hρ₂ hα hβ I a b =
            isoRatioCoeff α β ψ (Fin.cons b.1 (Fin.cons c.1 (Subtype.val ∘ g))) /
              isoRatioCoeff α β ψ (Fin.cons a.1 (Fin.cons c.1 (Subtype.val ∘ g))) := by
          rw [← hfc_val]
          exact edgeRatio_eq_div_isoRatioCoeff_succ hS_gen hρ₁ hρ₂ hα hβ hind hd_hi ψ hab
            hfc_inj hfc_a hfc_b
        have hstep2 : walkRatio hρ₁ hρ₂ hα hβ I q =
            isoRatioCoeff α β ψ (Fin.cons c.1 (Fin.cons a.1 (Subtype.val ∘ g))) /
              isoRatioCoeff α β ψ (Fin.cons b.1 (Fin.cons a.1 (Subtype.val ∘ g))) := by
          rw [← hfa_val]
          exact ih hfa_inj hfa_b hfa_c
        have hswap_ac :
            isoRatioCoeff α β ψ (Fin.cons c.1 (Fin.cons a.1 (Subtype.val ∘ g))) =
              isoRatioCoeff α β ψ (Fin.cons a.1 (Fin.cons c.1 (Subtype.val ∘ g))) :=
          isoRatioCoeff_cons_swap_zero_one hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ c.1 a.1 (Subtype.val ∘ g)
        have hswap_bc :
            isoRatioCoeff α β ψ (Fin.cons b.1 (Fin.cons c.1 (Subtype.val ∘ g))) =
              isoRatioCoeff α β ψ (Fin.cons c.1 (Fin.cons b.1 (Subtype.val ∘ g))) :=
          isoRatioCoeff_cons_swap_zero_one hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ b.1 c.1 (Subtype.val ∘ g)
        have hswap_ba :
            isoRatioCoeff α β ψ (Fin.cons b.1 (Fin.cons a.1 (Subtype.val ∘ g))) =
              isoRatioCoeff α β ψ (Fin.cons a.1 (Fin.cons b.1 (Subtype.val ∘ g))) :=
          isoRatioCoeff_cons_swap_zero_one hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ b.1 a.1 (Subtype.val ∘ g)
        have hζac : isoRatioCoeff α β ψ (Fin.cons a.1 (Fin.cons c.1 (Subtype.val ∘ g))) ≠ 0 :=
          isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
            (linearIndependent_cons_cons_of_basis hind hac hg_inj hga hgc)
        have hζab : isoRatioCoeff α β ψ (Fin.cons a.1 (Fin.cons b.1 (Subtype.val ∘ g))) ≠ 0 :=
          isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
            (linearIndependent_cons_cons_of_basis hind hab_ne hg_inj hga hgb)
        rw [walkRatio_cons, hstep1, hstep2, hswap_ac, hswap_bc, hswap_ba, hperm_c, hperm_a]
        field_simp [hζac, hζab]
    · push Not at hb_mem
      have hstep1 : edgeRatio hρ₁ hρ₂ hα hβ I a b =
          isoRatioCoeff α β ψ (Fin.cons b.1 (Subtype.val ∘ f)) /
            isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f)) :=
        edgeRatio_eq_div_isoRatioCoeff_succ hS_gen hρ₁ hρ₂ hα hβ hind hd_hi ψ hab hf hfa hb_mem
      have hstep2 : walkRatio hρ₁ hρ₂ hα hβ I q =
          isoRatioCoeff α β ψ (Fin.cons c.1 (Subtype.val ∘ f)) /
            isoRatioCoeff α β ψ (Fin.cons b.1 (Subtype.val ∘ f)) :=
        ih hf hb_mem hfc
      have hζb : isoRatioCoeff α β ψ (Fin.cons b.1 (Subtype.val ∘ f)) ≠ 0 :=
        isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
          (linearIndependent_cons_of_basis hind hf hb_mem)
      have hζa : isoRatioCoeff α β ψ (Fin.cons a.1 (Subtype.val ∘ f)) ≠ 0 :=
        isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ
          (linearIndependent_cons_of_basis hind hf hfa)
      rw [walkRatio_cons, hstep1, hstep2]
      field_simp [hζb, hζa]

/-- For `2 ≤ d ≤ Module.finrank F V₁ - 1` and a basis subset `I ⊆ S`, the `walkRatio` along any
undirected walk `p : u ↝ v` in `G_I` equals `ζ_{v, f} / ζ_{u, f}` for any injective tuple
`f : Fin (d - 1) → I` avoiding `u` and `v`. -/
theorem walkRatio_eq_div_isoRatioCoeff
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
    {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {d : ℕ} (hd_lo : 2 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    {u v : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk u v)
    {f : Fin (d - 1) → I} (hf : Function.Injective f)
    (hfu : ∀ k, f k ≠ u) (hfv : ∀ k, f k ≠ v) :
    walkRatio hρ₁ hρ₂ hα hβ I p =
      isoRatioCoeff α β ψ (Fin.cons v.1 (Subtype.val ∘ f) ∘
          finCongr (by omega : d = (d - 1) + 1)) /
        isoRatioCoeff α β ψ (Fin.cons u.1 (Subtype.val ∘ f) ∘
          finCongr (by omega : d = (d - 1) + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd_lo
  simpa using walkRatio_eq_div_isoRatioCoeff_aux hS_gen hρ₁ hρ₂ hα hβ hd_hi ψ hind hspan p
    hf hfu hfv

end WalkRatioLemma

/-! ### Path independence, vertex weights `z_i`, and linear isomorphism -/

section VertexRatio

variable {F W V₁ V₂ : Type*} [Field F] [Group W]
variable [AddCommGroup V₁] [Module F V₁] [FiniteDimensional F V₁]
variable [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₂]

/-- For `2 ≤ d ≤ Module.finrank F V₁ - 1` and a basis subset `I ⊆ S`, any two undirected walks
`p₁, p₂` in `G_I` with the same endpoints have the same `walkRatio`. -/
theorem walkRatio_eq_of_walk
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
    {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
    (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {d : ℕ} (hd_lo : 2 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
    (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)
    {i₀ i : I}
    (p₁ p₂ : ((assocDigraph ρ₁ Subtype.val α).induce
      (I : Set S)).toSimpleGraphInclusive.Walk i₀ i) :
    walkRatio hρ₁ hρ₂ hα hβ I p₁ = walkRatio hρ₁ hρ₂ hα hβ I p₂ := by
  classical
  have hI_card : I.card = Module.finrank F V₁ := card_eq_finrank_of_basis_subset hind hspan
  have herase_card : d - 1 ≤ ((Finset.univ : Finset I).erase i₀).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_coe, hI_card]
    omega
  obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq herase_card
  let eL : Fin (d - 1) ≃ L := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hL_card])).symm
  let f : Fin (d - 1) → I := fun k ↦ (eL k).1
  have hf_inj : Function.Injective f := fun _ _ h ↦ eL.injective (Subtype.ext h)
  have hf_ne : ∀ k, f k ≠ i₀ := fun k ↦ (Finset.mem_erase.mp (hL_sub (eL k).2)).1
  have hloop := walkRatio_eq_div_isoRatioCoeff hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hind hspan
    (p₁.append p₂.reverse) hf_inj hf_ne hf_ne
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd_lo
  have hli : LinearIndependent F (α ∘ Fin.cons i₀.1 (Subtype.val ∘ f)) :=
    linearIndependent_cons_of_basis hind hf_inj hf_ne
  have hζ : isoRatioCoeff α β ψ (Fin.cons i₀.1 (Subtype.val ∘ f)) ≠ 0 :=
    isoRatioCoeff_ne_zero_of_linearIndependent hS_gen hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hli
  have hloop1 : walkRatio hρ₁ hρ₂ hα hβ I (p₁.append p₂.reverse) = 1 := by
    simpa [div_self hζ] using hloop
  rw [walkRatio_append, walkRatio_reverse hS_gen hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ] at hloop1
  have hp₂_ne : walkRatio hρ₁ hρ₂ hα hβ I p₂ ≠ 0 :=
    walkRatio_ne_zero hS_gen hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ p₂
  exact eq_of_mul_inv_eq_one hloop1

omit [FiniteDimensional F V₁] [FiniteDimensional F V₂] in
/-- The vertex scaling weight `z_i ∈ F` relative to a base vertex `i₀ ∈ I` in a weakly connected
induced digraph `G_I`, defined as the `walkRatio` along a chosen undirected walk from `i₀` to
`i`. -/
noncomputable def vertexRatio {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {I : Finset S}
    (hI_conn : IsWeaklyConnected
      ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)))
    (i₀ i : I) : F :=
  walkRatio hρ₁ hρ₂ hα hβ I (hI_conn.preconnected i₀ i).some

omit [FiniteDimensional F V₁] [FiniteDimensional F V₂] in
/-- Definitional unfolding of `Papers.arxiv_2401_08215.vertexRatio`. -/
lemma vertexRatio_def {S : Finset W} {ρ₁ : Representation F W V₁}
    {ρ₂ : Representation F W V₂} (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
    {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
    {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
    {I : Finset S}
    (hI_conn : IsWeaklyConnected
      ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)))
    (i₀ i : I) :
    vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i =
      walkRatio hρ₁ hρ₂ hα hβ I (hI_conn.preconnected i₀ i).some := by rfl

section VertexRatioProps

variable {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
variable {ρ₁ : Representation F W V₁} [ρ₁.IsIrreducible]
variable {ρ₂ : Representation F W V₂} [ρ₂.IsIrreducible]
variable (hρ₁ : IsReflectionRep S ρ₁) (hρ₂ : IsReflectionRep S ρ₂)
variable {α : S → V₁} (hα : ∀ i : S, IsReflectionVector (ρ₁ i.1) (α i))
variable {β : S → V₂} (hβ : ∀ i : S, IsReflectionVector (ρ₂ i.1) (β i))
variable {d : ℕ} (hd_lo : 2 ≤ d) (hd_hi : d ≤ Module.finrank F V₁ - 1)
variable (ψ : (ρ₁.exteriorPower d).Equiv (ρ₂.exteriorPower d))
variable {I : Finset S}
variable (hI_conn : IsWeaklyConnected
  ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)))
variable (hind : LinearIndependent F fun i : I ↦ α i.1)
variable (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤)

include hS_gen hd_lo hd_hi ψ hind hspan in
/-- `vertexRatio` coincides with `walkRatio` along any undirected walk from `i₀` to `i`. -/
theorem vertexRatio_eq_walkRatio {i₀ i : I}
    (p : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Walk i₀ i) :
    vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i = walkRatio hρ₁ hρ₂ hα hβ I p :=
  walkRatio_eq_of_walk hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hind hspan _ p

include hS_gen hd_lo hd_hi ψ hind hspan in
/-- At the base vertex `i₀`, `vertexRatio` equals `1`. -/
theorem vertexRatio_self (i₀ : I) :
    vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i₀ = 1 :=
  (vertexRatio_eq_walkRatio hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan .nil).trans
    (walkRatio_nil hρ₁ hρ₂ hα hβ I i₀)

include hS_gen hd_lo hd_hi ψ in
/-- Every vertex weight `vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i` is nonzero. -/
theorem vertexRatio_ne_zero (i₀ i : I) :
    vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i ≠ 0 :=
  walkRatio_ne_zero hS_gen hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ _

include hS_gen hd_lo hd_hi ψ hind hspan in
/-- One-step recurrence along an undirected edge `(i, h)` of `G_I`:
`z_h = z_i * z_{i, h}`. -/
theorem vertexRatio_adj (i₀ : I) {i h : I}
    (hadj : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj i h) :
    vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ h =
      vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i * edgeRatio hρ₁ hρ₂ hα hβ I i h := by
  obtain ⟨p⟩ := hI_conn.preconnected i₀ i
  rw [vertexRatio_eq_walkRatio hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan p,
    vertexRatio_eq_walkRatio hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan (p.concat hadj),
    walkRatio_concat]

include hS_gen hd_lo hd_hi ψ hind hspan in
/-- Equation `\eqref{eq-W-map-1}`: for all `i, h ∈ I`, `x_{ih} z_h = z_i y_{ih}`. -/
theorem reflCoeff_mul_vertexRatio_eq (i₀ i h : I) :
    reflCoeff hρ₁ hα i.1 h.1 * vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ h =
      vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i * reflCoeff hρ₂ hβ i.1 h.1 := by
  by_cases hih : i = h
  · subst hih
    have hS_ne : S.Nonempty :=
      nonempty_of_isIrreducible_of_two_le_finrank (ρ := ρ₁) hS_gen (by omega)
    have hn_eq : Module.finrank F V₁ = Module.finrank F V₂ := by
      have hcard₁ := card_eq_finrank_of_basis_subset hind hspan
      have ⟨hind₂, hspan₂⟩ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hind hspan
      rw [← hcard₁, card_eq_finrank_of_basis_subset hind₂ hspan₂]
    have heig := (prop_num hS_ne hρ₁ hρ₂ (by omega) hd_hi (by omega) (by omega) ψ).2.2 i.1
    have h1 : 1 + reflCoeff hρ₁ hα i.1 i.1 = (hρ₁ i.1.1 i.1.2).eigenvalue := by
      rw [reflCoeff_def]; exact (hρ₁ i.1.1 i.1.2).dual_self (hα i.1)
    have h2 : 1 + reflCoeff hρ₂ hβ i.1 i.1 = (hρ₂ i.1.1 i.1.2).eigenvalue := by
      rw [reflCoeff_def]; exact (hρ₂ i.1.1 i.1.2).dual_self (hβ i.1)
    have hcoeff : reflCoeff hρ₁ hα i.1 i.1 = reflCoeff hρ₂ hβ i.1 i.1 :=
      add_left_cancel (h1.trans (heig.trans h2.symm))
    rw [hcoeff, mul_comm]
  · by_cases hx : reflCoeff hρ₁ hα i.1 h.1 = 0
    · have hy : reflCoeff hρ₂ hβ i.1 h.1 = 0 :=
        (reflCoeff_eq_zero_iff hS_gen hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ i.1 h.1).mp hx
      rw [hx, hy, zero_mul, mul_zero]
    · have hdir : ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).Adj i h := by
        rw [Digraph.induce_adj, assocDigraph_adj_iff_reflCoeff_ne_zero hρ₁ hα]
        exact ⟨fun heq ↦ hih (Subtype.ext heq), hx⟩
      have hundir :
          ((assocDigraph ρ₁ Subtype.val α).induce (I : Set S)).toSimpleGraphInclusive.Adj i h :=
        (SimpleGraph.fromRel_adj _ i h).mpr ⟨hih, Or.inl hdir⟩
      rw [vertexRatio_adj hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀ hundir,
        edgeRatio_of_adj_forward hρ₁ hρ₂ hα hβ hdir]
      field_simp [hx]

/-- The candidate linear isomorphism `f : V₁ ≃ₗ[F] V₂` mapping `α_i ↦ z_i • β_i` for all
`i ∈ I`. -/
noncomputable def reconstructedLinearEquiv (i₀ : I) : V₁ ≃ₗ[F] V₂ :=
  let b₁ : Module.Basis I F V₁ := basisOfWeaklyConnectedSubset hind hspan
  let h₂ := basis_right_of_basis_left hρ₁ hρ₂ hα hβ (by omega) hd_hi ψ hind hspan
  let b₂ : Module.Basis I F V₂ := basisOfWeaklyConnectedSubset h₂.1 h₂.2
  let z : I → Fˣ := fun i ↦
    Units.mk0 (vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i)
      (vertexRatio_ne_zero hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn i₀ i)
  b₁.equiv (b₂.unitsSMul z) (Equiv.refl I)

/-- Action of `reconstructedLinearEquiv` on the basis `basisOfWeaklyConnectedSubset hind hspan`. -/
theorem reconstructedLinearEquiv_apply_basis (i₀ i : I) :
    reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀
        (basisOfWeaklyConnectedSubset hind hspan i) =
      vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i • β i.1 := by
  dsimp only [reconstructedLinearEquiv]
  rw [Module.Basis.equiv_apply, Equiv.refl_apply, Module.Basis.unitsSMul_apply,
    basisOfWeaklyConnectedSubset_apply, Units.smul_def, Units.val_mk0]

/-- Action of `reconstructedLinearEquiv` on each reflection vector `α i` (`i ∈ I`). -/
@[simp]
theorem reconstructedLinearEquiv_apply_alpha (i₀ i : I) :
    reconstructedLinearEquiv hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan i₀ (α i.1) =
      vertexRatio hρ₁ hρ₂ hα hβ hI_conn i₀ i • β i.1 := by
  rw [← basisOfWeaklyConnectedSubset_apply hind hspan i]
  exact reconstructedLinearEquiv_apply_basis hS_gen hρ₁ hρ₂ hα hβ hd_lo hd_hi ψ hI_conn hind hspan
    i₀ i

end VertexRatioProps

end VertexRatio

end Papers.arxiv_2401_08215

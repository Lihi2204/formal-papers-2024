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

public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Papers.arxiv_2401_08215.ExteriorPowers
public import Papers.arxiv_2401_08215.Preliminaries

import PaperLib.RepresentationTheory.Tensor.Semisimple
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.ExteriorPower.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Span.Basic
import TauCeti.RepresentationTheory.Irreducible

/-!
# Irreducibility and Pairwise Non-Isomorphism of Exterior Powers

This module formalizes Lemma 3.5, Section 4 (the proof of Theorem 1.2), and Theorem 1.2 (which
strictly generalizes Theorem 1.1) of Hongsheng Hu, "On exterior powers of reflection
representations, II" (`arXiv:2401.08215`):

1. **Semisimplicity of exterior powers**: over a field of characteristic zero, every exterior
   power `⋀[F]^d V` of a finite-dimensional irreducible group representation `(V, ρ)` is
   semisimple (`Papers.arxiv_2401_08215.isSemisimpleRep_exteriorPower_of_isIrreducible`).
2. **Weakly connected reflection-vector bases** (characteristic-free): for any finite-dimensional
   irreducible reflection representation of `(W, S)` with `S` nonempty and generating `W`, there
   exists a subset `I ⊆ S` whose induced associated digraph is weakly connected and whose
   reflection vectors form a basis of `V`
   (`Papers.arxiv_2401_08215.exists_weaklyConnected_basis_subset`,
   `Papers.arxiv_2401_08215.basisOfWeaklyConnectedSubset`). Consequently, the reflection vectors
   span `V` and `Module.finrank F V ≤ S.card`
   (`Papers.arxiv_2401_08215.span_reflectionVectors_eq_top`,
   `Papers.arxiv_2401_08215.finrank_le_card_generators`).
3. **Endomorphism eigenvalue coefficients and move invariance** (characteristic-free): an
   equivariant endomorphism `φ` of `⋀[F]^d V` preserves each one-dimensional intersection of `d`
   negative eigenspaces, hence acts on the corresponding pure exterior product by a unique
   order-independent scalar `Papers.arxiv_2401_08215.endEigenCoeff`; this scalar is invariant
   under moves in the induced associated digraph
   (`Papers.arxiv_2401_08215.endEigenCoeff_eq_of_isMove`) and therefore constant across all
   `d`-element subsets of a weakly connected index set
   (`Papers.arxiv_2401_08215.endEigenCoeff_eq_of_isWeaklyConnected`).
4. **Scalar endomorphisms and main theorem**: every equivariant endomorphism of `⋀[F]^d V` is a
   scalar multiple of the identity (`Papers.arxiv_2401_08215.exists_intertwiningMap_eq_smul_id`,
   `Papers.arxiv_2401_08215.finrank_intertwiningMap_self_eq_one`, in arbitrary characteristic). In
   characteristic zero, combining this with semisimplicity and pairwise non-isomorphism shows that
   `{⋀[F]^d V | 0 ≤ d ≤ Module.finrank F V}` are irreducible and pairwise non-isomorphic
   (`Papers.arxiv_2401_08215.isIrreducible_exteriorPower`,
   `Papers.arxiv_2401_08215.mainTheorem1`).

## Main declarations

- `Papers.arxiv_2401_08215.isSemisimpleRep_exteriorPower_of_isIrreducible`
- `Papers.arxiv_2401_08215.exists_weaklyConnected_basis_subset`,
  `Papers.arxiv_2401_08215.basisOfWeaklyConnectedSubset`,
  `Papers.arxiv_2401_08215.basisOfWeaklyConnectedSubset_apply`,
  `Papers.arxiv_2401_08215.card_eq_finrank_of_basis_subset`
- `Papers.arxiv_2401_08215.span_reflectionVectors_eq_top`,
  `Papers.arxiv_2401_08215.finrank_le_card_generators`
- `Papers.arxiv_2401_08215.existsUnique_apply_ιMulti_eq_smul`,
  `Papers.arxiv_2401_08215.endEigenCoeff`,
  `Papers.arxiv_2401_08215.apply_ιMulti_eq_endEigenCoeff_smul`,
  `Papers.arxiv_2401_08215.endEigenCoeff_eq_of_apply_ιMulti`,
  `Papers.arxiv_2401_08215.endEigenCoeff_eq_of_isMove`,
  `Papers.arxiv_2401_08215.endEigenCoeff_eq_of_isWeaklyConnected`
- `Papers.arxiv_2401_08215.exists_intertwiningMap_eq_smul_id`,
  `Papers.arxiv_2401_08215.finrank_intertwiningMap_self_eq_one`
- `Papers.arxiv_2401_08215.isIrreducible_exteriorPower`,
  `Papers.arxiv_2401_08215.mainTheorem1`

## Source correspondence

- `ext-powers-II.tex`:
  - `\label{lem-ss}`: `Papers.arxiv_2401_08215.isSemisimpleRep_exteriorPower_of_isIrreducible`.
  - `\label{lem-GI}`: `Papers.arxiv_2401_08215.exists_weaklyConnected_basis_subset`,
    `Papers.arxiv_2401_08215.basisOfWeaklyConnectedSubset`.
  - `\label{cor-span-refl}`: `Papers.arxiv_2401_08215.span_reflectionVectors_eq_top`,
    `Papers.arxiv_2401_08215.finrank_le_card_generators`.
  - Section `\label{sec-main1}` (move invariance of `γ_J` and `\eqref{eq-main1}`):
    `Papers.arxiv_2401_08215.endEigenCoeff`,
    `Papers.arxiv_2401_08215.endEigenCoeff_eq_of_isMove`,
    `Papers.arxiv_2401_08215.endEigenCoeff_eq_of_isWeaklyConnected`,
    `Papers.arxiv_2401_08215.exists_intertwiningMap_eq_smul_id`,
    `Papers.arxiv_2401_08215.finrank_intertwiningMap_self_eq_one`.
  - `\label{thm-main1}`: `Papers.arxiv_2401_08215.isIrreducible_exteriorPower`,
    `Papers.arxiv_2401_08215.mainTheorem1`.
  - `\label{thm-pre}`: strictly generalized by `Papers.arxiv_2401_08215.mainTheorem1` (which
    removes the symmetry condition `\eqref{eq-cond-remove}`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_08215

/-! ### Semisimplicity of exterior powers in characteristic zero -/

section Semisimple

variable {F W V : Type*} [Field F] [CharZero F] [Group W]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every exterior power of a finite-dimensional irreducible group representation over a field of
characteristic zero is semisimple. -/
theorem isSemisimpleRep_exteriorPower_of_isIrreducible
    (ρ : Representation F W V) [hρ : ρ.IsIrreducible] (d : ℕ) :
    (ρ.exteriorPower d).IsSemisimpleRepresentation :=
  hρ.isSemisimpleRepresentation_exteriorPower d

end Semisimple

/-! ### Weakly connected reflection-vector bases -/

section WeaklyConnectedBasis

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V]

/-- A finite-dimensional subspace preserved by every element of a generating set `S` of a group `W`
is a `W`-subrepresentation of `ρ`. -/
private lemma exists_subrepresentation_of_forall_mem_generators [FiniteDimensional F V]
    {S : Finset W} (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} (U : Submodule F V)
    (hU : ∀ s ∈ S, ∀ v ∈ U, ρ s v ∈ U) :
    ∃ T : Subrepresentation ρ, T.toSubmodule = U := by
  let H : Subgroup W :=
    { carrier := {w : W | ∀ v ∈ U, ρ w v ∈ U}
      one_mem' := fun v hv ↦ by simpa using hv
      mul_mem' := fun ha hb v hv ↦ by
        rw [map_mul, mul_apply_eq_comp]
        exact ha _ (hb v hv)
      inv_mem' := fun {w} hw ↦ by
        have hle : U.map (ρ w) ≤ U := by
          rintro _ ⟨v, hv, rfl⟩
          exact hw v hv
        let e : V ≃ₗ[F] V := LinearEquiv.ofBijective (ρ w) (ρ.apply_bijective w)
        have hdim : Module.finrank F (U.map (ρ w)) = Module.finrank F U :=
          e.finrank_map_eq U
        have heq : U.map (ρ w) = U := Submodule.eq_of_le_of_finrank_eq hle hdim
        intro v hv
        rw [← heq] at hv
        obtain ⟨u, hu, rfl⟩ := hv
        have hinv : ρ w⁻¹ (ρ w u) = u := by
          rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
        rwa [hinv] }
  have htop : H = ⊤ := by
    rw [eq_top_iff, ← hS_gen, Subgroup.closure_le]
    intro s hs
    exact hU s hs
  refine ⟨⟨U, fun w v hv ↦ ?_⟩, rfl⟩
  have hw : w ∈ H := by rw [htop]; trivial
  exact hw v hv

private lemma isWeaklyConnected_insert_of_adj {ι : Type*} [DecidableEq ι] {G : Digraph ι}
    {J : Finset ι} (hJ_conn : IsWeaklyConnected (G.induce (J : Set ι)))
    {j i₀ : ι} (hj : j ∈ J) (hj_ne : j ≠ i₀) (hadj : G.Adj j i₀) :
    IsWeaklyConnected (G.induce ((insert i₀ J : Finset ι) : Set ι)) := by
  let J' : Finset ι := insert i₀ J
  have : Nonempty (J' : Set ι) := ⟨⟨i₀, Finset.mem_coe.mpr (Finset.mem_insert_self i₀ J)⟩⟩
  let f : (G.induce (J : Set ι)).toSimpleGraphInclusive →g
      (G.induce (J' : Set ι)).toSimpleGraphInclusive :=
    { toFun := fun x ↦
        ⟨x.1, Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp x.2))⟩
      map_rel' := fun {a b} hab ↦ by
        have hab' := (SimpleGraph.fromRel_adj (G.induce (J : Set ι)).Adj a b).mp hab
        refine (SimpleGraph.fromRel_adj (G.induce (J' : Set ι)).Adj _ _).mpr
          ⟨fun h ↦ hab'.1 (Subtype.ext (Subtype.mk.inj h)), ?_⟩
        rcases hab'.2 with h1 | h2
        · have h1' : G.Adj a.1 b.1 := Digraph.induce_adj.mp h1
          exact Or.inl (Digraph.induce_adj.mpr h1')
        · have h2' : G.Adj b.1 a.1 := Digraph.induce_adj.mp h2
          exact Or.inr (Digraph.induce_adj.mpr h2') }
  let j' : (J' : Set ι) := ⟨j, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)⟩
  let i₀' : (J' : Set ι) := ⟨i₀, Finset.mem_coe.mpr (Finset.mem_insert_self i₀ J)⟩
  have hadj' : (G.induce (J' : Set ι)).toSimpleGraphInclusive.Adj j' i₀' :=
    (SimpleGraph.fromRel_adj _ j' i₀').mpr
      ⟨fun h ↦ hj_ne (congrArg Subtype.val h), Or.inl (Digraph.induce_adj.mpr hadj)⟩
  have hreach : ∀ x : (J' : Set ι),
      (G.induce (J' : Set ι)).toSimpleGraphInclusive.Reachable x j' := by
    intro x
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp x.2) with hx_eq | hx_J
    · have hx' : x = i₀' := Subtype.ext hx_eq
      rw [hx']
      exact hadj'.symm.reachable
    · exact (hJ_conn.preconnected ⟨x.1, Finset.mem_coe.mpr hx_J⟩
        ⟨j, Finset.mem_coe.mpr hj⟩).map f
  exact ⟨fun x y ↦ (hreach x).trans (hreach y).symm⟩

private lemma linearIndependent_insert_of_notMem_span {ι : Type*} [DecidableEq ι]
    {J : Finset ι} {α : ι → V} (hJ_ind : LinearIndependent F fun i : J ↦ α i.1)
    {i₀ : ι} (hi₀_not_J : i₀ ∉ J)
    (hαi₀_not : α i₀ ∉ Submodule.span F (Set.range fun i : J ↦ α i.1)) :
    LinearIndependent F fun i : (insert i₀ J : Finset ι) ↦ α i.1 := by
  let VJ : Submodule F V := Submodule.span F (Set.range fun i : J ↦ α i.1)
  let J' : Finset ι := insert i₀ J
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let i₀' : J' := ⟨i₀, Finset.mem_insert_self i₀ J⟩
  have hsplit := Finset.add_sum_erase Finset.univ (fun i : J' ↦ g i • α i.1)
    (Finset.mem_univ i₀')
  rw [hg] at hsplit
  have hsmul_eq : g i₀' • α i₀ = - ∑ i ∈ Finset.univ.erase i₀', g i • α i.1 :=
    eq_neg_of_add_eq_zero_left hsplit
  have hrest_mem : ∑ i ∈ Finset.univ.erase i₀', g i • α i.1 ∈ VJ := by
    refine VJ.sum_mem fun i hi ↦ VJ.smul_mem (g i) ?_
    have hne : i.1 ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hi).1 (Subtype.ext h)
    have hiJ : i.1 ∈ J := (Finset.mem_insert.mp i.2).resolve_left hne
    exact Submodule.subset_span ⟨⟨i.1, hiJ⟩, rfl⟩
  have hsmul_mem : g i₀' • α i₀ ∈ VJ := by
    rw [hsmul_eq]
    exact VJ.neg_mem hrest_mem
  have hgi₀ : g i₀' = 0 := by
    by_contra hne
    have hmem : α i₀ ∈ VJ := by
      have := VJ.smul_mem (g i₀')⁻¹ hsmul_mem
      rwa [smul_smul, inv_mul_cancel₀ hne, one_smul] at this
    exact hαi₀_not hmem
  have hsum_erase : ∑ i ∈ Finset.univ.erase i₀', g i • α i.1 = 0 := by
    simpa [hgi₀] using hsplit
  let gJ : J → F := fun i ↦ g ⟨i.1, Finset.mem_insert_of_mem i.2⟩
  have hsum_J : ∑ i : J, gJ i • α i.1 = 0 := by
    rw [← hsum_erase]
    refine Finset.sum_nbij (fun i : J ↦ (⟨i.1, Finset.mem_insert_of_mem i.2⟩ : J'))
      (fun i _ ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ hi₀_not_J ((Subtype.mk.inj h) ▸ i.2), Finset.mem_univ _⟩)
      (fun a _ b _ h ↦ Subtype.ext (Subtype.mk.inj h))
      (fun x hx ↦ ?_)
      (fun _ _ ↦ rfl)
    have hne : x.1 ≠ i₀ := fun h ↦ (Finset.mem_erase.mp hx).1 (Subtype.ext h)
    have hxJ : x.1 ∈ J := (Finset.mem_insert.mp x.2).resolve_left hne
    exact ⟨⟨x.1, hxJ⟩, Finset.mem_univ _, Subtype.ext rfl⟩
  have hgJ_zero : ∀ i : J, gJ i = 0 := Fintype.linearIndependent_iff.mp hJ_ind gJ hsum_J
  intro i
  rcases Finset.mem_insert.mp i.2 with hi_eq | hiJ
  · exact (show i = i₀' from Subtype.ext hi_eq) ▸ hgi₀
  · exact hgJ_zero ⟨i.1, hiJ⟩

private lemma exists_weaklyConnected_linearIndependent_subset [FiniteDimensional F V]
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [hρ_irr : ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i)) :
    ∀ k : ℕ, 1 ≤ k → k ≤ Module.finrank F V →
      ∃ J : Finset S, J.card = k ∧
        IsWeaklyConnected ((assocDigraph ρ Subtype.val α).induce (J : Set S)) ∧
        LinearIndependent F (fun i : J ↦ α i.1) := by
  classical
  intro k
  induction k with
  | zero =>
    intro h1 _
    omega
  | succ k ih =>
    intro _ hk_le
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · obtain ⟨s₀, hs₀⟩ := hS_ne
      let i₀ : S := ⟨s₀, hs₀⟩
      refine ⟨{i₀}, Finset.card_singleton i₀, ?_, ?_⟩
      · have : Nonempty (({i₀} : Finset S) : Set S) := ⟨⟨i₀, by simp⟩⟩
        refine ⟨fun a b ↦ ?_⟩
        have hab : a = b := Subtype.ext (by
          have ha : a.1 = i₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp a.2)
          have hb : b.1 = i₀ := Finset.mem_singleton.mp (Finset.mem_coe.mp b.2)
          rw [ha, hb])
        subst hab
        exact SimpleGraph.Reachable.refl a
      · rw [Fintype.linearIndependent_iff]
        intro g hg i
        let i₀' : ({i₀} : Finset S) := ⟨i₀, Finset.mem_singleton_self i₀⟩
        have hi : i = i₀' := Subtype.ext (Finset.mem_singleton.mp i.2)
        subst hi
        rw [Finset.sum_eq_single i₀'] at hg
        · exact (smul_eq_zero.mp hg).resolve_right (hα i₀).1
        · intro j _ hj
          exact absurd (Subtype.ext (Finset.mem_singleton.mp j.2)) hj
        · intro h
          exact absurd (Finset.mem_univ i₀') h
    · obtain ⟨J, hJ_card, hJ_conn, hJ_ind⟩ := ih hk_pos (by omega)
      let VJ : Submodule F V := Submodule.span F (Set.range fun i : J ↦ α i.1)
      have hVJ_ne_bot : VJ ≠ ⊥ := by
        obtain ⟨j₁, hj₁⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
        intro hbot
        have hmem : α j₁ ∈ VJ := Submodule.subset_span ⟨⟨j₁, hj₁⟩, rfl⟩
        rw [hbot, Submodule.mem_bot] at hmem
        exact (hα j₁).1 hmem
      have hVJ_ne_top : VJ ≠ ⊤ := by
        intro htop
        have hdim : Module.finrank F VJ = k := by
          rw [finrank_span_eq_card hJ_ind, Fintype.card_coe, hJ_card]
        rw [htop, finrank_top] at hdim
        omega
      have hex : ∃ j ∈ J, ∃ i₀ : S, ρ i₀.1 (α j) ∉ VJ := by
        by_contra hall
        push Not at hall
        have hpres : ∀ s ∈ S, ∀ v ∈ VJ, ρ s v ∈ VJ := by
          intro s hs v hv
          induction hv using Submodule.span_induction with
          | mem x hx =>
            rcases hx with ⟨⟨j, hj⟩, rfl⟩
            exact hall j hj ⟨s, hs⟩
          | zero => rw [map_zero]; exact VJ.zero_mem
          | add x y _ _ hx hy => rw [map_add]; exact VJ.add_mem hx hy
          | smul c x _ hx => rw [map_smul]; exact VJ.smul_mem c hx
        obtain ⟨T, hT⟩ := exists_subrepresentation_of_forall_mem_generators hS_gen VJ hpres
        rcases eq_bot_or_eq_top T with hbot | htop
        · exact hVJ_ne_bot (by rw [← hT, hbot, Subrepresentation.toSubmodule_bot])
        · exact hVJ_ne_top (by rw [← hT, htop, Subrepresentation.toSubmodule_top])
      obtain ⟨j, hj, i₀, hnot⟩ := hex
      have hs₀ : IsGeneralizedReflection (ρ i₀.1) := hρ i₀.1 i₀.2
      have hact := hs₀.apply_eq_add_dual_smul (hα i₀) (α j)
      have hαj_mem : α j ∈ VJ := Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
      have hdual_ne : hs₀.dual (hα i₀) (α j) ≠ 0 := fun h0 ↦
        hnot (by rw [hact, h0, zero_smul, add_zero]; exact hαj_mem)
      have hαi₀_not : α i₀ ∉ VJ := fun hmem ↦
        hnot (hact.symm ▸ VJ.add_mem hαj_mem (VJ.smul_mem _ hmem))
      have hi₀_not_J : i₀ ∉ J := fun hmem ↦
        hαi₀_not (Submodule.subset_span ⟨⟨i₀, hmem⟩, rfl⟩)
      have hj_ne_i₀ : j ≠ i₀ := fun h ↦ hi₀_not_J (h ▸ hj)
      have hadj : (assocDigraph ρ Subtype.val α).Adj j i₀ :=
        ⟨hj_ne_i₀, fun h ↦ hdual_ne ((hs₀.dual_apply_eq_zero_iff (hα i₀) (α j)).mpr h)⟩
      exact ⟨insert i₀ J, by rw [Finset.card_insert_of_notMem hi₀_not_J, hJ_card],
        isWeaklyConnected_insert_of_adj hJ_conn hj hj_ne_i₀ hadj,
        linearIndependent_insert_of_notMem_span hJ_ind hi₀_not_J hαi₀_not⟩

/-- For any finite-dimensional irreducible reflection representation of `(W, S)` with `S` nonempty
and generating `W`, there exists a subset `I ⊆ S` such that the induced associated digraph on `I`
is weakly connected and the reflection vectors indexed by `I` form a basis of `V`. -/
theorem exists_weaklyConnected_basis_subset [FiniteDimensional F V]
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [hρ_irr : ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i)) :
    ∃ I : Finset S,
      IsWeaklyConnected ((assocDigraph ρ Subtype.val α).induce (I : Set S)) ∧
        LinearIndependent F (fun i : I ↦ α i.1) ∧
        Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤ := by
  have hpos : 1 ≤ Module.finrank F V := hρ_irr.finrank_pos
  obtain ⟨I, hI_card, hI_conn, hI_ind⟩ :=
    exists_weaklyConnected_linearIndependent_subset hS_ne hS_gen hρ hα
      (Module.finrank F V) hpos le_rfl
  refine ⟨I, hI_conn, hI_ind, ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card hI_ind, Fintype.card_coe, hI_card]

/-- Package a linearly independent spanning subset `{α i | i ∈ I}` of reflection vectors as a basis
of `V` indexed by `I`. -/
noncomputable def basisOfWeaklyConnectedSubset {ι : Type*} {I : Finset ι} {α : ι → V}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) :
    Module.Basis I F V :=
  Module.Basis.mk hind hspan.ge

@[simp]
lemma basisOfWeaklyConnectedSubset_apply {ι : Type*} {I : Finset ι} {α : ι → V}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) (i : I) :
    basisOfWeaklyConnectedSubset hind hspan i = α i.1 :=
  Module.Basis.mk_apply hind hspan.ge i

/-- A finite subset indexing a basis of `V` has cardinality equal to `Module.finrank F V`. -/
theorem card_eq_finrank_of_basis_subset {ι : Type*} {I : Finset ι} {α : ι → V}
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    (hspan : Submodule.span F (Set.range fun i : I ↦ α i.1) = ⊤) :
    I.card = Module.finrank F V := by
  rw [← Fintype.card_coe, ← Module.finrank_eq_card_basis (basisOfWeaklyConnectedSubset hind hspan)]

/-- The reflection vectors of a finite-dimensional irreducible reflection representation span the
representation space `V`. -/
theorem span_reflectionVectors_eq_top [FiniteDimensional F V]
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i)) :
    Submodule.span F (Set.range α) = ⊤ := by
  obtain ⟨I, -, -, hspan⟩ := exists_weaklyConnected_basis_subset hS_ne hS_gen hρ hα
  rw [eq_top_iff, ← hspan]
  refine Submodule.span_mono ?_
  rintro _ ⟨i, rfl⟩
  exact ⟨i.1, rfl⟩

/-- The dimension of a finite-dimensional irreducible reflection representation of `(W, S)` is at
most the cardinality of the generating set `S`. -/
theorem finrank_le_card_generators [FiniteDimensional F V]
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ) :
    Module.finrank F V ≤ S.card := by
  obtain ⟨α, hα⟩ := hρ.exists_reflectionVectors
  obtain ⟨I, -, hind, hspan⟩ := exists_weaklyConnected_basis_subset hS_ne hS_gen hρ hα
  rw [← card_eq_finrank_of_basis_subset hind hspan, ← Fintype.card_coe S]
  exact Finset.card_le_univ I

end WeaklyConnectedBasis

/-! ### Endomorphism eigenvalue coefficients and move invariance -/

section EndomorphismEigenvalues

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V]

private lemma ιMulti_add_smul_const {d : ℕ} (v : Fin d → V) (c : Fin d → F) (w : V) :
    exteriorPower.ιMulti F d (fun r ↦ v r + c r • w) =
      exteriorPower.ιMulti F d v +
        ∑ r : Fin d, c r • exteriorPower.ιMulti F d (Function.update v r w) := by
  have hadd : (fun r : Fin d ↦ v r + c r • w) = v + fun r ↦ c r • w := rfl
  rw [hadd, AlternatingMap.map_add_univ]
  let T : Finset (Finset (Fin d)) :=
    insert Finset.univ (Finset.univ.image fun r : Fin d ↦ Finset.univ.erase r)
  have hzero : ∀ s : Finset (Fin d), s ∈ Finset.univ → s ∉ T →
      exteriorPower.ιMulti F d (s.piecewise v fun r ↦ c r • w) = 0 := by
    intro s _ hsT
    have hne_univ : s ≠ Finset.univ := fun h ↦ hsT (h ▸ Finset.mem_insert_self _ _)
    have hne_erase : ∀ r : Fin d, s ≠ Finset.univ.erase r := fun r h ↦
      hsT (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, h.symm⟩))
    have hc_ne_zero : sᶜ.card ≠ 0 := by
      intro h0
      apply hne_univ
      have hce : sᶜ = ∅ := Finset.card_eq_zero.mp h0
      ext x
      have : x ∉ sᶜ := hce ▸ Finset.notMem_empty x
      simpa using this
    have hc_ne_one : sᶜ.card ≠ 1 := by
      intro h1
      obtain ⟨r, hr⟩ := Finset.card_eq_one.mp h1
      apply hne_erase r
      ext x
      have hx : x ∈ sᶜ ↔ x = r := by rw [hr, Finset.mem_singleton]
      simp only [Finset.mem_compl] at hx
      simp [Finset.mem_erase, ← hx]
    have hlt : 1 < sᶜ.card := by omega
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hlt
    rw [Finset.mem_compl] at hi hj
    let u : Fin d → V := s.piecewise v fun r ↦ c r • w
    have hu : u = Function.update (Function.update u i (c i • w)) j (c j • w) := by
      ext k
      by_cases hkj : k = j
      · subst hkj; simp [u, hj]
      · by_cases hki : k = i
        · subst hki; simp [u, hi, hkj]
        · simp [hkj, hki]
    change exteriorPower.ιMulti F d u = 0
    rw [hu, AlternatingMap.map_update_smul, Function.update_comm hij,
      AlternatingMap.map_update_smul]
    have hrep : exteriorPower.ιMulti F d (Function.update (Function.update u j w) i w) = 0 := by
      refine (exteriorPower.ιMulti F d).map_eq_zero_of_eq _ (i := i) (j := j) ?_ hij
      rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_self]
    rw [hrep, smul_zero, smul_zero]
  rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
  have huniv_not : (Finset.univ : Finset (Fin d)) ∉
      Finset.univ.image (fun r : Fin d ↦ Finset.univ.erase r) := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro r h
    have : r ∈ (Finset.univ : Finset (Fin d)).erase r := h.symm ▸ Finset.mem_univ r
    exact (Finset.mem_erase.mp this).1 rfl
  rw [Finset.sum_insert huniv_not]
  congr 1
  · congr 1
    ext r
    simp
  · have hinj : Set.InjOn (fun r : Fin d ↦ (Finset.univ : Finset (Fin d)).erase r)
        (Finset.univ : Finset (Fin d)) := by
      intro r₁ _ r₂ _ h
      dsimp only at h
      by_contra hne
      have : r₁ ∈ (Finset.univ : Finset (Fin d)).erase r₂ :=
        Finset.mem_erase.mpr ⟨hne, Finset.mem_univ r₁⟩
      rw [← h] at this
      exact (Finset.mem_erase.mp this).1 rfl
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hupd : (Finset.univ.erase r).piecewise v (fun k ↦ c k • w) =
        Function.update v r (c r • w) := by
      ext k
      by_cases hk : k = r
      · subst hk; simp
      · simp [hk]
    rw [hupd, AlternatingMap.map_update_smul]

private noncomputable def powersetCardOrderEquiv {ι : Type*} [LinearOrder ι] {d : ℕ}
    (K : Set.powersetCard ι d) : Fin d ≃ K.val :=
  let emb : Fin d ↪o ι := Set.powersetCard.ofFinEmbEquiv.symm K
  let f : Fin d → K.val := fun k ↦
    ⟨emb k, (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem K (emb k)).mp ⟨k, rfl⟩⟩
  Equiv.ofBijective f <| (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ emb.injective (congrArg Subtype.val h),
     by rw [Fintype.card_fin, Fintype.card_coe, K.prop]⟩

private lemma powersetCardOrderEquiv_val {ι : Type*} [LinearOrder ι] {d : ℕ}
    (K : Set.powersetCard ι d) (k : Fin d) :
    (powersetCardOrderEquiv K k).1 = Set.powersetCard.ofFinEmbEquiv.symm K k := rfl

private lemma ιMulti_eq_sign_smul_ιMulti_family {ι : Type*} [LinearOrder ι] {d : ℕ}
    (v : ι → V) (K : Set.powersetCard ι d) (eK : Fin d ≃ K.val) :
    ∃ u : ℤˣ,
      exteriorPower.ιMulti F d (fun k : Fin d ↦ v (eK k).1) =
        u • exteriorPower.ιMulti_family F d v K := by
  let eOrd : Fin d ≃ K.val := powersetCardOrderEquiv K
  let σ : Equiv.Perm (Fin d) := eK.trans eOrd.symm
  have hcomp : (fun k : Fin d ↦ v (eK k).1) =
      (fun k : Fin d ↦ v (Set.powersetCard.ofFinEmbEquiv.symm K k)) ∘ σ := by
    ext k
    change v (eK k).1 = v (eOrd (eOrd.symm (eK k))).1
    rw [Equiv.apply_symm_apply]
  refine ⟨Equiv.Perm.sign σ, ?_⟩
  rw [hcomp, AlternatingMap.map_perm]
  rfl

private lemma int_unit_cast_ne_zero (u : ℤˣ) : ((u : ℤ) : F) ≠ 0 := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · simp

/-- For a subset `J ⊆ I` of cardinality `d` inside a linearly independent family of reflection
vectors indexed by `I`, any intertwining endomorphism `φ` of `⋀[F]^d V` acts by a unique
order-independent scalar on the pure exterior products of the reflection vectors in `J`. -/
theorem existsUnique_apply_ιMulti_eq_smul [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {J : Finset I} (hJ : J.card = d) :
    ∃! c : F, ∀ e : Fin d ≃ J,
      φ (exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1.1) =
        c • exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1.1 := by
  let e₀ : Fin d ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ])).symm
  have hind_J : LinearIndependent F fun i : J ↦ α i.1.1 :=
    hind.comp (fun i : J ↦ i.1) Subtype.val_injective
  let hs : ∀ i : I, IsGeneralizedReflection (ρ i.1.1) := fun i ↦ hρ i.1.1 i.1.2
  have hαI : ∀ i ∈ J, IsReflectionVector (ρ i.1.1) (α i.1) := fun i _ ↦ hα i.1
  let v₀ : ⋀[F]^d V := exteriorPower.ιMulti F d fun k : Fin d ↦ α (e₀ k).1.1
  have hspan : (⨅ i ∈ J, extNegEigenspace (hs i) d) = Submodule.span F {v₀} :=
    iInf_extNegEigenspace_finset_eq_span_ιMulti hs hαI hind_J e₀
  have hv₀_mem : v₀ ∈ ⨅ i ∈ J, extNegEigenspace (hs i) d := by
    rw [hspan]
    exact Submodule.subset_span (Set.mem_singleton v₀)
  have hφv₀_mem : φ v₀ ∈ Submodule.span F {v₀} := by
    rw [← hspan]
    exact map_iInf_extNegEigenspace_finset_le φ hs hs (fun _ _ ↦ rfl) ⟨v₀, hv₀_mem, rfl⟩
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hφv₀_mem
  have hφv₀ : φ v₀ = c • v₀ := hc.symm
  have hv₀_ne : v₀ ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).mpr (hind_J.comp e₀ e₀.injective)
  refine ⟨c, fun e ↦ ?_, fun c' hc' ↦ ?_⟩
  · let σ : Equiv.Perm (Fin d) := e.trans e₀.symm
    have hcomp : (fun k : Fin d ↦ α (e k).1.1) = (fun k : Fin d ↦ α (e₀ k).1.1) ∘ σ := by
      ext k
      simp [σ]
    have hperm : exteriorPower.ιMulti F d (fun k : Fin d ↦ α (e k).1.1) =
        Equiv.Perm.sign σ • v₀ := by
      rw [hcomp, AlternatingMap.map_perm]
    rw [hperm, Units.smul_def, map_zsmul, hφv₀, smul_comm]
  · have hEq : c' • v₀ = c • v₀ := (hc' e₀).symm.trans hφv₀
    have hsub : (c' - c) • v₀ = 0 := by rw [sub_smul, hEq, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀_ne)

/-- The unique scalar `γ_J ∈ F` by which an intertwining endomorphism `φ` of `⋀[F]^d V` acts on the
pure exterior product of the reflection vectors indexed by a `d`-element subset `J ⊆ I`. -/
noncomputable def endEigenCoeff [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    (J : Finset I) (hJ : J.card = d) : F :=
  (existsUnique_apply_ιMulti_eq_smul hρ hα hind φ hJ).choose

/-- For any enumeration `e : Fin d ≃ J` of a `d`-element subset `J ⊆ I`, an intertwining
endomorphism `φ` of `⋀[F]^d V` scales `ιMulti (fun k ↦ α (e k))` by `endEigenCoeff`. -/
theorem apply_ιMulti_eq_endEigenCoeff_smul [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {J : Finset I} (hJ : J.card = d) (e : Fin d ≃ J) :
    φ (exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1.1) =
      endEigenCoeff hρ hα hind φ J hJ •
        exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1.1 :=
  (existsUnique_apply_ιMulti_eq_smul hρ hα hind φ hJ).choose_spec.1 e

/-- Uniqueness characterization of `Papers.arxiv_2401_08215.endEigenCoeff`. -/
theorem endEigenCoeff_eq_of_apply_ιMulti [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {J : Finset I} (hJ : J.card = d) (e : Fin d ≃ J) {c : F}
    (hc : φ (exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1.1) =
      c • exteriorPower.ιMulti F d fun k : Fin d ↦ α (e k).1.1) :
    endEigenCoeff hρ hα hind φ J hJ = c := by
  have hind_e : LinearIndependent F fun k : Fin d ↦ α (e k).1.1 :=
    (hind.comp (fun i : J ↦ i.1) Subtype.val_injective).comp e e.injective
  have hv_ne : exteriorPower.ιMulti F d (fun k : Fin d ↦ α (e k).1.1) ≠ 0 :=
    (exteriorPower.ιMulti_ne_zero_iff _).mpr hind_e
  have hEq : endEigenCoeff hρ hα hind φ J hJ •
      exteriorPower.ιMulti F d (fun k : Fin d ↦ α (e k).1.1) =
      c • exteriorPower.ιMulti F d (fun k : Fin d ↦ α (e k).1.1) :=
    (apply_ιMulti_eq_endEigenCoeff_smul hρ hα hind φ hJ e).symm.trans hc
  have hsub : (endEigenCoeff hρ hα hind φ J hJ - c) •
      exteriorPower.ιMulti F d (fun k : Fin d ↦ α (e k).1.1) = 0 := by
    rw [sub_smul, hEq, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv_ne)

private lemma exists_equiv_insert_erase_update {ι : Type*} [DecidableEq ι] {d : ℕ}
    {J : Finset ι} (hJ : J.card = d) (e : Fin d ≃ J) {b : ι} (hb_not_J : b ∉ J) (r : Fin d) :
    ∃ er : Fin d ≃ (insert b (J.erase (e r).1) : Finset ι),
      ∀ k : Fin d, (er k).1 = Function.update (fun i : Fin d ↦ (e i).1) r b k := by
  have hb_not_er : b ∉ J.erase (e r).1 := fun h ↦ hb_not_J (Finset.mem_of_mem_erase h)
  have hcard_Jr : (insert b (J.erase (e r).1)).card = d := by
    have hd_pos : 0 < d := Fin.pos r
    rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem (e r).2, hJ]
    omega
  let f : Fin d → (insert b (J.erase (e r).1) : Finset ι) := fun k ↦
    if hk : k = r then ⟨b, Finset.mem_insert_self b _⟩
    else ⟨(e k).1, Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun h ↦ hk (e.injective (Subtype.ext h)), (e k).2⟩)⟩
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    by_cases hk₁ : k₁ = r <;> by_cases hk₂ : k₂ = r
    · rw [hk₁, hk₂]
    · exfalso
      have hval := congrArg Subtype.val h
      simp only [f, hk₁, hk₂, ↓reduceDIte] at hval
      exact hb_not_J (hval ▸ (e k₂).2)
    · exfalso
      have hval := congrArg Subtype.val h
      simp only [f, hk₁, hk₂, ↓reduceDIte] at hval
      exact hb_not_J (hval.symm ▸ (e k₁).2)
    · have hval := congrArg Subtype.val h
      simp only [f, hk₁, hk₂, ↓reduceDIte] at hval
      exact e.injective (Subtype.ext hval)
  have hcard_eq : Fintype.card (Fin d) = Fintype.card (insert b (J.erase (e r).1) : Finset ι) := by
    rw [Fintype.card_fin, Fintype.card_coe, hcard_Jr]
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hf_inj, hcard_eq⟩), fun k ↦ ?_⟩
  by_cases hk : k = r
  · subst hk; simp [f]
  · simp [f, hk]

private lemma endEigenCoeff_eq_of_isMoveForward [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {J J' : Finset I} (hJ : J.card = d) (hJ' : J'.card = d)
    (hmove : IsMoveForward ((assocDigraph ρ Subtype.val α).induce (I : Set S)) J J') :
    endEigenCoeff hρ hα hind φ J hJ = endEigenCoeff hρ hα hind φ J' hJ' := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  rw [isMoveForward_def] at hmove
  obtain ⟨a, ha, b, hb, hadj, herase⟩ := hmove
  have hadj' : (assocDigraph ρ Subtype.val α).Adj a.1 b.1 := Digraph.induce_adj.mp hadj
  have hab : a ≠ b := fun h ↦ hadj'.1 (congrArg Subtype.val h)
  have hact_ne : ρ b.1.1 (α a.1) ≠ α a.1 := hadj'.2
  have hb_not_J : b ∉ J := fun hbJ ↦ by
    have hmem : b ∈ J.erase a := Finset.mem_erase.mpr ⟨hab.symm, hbJ⟩
    rw [herase] at hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  let e : Fin d ≃ J := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hJ])).symm
  let r₀ : Fin d := e.symm ⟨a, ha⟩
  have hr₀_val : (e r₀).1 = a := by simp [r₀]
  have hsb : IsGeneralizedReflection (ρ b.1.1) := hρ b.1.1 b.1.2
  let v : Fin d → V := fun r ↦ α (e r).1.1
  let c : Fin d → F := fun r ↦ hsb.dual (hα b.1) (v r)
  have hc_r₀ : c r₀ ≠ 0 := fun h0 ↦
    hact_ne ((hsb.dual_apply_eq_zero_iff (hα b.1) (α a.1)).mp (by simpa [c, v, hr₀_val] using h0))
  have hmap_v : exteriorPower.map d (ρ b.1.1) (exteriorPower.ιMulti F d v) =
      exteriorPower.ιMulti F d v +
        ∑ r : Fin d, c r • exteriorPower.ιMulti F d (Function.update v r (α b.1)) := by
    rw [exteriorPower.map_apply_ιMulti]
    have hcomp : ρ b.1.1 ∘ v = fun r ↦ v r + c r • α b.1 := by
      ext r
      exact hsb.apply_eq_add_dual_smul (hα b.1) (v r)
    rw [hcomp]
    exact ιMulti_add_smul_const v c (α b.1)
  let Jr : Fin d → Finset I := fun r ↦ insert b (J.erase (e r).1)
  have hJr_card : ∀ r : Fin d, (Jr r).card = d := fun r ↦ by
    have hb_not_er : b ∉ J.erase (e r).1 := fun h ↦ hb_not_J (Finset.mem_of_mem_erase h)
    have hd_pos : 0 < d := Fin.pos r
    rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem (e r).2, hJ]
    omega
  choose er her_idx using fun r : Fin d ↦ exists_equiv_insert_erase_update hJ e hb_not_J r
  have her : ∀ r : Fin d,
      (fun k : Fin d ↦ α (er r k).1.1) = Function.update v r (α b.1) := fun r ↦ by
    ext k
    rw [her_idx r k]
    by_cases hk : k = r
    · subst hk; simp
    · simp [hk, v]
  let γ := endEigenCoeff hρ hα hind φ
  have hcomm := LinearMap.congr_fun (φ.isIntertwining' b.1.1) (exteriorPower.ιMulti F d v)
  simp only [LinearMap.coe_comp, Function.comp_apply, Representation.exteriorPower_apply,
    Representation.IntertwiningMap.coe_toLinearMap] at hcomm
  have hlhs : φ (exteriorPower.map d (ρ b.1.1) (exteriorPower.ιMulti F d v)) =
      γ J hJ • exteriorPower.ιMulti F d v +
        ∑ r : Fin d, (c r * γ (Jr r) (hJr_card r)) •
          exteriorPower.ιMulti F d (Function.update v r (α b.1)) := by
    rw [hmap_v, map_add, map_sum, apply_ιMulti_eq_endEigenCoeff_smul hρ hα hind φ hJ e]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, ← her r, apply_ιMulti_eq_endEigenCoeff_smul hρ hα hind φ (hJr_card r) (er r),
      smul_smul]
  have hrhs : exteriorPower.map d (ρ b.1.1) (φ (exteriorPower.ιMulti F d v)) =
      γ J hJ • exteriorPower.ιMulti F d v +
        ∑ r : Fin d, (γ J hJ * c r) •
          exteriorPower.ιMulti F d (Function.update v r (α b.1)) := by
    rw [apply_ιMulti_eq_endEigenCoeff_smul hρ hα hind φ hJ e, map_smul, hmap_v, smul_add,
      Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [smul_smul]
  have hsum_eq :
      ∑ r : Fin d, (c r * γ (Jr r) (hJr_card r)) •
        exteriorPower.ιMulti F d (Function.update v r (α b.1)) =
      ∑ r : Fin d, (γ J hJ * c r) •
        exteriorPower.ιMulti F d (Function.update v r (α b.1)) :=
    add_left_cancel (hlhs.symm.trans (hcomm.trans hrhs))
  let Kr : Fin d → Set.powersetCard I d := fun r ↦ ⟨Jr r, Set.powersetCard.mem_iff.mpr (hJr_card r)⟩
  have hKr_inj : Function.Injective Kr := by
    intro r₁ r₂ h
    by_contra hne
    have hset : Jr r₁ = Jr r₂ := congrArg Subtype.val h
    have hne_e : (e r₁).1 ≠ (e r₂).1 := fun hEq ↦ hne (e.injective (Subtype.ext hEq))
    have hmem : (e r₁).1 ∈ Jr r₂ :=
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne_e, (e r₁).2⟩)
    rw [← hset] at hmem
    rcases Finset.mem_insert.mp hmem with hEq | hmem_er
    · exact hb_not_J (hEq ▸ (e r₁).2)
    · exact (Finset.mem_erase.mp hmem_er).1 rfl
  have hsign_ex : ∀ r : Fin d, ∃ u : ℤˣ,
      exteriorPower.ιMulti F d (Function.update v r (α b.1)) =
        u • exteriorPower.ιMulti_family F d (fun i : I ↦ α i.1) (Kr r) := fun r ↦ by
    rw [← her r]
    exact ιMulti_eq_sign_smul_ιMulti_family (fun i : I ↦ α i.1) (Kr r) (er r)
  choose u hu using hsign_ex
  have hli : LinearIndependent F
      (fun r : Fin d ↦ exteriorPower.ιMulti_family F d (fun i : I ↦ α i.1) (Kr r)) :=
    (exteriorPower.ιMulti_family_linearIndependent_field (n := d) hind).comp Kr hKr_inj
  have hsum_zero : ∑ r : Fin d,
      ((c r * γ (Jr r) (hJr_card r) - γ J hJ * c r) * ((u r : ℤ) : F)) •
        exteriorPower.ιMulti_family F d (fun i : I ↦ α i.1) (Kr r) = 0 := by
    have hdiff : ∑ r : Fin d,
        (c r * γ (Jr r) (hJr_card r) - γ J hJ * c r) •
          exteriorPower.ιMulti F d (Function.update v r (α b.1)) = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr hsum_eq
    rw [← hdiff]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [hu r, Units.smul_def, ← Int.cast_smul_eq_zsmul F, smul_smul]
  have hcoeff := Fintype.linearIndependent_iff.mp hli _ hsum_zero r₀
  have hsub_zero : c r₀ * γ (Jr r₀) (hJr_card r₀) - γ J hJ * c r₀ = 0 :=
    (mul_eq_zero.mp hcoeff).resolve_right (int_unit_cast_ne_zero (u r₀))
  have hmul_eq : c r₀ * γ (Jr r₀) (hJr_card r₀) = c r₀ * γ J hJ := by
    rw [mul_comm (γ J hJ) (c r₀)] at hsub_zero
    exact sub_eq_zero.mp hsub_zero
  have hγ_eq : γ (Jr r₀) (hJr_card r₀) = γ J hJ := mul_left_cancel₀ hc_r₀ hmul_eq
  have hJr₀ : Jr r₀ = J' := by
    simp only [Jr, hr₀_val, herase]
    exact Finset.insert_erase hb
  have hcast : ∀ (K : Finset I) (hK : K.card = d), K = J' → γ K hK = γ J' hJ' := by
    rintro _ _ rfl
    rfl
  exact hγ_eq.symm.trans (hcast _ _ hJr₀)

/-- If two `d`-element subsets `J, J' ⊆ I` are related by a move in the induced associated digraph
on `I`, then any intertwining endomorphism `φ` of `⋀[F]^d V` has the same eigenvalue coefficient on
`J` and `J'`. -/
theorem endEigenCoeff_eq_of_isMove [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {J J' : Finset I} (hJ : J.card = d) (hJ' : J'.card = d)
    (hmove : IsMove ((assocDigraph ρ Subtype.val α).induce (I : Set S)) J J') :
    endEigenCoeff hρ hα hind φ J hJ = endEigenCoeff hρ hα hind φ J' hJ' :=
  hmove.elim (endEigenCoeff_eq_of_isMoveForward hρ hα hind φ hJ hJ')
    fun h ↦ (endEigenCoeff_eq_of_isMoveForward hρ hα hind φ hJ' hJ h).symm

/-- If the induced associated digraph on `I` is weakly connected, then any intertwining endomorphism
`φ` of `⋀[F]^d V` has the same eigenvalue coefficient on all `d`-element subsets of `I`. -/
theorem endEigenCoeff_eq_of_isWeaklyConnected [FiniteDimensional F V]
    {S : Finset W} {ρ : Representation F W V} (hρ : IsReflectionRep S ρ)
    {α : S → V} (hα : ∀ i : S, IsReflectionVector (ρ i.1) (α i))
    {I : Finset S} (hI_conn : IsWeaklyConnected
      ((assocDigraph ρ Subtype.val α).induce (I : Set S)))
    (hind : LinearIndependent F fun i : I ↦ α i.1)
    {d : ℕ} (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d))
    {J J' : Finset I} (hJ : J.card = d) (hJ' : J'.card = d) :
    endEigenCoeff hρ hα hind φ J hJ = endEigenCoeff hρ hα hind φ J' hJ' := by
  have hreach := reflTransGen_isMove_of_isWeaklyConnected hI_conn (hJ.trans hJ'.symm)
  induction hreach with
  | refl => rfl
  | @tail B C _ hBC ih =>
    have hB : B.card = d := hBC.card_eq.trans hJ'
    exact (ih hB).trans (endEigenCoeff_eq_of_isMove hρ hα hind φ hB hJ' hBC)

end EndomorphismEigenvalues

/-! ### Scalar endomorphisms of exterior powers -/

section ScalarEndomorphisms

variable {F W V : Type*} [Field F] [Group W] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every equivariant endomorphism of an exterior power `⋀[F]^d V` of a finite-dimensional
irreducible reflection representation is a scalar multiple of the identity (over a field of
arbitrary characteristic). -/
theorem exists_intertwiningMap_eq_smul_id
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    (d : ℕ) (φ : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d)) :
    ∃ c : F, φ = c • Representation.IntertwiningMap.id (ρ.exteriorPower d) := by
  classical
  by_cases hd : d ≤ Module.finrank F V
  · obtain ⟨α, hα⟩ := hρ.exists_reflectionVectors
    obtain ⟨I, hI_conn, hind, hspan⟩ := exists_weaklyConnected_basis_subset hS_ne hS_gen hρ hα
    let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
    let bI : Module.Basis I F V := basisOfWeaklyConnectedSubset hind hspan
    have hI_card : I.card = Module.finrank F V := card_eq_finrank_of_basis_subset hind hspan
    obtain ⟨J₀, -, hJ₀⟩ := Finset.exists_subset_card_eq (n := d) (s := (Finset.univ : Finset I))
      (by rw [Finset.card_univ, Fintype.card_coe, hI_card]; exact hd)
    let c : F := endEigenCoeff hρ hα hind φ J₀ hJ₀
    refine ⟨c, Representation.IntertwiningMap.ext ((bI.exteriorPower d).ext fun t ↦ ?_)⟩
    have ht_card : t.val.card = d := t.prop
    let et : Fin d ≃ t.val := powersetCardOrderEquiv t
    have hbasis_eq : bI.exteriorPower d t =
        exteriorPower.ιMulti F d (fun k : Fin d ↦ α (et k).1.1) := by
      rw [exteriorPower.basis_apply, exteriorPower.ιMulti_family]
      congr 1
      ext k
      rw [powersetCardOrderEquiv_val]
      exact basisOfWeaklyConnectedSubset_apply hind hspan _
    change φ (bI.exteriorPower d t) = c • bI.exteriorPower d t
    rw [hbasis_eq, apply_ιMulti_eq_endEigenCoeff_smul hρ hα hind φ ht_card et,
      endEigenCoeff_eq_of_isWeaklyConnected hρ hα hI_conn hind φ ht_card hJ₀]
  · have hdim : Module.finrank F (⋀[F]^d V) = 0 := by
      rw [exteriorPower.finrank_eq]
      exact Nat.choose_eq_zero_of_lt (by omega)
    have _ : Subsingleton (⋀[F]^d V) := Module.finrank_zero_iff.mp hdim
    exact ⟨0, Representation.IntertwiningMap.ext (LinearMap.ext fun _ ↦ Subsingleton.elim _ _)⟩

/-- For `d ≤ Module.finrank F V`, the endomorphism space of the `d`-th exterior power of a
finite-dimensional irreducible reflection representation is one-dimensional (over a field of
arbitrary characteristic). -/
theorem finrank_intertwiningMap_self_eq_one
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    {d : ℕ} (hd : d ≤ Module.finrank F V) :
    Module.finrank F ((ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d)) = 1 := by
  have hpos : 0 < Module.finrank F (⋀[F]^d V) := by
    rw [exteriorPower.finrank_eq]
    exact Nat.choose_pos hd
  have _ : Nontrivial (⋀[F]^d V) := by
    by_contra hnt
    rw [not_nontrivial_iff_subsingleton] at hnt
    rw [Module.finrank_zero_of_subsingleton] at hpos
    exact lt_irrefl 0 hpos
  have hid : Representation.IntertwiningMap.id (ρ.exteriorPower d) ≠ 0 := by
    obtain ⟨x, hx⟩ := exists_ne (0 : ⋀[F]^d V)
    intro h0
    exact hx (by
      simpa using congrArg
        (fun f : (ρ.exteriorPower d).IntertwiningMap (ρ.exteriorPower d) ↦ f x) h0)
  rw [finrank_eq_one_iff_of_ne_zero' _ hid]
  intro φ
  obtain ⟨c, hc⟩ := exists_intertwiningMap_eq_smul_id hS_ne hS_gen hρ d φ
  exact ⟨c, hc.symm⟩

end ScalarEndomorphisms

/-! ### Irreducibility and pairwise non-isomorphism of exterior powers -/

section MainTheorem

variable {F W V : Type*} [Field F] [CharZero F] [Group W]
variable [AddCommGroup V] [Module F V] [FiniteDimensional F V]

/-- Every exterior power `⋀[F]^d V` (`0 ≤ d ≤ Module.finrank F V`) of a finite-dimensional
irreducible reflection representation of `(W, S)` over a field of characteristic zero is
irreducible. -/
theorem isIrreducible_exteriorPower
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ)
    {d : ℕ} (hd : d ≤ Module.finrank F V) :
    (ρ.exteriorPower d).IsIrreducible := by
  have _ : (ρ.exteriorPower d).IsSemisimpleRepresentation :=
    isSemisimpleRep_exteriorPower_of_isIrreducible ρ d
  exact Representation.isIrreducible_of_finrank_intertwiningMap_self_eq_one
    (finrank_intertwiningMap_self_eq_one hS_ne hS_gen hρ hd)

/-- For any finite-dimensional irreducible reflection representation `(V, ρ)` of `(W, S)` over a
field of characteristic zero, the exterior powers `⋀[F]^d V` (`0 ≤ d ≤ Module.finrank F V`) are
irreducible and pairwise non-isomorphic. -/
theorem mainTheorem1
    {S : Finset W} (hS_ne : S.Nonempty) (hS_gen : Subgroup.closure (S : Set W) = ⊤)
    {ρ : Representation F W V} [ρ.IsIrreducible] (hρ : IsReflectionRep S ρ) :
    (∀ d ≤ Module.finrank F V, (ρ.exteriorPower d).IsIrreducible) ∧
      (∀ d₁ ≤ Module.finrank F V, ∀ d₂ ≤ Module.finrank F V,
        Nonempty ((ρ.exteriorPower d₁).Equiv (ρ.exteriorPower d₂)) → d₁ = d₂) := by
  refine ⟨fun d hd ↦ isIrreducible_exteriorPower hS_ne hS_gen hρ hd,
    fun d₁ hd₁ d₂ hd₂ heq ↦ ?_⟩
  obtain ⟨s, hs⟩ := hS_ne
  exact eq_of_equiv_exteriorPower ⟨s, hρ s hs⟩ hd₁ hd₂ heq

end MainTheorem

end Papers.arxiv_2401_08215

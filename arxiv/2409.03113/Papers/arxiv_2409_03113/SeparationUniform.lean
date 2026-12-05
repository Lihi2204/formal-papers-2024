/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicanor Carrasco-Vargas, Valentino Delle
   Rose, Cristóbal Rojas, "Paths, Ends and The Separation Problem for Infinite Graphs",
   arXiv:2409.03113, https://arxiv.org/abs/2409.03113, DOI:
   https://doi.org/10.1016/j.dam.2026.02.004. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.TuringDegree.Basic
public import Papers.arxiv_2409_03113.SeparationCycleFamilies
public import Papers.arxiv_2409_03113.SeparationFixed
public import Papers.arxiv_2409_03113.SeparationTailFamilies

import PaperLib.Combinatorics.SimpleGraph.MetricBall
import PaperLib.Computability.TuringDegree.DeltaTwo
import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
import Mathlib.Computability.PartrecCode
import TauCeti.Computability.Hierarchy.Closure
import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.Jump.Basic
import TauCeti.Computability.RecursiveIn

/-!
# Uniform Separation, Maximal Separation, and End-Counting Complexity

Formalizes the uniform arithmetical complexity and Turing-degree lower bounds for $\mathbf{Sep}(G)$,
$\mathbf{Sepmax}(G)$, and $\mathbf{Ends}(G) \le k$ from Subsection 3.2
(`\label{sec:uniform-sep-ends-and-sepmax}`, `L363–L554`) of
*Paths, Ends and The Separation Problem for Infinite Graphs* (`arXiv:2409.03113`,
`main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `instDenumerableNatGraphCode`: scoped `Denumerable` instance on `NatGraphCode` compatible with
  `instPrimcodableNatGraphCode`.
* `graphSelectorOracle`: canonical `ℕ → ℕ` oracle encoding a code-to-finset selector
  `f : NatGraphCode → Sym2NatFinset`.
* `isPiManyOneComplete_tailTree_sep`, `isPiManyOneComplete_sepUniform`:
  $\Pi^0_1$-completeness of separating `tailTree e` by `{tailTreeEdge}` and of `sepUniformPred`.
* `diagonalHaltingSet_turingReducible_of_sep_selector`,
  `jump_empty_turingReducible_of_sep_selector`: any uniform `sep`-selector on connected highly
  computable graphs computes `∅'`.
* `isPiManyOneComplete_cycleGraph_ends_eq_one`: $\Pi^0_2$-completeness of `(cycleGraph e).ends = 1`.
* `sepmaxUniformPred`, `isPi_empty_two_sepmaxUniform`, `sepmaxUniformPred_iff_mem_sepmax`,
  `isPiManyOneComplete_sepmaxUniform`: $\Pi^0_2$-completeness of uniform `sepmax` membership.
* `iterate_jump_two_turingReducible_of_sepmax_selector`,
  `jump_jump_empty_turingReducible_of_sepmax_selector`: any uniform `sepmax`-selector on connected
  highly computable graphs computes `∅''`.
* `endsAtMostUniformPred`, `isPi_empty_two_endsAtMostUniform`, `endsAtMostUniformPred_iff`,
  `isPiManyOneComplete_endsAtMostUniform`: $\Pi^0_2$-completeness of `G.ends ≤ k` (`k ≥ 1`).

## Source correspondence

* `main.tex`:
  - Example 3.7 (`\label{ex:grafo-con-colita}`, `L367–395`): `isPiManyOneComplete_tailTree_sep`.
  - Proposition 3.8 (`\label{complexity-of-sep-uniform-version}`, `L396–401`):
    `isPiManyOneComplete_sepUniform`.
  - Proposition 3.9 (`\label{computing-one-element-in-sep-is-Turing-complete}`, `L403–408`):
    `diagonalHaltingSet_turingReducible_of_sep_selector`,
    `jump_empty_turingReducible_of_sep_selector`.
  - Example 3.10 (`\label{grafo-con-ciclos}`, `L410–529`):
    `isPiManyOneComplete_cycleGraph_ends_eq_one`.
  - Proposition 3.11 (`\label{Determining-membership-in-sepmax-uniformly-is-Pi2}`, `L532–536`):
    `sepmaxUniformPred`, `isPi_empty_two_sepmaxUniform`, `sepmaxUniformPred_iff_mem_sepmax`,
    `isPiManyOneComplete_sepmaxUniform`.
  - Proposition 3.12 (`\label{prop:lower-bound-sepmax}`, `L537–546`):
    `iterate_jump_two_turingReducible_of_sepmax_selector`,
    `jump_jump_empty_turingReducible_of_sepmax_selector`.
  - Proposition 3.13 (`L548–553`): `endsAtMostUniformPred`, `isPi_empty_two_endsAtMostUniform`,
    `endsAtMostUniformPred_iff`, `isPiManyOneComplete_endsAtMostUniform`.

## Formalization Notes

None.
-/

public section

open Encodable Denumerable Set TauCeti.ArithmeticalHierarchy
open PaperLib PaperLib.ArithmeticalHierarchy
open scoped Computability Graph SimpleGraph Sym2 Papers.arxiv_2409_03113

namespace Papers.arxiv_2409_03113

/-! ### 1. Selector Oracles and Uniform Separation Complexity -/

section UniformSep

/-- Scoped `Denumerable` instance on `NatGraphCode` sharing `instPrimcodableNatGraphCode`'s
`Encodable` structure. -/
scoped instance instDenumerableNatGraphCode : Denumerable NatGraphCode where
  toEncodable := instPrimcodableNatGraphCode.toEncodable
  decode_inv n := by
    refine ⟨natGraphCodeEquiv.symm (Denumerable.ofNat (ℕ × ℕ × ℕ) n), ?_, ?_⟩
    · change (natGraphCodeEquiv.symm <$> Encodable.decode (α := ℕ × ℕ × ℕ) n) = _
      rw [Denumerable.decode_eq_ofNat]
      rfl
    · change encode (natGraphCodeEquiv (natGraphCodeEquiv.symm
        (Denumerable.ofNat (ℕ × ℕ × ℕ) n))) = n
      rw [natGraphCodeEquiv.apply_symm_apply]
      exact Denumerable.encode_ofNat n

/-- Canonical `ℕ → ℕ` oracle encoding a code-to-finset selector `f : NatGraphCode → Sym2NatFinset`
via the `Denumerable` encodings of `NatGraphCode` and `Sym2NatFinset`. -/
def graphSelectorOracle (f : NatGraphCode → Sym2NatFinset) : ℕ → ℕ :=
  fun n ↦ Denumerable.eqv Sym2NatFinset (f (Denumerable.ofNat NatGraphCode n))

/-- Definitional unfolding of `graphSelectorOracle`. -/
theorem graphSelectorOracle_def (f : NatGraphCode → Sym2NatFinset) :
    graphSelectorOracle f =
      fun n ↦ Denumerable.eqv Sym2NatFinset (f (Denumerable.ofNat NatGraphCode n)) :=
  (rfl)

/-- Pointwise evaluation of `graphSelectorOracle`. -/
@[simp]
theorem graphSelectorOracle_apply (f : NatGraphCode → Sym2NatFinset) (n : ℕ) :
    graphSelectorOracle f n =
      Denumerable.eqv Sym2NatFinset (f (Denumerable.ofNat NatGraphCode n)) :=
  (rfl)

private lemma computableIn_of_graphSelectorOracle (f : NatGraphCode → Sym2NatFinset) :
    ComputableIn {(graphSelectorOracle f : ℕ →. ℕ)} f := by
  have horacle : ComputableIn {(graphSelectorOracle f : ℕ →. ℕ)} (graphSelectorOracle f) :=
    RecursiveIn.oracle _ rfl
  have hcomp : ComputableIn {(graphSelectorOracle f : ℕ →. ℕ)}
      (fun c : NatGraphCode ↦
        Denumerable.ofNat Sym2NatFinset (graphSelectorOracle f (Encodable.encode c))) :=
    (Computable.ofNat Sym2NatFinset).computableIn.comp (horacle.comp Computable.encode.computableIn)
  exact RecursiveIn.of_eq hcomp fun c ↦ congrArg Part.some (by
    dsimp only; rw [graphSelectorOracle_apply, Denumerable.ofNat_encode]
    exact (Denumerable.eqv Sym2NatFinset).left_inv (f c))

private lemma isHighlyComputable_of_uniform {F : ℕ → SubNatSimpleGraph}
    (hF : IsUniformlyHighlyComputable F) (e : ℕ) : IsHighlyComputable (F e) := by
  classical
  obtain ⟨hv, he, hd, hloc⟩ := (isUniformlyHighlyComputable_def F).mp hF
  have hp : Computable (fun v : ℕ ↦ (e, v)) := (Computable.const e).pair Computable.id
  have hp2 : Computable (fun p : ℕ × ℕ ↦ (e, p)) := (Computable.const e).pair Computable.id
  refine (isHighlyComputable_def (F e)).mpr ⟨(isComputableGraph_def (F e)).mpr ⟨?_, ?_⟩,
    hloc e, hd.comp hp⟩
  · exact computablePred_iff_computable_decide.mpr
      ((computablePred_iff_computable_decide.mp hv).comp hp)
  · exact computablePred_iff_computable_decide.mpr
      ((computablePred_iff_computable_decide.mp he).comp hp2)

private lemma exists_mem_sep_of_one_lt_ends {G : SubNatSimpleGraph} (h : 1 < G.ends) :
    G.sep.Nonempty := by
  by_contra hnot
  have hle1 : G.toGraph.edgeEndCount ≤ 1 := by
    rw [Graph.edgeEndCount_le_iff]
    intro F hFE hFfin
    by_contra hlt
    have h2 : 2 ≤ G.toGraph.infCompCount F := Order.succ_le_of_lt (not_le.mp hlt)
    exact hnot ⟨F, (SubNatSimpleGraph.sep_def G ▸ Graph.mem_sepSet_iff).mpr ⟨hFE, hFfin, h2⟩⟩
  exact absurd (G.ends_def ▸ hle1) (not_le_of_gt h)

private lemma exists_mem_sepmax_of_ends_lt_top {G : SubNatSimpleGraph} (h : G.ends < ⊤) :
    G.sepmax.Nonempty := by
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h.ne
  rw [SubNatSimpleGraph.ends_def] at hm
  cases m with
  | zero =>
    refine ⟨∅, (SubNatSimpleGraph.sepmax_def G ▸ Graph.mem_sepmaxSet_iff).mpr
      ⟨empty_subset _, finite_empty, le_antisymm ?_ ?_⟩⟩
    · simpa [hm] using G.toGraph.infCompCount_le_edgeEndCount (F := ∅) finite_empty
    · rw [← hm]; exact (zero_le : (0 : ℕ∞) ≤ _)
  | succ k =>
    by_contra hnot
    have hle : G.toGraph.edgeEndCount ≤ k := by
      rw [Graph.edgeEndCount_le_iff]
      intro F hFE hFfin
      by_contra hlt
      have hlt' : (k : ℕ∞) < G.toGraph.infCompCount F := not_le.mp hlt
      have hge : ((k + 1 : ℕ) : ℕ∞) ≤ G.toGraph.infCompCount F :=
        Order.add_one_le_of_lt (α := ℕ∞) hlt'
      have hle' : G.toGraph.infCompCount F ≤ ((k + 1 : ℕ) : ℕ∞) := by
        simpa [hm] using G.toGraph.infCompCount_le_edgeEndCount hFfin
      exact hnot ⟨F, (SubNatSimpleGraph.sepmax_def G ▸ Graph.mem_sepmaxSet_iff).mpr
        ⟨hFE, hFfin, by simpa [hm] using le_antisymm hle' hge⟩⟩
    rw [← hm] at hle
    exact absurd (by exact_mod_cast hle : k + 1 ≤ k) (by omega)

private def edgeMaxAbs (g : Sym2 ℕ) : ℕ :=
  g.lift ⟨fun u v ↦ max (Denumerable.ofNat ℤ u).natAbs (Denumerable.ofNat ℤ v).natAbs,
    fun _ _ ↦ max_comm _ _⟩

private lemma primrec_edgeMaxAbs : Primrec edgeMaxAbs := by
  let p1 : Primrec (fun g : Sym2 ℕ ↦ (sym2NatEquiv g).1) := Primrec.fst.comp primrec_sym2NatEquiv
  let p2 : Primrec (fun g : Sym2 ℕ ↦ (sym2NatEquiv g).1 + (sym2NatEquiv g).2) :=
    Primrec.nat_add.comp p1 (Primrec.snd.comp primrec_sym2NatEquiv)
  have h1 : Primrec (fun g : Sym2 ℕ ↦ (Denumerable.ofNat ℤ (sym2NatEquiv g).1).natAbs) :=
    Computability.primrec_int_natAbs.comp ((Primrec.ofNat ℤ).comp p1)
  have h2 : Primrec (fun g : Sym2 ℕ ↦
      (Denumerable.ofNat ℤ ((sym2NatEquiv g).1 + (sym2NatEquiv g).2)).natAbs) :=
    Computability.primrec_int_natAbs.comp ((Primrec.ofNat ℤ).comp p2)
  refine (Primrec.nat_max.comp h1 h2).of_eq fun g ↦ ?_
  conv_rhs => rw [← sym2NatEquiv_eta g]
  rfl

private def maxAbs (E : Sym2NatFinset) : ℕ :=
  (finsetToList E).foldl (fun acc g ↦ max acc (edgeMaxAbs g)) 0

private lemma primrec_maxAbs : Primrec maxAbs :=
  (Primrec.list_foldl primrec_finsetToList (Primrec.const 0)
    (Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (primrec_edgeMaxAbs.comp (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun _ ↦ rfl

private lemma le_maxAbs {E : Sym2NatFinset} {g : Sym2 ℕ} (hg : g ∈ E) {v : ℕ} (hv : v ∈ g) :
    (Denumerable.ofNat ℤ v).natAbs ≤ maxAbs E := by
  suffices h : ∀ (l : List (Sym2 ℕ)) (a : ℕ),
      a ≤ l.foldl (fun acc x ↦ max acc (edgeMaxAbs x)) a ∧
      ∀ x ∈ l, edgeMaxAbs x ≤ l.foldl (fun acc x ↦ max acc (edgeMaxAbs x)) a by
    have hge := (h (finsetToList E) 0).2 g (mem_finsetToList.mpr hg)
    refine le_trans ?_ hge
    induction g using Sym2.ind with
    | _ x y =>
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
  intro l; induction l with
  | nil => exact fun a ↦ ⟨le_rfl, fun _ h ↦ by simp at h⟩
  | cons x xs ih =>
    intro a; simp only [List.foldl_cons]
    obtain ⟨ha, hmem⟩ := ih (max a (edgeMaxAbs x))
    refine ⟨(le_max_left _ _).trans ha, fun y hy ↦ ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact (le_max_right _ _).trans ha
    · exact hmem y hy'

private lemma diagonalHaltingSet_turingReducible_of_tailTree_sep
    {f : NatGraphCode → Sym2NatFinset}
    (hf : ∀ (c : NatGraphCode) (e : ℕ), RealizesCode c (tailTree e) →
      (f c : Set (Sym2 ℕ)) ∈ (tailTree e).sep) :
    Nat.Partrec.diagonalHaltingSet.oracle ≤ᵀ (graphSelectorOracle f : ℕ →. ℕ) := by
  obtain ⟨code, hcode, hreal⟩ := isUniformlyHighlyComputable_tailTree.exists_computable_code
  let O : ℕ →. ℕ := (graphSelectorOracle f : ℕ →. ℕ)
  have hfcode : ComputableIn {O} (fun e ↦ f (code e)) :=
    (computableIn_of_graphSelectorOracle f).comp hcode.computableIn
  have hmax : ComputableIn {O} (fun e ↦ maxAbs (f (code e))) :=
    primrec_maxAbs.to_comp.computableIn.comp hfcode
  have hb : ComputableIn {O}
      (fun e : ℕ ↦ ((Nat.Partrec.Code.ofNatCode e).evaln (maxAbs (f (code e))) e).isSome) :=
    primrec_evaln_isSome.to_comp.computableIn.comp
      (Computable.id.computableIn.pair (hmax.pair Computable.id.computableIn))
  have hind : ComputableIn {O} (Nat.Partrec.diagonalHaltingSet.indicator (1 : ℕ → ℕ)) := by
    refine RecursiveIn.of_eq
      ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp hb)
      fun e ↦ congrArg Part.some ?_
    have hiff : e ∈ Nat.Partrec.diagonalHaltingSet ↔
        ((Nat.Partrec.Code.ofNatCode e).evaln (maxAbs (f (code e))) e).isSome = true := by
      refine ⟨fun he ↦ tailTree_evaln_of_sep (hf (code e) e (hreal e))
        (fun g hg v hv ↦ le_maxAbs (Finset.mem_coe.mp hg) hv) he, fun hs ↦ ?_⟩
      obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hs
      rw [Nat.Partrec.mem_diagonalHaltingSet, Part.dom_iff_mem]
      exact ⟨y, by simpa [Nat.Partrec.Code.ofNatCode_eq] using Nat.Partrec.Code.evaln_sound hy⟩
    by_cases he : e ∈ Nat.Partrec.diagonalHaltingSet
    · simp [he, hiff.mp he]
    · have hfalse : ((Nat.Partrec.Code.ofNatCode e).evaln (maxAbs (f (code e))) e).isSome =
          false := Bool.eq_false_iff.mpr fun h ↦ he (hiff.mpr h)
      simp [he, hfalse]
  exact (Set.turingReducible_iff_computableIn_indicator _ _).mpr hind

/-- The family `(tailTree e)` reduces the complement of the diagonal halting problem to
separation via the single edge `{tailTreeEdge}`, so `{e | {tailTreeEdge} ∈ (tailTree e).sep}` is
`Π₁⁰`-complete. -/
theorem isPiManyOneComplete_tailTree_sep :
    Computability.IsPiManyOneComplete ∅ 1
      (fun e : ℕ ↦ ({tailTreeEdge} : Set (Sym2 ℕ)) ∈ (tailTree e).sep) := by
  refine (Computability.isPiManyOneComplete_congr_manyOneEquiv ?_).mp
    Computability.isPiManyOneComplete_compl_diagonalHaltingSet
  exact ⟨⟨id, Computable.id, fun e ↦ (tailTreeEdge_mem_sep_iff e).symm⟩,
    ⟨id, Computable.id, fun e ↦ tailTreeEdge_mem_sep_iff e⟩⟩

/-- Determining whether a finite edge set `E` separates a connected highly computable graph `G`
uniformly in `(c, E)` is `Π₁⁰`-complete. -/
theorem isPiManyOneComplete_sepUniform :
    Computability.IsPiManyOneComplete ∅ 1 sepUniformPred := by
  obtain ⟨code, hcode, hreal⟩ := isUniformlyHighlyComputable_tailTree.exists_computable_code
  refine isPiManyOneComplete_tailTree_sep.of_manyOneReducible isPi_empty_one_sepUniform
    ⟨fun e ↦ (code e, {tailTreeEdge}), hcode.pair (Computable.const {tailTreeEdge}), fun e ↦ ?_⟩
  simpa using (sepUniformPred_iff_mem_sep (hreal e) (connected_tailTree e) {tailTreeEdge}).symm

/-- Any selector `f : NatGraphCode → Sym2NatFinset` returning an element of `G.sep` on every
connected highly computable graph `G` with `G.sep.Nonempty` computes the diagonal halting set. -/
theorem diagonalHaltingSet_turingReducible_of_sep_selector
    {f : NatGraphCode → Sym2NatFinset}
    (hf : ∀ (c : NatGraphCode) (G : SubNatSimpleGraph), RealizesCode c G →
      G.toGraph.Connected → IsHighlyComputable G → G.sep.Nonempty →
      (f c : Set (Sym2 ℕ)) ∈ G.sep) :
    Nat.Partrec.diagonalHaltingSet.oracle ≤ᵀ (graphSelectorOracle f : ℕ →. ℕ) := by
  refine diagonalHaltingSet_turingReducible_of_tailTree_sep fun c e hc ↦ ?_
  have hnon : (tailTree e).sep.Nonempty :=
    exists_mem_sep_of_one_lt_ends (by rw [ends_tailTree_eq_two e]; decide)
  exact hf c (tailTree e) hc (connected_tailTree e)
    (isHighlyComputable_of_uniform isUniformlyHighlyComputable_tailTree e) hnon

/-- Any selector `f : NatGraphCode → Sym2NatFinset` returning an element of `G.sep` on every
connected highly computable graph `G` with `G.sep.Nonempty` computes `(∅ : Set ℕ).jump`. -/
theorem jump_empty_turingReducible_of_sep_selector
    {f : NatGraphCode → Sym2NatFinset}
    (hf : ∀ (c : NatGraphCode) (G : SubNatSimpleGraph), RealizesCode c G →
      G.toGraph.Connected → IsHighlyComputable G → G.sep.Nonempty →
      (f c : Set (Sym2 ℕ)) ∈ G.sep) :
    (∅ : Set ℕ).jump.oracle ≤ᵀ (graphSelectorOracle f : ℕ →. ℕ) :=
  (Set.oneOneEquiv_diagonalHaltingSet_jump_empty.2.to_many_one.turingReducible_oracle).trans
    (diagonalHaltingSet_turingReducible_of_sep_selector hf)

end UniformSep

/-! ### 2. Maximal Separation and End-Counting Complexity -/

section UniformSepmaxAndEnds

/-- Determining whether `(cycleGraph e).ends = 1` is `Π₂⁰`-complete. -/
theorem isPiManyOneComplete_cycleGraph_ends_eq_one :
    Computability.IsPiManyOneComplete ∅ 2 (fun e : ℕ ↦ (cycleGraph e).ends = 1) := by
  refine (Computability.isPiManyOneComplete_congr_manyOneEquiv ?_).mp
    Computability.isPiManyOneComplete_infiniteDomIndexSet
  exact ⟨⟨id, Computable.id, fun e ↦ (ends_cycleGraph_eq_one_iff e).symm⟩,
    ⟨id, Computable.id, fun e ↦ ends_cycleGraph_eq_one_iff e⟩⟩

/-- Uniform `Π₂⁰` predicate deciding `(E : Set (Sym2 ℕ)) ∈ G.sepmax` from a graph code `c` and
finite edge set `E`. -/
def sepmaxUniformPred (p : NatGraphCode × Sym2NatFinset) : Prop :=
  (∀ e ∈ p.2, ∀ s b,
      tryEdge (p.1, s) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) = some b →
        b = true) ∧
    (∀ F : Sym2NatFinset, ∀ n : ℕ, ∃ m s kF kE : ℕ,
      n ≤ m ∧ tryCompApprox (p.1, F, m) s = some kF ∧
        tryCompApprox (p.1, p.2, m) s = some kE ∧ kF ≤ kE)

/-- Definitional unfolding of `sepmaxUniformPred`. -/
theorem sepmaxUniformPred_def (p : NatGraphCode × Sym2NatFinset) :
    sepmaxUniformPred p ↔
      (∀ e ∈ p.2, ∀ s b,
        tryEdge (p.1, s) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) = some b →
          b = true) ∧
      (∀ F : Sym2NatFinset, ∀ n : ℕ, ∃ m s kF kE : ℕ,
        n ≤ m ∧ tryCompApprox (p.1, F, m) s = some kF ∧
          tryCompApprox (p.1, p.2, m) s = some kE ∧ kF ≤ kE) :=
  Iff.rfl

private def sepmaxEdgeBool (q : (NatGraphCode × Sym2NatFinset) × ℕ) : Bool :=
  (finsetToList q.1.2).all fun e ↦
    (tryEdge (q.1.1, q.2) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2)).getD true

private lemma primrec_sepmaxEdgeBool : Primrec sepmaxEdgeBool := by
  open Primrec in
  · have hp : Primrec fun x : ((NatGraphCode × Sym2NatFinset) × ℕ) × Sym2 ℕ ↦ sym2NatEquiv x.2 :=
      primrec_sym2NatEquiv.comp snd
    exact primrec_listAll_bool (primrec_finsetToList.comp (snd.comp fst))
      (option_getD.comp (primrec_tryEdge.comp (((fst.comp (fst.comp fst)).pair
        (snd.comp fst)).pair ((fst.comp hp).pair (nat_add.comp (fst.comp hp) (snd.comp hp)))))
        (const true)).to₂

private def sepmaxCmpBool (q : ((NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ)) × ℕ) :
    Bool :=
  decide (q.1.2.2 ≤ q.2.unpair.1) &&
    ((tryCompApprox (q.1.1.1, q.1.2.1, q.2.unpair.1) q.2.unpair.2).bind fun kF ↦
      (tryCompApprox (q.1.1.1, q.1.1.2, q.2.unpair.1) q.2.unpair.2).map fun kE ↦
        decide (kF ≤ kE)).getD false

private lemma primrec_sepmaxCmpBool : Primrec sepmaxCmpBool := by
  open Primrec in
  · let Q := (NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ)
    have hm : Primrec fun q : Q × ℕ ↦ q.2.unpair.1 := fst.comp (unpair.comp snd)
    have hs : Primrec fun q : Q × ℕ ↦ q.2.unpair.2 := snd.comp (unpair.comp snd)
    have hcF : Primrec fun q : Q × ℕ ↦
        tryCompApprox (q.1.1.1, q.1.2.1, q.2.unpair.1) q.2.unpair.2 :=
      primrec₂_tryCompApprox.comp
        ((fst.comp (fst.comp fst)).pair ((fst.comp (snd.comp fst)).pair hm)) hs
    have hcE : Primrec fun q : Q × ℕ ↦
        tryCompApprox (q.1.1.1, q.1.1.2, q.2.unpair.1) q.2.unpair.2 :=
      primrec₂_tryCompApprox.comp
        ((fst.comp (fst.comp fst)).pair ((snd.comp (fst.comp fst)).pair hm)) hs
    have hopt : Primrec fun q : Q × ℕ ↦
        ((tryCompApprox (q.1.1.1, q.1.2.1, q.2.unpair.1) q.2.unpair.2).bind fun kF ↦
          (tryCompApprox (q.1.1.1, q.1.1.2, q.2.unpair.1) q.2.unpair.2).map fun kE ↦
            decide (kF ≤ kE)).getD false :=
      option_getD.comp (option_bind hcF (option_map (hcE.comp fst)
        (nat_le.comp (snd.comp fst) snd).decide.to₂).to₂) (const false)
    exact (Primrec.and.comp (nat_le.comp (snd.comp (snd.comp fst)) hm).decide hopt).of_eq
      fun _ ↦ rfl

private lemma sepmaxCmpBool_eq_true
    (q : (NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ)) (t : ℕ) :
    sepmaxCmpBool (q, t) = true ↔
      ∃ kF kE : ℕ, q.2.2 ≤ t.unpair.1 ∧
        tryCompApprox (q.1.1, q.2.1, t.unpair.1) t.unpair.2 = some kF ∧
        tryCompApprox (q.1.1, q.1.2, t.unpair.1) t.unpair.2 = some kE ∧ kF ≤ kE := by
  dsimp only [sepmaxCmpBool]
  rcases hF : tryCompApprox (q.1.1, q.2.1, t.unpair.1) t.unpair.2 with _ | kF
  · simp
  · rcases hE : tryCompApprox (q.1.1, q.1.2, t.unpair.1) t.unpair.2 with _ | kE <;> simp

/-- `sepmaxUniformPred` belongs to `Π₂⁰`. -/
theorem isPi_empty_two_sepmaxUniform : IsPi ∅ 2 sepmaxUniformPred := by
  have hP1 : IsPi ∅ 1 (fun p : NatGraphCode × Sym2NatFinset ↦ ∀ e ∈ p.2, ∀ s b,
      tryEdge (p.1, s) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2) = some b →
        b = true) := by
    refine isPi_succ_iff.mpr ⟨fun q ↦ sepmaxEdgeBool q = true,
      isSigma_zero_iff.mpr ⟨sepmaxEdgeBool, primrec_sepmaxEdgeBool.computableIn, fun _ ↦ Iff.rfl⟩,
      fun p ↦ ?_⟩
    simp only [sepmaxEdgeBool, List.all_eq_true, mem_finsetToList]
    refine ⟨fun h t e he ↦ ?_, fun h e he s b hb ↦ by simpa [hb] using h s e he⟩
    cases hb : tryEdge (p.1, t) (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2)
    exacts [rfl, h e he t _ hb]
  let R : (NatGraphCode × Sym2NatFinset) × (Sym2NatFinset × ℕ) → Prop := fun q ↦
    ∃ m s kF kE : ℕ, q.2.2 ≤ m ∧ tryCompApprox (q.1.1, q.2.1, m) s = some kF ∧
      tryCompApprox (q.1.1, q.1.2, m) s = some kE ∧ kF ≤ kE
  have hR : IsSigma ∅ 1 R := by
    refine isSigma_succ_iff.mpr ⟨fun z ↦ sepmaxCmpBool z = true, isPi_zero_iff.mpr
      (isSigma_zero_iff.mpr ⟨sepmaxCmpBool, primrec_sepmaxCmpBool.computableIn, fun _ ↦ Iff.rfl⟩),
      fun q ↦ ⟨fun ⟨m, s, kF, kE, hm, hF, hE, hk⟩ ↦ ⟨Nat.pair m s,
        (sepmaxCmpBool_eq_true q (Nat.pair m s)).mpr
          ⟨kF, kE, by simpa using hm, by simpa using hF, by simpa using hE, hk⟩⟩,
        fun ⟨t, ht⟩ ↦ ?_⟩⟩
    obtain ⟨kF, kE, hm, hF, hE, hk⟩ := (sepmaxCmpBool_eq_true q t).mp ht
    exact ⟨t.unpair.1, t.unpair.2, kF, kE, hm, hF, hE, hk⟩
  have hg : Computable (fun q : (NatGraphCode × Sym2NatFinset) × ℕ ↦
      (q.1, Denumerable.ofNat (Sym2NatFinset × ℕ) q.2)) :=
    Computable.fst.pair ((Primrec.ofNat (Sym2NatFinset × ℕ)).to_comp.comp Computable.snd)
  have hP2 : IsPi ∅ 2 (fun p : NatGraphCode × Sym2NatFinset ↦
      ∀ F : Sym2NatFinset, ∀ n : ℕ, ∃ m s kF kE : ℕ, n ≤ m ∧
        tryCompApprox (p.1, F, m) s = some kF ∧
        tryCompApprox (p.1, p.2, m) s = some kE ∧ kF ≤ kE) := by
    refine (isPi_succ_iff.mpr ⟨_, hR.preimage hg.computableIn, fun _ ↦ Iff.rfl⟩).of_eq
      fun p ↦ ⟨fun h F n ↦ ?_, fun h u ↦ h _ _⟩
    have heq := h (@Encodable.encode (Sym2NatFinset × ℕ) Denumerable.toEncodable (F, n))
    dsimp only [R] at heq
    rwa [@Denumerable.ofNat_encode (Sym2NatFinset × ℕ) _ (F, n)] at heq
  exact ((hP1.of_le (by decide)).and hP2).of_eq fun p ↦ (sepmaxUniformPred_def p).symm

private lemma tryCompApprox_exists_pair {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (F E : Sym2NatFinset) (m : ℕ) :
    ∃ s kF kE : ℕ, tryCompApprox (c, F, m) s = some kF ∧ tryCompApprox (c, E, m) s = some kE := by
  have hloc := ((realizesCode_def c G).mp hc).2.2.2
  have hne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  let FF := (F : Set (Sym2 ℕ)) ∩ E(G.toGraph)
  let FE := (E : Set (Sym2 ℕ)) ∩ E(G.toGraph)
  let _ : (delSG G ∅).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc ∅ u).fintype
  let _ : (delSG G FF).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc FF u).fintype
  let _ : (delSG G FE).LocallyFinite := fun u ↦ (delSG_finite_neighborSet hloc FE u).fintype
  let U0 : Set ℕ := ⋃ (hv : sInf G.verts ∈ DelV G ∅),
    Subtype.val '' (delSG G ∅).metricBall ⟨sInf G.verts, hv⟩ (m + 1)
  let UF : Set ℕ := ⋃ v ∈ incidentVerts G F, ⋃ (hv : v ∈ DelV G FF),
    Subtype.val '' (delSG G FF).metricBall ⟨v, hv⟩ (m + 1)
  let UE : Set ℕ := ⋃ v ∈ incidentVerts G E, ⋃ (hv : v ∈ DelV G FE),
    Subtype.val '' (delSG G FE).metricBall ⟨v, hv⟩ (m + 1)
  have hU0 : U0.Finite := Set.finite_iUnion fun _ ↦ ((delSG G ∅).finite_metricBall _ _).image _
  have hUF : UF.Finite := (finite_incidentVerts F.finite_toSet).biUnion fun _ _ ↦
    Set.finite_iUnion fun hv ↦ ((delSG G FF).finite_metricBall ⟨_, hv⟩ _).image _
  have hUE : UE.Finite := (finite_incidentVerts E.finite_toSet).biUnion fun _ _ ↦
    Set.finite_iUnion fun hv ↦ ((delSG G FE).finite_metricBall ⟨_, hv⟩ _).image _
  obtain ⟨B, s, hcr, hcov, hFEB⟩ :=
    exists_codeReady_covering hc ((U0 ∪ UF) ∪ UE) ((hU0.union hUF).union hUE) (F ∪ E)
  obtain ⟨eLF, heLF⟩ :=
    tryFilterEdges_ready hcr fun e he v hv ↦ hFEB e (Finset.mem_union_left _ he) v hv
  obtain ⟨eLE, heLE⟩ :=
    tryFilterEdges_ready hcr fun e he v hv ↦ hFEB e (Finset.mem_union_right _ he) v hv
  have hcov0 : ∀ u : DelV G ∅, (delSG G ∅).edist ⟨sInf G.verts,
      mem_delVerts.mpr (Nat.sInf_mem hne)⟩ u ≤ m + 1 →
      u.1 < B ∧ ∀ w, G.graph.Adj u.1 w → w < B :=
    fun u hu ↦ hcov u.1 (.inl (.inl (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
  have hinf : sInf G.verts < B :=
    (hcov0 ⟨sInf G.verts, mem_delVerts.mpr (Nat.sInf_mem hne)⟩ (by simp)).1
  obtain ⟨kF, hkF⟩ := tryCompApproxList_ready hc hne hcr (tryFilterEdges_eq_some hc heLF) hinf
    hcov0 fun v hv u hu ↦ hcov u.1 (.inl (.inr (mem_biUnion hv (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩))))
  obtain ⟨kE, hkE⟩ := tryCompApproxList_ready hc hne hcr (tryFilterEdges_eq_some hc heLE) hinf
    hcov0 fun v hv u hu ↦ hcov u.1 (.inr (mem_biUnion hv (mem_iUnion.mpr ⟨_, ⟨u, hu, rfl⟩⟩)))
  exact ⟨s, kF, kE, by rw [tryCompApprox_def, heLF, Option.bind_some, hkF],
    by rw [tryCompApprox_def, heLE, Option.bind_some, hkE]⟩

/-- For any connected graph `G` realized by `c`, `sepmaxUniformPred (c, E)` coincides with
`(E : Set (Sym2 ℕ)) ∈ G.sepmax`. -/
theorem sepmaxUniformPred_iff_mem_sepmax {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (E : Sym2NatFinset) :
    sepmaxUniformPred (c, E) ↔ (E : Set (Sym2 ℕ)) ∈ G.sepmax := by
  have hloc := ((realizesCode_def c G).mp hc).2.2.2
  rw [sepmaxUniformPred_def, SubNatSimpleGraph.sepmax_def, Graph.mem_sepmaxSet_iff,
    ← SubNatSimpleGraph.ends_def]
  have hcomp_iff : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) →
      (G.toGraph.infCompCount (E : Set (Sym2 ℕ)) = G.ends ↔
        ∀ F : Sym2NatFinset, G.comp (F : Set (Sym2 ℕ)) ≤ G.comp (E : Set (Sym2 ℕ))) := by
    intro _
    rw [SubNatSimpleGraph.ends_def]
    refine ⟨fun heq F ↦ ?_, fun hle ↦ le_antisymm
      (G.toGraph.infCompCount_le_edgeEndCount E.finite_toSet)
      (Graph.edgeEndCount_le_iff.mpr fun S hSE hSfin ↦ ?_)⟩
    · have h1 := hconn.cast_compCountNat_eq F.finite_toSet
      have h2 := hconn.cast_compCountNat_eq E.finite_toSet
      rw [← G.comp_def] at h1 h2
      have hle' := (h1 ▸ G.toGraph.infCompCount_le_edgeEndCount F.finite_toSet).trans_eq
        (heq.symm.trans h2.symm)
      exact_mod_cast hle'
    · let F : Sym2NatFinset := hSfin.toFinset
      have h1 := hconn.cast_compCountNat_eq F.finite_toSet
      have h2 := hconn.cast_compCountNat_eq E.finite_toSet
      rw [← G.comp_def] at h1 h2
      have hFE : (G.comp (F : Set (Sym2 ℕ)) : ℕ∞) ≤ (G.comp (E : Set (Sym2 ℕ)) : ℕ∞) := by
        exact_mod_cast hle F
      have hle' : G.toGraph.infCompCount (F : Set (Sym2 ℕ)) ≤
          G.toGraph.infCompCount (E : Set (Sym2 ℕ)) := h1.symm.trans_le (hFE.trans_eq h2)
      simpa [F] using hle'
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, _, h2⟩ ↦ ⟨fun e he _ _ hb ↦ ?_, fun F n ↦ ?_⟩⟩
  · have hsub : (E : Set (Sym2 ℕ)) ⊆ E(G.toGraph) := fun e he ↦ by
      obtain ⟨_, hy, hiff⟩ := ((realizesCode_def c G).mp hc).2.1
        (sym2NatEquiv e).1 ((sym2NatEquiv e).1 + (sym2NatEquiv e).2)
      obtain ⟨s, hs⟩ := Nat.Partrec.Code.evaln_complete.mp hy
      rw [← sym2NatEquiv_eta e, G.edgeSet_toGraph, SimpleGraph.mem_edgeSet]
      exact hiff.mp (decide_eq_true_eq.mp (h1 e he s _ (by rw [tryEdge_def, hs]; rfl)))
    refine ⟨hsub, E.finite_toSet, (hcomp_iff hsub).mpr fun F ↦ ?_⟩
    obtain ⟨NF, hNF⟩ := exists_compApprox_eq_comp hconn hloc F
    obtain ⟨NE, hNE⟩ := exists_compApprox_eq_comp hconn hloc E
    obtain ⟨m, s, kF, kE, hm, hkF, hkE, hle⟩ := h2 F (max NF NE)
    have hmF : NF ≤ m := (le_max_left _ _).trans hm
    have hmE : NE ≤ m := (le_max_right _ _).trans hm
    rw [← hNF m hmF, ← hNE m hmE, ← tryCompApprox_eq_some hc hkF, ← tryCompApprox_eq_some hc hkE]
    exact hle
  · dsimp only at hb ⊢
    rw [tryEdge_eq_some hc hb, ← SimpleGraph.mem_edgeSet, ← G.edgeSet_toGraph, sym2NatEquiv_eta e]
    exact h1 he
  · have hcomp : G.comp (F : Set (Sym2 ℕ)) ≤ G.comp (E : Set (Sym2 ℕ)) := (hcomp_iff h1).mp h2 F
    obtain ⟨NF, hNF⟩ := exists_compApprox_eq_comp hconn hloc F
    obtain ⟨NE, hNE⟩ := exists_compApprox_eq_comp hconn hloc E
    let m := max n (max NF NE)
    obtain ⟨s, kF, kE, hkF, hkE⟩ := tryCompApprox_exists_pair hc hconn F E m
    refine ⟨m, s, kF, kE, le_max_left _ _, hkF, hkE, ?_⟩
    rw [tryCompApprox_eq_some hc hkF, tryCompApprox_eq_some hc hkE,
      hNF m ((le_max_left _ _).trans (le_max_right _ _)),
      hNE m ((le_max_right _ _).trans (le_max_right _ _))]
    exact hcomp

/-- Determining whether `(E : Set (Sym2 ℕ)) ∈ G.sepmax` uniformly in `(c, E)` is `Π₂⁰`-complete. -/
theorem isPiManyOneComplete_sepmaxUniform :
    Computability.IsPiManyOneComplete ∅ 2 sepmaxUniformPred := by
  obtain ⟨code, hcode, hreal⟩ :=
    isUniformlyHighlyComputable_cycleGraphAttach.exists_computable_code
  refine Computability.isPiManyOneComplete_infiniteDomIndexSet.of_manyOneReducible
    isPi_empty_two_sepmaxUniform
    ⟨fun e ↦ (code e, {cycleAttachEdge}), hcode.pair (Computable.const {cycleAttachEdge}), ?_⟩
  intro e
  dsimp only
  rw [← cycleAttachEdge_mem_sepmax_iff e]
  simpa using (sepmaxUniformPred_iff_mem_sepmax (hreal e)
    (connected_cycleGraphAttach e) {cycleAttachEdge}).symm

/-- Any selector `f : NatGraphCode → Sym2NatFinset` returning an element of `G.sepmax` on every
connected highly computable graph `G` with `G.sepmax.Nonempty` computes `(Set.jump^[2] ∅)`. -/
theorem iterate_jump_two_turingReducible_of_sepmax_selector
    {f : NatGraphCode → Sym2NatFinset}
    (hf : ∀ (c : NatGraphCode) (G : SubNatSimpleGraph), RealizesCode c G →
      G.toGraph.Connected → IsHighlyComputable G → G.sepmax.Nonempty →
      (f c : Set (Sym2 ℕ)) ∈ G.sepmax) :
    (Set.jump^[2] (∅ : Set ℕ)).oracle ≤ᵀ (graphSelectorOracle f : ℕ →. ℕ) := by
  let O : ℕ →. ℕ := (graphSelectorOracle f : ℕ →. ℕ)
  have hdiag : Nat.Partrec.diagonalHaltingSet.oracle ≤ᵀ O := by
    refine diagonalHaltingSet_turingReducible_of_tailTree_sep fun c e hc ↦ ?_
    have h2 : (tailTree e).ends = 2 := ends_tailTree_eq_two e
    have hnon : (tailTree e).sepmax.Nonempty :=
      exists_mem_sepmax_of_ends_lt_top (by rw [h2]; exact ENat.natCast_lt_top 2)
    have hsub : (tailTree e).sepmax ⊆ (tailTree e).sep :=
      sepmax_subset_sep_of_one_lt_ends (by rw [h2]; decide)
    exact hsub (hf c (tailTree e) hc (connected_tailTree e)
      (isHighlyComputable_of_uniform isUniformlyHighlyComputable_tailTree e) hnon)
  have hj1 : (∅ : Set ℕ).jump.oracle ≤ᵀ O :=
    (Set.oneOneEquiv_diagonalHaltingSet_jump_empty.2.to_many_one.turingReducible_oracle).trans
      hdiag
  obtain ⟨codeCyc, hcodeCyc, hrealCyc⟩ :=
    isUniformlyHighlyComputable_cycleGraph.exists_computable_code
  have hnotSep : IsSigma ∅ 1 (fun p : NatGraphCode × Sym2NatFinset ↦ ¬ sepUniformPred p) :=
    isSigma_not_iff.mpr isPi_empty_one_sepUniform
  obtain ⟨hred, hhcomp, hhiff⟩ := isSigma_one_iff_manyOneReducible_jump.mp hnotSep
  have hg : ComputableIn {O} (fun e : ℕ ↦ hred (codeCyc e, f (codeCyc e))) :=
    hhcomp.computableIn.comp (hcodeCyc.computableIn.pair
      ((computableIn_of_graphSelectorOracle f).comp hcodeCyc.computableIn))
  have hinf_red : Computability.infiniteDomIndexSet.oracle ≤ᵀ O := by
    have hind_j1 : ComputableIn {O} ((∅ : Set ℕ).jump.indicator (1 : ℕ → ℕ)) :=
      (Set.computableIn_indicator (∅ : Set ℕ).jump).mono_oracle hj1
    refine (Set.turingReducible_iff_computableIn_indicator _ _).mpr
      (RecursiveIn.of_eq (hind_j1.comp hg) fun e ↦ congrArg Part.some ?_)
    have hmem_smax : ((f (codeCyc e) : Sym2NatFinset) : Set (Sym2 ℕ)) ∈ (cycleGraph e).sepmax := by
      have hlt : (cycleGraph e).ends < ⊤ := by
        rcases ends_cycleGraph_eq_one_or_two e with h | h <;> rw [h]
        · exact ENat.one_lt_top
        · exact ENat.natCast_lt_top 2
      exact hf (codeCyc e) (cycleGraph e) (hrealCyc e) (connected_cycleGraph e)
        (isHighlyComputable_of_uniform isUniformlyHighlyComputable_cycleGraph e)
        (exists_mem_sepmax_of_ends_lt_top hlt)
    have hiff_end : (cycleGraph e).ends = 1 ↔ ¬ sepUniformPred (codeCyc e, f (codeCyc e)) := by
      rw [sepUniformPred_iff_mem_sep (hrealCyc e) (connected_cycleGraph e) (f (codeCyc e))]
      refine ⟨fun h1 hmem ↦ ?_, fun hnot ↦ ?_⟩
      · rw [sep_eq_empty_of_ends_eq_one h1] at hmem
        exact hmem
      · rcases ends_cycleGraph_eq_one_or_two e with h1 | h2
        · exact h1
        · exact absurd (sepmax_subset_sep_of_one_lt_ends (by rw [h2]; decide) hmem_smax) hnot
    have heqv : e ∈ Computability.infiniteDomIndexSet ↔
        hred (codeCyc e, f (codeCyc e)) ∈ (∅ : Set ℕ).jump := by
      rw [← ends_cycleGraph_eq_one_iff e, hiff_end]
      exact hhiff (codeCyc e, f (codeCyc e))
    by_cases he : e ∈ Computability.infiniteDomIndexSet
    · simp [he, heqv.mp he]
    · simp [he, mt heqv.mpr he]
  have hj2_equiv : ManyOneEquiv (· ∈ (Set.jump^[2] (∅ : Set ℕ))ᶜ)
      (· ∈ Computability.infiniteDomIndexSet) :=
    (Computability.isPiManyOneComplete_compl_iterate_jump ∅ 1).manyOneEquiv
      Computability.isPiManyOneComplete_infiniteDomIndexSet
  have hc_red : (Set.jump^[2] (∅ : Set ℕ)).oracle ≤ᵀ (Set.jump^[2] (∅ : Set ℕ))ᶜ.oracle := by
    simpa only [compl_compl] using Set.turingReducible_compl (Set.jump^[2] (∅ : Set ℕ))ᶜ
  exact hc_red.trans (hj2_equiv.1.turingReducible_oracle.trans hinf_red)

/-- Any selector `f : NatGraphCode → Sym2NatFinset` returning an element of `G.sepmax` on every
connected highly computable graph `G` with `G.sepmax.Nonempty` computes `(∅ : Set ℕ).jump.jump`. -/
theorem jump_jump_empty_turingReducible_of_sepmax_selector
    {f : NatGraphCode → Sym2NatFinset}
    (hf : ∀ (c : NatGraphCode) (G : SubNatSimpleGraph), RealizesCode c G →
      G.toGraph.Connected → IsHighlyComputable G → G.sepmax.Nonempty →
      (f c : Set (Sym2 ℕ)) ∈ G.sepmax) :
    (∅ : Set ℕ).jump.jump.oracle ≤ᵀ (graphSelectorOracle f : ℕ →. ℕ) :=
  iterate_jump_two_turingReducible_of_sepmax_selector hf

/-- Uniform `Π₂⁰` predicate deciding `G.ends ≤ k` from a graph code `c : NatGraphCode`. -/
def endsAtMostUniformPred (k : ℕ) (c : NatGraphCode) : Prop :=
  ∀ E : Sym2NatFinset, ∃ n s m : ℕ, tryCompApprox (c, E, n) s = some m ∧ m ≤ k

/-- Definitional unfolding of `endsAtMostUniformPred`. -/
theorem endsAtMostUniformPred_def (k : ℕ) (c : NatGraphCode) :
    endsAtMostUniformPred k c ↔
      ∀ E : Sym2NatFinset, ∃ n s m : ℕ, tryCompApprox (c, E, n) s = some m ∧ m ≤ k :=
  Iff.rfl

private def endsAtMostStepBool (k : ℕ) (q : (NatGraphCode × Sym2NatFinset) × ℕ) : Bool :=
  ((tryCompApprox (q.1.1, q.1.2, q.2.unpair.1) q.2.unpair.2).map fun m ↦ decide (m ≤ k)).getD false

private lemma primrec_endsAtMostStepBool (k : ℕ) : Primrec (endsAtMostStepBool k) := by
  open Primrec in
  · exact option_getD.comp (option_map (primrec₂_tryCompApprox.comp
      ((fst.comp fst).pair ((snd.comp fst).pair (fst.comp (unpair.comp snd))))
      (snd.comp (unpair.comp snd))) (nat_le.comp snd (const k)).decide.to₂) (const false)

/-- For every `k : ℕ`, `endsAtMostUniformPred k` belongs to `Π₂⁰`. -/
theorem isPi_empty_two_endsAtMostUniform (k : ℕ) : IsPi ∅ 2 (endsAtMostUniformPred k) := by
  let R : NatGraphCode × Sym2NatFinset → Prop := fun p ↦
    ∃ n s m : ℕ, tryCompApprox (p.1, p.2, n) s = some m ∧ m ≤ k
  have hR : IsSigma ∅ 1 R := by
    refine isSigma_succ_iff.mpr ⟨fun q ↦ endsAtMostStepBool k q = true, isPi_zero_iff.mpr
      (isSigma_zero_iff.mpr ⟨endsAtMostStepBool k, (primrec_endsAtMostStepBool k).computableIn,
        fun _ ↦ Iff.rfl⟩), fun p ↦ ⟨fun ⟨n, s, m, hsm, hmk⟩ ↦ ⟨Nat.pair n s, by
        simp [endsAtMostStepBool, hsm, hmk]⟩, fun ⟨t, ht⟩ ↦ ?_⟩⟩
    rcases hsm : tryCompApprox (p.1, p.2, t.unpair.1) t.unpair.2 with _ | m
    · simp [endsAtMostStepBool, hsm] at ht
    · simp only [endsAtMostStepBool, hsm, Option.map_some, Option.getD_some,
        decide_eq_true_eq] at ht
      exact ⟨t.unpair.1, t.unpair.2, m, hsm, ht⟩
  have hg : Computable (fun q : NatGraphCode × ℕ ↦ (q.1, Denumerable.ofNat Sym2NatFinset q.2)) :=
    Computable.fst.pair ((Primrec.ofNat Sym2NatFinset).to_comp.comp Computable.snd)
  refine (isPi_succ_iff.mpr ⟨_, hR.preimage hg.computableIn, fun _ ↦ Iff.rfl⟩).of_eq
    fun c ↦ ⟨fun h E ↦ ?_, fun h u ↦ h _⟩
  have heq := h (@Encodable.encode Sym2NatFinset Denumerable.toEncodable E)
  dsimp only [R] at heq
  rwa [@Denumerable.ofNat_encode Sym2NatFinset _ E] at heq

/-- For any connected graph `G` realized by `c`, `endsAtMostUniformPred k c` holds if and only if
`G.ends ≤ k`. -/
theorem endsAtMostUniformPred_iff {c : NatGraphCode} {G : SubNatSimpleGraph}
    (hc : RealizesCode c G) (hconn : G.toGraph.Connected) (k : ℕ) :
    endsAtMostUniformPred k c ↔ G.ends ≤ k := by
  have hloc := ((realizesCode_def c G).mp hc).2.2.2
  have hne : G.verts.Nonempty := G.vertexSet_toGraph ▸ hconn.nonempty
  rw [endsAtMostUniformPred_def, SubNatSimpleGraph.ends_def]
  refine ⟨fun h ↦ Graph.edgeEndCount_le_iff.mpr fun F _ hFfin ↦ ?_, fun hk E ↦ ?_⟩
  · let E : Sym2NatFinset := hFfin.toFinset
    obtain ⟨n, s, m, hsm, hmk⟩ := h E
    have hcomp : G.comp (E : Set (Sym2 ℕ)) ≤ m :=
      (tryCompApprox_eq_some hc hsm) ▸ comp_le_compApprox hconn hloc n E
    have hcast := hconn.cast_compCountNat_eq E.finite_toSet
    rw [← G.comp_def] at hcast
    have hle' : (G.comp (E : Set (Sym2 ℕ)) : ℕ∞) ≤ (k : ℕ∞) := by exact_mod_cast hcomp.trans hmk
    simpa [E] using hcast.symm.trans_le hle'
  · have hle : G.toGraph.infCompCount (E : Set (Sym2 ℕ)) ≤ (k : ℕ∞) :=
      (G.toGraph.infCompCount_le_edgeEndCount E.finite_toSet).trans hk
    have hcast := hconn.cast_compCountNat_eq E.finite_toSet
    rw [← G.comp_def] at hcast
    have hcomp : G.comp (E : Set (Sym2 ℕ)) ≤ k := Nat.cast_le.mp (hcast.trans_le hle)
    obtain ⟨n, hn⟩ := exists_compApprox_eq_comp hconn hloc E
    obtain ⟨s, m, hsm⟩ := tryCompApprox_exists hc hne E n
    exact ⟨n, s, m, hsm, by rwa [tryCompApprox_eq_some hc hsm, hn n le_rfl]⟩

/-- For every `k ≥ 1`, determining whether a connected highly computable graph has at most `k` ends
is `Π₂⁰`-complete. -/
theorem isPiManyOneComplete_endsAtMostUniform (k : ℕ) (hk : 1 ≤ k) :
    Computability.IsPiManyOneComplete ∅ 2 (endsAtMostUniformPred k) := by
  obtain ⟨code, hcode, hreal⟩ :=
    (isUniformlyHighlyComputable_cycleGraphWithRays k hk).exists_computable_code
  refine Computability.isPiManyOneComplete_infiniteDomIndexSet.of_manyOneReducible
    (isPi_empty_two_endsAtMostUniform k) ⟨code, hcode, ?_⟩
  intro e; dsimp only; rw [← ends_cycleGraphWithRays_le_iff k hk e]
  exact (endsAtMostUniformPred_iff (hreal e) (connected_cycleGraphWithRays k hk e) k).symm

end UniformSepmaxAndEnds

end Papers.arxiv_2409_03113

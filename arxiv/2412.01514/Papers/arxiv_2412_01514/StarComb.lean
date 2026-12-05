module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.StarComb

/-!
# Directed Star-Comb Lemma (`\label{lem:StarComb}`)

Paper-scoped recall of Lemma `\label{lem:StarComb}` (Section 2, lines 279–296) of Matthias Hamann
and Karl Heuer, *"An end degree for digraphs"* (`arXiv:2412.01514v2`), instantiated from the
general digraph theorem in `PaperLib.Combinatorics.Digraph.StarComb`.

## Main declarations

- `Papers.«arxiv-2412.01514».lem_starComb`:
  Out-version of the directed Star-Comb Lemma (`\label{lem:StarComb}`).
- `Papers.«arxiv-2412.01514».lem_starComb_in`:
  Dual in-version of the directed Star-Comb Lemma.
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph

section StarCombRecall
variable {V : Type*}

/-- **Lemma `\label{lem:StarComb}`** (`End-degree_arx_v2.tex`, lines 279–296): Let `D` be a
digraph, `x ∈ V(D)`, and `U ⊆ V(D)` be infinite such that there exists an `x`--`u` dipath for every
`u ∈ U`. Then `D` contains either an out-comb rooted at `x` with all its teeth in `U`, or a
subdivided infinite out-star with all its leaves in `U`. -/
theorem lem_starComb (D : Digraph V) {x : V} {U : Set V}
    (hU : U.Infinite) (hreach : ∀ u ∈ U, Nonempty (TauCeti.ArrowWalk D.AdjHom x u)) :
    (∃ (C : Subgraph D) (T : Set V), T ⊆ U ∧ C.IsOutComb x T) ∨
      (∃ (S : Subgraph D) (c : V) (L : Set V), L ⊆ U ∧ S.IsSubdividedInfiniteOutStar c L) :=
  Digraph.exists_outComb_or_subdividedOutStar D hU hreach

/-- Dual in-version of Lemma `\label{lem:StarComb}`: if `U` is infinite and every `u ∈ U` reaches
`x`, then `D` contains either an in-comb rooted at `x` with teeth in `U`, or a subdivided infinite
in-star with leaves in `U`. -/
theorem lem_starComb_in (D : Digraph V) {x : V} {U : Set V}
    (hU : U.Infinite) (hreach : ∀ u ∈ U, Nonempty (TauCeti.ArrowWalk D.AdjHom u x)) :
    (∃ (C : Subgraph D) (T : Set V), T ⊆ U ∧ C.IsInComb x T) ∨
      (∃ (S : Subgraph D) (c : V) (L : Set V), L ⊆ U ∧ S.IsSubdividedInfiniteInStar c L) :=
  Digraph.exists_inComb_or_subdividedInStar D hU hreach

end StarCombRecall

end Papers.arxiv_2412_01514

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliette Favereau, Mathieu Hoyrup, "Local
   generation of tilings: the even bicolor Wang tilesets", arXiv:2411.08939,
   https://arxiv.org/abs/2411.08939. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08939.LatticeAndShifts
public import Papers.arxiv_2411_08939.Mixing
public import Papers.arxiv_2411_08939.LocalGeneration

/-!
# Foundational Symbolic Dynamics, Mixing, and Local Generation Exports

This module re-exports the foundational symbolic dynamics definitions and results on `ℤ^d`
subshifts, Wang tilings, dynamical mixing properties, and local generation classes `L^0` and `L^1`
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_08939.Zd`, `wangSubshift`, `IsStronglyIrreducible`, `IsMixing`,
  `IsWeaklyMixing`, `IsTransitive`, `IsRNarrow`, `InL0`, `InL1`, `inL0_ssubset_inL1`: re-exported
  from `LatticeAndShifts`, `Mixing`, and `LocalGeneration`.

## Source correspondence

* `arXiv:2411.08939` (`content2.tex`, Sections 2.1–2.4): complete re-export of Section 2.1–2.4
  definitions and propositions.

## Formalization Notes

None.
-/

@[expose] public section

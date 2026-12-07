# Formalization of `arXiv:2405.10308`

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Efficient Implementation of an Abstract Domain of Quantified First-Order Formulas*
- **Author(s)**: Eden Frenkel, Tej Chajed, Oded Padon, Sharon Shoham
- **Copyright**: Copyright © 2024 Eden Frenkel, Tej Chajed, Oded Padon, Sharon Shoham (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.10308 (`arXiv:2405.10308v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical framework of *Efficient Implementation of an Abstract Domain of Quantified First-Order Formulas* (`arXiv:2405.10308v4`, Sections 2–6.1) in Lean 4 on top of Mathlib's first-order logic (`FirstOrder.Language`, `FirstOrder.Language.Formula`, `FirstOrder.Language.BoundedFormula.relabelEquiv`), group permutation (`Equiv.Perm.ofSubtype`), order/antichain (`IsAntichain`, `Finset.sort`, `List.mergeSort`), and abstract interpretation (`GaloisConnection`, `OrderHom.lfp`) libraries.

Every definition, theorem, corollary, algorithm correctness claim, `LSet` filter invariant, abstract-domain fixpoint property, and concrete worked example in the paper is formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one boundary-case refinement for the empty-weakening edge case of homogeneous conjunction `∧_ω[L]` in Theorem 4 (detailed in `## Formalization Notes`).

## Modules

- `Papers/arxiv_2405_10308/Defs.lean` — Finite nonempty first-order states (`FOState`), bounded first-order languages (Definition 1, `BoundedLang`), bottom elements (`bot`), variable-permutation actions (`permAct`), semantics (`Realize`), and faithful translation into Mathlib's `FirstOrder.Language.Formula` (`toFormula`, `realize_toFormula`).
- `Papers/arxiv_2405_10308/Subsumption.lean` — Syntactic subsumption `⊑_L` (Definition 2, `Subsumes`), subsumption-equivalence (`SubsumesEquiv`), permutation equivariance, and Theorem 1 (`thm_subsumption`: preorder and entailment soundness).
- `Papers/arxiv_2405_10308/OrderHelpers.lean` — Linear-order combinators (`liftLinearOrder`, `lexProdLinearOrder`, `rlexLinearOrder`, `andLexLinearOrder`) and combinatorial lemmas (`rlexLE_of_inj_le`, `andLexLE_of_subsumes_antichain`).
- `Papers/arxiv_2405_10308/Canonicalization.lean` — Mutual canonicalization `c_L` and total order `≤_L` (Definition 3, `canon`, `totalLinearOrder`), Theorem 2 (`thm_canonicalization`), finiteness of canonical forms (`finite_canonSet`), Corollary 1 (`cor_canon_le_of_subsumes`), set representation `R_F` (Definition 4, `setRepr`), Theorem 3 (`thm_representation`), and Corollary 2 (`cor_antichain`).
- `Papers/arxiv_2405_10308/Weaken.lean` — The weaken operator `W_L` (Definition 5, `weaken`), recursive implementation across all 8 language constructors (Theorem 4, `weaken_of_realize` through `weaken_existsForallQ_all`), set-level weakening and join (Theorem 5 `thm_weakenjoin`, Corollary 3 `cor_weakenjoinset`, Corollary 4 `cor_abstraction_set_of_states`), Algorithm 1 correctness (`weakenSetAlg_eq_weakenSet`), and the boundary-case counterexample (`weaken_andOmega_empty_counterexample`).
- `Papers/arxiv_2405_10308/LSetAndAbstractDomain.lean` — Recursive `LSet[L]` data structure with binary maps and `OrKTrie` (Section 5, `LSet`, `lsetUnsatFilter_eq`, `lsetSubsumingFilter_eq`, `lsetOfSet`), Galois connection `(α, γ)` (`galoisConnection_alpha_gamma`), transition systems and `lfp T^♯` strongest inductive invariant (`lfp_bestAbstractTrans_strongest_inductive_invariant`, `symbolicAbstraction_step_le_lfp`, `symbolicAbstraction_eq_lfp_of_no_cti`), Examples 1–2 (`ex_canon_forall_py`, `ex_weaken_bot`), and a joint non-vacuity witness (`joint_nonvacuity_all_constructors`).

## Main Formalized Results

All declarations below live in `namespace Papers.arxiv_2405_10308`.

| Paper item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Definition 1 (`def:lang`, L396–431) | `BoundedLang`, `BoundedLang.Form`, `BoundedLang.bot`, `BoundedLang.Realize`, `BoundedLang.realize_toFormula` |
| Example 1 (`ex:bounded-lang`, L451–454, L599–607) | `exLang`, `exBaseOrder`, `ex_not_subsumes_px_py`, `ex_subsumesEquiv_forall_px_py`, `ex_canon_forall_py` |
| Definition 2 (`def:subsumption`, L471–506) | `BoundedLang.Subsumes`, `BoundedLang.SubsumesEquiv` |
| Theorem 1 (`thm:subsumption`, L536–539) | `BoundedLang.thm_subsumption`, `BoundedLang.subsumes_refl`, `BoundedLang.subsumes_trans`, `BoundedLang.subsumes_entails` |
| Definition 3 (`def:canonicalization`, L584–591) | `BoundedLang.BaseOrder`, `BoundedLang.totalLinearOrder`, `BoundedLang.canon`, `BoundedLang.IsCanon` |
| Theorem 2 (`thm:canonicalization`, L616–625) | `BoundedLang.thm_canonicalization`, `BoundedLang.canon_equiv`, `BoundedLang.canon_eq_iff_subsumesEquiv`, `BoundedLang.totalLE_of_subsumes_on_canon` |
| Corollary 1 (L627–629) | `BoundedLang.cor_canon_le_of_subsumes` |
| Definition 4 (L643–645) | `BoundedLang.setRepr` |
| Theorem 3 (`thm:representation`, L659–664) | `BoundedLang.thm_representation`, `BoundedLang.setRepr_semEquiv`, `BoundedLang.upClose_setRepr` |
| Corollary 2 (`cor:antichain`, L666–669) | `BoundedLang.cor_antichain` |
| Definition 5 (`def:weaken-operator-lang`, L704–711) | `BoundedLang.weaken`, `BoundedLang.weaken_eq_minSubsumes_canon` |
| Theorem 4 (`thm:weaken-implementation`, L723–789) | `BoundedLang.weaken_of_realize`, `BoundedLang.weaken_base`, `BoundedLang.weaken_orBin`, `BoundedLang.weaken_andBin`, `BoundedLang.weaken_orK`, `BoundedLang.weaken_andOmega`, `BoundedLang.weaken_andOmega_of_nonempty`, `BoundedLang.weaken_existsQ`, `BoundedLang.weaken_forallQ`, `BoundedLang.weaken_existsForallQ_ex`, `BoundedLang.weaken_existsForallQ_all` |
| Example 2 (L812–826) | `exState`, `ex_weaken_bot` |
| Theorem 5 (`thm:weakenjoin`, L852–858) | `BoundedLang.thm_weakenjoin` |
| Corollary 3 (`thm:weakenjoinset`, L860–866) | `BoundedLang.cor_weakenjoinset` |
| Corollary 4 (L868–870) | `BoundedLang.cor_abstraction_set_of_states` |
| Algorithm 1 (`alg:weaken-set`, L876–898) | `BoundedLang.unsatFilter`, `BoundedLang.subsumingFilter`, `BoundedLang.not_subsumed_by_weakened_unsat`, `BoundedLang.weakenSetInsertLoop`, `BoundedLang.weakenSetAlg_eq_weakenSet` |
| Section 5 `LSet[L]` (`sec:datastructure`, L938–975) | `BoundedLang.LSet`, `OrKTrie`, `BoundedLang.lsetUnsatFilter_eq`, `BoundedLang.lsetSubsumingFilter_eq`, `BoundedLang.lsetOfSet` |
| Section 6.1 Abstract Domain & Symbolic Abstraction (L999–1023) | `BoundedLang.gamma`, `BoundedLang.galoisConnection_alpha_gamma`, `TransitionSystem`, `BoundedLang.bestAbstractTrans`, `BoundedLang.lfp_bestAbstractTrans_strongest_inductive_invariant`, `BoundedLang.cannot_prove_safety_of_lfp`, `BoundedLang.symbolicAbstraction_step_le_lfp`, `BoundedLang.symbolicAbstraction_eq_lfp_of_no_cti` |

## Formalization Notes

- **Empty-weakening boundary case for `∧_ω[L]` in Theorem 4 (`thm:weaken-implementation`, `main.tex:761-762, 803`, `arXiv:2405.10308v4`):**
  Definition 1 (`def:lang`, `main.tex:417, 444`) requires conjunct sequences in `∧_ω[L]` to have positive length (`n ≥ 1`), explicitly excluding the empty conjunction `⋀ ε`. In Theorem 4 (`main.tex:761-762`) and its explanation (`main.tex:803`), the paper states unconditionally that `W_{∧_ω[L]}(⋀ φ̄, s) = {⋀ ⟨min_{⊑_L}(⋃_i W_L(φ_i, s))⟩_{≤_L}}` ("always yields a singleton set"). However, when every conjunct `φ_i` has empty weakening `W_L(φ_i, s) = ∅`, the minimized union `M = min_{⊑_L}(⋃_i W_L(φ_i, s))` is empty and no empty conjunction exists in `∧_ω[L]`, so Definition 5 produces `W_{∧_ω[L]}(⋀ φ̄, s) = ∅` rather than a singleton.
  - **Counterexample (standard Lean axioms):** `Papers.arxiv_2405_10308.weaken_andOmega_empty_counterexample` constructs the finite `𝔖_V`-closed base language `A = {p(x), ¬p(x)}` over a unary predicate signature, `L = ∧_ω[L_A]`, the canonical formula `φ = ⋀ ⟨p(x)⟩ ∈ L`, and a finite nonempty two-element state `st` falsifying `p(x)`, proving `L.IsCanon bo φ`, `¬ L.Realize st φ`, and `L.weaken bo φ st = ∅`.
  - **Sharp formalization:** `Papers.arxiv_2405_10308.BoundedLang.weaken_andOmega` proves both branches: `W_{∧_ω[L]}(φ, st) = ∅` when `M = ∅`, and `W_{∧_ω[L]}(φ, st) = {⋀ ⟨M⟩_{≤_L}}` whenever `M` is nonempty (also isolated as `Papers.arxiv_2405_10308.BoundedLang.weaken_andOmega_of_nonempty`). Downstream results (Theorem 5, Corollaries 3–4, Algorithm 1, and Section 6.1) depend only on Definition 5 and hold unconditionally without change.

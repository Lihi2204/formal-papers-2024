# Notes on a Short-Cut to the Proof of the $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem (`arXiv:2402.14931v1`)

Lean 4 formalization of *Notes on a short-cut to the proof of the $\mathbf{M}_3$-$\mathbf{N}_5$ Theorem* by M. R. Emamy-K. and Gustavo A. Meléndez Ríos (`arXiv:2402.14931v1`).

## Formalization Notes

**Paper:** M. R. Emamy-K. and Gustavo A. Meléndez Ríos, *Notes on a short-cut to the proof of the $\mathbf{M}_3$-$\mathbf{N}_5$ Theorem*, `arXiv:2402.14931v1` (2024).

None.

## Source & Attribution

- **Title:** Notes on a short-cut to the proof of the $\mathbf{M}_3$-$\mathbf{N}_5$ Theorem
- **Authors:** M. R. Emamy-K. and Gustavo A. Meléndez Ríos (Department of Mathematics, University of Puerto Rico, Río Piedras)
- **Copyright:** Copyright © 2024 M. R. Emamy-K., Gustavo A. Meléndez Ríos (retained under CC BY 4.0)
- **Source:** https://arxiv.org/abs/2402.14931 (`arXiv:2402.14931v1`, dated February 22, 2024)
- **Source Paper License:** Creative Commons Attribution 4.0 International (`CC BY 4.0`), https://creativecommons.org/licenses/by/4.0/ (full legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties:** The original preprint is licensed "as-is" and without warranties or representations of any kind, as set forth in Section 5 (Disclaimer of Warranties and Limitation of Liability) of CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2402_14931.lean` and `Papers/arxiv_2402_14931/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2402.14931v1` by translating its definitions, lemmas, theorems, algebraic proof chains, and proof-length analyses into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, lemma, theorem, proof-sketch construction, equational derivation, and quantitative proof-length comparison in Sections 2–4 of `arXiv:2402.14931v1` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, zero megatheorems, and zero conditional conjecture hypotheses:

- **Section 2 (`Background`):** Formalizes the Connecting Lemma (Lemma 1), the half-way lemma (Lemma 2), the Dedekind–Birkhoff $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem for arbitrary lattices (Theorem 3, built on reusable sublattice characterizations in `PaperLib/Order/Lattice/ForbiddenSublattice.lean`), both five-element pentagon and diamond sublattice constructions from the proof sketch, and a concrete vector-subspace witness in $\mathrm{Sub}_{\mathbb{F}_2}(\mathbb{F}_2^2)$.
- **Section 3 (`ThreeProofs`):** Formalizes all three equational proofs of $u \land v = p$ in arbitrary modular lattices step-by-step (Proof 1: classical nine-line derivation from Davey–Priestley and Burris–Sankappanavar; Proof 2: six-line shortcut and its cyclic counterparts $v \land w = p$ and $w \land u = p$; Proof 3: seven-line dual-factoring shortcut).
- **Section 4 (`ProofLength`):**
  - *Proof Count Method (Subsection 4.1, Table 1):* Models parenthesized lattice expressions via `GroupedLatticeExpr` and display proof chains via `DisplayEquationalProof`, proves universal modular-lattice soundness onto Birkhoff's diamond elements (`DisplayEquationalProof.IsSound`), and computes the exact line, variable, operation, grouping, equality, and total symbol counts `(9, 57, 46, 72, 10, 185)`, `(6, 40, 32, 50, 7, 129)`, and `(7, 48, 39, 60, 8, 155)`.
  - *Proof Poset Method (Subsection 4.2, Definitions 4–5, Tables 2–3):* Proves all five modular-with-commutativity laws `M`, `M1`–`M4` in arbitrary modular lattices, defines a single-redex term-rewriting calculus (`RootRuleStep`, `SingleRuleStep`) over `LatticeTerm` with Connecting Lemma and modularity order conditions certified via Whitman's decision procedure `LatticeTerm.wLe`, proves universal semantic soundness across all modular lattices, and constructs cycle-free decomposed derivations (`decomposedProof1`, `decomposedProof2`, `decomposedProof3`) realizing finite bounded chain posets of lengths `32`, `29`, and `30` with the exact per-rule invocation counts of Table 3 (including `3` vs. `4` modular-law steps).
- **Section 5 (`Conclusion`):** Summarizes Sections 3–4 and records two informal open-ended prompts for future study (Problems 1 and 2, proposing symbol/rule weightings), which are qualitative research suggestions rather than formal theorems.

## Module Mapping

| Paper Section | Source Labels | Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Reusable $\mathbf{M}_3$–$\mathbf{N}_5$ foundations | — | `PaperLib/Order/Lattice/ForbiddenSublattice.lean` | `pentagonSublattice`, `pentagonSublatticeOrderIso`, `not_isModularLattice_iff_exists_sublattice_pentagonN5`, `birkhoffBot`, `birkhoffTop`, `birkhoffAtom₁`, `birkhoffAtom₂`, `birkhoffAtom₃`, `diamondSublattice`, `diamondSublatticeOrderIso`, `not_isDistribLattice_iff_exists_sublattice_pentagonN5_or_modularM` |
| §2.1 Preliminaries | `\label{ssec_prelim}`, `\label{half-lemma}` | `Papers/arxiv_2402_14931/Background.lean` | `connecting_lemma_tfae`, `le_iff_sup_eq_and_inf_eq`, `half_way_sup_inf_le`, `half_way_inf_sup_le_of_le` |
| §2.2 $\mathbf{M}_3$–$\mathbf{N}_5$ Theorem & proof sketch | `\label{ssec_m3n5}`, `\label{m3n5}` | `Papers/arxiv_2402_14931/Background.lean` | `lt_inf_sup_of_ne_of_le`, `lt_inf_sup_of_ne`, `pentagon_sublattice_sketch_properties`, `diamond_sublattice_sketch_properties`, `m3_n5_nonmodular_iff`, `m3_n5_nondistrib_iff`, `m3_n5_nondistrib_iff_diamondM3`, `submodule_zmod2_prod_diamond_witness` |
| §3 Three proofs of $u \land v = p$ | `\label{sec_3proofs}`, `\label{dp1}`–`\label{dp9}`, `\label{prof1}`–`\label{prof7}`, `\label{def-uv}`–`\label{assoc}` | `Papers/arxiv_2402_14931/ThreeProofs.lean` | `proof1_step_dp1`..`proof1_step_dp9_end`, `u_inf_v_eq_p_classical`, `proof2_step_prof7`, `proof2_step_prof7_end`, `u_inf_v_eq_p_shortcut_one`, `v_inf_w_eq_p_shortcut_one`, `w_inf_u_eq_p_shortcut_one`, `proof3_step_def_uv`..`proof3_step_assoc_eq_p`, `u_inf_v_eq_p_shortcut_two` |
| §4.1 Proof Count Method | `\label{sec_len_compare}`, `\label{proof_count}` | `Papers/arxiv_2402_14931/ProofLength.lean` | `M3ProofVar`, `GroupedLatticeExpr`, `DisplayEquationalProof`, `DisplayEquationalProof.IsSound`, `displayProof1`..`displayProof3`, `displayProof1_counts`..`displayProof3_counts`, `displayProof_symbolTotal_comparison` |
| §4.2 Proof Poset Method | `\label{rule_list}`, `\label{rule_count}` | `Papers/arxiv_2402_14931/ProofLength.lean` | `modular_comb_m`, `modular_comb_m1`..`modular_comb_m4`, `BasicProofRule`, `RootRuleStep`, `SingleRuleStep`, `SingleRuleStep.eval_eq`, `DecomposedProof`, `DecomposedProof.Poset`, `decomposedProof1`..`decomposedProof3`, `decomposedProof_vertexCounts`, `decomposedProof1_ruleCounts`..`decomposedProof3_ruleCounts`, `decomposedProof_modularRuleCounts`, `decomposedProof_comparison` |
| Paper umbrella | All compiled labels | `Papers/arxiv_2402_14931.lean` | Re-exports `Background`, `ThreeProofs`, and `ProofLength` |

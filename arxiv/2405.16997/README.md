# Program Synthesis is $\Sigma_3^0$-Complete

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Jinwoo Kim, *"Program Synthesis is $\Sigma_3^0$-Complete"* (`arXiv:2405.16997v1`).

## Source & Attribution

- **Title**: *Program Synthesis is $\Sigma_3^0$-Complete*
- **Author(s)**: Jinwoo Kim
- **Copyright**: Copyright © 2024 Jinwoo Kim (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16997 (`arXiv:2405.16997v1`, submitted 2024-05-27)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

### Shared `PaperLib` Foundations
* `PaperLib.Computability.TuringDegree.PostTheorem`: Relativized Post's theorem connecting the arithmetical hierarchy ($\Sigma_n^0$, $\Pi_n^0$, $\Delta_n^0$) to iterated Turing jumps (`Set.jump^[n] Z`), $\Sigma_{n+1}^0$-completeness of $Z^{(n+1)}$, and strict hierarchy separation (`not_isPi_of_manyOneHard_sigma`).
* `PaperLib.Computability.TuringDegree.CofiniteDomain`: $\Sigma_3^0$-completeness of the cofinite-domain index set $\mathrm{COF}^Z = \{e \mid \{x \mid \varphi_e^Z(x)\downarrow\}^c \text{ is finite}\}$ for both single-oracle codes and `Nat.Partrec.Code` (`isSigma_three_empty_iff_manyOneReducible_cofinite_dom_eval`).

### Paper Package (`Papers.arxiv_2405_16997`)
* `Papers.arxiv_2405_16997.Prelim`: Computability preliminaries (`Problem`, `DecidableProblem`, `REProblem`, `CoREProblem`), Gödel's $\beta$ function and Lemma 2.2, arithmetical hierarchy characterization (Theorem 2.4), primitive-recursive integer arithmetic, and exact `IMP` syntax (Figure 1: `AExp`, `BExp`, `Stmt`).
* `Papers.arxiv_2405_16997.ImpSemantics`: Canonical normalized states `State`, big-step operational semantics `EvalStmt` (Equation (2)), determinism, primitive-recursive fuel-bounded execution `execStmt`, and Winskel's while-loop lemma (Lemma 2.5).
* `Papers.arxiv_2405_16997.ShiftStmt`: Variable-shifting transformations (`shiftStmt`) and `IMP` macros for Cantor pairing (`stmtPair`) and unpairing (`stmtUnpair`).
* `Papers.arxiv_2405_16997.Compiler`: Primitive-recursive compiler `compile : Nat.Partrec.Code → Stmt`, Turing completeness of `IMP` (`compile_correct`), arbitrarily large `IMP` quines (Lemma 4.6, `exists_quine_ge`), and arithmetical completeness of `haltImp` ($\Sigma_1^0$), `totImp` ($\Pi_2^0$), `finImp` ($\Sigma_2^0$), and `cofImp` ($\Sigma_3^0$, Lemma 4.4).
* `Papers.arxiv_2405_16997.Grammar`: Regular tree grammars (`RTG`) over `IMP`, standard grammars (`gImp`, `gConst`, `gSuboptimal`), uniform primitive-recursive membership (`primrec_rtg_memBool`), and total loop-free evaluation (`evalLoopFree`, `Stmt.depth`).
* `Papers.arxiv_2405_16997.BinaryTree`: Complete binary form (`4-1syntax.tex`), dummy syntax and semantics, Theorem 3.5 (`thm_bin_soundness`), Lemma 3.6 (`lem_complete_binary`), level-order encoding and Gödel-$\beta$ complete binary tree decoding (`decodeBinTermBeta`), the Section 3.1–3.2 examples (`example_complete_binary_tree`, `example_semantic_and_value_tree`, `example_sequential`), and 2-nested sequence value trees (`ValidValTree`, `4-3loops.tex`).
* `Papers.arxiv_2405_16997.ValueTree`: Primitive-recursive Gödel-$\beta$ decoding and local parent-child verification of 2-nested sequence value trees (`checkValTreeNode`, `checkValTreeBeta`, `checkSemBeta`, `checkBinSemBeta`), soundness with respect to `ValidValTree` (`validValTree_of_checkSemBeta`), and completeness (`evalStmt_iff_exists_checkSemBeta`).
* `Papers.arxiv_2405_16997.Synthesis`: First-class primitive-recursive specification codes (`PrimCode`, `PrimSpec`), Definition 3.1 (`Realizable`, `SYNTH`, `synthImp`), Equation (8) (`realizable_iff_firstOrder_beta`, `realizable_iff_completeBinary_beta`), Lemma 4.5 (`halting_pa_iff`), and the main theorems Theorem 4.1 (`inSigma_three_synth`, `inSigma_three_synth_imp`), Theorem 4.2 (`manyOneReducible_cof_synth_imp`, `sigmaHard_three_synth_imp`, `sigmaHard_three_synth`), and Theorem 4.7 (`sigmaComplete_three_synth_imp`, `sigmaComplete_three_synth`).
* `Papers.arxiv_2405_16997.Variants`: Section 5 variants (`6variants.tex`): finite-example synthesis (Corollary 5.1), inductive generalization (Corollary 5.2), the CEGIS divergence example (`ex_suboptimal_realizable_finite`, `ex_suboptimal_unrealizable`), loop-free synthesis (Theorem 5.4), and partial-correctness synthesis (Corollary 5.5).
* `Papers.arxiv_2405_16997.Extensions`: Section 5 extensions (`6variants.tex`: $\Sigma_1^0$ and higher arithmetical specifications, quantitative objectives, $k$-run hyperproperties), Section 6 discussion variants (`7related.tex`: syntax-independent specifications over `gImp` and `gConst`), and joint non-vacuity witnesses (`nonvacuity_witnesses`).

## Formalized Claims

| Paper Reference | Informal Claim | Lean Declaration |
|---|---|---|
| Lemma 2.2 (`2prelim.tex:77-85`) | Gödel's $\beta$ lemma | `Papers.arxiv_2405_16997.godel_beta_lemma` |
| Theorem 2.4 (`2prelim.tex:143-161`) | Arithmetical hierarchy & computability ($\Delta_1^0$, $\Sigma_1^0$, $\Pi_1^0$) | `Papers.arxiv_2405_16997.arithmetical_hierarchy_computability` |
| Figure 1 (`2prelim.tex:220-232`) | Syntax of `IMP` (`AExp`, `BExp`, `Stmt`) | `Papers.arxiv_2405_16997.AExp`, `BExp`, `Stmt`, `gImp` |
| Lemma 2.5 (`2prelim.tex:256-272`) | First-order / Winskel semantics of `while` | `Papers.arxiv_2405_16997.evalStmt_while_iff_exists_beta` |
| Definition 3.1 (`4fo.tex:69-88`) | Program synthesis problem & realizability | `Papers.arxiv_2405_16997.Realizable`, `SYNTH`, `synthImp` |
| Section 3.1 (`4-1syntax.tex:112-135`) | Complete binary form $G_{\mathrm{bin}}$ | `Papers.arxiv_2405_16997.BinTerm.InCompleteBinaryForm` |
| Section 3.1 (`4-1syntax.tex:146-194`) | Height-3 complete binary embedding of $1 + x_0 + 1$ | `Papers.arxiv_2405_16997.example_complete_binary_tree` |
| Theorem 3.5 (`4-1syntax.tex:199-206`) | Soundness of complete binary form | `Papers.arxiv_2405_16997.thm_bin_soundness` |
| Lemma 3.6 (`4-1syntax.tex:235-240`) | Equivalent complete binary tree in $G_{\mathrm{bin}}$ | `Papers.arxiv_2405_16997.lem_complete_binary` |
| Section 3.2 (`4-2semantics.tex:26-110`) | Local arithmetic value-tree checking | `Papers.arxiv_2405_16997.example_semantic_and_value_tree` |
| Section 3.2 (`4-2semantics.tex:123-150`) | Sequential-composition value-tree check | `Papers.arxiv_2405_16997.example_sequential` |
| Sections 3.2–3.3 (`4-2semantics.tex`, `4-3loops.tex`) | 2-nested sequence value trees & Gödel-$\beta$ check | `Papers.arxiv_2405_16997.evalStmt_iff_exists_validValTree`, `evalStmt_iff_exists_checkSemBeta`, `checkBinSemBeta` |
| Section 4 (`5completeness.tex:20-24`) | First-order $\Sigma_3^0$ representation of synthesis | `Papers.arxiv_2405_16997.realizable_iff_firstOrder_beta`, `realizable_iff_completeBinary_beta` |
| Theorem 4.1 (`5completeness.tex:89-94`) | Program synthesis is in $\Sigma_3^0$ | `Papers.arxiv_2405_16997.inSigma_three_synth`, `inSigma_three_synth_imp` |
| Lemma 4.4 (`5completeness.tex:119-142`) | $\mathrm{COF}$ for `IMP` is $\Sigma_3^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_three_cof_imp` |
| Lemma 4.5 (`5completeness.tex:150-162`) | First-order halting characterization | `Papers.arxiv_2405_16997.halting_pa_iff` |
| Lemma 4.6 (`5completeness.tex:259-271`) | Infinitely many `IMP` quines | `Papers.arxiv_2405_16997.exists_quine_ge` |
| Theorem 4.2 (`5completeness.tex:105-288`) | Program synthesis is $\Sigma_3^0$-hard | `Papers.arxiv_2405_16997.manyOneReducible_cof_synth_imp`, `sigmaHard_three_synth_imp`, `sigmaHard_three_synth` |
| Theorem 4.7 (`5completeness.tex:294-299`) | Program synthesis is $\Sigma_3^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_three_synth_imp`, `sigmaComplete_three_synth` |
| Corollary 5.1 (`6variants.tex:47-52`) | Finite-example synthesis is $\Sigma_1^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_one_synth_fin`, `sigmaComplete_one_synth_fin_imp` |
| Corollary 5.2 (`6variants.tex:127-163`) | Generalization is uncomputable; computable in $\mathbf{0}''$ | `Papers.arxiv_2405_16997.no_computable_generalizer`, `exists_generalizer_recursiveIn_jump_two`, `sigmaComplete_three_gen`, `sigmaComplete_two_gen_lf` |
| Example 5.3 (`6variants.tex:174-194`) | Finite realizability vs. global unrealizability (CEGIS divergence) | `Papers.arxiv_2405_16997.ex_suboptimal_realizable_finite`, `ex_suboptimal_unrealizable` |
| Theorem 5.4 (`6variants.tex:252-305`) | Loop-free synthesis is $\Sigma_2^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_two_synth_lf`, `manyOneReducible_fin_synth_lf` |
| Corollary 5.5 (`6variants.tex:344-369`) | Partial-correctness synthesis is $\Sigma_2^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_two_synth_part`, `synth_part_gImp_trivial` |
| Complex specifications (`6variants.tex:381-411`) | $\Sigma_1^0$ specs $\Sigma_3^0$-complete; $\Sigma_{n+1}^0$/$\Pi_n^0$ in $\Sigma_{n+3}^0$ | `Papers.arxiv_2405_16997.sigmaComplete_three_synth_sigma1`, `inSigma_add_three_of_spec_sigma`, `inSigma_add_three_of_spec_pi` |
| Quantitative objectives (`6variants.tex:413-422`) | Syntactic cost bounds remain $\Sigma_3^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_three_synth_quant` |
| Hyperproperties (`6variants.tex:424-437`) | Finite $k$-run hyperproperties remain $\Sigma_3^0$-complete | `Papers.arxiv_2405_16997.sigmaComplete_three_synth_hyper` |
| Discussion variants (`7related.tex:33-68`) | Syntax-independent `gImp` ($\Pi_2^0$-complete) and `gConst` with $\Sigma_1^0$ ($\Sigma_3^0$-complete) | `Papers.arxiv_2405_16997.piComplete_two_synth_imp_no_f`, `sigmaComplete_three_synth_const_sigma1_no_f` |

## Formalization Notes

1. **Step-bound coupling in the proof of Theorem 5.4 (`6variants.tex:284-296`, `arXiv:2405.16997v1`)**:
   In the proof of Theorem 5.4, the reduction formula writes
   $\exists f \in L(C).\, \forall x.\, x < \llbracket f \rrbracket(x) \vee \neg \mathsf{Terminate}(g, x, \llbracket f \rrbracket(x))$,
   reusing the synthesized constant $M = \llbracket f \rrbracket(x)$ both as the input threshold and as the step bound of $\mathsf{Terminate}$.
   Because a smaller step bound makes $\neg \mathsf{Terminate}(g, x, M)$ easier to satisfy, taking $f := (x_0 := 0)$ (so $M = 0$) satisfies that formula for any program $g$ that requires at least one step on every input, including total programs $g \notin \mathrm{FIN}$.
   We formalize this counterexample unconditionally in `Papers.arxiv_2405_16997.counterexample_eq_fin_sem_reduce` (using $g := (x_0 := x_0 + 1)$).
   Theorem 5.4 itself holds as stated and is proved via the natural repair quantifying independently over pairs $(x, t)$ (`∀ (x, t), x < M ∨ ¬Terminate(g, x, t)`), formalized in `Papers.arxiv_2405_16997.manyOneReducible_fin_synth_lf` and `Papers.arxiv_2405_16997.sigmaComplete_two_synth_lf` (and reused for Corollary 5.5 in `Papers.arxiv_2405_16997.sigmaComplete_two_synth_part`).

2. **Decision-problem vs. oracle-search complexity in Corollary 5.2 (`6variants.tex:127-163`, `arXiv:2405.16997v1`)**:
   Corollary 5.2 establishes that no computable generalization algorithm exists and notes parenthetically "($\Sigma_2^0$-complete)", explaining at `6variants.tex:159-163` that generalization becomes computable relative to a $\Sigma_2^0$-complete counterexample oracle ($\mathbf{0}''$).
   Both the uncomputability of generalization (`Papers.arxiv_2405_16997.no_computable_generalizer`, even for partial computable algorithms on nonempty example sets) and the $\mathbf{0}''$-oracle search algorithm (`Papers.arxiv_2405_16997.exists_generalizer_recursiveIn_jump_two`) hold unconditionally.
   If, however, one interprets the parenthetical "($\Sigma_2^0$-complete)" as the decision problem `GEN` ("given $(G, \phi, d, f_d)$ with $f_d$ solving $(G, d, \phi)$, does a global solution exist?"), then `GEN` is $\Sigma_3^0$-complete and does not lie in $\Sigma_2^0$, as proved in `Papers.arxiv_2405_16997.sigmaComplete_three_gen` and `Papers.arxiv_2405_16997.not_inSigma_two_gen` (by padding `cofImp` so `State.empty` is always accepted by `Stmt.noop`).
   Restricted to loop-free grammars (`genLf`), the decision problem is indeed $\Sigma_2^0$-complete (`Papers.arxiv_2405_16997.sigmaComplete_two_gen_lf`).

3. **Variable grammars in Corollary 5.5 (`6variants.tex:344-369`, `arXiv:2405.16997v1`)**:
   The hardness argument for partial-correctness synthesis relies on varying the grammar $G$ (e.g., choosing $G = C$, `gConst`, where every term terminates).
   If the grammar were fixed to `gImp`, the non-terminating loop `while true do noop` would vacuously satisfy every partial-correctness specification (`Papers.arxiv_2405_16997.synth_part_gImp_trivial`).

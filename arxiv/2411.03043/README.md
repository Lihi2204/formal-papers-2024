# Axiomatization of Büchi arithmetic (`arXiv:2411.03043`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of Konstantin Kovalyov, *"Axiomatization of Büchi arithmetic"* (`arXiv:2411.03043`).

## Formalization Notes

- **Base assumption `2 ≤ p`**: Following Sections 0–2 of the preprint ($p \ge 2$), all soundness and completeness theorems carry `(hp : 2 ≤ p)`, while `Nat.powVal p` is totalized on `ℕ` (returning `0` at `n = 0` and `1` for `n > 0` when `p < 2`).
- **Base-$2$ separator display (line 111)**: In Theorem 0.3 (the base-$2$ theory with `V_2`), the display on line 111 prints `V_p(y) = y` in place of `V_2(y) = y` (as clarified by the immediately following parenthetical explanation on line 112); `zapryagaevSeparator` uses `V_2(y) = y`.
- **Formalization notes**: Two discrepancies in the proof of Theorem 2.1 (Section 2) are analyzed with compiling Lean counterexamples and repaired constructions in `## Formalization Notes`.

All statements in Konstantin Kovalyov's *"Axiomatization of Büchi arithmetic"* (`arXiv:2411.03043`, published `2024-11-05`, compiled source `main.tex`) are true as stated. During the formalization of Section 2 (Theorem 2.1), two localized discrepancies were identified in intermediate steps of the proof. Each is documented below with a compiling Lean counterexample and its repaired counterpart.

---

### 1. Conjunction Step and $2_{N_\varphi}^3$ Automaton State-Count Bound

- **Source location**: `main.tex` (`arXiv:2411.03043`), Section 2, proof of Theorem 2.1, lines 175–197.
- **Original claim**: For any normalized formula $\varphi(x_1, \dots, x_k)$ built from distinct-variable atomic formulas $x = y$, $S(x) = y$, $x + y = z$, $V_p(x) = y$ using $\neg, \wedge, \vee, \to, \exists, \forall$, there exists a DFA recognizing $L_\varphi$ with at most $2_{N_\varphi}^3$ states, where $N_\varphi$ is the number of binary connectives ($\wedge, \vee, \to$) and quantifiers ($\exists, \forall$) in $\varphi$, excluding $\neg$. Specifically, line 197 asserts:
  $$|Q_0| \cdot |Q_1| \le 2_{N_{\psi_0}}^3 \cdot 2_{N_{\psi_1}}^3 \le 2_{N_{\psi_0} + N_{\psi_1} + 1}^3 = 2_{N_\varphi}^3.$$
- **Note**: The arithmetic inequality fails when $N_{\psi_0} = N_{\psi_1} = 0$:
  $$2_0^3 \cdot 2_0^3 = 3 \cdot 3 = 9 > 8 = 2_1^3.$$
  Furthermore, the claimed bound $2_{N_\varphi}^3$ itself is exceeded even for minimal DFAs. Consider the normalized formula
  $$\varphi(x_0, \dots, x_5) \coloneqq \neg(x_0 + x_1 = x_2) \wedge \neg(x_3 + x_4 = x_5),$$
  which has $N_\varphi = 1$ (`connectiveCount_normDisjSumFormula`). Because the two conjuncts act on disjoint triples of variables, the Myhill–Nerode congruence distinguishes $3 \times 3 = 9$ equivalence classes on length-$1$ base-$p$ words (one for each pair of carry/sink states of $x_0 + x_1 = x_2$ and $x_3 + x_4 = x_5$). Hence for every $p \ge 2$, every finite-state DFA recognizing $L_\varphi$ has at least $9 > 8 = 2_1^3$ states.
- **Compiling Lean counterexample** (`Papers/arxiv_2411_03043/Soundness.lean`):
  - `Papers.arxiv_2411_03043.normDisjSumFormula` ($\neg(x_0 + x_1 = x_2) \wedge \neg(x_3 + x_4 = x_5)$ in `NormFormula 6`), with `connectiveCount_normDisjSumFormula : normDisjSumFormula.connectiveCount = 1`.
  - `Papers.arxiv_2411_03043.nine_le_card_of_accepts_normDisjSum`: proves `9 ≤ Fintype.card Q` for every finite-state `DFA (Fin 6 → Fin p) Q` recognizing `normDisjSumFormula` (`p ≥ 2`).
  - `Papers.arxiv_2411_03043.not_card_le_iterTwo_three_of_accepts_normDisjSum`: proves `¬ Fintype.card Q ≤ iterTwo 3 normDisjSumFormula.connectiveCount`.
- **Amended statement & impact on soundness**:
  - Increasing the base-tower seed from $3$ to $4$ restores the product inequality $2_4^a \cdot 2_4^b \le 2_4^{a + b + 1}$ (`iterTwo_four_mul_le` in `Papers/arxiv_2411_03043/Defs.lean`), giving the repaired inductive DFA state bound `|Q| ≤ 2_{N_φ}^4` for every `NormFormula` (`exists_dfa_normFormula_card_le_iterTwo_four` in `Papers/arxiv_2411_03043/Soundness.lean`).
  - Theorem 2.1 itself holds unmodified (`models_buchiAxioms_nat`): constructing `formulaDFA` directly over `Language.buchi.BoundedFormula Empty k` achieves the stronger invariant `4 · |Q_φ| ≤ (2 ^ ·)^[formulaLength φ] 3` (`four_mul_card_formulaDFAStates_le` in `PaperLib/ModelTheory/Buchi/Automata.lean`), yielding `exists_le_pow_iterate_of_realize_ex` with witness bound `p ^ (2_{|φ|}^3)`.

---

### 2. Existential Coordinate Projection Without Trailing-Zero Closure

- **Source location**: `main.tex` (`arXiv:2411.03043`), Section 2, proof of Theorem 2.1, line 202.
- **Original claim**: Given a DFA $M = ((\Sigma_p)^{k+1}, Q, q_0, F, \Delta)$ recognizing $L_\psi$, the NFA $M' = ((\Sigma_p)^k, Q, q_0, F, \Delta')$ defined by erasing the last symbol on transitions,
  $$\Delta' = \{(q, (a_1, \dots, a_k), q') \in Q \times (\Sigma_p)^k \times Q : \exists a \in \Sigma_p,\; (q, (a_1, \dots, a_k, a), q') \in \Delta\},$$
  while leaving $F$ unchanged, recognizes $L_{\exists x\,\psi}$.
- **Note**: In least-significant-digit-first base-$p$ encodings, an existential witness $x$ may require more base-$p$ digits than $\max_i |(x_i)_p|$. Consequently, a tuple $(x_1, \dots, x_k)$ encoded by a word $w \in (\Sigma_p^k)^*$ can satisfy $\exists x\,\psi(x_1, \dots, x_k, x)$ even though $M$ only reaches $F$ after reading additional trailing-zero columns $(0, \dots, 0, b)$ following the paired extension of $w$. Concretely, take base $p = 2$ and the $3$-state successor DFA `succDFA 2` recognizing $x_0 + 1 = x_1$. The length-$1$ word $w = [1]$ encodes $x_0 = 1$, and $x_0 + 1 = 2$ holds with $x_1 = 2$, which requires two binary digits $(0, 1)$. No digit $b \in \{0, 1\}$ gives $1 + 1 = b$, so `naiveProjectLastNFA (succDFA 2)` rejects $[1]$.
- **Compiling Lean counterexample** (`Papers/arxiv_2411_03043/Soundness.lean`):
  - `Papers.arxiv_2411_03043.naiveProjectLastNFA`: the unclosed coordinate-erasing NFA preserving `M.accept`.
  - `Papers.arxiv_2411_03043.not_mem_accepts_naiveProjectLastNFA_succ`: proves `([fun _ ↦ (1 : Fin 2)]) ∉ (naiveProjectLastNFA (succDFA 2)).accepts`.
  - `Papers.arxiv_2411_03043.naiveProjectLastNFA_succ_accepts_ne`: proves `(naiveProjectLastNFA (succDFA 2)).accepts ≠ Nat.buchiLanguage 2 {v | ∃ y, v 0 + 1 = y}`.
- **Amended construction**:
  - Closing the accepting set under reachability by words of the form $(0, \dots, 0, b)^*$ (`DFA.projectLastNFA` / `DFA.projectLast` in `PaperLib/ModelTheory/Buchi/Automata.lean`) accepts `[fun _ ↦ (1 : Fin 2)]` (`mem_projectLast_succDFA_two_one`) and satisfies `DFA.mem_projectLast_accepts_iff`, preserving the exact subset-construction state bound $2^{|Q|}$.

## Source & Attribution

- **Title**: *Axiomatization of Büchi arithmetic*
- **Author**: Konstantin Kovalyov
- **Copyright**: Copyright © 2024 Konstantin Kovalyov (retained under the source license; the preprint carries no separate institutional copyright notice).
- **Source**: `arXiv:2411.03043v1` (published `2024-11-05`; `main.tex` and `SOURCE_LICENSE.txt` do not specify an explicit `vN` revision number), [https://arxiv.org/abs/2411.03043](https://arxiv.org/abs/2411.03043)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal text: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original preprint is licensed as-is and as-available without representations or warranties of any kind; this Lean 4 formalization is likewise provided without warranties.
- **Modifications / Adaptation Notice**: The Lean 4 modules under `Papers/arxiv_2411_03043/` (together with `README.md`) are an AI-generated adaptation translating and formalizing the mathematical definitions, statements, and proofs of the source preprint into Lean 4 (including repaired proof constructions for the two Section 2 automaton-bound/projection discrepancies documented in `## Formalization Notes`). No endorsement by or affiliation with the original author or copyright holder is implied.

## Scope

This formalization covers **every** definition, lemma, proposition, and theorem in the compiled paper (`main.tex`), including all three theorems cited in the introduction (Büchi–Bruyère definability, Haase–Różycki $\exists\forall$-normal form, and Zapryagaev's incompleteness result for Presburger arithmetic augmented with weak $V_2$ axioms) as well as Kovalyov's axiomatization $\mathsf{T_{BA}}_p$, soundness for every base $p \ge 2$, and both the model-theoretic and syntactic completeness proofs.

All modules are `sorry`-free and verified under standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Module Architecture

| Module | Source Section | Contents |
|:--- |:--- |:--- |
| `PaperLib.ModelTheory.Buchi.Language` | Sections 1 & 3 | `Nat.powVal` ($V_p$), `FirstOrder.Language.buchi` ($(0, S, +, V_p)$), syntactic lengths, `buchiStructureNat`, `buchiTheory`, Presburger translation, and generalized `Theory.not_isIsolatedType_insert` |
| `PaperLib.ModelTheory.Buchi.Automata` | Sections 1 & 2 | Least-significant-digit-first decoding `evalDigitsWord`/`evalTupleWord`, `Nat.IsPRecognizable`, trailing-zero-closed projection `DFA.projectLast`, explicit $\le 3$-state atomic DFAs (`eqDFA`, `zeroDFA`, `succDFA`, `addDFA`, `vpDFA`), `formulaDFA`, state bound `four_mul_card_formulaDFAStates_le`, and witness bound `exists_le_pow_iterate_of_realize_ex` |
| `PaperLib.ModelTheory.Buchi.Definability` | Section 0 | Syntactic $\exists\forall$-formulas (`IsExistsForall`), universal digit extraction (`digitEqFormula`), automaton encoding (`dfaExistsForallFormula`), Büchi–Bruyère definability (`definable_buchi_iff_isPRecognizable`), Haase–Różycki normal form (`buchiTheory_entails_existsForall_iff`), and pumping-lemma witness `not_definable_buchi_pow_graph` |
| `Papers.arxiv_2411_03043.Preliminaries` | Sections 0 & 1 | Theorems 0.1–0.2 (`buchi_bruyere_definable_iff_dfa`, `buchi_bruyere_definable_iff_nfa`, `haase_rozycki_exists_isExistsForall`) and Proposition 1.1 (`prop_automata_compl`, `prop_automata_inter`, `prop_automata_determinize`) |
| `Papers.arxiv_2411_03043.Zapryagaev` | Section 0 (Thm 0.3) | `zapryagaevSucc` ($\forall x,\, S(x) = x + 1$), `zapryagaevPresburgerAxioms` (full $\{0, S, +\}$-reduct completeness via `zapryagaevPresburgerAxioms_entails_of_vpFree`), `zapryagaevTheory`, `zapryagaevSeparator` (reading the line 111 display's `V_p(y)` as `V_2(y)` per the base-$2$ context), nonstandard ultrapower `ZapryagaevModel` with modified $V_2'$ on $2^{\mathbb{Z}}$-orbits of `[(2^n)]_U` and `[(3 \cdot 2^n)]_U`, and `zapryagaevTheory_not_isComplete` |
| `Papers.arxiv_2411_03043.Defs` | Section 2 (Def 2.1) | Iterated base-$2$ tower `iterTwo`, axioms `(S0)–(S2)`, `(A0)–(A1)`, `(V0)–(V3)`, bounding schema `(Bound_φ)` (`boundNum`, `axiomBound`), and `buchiAxioms` ($\mathsf{T_{BA}}_p$) |
| `Papers.arxiv_2411_03043.Soundness` | Section 2 (Thm 2.1) | Soundness `models_buchiAxioms_nat`, `buchiAxioms_subset_buchiTheory`, and formal Section 2 discrepancy analyses (`nine_le_card_of_accepts_normDisjSum`, `exists_dfa_normFormula_card_le_iterTwo_four`, `not_mem_accepts_naiveProjectLastNFA_succ`) |
| `Papers.arxiv_2411_03043.ModelCompleteness` | Section 3 (Lemma 3.1, Thm 2.2) | Nonstandard type `nonstandardType`, numeral arithmetic in arbitrary models of $\mathsf{T_{BA}}_p$, non-isolation via `(Bound_φ)`, countable omitting model isomorphism `equivNatOfOmitsNonstandardType`, and `buchiAxioms_isComplete_modelTheoretic` |
| `Papers.arxiv_2411_03043.SyntacticCompleteness` | Section 4 (Lemmas 4.1–4.3, Thm 2.2) | Numeral/term evaluation (`hilbertProves_numeral_add`, `hilbertProves_vp_numeral`, `hilbertProves_numeral_ne`, `hilbertProves_closedTerm_eq`, `hilbertProves_leFormula_numeral_iff`), quantifier-free decidability (`hilbertProves_of_isQF`), syntactic quantifier elimination (`exists_isQF_hilbertProves_iff`), and `buchiAxioms_isComplete_syntactic` |

# Formalization of arXiv:2401.03436v1 — *ST and TS as Product and Sum*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Quentin Blomet
and Paul Égré, *ST and TS as Product and Sum*
([arXiv:2401.03436v1](https://arxiv.org/abs/2401.03436), `2024-01-07`, source file
`STTS.tex`).

## Formalization Notes

Formalization notes and statement discrepancies identified against the compiled source
`STTS.tex` (Quentin Blomet and Paul Égré, *ST and TS as Product
and Sum*, `arXiv:2401.03436v1`, submitted 2024-01-07, compiled text strictly preceding
`\end{document}`) are recorded below together with their compiling Lean 4 counterexamples and sharp
amended statements.

---

### 1. Non-triviality assumptions on designated-value sets in Section 6 (ll. 607–662)

1. **Source location**: `STTS.tex`, Section 6,
   Fact 6.1 (ll. 607–616), Fact 6.2 (ll. 630–639), and Fact 6.3 (ll. 657–662).
2. **Note**: The statements allow an arbitrary pair $\langle D_1, D_2 \rangle$ of sets of
   designated values, whereas the proof at l. 619 flips the value of a fresh propositional
   variable $p$ from $D_2$ into its complement ("if $v(p) \in D_2$, $v'(p) \notin D_2$"), and the
   symmetric argument for Fact 6.2 flips from the complement of $D_1$ into $D_1$.
   - If $D_2 = V$ (every truth value is designated in the conclusion), then $\models_{\mathsf{L}}
     \Gamma \Rightarrow p$ holds trivially for every $\Gamma$ and fresh $p$, even when $\Gamma =
     \emptyset$ is not an antitheorem (provided $D_1$ is irrelevant since $\Gamma = \emptyset$).
   - If $D_1 = \emptyset$ (no truth value is designated in the premises), then $\models_{\mathsf{L}}
     p \Rightarrow \Delta$ holds vacuously for every $\Delta$ and fresh $p$, even when $\Delta =
     \emptyset$ is not a theorem.
   - Consequently, Fact 6.3 ($\mathbb{L}_1^+ \dag \mathbb{L}_2^+ = \mathbb{L}_1^a
     \cup \mathbb{L}_2^t$) fails when $D_{1,2} = V$ (or symmetrically when $D_{2,1} = \emptyset$).
   Notice also that in the definition of $\mathbb{L}_1^+ \dag_V \mathbb{L}_2^+$ restricted to
   single-formula sets $V$, the infinitude of $\mathit{Var}$ (supplied by Definition 2.1) is
   essential: over any finite set of variables, Fact 6.3 and Theorem 3.2 (Section 5, l. 538) fail
   (`Papers.arxiv_2401_03436.not_relSum_subset_tsValidSet_of_finite`).
3. **Compiling Lean 4 counterexamples**:
   - `Papers.arxiv_2401_03436.not_isAntitheorem_of_valid_univ` (`Papers/arxiv_2401_03436/Converse.lean`):
     exhibits $D_1 = \{1\}$, $D_2 = \{0, 1/2, 1\}$ (`Set.univ`), and `Γ = ∅`, `p : α` where
     `valid SKFormula.eval strictSet Set.univ ∅ {.var p}` holds while `¬ IsAntitheorem
     SKFormula.eval strictSet Set.univ ∅`.
   - `Papers.arxiv_2401_03436.not_isTheorem_of_valid_empty` (`Papers/arxiv_2401_03436/Converse.lean`):
     exhibits $D_1 = \emptyset$, $D_2 = \{1/2, 1\}$, and `Δ = ∅`, `p : α` where
     `valid SKFormula.eval ∅ tolerantSet {.var p} ∅` holds while `¬ IsTheorem
     SKFormula.eval ∅ tolerantSet ∅`.
   - `Papers.arxiv_2401_03436.not_relSum_subset_antitheorem_union_theorem_of_univ`
     (`Papers/arxiv_2401_03436/Converse.lean`): exhibits `({.top}, ∅)` in the relative sum for
     $(D_{1,1}, D_{1,2}) = (S, V)$ and $(D_{2,1}, D_{2,2}) = (S, S)$ outside `L₁ᵃ ∪ L₂ᵗ`.
   - `Papers.arxiv_2401_03436.not_relSum_subset_antitheorem_union_theorem_of_empty`
     (`Papers/arxiv_2401_03436/Converse.lean`): symmetric counterexample exhibiting `(∅, {.bot})`
     in the relative sum for $(D_{1,1}, D_{1,2}) = (T, T)$ and $(D_{2,1}, D_{2,2}) = (\emptyset, T)$
     outside `L₁ᵃ ∪ L₂ᵗ`.
4. **Amended theorems**:
   - `Papers.arxiv_2401_03436.tfae_isAntitheorem_of_eval` (for arbitrary finitary valuation
     semantics), with specializations `Papers.arxiv_2401_03436.tfae_isAntitheoremAlg` and
     `Papers.arxiv_2401_03436.tfae_isAntitheorem` (adding `[Infinite α]` and `∃ x, x ∉ D₂`).
   - `Papers.arxiv_2401_03436.tfae_isTheorem_of_eval` (for arbitrary finitary valuation semantics),
     with specializations `Papers.arxiv_2401_03436.tfae_isTheoremAlg` and
     `Papers.arxiv_2401_03436.tfae_isTheorem` (adding `[Infinite α]` and `D₁.Nonempty`).
   - `Papers.arxiv_2401_03436.relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval` (for
     arbitrary pairs of finitary logics over possibly distinct truth-value types `Val₁`, `Val₂`),
     with specializations
     `Papers.arxiv_2401_03436.relSum_validSetAlg_eq_antitheoremSet_union_theoremSet` and
     `Papers.arxiv_2401_03436.relSum_validSet_eq_antitheoremSet_union_theoremSet` (adding
     `[Infinite α]`, `∃ x, x ∉ D1₂`, and `D2₁.Nonempty`), alongside the unconditional inclusions
     `Papers.arxiv_2401_03436.isAntitheorem_iff_forall_valid`,
     `Papers.arxiv_2401_03436.isTheorem_iff_forall_valid`, and
     `Papers.arxiv_2401_03436.antitheoremSet_union_theoremSet_subset_relSum`.
   - The antivalidity identity Theorem 7.11 (`Papers.arxiv_2401_03436.stAntivalidSet_eq_relSum`) and
     relative-sum cases of Theorem 7.13 in Section 7.3 inherit `[Infinite α]` from Theorem 3.2,
     which is sharp (`Papers.arxiv_2401_03436.stAntivalidSet_eq_relSum_iff_infinite`).

---

### 2. Negation invariance of $\lambda$ in Section 8.2 (ll. 1145–1155)

1. **Source location**: `STTS.tex`, Section 8.2, Fact 8.1 (ll. 1145–1155).
2. **Note**: Fact 8.1 states that for *any* truth-functional logic $\mathsf{L}$ based on the
   language $\mathcal{L}$ of Definition 2.1 and equipped with an involutive negation satisfying
   the De Morgan laws,
   $$\models_{\mathsf{L}} {\sim}(\Gamma) \Rightarrow {\sim}(\Delta) \quad\text{iff}\quad
   \models_{\mathsf{L}} \neg(\Gamma) \Rightarrow \neg(\Delta).$$
   While the surrounding prose (l. 1143) notes that $\lambda$ and $\neg$ are left unchanged by
   ${\sim}$ (and the Kleene three-valued scheme fixes $\neg \lambda = \lambda = 1/2$), the stated
   hypothesis ("equipped with an involutive negation satisfying the De Morgan laws") does not force
   $\neg \lambda = \lambda$ in general De Morgan / bounded involution lattices. Moreover, in the
   proof at l. 1154 ("Let $\sigma$ be a substitution of every atom by its negation ...
   $v(\sigma({\sim}\phi)) = v(\neg\phi)$"), substituting propositional variables leaves the nullary
   constant $\lambda$ invariant ($\sigma({\sim}\lambda) = \lambda$), so $v(\lambda) = v(\neg\lambda)$
   is required. In particular, in classical two-valued Boolean logic (`Bool`, where $\neg x = x^c$
   is involutive and De Morgan, and no element satisfies $\neg x = x$), Fact 8.1 fails on $\lambda$
   for every truth value assigned to $\lambda$.
3. **Compiling Lean 4 counterexamples**:
   - `Papers.arxiv_2401_03436.exists_valid_dualFinset_not_valid_negFinset_of_inv_ne`
     (`Papers/arxiv_2401_03436/Duality.lean`): for any `BoundedInvolutionLattice L` and `lamVal : L`
     with `InvolutionLattice.inv lamVal ≠ lamVal`, taking $D_1 = D_2 = \{\mathrm{lamVal}\}$ and
     $\Gamma = \emptyset$, $\Delta = \{\lambda\}$ makes $\emptyset \Rightarrow {\sim}\lambda$ valid
     while $\emptyset \Rightarrow \neg\lambda$ is invalid.
   - `Papers.arxiv_2401_03436.exists_bool_valid_dualFinset_not_valid_negFinset`
     (`Papers/arxiv_2401_03436/Duality.lean`): concrete Boolean witness with `lamVal = true` and
     classical designated truth set $D_1 = D_2 = \{\mathrm{true}\}$.
4. **Amended theorems**:
   - `Papers.arxiv_2401_03436.valid_dualFinset_iff_valid_negFinset` and
     `Papers.arxiv_2401_03436.isOperationallyDual_iff_isNegationDual_of_evalAlg`
     (`Papers/arxiv_2401_03436/Duality.lean`): proved for every `BoundedInvolutionLattice L` under
     the explicit hypothesis `InvolutionLattice.inv lamVal = lamVal`.
   - `Papers.arxiv_2401_03436.valid_dualFinset_iff_valid_negFinset_of_isLambdaFree`
     (`Papers/arxiv_2401_03436/Duality.lean`): holds unconditionally for all `BoundedInvolutionLattice`
     models on $\lambda$-free formulas (`SKFormula.IsLambdaFree`).
   - `Papers.arxiv_2401_03436.valid_eval_dualFinset_iff_valid_eval_negFinset` and
     `Papers.arxiv_2401_03436.isOperationallyDual_iff_isNegationDual_of_eval`
     (`Papers/arxiv_2401_03436/Duality.lean`): hold unconditionally for truth-functional consequence
     relations over `KleeneThreeChain`, since `KleeneThreeChain.inv .mid = .mid`.

---

### Minor Notation Notes

- **Codomain notation for $\mathrm{At}$ in Section 4 (l. 326)**: Line 326 writes
  $\mathrm{At}: \mathcal{L} \longrightarrow \mathcal{P}(\mathit{Var})$, omitting the three constants
  $\{\top, \bot, \lambda\}$ from the codomain even though ll. 332–338 define
  $\mathrm{At}(\top) = \{\top\}$, $\mathrm{At}(\bot) = \{\bot\}$, and
  $\mathrm{At}(\lambda) = \{\lambda\}$ (and Definition 4.2 at l. 351 takes
  $\Sigma \subseteq \mathit{Var} \cup \{\top, \bot, \lambda\}$). In `Papers/arxiv_2401_03436/Defs.lean`,
  `Papers.arxiv_2401_03436.SKFormula.atoms` has codomain `Finset (SKAtom α)` (`SKAtom α` has constructors
  `.var p`, `.top`, `.bot`, `.lambda`), verified by `Papers.arxiv_2401_03436.SKFormula.atoms_top`,
  `Papers.arxiv_2401_03436.SKFormula.atoms_bot`, and `Papers.arxiv_2401_03436.SKFormula.atoms_lambda`, while
  `Papers.arxiv_2401_03436.SKFormula.vars : SKFormula α → Finset α` separately collects only propositional
  variables (`Papers.arxiv_2401_03436.SKFormula.vars_top = ∅`).

## Source & Attribution

- **Title**: *ST and TS as Product and Sum*
- **Authors**: Quentin Blomet, Paul Égré
- **Copyright**: Copyright © 2024 Quentin Blomet and Paul Égré (retained under the source license;
  no separate copyright statement appears in `STTS.tex`).
- **Source**: [arXiv:2401.03436v1](https://arxiv.org/abs/2401.03436) (`arXiv:2401.03436v1`,
  publication date `2024-01-07`; no separate DOI recorded in `SOURCE_LICENSE.txt`).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  <https://creativecommons.org/licenses/by/4.0/> (legal code:
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Disclaimer of Warranties**: The underlying source work and this adapted formalization are
  provided as-is, without warranties of any kind (see Section 5 of CC BY 4.0 at
  <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2401_03436/*.lean`,
  together with `README.md`, are an AI-generated formalization adapted from the source preprint
  (translating definitions, statements, and proofs into Lean 4). No endorsement by or affiliation
  with the original authors or copyright holders is implied.

## Scope

- **Root directory**: [`Papers/arxiv_2401_03436/`](Papers/arxiv_2401_03436/)
- **Foundations reused**: `Mathlib` together with the three-element Kleene lattice
  `KleeneThreeChain` (`PaperLib.Order.Lattice.InvolutionLattice`) and paraconsistent designated
  predicate `KleeneThreeChain.IsDesignated` (`PaperLib.Order.Lattice.BelnapBilattice`), with
  explicit algebraic generalizations over arbitrary `BoundedInvolutionLattice` models.
- **Axiom & verification status**: All modules build cleanly with `0` `sorry`s and `0` warnings and
  depend strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Scope**: Formalizes all definitions, propositions, lemmas, facts, theorems, and corollaries of
  Sections 2–7 and Section 8.2 of compiled `STTS.tex` (strictly preceding `\end{document}` and
  excluding `%`-commented draft blocks). Sections 1, 8.1, and 9 contain motivating exposition,
  historical discussion of Craig interpolation and Weak/intermediate Kleene schemes, and open
  problems reserved for future work.

## Mathematical Overview

1. **Language, Valuations & Relational Operations (`Defs.lean`)**:
   - Models the propositional language $\mathcal{L}$ (`SKFormula α`), its atomic symbols
     $\mathit{Var} \cup \{\top, \bot, \lambda\}$ (`SKAtom α`), its $\lambda$-free fragment
     $\mathcal{L}^-$ (`SKMinusFormula α`), and Strong Kleene evaluation over `KleeneThreeChain`
     (`SKFormula.eval`, `SKMinusFormula.eval`, plus general `SKFormula.evalAlg` on
     `BoundedInvolutionLattice L`).
   - Defines strict truth `strictSet` ($\{1\}$), tolerant truth `tolerantSet` ($\{1/2, 1\}$),
     generic satisfaction/validity and antisatisfaction/antivalidity (`satisfies`, `valid`,
     `antisatisfies`, `antivalid`, `validSet`, `antivalidSet`), concrete inference sets
     `k3ValidSet`, `lpValidSet`, `stValidSet`, `tsValidSet` (and antivalid / theorem /
     antitheorem / $\lambda$-free counterparts), relational operations (`relComp`, `relProd`,
     `relSum`, `relInv`), and syntactic dual/negation maps (`SKFormula.dual`, `dualFinset`,
     `negFinset`, `dualInferenceSet`, `negInferenceSet`).
2. **Inclusion Hierarchy, Counterexamples & Product–Sum Duality (`Relations.lean`)**:
   - Proves the diamond of proper inclusions $\mathbb{TS}^+ \subsetneq \mathbb{K}_3^+,
     \mathbb{LP}^+ \subsetneq \mathbb{ST}^+$, incomparability of $\mathbb{K}_3^+$ and
     $\mathbb{LP}^+$, paracompleteness of $\mathsf{K}_3$, paraconsistency of $\mathsf{LP}$,
     failure of transitivity in $\mathsf{ST}$, and failure of reflexivity in $\mathsf{TS}$.
   - Proves that neither $\mathbb{TS}^+$ nor $\mathbb{ST}^+$ equals $\mathbb{K}_3^+ \cap
     \mathbb{LP}^+$, $\mathbb{K}_3^+ \cup \mathbb{LP}^+$, or $\mathbb{K}_3^+ \circ \mathbb{LP}^+$,
     including Ripley's counterexample (`ripley_counterexample`) and Cobreros's counterexample
     (`cobreros_counterexample`), together with the abstract De Morgan duality between `relProd`
     and `relSum`.
3. **$\mathbb{ST}^+ = \mathbb{K}_3^+ \mid \mathbb{LP}^+$ (`STProduct.lean`)**:
   - Formalizes partial sharpenings (`IsPartialSharpening`), monotonicity (`C1`, `C2`, `L1`), the
     $\Gamma, v$-conjunction `conjOfValuation`, and the $\mathsf{K}_3$ disjunctive normal form
     `k3DNF` over `Γ.skVars`.
   - Proves $\mathbb{K}_3$-equivalence of $\Gamma$ and `k3DNF Γ` (`k3Valid_k3DNF_of_nonempty`),
     the main product identity `stValidSet_eq_relProd` for every variable type `α`, and verifies
     Ripley's concrete example (`eval_k3DNF_ripley`, `atoms_k3DNF_ripley_subset`).
4. **$\mathbb{TS}^+ = \mathbb{LP}^+ \dag \mathbb{K}_3^+$ (`TSSum.lean`)**:
   - Proves the middle-valuation lemma (`eval_mid_ne_bot_and_ne_top`) and elimination theorem
     (`tsValid_elim`), establishing `tsValidSet α = lpAntitheoremSet α ∪ k3TheoremSet α`.
   - Proves `tsValidSet_eq_relSum` under `[Infinite α]`, along with the finite-variable
     counterexample `not_relSum_subset_tsValidSet_of_finite` showing that `[Infinite α]` is
     necessary and sufficient (`tsValidSet_eq_relSum_iff_infinite`).
5. **Converse Orderings & $\lambda$-Free Fragment (`Converse.lean`)**:
   - Establishes the general antitheorem and theorem equivalences for arbitrary finitary valuation
     semantics (`tfae_isAntitheorem_of_eval`, `tfae_isTheorem_of_eval`, with algebraic and Strong
     Kleene specializations `tfae_isAntitheoremAlg`, `tfae_isTheoremAlg`, `tfae_isAntitheorem`,
     `tfae_isTheorem`) and relative-sum extraction over possibly distinct truth-value types
     (`relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval`, with specializations
     `relSum_validSetAlg_eq_antitheoremSet_union_theoremSet`,
     `relSum_validSet_eq_antitheoremSet_union_theoremSet`) under explicit non-triviality
     hypotheses (`∃ x, x ∉ D₂`, `D₁.Nonempty`), plus counterexamples when these fail.
   - Proves $\mathbb{K}_3^+ \dag \mathbb{LP}^+ = \mathbb{K}_3^a \cup \mathbb{LP}^t =
     \mathbb{ST}^a \cup \mathbb{ST}^t \neq \mathbb{TS}^+$, the trivial collapse
     $\mathbb{LP}^+ \mid \mathbb{K}_3^+ = \mathcal{P}(\mathcal{L}) \times \mathcal{P}(\mathcal{L})
     \neq \mathbb{ST}^+$ over $\mathcal{L}$, and the recovery theorem
     `stMinusValidSet_eq_relProd_lp_k3` over the $\lambda$-free fragment $\mathcal{L}^-$.
6. **Negation, Operational & Structural Duality (`Duality.lean`)**:
   - Formalizes negation duality (`IsNegationDual`) and non-extensionality
     (`k3ValidSet_ne_negInferenceSet_lpValidSet`), revised operational duality
     (`IsOperationallyDual`) via `SKFormula.dual` (`\sim`) and `dualValuation`, and structural
     duality (`IsStructurallyDual`) via antivalidities.
   - Proves all extensional interdefinability identities (Theorem 7.7, Proposition 7.8,
     Corollary 7.1, Theorems 7.9–7.10), the inverse laws for `relProd` and `relSum` (Fact 7.1),
     the antivalidity characterizations `stAntivalidSet_eq_relSum` and `tsAntivalidSet_eq_relProd`
     (Theorems 7.11–7.12), the single-primitive characterizations of $\mathbb{ST}^\pm$ and
     $\mathbb{TS}^\pm$ from either $\mathsf{K}_3$ or $\mathsf{LP}$ alone (Theorem 7.13), and the
     Section 8.2 equivalence between operational duality and negation duality in bounded involution
     lattices fixing $\lambda$ (`valid_dualFinset_iff_valid_negFinset`).

## Source-to-Lean Correspondence

| Compiled Section / Item (`STTS.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Sec. 2, Def. 2.1 & consequence definitions | `Defs.lean` | `SKFormula`, `SKAtom`, `Inference`, `SKFormula.eval`, `strictSet`, `tolerantSet`, `k3ValidSet`, `lpValidSet`, `stValidSet`, `tsValidSet` |
| Sec. 2 (Figure 1, ll. 156, 168, 199) | `Relations.lean` | `tsValidSet_ssubset_k3ValidSet`, `k3ValidSet_ssubset_stValidSet`, `k3_paracomplete`, `lp_paraconsistent`, `st_not_transitive`, `ts_not_reflexive` |
| Sec. 3, ll. 205–248, Defs. 3.2–3.3, Fact 3.4 | `Defs.lean`, `Relations.lean` | `relComp`, `relProd`, `relSum`, `ripley_counterexample`, `k3_lp_ssubset_relComp`, `cobreros_counterexample`, `relProd_eq_compl_relSum_compl` |
| Sec. 4, Def. 4.2, Cor. 4.1, Cor. 4.2, Lem. 4.1, Def. 4.3, Def. 4.4, Lem. 4.3, Thm. 4.4, l. 468 | `STProduct.lean` | `IsPartialSharpening`, `SKFormula.eval_eq_of_isPartialSharpening`, `conjOfValuation`, `k3DNF`, `eval_conjOfValuation_eq_top`, `k3Valid_k3DNF_of_nonempty`, `stValidSet_eq_relProd`, `eval_k3DNF_ripley` |
| Sec. 5, Lem. 5.1, Lem. 5.2, Thm. 5.3 | `TSSum.lean` | `midValuation`, `eval_mid_ne_bot_and_ne_top`, `tsValid_elim`, `tsValidSet_eq_relSum`, `tsValidSet_eq_relSum_iff_infinite` |
| Sec. 6, Fact 6.1, Fact 6.2, Fact 6.3, Fact 6.4, Thm. 6.1, Fact 6.5, Thm. 6.2 | `Converse.lean` | `tfae_isAntitheorem_of_eval`, `tfae_isTheorem_of_eval`, `relSum_validSet_eq_antitheoremSet_union_theoremSet_of_eval`, `tfae_isAntitheoremAlg`, `tfae_isTheoremAlg`, `relSum_validSetAlg_eq_antitheoremSet_union_theoremSet`, `k3AntitheoremSet_eq_stAntitheoremSet`, `lpTheoremSet_eq_stTheoremSet`, `relSum_k3ValidSet_lpValidSet_eq`, `relProd_lpValidSet_k3ValidSet_eq_univ`, `stMinusValidSet_eq_relProd_lp_k3` |
| Sec. 7.1 (Def. 7.1, Lem. 7.1, Lem. 7.2, Lem. 7.3, Prop. 7.4, Prop. 7.5, Lem. 7.6, Thm. 7.7) | `Defs.lean`, `Duality.lean` | `IsNegationDual`, `k3ValidSet_ne_negInferenceSet_lpValidSet`, `SKFormula.dual_dual`, `relInv_dualInferenceSet`, `eval_dualValuation_dual`, `k3Valid_iff_lpValid_dual`, `stValid_iff_stValid_dual`, `IsOperationallyDual`, `k3ValidSet_eq_dual_relInv_lpValidSet` |
| Sec. 7.2–7.3 (Prop. 7.8, Cor. 7.1, Thm. 7.9, Thm. 7.10, Fact 7.1, Thm. 7.11, Thm. 7.12, Thm. 7.13) | `Duality.lean` | `IsStructurallyDual`, `valid_iff_antivalid_swap`, `k3ValidSet_eq_dual_lpAntivalidSet`, `k3AntivalidSet_eq_dual_lpValidSet`, `relInv_relProd`, `relInv_relSum`, `stAntivalidSet_eq_relSum`, `tsAntivalidSet_eq_relProd`, `stValidSet_eq_relProd_k3_dual_k3Antivalid` |
| Sec. 8.2 (ll. 1145–1157) | `Duality.lean` | `valid_dualFinset_iff_valid_negFinset`, `valid_dualFinset_iff_valid_negFinset_of_isLambdaFree`, `valid_eval_dualFinset_iff_valid_eval_negFinset`, `exists_bool_valid_dualFinset_not_valid_negFinset` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv_2401_03436/Defs.lean` | 1,446 |
| `Papers/arxiv_2401_03436/Relations.lean` | 503 |
| `Papers/arxiv_2401_03436/STProduct.lean` | 797 |
| `Papers/arxiv_2401_03436/TSSum.lean` | 387 |
| `Papers/arxiv_2401_03436/Converse.lean` | 870 |
| `Papers/arxiv_2401_03436/Duality.lean` | 1,075 |
| **Total (`Papers/arxiv_2401_03436/`)** | **5,078** |

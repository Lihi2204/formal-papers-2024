# Formalization of `arXiv:2408.16428v2` — *Collapsing Constructive and Intuitionistic Modal Logics*

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization (under standard Lean axioms `propext`,
`Classical.choice`, `Quot.sound`) of Leonardo Pacheco, *Collapsing Constructive and Intuitionistic
Modal Logics* ([arXiv:2408.16428v2](https://arxiv.org/abs/2408.16428),
`collapsing-c-and-i.tex`).

## Formalization Notes

The notes below record statement and proof-detail discrepancies identified while formalizing
Leonardo Pacheco, *Collapsing Constructive and Intuitionistic Modal Logics* (`arXiv:2408.16428v2`,
`collapsing-c-and-i.tex`). Each item cites the exact compiled
LaTeX location, provides a compiling Lean 4 counterexample on genuine models/frames satisfying all
standing assumptions of the paper, and identifies the amended definition and theorems in
`Papers/arxiv_2408_16428/` (all inside `namespace Arxiv240816428`).

---

### 1. $\Diamond$-Satisfaction Clause and Fallible-World Guard in Proposition 6

- **Compiled source location (`arXiv:2408.16428v2`)**: `collapsing-c-and-i.tex`, Section 2,
  line 187 (inductive definition of $M, w \models \Diamond\varphi$) and lines 233–236
  (Proposition 6 `\label{lem::classical-diamonds}`).
- **Note**:
  1. Line 187 states:
     $$M, w \models \Diamond\varphi \iff \text{for all } v \in W, \text{ there is } u \text{ such that } v R u \text{ and } M, u \models \varphi,$$
     omitting both the intuitionistic reachability condition $w \preceq v$ (which the paper itself
     uses on lines 240–246 and line 402) and the Mendler–de Paiva fallible-world disjunct
     $v \in W^\bot$. Because Definition 4 (lines 163–174) does not require fallible worlds to have
     $R$-successors, omitting $w \preceq v$ yields counterexamples to Proposition 6
     and soundness of $B_\Box$ even on $W^\bot = \emptyset$ models with disconnected worlds, and
     omitting $v \in W^\bot$ causes $\bot \to \Diamond\bot$ and fallible explosion to fail on a
     fallible `CKB`-model with empty $R$.
  2. Under the canonical Mendler–de Paiva satisfaction clause
     $$M, w \models \Diamond\varphi \iff \forall v \in W,\, w \preceq v \to \bigl(v \in W^\bot \lor \exists u \in W,\, v R u \land M, u \models \varphi\bigr),$$
     Proposition 6 (`\label{lem::classical-diamonds}`, line 236) holds for every world $w \notin W^\bot$
     (and everywhere on `IK`- and `IKB`-models where $W^\bot = \emptyset$), whereas at a fallible
     world $w \in W^\bot$ with no $R$-successors, $M, w \models \Diamond\varphi$ holds vacuously
     despite the absence of any $R$-successor.
- **Lean counterexamples (`Preliminaries.lean`)**:
  - `Arxiv240816428.CKModel.exists_ikbModel_not_satisfiesLiteralDia_dia_and_bBox`: exhibits a
    two-world `IKB`-model (`Fin 2`, $W^\bot = \emptyset$, $\preceq \,= \mathrm{Eq}$,
    $R = \{(0, 0)\}$, $V(p) = \{0\}$) where `0 R 0` and `0 ⊨ p`, yet under
    `Arxiv240816428.CKModel.SatisfiesLiteralDia` both `◇p` and `B_□ := p → □◇p` fail at world `0`.
  - `Arxiv240816428.CKModel.exists_ckbModel_not_satisfiesNoFallibleDia_bot_imp_dia_bot` and
    `Arxiv240816428.CKModel.exists_fallible_ckbModel_satisfies_dia_not_exists_rel`: exhibit a
    one-world fallible `CKB`-model ($W = W^\bot = \{0\}$, $R = \emptyset$) where `⊥ → ◇⊥` fails
    under `Arxiv240816428.CKModel.SatisfiesNoFallibleDia`, and where `M, 0 ⊨ ◇φ` holds for every
    $\varphi$ despite having no $R$-successor.
- **Amended definition and theorems (`Defs.lean`, `Preliminaries.lean`)**:
  - `Arxiv240816428.CKModel.Satisfies` implements the Mendler–de Paiva `◇`-clause with both
    $w \preceq v$ and $v \in W^\bot$, yielding unconditional intuitionistic monotonicity
    (`Arxiv240816428.CKModel.Satisfies.mono`) and fallible explosion
    (`Arxiv240816428.CKModel.satisfies_of_mem_fallible`) for all formulas.
  - `Arxiv240816428.CKModel.satisfies_dia_iff_of_isForwardConfluent` proves the general equivalence
    `M.Satisfies w φ.dia ↔ w ∈ M.fallible ∨ ∃ v, M.rel w v ∧ M.Satisfies v φ`, and
    `Arxiv240816428.CKModel.satisfies_dia_iff_exists_of_isForwardConfluent` /
    `Arxiv240816428.CKModel.satisfies_dia_iff_exists_of_isIKModel` recover the exact
    `∃ v, M.rel w v ∧ M.Satisfies v φ` equivalence on non-fallible worlds and all `IK`/`IKB`-models.

---

### 2. Forward Confluence Formula in Prose vs. Figure 1

- **Compiled source location (`arXiv:2408.16428v2`)**: `collapsing-c-and-i.tex`, Section 2,
  line 194 (definition of forward confluence).
- **Note**: Line 194 writes:
  > "The relation $R$ is forward confluent iff $w R v$ and $w \preceq w'$ implies there is $v'$ such that $v \preceq w' R v'$."
  Literally reading $v \preceq w' R v'$ as $v \preceq w' \land w' R v'$ leaves $v$ and $v'$ unrelated
  and forces $v \preceq w'$, whereas Figure 1 (`\label{figure::confluences}`, lines 211–214),
  Proposition 6 (line 244), Proposition 10 (line 313), and Lemma 14 (line 404) all use the
  standard condition $v \preceq v' \land w' R v'$. Under the literal condition
  $v \preceq w' \land w' R v'$ (`Arxiv240816428.CKFrame.IsLiteralForwardConfluent`),
  Proposition 10 fails even on a two-world symmetric
  `IKB`-frame.
- **Lean counterexample (`Preliminaries.lean`)**:
  - `Arxiv240816428.CKFrame.exists_symm_ikbFrame_isBackwardConfluent_not_isLiteralForwardConfluent`:
    exhibits the two-world symmetric `IKB`-frame on `Bool` ($W^\bot = \emptyset$,
    $\preceq \,= \mathrm{Eq}$, $x R y \iff x \ne y$), which is backward (and genuinely forward)
    confluent yet refutes `Arxiv240816428.CKFrame.IsLiteralForwardConfluent` at `false R true`
    with `false ⪯ false`.
- **Amended definition and theorem (`Defs.lean`, `Preliminaries.lean`)**:
  - `Arxiv240816428.CKFrame.IsForwardConfluent` formalizes
    $\forall w\, v\, w',\; w R v \to w \preceq w' \to \exists v',\; v \preceq v' \land w' R v'$,
    under which `Arxiv240816428.CKFrame.isForwardConfluent_iff_isBackwardConfluent_of_symm` holds
    unconditionally.

---

### 3. Formalization Notes on Compiled Proof Details

- **Compiled source locations (`arXiv:2408.16428v2`)**: `collapsing-c-and-i.tex`, Section 2,
  line 283 (proof of Proposition 9 `\label{prop::confluence-is-necessary-kb}`) and Section 3.2,
  line 520 (proof of Lemma 18 `\label{lem::verbose-proof-for-box}`).
- **Note**:
  1. In Proposition 9 (`\label{prop::confluence-is-necessary-kb}`, line 283), the proof defines
     $\preceq := W \times W \cup \{\langle v, v' \rangle\}$, which makes $\preceq$ the universal
     relation $W \times W$ so that $w \preceq v$ and $w \in V(P)$ would conflict with $V(P) = \{w\}$.
     Figure 2 (`\label{figure::confluence-is-necessary-kb}`, lines 290–298) shows the intended
     reflexive-transitive closure $\mathrm{Id}_W \cup \{\langle v, v' \rangle\}$.
  2. In Lemma 18 (`\label{lem::verbose-proof-for-box}`, line 520), the Zorn family requires
     $\varphi \notin X \cup Y$ for pairs $\langle X, Y \rangle$ extending $\langle \Upsilon, \Phi \rangle$
     with $\Gamma \subseteq \Phi \subseteq Y$, and line 522 asserts that $\langle \Upsilon, \Phi \rangle$
     satisfies this condition. Whenever $\varphi \in \Gamma$ and $\Box\varphi \notin \Gamma$, one
     already has $\varphi \in \Gamma \subseteq \Phi$, so $\varphi \notin \Upsilon \cup \Phi$ does not
     hold for $\langle \Upsilon, \Phi \rangle$. (Additionally, lines 480–483 and 524 argue for the
     disjunction property using classical negation $\neg\varphi, \neg\psi \in \Theta$ rather than an
     intuitionistic prime-extension step, and line 505 writes $\Diamond\varphi$ for $\Diamond\psi$.)
- **Lean witnesses (`Preliminaries.lean`, `Completeness.lean`)**:
  - `Arxiv240816428.CKModel.counterexampleSymmNotConfluent` (with
    `Arxiv240816428.CKModel.not_satisfies_bBoxAx_counterexampleSymmNotConfluent`) verifies
    Proposition 9 using the order from Figure 2.
  - `Arxiv240816428.CKFrame.exists_isCKBTheory_mem_notMem_box` constructs a consistent prime
    `CKB`-theory $\Gamma$ with $p \in \Gamma$ and $\Box p \notin \Gamma$.
- **Amended proof (`Completeness.lean`)**:
  - `Arxiv240816428.ckbCanonicalModel_box_witness` avoids any assumption $\varphi \notin Y$: it first
    extends the deductive closure of $\Gamma^\Box$ to a consistent prime `CKB`-theory $\Psi$
    omitting $\varphi$ via `Arxiv240816428.ModalLogic.exists_isConsistentPrimeTheory_of_notMem`,
    and then extends $\Gamma \cup \Diamond(\Psi)$ to a consistent prime `CKB`-theory $\Delta$
    satisfying $\Delta^\Box \subseteq \Psi$ via
    `Arxiv240816428.ckb_boxPreimage_mpClosure_union_dia_sub` and
    `Arxiv240816428.ModalLogic.exists_isConsistentPrimeTheory_boxPreimage_sub`.

## Source & Attribution

- **Title**: *Collapsing Constructive and Intuitionistic Modal Logics*
- **Author**: Leonardo Pacheco (Institute of Discrete Mathematics and Geometry, TU Wien)
- **Source**: https://arxiv.org/abs/2408.16428 (`arXiv:2408.16428v2`, `arXiv math.LO`, publication
  date `2024-08-29`)
- **Copyright**: Copyright © 2024 Leonardo Pacheco (retained by the original author under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is licensed under CC BY 4.0 "as-is" and
  "as-available" without warranties, subject to its Disclaimer of Warranties and Limitation of
  Liability (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv_2408_16428.lean` and
  `Papers/arxiv_2408_16428/*.lean`) and accompanying `README.md` files are an
  AI-generated formalization adapted from the source preprint: informal definitions, propositions,
  lemmas, theorems, and proofs were translated into Lean 4 declarations with machine-checked
  proofs. No endorsement by or affiliation with the original author or licensors is implied.

## Scope

- **Formalized scope**:
  - **Section 2 (Syntax, Logics, and Relational Semantics)**: Bimodal syntax over arbitrary
    universe-polymorphic variable carriers `P : Type u`, intuitionistic tautology substitution
    instances (bridged to `IntFormula` / `IntProvable`), modal logics closed under necessitation and
    modus ponens, `CK`, `CKB`, `IK`, `IKB = IK + {B_□, B_◇} = CKB + {FS, DP, N}`, direct Hilbert
    derivations of `CKB ⊢ N` and `CKB ⊢ DP`, Mendler–de Paiva `CK`-models with fallible worlds,
    forward and backward confluence, classical diamond equivalence under forward confluence, the
    3-world symmetric non-confluent countermodel to `B_□`, equivalence of forward and backward
    confluence for symmetric relations, de Groot–Shillito–Clouston semantic validation of `N`,
    `DP`, and `FS` in `CKB`-models, and full soundness and completeness of `CK`, `IK`, and `IKB`.
  - **Section 3 (Soundness, Canonical Model, and Collapse of `CKB` and `IKB`)**: Soundness of
    `CKB` and `IKB`, canonical model `M_c` of consistent prime `CKB`-theories (`W_c^⊥ = ∅`),
    symmetry and backward confluence of `~_c`, proof that `M_c` is an `IKB`-model, box-refutation
    witness, Truth Lemma, completeness of `CKB` with respect to `IKB`-models, the four-way `TFAE`
    equivalence (`CKB ⊢ φ ↔ IKB ⊢ φ ↔ CKB ⊨ φ ↔ IKB ⊨ φ`), and syntactic equality `CKB = IKB`.
  - **Section 4 (Extensions and Frame Semantics)**: Collapse of all constructive and intuitionistic
    extensions of `KB` (including `CDB = IDB`, `CTB = ITB`, `CKB5 = IKB5`, and `CS5 = IS5`, proved
    both for literal `4_□ := □□P → □P` and standard `□P → □□P` via `cs5Logic_eq_standard`),
    strict hierarchy `⊥ < CK < IK < CKB = IKB < ⊤`, and `Arxiv240816428.CKFrame.Validates` with
    finite frame checks for the axioms listed in Section 4's closing open characterization problem
    (the research question itself asks for necessary and sufficient frame conditions and is not a
    fixed proposition).

## Section-to-Module Mapping

| Source Location (`arXiv:2408.16428v2`) | Lean 4 Module | Key Contents (`namespace Arxiv240816428`) |
|:--- |:--- |:--- |
| Section 2 (Syntax, `intTautologies`, axiom schemas) & Section 4 (`4_□`..`D`) | `Papers.arxiv_2408_16428.Syntax` | `Arxiv240816428.BimodalFormula`, `Arxiv240816428.embedBimodal`, `intTautologies`, `boxPreimage`, `diaPreimage`, `kBoxAx`..`dAx`, `fourTransBoxAx`, `*Schema` |
| Section 2 (Modal logics, `CK`-models, confluence) & Section 4 (Extensions, frame validity) | `Papers.arxiv_2408_16428.Defs` | `ModalLogic`, `ckLogic`..`is5Logic`, `mpClosure`, `CKFrame`, `CKModel`, `Satisfies`, `IsForwardConfluent`, `IsBackwardConfluent`, `CKValid`..`IKBValid`, `CKFrame.Validates` |
| Section 2 (`\label{thm::ads}`–`\label{thm::dgsc}`) & Section 3.1 | `Papers.arxiv_2408_16428.Preliminaries` | `nAx_mem_ckbLogic`, `dpAx_mem_ckbLogic`, `satisfies_dia_iff_of_isForwardConfluent`, `counterexampleSymmNotConfluent`, `isForwardConfluent_iff_isBackwardConfluent_of_symm`, `satisfies_fsAx_of_isConfluent`, soundness, `CK < IK < IKB`, discrepancy witnesses |
| Section 2 (Completeness of `CK`, `IK`, `IKB`) & Zorn theory extensions | `Papers.arxiv_2408_16428.KnownCompleteness` | `IsPrimeTheory`, `IsConsistentPrimeTheory`, Zorn extension lemmas, `ckCanonicalModel`, `CKValid.mem_ckLogic`, `ikCanonicalModel`, `IKValid.mem_ikLogic`, `IKBValid.mem_ikbLogic` |
| Section 2 (`↔`), Section 3.2 (`\label{lem::sim_is_equiv}`–`\label{thm::completeness-CKB-IKB}`), Section 4 | `Papers.arxiv_2408_16428.Completeness` | `mem_ckLogic_iff_ckValid`, `mem_ikLogic_iff_ikValid`, `mem_ikbLogic_iff_ikbValid`, `ckbCanonicalModel_rel_symm`, `isBackwardConfluent_ckbCanonicalModel`, `isIKBModel_ckbCanonicalModel`, `ckbCanonicalModel_box_witness`, `ckbCanonicalModel_satisfies_iff`, `completeness_ckb_ikb_tfae`, `ckbLogic_eq_ikbLogic`, `DB`/`TB`/`KB5`/`S5` collapse, `cs5Logic_eq_standard`, `CKFrame.s5Fin2Frame` |

See `## Formalization Notes` for statement and proof-detail formalization notes.

## Build and Verification

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module 'Papers.arxiv_2408_16428'
```

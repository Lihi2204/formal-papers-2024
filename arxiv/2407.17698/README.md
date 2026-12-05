# Equidecomposable Magmas (`arXiv:2407.17698v1`)

Lean 4 formalization of Carles Cardó, *Equidecomposable magmas*, *Algebra Universalis* **81**, 57 (2020), `arXiv:2407.17698v1` (`equi.tex`).

All formalized statements, repaired theorems, and formal refutations in `Papers/arxiv_2407_17698/` are proved with zero `sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_17698`.

**Scope & Errata Notice**: Several key compiled claims in `arXiv:2407.17698v1` (Theorem 5.10, Examples 5.11(2) and 5.11(4), Lemma 7.10, Lemma 8.8, the converse of Theorem 8.10, and the general cyclic uniqueness in Example 8.11) are irreparably false as stated. Rather than asserting or wrapping false hypotheses, this formalization proves all sound definitions, upstream lemmas, sound directions, and independent theorems (including a repaired normalization proof of Theorem 8.2), commits standard-Lean-axioms disproof theorems and standing-hypothesis non-vacuity witnesses for each refuted claim, omits solely the strictly dependent downstream rank and cyclic-classification conclusions (see `## Refuted Key Results` below), and documents all refuted and repaired items in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Equidecomposable magmas*
- **Author(s)**: Carles Cardó
- **Copyright**: Copyright © 2024 Carles Cardó (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.17698 (`arXiv:2407.17698v1`); DOI: https://doi.org/10.1007/s00012-020-00685-3; Cardó, C., *Equidecomposable magmas*, *Algebra Universalis* 81, 57 (2020).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Refuted Key Results

Each refuted claim below is formally disproved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with all standing and local hypotheses intact; see [Formalization Notes](#formalization-notes) for mathematical explanations and counterexample constructions.

- **Theorem 5.10 (`equi.tex:609–623`, `arXiv:2407.17698v1`)**: The general split $M = \mathfrak{I}(M) \sqcup \mathfrak{F}(M)$ for equidecomposable magmas is disproved by `Papers.arxiv_2407_17698.AddMagma.not_forall_initialSubmagma_union_fullSubmagma_eq_univ` (with explicit counterexamples `Papers.arxiv_2407_17698.PlanarBinaryTree.initialSubmagma_union_fullSubmagma_ne_univ` and `Papers.arxiv_2407_17698.BinaryLanguage.initialSubmagma_union_fullSubmagma_ne_univ`, and standing-hypothesis non-vacuity witnesses `Papers.arxiv_2407_17698.AddMagma.punit_initialSubmagma_union_fullSubmagma_eq_univ`, `Papers.arxiv_2407_17698.FreeAddMagma.initialSubmagma_union_fullSubmagma_eq_univ`, `Papers.arxiv_2407_17698.PNatDiamondMagma.initialSubmagma_union_fullSubmagma_eq_univ`, and `Papers.arxiv_2407_17698.SeqMagma.initialSubmagma_union_fullSubmagma_eq_univ`). All sound parts of Theorem 5.10 ($\mathfrak{I}(M)$ is free, $M \setminus \mathfrak{I}(M)$ is a submagma, $\mathfrak{F}(M)$ is closed, and $\mathfrak{I}(M) \cap \mathfrak{F}(M) = \emptyset$) are proved in `FullAndSplit.lean`. See [Formalization Notes](#formalization-notes).
- **Example 5.11(2) (`equi.tex:632–635`, `arXiv:2407.17698v1`)**: The equality $\mathfrak{F}(\mathbf{Tree}) = \mathbf{Tree}_\infty$ is disproved by `Papers.arxiv_2407_17698.PlanarBinaryTree.fullSubmagma_ne_infiniteSubmagma` (exact characterization $\mathfrak{F}(\mathbf{Tree}) = \{\mathrm{fullInfiniteTree}\}$ proved in `Papers.arxiv_2407_17698.PlanarBinaryTree.fullSubmagma_eq_singleton_fullInfiniteTree`; witness `Papers.arxiv_2407_17698.PlanarBinaryTree.fullInfiniteTree_add_oneVertex_notMem_initial_union_full`; sound half $\mathfrak{I}(\mathbf{Tree}) = \mathbf{Tree}_{<\infty}$ proved in `Papers.arxiv_2407_17698.PlanarBinaryTree.initialSubmagma_eq_finiteSubmagma`). See [Formalization Notes](#formalization-notes).
- **Example 5.11(4) (`equi.tex:644–655`, `arXiv:2407.17698v1`)**: The characterizations $\mathbf{Lan} \oplus \mathbf{Lan} = \{L \mid \mathrm{First}(L) = \Sigma\}$ and both claimed equalities for $\mathfrak{I}(\mathbf{Lan})$ are disproved by `Papers.arxiv_2407_17698.BinaryLanguage.range_add_ne_setOf_firstSet_eq_sigma`, `Papers.arxiv_2407_17698.BinaryLanguage.initialSubmagma_ne_closure_one_union_range_add`, and `Papers.arxiv_2407_17698.BinaryLanguage.initialSubmagma_ne_closure_one_sup_prefixed` (with $\mathfrak{F}(\mathbf{Lan}) = \{\emptyset\}$ proved in `Papers.arxiv_2407_17698.BinaryLanguage.fullSubmagma_eq_singleton_empty`). See [Formalization Notes](#formalization-notes).
- **Lemma 7.10 (`equi.tex:948–981`, `arXiv:2407.17698v1`) and partial-function claim (`equi.tex:1022`)**: Strict decrease of $\beta$ under `StepV` is disproved by `Papers.arxiv_2407_17698.FinPres.not_beta_lt_of_stepV`; $\leadsto_2$-normalization from every firstly irreducible finite presentation to an irreducible presentation is disproved by `Papers.arxiv_2407_17698.FinPres.not_forall_isFirstlyIrreducible_refTransGen_step2_isIrreducible` (witness `Papers.arxiv_2407_17698.FinPres.erratum710Witness`, standing-hypothesis non-vacuity `Papers.arxiv_2407_17698.FinPres.exists_nonvacuous_firstlyIrreducible_step2_isIrreducible`); and the claim that every irreducible presentation's relations form a partial function on generators is disproved by `Papers.arxiv_2407_17698.FinPres.not_isGraph_of_isIrreducible` (witness `Papers.arxiv_2407_17698.FinPres.erratumIsGraphWitness`). Theorem 8.2 still holds and is proved directly via interleaved well-founded normalization bypassing Lemma 7.10. See [Formalization Notes](#formalization-notes).
- **Lemma 8.8 (`equi.tex:1066–1081`, `arXiv:2407.17698v1`)**: Unqualified injectivity of the generator projection $A \to \mathbb{E}(\varphi)$ is disproved by `Papers.arxiv_2407_17698.AddMagma.EMagma.not_forall_isEForm_injective_gen` (witness `Papers.arxiv_2407_17698.AddMagma.EMagma.rankCounterexamplePhi`, where $\mathbb{E}(\varphi) \cong \mathcal{I}$ via `Papers.arxiv_2407_17698.AddMagma.EMagma.rankCounterexampleEquivPUnit`). Valid injectivity results for $\Xi(\varphi)$, fixed generators, $|A| \le 1$, and $\varphi = \mathrm{id}$ are proved in `EMagmas.lean`. See [Formalization Notes](#formalization-notes).
- **Theorem 8.10 converse (`equi.tex:1090–1133`, `arXiv:2407.17698v1`) and Example 8.11 (`equi.tex:1135–1145`, `arXiv:2407.17698v1`)**: Sufficiency (`Papers.arxiv_2407_17698.AddMagma.EMagma.equivOfConjugation`), fixed-set bijectivity (`Papers.arxiv_2407_17698.AddMagma.EMagma.fixedSetEquivOfEquiv`), identity-side converses (`Papers.arxiv_2407_17698.AddMagma.EMagma.nonempty_equiv_of_right_iff_areConjugated`), and cyclic uniqueness at $y = 1$ (`Papers.arxiv_2407_17698.AddMagma.CyclicEquidecMagma.nonempty_equiv_gen_iff`) hold and are proved. The unrestricted converse $\mathbb{E}(\varphi) \cong \mathbb{E}(\psi) \implies \varphi, \psi$ conjugated is disproved by `Papers.arxiv_2407_17698.AddMagma.EMagma.not_forall_isEForm_equiv_iff_areConjugated` and `Papers.arxiv_2407_17698.AddMagma.EMagma.not_forall_unit_isEForm_equiv_iff_areConjugated`, and the cyclic uniqueness $\mathcal{C}_x \cong \mathcal{C}_y \iff x = y$ is disproved by `Papers.arxiv_2407_17698.AddMagma.CyclicEquidecMagma.not_forall_equiv_iff_eq` (with explicit infinite nontrivial isomorphism witness `Papers.arxiv_2407_17698.AddMagma.CyclicEquidecMagma.counterexampleEquiv`). See [Formalization Notes](#formalization-notes).

Downstream results not formalized (depend on refuted Lemma 8.8 / Theorem 8.10 converse): any unqualified rank invariance (uniqueness of generator count up to isomorphism for arbitrary $\mathbb{E}(\varphi)$) and the unqualified bijection between cyclic $\mathbb{E}$-magmas $\mathcal{C}_x$ and elements $x \in \mathbb{M}$ (Example 8.11, `equi.tex:1140–1145`).

## Repaired Statement Discrepancies

Several local discrepancies in `arXiv:2407.17698v1` are counterexampled and formalized in sharp repaired form (detailed in [Formalization Notes](#formalization-notes)):

- **Section 2, Lemma 2.8 (`equi.tex:232–233`)**: Failure of $(\langle \cdot \rangle, \mathcal{G})$ to form a Galois connection (`FreeAddMagma.not_monotone_minGenSet`, `FreeAddMagma.not_antitone_minGenSet`, `FreeAddMagma.not_galoisConnection_closure_minGenSet`, `FreeAddMagma.not_galoisConnection_nonempty_closure_minGenSet`); companion Galois insertion `AddSubsemigroup.giClosure` and order isomorphism on closed submagmas `FreeAddMagma.closedSubmagmaOrderIso`.
- **Section 3, Example 3.7 & Section 4, Example 4.2 (`equi.tex:325, 338, 397–399`)**: Exact disjointness hypotheses in `Set.eq_and_eq_of_union_eq_of_disjoint`, $y \ne \varepsilon$ in `BinaryLanguage.IsPrefixFree`, exclusion of $\emptyset$ in `BinaryLanguage.nonemptyFiniteSubmagma`, and the failure of $|LL'| = |L|\cdot|L'|$ (`BinaryLanguage.exists_nonemptyFinite_ncard_mul_ne`) repaired to $|LL'| \le |L|\cdot|L'|$ (`BinaryLanguage.ncard_toLanguage_mul_le`) with equality for prefix-free $L$ (`BinaryLanguage.ncard_toLanguage_mul_eq_of_isPrefixFree`).
- **Section 7, Lemma 7.9 (`equi.tex:908–946`)**: Steps `(I)` and `(II)` need not strictly decrease $\alpha$ (`FinPres.not_alpha_lt_of_stepI`, `FinPres.not_alpha_lt_of_stepII`); termination and existence of a firstly irreducible form (`FinPres.exists_refTransGen_step1_isFirstlyIrreducible`) are proved via the exponential pair-length weight `FinPres.weight₁`.
- **Section 8, Theorem 8.2 (`equi.tex:996–1028`)**: The paper's proof reduces via Lemma 7.10; the formalization proves `AddMagma.IsFinitelyPresentedEquidec.exists_isEForm_emagma` cleanly by interleaved well-founded normalization bypassing Lemma 7.10.

## Canonical Representations

- **Additive magmas & submagmas**: `(M : Type*) [Add M]` (possibly empty), trivial one-element magma $\mathcal{I} = \{0\}$ via `PUnit`, submagmas via `AddSubsemigroup M`.
- **Free magmas & positive integers**: `FreeAddMagma A` for $\mathbb{M}_A$, `CyclicFreeAddMagma := FreeAddMagma Unit` for $\mathbb{M}$, `ℕ+` (`PNat`) for $\mathbb{N} = \{1, 2, 3, \dots\}$.
- **Trees, languages, sequences & diamond magma**: `LabelledPlanarTree α` / `PlanarBinaryTree` for $\mathbf{Tree}$, `BinaryLanguage` wrapping Mathlib's `Language Bool` for $\mathbf{Lan}$, `SeqMagma X` wrapping `ℕ → X` for $\mathbf{Seq}(X)$, and `PNatDiamondMagma` for $\mathbb{N}_\diamond$.
- **Congruences, presentations & $\mathbb{E}$-magmas**: `AddCon M` for congruences, `AddMagma.closedAddConGen R` for $\boxminus(R)$, `AddMagma.PresentedEquidec A R` for $\langle A \mid R \rangle_\boxminus$, `AddMagma.EquidecFreeProd M N` for $M * N$, `FinPres α` for computable finite presentations, `AddMagma.EMagma φ` for $\mathbb{E}(\varphi)$, `AddMagma.CyclicEquidecMagma x` for $\mathcal{C}_x$, `NonEMagmaJT` for Example 8.7, and `JonssonTarski` for Jónsson–Tarski algebras.

## Module Map

| Module | Sections Covered | Main Contents |
| :--- | :--- | :--- |
| [Papers/arxiv_2407_17698.lean](Papers/arxiv_2407_17698/) | All | Root export importing all 14 modules |
| [EquidecDefs.lean](Papers/arxiv_2407_17698/EquidecDefs.lean) | Sec. 2.1–2.4, Def. 3.1 | `IsEquidecAddMagma`, `FreeAddMagma` API, `genLevel`, `eval` |
| [ClosedAndMinGen.lean](Papers/arxiv_2407_17698/ClosedAndMinGen.lean) | Sec. 2.5–2.6, Lem. 6.2 | Closed sets, `minGenSet`, Galois errata, order iso |
| [EquidecExamples.lean](Papers/arxiv_2407_17698/EquidecExamples.lean) | Sec. 3 (Ex. 3.2–3.8, Prop. 3.5) | Finite/medial collapse, poly equations, `PolyDerived`, semiringoids |
| [InitialAndGraded.lean](Papers/arxiv_2407_17698/InitialAndGraded.lean) | Sec. 4, Thm. 5.12, Ex. 5.13 | Graded/semigraded/initial/free TFAE, `PNatExpMagma`, products |
| [TreesAndLanguages.lean](Papers/arxiv_2407_17698/TreesAndLanguages.lean) | Ex. 3.4, 3.7, 3.8, 4.1, 4.2 | `PlanarBinaryTree`, `BinaryLanguage`, $\Psi$, cardinality erratum |
| [QuotientsAndCongruences.lean](Papers/arxiv_2407_17698/QuotientsAndCongruences.lean) | Sec. 6, Sec. 7.1–7.3, Sec. 8 carriers | Closed congruences, $\boxminus(R)$, presentations, free products, `EMagma` |
| [PresentationsAndReductions.lean](Papers/arxiv_2407_17698/PresentationsAndReductions.lean) | Sec. 7 (Ex. 7.4(1), Not. 7.5) | Basic presentations, `substGen`, `elimGenEquiv`, `pairSupport` |
| [EMagmas.lean](Papers/arxiv_2407_17698/EMagmas.lean) | Ex. 8.4, Lem. 8.8, Def. 8.9, Thm. 8.10, Ex. 8.11 | Fixed sets, conjugation, Lemma 8.8 / Thm. 8.10 / Ex. 8.11 disproofs |
| [NonEMagmaExamples.lean](Papers/arxiv_2407_17698/NonEMagmaExamples.lean) | Ex. 8.7 | `NonEMagmaJT`, redundancy of finite subsets, non-f.p. proof |
| [DiamondAndPresentationExamples.lean](Papers/arxiv_2407_17698/DiamondAndPresentationExamples.lean) | Ex. 5.4, Ex. 7.4(2)–(5) | `PNatDiamondMagma`, $\mathcal{C}_{3_+} \cong \mathcal{C}_{3_-}^{\mathrm{op}}$, presented trees/languages |
| [FullAndSplit.lean](Papers/arxiv_2407_17698/FullAndSplit.lean) | Sec. 5 (Def. 5.1–Ex. 5.11), Ex. 8.4 | `IsFull`, `SeqMagma`, `fullSubmagma`, Thm. 5.10 & Ex. 5.11 disproofs |
| [PresentationReductions.lean](Papers/arxiv_2407_17698/PresentationReductions.lean) | Def. 7.6, Lem. 7.7, 7.9, 7.10 | Reduction steps `(I)`–`(VII)`, repaired Lem. 7.9, Lem. 7.10 disproofs |
| [JonssonTarski.lean](Papers/arxiv_2407_17698/JonssonTarski.lean) | Ex. 5.5, Ex. 8.7, Rem. 8.12 | `JonssonTarski`, `NonEMagmaJT` freeness, JT Thm. 5, non-freeness |
| [EMagmaCharacterization.lean](Papers/arxiv_2407_17698/EMagmaCharacterization.lean) | Rem. 7.8, Thm. 8.2, Ex. 8.3, Rem. 8.6 | Ordinary presentations, repaired Thm. 8.2, Ex. 8.3, `EMagma` products |

## Build & Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2407_17698
lake exe axioms --module Papers.arxiv_2407_17698
```

## Formalization Notes

### Formalization Errata and Statement Notes: `arXiv:2407.17698v1`

This section records all statement discrepancies identified while formalizing Carles Cardó, *Equidecomposable magmas* (*Algebra Universalis* **81**, 57 (2020), `arXiv:2407.17698v1`, `equi.tex`).

Every counterexample, disproof, standing-hypothesis non-vacuity witness, and repaired theorem below is formally verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2407_17698`.

---

### Refuted Statements (With Formal Disproofs)

### 1. Theorem 5.10 (`equi.tex:609–623`, `arXiv:2407.17698v1`)

- **Statement in source**: Every equidecomposable magma splits as $M = \mathfrak{I}(M) \sqcup \mathfrak{F}(M)$, where $\mathfrak{I}(M)$ is the initial part and $\mathfrak{F}(M)$ is the largest full submagma (with $M \setminus \mathfrak{I}(M) = \mathfrak{F}(M)$).
- **Mathematical note**: The sound components of Theorem 5.10 hold and are proved (`AddMagma.isFree_initialSubmagma`, `AddMagma.complInitialSubmagma`, `AddMagma.isClosed_fullSubmagma`, `AddMagma.disjoint_initialSubmagma_fullSubmagma`). However, line 618 infers from $z \in M \setminus \mathfrak{I}(M)$ having no indecomposable decomposition step that $M \setminus \mathfrak{I}(M)$ is full, overlooking mixed sums $x + y \in M \setminus \mathfrak{I}(M)$ in which $x \in \mathfrak{I}(M)$ and $y \in M \setminus \mathfrak{I}(M)$ (or symmetrically). Consequently, $M \setminus \mathfrak{I}(M)$ need not be full and $\mathfrak{I}(M) \cup \mathfrak{F}(M)$ need not cover $M$.
- **Formal disproof and witnesses (`FullAndSplit.lean`)**:
  - Universal refutation: `Papers.arxiv_2407_17698.AddMagma.not_forall_initialSubmagma_union_fullSubmagma_eq_univ`.
  - Concrete witnesses: `Papers.arxiv_2407_17698.PlanarBinaryTree.initialSubmagma_union_fullSubmagma_ne_univ` (via `t + oneVertex`, where `t = fullInfiniteTree`) and `Papers.arxiv_2407_17698.BinaryLanguage.initialSubmagma_union_fullSubmagma_ne_univ` (via `empty + 1 = { [true] }`).
  - Standing-hypothesis non-vacuity witnesses: `Papers.arxiv_2407_17698.AddMagma.punit_initialSubmagma_union_fullSubmagma_eq_univ`, `Papers.arxiv_2407_17698.FreeAddMagma.initialSubmagma_union_fullSubmagma_eq_univ`, `Papers.arxiv_2407_17698.PNatDiamondMagma.initialSubmagma_union_fullSubmagma_eq_univ`, and `Papers.arxiv_2407_17698.SeqMagma.initialSubmagma_union_fullSubmagma_eq_univ`.

### 2. Example 5.11(2) (`equi.tex:632–635`, `arXiv:2407.17698v1`)

- **Statement in source**: $\mathfrak{I}(\mathbf{Tree}) = \mathbf{Tree}_{<\infty} \cong \mathbb{M}$ and $\mathfrak{F}(\mathbf{Tree}) = \mathbf{Tree}_\infty$.
- **Mathematical note**: The initial-part equality $\mathfrak{I}(\mathbf{Tree}) = \mathbf{Tree}_{<\infty}$ holds and is proved (`Papers.arxiv_2407_17698.PlanarBinaryTree.initialSubmagma_eq_finiteSubmagma`). However, in any full submagma $N \subseteq \mathbf{Tree}$, coinductive bisimulation on bit-paths forces every member of $N$ to equal the complete infinite binary tree `t = LabelledPlanarTree.fullInfiniteTree`. Hence $\mathfrak{F}(\mathbf{Tree}) = \{t\}$, whereas $t + \circ \in \mathbf{Tree}_\infty \setminus \mathfrak{F}(\mathbf{Tree})$.
- **Formal disproof and characterization (`FullAndSplit.lean`)**:
  - Disproof: `Papers.arxiv_2407_17698.PlanarBinaryTree.fullSubmagma_ne_infiniteSubmagma`.
  - Sharp characterization: `Papers.arxiv_2407_17698.PlanarBinaryTree.fullSubmagma_eq_singleton_fullInfiniteTree`.
  - Separating element: `Papers.arxiv_2407_17698.PlanarBinaryTree.fullInfiniteTree_add_oneVertex_notMem_initial_union_full`.

### 3. Example 5.11(4) (`equi.tex:644–655`, `arXiv:2407.17698v1`)

- **Statement in source**: $\mathbf{Lan} \oplus \mathbf{Lan} = \{L \in \mathbf{Lan} \mid \mathrm{First}(L) = \Sigma\}$ and $\mathfrak{I}(\mathbf{Lan}) = \langle \varepsilon \rangle \vee \langle \alpha \mathbf{Lan} \cup \beta \mathbf{Lan} \rangle = \langle \{\varepsilon\} \cup (\mathbf{Lan} \oplus \mathbf{Lan}) \rangle$.
- **Mathematical note**: Both $\emptyset = \emptyset \oplus \emptyset$ and $\{[\mathrm{false}]\} = \{\varepsilon\} \oplus \emptyset$ belong to $\mathbf{Lan} \oplus \mathbf{Lan}$ yet have $\mathrm{First}(\emptyset) = \emptyset \ne \Sigma$ and $\mathrm{First}(\{[\mathrm{false}]\}) = \{\alpha\} \ne \Sigma$. Moreover, every language in $\langle \{\varepsilon\} \cup (\mathbf{Lan} \oplus \mathbf{Lan}) \rangle$ is either $\{\varepsilon\}$ or decomposable (missing $\varepsilon$), whereas $L_0 = \{\varepsilon, [\mathrm{false}]\}$ is indecomposable in $\mathbf{Lan}$ and lies outside both claimed right-hand sides.
- **Formal disproofs (`FullAndSplit.lean`)**:
  - `Papers.arxiv_2407_17698.BinaryLanguage.range_add_ne_setOf_firstSet_eq_sigma`.
  - `Papers.arxiv_2407_17698.BinaryLanguage.initialSubmagma_ne_closure_one_union_range_add`.
  - `Papers.arxiv_2407_17698.BinaryLanguage.initialSubmagma_ne_closure_one_sup_prefixed`.
  - Exact description of $\mathfrak{F}(\mathbf{Lan})$: `Papers.arxiv_2407_17698.BinaryLanguage.fullSubmagma_eq_singleton_empty`.

### 4. Lemma 7.10 (`equi.tex:948–981`, `arXiv:2407.17698v1`) and Partial-Function Claim (`equi.tex:1022`)

- **Statement in source**: Every firstly irreducible finite presentation $(A \mid R)$ either is already secondly irreducible or reduces in finitely many $\leadsto_2$ steps (using transformations `(IV)`–`(VII)`) to an irreducible presentation; the proof claims $\beta(P') < \beta(P)$ decreases at each step and that $\leadsto_2$ preserves first irreducibility. On line 1022 of the proof of Theorem 8.2, irreducibility is also claimed to imply that $R$ defines a partial function $A \to \mathbb{M}_A$.
- **Mathematical note**:
  1. Adding a missing diagonal relation via `(V)` increases $\beta_2 = |R|$ by $1$ and decreases $\beta_4$ by $1$; when the added relation is $(a, a)$ with $a \in A$, it also increases $\beta_3 = |R \cap (\mathbb{M}_A \times A)|$ by $1$, so $\beta$ strictly increases (from $2$ to $3$ on $\langle 0 \mid \emptyset \rangle$).
  2. Transformation `(VII)` substitutes $a \mapsto y$ across all relations. Starting from the firstly irreducible presentation $P_0 = \langle 0, 1 \mid 0 \approx 1 + 1 \rangle$, `(VII)` produces $\langle 1 \mid 1 + 1 \approx 1 + 1 \rangle$, which fails first irreducibility; every presentation reachable from $P_0$ via $\leadsto_2$ remains reducible.
  3. On `erratumIsGraphWitness` $= \langle 0, 1 \mid 0 \approx 1,\; 0 \approx 0 + 0,\; 1 \approx 1 + 1 \rangle$, the presentation is irreducible (neither `(I)`–`(III)` nor `(IV)`–`(VII)` applies), yet $R$ contains both $(0, 1)$ and $(0, 0 + 0)$ with $1 \ne 0 + 0$.
- **Formal disproofs and witnesses (`PresentationReductions.lean`)**:
  - Measure $\beta$ refutation: `Papers.arxiv_2407_17698.FinPres.not_beta_lt_of_stepV`.
  - Lemma 7.10 refutations: `Papers.arxiv_2407_17698.FinPres.exists_firstlyIrreducible_forall_step2_not_isIrreducible` and `Papers.arxiv_2407_17698.FinPres.not_forall_isFirstlyIrreducible_refTransGen_step2_isIrreducible` (witness `Papers.arxiv_2407_17698.FinPres.erratum710Witness`).
  - Standing-hypothesis non-vacuity: `Papers.arxiv_2407_17698.FinPres.exists_nonvacuous_firstlyIrreducible_step2_isIrreducible`.
  - Partial-function refutation: `Papers.arxiv_2407_17698.FinPres.not_isGraph_of_isIrreducible` (witness `Papers.arxiv_2407_17698.FinPres.erratumIsGraphWitness`).
  - Note on Theorem 8.2: Theorem 8.2 itself holds unconditionally on finite presentations and is proved in `EMagmaCharacterization.lean` by interleaved well-founded normalization bypassing Lemma 7.10.

### 5. Lemma 8.8 (`equi.tex:1066–1081`, `arXiv:2407.17698v1`)

- **Statement in source**: For every E-form mapping $\varphi : A \to \mathbb{M}_A$, the generator projection $\pi : A \to \pi(A) \subseteq \mathbb{E}(\varphi)$ is a bijection.
- **Mathematical note**: Lines 1072–1080 correctly establish that distinct generators cannot be identified by the pure equivalence closure $\Xi(\varphi)$ (`FreeAddMagma.IsEForm.eqvGen_iff`, `FreeAddMagma.IsEForm.eqvGen_of_iff`). However, congruence compatibility on sums in $\Theta(\varphi) \subseteq \boxminus(\varphi)$ can force distinct generators to collapse. For $A = \{0, 1\}$ with $\varphi(0) = 0 + 1$ and $\varphi(1) = (0 + 1) + 1$, $\varphi$ is in E-form, yet $[1] = ([0] + [1]) + [1] = [0] + [1] = [0]$ in $\mathbb{E}(\varphi)$, collapsing $\mathbb{E}(\varphi)$ to the trivial magma $\mathcal{I}$.
- **Formal disproof and valid fragments (`EMagmas.lean`)**:
  - Refutation: `Papers.arxiv_2407_17698.AddMagma.EMagma.not_forall_isEForm_injective_gen`.
  - Counterexample witness: `Papers.arxiv_2407_17698.AddMagma.EMagma.rankCounterexamplePhi`, `Papers.arxiv_2407_17698.AddMagma.EMagma.isEForm_rankCounterexamplePhi`, `Papers.arxiv_2407_17698.AddMagma.EMagma.not_injective_gen_rankCounterexamplePhi`, and collapse `Papers.arxiv_2407_17698.AddMagma.EMagma.rankCounterexampleEquivPUnit`.
  - Proved valid special cases: `Papers.arxiv_2407_17698.FreeAddMagma.IsEForm.eqvGen_of_iff`, `Papers.arxiv_2407_17698.AddMagma.EMagma.gen_injOn_fixedSet`, `Papers.arxiv_2407_17698.AddMagma.EMagma.gen_injective_of_subsingleton`, and `Papers.arxiv_2407_17698.AddMagma.EMagma.gen_injective_of_eq_of`.

### 6. Theorem 8.10 Converse (`equi.tex:1090–1133`, `arXiv:2407.17698v1`) and Example 8.11 (`equi.tex:1135–1145`, `arXiv:2407.17698v1`)

- **Statement in source**: $\mathbb{E}(\varphi) \cong \mathbb{E}(\psi)$ if and only if $\varphi$ and $\psi$ are conjugated (Theorem 8.10), and $\mathcal{C}_x \cong \mathcal{C}_y \iff x = y$ for all $x, y \in \mathbb{M}$ (Example 8.11).
- **Mathematical note**:
  - Sufficiency ($\varphi, \psi$ conjugated $\implies \mathbb{E}(\varphi) \cong \mathbb{E}(\psi)$), induced bijections on fixed generator sets, and the equivalence when one mapping is the identity (`AddMagma.EMagma.equivOfConjugation`, `AddMagma.EMagma.fixedSetEquivOfEquiv`, `AddMagma.EMagma.nonempty_equiv_of_right_iff_areConjugated`, and $\mathcal{C}_x \cong \mathcal{C}_1 \iff x = 1$ in `AddMagma.CyclicEquidecMagma.nonempty_equiv_gen_iff`) all hold and are proved.
  - The unrestricted converse of Theorem 8.10 fails in two independent ways: (1) `rankCounterexamplePhi` on two generators and $1 \mapsto 2$ on one generator both present $\mathcal{I}$ without being conjugated (`AddMagma.EMagma.rankCounterexampleEquivTwo`, `AddMagma.EMagma.not_areConjugated_rankCounterexample_two`); and (2) even over a single generator (where $\pi$ is injective), an isomorphism $\mathbb{E}(\varphi) \cong \mathbb{E}(\psi)$ need not map generators to generators. Concretely, taking $L = 2 + (2 + 2)$ and $R = (1 + 2) + (1 + 2)$ in $\mathbb{M}$, $L \ne R$, yet $\mathcal{C}_L \cong \mathcal{C}_R$ is an infinite nontrivial equidecomposable magma via $[1]_L \mapsto [1 + 2]_R$ and $[1]_R \mapsto [2]_L$.
- **Formal disproofs and witnesses (`EMagmas.lean`)**:
  - Converse refutations: `Papers.arxiv_2407_17698.AddMagma.EMagma.not_forall_isEForm_equiv_iff_areConjugated` and `Papers.arxiv_2407_17698.AddMagma.EMagma.not_forall_unit_isEForm_equiv_iff_areConjugated`.
  - Cyclic classification refutation: `Papers.arxiv_2407_17698.AddMagma.CyclicEquidecMagma.not_forall_equiv_iff_eq` (with distinct terms `Papers.arxiv_2407_17698.CyclicFreeAddMagma.cyclicCounterexampleLeft_ne_right`, explicit isomorphism `Papers.arxiv_2407_17698.AddMagma.CyclicEquidecMagma.counterexampleEquiv`, and infinite non-triviality `Papers.arxiv_2407_17698.AddMagma.CyclicEquidecMagma.instInfiniteCyclicCounterexampleLeft`).
- **Omitted downstream results**: Unqualified rank invariance (uniqueness of generator cardinality up to isomorphism for arbitrary $\mathbb{E}(\varphi)$) and the unqualified bijection between cyclic $\mathbb{E}$-magmas $\mathcal{C}_x$ and elements $x \in \mathbb{M}$ depend on the refuted claims above and are not formalized.

---

### Repaired Statement Discrepancies (With Counterexamples and Sharp Formulations)

### 1. Section 2, Lemma 2.8 — Galois Connection Remark (`equi.tex:232–233`, `arXiv:2407.17698v1`)

- **Discrepancy**: The concluding remark states that $\langle \cdot \rangle$ and $\mathcal{G}$ form a Galois connection between subsets and non-empty submagmas of $\mathbb{M}_A$. While the three preceding claims of Lemma 2.8 hold unconditionally (`FreeAddMagma.isLeast_minGenSet`, `FreeAddMagma.closure_minGenSet`, `FreeAddMagma.minGenSet_closure_subset`), $\mathcal{G}$ is neither monotone nor antitone: in $\mathbb{M}$, taking $X = \{2\}$ and $N = \mathbb{M}$ gives $\langle X \rangle \le N$ while $X \not\subseteq \{1\} = \mathcal{G}(N)$.
- **Formal counterexamples & repairs (`ClosedAndMinGen.lean`)**:
  - Counterexamples: `Papers.arxiv_2407_17698.FreeAddMagma.not_monotone_minGenSet`, `Papers.arxiv_2407_17698.FreeAddMagma.not_antitone_minGenSet`, `Papers.arxiv_2407_17698.FreeAddMagma.not_galoisConnection_closure_minGenSet`, and `Papers.arxiv_2407_17698.FreeAddMagma.not_galoisConnection_nonempty_closure_minGenSet`.
  - Sharp repairs: the Galois insertion between $\langle \cdot \rangle$ and submagma coercion on arbitrary magmas (`Papers.arxiv_2407_17698.AddSubsemigroup.giClosure`), and the order isomorphism between closed submagmas of $\mathbb{M}_A$ and subsets of $A$ (`Papers.arxiv_2407_17698.FreeAddMagma.closedSubmagmaOrderIso`).

### 2. Section 3, Example 3.7 (`equi.tex:325, 338`) & Section 4, Example 4.2 (`equi.tex:397–399`)

- **Discrepancies**:
  1. Example 3.7 assumes pairwise disjointness of all pairs among $X, Y, Z, T$ to deduce $X = Z$ and $Y = T$ from $X \cup Y = Z \cup T$; only $X \cap T = \emptyset$ and $Z \cap Y = \emptyset$ are required (`Papers.arxiv_2407_17698.Set.eq_and_eq_of_union_eq_of_disjoint`). Prefix-freeness likewise requires $y \ne \varepsilon$ (`Papers.arxiv_2407_17698.BinaryLanguage.IsPrefixFree`), and decomposability in $\mathbf{Lan}$ is $\varepsilon \notin L$ (`Papers.arxiv_2407_17698.BinaryLanguage.isDecomposable_iff_nil_notMem`).
  2. Example 4.2 writes $\mathbf{Fin}$ for finite languages with $\ell(L) = |L| \in \mathbb{N}_+$ and states $\ell(LL') = \ell(L)\ell(L')$. Non-emptiness of $L$ is needed for $|L| \in \mathbb{N}_+$ (`Papers.arxiv_2407_17698.BinaryLanguage.nonemptyFiniteSubmagma`), and cardinality under language concatenation satisfies $|LL'| \le |L|\cdot|L'|$ rather than equality in general: for $L = \{\varepsilon, \alpha\}$, $LL = \{\varepsilon, \alpha, \alpha\alpha\}$ has cardinality $3 \ne 4 = |L|\cdot|L|$.
- **Formal counterexample & repairs (`TreesAndLanguages.lean`)**:
  - Counterexample: `Papers.arxiv_2407_17698.BinaryLanguage.exists_nonemptyFinite_ncard_mul_ne`.
  - Repairs: `Papers.arxiv_2407_17698.BinaryLanguage.nonemptyFiniteSubmagma`, `Papers.arxiv_2407_17698.BinaryLanguage.cardGradation`, `Papers.arxiv_2407_17698.BinaryLanguage.ncard_toLanguage_add`, `Papers.arxiv_2407_17698.BinaryLanguage.ncard_toLanguage_mul_le`, and exact equality for prefix-free left factor `Papers.arxiv_2407_17698.BinaryLanguage.ncard_toLanguage_mul_eq_of_isPrefixFree`.

### 3. Section 7, Lemma 7.9 (`equi.tex:908–946`, `arXiv:2407.17698v1`)

- **Discrepancy**: The statement of Lemma 7.9 (every finite presentation $\leadsto_1$-reduces to a firstly irreducible presentation) is true, but the proof asserts that $\alpha(R) = \max_{(x, y) \in R} \max(\ell(x), \ell(y))$ strictly decreases under `(I)`, `(II)`, and `(III)`. Because other untouched relations in $R$ can achieve the maximum length (or, under `(II)`, the kept pair $(a, y)$ may itself achieve the maximum length), $\alpha(R') = \alpha(R)$ can occur.
- **Formal counterexamples & repair (`PresentationReductions.lean`)**:
  - Counterexamples: `Papers.arxiv_2407_17698.FinPres.not_alpha_lt_of_stepI` and `Papers.arxiv_2407_17698.FinPres.not_alpha_lt_of_stepII`.
  - Repair: Using the exponential pair-length weight `Papers.arxiv_2407_17698.FinPres.weight₁` bounded by the invariant initial maximum $M = \alpha(P)$, steps `(I)`, `(II)`, and `(III)` strictly decrease `weight₁ M` (`mkStepI_decreases`, `mkStepII_decreases`, `mkStepIII_decreases`), proving Lemma 7.9 in `Papers.arxiv_2407_17698.FinPres.exists_refTransGen_step1_isFirstlyIrreducible`.

### 4. Section 8, Theorem 8.2 Proof Path (`equi.tex:996–1028`, `arXiv:2407.17698v1`)

- **Discrepancy**: The source proof of Theorem 8.2 invokes Lemma 7.10 to reduce an arbitrary finite presentation to an irreducible one and then claims its relations form a partial function (both refuted above).
- **Formal repair (`EMagmaCharacterization.lean`)**: Every finitely presented equidecomposable magma is nonetheless isomorphic to an $\mathbb{E}$-magma `AddMagma.EMagma φ` for an E-form mapping $\varphi : B \to \mathbb{M}_B$ on a finite set $B$. The formal proof `Papers.arxiv_2407_17698.AddMagma.IsFinitelyPresentedEquidec.exists_isEForm_emagma` establishes Theorem 8.2 via interleaved well-founded normalization on generator cardinality and `weight₁`-augmented step measures bypassing Lemma 7.10.

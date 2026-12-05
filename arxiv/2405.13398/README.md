# Agent-Knowledge Logic for Alternative Epistemic Logic

This directory contains a Lean 4 formalization of Yuki Nishimura, *Agent-Knowledge Logic for
Alternative Epistemic Logic* (`arXiv:2405.13398`, EPTCS 415, 2024, pp. 77–92,
DOI `10.4204/EPTCS.415.10`).

**Important scope note**: All definitions, constructions, examples, and results from Sections 2, 3,
4, and 5.1 — including the embedding of epistemic logic into agent-knowledge logic (Theorem 4.1),
frame-property preservation (Proposition 4.8), and soundness of the tableau calculus
$\mathbf{T}_{\mathrm{AK}}$ (`main.tex:674`) — are formally proved. In Section 5.2, six claims
regarding termination, equivalence relations, model existence, and completeness of the literal
tableau calculus $\mathbf{T}_{\mathrm{AK}}$ (Lemma 5.6, Lemma 5.8, Theorem 5.9, the unnumbered
equivalence-relation claim at `main.tex:686`, Lemma 5.13, and Theorem 5.14) are false under the
paper's literal definitions and are formally **refuted** by verified counterexamples under standard
Lean axioms (see [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes)).
Corollary 5.15 (decidability, `main.tex:728-730`) depends on the refuted Theorems 5.9 and 5.14 and
is therefore omitted.

## Source & Attribution

- **Title**: *Agent-Knowledge Logic for Alternative Epistemic Logic*
- **Author(s)**: Yuki Nishimura
- **Copyright**: Copyright © 2024 Yuki Nishimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.13398 (`arXiv:2405.13398`); DOI: https://doi.org/10.4204/EPTCS.415.10; EPTCS 415, 2024, pp. 77-92
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

- `Papers/arxiv_2405_13398.lean`: umbrella export module.
- `Papers/arxiv_2405_13398/Defs.lean`: syntax, semantics, and basic results for epistemic logic
  (EL, Section 2.1, connected to `MultiModal.KripkeFrame` and `MultiModal.Formula`), Facebook logic
  (FB, Section 2.2, plus the Section 3.2 counterexample `exists_fbModel_not_atNom_know_imp_var`),
  logic of hide and seek (LHS, Section 2.3), and agent-knowledge logic (AK, Section 3, including
  `validAK_andy_inference`, `prop_3_5`, and non-vacuity witness
  `exists_nontrivial_akModel_hasEquivRelK`).
- `Papers/arxiv_2405_13398/Embedding.lean`: translation `translate` (Definition 4.2), `example_4_3`
  (Example 4.3), induced models `inducedAKModel` and `inducedELModel` (Definitions 4.4 and 4.6),
  `lem_4_5_ELtoAK` (Lemma 4.5), `lem_4_7_AKtoEL` (Lemma 4.7), `thm_4_1_embed` and
  `thm_4_1_embed_lift` (Theorem 4.1), and `prop_4_8_inducedAKModel` / `prop_4_8_inducedELModel`
  (Proposition 4.8).
- `Papers/arxiv_2405_13398/Tableau.lean`: NNF formula syntax `AKTabFormula` and conversion
  (`toNNF`, `toNNFNeg`, `isNNF_toNNF_and_neg`, `satisfies_toNNF_and_neg`), tableau calculus
  $\mathbf{T}_{\mathrm{AK}}$ (Definitions 5.1–5.4, Figure 3), and Section 5.2 notions
  (`HasTerminationProperty`, `GeneratedBy`, `maxSizeAt`, `maxModalDepthAt`, `NomAEquiv`,
  `NomKEquiv`, `urfatherA`, `urfatherK`, `branchModel`).
- `Papers/arxiv_2405_13398/TableauSoundness.lean`: soundness of $\mathbf{T}_{\mathrm{AK}}$
  (`soundness_tableauAK`, `main.tex:674`) and non-vacuity witness `provable_varA_imp_self`.
- `Papers/arxiv_2405_13398/RefutationsTermination.lean`: formal disproofs of Lemma 5.6, Lemma 5.8,
  and Theorem 5.9.
- `Papers/arxiv_2405_13398/RefutationsCompleteness.lean`: formal disproofs of the `main.tex:686`
  equivalence-relation claim (for both $\sim^A_\Theta$ and $\sim^K_\Theta$), Lemma 5.13, and
  Theorem 5.14.

## Refuted Key Results

Each refuted Section 5.2 claim is disproved under all standing and local hypotheses of the paper
(with NNF roots obtained via `toNNFNeg` of an $\mathcal{L}_{\mathrm{AK}}$-formula and fresh root
nominals) using only standard Lean axioms; full mathematical details are recorded in
[Formalization Notes](#formalization-notes):

- **Lemma 5.6** (`leminf`, `main.tex:639-645`, `arXiv:2405.13398`): refuted by `Papers.arxiv_2405_13398.not_lem_5_6` and `Papers.arxiv_2405_13398.disproof_lem_5_6` (exhibits an infinite open branch $\Theta$ with no length-2 generation chain $p_0 \prec_\Theta p_1 \prec_\Theta p_2$).
- **Lemma 5.8** (`lemdec`, `main.tex:654-657`, `arXiv:2405.13398`): refuted by `Papers.arxiv_2405_13398.not_lem_5_8` and `Papers.arxiv_2405_13398.disproof_lem_5_8` (exhibits a finite, open, saturated branch $\Theta$ with $(1, 0) \prec_\Theta (3, 0)$ yet $m_\Theta((1, 0)) < m_\Theta((3, 0))$ and strictly smaller modal depth at $(1, 0)$ than at $(3, 0)$).
- **Theorem 5.9** (`main.tex:659-661`, `arXiv:2405.13398`): refuted by `Papers.arxiv_2405_13398.disproof_thm_5_9` (proves `¬ HasTerminationProperty ℕ ℕ ℕ ℕ`).
- **Equivalence-relation claim for $\sim^A_\Theta$ and $\sim^K_\Theta$** (`main.tex:686`, `arXiv:2405.13398`): refuted by `Papers.arxiv_2405_13398.not_equiv_rel_A`, `Papers.arxiv_2405_13398.not_equiv_rel_K`, `Papers.arxiv_2405_13398.disproof_equiv_rel_A`, and `Papers.arxiv_2405_13398.disproof_equiv_rel_K` (finite, open, saturated branches where $\sim^A_\Theta$ and $\sim^K_\Theta$ respectively fail transitivity on occurring nominals).
- **Lemma 5.13** (`lemmodelexist`, `main.tex:706-712`, `arXiv:2405.13398`): refuted by `Papers.arxiv_2405_13398.not_lem_5_13` and `Papers.arxiv_2405_13398.disproof_lem_5_13` (finite, open, saturated branch $\Theta$ on which $\sim^A_\Theta$ and $\sim^K_\Theta$ are equivalence relations, yet the root subformula $@_1 @_2 \neg p_0 \in \Theta$ fails at $(u_\Theta(1), u_\Theta(2))$ in $\mathcal{M}_{\mathrm{AK}}^\Theta$).
- **Theorem 5.14** (`main.tex:716-718`, `arXiv:2405.13398`): refuted by `Papers.arxiv_2405_13398.not_thm_5_14` and `Papers.arxiv_2405_13398.disproof_thm_5_14` (proves `¬ ∀ φ : AKFormula ℕ ℕ ℕ ℕ, ValidAK φ → Provable φ` and exhibits a concrete counterexample).

Downstream results not formalized (depend on refuted Theorem 5.9 and Theorem 5.14): Corollary 5.15
(`main.tex:728-730`, decidability of agent-knowledge logic).

## Formalization Notes

**Source**: Yuki Nishimura, *Agent-Knowledge Logic for Alternative Epistemic Logic*,
`arXiv:2405.13398` (published in EPTCS 415, 2024, pp. 77–92,
DOI `10.4204/EPTCS.415.10`).

Sections 2, 3, 4, and 5.1 (including the soundness of the tableau calculus
$\mathbf{T}_{\mathrm{AK}}$) hold as stated and are formalized in full. In Section 5.2,
however, six claims about the literal tableau calculus $\mathbf{T}_{\mathrm{AK}}$ defined in
Definitions 5.1–5.4 and Figure 3 (`main.tex:520-625`) admit explicit counterexamples under all
standing assumptions of the paper. Each counterexample below has been formally verified in Lean 4
under standard Lean axioms.

### 1. Lemma 5.6 (`leminf`, `main.tex:639-645`)

- **Claim**: A branch $\Theta$ of a $\mathbf{T}_{\mathrm{AK}}$-tableau has infinite length if and
  only if there is an infinite sequence $(a_0, k_0) \prec_\Theta (a_1, k_1) \prec_\Theta \cdots$.
- **Lean disproof**: `Papers.arxiv_2405_13398.not_lem_5_6` and
  `Papers.arxiv_2405_13398.disproof_lem_5_6`
- **Counterexample**: Start with the NNF root
  $$@_0 @_0 \bigl( @_1 @_1 \Diamond_A (1 \land @_2 1) \;\land\; @_1 @_2 \Diamond_A (1 \land @_1 1) \bigr),$$
  where the root nominals $0 \in \mathbf{Nom}_A$ and $0 \in \mathbf{Nom}_K$ do not occur in the
  body. Alternating rounds apply $[\Diamond_A]$ at $(2m+1, 1)$ to introduce fresh $2m+2$, switch to
  epistemic nominal $2$ via $[@_K]$, and use $[\mathrm{Ref}_A]$ and $[\mathrm{Id}_A]$ to copy
  $\Diamond_A (1 \land @_1 1)$ from $(1, 2)$ to $(2m+2, 2)$; the next round applies $[\Diamond_A]$
  at $(2m+2, 2)$ to introduce fresh $2m+3$ and switches back to $k = 1$. The resulting branch
  $\Theta$ is infinite and open, yet every generation edge has the form $(2m+1, 1) \prec_\Theta
  (2m+2, 1)$ or $(2m+2, 2) \prec_\Theta (2m+3, 2)$. Since no pair is both the target of one edge
  and the source of another, $\Theta$ has no length-2 chain $p_0 \prec_\Theta p_1 \prec_\Theta p_2$
  and hence no infinite $\prec_\Theta$-chain.

### 2. Lemma 5.8 (`lemdec`, `main.tex:654-657`)

- **Claim**: For any branch $\Theta$, if $(a, k) \prec_\Theta (b, l)$, then
  $m_\Theta((a, k)) > m_\Theta((b, l))$, where
  $m_\Theta((a, k)) = \max\{|\varphi| \mid @_a @_k \varphi \in \Theta\}$.
- **Lean disproof**: `Papers.arxiv_2405_13398.not_lem_5_8` and
  `Papers.arxiv_2405_13398.disproof_lem_5_8`
- **Counterexample**: Start with the NNF root
  $$@_0 @_0 \bigl( @_1 \Diamond_A 2 \;\land\; @_2 \Box_A \Box_A \Box_A \Box_A p_0 \bigr).$$
  Applying $[\Diamond_A]$ to $@_1 @_0 \Diamond_A 2$ introduces fresh $3 \in \mathbf{Nom}_A$ with
  $(1, 0) \prec_\Theta (3, 0)$ and $@_3 @_0 2 \in \Theta$. By $[\mathrm{Ref}_A]$ and
  $[\mathrm{Id}_A]$, the formula $\Box_A \Box_A \Box_A \Box_A p_0$ is copied from $(2, 0)$ to
  $(3, 0)$. On the resulting finite, open, saturated branch $\Theta$, we have
  $(1, 0) \prec_\Theta (3, 0)$ while $m_\Theta((1, 0)) = 2 < 5 = m_\Theta((3, 0))$ (and similarly
  maximum modal depth $1 < 4$). The reason is that $[\mathrm{Id}_A]$ can copy arbitrarily large
  formulas into a freshly introduced nominal $b$ from an existing nominal identified with $b$.

### 3. Theorem 5.9 (`main.tex:659-661`)

- **Claim**: The tableau calculus $\mathbf{T}_{\mathrm{AK}}$ has the termination property (every
  branch of every tableau has finite length).
- **Lean disproof**: `Papers.arxiv_2405_13398.disproof_thm_5_9`
- **Counterexample**: Follows immediately from the infinite open branch constructed in
  `Papers.arxiv_2405_13398.disproof_lem_5_6`. Because $[\mathrm{Id}_A]$ copies non-accessibility
  $\Diamond_A$-formulas to freshly created nominals and $[\Diamond_A]$ has no urfather restriction,
  the literal rules of Figure 3 allow infinite open branches.

### 4. Equivalence-Relation Claim for $\sim^A_\Theta$ and $\sim^K_\Theta$ (`main.tex:686`)

- **Claim**: If $\Theta$ is saturated, then both $\sim^A_\Theta$ and $\sim^K_\Theta$ (Definition
  5.10, `main.tex:678-684`) are equivalence relations.
- **Lean disproofs**: `Papers.arxiv_2405_13398.not_equiv_rel_A`,
  `Papers.arxiv_2405_13398.not_equiv_rel_K`, `Papers.arxiv_2405_13398.disproof_equiv_rel_A`,
  and `Papers.arxiv_2405_13398.disproof_equiv_rel_K`
- **Counterexamples**:
  - For $\sim^A_\Theta$: start from $@_0 @_0 (@_1 @_1 2 \land @_2 @_2 3)$. On the finite, open,
    saturated branch $\Theta$, we have $@_1 @_1 2 \in \Theta$ ($1 \sim^A_\Theta 2$) and
    $@_2 @_2 3 \in \Theta$ ($2 \sim^A_\Theta 3$). Because $[\mathrm{Id}_A]$ requires both premises
    to share the same epistemic nominal $k$, no rule ever transfers $@_2 @_2 3$ to $k = 1$ or
    $@_1 @_1 2$ to $k = 2$, so $@_1 @_k 3 \notin \Theta$ for every $k \in \mathbf{Nom}_K$, hence
    $\neg(1 \sim^A_\Theta 3)$.
  - Symmetrically, $@_0 @_0 (@_1 @_1 k_2 \land @_2 @_2 k_3)$ produces a finite, open, saturated
    branch on which $1 \sim^K_\Theta 2$ and $2 \sim^K_\Theta 3$ hold while
    $\neg(1 \sim^K_\Theta 3)$, because $[\mathrm{Id}_K]$ requires matching agent nominals.

### 5. Lemma 5.13 (`lemmodelexist`, `main.tex:706-712`)

- **Claim**: Let $\Theta$ be an open saturated branch and let $@_a @_k \varphi$ be a subformula of
  the root formula of $\Theta$. If $@_a @_k \varphi \in \Theta$, then
  $\mathcal{M}_{\mathrm{AK}}^\Theta, (u_\Theta(a), u_\Theta(k)) \models \varphi$.
- **Lean disproof**: `Papers.arxiv_2405_13398.not_lem_5_13` and
  `Papers.arxiv_2405_13398.disproof_lem_5_13`
- **Counterexample**: Start from the NNF root
  $$@_0 @_0 \bigl( @_1 @_1 2 \;\land\; @_2 @_2 p_0 \;\land\; @_1 @_2 \neg p_0 \bigr).$$
  On the resulting finite, open, saturated branch $\Theta$ (where both $\sim^A_\Theta$ and
  $\sim^K_\Theta$ are genuine equivalence relations on the occurring nominals $\{0, 1, 2\}$),
  $[\mathrm{Id}_A]$ only operates at $k = 1$ (identifying $1$ and $2$ there) and never transfers
  $p_0$ or $\neg p_0$ at $k = 2$, so the branch remains open. In the generated model
  $\mathcal{M}_{\mathrm{AK}}^\Theta$, we have $u_\Theta(1) = u_\Theta(2) = 1$, and
  $@_2 @_2 p_0 \in \Theta$ forces $u_\Theta(1) = u_\Theta(2) \in V^\Theta(p_0)$. Consequently, the
  root subformula $@_1 @_2 \neg p_0 \in \Theta$ is falsified at $(u_\Theta(1), u_\Theta(2))$.

### 6. Theorem 5.14 (`main.tex:716-718`)

- **Claim**: The tableau calculus $\mathbf{T}_{\mathrm{AK}}$ is complete for the class of all AK
  models.
- **Lean disproof**: `Papers.arxiv_2405_13398.not_thm_5_14` and
  `Papers.arxiv_2405_13398.disproof_thm_5_14`
- **Counterexample**: The formula
  $$\varphi = \neg\bigl( @_1 @_1 2 \;\land\; @_2 @_2 p_0 \;\land\; @_1 @_2 \neg p_0 \bigr)$$
  is valid in every AK model (`ValidAK φ`), because $@_1 @_1 2$ forces $V(1) = V(2)$ globally
  (independently of the epistemic world), which contradicts $@_2 @_2 p_0 \land @_1 @_2 \neg p_0$.
  However, for any fresh root nominals $a_0, k_0$ and any $\mathbf{T}_{\mathrm{AK}}$-tableau with
  root $@_{a_0} @_{k_0} \varphi'$, every reachable entry remains inside an explicit open
  rule-invariant set in which $p_0$ occurs only at agent nominal $2$ and $\neg p_0$ occurs only at
  agent nominal $1$, so no branch can close (`¬ Provable φ`).

### Omitted Downstream Claim

- **Corollary 5.15** (`main.tex:728-730`, decidability of agent-knowledge logic) is derived in the
  paper directly from Theorem 5.9 (termination) and Theorem 5.14 (completeness), both of which are
  refuted above; it is therefore omitted from the formalization.

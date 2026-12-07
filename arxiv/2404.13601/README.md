# Formalization of `arXiv:2404.13601v1`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Opacity complexity of automatic sequences. The general case** by
J.-P. Allouche and J.-Y. Yao.

## Formalization Notes

The notes below record six statement discrepancies identified in the compiled source
`main.tex` (`arXiv:2404.13601v1`), together with compiling
counterexamples on genuine automata and word carriers in `Papers/arxiv_2404_13601/` and the
corresponding amended definitions and theorems.

---

### 1. Empty Index Set for Proper Prefixes in the Prefix Metric (Section 1, lines 122–127)

- **Source location**: `main.tex` (`arXiv:2404.13601v1`),
  Section 1 (lines 122–127).
- **Note**: For distinct words $w, v \in \widehat{A} = A^* \cup A^{\mathbb{N}}$, the source
  writes
  $$\mathbf{d}_A(w, v) = 2^{-\inf \{n : w(n) \neq v(n),\ 0 \le n < \min(|w|, |v|)\}}.$$
  When $w \neq v$ and one word is a proper prefix of the other (for example, $w = \varepsilon$ and
  $v = 0$, where $\min(|w|, |v|) = 0$), the index set
  $\{n : w(n) \neq v(n),\ 0 \le n < \min(|w|, |v|)\}$ is empty.
- **Formal witness**: `Papers.arxiv_2404_13601.errata_prefixDist_proper_prefix`
  (`Papers/arxiv_2404_13601/FurtherExamples.lean`) verifies that for $w = \varepsilon$ and $v = 0$
  over $\Sigma_2$, $w \neq v$ while $\{n \in \mathbb{N} : n < \min(|w|, |v|)\} = \emptyset$ and the
  completed prefix ultrametric yields `Word.prefixDist w v = 1`.
- **Formalized statement**: Comparing `Option A`-valued entries `Word.get? w n` and `Word.get? v n`
  (returning `none` when $n \ge |w|$) sets the first disagreement index `Word.firstDiff` to
  $\min(|w|, |v|)$ whenever one word is a proper prefix of the other, yielding the compact
  ultrametric space `Word.instMetricSpaceWord` and `Word.instIsUltrametricDistWord`
  (`Papers/arxiv_2404_13601/Words.lean`).

---

### 2. Output Equivalence on Finite Words Omits $o(i_0)$ (Section 2, lines 412–433)

- **Source location**: `main.tex` (`arXiv:2404.13601v1`),
  Section 1 (lines 192–196) and Section 2, output equivalence and Proposition 1 (lines 412–433).
- **Note**: Section 1 defines the output map $(\mathscr{A}, o) : \widehat{\Sigma}_k \to \widehat{o(S)}$
  by $(\mathscr{A}, o)(\sigma)(m) := o((\mathscr{A}\sigma)(m)) = o(t(i_0, \sigma[0, m]))$ for
  $0 \le m < |\sigma|$. At $\eta = \varepsilon$, $(\mathscr{A}, o)(\varepsilon)$ is always the empty
  word $\varepsilon$, and for $|\eta| \ge 1$ the indices $0 \le m < |\eta|$ only probe non-empty
  words $\eta[0, m]$. Thus $(\mathscr{A}, o)(\eta)$ never inspects $o(i_0)$, so two accessible
  minimal $k$-automata with different numbers of states can satisfy
  $(\mathscr{A}, o)(\eta) = (\mathscr{A}', o')(\eta)$ for all $\eta \in \widehat{\Sigma}_k$ while
  failing to be isomorphic.
- **Formal counterexample**: `Papers.arxiv_2404_13601.errata_prop1_nonempty_word_equiv`
  (`Papers/arxiv_2404_13601/FurtherExamples.lean`) exhibits two accessible minimal $2$-automata
  over $\mathbb{B}$ (with $3$ and $2$ states, respectively) that induce identical finite and
  infinite output words `prefixOutputWord` and `computeWord` for all inputs, yet disagree on
  the empty word (`¬ DFAOEquiv M₁ M₂`) and admit no automaton isomorphism (`IsEmpty (AutomatonIso M₁ M₂)`).
- **Formalized statement**: Defining `DFAOEquiv` as agreement of `M.compute w = M'.compute w` on
  all finite words $w \in \Sigma_k^*$ including $w = \varepsilon$ (i.e., $o(i_0) = o'(i'_0)$),
  `Papers.arxiv_2404_13601.dfaoIsoOfMinimalEquiv` and
  `Papers.arxiv_2404_13601.exists_minimal_factor_unique` (`Papers/arxiv_2404_13601/Minimality.lean`)
  establish existence and uniqueness up to isomorphism (`DFAOIso`) for every accessible finite
  $k$-automaton with output.

---

### 3. Incoming Edges at the Initial State of an Accessible Automaton (Section 3, lines 537–540)

- **Source location**: `main.tex` (`arXiv:2404.13601v1`),
  Section 3 (lines 537–540).
- **Note**: Prior to Corollary 1, the source writes: *"Since $\mathscr{A}$
  is supposed to be accessible, thus $s$ must have some incident arrows."* While every accessible
  state $s \neq i_0$ must have at least one incoming arrow, the initial state $i_0$ is accessible
  via the empty word $\varepsilon$ and need not have any incoming transitions.
- **Formal counterexample**: `Papers.arxiv_2404_13601.errata_accessible_no_incoming_to_start`
  (`Papers/arxiv_2404_13601/FurtherExamples.lean`) constructs an accessible $3$-state $2$-automaton
  in which `M.step r a ≠ M.start` for every state `r` and letter `a`.
- **Formalized statement**: Defining `IsHomogeneousStateOfType M s σ` universally as
  `∀ r : S, ∀ τ : Fin k, M.step r τ = s → τ = σ` (`Papers/arxiv_2404_13601/Computation.lean`)
  treats $i_0$ uniformly (any state without incoming edges is vacuously homogeneous of type
  $0 \in \Sigma_k$ when $k \ge 1$) and preserves Corollary 1 verbatim.

---

### 4. Internal-Automaton Condition in the Remark after Corollary 2 (Section 3, lines 590–592)

- **Source location**: `main.tex` (`arXiv:2404.13601v1`),
  Section 3, Remark after Corollary 2 (lines 590–592).
- **Note**: The Remark states that if $u = (u(n))_{n \ge 0}$ is generated by a finite
  $k$-automaton without output or with injective output function, then $u$ is opaque if and only if
  there exist $\sigma_1 \neq \sigma_2$ in $\Sigma_k$ such that $u(\sigma_1) = u(\sigma_1 k + \sigma_2)$.
  Without the internal hypothesis $t(i_0, 0) = i_0$ required for membership in $\mathrm{AUT}_k(u)$,
  a generating accessible automaton with injective output (even with `output = id`) need not be
  isomorphic to the intrinsic automaton $\mathscr{A}_u$, and $u$ can satisfy
  $u(\sigma_1) = u(\sigma_1 k + \sigma_2)$ while being prefix-transparent rather than prefix-opaque.
- **Formal counterexample**: `Papers.arxiv_2404_13601.errata_remark_non_internal_no_output`
  (`Papers/arxiv_2404_13601/FurtherExamples.lean`) exhibits an accessible $2$-state $2$-automaton
  with `output = id` generating a sequence $u$ satisfying $u(0) = u(2 \cdot 0 + 1)$ ($\sigma_1 = 0 \neq 1$),
  while $u$ is prefix-transparent (`IsPrefixTransparentSeq 2 u`) and not prefix-opaque via its
  $3$-state homogeneous internal minimal automaton.
- **Formalized statement**: `Papers.arxiv_2404_13601.isPrefixOpaqueSeq_iff_exists_ne_eq_of_injective_output`
  and `Papers.arxiv_2404_13601.isPrefixOpaqueSeq_iff_exists_ne_eq_of_output_id`
  (`Papers/arxiv_2404_13601/Computation.lean`) establish the exact equivalence under the hypothesis
  `IsInternal M u` ($t(i_0, 0) = i_0$).

---

### 5. Unspecified Initial Value $u(0)$ in the Paperfolding Equations (Section 4, Example 8, line 725)

- **Source location**: `main.tex` (`arXiv:2404.13601v1`),
  Section 4, Example 8 (lines 722–758).
- **Note**: Example 8 writes $u(2^n) = 1$ and $u(2^n(2m + 1)) = (-1)^m$ ($\forall n, m \ge 0$),
  which determine $u(k)$ for all $k \ge 1$ while omitting $u(0)$. The accompanying Figure 5
  specifies $o(A) = 1$ with $t(A, 0) = A$, fixing $u(0) = 1$.
- **Formal counterexample**: `Papers.arxiv_2404_13601.errata_paperfolding_zero_neg_one`
  (`Papers/arxiv_2404_13601/FurtherExamples.lean`) proves that setting $u(0) = -1$ with $u(k)$
  unchanged for $k \ge 1$ still satisfies both printed identities while failing to be generated by
  Figure 5 (`paperfoldingDFAO`) or to have an isomorphic intrinsic automaton.
- **Formalized statement**: Defining `paperfoldingSeq 0 := 1` together with the shift to
  `TauCeti.paperfolding` matches Figure 5 and yields `dfaoIso_intrinsic_paperfolding` and
  `seqPrefixOpacityComplexity_paperfoldingSeq` ($\varpi(u) = 0$).

---

### 6. Typographical Transition and Value Indices in Example 11 (Section 4, Example 11, line 896)

- **Source location**: `main.tex` (`arXiv:2404.13601v1`),
  Section 4, Example 11 (lines 860–897, specifically line 896).
- **Note**: For the ternary digit-sum modulo $3$ automaton $\mathscr{A}_{ter}$
  (Figure 8), line 896 writes $t(A, 1) = B = t(B, 10)$ and $z(1) = z(2)$. On
  $\mathscr{A}_{ter}$, $t(B, 10) = t(t(B, 1), 0) = t(C, 0) = C \neq B$ and $z(1) = 1 \neq 2 = z(2)$.
  The intended witnesses are $t(A, 1) = B = t(A, 10)$ (for Corollary 2) and
  $z(1) = 1 = z(3) = z(1 \cdot 3 + 0)$ (for the Remark after Corollary 2).
- **Formal witness & repair**: `Papers.arxiv_2404_13601.errata_ternary_typo`
  (`Papers/arxiv_2404_13601/FurtherExamples.lean`) verifies both $t(B, 10) = C \neq B$ and
  $z(1) \neq z(2)$ alongside the valid witnesses $t(A, 1) = B = t(A, 10)$ and $z(1) = z(3)$,
  supporting `isPrefixOpaqueSeq_ternaryDigitSumMod3` and
  `seqPrefixOpacityComplexity_ternaryDigitSumMod3` ($\varpi(z) = 1$).

## Source & Attribution

- **Title**: *Opacity complexity of automatic sequences. The general case*
- **Author(s)**: J. -P. Allouche, J. -Y. Yao
- **Copyright**: Copyright © 2024 J. -P. Allouche, J. -Y. Yao (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.13601 (`arXiv:2404.13601v1`); arXiv cs.FL (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, propositions, theorems, corollaries, and examples of
`arXiv:2404.13601v1` (`main.tex`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero additional axioms.
All declarations are enclosed in `namespace Papers.arxiv_2404_13601` and built on canonical
`TauCeti.DFAO`, `TauCeti.IsAutomatic`, `TauCeti.thueMorse`, `TauCeti.periodDoubling`,
`TauCeti.rudinShapiroSign`, and `TauCeti.paperfolding` carriers.

- **Section 1 & Section 2**: Finite and infinite words $\widehat{A} = A^* \cup A^{\mathbb{N}}$,
  the compact prefix ultrametric $\mathbf{d}_A$, accessibility, strict accessibility, directed
  edge paths $\mathfrak{p}_\eta$, morphisms/factors/isomorphisms, internal $k$-automata
  $\mathrm{AUT}_k(u) \neq \emptyset$, general opacity $\Omega_{\mathbf{d}}(\mathscr{A})$,
  $\Omega_{\mathbf{d}}(u)$, and $\varpi_{\mathbf{d}}(u)$, Proposition 1 (existence and uniqueness
  up to isomorphism of the minimal quotient factor), the canonical intrinsic automaton
  $\mathscr{A}_u$, and Theorem 1 ($\Omega_{\mathbf{d}}(u) = \Omega_{\mathbf{d}}(\mathscr{A}_u)$).
- **Section 3**: Specialization to $Y = \Sigma_k$ and $\mathbf{d} = \mathbf{d}_{\Sigma_k}$,
  evaluation $M_k = 1/2$, the finite-word supremum formula, homogeneous/inhomogeneous paths and
  states, Theorem 2 ($\Omega(\mathscr{A}) = 1/2^{\ell - 1}$), Corollary 1 (homogeneity and
  transparency), Corollary 2 (opaqueness criterion), and the injective-output opaqueness remark.
- **Section 4**: Examples 1–11 (one-state, identity, constants, purely $2$-periodic, Thue–Morse,
  period-doubling, Golay–Shapiro(–Rudin), paperfolding, Baum–Sweet, Tower of Hanoi, and ternary
  digit sum modulo $3$), plus compiling witnesses for six source discrepancies documented in
  `## Formalization Notes`.

## Module Map

- [`Papers.arxiv_2404_13601`](Papers/arxiv_2404_13601/): umbrella re-export module.
- [`Papers.arxiv_2404_13601.Words`](Papers/arxiv_2404_13601/Words.lean): finite/infinite words `Word A`, prefix
  ultrametric `Word.prefixDist`, density of $A^*$, completeness, compactness, and `infPrefixDist`.
- [`Papers.arxiv_2404_13601.Defs`](Papers/arxiv_2404_13601/Defs.lean): accessibility (`IsAccessible`,
  `IsStrictlyAccessible`), runs (`runFin`, `runInf`), paths (`pathFin`, `pathInf`), homomorphisms,
  factors, and isomorphisms (`AutomatonHom`, `IsFactor`, `AutomatonIso`, `DFAOIso`).
- [`Papers.arxiv_2404_13601.Opacity`](Papers/arxiv_2404_13601/Opacity.lean): base-$k$ radix generation (`fromDigitsMSB`,
  `Generates`), internal automata (`IsInternal`, `IsInternalAutomaton`, nonemptiness of
  $\mathrm{AUT}_k(u)$), $\mathscr{I}_k$, $\mathscr{A}_{id}$, and general opacity (`opacity`,
  `maxOpacity`, `sequenceOpacity`, `opacityComplexity`).
- [`Papers.arxiv_2404_13601.Minimality`](Papers/arxiv_2404_13601/Minimality.lean): state indistinguishability,
  minimality, output equivalence (`DFAOEquiv`), Proposition 1 (`minimalQuotientDFAO`,
  `exists_minimal_factor_unique`), intrinsic automaton (`intrinsicAutomaton`), and Theorem 1
  (`sequenceOpacity_eq_intrinsic`, `opacityComplexity_eq_intrinsic`).
- [`Papers.arxiv_2404_13601.Computation`](Papers/arxiv_2404_13601/Computation.lean): prefix opacity ($M_k = 1/2$),
  finite-word supremum (`prefixOpacity_eq_iSup_fin`), Theorem 2
  (`prefixOpacity_eq_inv_two_pow_shortestInhomogeneousLength`), Corollary 1
  (`isPrefixTransparentAutomaton_iff_isHomogeneousAutomaton_of_isStrictlyAccessible`), Corollary 2
  (`isPrefixOpaqueAutomaton_iff_exists_step_eq`), and injective-output sequence opaqueness.
- [`Papers.arxiv_2404_13601.ClassicalExamples`](Papers/arxiv_2404_13601/ClassicalExamples.lean): Examples 3–7 (constant
  sequences, purely $2$-periodic sequences, Thue–Morse, period-doubling, and
  Golay–Shapiro(–Rudin)).
- [`Papers.arxiv_2404_13601.FurtherExamples`](Papers/arxiv_2404_13601/FurtherExamples.lean): Examples 8–11
  (paperfolding, Baum–Sweet, Tower of Hanoi, and ternary digit sum modulo $3$) and formalization notes
  witnesses.
- `## Formalization Notes`: formalization notes and source discrepancies.

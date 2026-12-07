# Representing Maps for Semibounded Forms and Their Lebesgue-Type Decompositions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of S. Hassi and H. S. V. de Snoo, *Representing maps for semibounded forms
and their Lebesgue‐type decompositions*, *Journal of the London Mathematical Society* (2025), DOI
`10.1112/jlms.70368`, `arXiv:2401.00584`.

## Source & Attribution

- **Title**: *Representing maps for semibounded forms and their Lebesgue‐type decompositions*
- **Author(s)**: S. Hassi, H. S. V. de Snoo
- **Copyright**: Copyright © 2025 S. Hassi, H. S. V. de Snoo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.00584 (`arXiv:2401.00584v1`); DOI: https://doi.org/10.1112/jlms.70368; Journal of the London Mathematical Society
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: All 23 theorems, lemmas, propositions, and corollaries, together with the
  core definitions, the 3 remarks (Remarks 2.9, 3.3, and 4.2), and the Section 5 simultaneous
  counterexample to the converses of eqs. (5.12)–(5.13), in the source paper, placed inside
  `namespace Papers.arxiv_2401_00584`.
- **Canonical carriers**: Built on `Mathlib` (`LinearPMap`, `Submodule`, `lp`), `TauCeti`
  (`PartialIsometry`, `RealAlgebra`), and `PaperLib` linear-relation, spectral-power,
  complementary-range, and SOT monotone-limit APIs (`LinearRelation`, `RelationLebesgue`,
  `LebesgueParametrization`, `EssentialSelfAdjoint`, `SpectralPowersComposition`,
  `ComplementaryRange`, `PositiveContraction`, `MonotoneLimit`).
- **Statement refinements**: Five minor statement discrepancies in `arXiv:2401.00584` (Theorem 3.2,
  the converse of Theorem 5.2, minimality in Corollary 5.3, boundedness in Lemma 7.1, and part
  `(c)` of Theorem 7.4) are refuted by explicit genuine-carrier counterexamples and paired with
  repaired statements and full downstream proofs; see [Formalization Notes](#formalization-notes).

## Module Map

| Module | Lines | Mathematical Scope |
| :--- | ---: | :--- |
| [Papers/arxiv_2401_00584.lean](Papers/arxiv_2401_00584/) | 79 | Umbrella module exporting all 17 leaves |
| [Defs.lean](Papers/arxiv_2401_00584/Defs.lean) | 475 | Sesquilinear forms `F(H)`, polarization, `FormExtends`, `FormLe` |
| [LowerBound.lean](Papers/arxiv_2401_00584/LowerBound.lean) | 546 | Shifts `t - c`, `HasLowerBound`, `IsSemibounded`, `lowerBound`, Cauchy-Schwarz |
| [FormConvergence.lean](Papers/arxiv_2401_00584/FormConvergence.lean) | 582 | `TendstoInForm`, closable/closed/singular forms, representing maps, eq. (2.13) |
| [RepresentingMaps.lean](Papers/arxiv_2401_00584/RepresentingMaps.lean) | 572 | Existence & uniqueness (Lemma 2.2), minimal maps, eq. (2.4) |
| [FormClosability.lean](Papers/arxiv_2401_00584/FormClosability.lean) | 468 | Operator criteria (Lemma 2.5, Lemma 2.8), Remark 2.9 |
| [FormClosures.lean](Papers/arxiv_2401_00584/FormClosures.lean) | 692 | Form closures (Lemma 2.6), cores, contractive closure domination |
| [LebesgueDecomp.lean](Papers/arxiv_2401_00584/LebesgueDecomp.lean) | 1169 | Theorem 3.1, repaired Theorem 3.2 + counterexample, Remark 3.3 |
| [NonnegativeSums.lean](Papers/arxiv_2401_00584/NonnegativeSums.lean) | 1195 | Theorem 4.1, Theorem 4.3, parallel sums (Proposition 4.4, Corollary 4.5) |
| [LebesgueTypeDecomps.lean](Papers/arxiv_2401_00584/LebesgueTypeDecomps.lean) | 967 | Definition 5.1, Theorem 5.2 + counterexample, repaired Corollary 5.3, Corollary 5.4 |
| [KwakCounterexample.lean](Papers/arxiv_2401_00584/KwakCounterexample.lean) | 1083 | Genuine counterexamples to literal Corollary 5.3 without minimality |
| [LebesgueTypeUniqueness.lean](Papers/arxiv_2401_00584/LebesgueTypeUniqueness.lean) | 511 | Theorem 5.5, contraction closability/singularity bridges (eqs. (5.12)–(5.13)) |
| [ContractionCounterexample.lean](Papers/arxiv_2401_00584/ContractionCounterexample.lean) | 1404 | Simultaneous counterexample to the converses of eqs. (5.12) and (5.13) |
| [RepresentationTheorems.lean](Papers/arxiv_2401_00584/RepresentationTheorems.lean) | 960 | Theorem 6.1 (`S_t`, `Ã_t`, `Q* Q** + c`), Corollary 6.2 |
| [RepresentationOrder.lean](Papers/arxiv_2401_00584/RepresentationOrder.lean) | 805 | Lemma 6.3, `RelLe`, Corollary 6.4, Theorem 6.5 |
| [ResolventOrder.lean](Papers/arxiv_2401_00584/ResolventOrder.lean) | 1092 | Resolvent order equivalence and strong graph/resolvent convergence |
| [MonotoneIncreasing.lean](Papers/arxiv_2401_00584/MonotoneIncreasing.lean) | 1471 | Monotone nondecreasing form limit, repaired Lemma 7.1, Theorem 7.2 |
| [MonotoneDecreasing.lean](Papers/arxiv_2401_00584/MonotoneDecreasing.lean) | 1248 | Monotone nonincreasing limit (Lemma 7.3), Theorem 7.4 + repair `(c)` |

## Source-to-Lean Correspondence

| Source Item | Lean Declaration(s) (`Papers.arxiv_2401_00584.*`) | Module |
| :--- | :--- | :--- |
| §2 Forms & order, eq. (2.1) | `SesquilinearForm`, `IsSymmetric`, `FormExtends`, `FormLe`, `shiftSub`, `lowerBound` | `Defs`, `LowerBound` |
| §2 Definition 2.1, eq. (2.3) | `IsRepresentingMap` | `FormConvergence` |
| §2 Lemma 2.2 & Definition 2.3 (minimal maps) | `exists_minimalRepresentingMap`, `exists_partialIsometry_of_isRepresentingMap`, `IsMinimalRepresentingMap` | `FormConvergence`, `RepresentingMaps` |
| §2 Eq. (2.4) & `ker Q_c` | `ker_representingMap`, `ker_representingMap_eq_bot_of_lt_lowerBound`, `sInf_norm_sq_div_eq_lowerBound_sub` | `RepresentingMaps` |
| §2 Definition 2.4 | `TendstoInForm`, `IsClosableForm`, `IsClosedForm` | `FormConvergence` |
| §2 Lemma 2.5 | `isClosableForm_iff_isClosable`, `isClosedForm_iff_isClosed` | `FormClosability` |
| §2 Lemma 2.6 & form cores | `formClosure`, `eq_formClosure_of_isClosedForm`, `IsFormCore`, `isFormCore_iff_hasCore` | `FormClosures` |
| §2 Definition 2.7, eq. (2.7) | `IsSingularForm`, `isSingularForm_iff_tendsto_zero` | `FormConvergence` |
| §2 Lemma 2.8 | `isSingularForm_iff_isRelSingular`, `IsSingularForm.lowerBound_eq_zero` | `FormClosability` |
| §2 Eqs. (2.12)–(2.13) | `IsContractivelyDominated`, `formLe_iff_isContractivelyDominated`, `formLe_formClosure` | `FormConvergence`, `FormClosures` |
| §2 Remark 2.9, eq. (2.14) | `expl_tendsto_form`, `expl_non_closable_indeterminacy`, `isSingularForm_iff_range_le_relIndet` | `FormClosability` |
| §3 Theorem 3.1 | `formRegPart`, `formSingPart`, `formRegPart_add_formSingPart`, `isRepresentingMap_formClosure_formRegPart` | `LebesgueDecomp` |
| §3 Theorem 3.2 (repaired) | `formRegPart_mono`, `formLe_formRegPart_of_isClosableForm`, `eq_formRegPart_of_maximal`, `not_tleb1_literal` | `LebesgueDecomp` |
| §3 Remark 3.3, eq. (3.8) | `isClosableForm_add_iff_of_bounded_diag`, `formRegPart_add_of_bounded_diag`, `formSingPart_add_of_bounded_diag` | `LebesgueDecomp` |
| §4 Theorem 4.1 & Remark 4.2 | `lebtype_of_contraction`, `exists_contraction_of_add_eq`, `eq_of_formOfRep_posSqrt_eq` | `NonnegativeSums` |
| §4 Theorem 4.3 | `colOp`, `isMinimalRepresentingMap_colOp_posSqrt_iff` | `NonnegativeSums` |
| §4 Proposition 4.4 | `formParallelSum`, `opParallelSum`, `formParallelSum_eq_formOfRep`, `formParallelSum_form_eq_opParallelSum` | `NonnegativeSums` |
| §4 Corollary 4.5 | `IsMutuallySingular`, `isMutuallySingular_iff_isStarProjection` | `NonnegativeSums` |
| §5 Definition 5.1 | `IsLebesgueTypeDecomp`, `isLebesgueTypeDecomp_formRegPart_formSingPart` | `LebesgueTypeDecomps` |
| §5 Theorem 5.2 (repaired converse) | `lebtypep_of_contraction`, `exists_contraction_of_isLebesgueTypeDecomp`, `not_lebtypep_converse_literal` | `LebesgueTypeDecomps` |
| §5 Corollary 5.3 (repaired minimality) | `kwak_formParallelSum`, `kwak_isMutuallySingular_iff_isStarProjection`, `not_kwak_literal`, `not_kwak_parallelSum_literal` | `LebesgueTypeDecomps`, `KwakCounterexample` |
| §5 Corollary 5.4 | `SatisfiesComsum1ap`, `SatisfiesComsum1bp`, `lebtypepp_of_isStarProjection`, `lebtypepp_relSingProj_eq_lebesgueDecomp` | `LebesgueTypeDecomps` |
| §5 Theorem 5.5 | `existsUnique_lebesgueTypeDecomp_iff_isBounded_formRegPart` | `LebesgueTypeUniqueness` |
| §5 Eqs. (5.12)–(5.13) & counterexample | `isRelClosable_posSqrt_sub_of_isRelClosable_sub`, `isRelSingular_of_isRelSingular_posSqrt`, `exists_not_closable_one_sub_and_not_singular_sqrt` | `LebesgueTypeUniqueness`, `ContractionCounterexample` |
| §6 Theorem 6.1 & indeterminacy/domain identities | `symFormRel`, `extFormRel`, `thm1_partA`, `thm1_partB`, `thm1_partC`, `relIndet_and_dom_thm1`, `extFormRel_tendsto_relOpPart` | `RepresentationTheorems` |
| §6 Corollary 6.2 | `friedrichs_rep_theorem` | `RepresentationTheorems` |
| §6 Lemma 6.3 & order equivalences | `formOfRel`, `formOfRel_symFormRel`, `RelLe`, `relLe_iff_formLe`, `formLe_tfae_of_isClosedForm` | `RepresentationOrder` |
| §6 Corollary 6.4 | `closable_rep_theorem` | `RepresentationOrder` |
| §6 Theorem 6.5 | `terelst_rep` | `RepresentationOrder` |
| §7 Contractive limit of monotone sequences | `exists_contractive_limit` | `MonotoneIncreasing` |
| §7 Lemma 7.1 (repaired boundedness) | `limitFormInc`, `eq_limitFormInc`, `isBounded_limitFormInc_of_domain_eq_top`, `isBounded_limitFormInc_of_uniformly_bounded`, `not_limitFormInc_bounded_everywhere_literal` | `MonotoneIncreasing` |
| §7 Theorem 7.2 & resolvent order equivalence | `formLe_iff_relResolventSub_le`, `tendstoStrongResolvent_iff_tendstoStrongGraph`, `monotoneIncreasing_theorem`, `monotoneIncreasing_rep_chains` | `ResolventOrder`, `MonotoneIncreasing` |
| §7 Lemma 7.3 | `limitFormDec`, `limitFormDec_formLe`, `tendsto_diag_limitFormDec`, `eq_limitFormDec` | `MonotoneDecreasing` |
| §7 Theorem 7.4 (repaired part `(c)`) | `monotoneDecreasing_theorem`, `monotoneDecreasing_theorem_zero`, `not_monotoneDecreasing_partC_literal` | `MonotoneDecreasing` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2401_00584
lake exe axioms --module Papers.arxiv_2401_00584
```

## Formalization Notes

This note records five minor statement discrepancies identified while formalizing S. Hassi and
H. S. V. de Snoo, *Representing maps for semibounded forms and their Lebesgue‐type decompositions*
(`arXiv:2401.00584`, DOI `https://doi.org/10.1112/jlms.70368`). In each case, the paper's proof
implicitly uses an extra regularity, lower-bound, minimality, boundedness, or shift assumption
omitted from the theorem statement. We supply an explicit counterexample on a canonical Hilbert
space under standard Lean axioms alongside the sharpened theorem statement.

### 1. Missing closability assumption on `u` in Theorem 3.2

- **Source statement (Theorem 3.2)**: *"In particular, if the form $\mathfrak{u} \in
  \mathbf{F}(\mathfrak{H})$ is semibounded and $\mathfrak{u} \leq \mathfrak{t}$, then
  $\mathfrak{u} \leq \mathfrak{t}_{\mathrm{reg}}$."*
- **Formalization note**: The monotonicity assertion $\mathfrak{u}_{\mathrm{reg}} \leq
  \mathfrak{t}_{\mathrm{reg}}$ (eq. (3.6), formalized in
  `Papers.arxiv_2401_00584.formRegPart_mono`) holds unconditionally, and the maximality statement
  characterizes $\mathfrak{t}_{\mathrm{reg}}$ among *closable* semibounded forms below
  $\mathfrak{t}$. Without assuming that $\mathfrak{u}$ is closable, taking
  $\mathfrak{u} = \mathfrak{t}$ for any non-closable semibounded form $\mathfrak{t}$ gives
  $\mathfrak{u} \leq \mathfrak{t}$ while $\mathfrak{u} \leq \mathfrak{t}_{\mathrm{reg}}$ fails
  (for instance, if $\mathfrak{t}$ is nonzero and singular, $\mathfrak{t}_{\mathrm{reg}} = 0$).
- **Counterexample (`Papers/arxiv_2401_00584/LebesgueDecomp.lean`)**:
  `Papers.arxiv_2401_00584.not_tleb1_literal` constructs the genuine nonzero rank-one singular
  form `counterexampleForm_tleb1` on $\ell^2(\mathbb{N}, \mathbb{C})$ (with domain equal to the
  finitely supported sequences and diagonal $|\sum_n (n + 1)\varphi_n|^2$) and takes
  $\mathfrak{u} = \mathfrak{t}$, proving $\mathfrak{u} \leq \mathfrak{t}$ and
  $\neg(\mathfrak{u} \leq \mathfrak{t}_{\mathrm{reg}})$.
- **Repaired theorem (`Papers/arxiv_2401_00584/LebesgueDecomp.lean`)**:
  `Papers.arxiv_2401_00584.formLe_formRegPart_of_isClosableForm` adds the hypothesis
  `IsClosableForm u` to establish `FormLe u (formRegPart t hsem_t)`, and
  `Papers.arxiv_2401_00584.eq_formRegPart_of_maximal` proves the corresponding maximality
  uniqueness.

### 2. Missing lower bound `c ≤ m(t₁)` in the converse of Theorem 5.2

- **Source statement (Theorem 5.2)**: Given a semibounded form $\mathfrak{t}$ with
  $c \leq m(\mathfrak{t})$ and representing map $Q$ for $\mathfrak{t} - c$, the converse states
  that every Lebesgue-type decomposition $\mathfrak{t} = \mathfrak{t}_1 + \mathfrak{t}_2$ yields
  a nonnegative contraction $K \in \mathbf{B}(\mathfrak{K})$ satisfying eqs. (5.3)–(5.5).
- **Formalization note**: Eq. (5.5) reads $\mathfrak{t}_1[\varphi, \psi] = c(\varphi, \psi) +
  ((I - K)^{1/2} Q\varphi, (I - K)^{1/2} Q\psi)$, which forces $\mathfrak{t}_1 \geq c$ (the
  paper's proof explicitly sets $\mathfrak{h}_1 = \mathfrak{t}_1 - c \geq 0$).
  In general, $\mathfrak{t} = \mathfrak{t}_1 + \mathfrak{t}_2$ can satisfy $\mathfrak{t} \geq c$
  with $\mathfrak{t}_1$ semibounded and closable and $\mathfrak{t}_2 \geq 0$ singular while
  $m(\mathfrak{t}_1) < c$.
- **Counterexample (`Papers/arxiv_2401_00584/LebesgueTypeDecomps.lean`)**:
  `Papers.arxiv_2401_00584.not_lebtypep_converse_literal` works on
  $H = \ell^2(\mathbb{N}, \mathbb{C})$ at $c = 0 \leq m(\mathfrak{t})$, combining a closable form
  $\mathfrak{t}_1$ with negative diagonal contribution $-|\varphi_0|^2$ at the zeroth coordinate
  and a singular rank-one form $\mathfrak{t}_2$ so that $\mathfrak{t} = \mathfrak{t}_1 +
  \mathfrak{t}_2 \geq 0$ is a Lebesgue-type decomposition for which no contraction $K$ can represent
  $\mathfrak{t}_1$ in eq. (5.5).
- **Repaired theorems (`Papers/arxiv_2401_00584/LebesgueTypeDecomps.lean`)**:
  `Papers.arxiv_2401_00584.exists_contraction_of_isLebesgueTypeDecomp` includes the hypothesis
  `t₁.HasLowerBound c` (and `exists_contraction_of_isLebesgueTypeDecomp_zero` handles `c = 0` under
  `t₁.IsNonnegative`).

### 3. Missing minimality assumption on `Q` in Corollary 5.3

- **Source statement (Corollary 5.3)**: Under *"the conditions of Theorem 5.2"*
  (in which $Q$ is an arbitrary representing map for $\mathfrak{t} - c$, not necessarily minimal),
  Corollary 5.3 states the parallel-sum formula
  $((\mathfrak{t}_1 - c) : \mathfrak{t}_2)[\varphi, \psi] = (((I - K) : K) Q\varphi, Q\psi)$
  and the equivalence $(\mathfrak{t}_1 - c) : \mathfrak{t}_2 = 0 \iff K \text{ is an orthogonal
  projection}$.
- **Formalization note**: Corollary 5.3 invokes Proposition 4.4 and Corollary 4.5, both of which
  require $Q$ to be a *minimal* representing map (`IsMinimalRepresentingMap t c Q`). When $Q$ is
  not minimal, both conclusions of literal Corollary 5.3 fail even when $\mathfrak{t}_1 \geq c$
  also holds: if $\operatorname{ran} Q$ has nontrivial orthogonal complement, the contraction $K$
  can act non-idempotently on $(\operatorname{ran} Q)^\perp$ without affecting $\mathfrak{t}_2$, or
  mix $\operatorname{ran} Q$ with $(\operatorname{ran} Q)^\perp$ so that the operator parallel sum
  takes values strictly below the form parallel sum.
- **Counterexamples (`Papers/arxiv_2401_00584/KwakCounterexample.lean`)**:
  - `Papers.arxiv_2401_00584.not_kwak_literal` takes $H = \mathbb{C}$,
    $K = \mathbb{C} \oplus \mathbb{C}$, $c = 0$, $Q\varphi = (\varphi, 0)$, and
    $K_{\mathrm{op}} = \operatorname{diag}(0, 1/2)$: all hypotheses of Theorem 5.2 plus
    $\mathfrak{t}_1 \geq 0$ hold and $\mathfrak{t}_1$ and $\mathfrak{t}_2 = 0$ are mutually
    singular, yet $K_{\mathrm{op}}$ is not an orthogonal projection.
  - `Papers.arxiv_2401_00584.not_kwak_parallelSum_literal` takes $H = \ell^2(\mathbb{N},
    \mathbb{C})$, $K = \ell^2(\mathbb{N}, \mathbb{C}) \oplus \mathbb{C}$, $c = 0$,
    $(Q_0 \psi)_n = 2^n \psi_n$ on $\operatorname{dom} Q_0 = \{\psi \in H : (2^n \psi_n)_n
    \in \ell^2\}$ with $Q\psi = (Q_0 \psi, 0)$, and
    $K_{\mathrm{op}} = \frac{1}{2}|u\rangle\langle u|$ for the unit vector $u = (v_1, \sqrt{1/2})$
    where $(v_1)_n = \sqrt{3/8}\cdot 2^{-n}$ satisfies $\|v_1\|^2 = 1/2$ and
    $v_1 \notin \operatorname{dom} Q_0 = \operatorname{dom} Q_0^*$: all hypotheses of
    Theorem 5.2 plus $\mathfrak{t}_1 \geq 0$ hold, yet
    $((\mathfrak{t}_1 - 0) : \mathfrak{t}_2)[\varphi, \varphi] \geq \frac{3}{32} \neq
    \frac{1}{16} = (((I - K_{\mathrm{op}}) : K_{\mathrm{op}}) Q\varphi, Q\varphi)$ at
    $\varphi_n = \sqrt{3/8} \cdot 4^{-n}$.
- **Repaired theorems (`Papers/arxiv_2401_00584/LebesgueTypeDecomps.lean`)**:
  `Papers.arxiv_2401_00584.kwak_formParallelSum` and
  `Papers.arxiv_2401_00584.kwak_isMutuallySingular_iff_isStarProjection` require
  `IsMinimalRepresentingMap t c Q`.

### 4. Boundedness and domain condition in Lemma 7.1

- **Source statement (Lemma 7.1)**: *"If $\mathfrak{t}_n$ is a bounded everywhere
  defined form for all $n \in \mathbb{N}$, then $\mathfrak{t}$ is a bounded everywhere defined
  form."*
- **Formalization note**: When $\mathfrak{t}_n \leq \mathfrak{t}_{n+1}$ are bounded and everywhere
  defined, their bounds need not be uniform in $n$, so $\operatorname{dom} \mathfrak{t} =
  \{\varphi \in \mathfrak{H} : \sup_n \mathfrak{t}_n[\varphi] < \infty\}$ may be a proper
  subspace of $\mathfrak{H}$ and $\mathfrak{t}$ may be unbounded.
- **Counterexample (`Papers/arxiv_2401_00584/MonotoneIncreasing.lean`)**:
  `Papers.arxiv_2401_00584.not_limitFormInc_bounded_everywhere_literal` takes
  $\mathfrak{t}_n[\varphi, \psi] = \sum_{k=0}^n (k + 1) \varphi_k \overline{\psi_k}$ on
  $\ell^2(\mathbb{N}, \mathbb{C})$ with $c = 0$; each $\mathfrak{t}_n$ is bounded with
  $\operatorname{dom} \mathfrak{t}_n = \ell^2(\mathbb{N}, \mathbb{C})$ and $\mathfrak{t}_m \leq
  \mathfrak{t}_n$ ($m \leq n$), while the monotone limit $\mathfrak{t}$ is neither bounded nor
  everywhere defined.
- **Repaired theorems (`Papers/arxiv_2401_00584/MonotoneIncreasing.lean`)**:
  `Papers.arxiv_2401_00584.isBounded_limitFormInc_of_domain_eq_top` proves boundedness whenever
  the limit domain satisfies $\operatorname{dom} \mathfrak{t} = \mathfrak{H}$ (using closedness of
  the increasing limit of closed forms), and
  `Papers.arxiv_2401_00584.isBounded_limitFormInc_of_uniformly_bounded` proves both boundedness
  and $\operatorname{dom} \mathfrak{t} = \mathfrak{H}$ under a uniform bound $\|\mathfrak{t}_n[\varphi]\|
  \leq M \|\varphi\|^2$.

### 5. Missing shift on `t` in part `(c)` of Theorem 7.4

- **Source statement (Theorem 7.4, part `(c)`)**: *"Moreover, for
  the semibounded form $\mathfrak{t} \in \mathbf{F}(\mathfrak{H})$ one has ... (c) $\mathfrak{t}$
  is singular if and only if $A_\infty - c$ is singular."*
- **Formalization note**: Singularity is defined for nonnegative forms and is not shift-invariant:
  for a nonnegative singular form $\mathfrak{t}$, $\mathfrak{t} - c$ is singular when $c = 0$
  (giving $\mathfrak{t}$ singular $\iff A_\infty$ singular), whereas under $c < m(\mathfrak{t})$
  one has $A_\infty \geq 0$ so $A_\infty - c$ is bounded below by $-c > 0$ and cannot be singular.
  The sharp equivalence matching the shifted operator $A_\infty - c$ is that $\mathfrak{t} - c$ is
  singular if and only if $A_\infty - c$ is singular.
- **Counterexample (`Papers/arxiv_2401_00584/MonotoneDecreasing.lean`)**:
  `Papers.arxiv_2401_00584.not_monotoneDecreasing_partC_literal` takes $H = \mathbb{C}$, $c = -1$,
  and $\mathfrak{t}_n[\varphi, \psi] = (n + 1)^{-1}\varphi\overline{\psi}$; each $\mathfrak{t}_n$
  is closed with $c = -1 < m(\mathfrak{t}_n)$, the nonincreasing limit $\mathfrak{t} = 0$ is
  singular, and $A_{\mathfrak{t}_n} \to A_\infty = \operatorname{graph}(0)$, yet
  $A_\infty - (-1) = \operatorname{graph}(I)$ is not singular.
- **Repaired theorems (`Papers/arxiv_2401_00584/MonotoneDecreasing.lean`)**:
  `Papers.arxiv_2401_00584.monotoneDecreasing_theorem` and
  `isSingularForm_shiftSub_iff_isRelSingular_relShiftSub` prove `IsSingularForm (t.shiftSub c) ↔
  Submodule.IsRelSingular (relShiftSub A_inf c)` (together with the equivalent characterizations via
  `(A_∞ - c)_reg = 0` and, under density of $\operatorname{dom} \mathfrak{t}$,
  $\operatorname{ran}(A_\infty - c) = \{0\}$), and
  `Papers.arxiv_2401_00584.monotoneDecreasing_theorem_zero` gives the unshifted $c = 0$ version
  for nonnegative forms.

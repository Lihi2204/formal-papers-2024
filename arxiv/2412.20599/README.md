# Formalization of `arXiv:2412.20599`

Lean 4 formalization of Bouzid Mosbahi and Ahmed Zahari, *An Algorithmic Approach to Inner
Derivations of Low-Dimensional Zinbiel Algebras* (`arXiv:2412.20599v1`).

## Scope and Verification Summary

All declarations live in `namespace Papers.arxiv_2412_20599` on top of the canonical
`ZinbielAlgebra` and `ZinbielHom` carriers from `PaperLib.RingTheory.RotaBaxter.Tridendriform`
and `Mathlib`'s Lie-algebra and linear-algebra libraries. Every theorem is proved with zero
`sorry`s under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

Several compiled claims in the source preprint — specifically Lemma 2.6, Lemma 3.3, Lemma 3.4,
Proposition 3.5, and the 4-dimensional classification Theorem 4.5 (where $A_4^{12}$–$A_4^{16}$
are verbatim duplicates and abelian/decomposable classes are omitted) — do not hold as stated in
`main.tex`. Accordingly, this formalization proves:

- All sound definitions, constructions, structural theorems, and sharp amended statements
  (Definitions 2.1–2.3, Proposition 2.4, Theorem 2.5, Definitions 3.1–3.2, Proposition 3.6, the
  Section 4 structure-constant matrix algorithm, the sharp 2-dimensional classification repair
  for Theorem 4.1, the full unconditional 3-dimensional classification Theorem 4.3, Tables 1–2
  and all well-defined models of Table 3, and unconditional dimension bounds and attainment
  witnesses for Corollary 4.7(1)–(3) via a general nilpotency theorem showing every nonzero
  finite-dimensional Zinbiel algebra has a nontrivial two-sided annihilator).
- Formal `sorry`-free disproofs under standard Lean axioms of every false compiled claim,
  together with a non-vacuity witness confirming all standing hypotheses hold on genuine
  non-abelian finite-dimensional complex Zinbiel algebras
  (`Papers.arxiv_2412_20599.standing_hypotheses_nonvacuous`).

## Refuted Key Results

Each refuted compiled result below is disproved under standard Lean axioms with all standing
and local hypotheses intact; full details and sharp amended versions are logged in
[Formalization Notes](#formalization-notes).

- **Lemma 2.6 (`main.tex:283-314`, `arXiv:2412.20599`)**: Claims $R(A)$ and $L(A)$ are
  subalgebras of $\mathrm{Der}(A)$ satisfying $R_u R_v = R_{[u,v]}$, $L_u L_v = L_{[u,v]}$,
  $[R_u, R_v] = R_{[u,v]}$, and $[L_u, L_v] = L_{[u,v]}$.
  Disproved by `Papers.arxiv_2412_20599.lemma_2_6_leftMul_not_derivation`,
  `Papers.arxiv_2412_20599.lemma_2_6_rightMul_not_derivation`,
  `Papers.arxiv_2412_20599.lemma_2_6_rightMul_comp_ne_commBracket`,
  `Papers.arxiv_2412_20599.lemma_2_6_leftMul_comp_ne_commBracket`,
  `Papers.arxiv_2412_20599.lemma_2_6_lie_rightMul_ne_commBracket`, and
  `Papers.arxiv_2412_20599.lemma_2_6_lie_leftMul_ne_commBracket` (see `## Formalization Notes` §3).
- **Lemma 3.3 (`main.tex:341-385`, `arXiv:2412.20599`)**: Claims both $\mathrm{Ann}_R(A)$ and
  $\mathrm{Ann}_L(A)$ are two-sided ideals of $A$.
  Disproved for $\{u \mid \forall w,\, u \circ w = 0\}$ by
  `Papers.arxiv_2412_20599.lemma_3_3_rightAnnihilator_not_left_ideal` (see `## Formalization Notes` §4).
- **Lemma 3.4 (`main.tex:388-449`, `arXiv:2412.20599`) and Proposition 3.5 (`main.tex:452-505`,
  `arXiv:2412.20599`)**: Claim every $\mathrm{ad}_w$ is a Zinbiel derivation and
  $\mathrm{Inn}(A)$ is an ideal of $\mathrm{Der}(A)$ with $[\mathrm{Inn}(A), \mathrm{Inn}(A)]
  = 0$.
  Disproved by `Papers.arxiv_2412_20599.prop_3_5_innerAd_not_derivation`,
  `Papers.arxiv_2412_20599.prop_3_5_adLeft_not_derivation`,
  `Papers.arxiv_2412_20599.lemma_3_4_innerAd_not_le_derivation`, and
  `Papers.arxiv_2412_20599.lemma_3_4_innerAd_not_abelian` (see `## Formalization Notes` §5).
- **Theorem 4.5 (`main.tex:794-812`, `arXiv:2412.20599`)**: Claims every 4-dimensional complex
  Zinbiel algebra is isomorphic to one of the pairwise non-isomorphic algebras $A_4^1, \dots,
  A_4^{16}$.
  Disproved by `Papers.arxiv_2412_20599.thm_4_5_not_pairwise_nonisomorphic`,
  `Papers.arxiv_2412_20599.thm_4_5_duplicate_equivs`,
  `Papers.arxiv_2412_20599.thm_4_5_not_exhaustive_abelian`, and
  `Papers.arxiv_2412_20599.thm_4_5_not_exhaustive_nonabelian` (see `## Formalization Notes` §8).
  - Downstream results not formalized (depend on refuted Theorem 4.5): the Table 3 entries of
    Theorem 4.6 (`main.tex:946-986`) for the intended distinct classes $A_4^{13}, A_4^{14},
    A_4^{15}(\alpha), A_4^{16}$ whose defining tables were overwritten by duplicates of
    $A_4^{12}$ in compiled Theorem 4.5 (`main.tex:808-811`), and the claimed exhaustiveness of
    Table 3 over all 4-dimensional complex Zinbiel algebras. (All distinct compiled models
    $A_4^1$–$A_4^{12}$, plus $A_4^0$ and $A_2^1 \oplus A_2^1$, are formalized in
    `LowDimInnerDerivations.lean`, and Corollary 4.7(3) is proved unconditionally for all
    4-dimensional complex Zinbiel algebras via `Nilpotency.lean`.)

Additional local discrepancies (Definition 2.3 composition remark, Proposition 2.4 bracket
order, Theorem 4.1 omission of $A_2^0$, Theorem 4.4 / Table 2 entry for $A_3^7$, Theorem 4.6 /
Table 3 dimension of $A_4^2$, coefficient of $A_4^{10}$, proof of $A_4^{14}$, $\alpha = 0$
degeneration of $A_4^{15}$, and Section 5 prose dimension shift) are disproved and repaired in
`ErrataCounterexamples.lean`, `Classification2D3D.lean`, and `LowDimInnerDerivations.lean`;
see [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2412_20599.lean` — Top-level umbrella re-exporting all modules below.
- `Papers/arxiv_2412_20599/Derivations.lean` — Section 2: left/right multiplication operators
  `leftMul` / `rightMul`, commutator bracket `commBracket`, `IsZinbielDerivation`,
  `derivationLieSubalgebra`, derivation characterizations (Proposition 2.4), commutator
  derivation property (Theorem 2.5), and right-multiplication identities / 2-step nilpotent
  subalgebra results (Lemma 2.6).
- `Papers/arxiv_2412_20599/InnerDerivations.lean` — Section 3 and Section 4 opening algorithm:
  `innerAd`, `adLeft`, `innerAdSubmodule`, annihilators (`rightAnnihilator`, `leftAnnihilator`,
  `twoSidedAnnihilator`, `commAnnihilator`), ideal closure (Lemma 3.3), adjoint stability and
  `innerDerLieIdeal` (Lemma 3.4, Proposition 3.5), linear combinations (Proposition 3.6),
  structure-constant matrix formula `innerAd_toMatrix_apply`, and rank-nullity bounds.
- `Papers/arxiv_2412_20599/Nilpotency.lean` — Zinbiel isomorphisms `ZinbielEquiv`, isomorphism
  invariants, nilpotency of the total product `Z.totalMul`, existence of a nonzero two-sided
  annihilator `twoSidedAnnihilator_ne_bot`, the general bound
  $\dim_K \mathrm{Inn}(Z) \le \dim_K A - 1$, and triviality of inner derivations in dimension
  $2$.
- `Papers/arxiv_2412_20599/LowDimModels.lean` — Explicit coordinate models on `Fin n → ℂ` for
  all compiled 2-, 3-, and 4-dimensional classes (`A2_0`, `A2_1`, `A3_1`–`A3_7`, `A4_0`,
  `A4_1`–`A4_16`, `A4_directSum`) and the 5-dimensional counterexample `cexAnnR5D`.
- `Papers/arxiv_2412_20599/Classification2D3D.lean` — Unconditional isomorphism classification
  of 2-dimensional (adjusted formulation of Theorem 4.1) and 3-dimensional (Theorem 4.3) complex
  Zinbiel algebras, including pairwise non-isomorphism of all seven 3-dimensional classes.
- `Papers/arxiv_2412_20599/LowDimInnerDerivations.lean` — Explicit matrix representations and
  dimensions of inner derivations for Tables 1–3 (Theorems 4.2, 4.4, 4.6) and unconditional
  bounds plus attainment witnesses for Corollary 4.7(1)–(3).
- `Papers/arxiv_2412_20599/ErrataCounterexamples.lean` — Formal counterexamples and disproofs
  for all formalization notes and refuted claims, plus `standing_hypotheses_nonvacuous`.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` of
Bouzid Mosbahi and Ahmed Zahari, *An Algorithmic Approach to Inner Derivations of
Low-Dimensional Zinbiel Algebras* (`arXiv:2412.20599v1`). Every discrepancy is witnessed by a
public, `sorry`-free theorem in `Papers/arxiv_2412_20599/ErrataCounterexamples.lean` (and, for
the Section 5 dimension-shift remark in §10, in `LowDimInnerDerivations.lean`) proved under
standard Lean axioms on genuine finite-dimensional complex Zinbiel algebras; non-vacuity of the
standing hypotheses on all counterexample carriers is verified by
`Papers.arxiv_2412_20599.standing_hypotheses_nonvacuous`.

### 1. Definition 2.3 (`main.tex:187`) — Composition closure of `Der(A)`

- **Compiled statement**: "The set $\mathrm{Der}(A)$ forms an associative algebra with respect
  to the composition operation $\circ$, and it is a Lie algebra with respect to the bracket
  $[d_1, d_2] = d_1 \circ d_2 - d_2 \circ d_1$."
- **Note**: $\mathrm{Der}(A)$ is a Lie subalgebra of $\mathrm{End}(A)$, but it is not
  in general closed under composition of endomorphisms.
- **Counterexample**: On the 2-dimensional complex Zinbiel algebra $A_2^1$ ($e_1 \circ e_1 = e_2$),
  the diagonal endomorphism $d(x_1, x_2) = (x_1, 2 x_2)$ is a Zinbiel derivation, whereas
  $d \circ d$ satisfies $(d \circ d)(e_1 \circ e_1) = 4 e_2 \ne 2 e_2 =
  (d \circ d)(e_1) \circ e_1 + e_1 \circ (d \circ d)(e_1)$.
  Verified by `Papers.arxiv_2412_20599.def_2_3_derivation_comp_not_closed`.
- **Formalization**: The valid Lie subalgebra structure on $\mathrm{Der}(A)$ is formalized in
  `Papers.arxiv_2412_20599.derivationLieSubalgebra` (`Derivations.lean`).

### 2. Proposition 2.4 (`main.tex:192-236`) — Commutator notation and ordering

- **Compiled statement**: Lists conditions (ii) $[L_u, L_d] = L_{d(u)}$ and (iii)
  $[R_u, R_d] = R_{d(u)}$ for $d \in \mathrm{Hom}(A)$, while the proof (`main.tex:210, 228`)
  uses $d \in \mathrm{End}(A)$ and computes $d(L_u(v)) - L_u(d(v)) = L_{d(u)}(v)$ and
  $d(R_u(v)) - R_u(d(v)) = R_{d(u)}(v)$.
- **Note**: $L_d$ and $R_d$ stand for the linear endomorphism $d$, and the bracket order
  matching the proof is $[d, L_u] = L_{d(u)}$ and $[d, R_u] = R_{d(u)}$ (opposite sign to
  $[L_u, d]$ and $[R_u, d]$).
- **Counterexample**: On $A_2^1$, the diagonal derivation $d(x_1, x_2) = (x_1, 2 x_2)$ and
  $u = e_1$ satisfy $[L_{e_1}, d](e_1) = -e_2 \ne e_2 = L_{d(e_1)}(e_1)$ and
  $[R_{e_1}, d](e_1) = -e_2 \ne e_2 = R_{d(e_1)}(e_1)$.
  Verified by `Papers.arxiv_2412_20599.prop_2_4_reversed_bracket_false`.
- **Formalization**: Formalized with the exact identities $[d, L_u] = L_{d(u)}$ and $[d, R_u] = R_{d(u)}$
  in `Papers.arxiv_2412_20599.isZinbielDerivation_iff_lie_leftMul` and
  `Papers.arxiv_2412_20599.isZinbielDerivation_iff_lie_rightMul` (`Derivations.lean`).

### 3. Lemma 2.6 (`main.tex:283-314`) — Multiplication operators as subalgebras of `Der(A)` (Refuted)

- **Compiled statement**: Claims that $R(A) = \{R_u \mid u \in A\}$ and
  $L(A) = \{L_u \mid u \in A\}$ are subalgebras of $\mathrm{Der}(A)$, asserting in the proof
  (`main.tex:295, 301, 306`) that $R_u R_v = R_{[u, v]}$, $L_u L_v = L_{[u, v]}$,
  $[R_u, R_v] = R_{[u, v]}$, and $[L_u, L_v] = L_{[u, v]}$.
- **Note**: Neither $L_u$ nor $R_u$ is in general a derivation of a Zinbiel algebra, and
  none of the four operator identities holds in general. Instead, right multiplication operators
  satisfy $R_u \circ R_v = R_{u \circ v + v \circ u}$ and $[R_u, R_v] = 0$.
- **Counterexamples**:
  - On $A_3^7$, neither $L_{e_1}$ nor $R_{e_1}$ is a derivation
    (`Papers.arxiv_2412_20599.lemma_2_6_leftMul_not_derivation`,
    `Papers.arxiv_2412_20599.lemma_2_6_rightMul_not_derivation`), and both
    $R_{e_1} \circ R_{e_1} \ne R_{[e_1, e_1]}$ and $L_{e_1} \circ L_{e_1} \ne L_{[e_1, e_1]}$
    (`Papers.arxiv_2412_20599.lemma_2_6_rightMul_comp_ne_commBracket`,
    `Papers.arxiv_2412_20599.lemma_2_6_leftMul_comp_ne_commBracket`).
  - On $A_4^1$, $[R_{e_1}, R_{e_2}] = 0 \ne R_{[e_1, e_2]}$ and
    $[L_{e_1}, L_{e_2}] \ne L_{[e_1, e_2]}$
    (`Papers.arxiv_2412_20599.lemma_2_6_lie_rightMul_ne_commBracket`,
    `Papers.arxiv_2412_20599.lemma_2_6_lie_leftMul_ne_commBracket`).
- **Valid structural results**: `Papers.arxiv_2412_20599.rightMul_comp_rightMul`,
  `Papers.arxiv_2412_20599.lie_rightMul_rightMul`,
  `Papers.arxiv_2412_20599.rightMulLieSubalgebra` ($R(A)$ is unconditionally an abelian Lie
  subalgebra of $\mathrm{End}(A)$), and for 2-step nilpotent Zinbiel algebras
  `Papers.arxiv_2412_20599.isZinbielDerivation_leftMul_of_isTwoStepNilpotent` and
  `Papers.arxiv_2412_20599.isZinbielDerivation_rightMul_of_isTwoStepNilpotent`
  (`Derivations.lean`).

### 4. Lemma 3.3 (`main.tex:341-385`) — Two-sided ideal property of annihilators (Refuted)

- **Compiled statement**: Claims that both $\mathrm{Ann}_R(A)$ and $\mathrm{Ann}_L(A)$ are
  two-sided ideals of a Zinbiel algebra $A$. (Note also that Definition 3.2 at
  `main.tex:331-335` writes $A \circ u = 0$ for $\mathrm{Ann}_R$ and $u \circ A = 0$ for
  $\mathrm{Ann}_L$, whereas the proof at `main.tex:351, 361` reverses the two equations.)
- **Note**: While $\{u \in A \mid \forall w,\, w \circ u = 0\}$ is unconditionally a
  two-sided ideal (using the Zinbiel identity $w \circ (u \circ v) = (w \circ u) \circ v -
  w \circ (v \circ u)$), the set $\{u \in A \mid \forall w,\, u \circ w = 0\}$ is a right ideal
  but need not be closed under left multiplication.
- **Counterexample**: In the 5-dimensional complex Zinbiel algebra `cexAnnR5D`
  ($e_1 \circ e_1 = e_5$, $e_1 \circ e_2 = e_3$, $e_1 \circ e_3 = e_4$, $e_3 \circ e_1 = e_4$,
  $e_5 \circ e_2 = e_4$), the basis element $e_2$ satisfies $e_2 \circ w = 0$ for all $w$, yet
  $e_1 \circ e_2 = e_3$ satisfies $e_3 \circ e_1 = e_4 \ne 0$.
  Verified by `Papers.arxiv_2412_20599.lemma_3_3_rightAnnihilator_not_left_ideal`.
- **Valid structural results**: `Papers.arxiv_2412_20599.leftAnnihilator_mul_left`,
  `Papers.arxiv_2412_20599.leftAnnihilator_mul_right`,
  `Papers.arxiv_2412_20599.rightAnnihilator_mul_right`,
  `Papers.arxiv_2412_20599.twoSidedAnnihilator_mul_left`,
  `Papers.arxiv_2412_20599.twoSidedAnnihilator_mul_right`, and
  `Papers.arxiv_2412_20599.prec_mem_twoSidedAnnihilator_of_isTwoStepNilpotent`
  (`InnerDerivations.lean`).

### 5. Lemma 3.4 (`main.tex:388-449`) and Proposition 3.5 (`main.tex:452-505`) — Adjoint maps as derivations and Lie ideal (Refuted)

- **Compiled statements**:
  - Proposition 3.5 (`main.tex:452-458`) claims that for every Zinbiel algebra $A$ and every
    $w \in A$, $\mathrm{ad}_w(u) = w \circ u - u \circ w$ is a derivation of $A$ (its proof at
    `main.tex:470` invokes the associative law $(u \circ v) \circ w = u \circ (v \circ w)$).
  - Lemma 3.4 (`main.tex:388-390`) claims that $\mathrm{Inn}(A)$ is an ideal of the Lie algebra
    $\mathrm{Der}(A)$, asserting in its proof (`main.tex:397, 428-446`) that
    $[\mathrm{ad}_w, \mathrm{ad}_{w'}] = 0$ for all $w, w' \in A$.
- **Note**: In general, $\mathrm{ad}_w$ need not satisfy the Leibniz rule for the
  Zinbiel product, so $\mathrm{Inn}(A)$ need not be contained in $\mathrm{Der}(A)$, and the
  maps $\mathrm{ad}_w$ need not commute under the Lie bracket in $\mathrm{End}(A)$.
- **Counterexamples**:
  - On $A_3^7$, neither $\mathrm{ad}_{e_1}$ nor $\mathrm{ad}^L_{e_1}$ is a Zinbiel derivation
    (`Papers.arxiv_2412_20599.prop_3_5_innerAd_not_derivation`,
    `Papers.arxiv_2412_20599.prop_3_5_adLeft_not_derivation`), so
    $\mathrm{Inn}(A_3^7) \not\subseteq \mathrm{Der}(A_3^7)$
    (`Papers.arxiv_2412_20599.lemma_3_4_innerAd_not_le_derivation`).
  - On $A_4^1$, $[\mathrm{ad}_{e_1}, \mathrm{ad}_{e_2}](e_1) = -2 e_4 \ne 0$
    (`Papers.arxiv_2412_20599.lemma_3_4_innerAd_not_abelian`).
- **Valid structural results**: $[d, \mathrm{ad}_w] = \mathrm{ad}_{d(w)}$ holds unconditionally
  for every derivation $d \in \mathrm{Der}(A)$
  (`Papers.arxiv_2412_20599.lie_derivation_innerAd`), so the intersection
  $\mathrm{Inn}(A) \cap \mathrm{Der}(A)$ is unconditionally a Lie ideal of $\mathrm{Der}(A)$
  (`Papers.arxiv_2412_20599.innerDerLieIdeal`). Under 2-step nilpotency, $\mathrm{Inn}(A)
  \subseteq \mathrm{Der}(A)$ and $[\mathrm{ad}_w, \mathrm{ad}_{w'}] = 0$
  (`Papers.arxiv_2412_20599.isZinbielDerivation_innerAd_of_isTwoStepNilpotent`,
  `Papers.arxiv_2412_20599.innerAdSubmodule_le_derivationSubmodule_of_isTwoStepNilpotent`,
  `Papers.arxiv_2412_20599.lie_innerAd_innerAd_of_isTwoStepNilpotent`).

### 6. Theorem 4.1 (`main.tex:569-571`) — Omission of the 2-dimensional abelian class

- **Compiled statement**: Lists only $A_2^1$ ($e_1 \circ e_1 = e_2$) as the isomorphism class of
  2-dimensional complex Zinbiel algebras.
- **Note**: The 2-dimensional abelian (zero-product) Zinbiel algebra $A_2^0$ is omitted
  and is not isomorphic to $A_2^1$.
- **Counterexample**: `Papers.arxiv_2412_20599.thm_4_1_omits_abelian`.
- **Formalization**: Complete classification into $\{A_2^0, A_2^1\}$ and non-abelian uniqueness of
  $A_2^1$ proved in `Papers.arxiv_2412_20599.classification_dim2`,
  `Papers.arxiv_2412_20599.classification_dim2_nonabelian`, and
  `Papers.arxiv_2412_20599.not_nonempty_zinbielEquiv_A2_0_A2_1` (`Classification2D3D.lean`).

### 7. Theorem 4.4 / Table 2 (`main.tex:729-735`) — Inner derivations of $A_3^7$

- **Compiled statement**: Table 2 lists the zero matrix and dimension $0$ for $A_3^7$
  ($e_1 \circ e_1 = e_2$, $e_1 \circ e_2 = \tfrac{1}{2} e_3$, $e_2 \circ e_1 = e_3$).
- **Note**: On $A_3^7$, $\mathrm{ad}_w$ has third row $(-\tfrac{1}{2} a_2,
  \tfrac{1}{2} a_1, 0)$ with $\dim_{\mathbb{C}} \mathrm{Inn}(A_3^7) = 2$, and the genuine
  derivation subspace $\mathrm{Inn}(A_3^7) \cap \mathrm{Der}(A_3^7) = \mathbb{C} \cdot
  \mathrm{ad}_{e_2}$ has dimension $1 \ne 0$.
- **Counterexample**: `Papers.arxiv_2412_20599.thm_4_4_A3_7_innerAd_ne_zero`.
- **Formalization**: Exact matrix and dimensions proved in
  `Papers.arxiv_2412_20599.innerAd_toMatrix_A3_7`,
  `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_A3_7`,
  `Papers.arxiv_2412_20599.isZinbielDerivation_innerAd_A3_7_iff`, and
  `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_inf_derivationSubmodule_A3_7`
  (`LowDimInnerDerivations.lean`).

### 8. Theorem 4.5 (`main.tex:794-812`) — 4-dimensional classification (Refuted)

- **Compiled statement**: Asserts that any 4-dimensional complex Zinbiel algebra is isomorphic
  to one of the pairwise non-isomorphic algebras $A_4^1, \dots, A_4^{16}$ listed at
  `main.tex:796-811`.
- **Discrepancies**:
  1. **Duplicate definitions**: In the compiled text (`main.tex:807-811`), $A_4^{12}, A_4^{13},
     A_4^{14}, A_4^{15}, A_4^{16}$ are all verbatim identical ($e_1 \circ e_2 = e_3$,
     $e_2 \circ e_1 = e_4$), giving a counterexample to pairwise non-isomorphism
     (`Papers.arxiv_2412_20599.thm_4_5_not_pairwise_nonisomorphic`,
     `Papers.arxiv_2412_20599.thm_4_5_duplicate_equivs`).
  2. **Omitted classes**: Both the 4-dimensional abelian algebra $A_4^0$ and the non-abelian
     decomposable algebra $A_2^1 \oplus A_2^1$ (`A4_directSum`) are non-isomorphic to every
     algebra in the compiled list
     (`Papers.arxiv_2412_20599.thm_4_5_not_exhaustive_abelian`,
     `Papers.arxiv_2412_20599.thm_4_5_not_exhaustive_nonabelian`).
- **Scope impact**: Because the multiplication tables of $A_4^{13}$–$A_4^{16}$ were overwritten
  in compiled Theorem 4.5, the Table 3 entries for the intended distinct classes
  $A_4^{13}, A_4^{14}, A_4^{15}(\alpha), A_4^{16}$ cannot be formalized from the compiled
  source. Every distinct compiled model ($A_4^1$–$A_4^{12}$, plus $A_4^0$ and
  $A_2^1 \oplus A_2^1$) is formalized, and Corollary 4.7(3) is proved unconditionally for all
  4-dimensional complex Zinbiel algebras independently of Theorem 4.5.

### 9. Theorem 4.6 / Table 3 (`main.tex:814-1044`) — Specific 4-dimensional matrix and dimension entries

- **Title typo (`main.tex:815, 818`)**: Theorem 4.6 and Table 3 say "three-dimensional" where
  the entries concern four-dimensional algebras.
- **$A_4^2$ dimension (`main.tex:834-840`)**: The matrix fourth row is $(a_2 - a_3, -a_1, a_1,
  0)$, which has rank $2$ in the parameters $(a_1, a_2, a_3, a_4)$, but Table 3 lists dimension
  $3$. Refuted by `Papers.arxiv_2412_20599.thm_4_6_A4_2_finrank_ne_three`; exact matrix and
  dimension $2$ proved in `Papers.arxiv_2412_20599.innerAd_toMatrix_A4_2` and
  `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_A4_2`.
- **$A_4^{10}$ matrix coefficient (`main.tex:922-928`)**: From $e_1 \circ e_2 = 0$ and
  $e_2 \circ e_1 = -e_4$, the fourth row of $\mathrm{ad}_w$ is $(a_2, -a_1, 0, 0)$ rather than
  $(2 a_2, -2 a_1, 0, 0)$ (the dimension remains $2$). Refuted by
  `Papers.arxiv_2412_20599.thm_4_6_A4_10_matrix_ne_twice`; exact matrix and dimension proved
  in `Papers.arxiv_2412_20599.innerAd_toMatrix_A4_10` and
  `Papers.arxiv_2412_20599.finrank_innerAdSubmodule_A4_10`.
- **$A_4^{14}$ proof calculation (`main.tex:990-1044`)**: Starting from the compiled table
  $e_1 \circ e_2 = e_3$, $e_2 \circ e_1 = e_4$, the proof asserts $\mathrm{ad}_w(e_1) = 0$
  (`main.tex:1009`) and displays a matrix with zero third row (`main.tex:1034`), whereas
  $\mathrm{ad}_{e_2}(e_1) = e_3 - e_4$ has nonzero $(3, 1)$-entry. Refuted by
  `Papers.arxiv_2412_20599.thm_4_6_A4_14_proof_discrepancy`.
- **$A_4^{15}$ formula at $\alpha = 0$ (`main.tex:962-976`)**: In the displayed Table 3 matrix
  for $\alpha \ne -1$, the entry $a_2 - \frac{1+\alpha}{1-\alpha} a_2$ vanishes identically at
  $\alpha = 0$ (giving dimension $0$, not $2$; and is undefined at $\alpha = 1$). Witnessed by
  `Papers.arxiv_2412_20599.thm_4_6_A4_15_alpha_zero_matrix_zero`.

### 10. Section 5 Conclusion (`main.tex:1060`) — Shifted dimension prose

- **Compiled prose**: States that the dimension of inner derivations "ranges between zero and
  two for two-dimensional complex Zinbiel algebras and between zero and three for
  three-dimensional complex Zinbiel algebras".
- **Note**: The bounds are shifted down by one dimension relative to Corollary 4.7
  (`main.tex:1049-1054`), which correctly states $0$ for dimension $2$, $[0, 2]$ for dimension
  $3$, and $[0, 3]$ for dimension $4$ (proved unconditionally in
  `Papers.arxiv_2412_20599.corollary_4_7_dim2`,
  `Papers.arxiv_2412_20599.corollary_4_7_dim3`, and
  `Papers.arxiv_2412_20599.corollary_4_7_dim4`).

## Source & Attribution

- **Title**: *An Algorithmic Approach to Inner Derivations of Low-Dimensional Zinbiel Algebras*
- **Author(s)**: Bouzid Mosbahi, Ahmed Zahari
- **Copyright**: Copyright © 2024 Bouzid Mosbahi, Ahmed Zahari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.20599 (`arXiv:2412.20599v1`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

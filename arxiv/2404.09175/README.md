# Expansions in Completions of Global Function Fields

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Chunlin Wang, *"Expansions in completions of global function fields"*
(`arXiv:2404.09175v1`), inside `namespace Papers.arxiv_2404_09175`.

## Formalization Notes

Source: Chunlin Wang, *"Expansions in completions of global function fields"*, `arXiv:2404.09175v1`
(`main.tex`).

All numbered theorems, propositions, and lemmas of `arXiv:2404.09175v1` hold as stated under
standard Lean axioms (with an explicit nonemptiness hypothesis added to Lemma 3.3). Two minor
indexing and scaling discrepancies in the Section 4 $\beta$-expansion exposition and proof text,
together with the Lemma 3.3 nonemptiness repair, are noted below, with compiling counterexamples on
`LaurentSeries (ZMod 2)`.

### 1. Off-by-one iterate index in the $\beta$-expansion digit formula (`main.tex:395–396`)

- **Location in `arXiv:2404.09175v1`**: Section 4, lines 395–396 (`main.tex`).
- **Source statement**: After setting $T(x) := \beta x - [\beta x]$ and $T^0(x) = x$ for
  $x \in \mathbb{F}_q\llbracket 1/z\rrbracket$, the text writes
  $$x = \frac{a_1}{\beta} + \frac{a_2}{\beta^2} + \cdots, \qquad \text{where } a_n = [\beta T^n x] \in \mathbb{F}_q[z] \quad (n \ge 1).$$
- **Note**: With $1$-based indexing $\{a_n\}_{n \ge 1}$, the $n$-th digit in the identity
  $x = \sum_{n \ge 1} a_n / \beta^n$ is $a_n = [\beta T^{n-1} x]$ rather than $[\beta T^n x]$
  (matching Rényi's recursion $T^{n-1}(x) = a_n / \beta + T^n(x) / \beta$; cf. M. Hbaib and
  M. Mkaouar, *Int. J. Number Theory* 2 (2006), §2, and K. Scheicher and V. Sirvent, *Finite Fields
  Appl.* 27 (2014), §2). Over $\mathbb{F}_2$ with $\beta = z$ ($\deg \beta = 1$) and
  $x = 1/z \in \mathbb{F}_2\llbracket 1/z\rrbracket$, one has $\beta x = 1$, $T(x) = \{1\} = 0$, and
  $[\beta T^n x] = 0$ for all $n \ge 1$, so $\sum_{n \ge 1} [\beta T^n x] / \beta^n = 0 \ne x$,
  whereas $a_1 = [\beta T^0 x] = 1$ and $a_n = [\beta T^{n-1} x] = 0$ ($n \ge 2$) give
  $a_1 / \beta = 1/z = x$.
- **Formalization**: `Papers.arxiv_2404_09175.PowerSeries.betaDigitPoly` uses `0`-based indexing
  `betaDigitPoly β x n = [β T^n x]` for `n : ℕ` (corresponding to $a_{n+1} = [\beta T^n x]$), and
  `Papers.arxiv_2404_09175.PowerSeries.betaExpansion_off_by_one_counterexample` in
  `BetaExpansion.lean` verifies the counterexample above on `LaurentSeries (ZMod 2)`.

### 2. Degree bound at $x = 1$ and power-of-$z$ scaling in the proof of Theorem 4.1 (`main.tex:419–421`)

- **Location in `arXiv:2404.09175v1`**: Section 4, proof of Theorem 4.1,
  lines 419–421 (`main.tex`).
- **Source statement**: With $d = \deg \beta > 0$, $\pi = 1/\beta$, and
  $\Gamma = \{c_0 + c_1/z + \cdots + c_{d-1}/z^{d-1} : c_i \in \mathbb{F}_q\}$, the proof writes
  that for $x \in \mathbb{F}_q\llbracket 1/z\rrbracket$ and $\{a_n\}_{n \ge 1} = d_\beta(x)$, one
  has $\deg a_n < d$ and therefore $a_n / z^d \in \Gamma$ for all $n \ge 1$.
- **Note**: In the cited references (Hbaib–Mkaouar, Lemme 2.8; Scheicher–Sirvent, Theorem 3.3), the
  strict inequality $\deg a_n < d$ holds when $\deg x < 0$ (and hence for $n \ge 2$ on every
  $x \in \mathbb{F}_q\llbracket 1/z\rrbracket$, since $\deg T(x) < 0$), whereas at
  $x = 1 \in \mathbb{F}_q\llbracket 1/z\rrbracket$ one has $a_1 = [\beta \cdot 1] = [\beta]$ of
  degree $d \not< d$. Moreover, for a polynomial $a_n = \sum_{j=0}^{d-1} c_j z^j \in \mathbb{F}_q[z]$
  of degree $< d$, the representative in $\Gamma = \{c_0 + c_1/z + \cdots + c_{d-1}/z^{d-1}\}$ is
  $a_n / z^{d-1}$ rather than $a_n / z^d$: for $\beta = z$ ($d = 1$, $\Gamma = \mathbb{F}_2$) and
  $x = 1/z$ ($a_1 = 1$, $\deg a_1 = 0 < 1$), one has $a_1 / z^d = 1/z \notin \Gamma$, whereas
  $a_1 / z^{d-1} = 1 \in \Gamma$.
- **Formalization**: `Papers.arxiv_2404_09175.PowerSeries.betaExpansion_proof_scaling_counterexample`
  in `BetaExpansion.lean` verifies both properties on `LaurentSeries (ZMod 2)` for $\beta = z$.
  Applying the $(\Gamma, \pi)$-expansion characterization (`Place.hasPropertyB_iff_isAlgebraicOver_of_isAddClosed`)
  to $T(x)$ (whose digits $\{a_{n+1}\}_{n \ge 1}$ satisfy $\deg a_{n+1} < d$) with scaling
  $a_{n+1} / z^{d-1} \in \Gamma$ proves Theorem 4.1 (`PowerSeries.betaExpansion_tfae` in
  `BetaAutomaticity.lean`) exactly as stated.

### 3. Nonemptiness hypothesis in Lemma 3.3 (`main.tex:291–293`)

- **Location in `arXiv:2404.09175v1`**: Section 3, Lemma 3.3 (`main.tex`).
- **Source statement**: The lemma states that a subset $S \subset K_v$ is additively closed if and
  only if $S$ is an $\mathbb{F}_p$-linear subspace of $K_v$.
- **Note**: The empty set $\emptyset \subset K_v$ is vacuously additively closed, yet is not an
  $\mathbb{F}_p$-linear subspace because $0 \notin \emptyset$. Every downstream application in the
  paper applies Lemma 3.3 to a complete residue system $\Gamma$ modulo $\pi A_v$, which is
  nonempty.
- **Formalization**: `Papers.arxiv_2404_09175.Set.isAddClosed_iff_exists_submodule` and
  `Papers.arxiv_2404_09175.Set.isAddClosed_iff_exists_subspace_of_charP` in
  `LocalAlgClosure.lean` make the hypothesis `(hS : S.Nonempty)` explicit.

## Source & Attribution

- **Title**: *Expansions in completions of global function fields*
- **Author(s)**: Chunlin Wang
- **Copyright**: Copyright © 2024 Chunlin Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09175 (`arXiv:2404.09175v1`); arXiv `math.NT` (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, remark, example, and question resolution in
`arXiv:2404.09175v1` is formalized on canonical global function field, place completion, automatic
sequence, and formal power/Laurent series carriers from `Mathlib`, `TauCeti`, and `PaperLib`,
and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). No
megatheorems or external conjecture hypotheses are assumed in any proved theorem.

Conjecture 1.2 (`Place.PropertyBConjecture`) and its power-series reformulation Conjecture 1.2'
(`PowerSeries.PropertyBConjecture`) are formalized as `Prop` predicates, and their equivalence
across all global function fields of characteristic $p$ is proved in
`propertyBConjecture_iff_powerSeries`. Two minor indexing/scaling discrepancies in the Section 4
$\beta$-expansion formulas and proof text are documented with compiling counterexamples in
`## Formalization Notes`.

## Module Map

| Module | Contents (`arXiv:2404.09175v1`) |
|:--- |:--- |
| `Defs.lean` | Section 1 (Fact A, Fact B / Christol's theorem on $\mathbb{F}_q((z))$, complete residue systems, unique $(\Gamma, \pi)$-expansions (Eq. (1)), Property A, Property B), necessity of rationality of $\pi$ and $\Gamma$, and Lemma 3.1 |
| `LaurentEmbedding.lean` | Section 2 & 3 canonical $\mathbb{F}_q$-algebra embeddings $\mathbb{F}_q\llbracket\pi\rrbracket \hookrightarrow K_v$ and $\mathbb{F}_q((\pi)) \hookrightarrow K_v$, `Place.laurentSubfield`, and algebraicity transfer |
| `RationalLocalDegree.lean` | Section 2 residue quotients $A_v / \pi A_v$ and $A / \pi A$, $[K_v : \mathbb{F}_q((\pi))] = ef$, and $[K_v : \mathbb{F}_q((\pi))] \le [K : \mathbb{F}_q(\pi)]$ |
| `RationalNecessity.lean` | Lemma 2.1 and Lemma 2.2 (both basis and $ef$-element linear-independence forms) |
| `RationalExpansion.lean` | Lemma 2.3, Theorem 1.1, and concrete positive/negative non-vacuity checks over $\mathbb{F}_2(X)$ |
| `LocalAlgClosure.lean` | Lemma 3.3, relative algebraic closure $K^a \subseteq K_v$ (`Place.algClosure`), functoriality along $w \mid v$, and Lemma 3.6 |
| `CompletionDegree.lean` | Lemma 3.7 and Theorem 3.4 (`[L^a : K^a] = [L_w : K_v]`) |
| `AutomaticAlgebraicity.lean` | Conjecture 1.2 (`Place.PropertyBConjecture`) and Lemma 3.2 |
| `AlgebraicExpansion.lean` | Theorem 3.5 (Property B for additively closed complete residue systems) |
| `AlgebraicExamples.lean` | Remark 2.4 (`not_exists_uniformizer_finrank_eq_of_not_isIso_ratFunc`), Section 3 Example 1 ($P$-adic completion of $\mathbb{F}_q(X)$ and specialization $P(X) = X$), Section 3 Example 2 (cosets $\Gamma + \xi$), and power-series $(\Gamma, P)$-expansions |
| `PowerSeriesExpansion.lean` | Conjecture 1.2' (`PowerSeries.PropertyBConjecture`) and `propertyBConjecture_iff_powerSeries` (Conjecture 1.2 $\iff$ Conjecture 1.2') |
| `TwoElementResidue.lean` | Theorem 3.8 (two-element residue systems in $\mathbb{F}_2\llbracket z\rrbracket$ modulo $z$) and an explicit non-additively closed witness |
| `BetaExpansion.lean` | Section 4 integer/fractional parts $[x]$, $\{x\}$, $\beta$-transformation $T(x) = \beta x - [\beta x]$, digit polynomials $d_\beta(x)$, degree bounds, convergence/uniqueness, and Section 4 formalization notes counterexamples |
| `BetaAutomaticity.lean` | Hbaib–Mkaouar Theorem 5.4 (`isAlgebraic_of_isAutomatic_betaDigitPoly_one`), Theorem 4.1 (`betaExpansion_tfae`), Pisot/Salem series (`IsPisotSeries`, `IsSalemSeries`), and answers to Questions 1, 2, and 3 ($\beta = z + 1/z$ over $\mathbb{F}_2$) |

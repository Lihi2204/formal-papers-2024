# Transcendence for Pisot Morphic Words over an Algebraic Base (`arXiv:2405.05279`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of *Transcendence for Pisot morphic words over an algebraic base* by Pavol
Kebis, Florian Luca, Joel Ouaknine, Andrew Scoones, and James Worrell (`arXiv:2405.05279`), exported
via [`Papers/arxiv_2405_05279.lean`](Papers/arxiv_2405_05279/) inside
`namespace Papers.arxiv_2405_05279`.

## Formalization Notes

The notes below record statement and formula discrepancies encountered while formalizing
Pavol Kebis, Florian Luca, Joel Ouaknine, Andrew Scoones, and James Worrell,
*Transcendence for Pisot morphic words over an algebraic base*, `arXiv:2405.05279`
(`CobhamPisotarXiv.tex`, DOI `10.1017/etds.2026.10324`).
Each item identifies the compiled source location, explains the mathematical discrepancy, cites the
compiling Lean 4 counterexample under the standing assumptions, and points to the repaired
formalized statement.

---

### 1. Mahler Measure Dependence in the Polynomial Evaluation Lower Bound

* **Source location**: `CobhamPisotarXiv.tex`, lines
  401–408.
* **Mathematical note**: For $f \in \mathbb{Z}[x]$ of degree $d$ with coefficient $\ell_1$-length
  $L$ and an algebraic number $\beta \in \overline{\mathbb{Q}}$ with $f(\beta) \neq 0$, the stated
  proposition writes $|f(\beta)| > 1 / (c^d L^{\deg(\beta)})$ where "$c$ is a constant that depends
  only on the height of $\beta$" (where Section 2.2 defines $H(\beta) = H([1 : \beta])$ as the
  absolute multiplicative Weil height, normalized by $1 / [K : \mathbb{Q}]$). In Waldschmidt's
  Liouville estimate, the base constant depends on the Mahler measure
  $M(\beta) = H(\beta)^{\deg(\beta)}$ (equivalently on both $H(\beta)$ and $\deg(\beta)$, which
  still depends only on $\beta$ and suffices at its sole call site in `\label{thm:main2}` where
  $\beta$ is fixed). No function of $H(\beta)$ alone can bound $|f(\beta)|$ from below across
  varying degrees: for every $n \ge 3$, the monic integer trinomial
  $Q_n(Y) = Y^n - 2^{n-2} Y + 1$ has a real algebraic unit root $\alpha_n \in (0, 2^{-(n-3)})$
  with all complex conjugates of modulus $< 2$, so $\beta_n = \alpha_n / 4$ has constant absolute
  multiplicative Weil height $H(\beta_n) = 4$ while evaluating the linear polynomial $f(x) = x$
  ($d = 1$, $L = 1$) gives $|f(\beta_n)| = |\beta_n| < 2^{-(n-1)} \to 0$ as $n \to \infty$ (and
  for $d = 0, L = 1$, $f = 1$ gives $|f(\beta)| = 1 = 1 / (c^0 \cdot 1^{\deg(\beta)})$, making
  strict inequality require $d \ge 1$ when $|\beta| > 1$).
* **Lean counterexample**:
  `Papers.arxiv_2405_05279.not_exists_height_only_liouville_bound` in
  `Papers/arxiv_2405_05279/WordValueSubspace.lean` (exported from
  `Polynomial.not_exists_height_only_liouville_lower_bound` and
  `Polynomial.absMulHeight₁_fixedHeightFourAlg` in
  `PaperLib/NumberTheory/Height/LaurentGap.lean`).
* **Formalized statements**:
  `Papers.arxiv_2405_05279.waldschmidt_liouville_lower` (non-strict bound for all $d \ge 0$ with
  $c = H(\beta)^{\deg(\beta)}$) and `Papers.arxiv_2405_05279.waldschmidt_liouville_strict`
  (strict inequality `>` when $1 < \|\beta\|$ and $1 \le d$) in
  `Papers/arxiv_2405_05279/WordValueSubspace.lean`.

---

### 2. Return-Pair Anchoring in the Balanced-Pair Echoing Criterion

* **Source location**: `CobhamPisotarXiv.tex`, lines
  797–805 vs. lines 811–812 of its proof.
* **Mathematical note**: The lemma statement asks only for a finite set $\Gamma$ of balanced pairs
  such that $\varphi$ lifts to a morphism $\widetilde{\varphi} : \Gamma^+ \to \Gamma^+$ satisfying
  the coincidence condition, whereas lines 811–812 of the proof explicitly assume that $\Gamma$ is
  the output of Livshits's balanced-pair algorithm on a nonempty prefix $x$ of $\boldsymbol{u}$ (so
  every irreducible factor of a consecutive return pair $(xy_i, y_ix)$ belongs to $\Gamma$). Without
  this anchoring condition, the finite set $\Gamma_{\mathrm{coinc}} = \{(a, a) : a \in \Sigma\}$ of
  coincidences alone is closed under $\widetilde{\varphi}$ and trivially satisfies the coincidence
  condition ($k = 0$) for *every* substitution $\varphi$; for the binary Thue–Morse substitution
  $0 \mapsto 01$, $1 \mapsto 10$, its fixed point starting with $0$ is neither eventually periodic
  nor echoing (for every shift pair $r < s$, mismatches have density strictly exceeding $1/8$ on
  arbitrarily long prefixes).
* **Lean counterexample**:
  `Papers.arxiv_2405_05279.exists_primitive_satisfiesCoincidenceCondition_not_eventuallyPeriodic_not_echoing`
  (with `not_isEventuallyPeriodicOneSided_thueMorseFixedPoint` and
  `not_isEchoing_thueMorseFixedPoint`) in `Papers/arxiv_2405_05279/ThueMorseEchoing.lean`.
* **Formalized statements**:
  `Papers.arxiv_2405_05279.isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence` and
  `Papers.arxiv_2405_05279.isEchoing_of_terminatesWithCoincidence` in
  `Papers/arxiv_2405_05279/BalancedPairs.lean`, using `SymbolicDynamics.Substitution.TerminatesWithCoincidence`.

---

### 3. Infinitely-Often vs. All-$n$ Quantifier in the Strong Echoing Non-Vanishing Condition

* **Source location**: `CobhamPisotarXiv.tex`, line 1112
  (`\label{def:echoing2}`, Condition 4) vs. lines 1148, 1175–1180, and 1705–1718.
* **Mathematical note**: Condition 4 of `\label{def:echoing2}` writes "for all $n \in \mathbb{N}$
  and $j \in \{j_0, j_1\}$ we have $\sum_{i \in I_{n,j}} (u_{i+s_n} - u_{i+r_n})\beta^{-i} \neq 0$",
  whereas both Section 6.2 (lines 1148, 1180) and the proof of `\label{thm:kbon}` (lines 1705, 1718)
  explicitly state and prove that this non-vanishing holds *for infinitely many $n \in \mathbb{N}$*
  (obtained by pigeonhole from `\label{prop:non-vanish}`), which is also all that the proof of
  `\label{thm:main2}` uses after passing to an infinite subsequence. On the paper's Tribonacci
  balanced-pair interval construction (`\label{sec:echo}` / `\label{sec:echo2}`), each interval
  polynomial $P_{n,j}(x)$ is a monomial multiple of $Q_{n, i_j}(x)$ for a fixed mismatch tile
  $a_{i_j}$; at $\beta = x_0^{-1}$ where $x_0 \in [-4/5, 0)$ is a real algebraic root of
  $1 + x - x^4 + x^7 + x^8 = 0$ ($|\beta| \ge 5/4 > 1$), $Q_{2,6}(\beta^{-1}) = Q_{2,7}(\beta^{-1}) = 0$,
  and via the single-mismatch transitions of $M_n$ every one of the eight Tribonacci mismatch tiles
  $a_0, \ldots, a_7$ satisfies $Q_{n, i}(\beta^{-1}) = 0$ at some $n \in \{2, 3, 4, 5\}$.
* **Lean counterexample**:
  `Papers.arxiv_2405_05279.exists_real_algebraic_tribonacci_all_tiles_vanish` in
  `Papers/arxiv_2405_05279/KBonacciNonVanishing.lean`.
* **Formalized statements**:
  Both `Papers.arxiv_2405_05279.IsStronglyEchoing` (infinitely-often non-vanishing `∃ᶠ n in Filter.atTop`,
  proved for all $k$-bonacci words in `isStronglyEchoing_kBonacciWord` and sufficient for
  `transcendental_of_isStronglyEchoing`) and `Papers.arxiv_2405_05279.IsStronglyEchoingUniform`
  (all-$n$ non-vanishing, proved for the Fibonacci word in
  `isStronglyEchoingUniform_fibonacciFinWord`, with implication
  `IsStronglyEchoingUniform.isStronglyEchoing` and `transcendental_of_isStronglyEchoingUniform`)
  are formalized in `Papers/arxiv_2405_05279/Echoing.lean` and
  `Papers/arxiv_2405_05279/StrongTranscendence.lean`.

---

### 4. Boundary Argument Order in the Lifted $k$-Bonacci Morphism

* **Source location**: `CobhamPisotarXiv.tex`, line 1408.
* **Mathematical note**: For a mismatch tile $[a, b, c]$ with $a < b < c$ in the boundary case
  $c = k - 1$, line 1408 writes $\widetilde{\varphi}([a, b, c]) := [0]\,\mathrm{pal}(c + 1, b + 1)$.
  Here $c + 1 = k \notin \Sigma = \{0, \ldots, k - 1\}$, whereas top-bottom reversal symmetry of
  line 1403 ($\widetilde{\varphi}([k - 1, b, c]) = [0]\,\mathrm{pal}(c + 1, b + 1)$ for $k - 1 > b > c$),
  the explicit Tribonacci example at line 681 ($\widetilde{\varphi}(a_6) = [0]\,a_1 a_3 a_1$), and
  the cycle-cover formula at line 1462 ($s([a, b, k - 1]) = [b + 1, a + 1, -1]$) all correspond to
  $\widetilde{\varphi}([a, b, k - 1]) = [0]\,\mathrm{pal}(b + 1, a + 1)$.
* **Lean counterexample**:
  `Papers.arxiv_2405_05279.erratum_kBonacciLift_line1408` in
  `Papers/arxiv_2405_05279/KBonacciLift.lean` (showing $c + 1 \not< k$ in general and that on
  $k = 3$, $a_6 = [-1, 1, 2]$, the literal integer recursion `[0] ++ pal(3, 2)` has length $2$
  whereas `balancedLift tribonacciSubst a_6.toPair` has $4$ irreducible tiles matching
  `[0] ++ kBonacciPalPair 3 2 0`).
* **Formalized statement**:
  `Papers.arxiv_2405_05279.kBonacciLift` and
  `Papers.arxiv_2405_05279.balancedLift_toPair_eq_map_kBonacciLift` in
  `Papers/arxiv_2405_05279/KBonacciLift.lean`.

---

### 5. Permutation Sign in the Recurrence Matrix Determinant

* **Source location**: `CobhamPisotarXiv.tex`, line 1213
  and lines 1588–1595.
* **Mathematical note**: In the Leibniz determinant expansion of $M_n$ using the unique cycle cover
  $s$ of $\mathcal{G}_{\widetilde{\varphi}}$, line 1588 writes
  $\det(M_n) = \prod_{i=0}^m (M_n)_{i, s(i)}$ (and line 1213 writes
  $\det(M_n) = x^{\ell_{n,0} + \ell_{n,1} + 8\ell_{n,8}}$ for $k = 3$), omitting the permutation
  sign $\mathrm{sgn}(s) \in \{\pm 1\}$; for $k = 2$ (a single $2$-cycle) and $k = 3$ (a single
  $8$-cycle), $\mathrm{sgn}(s) = -1$, so $\det(M_n) = -x^E$. Because $\pm x^E$ vanishes only at
  $x = 0$, non-singularity of $M_n(\beta^{-1})$ for all $\beta \neq 0$ and the conclusion of
  `\label{prop:non-vanish}` hold unchanged.
* **Lean counterexample**:
  `Papers.arxiv_2405_05279.det_kBonacciPolyMatrix_two_zero` in
  `Papers/arxiv_2405_05279/KBonacciNonVanishing.lean` (`(kBonacciPolyMatrix 2 0).det = - X ^ 2`).
* **Formalized statements**:
  `Papers.arxiv_2405_05279.exists_det_kBonacciPolyMatrix_eq_sign_X_pow` and
  `Papers.arxiv_2405_05279.exists_kBonacciMismatchPoly_aeval_inv_ne_zero` in
  `Papers/arxiv_2405_05279/KBonacciNonVanishing.lean`.

## Source & Attribution

- **Title**: *Transcendence for Pisot morphic words over an algebraic base*
- **Author(s)**: PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE, ANDREW SCOONES, JAMES WORRELL
- **Copyright**: Copyright © 2026 PAVOL KEBIS, FLORIAN LUCA, JOEL OUAKNINE, ANDREW SCOONES, JAMES WORRELL (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.05279 (`arXiv:2405.05279v2`); DOI: https://doi.org/10.1017/etds.2026.10324; Ergodic Theory and Dynamical Systems (Rank #71)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Diophantine, echoing, and $k$-bonacci transcendence results**:
  - Single-linear-form $S$-integer Subspace Theorem (`subspace_theorem_one_form`,
    `subspace_theorem_one_form_finitePlace`), deduced from `NumberField.schmidt_subspace_theorem`,
    together with Lenstra's Laurent polynomial gap theorem (`lenstra_laurent_gap`) and
    Waldschmidt's Liouville lower bound (`waldschmidt_liouville_lower`,
    `waldschmidt_liouville_strict`).
  - Echoing (`IsEchoing`) and strongly echoing (`IsStronglyEchoing`, `IsStronglyEchoingUniform`)
    infinite words, eventual-periodicity closure, and uniform strong echoing of the Fibonacci word
    (`isStronglyEchoingUniform_fibonacciFinWord`).
  - Combinatorial balanced-pair echoing lemma
    (`isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence`,
    `isEchoing_of_terminatesWithCoincidence`) and non-echoing of the binary Thue–Morse fixed point
    (`not_isEchoing_thueMorseFixedPoint`).
  - Rational-transcendental dichotomy for echoing words
    (`transcendental_or_mem_adjoin_of_isEchoing`) and outright transcendence for strongly echoing
    words (`transcendental_of_isStronglyEchoing`) over algebraic bases $\beta \in \mathbb{C}$ with
    $\|\beta\| > 1$.
  - Full $k$-bonacci balanced-pair decomposition and coincidence termination
    (`balancedLift_toPair_eq_map_kBonacciLift`, `terminatesWithCoincidence_kBonacciSubst`),
    Berge's alternating-cycle characterization and uniqueness of the cycle cover of
    $\mathcal{G}_{\widetilde{\varphi}}$ (`unique_cycleCover_iff_isEmpty_alternatingCycle`,
    `unique_cycleCover_kBonacciMismatchGraph`), signed monomial determinant and polynomial vector
    non-vanishing (`exists_det_kBonacciPolyMatrix_eq_sign_X_pow`,
    `exists_kBonacciMismatchPoly_aeval_inv_ne_zero`), strong echoing of the $k$-bonacci and
    Tribonacci words for all $k \ge 2$ (`isStronglyEchoing_kBonacciWord`,
    `isStronglyEchoing_tribonacciWord`), and unconditional transcendence of
    $\llbracket \boldsymbol{u} \rrbracket_\beta$ for the Fibonacci, Tribonacci, and all
    $k$-bonacci words ($k \ge 2$) (`transcendental_wordValue_fibonacciFinWord`,
    `transcendental_wordValue_tribonacciWord`, `transcendental_wordValue_kBonacciWord`).
- **Irreducible Pisot substitutions & open-conjecture hypothesis (`BalancedPairs.lean`)**:
  - Binary irreducible Pisot echoing and the Cobham–Pisot dichotomy
    (`isEchoing_of_isIrreduciblePisot_card_eq_two`,
    `transcendental_or_mem_adjoin_of_binary_pisot_fixedPoint`,
    `transcendental_or_mem_adjoin_of_binary_pisot_morphic`) are deduced using the
    Hollander–Solomyak (2003) / Akiyama–Barge–Berthé–Lee–Siegel (2015) and Barge–Diamond (2002)
    spectral coincidence theorems from
    `PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.CoincidencePillar`.
  - The general finite-alphabet versions (`isEchoing_of_isIrreduciblePisot_pisotConjecture`,
    `transcendental_or_mem_adjoin_of_pisot_fixedPoint_pisotConjecture`,
    `transcendental_or_mem_adjoin_of_pisot_morphic_pisotConjecture`) take the open Pisot
    Substitution Conjecture (`SymbolicDynamics.Substitution.PisotSubstitutionConjecture`) as an
    explicit `Prop` hypothesis binder.

## Source-to-Lean Correspondence

| Source Item (`CobhamPisotarXiv.tex`) | Module | Key Declarations |
|:--- |:--- |:--- |
| Abstract & Sec. 1 (word values & main corollaries) | `WordValueSubspace.lean`, `StrongTranscendence.lean`, `BalancedPairs.lean`, `KBonacci.lean` | `wordValue`, `transcendental_or_mem_adjoin_of_binary_pisot_morphic`, `transcendental_or_mem_adjoin_of_pisot_morphic_pisotConjecture`, `transcendental_wordValue_fibonacciFinWord`, `transcendental_wordValue_kBonacciWord` |
| Sec. 2.1 (substitutions, Pisot morphisms, pure discrete spectrum) | `PaperLib/.../PisotSubstitution/Basic.lean` | `SymbolicDynamics.Substitution.IsPrimitive`, `IsIrreduciblePisot`, `IsFixedPoint`, `HasPureDiscreteSpectrum`, `PisotSubstitutionConjecture` |
| `\label{thm:SUBSPACE}` (Theorem 1, single-form Subspace Theorem) | `WordValueSubspace.lean` | `subspace_theorem_one_form`, `subspace_theorem_one_form_finitePlace` |
| `\label{prop:gap}` (Proposition 2, Lenstra Laurent gap) | `PaperLib/NumberTheory/Height/LaurentGap.lean`, `WordValueSubspace.lean` | `LaurentPolynomial.evalField_eq_zero_of_gap`, `lenstra_laurent_gap` |
| `\label{prop:lower}` (Proposition 3, Liouville evaluation bound) | `PaperLib/NumberTheory/Height/LaurentGap.lean`, `WordValueSubspace.lean` | `waldschmidt_liouville_lower`, `waldschmidt_liouville_strict`, `not_exists_height_only_liouville_bound` |
| `\label{sec:fib}`, `\label{def:echoing}` (Definition 4, echoing words & Fibonacci) | `Echoing.lean` | `IsEchoing`, `isEchoing_of_isEventuallyPeriodicOneSided`, `fibonacciFinWord`, `isStronglyEchoingUniform_fibonacciFinWord` |
| `\label{sec:trib}` (Tribonacci word & numbers $t_n$) | `KBonacciDefs.lean` | `tribonacciSubst`, `tribonacciWord`, `tribonacciNumber`, `length_iterate_tribonacciSubst` |
| Sec. 4.1, `\label{thm:BD}` (balanced pairs & spectral pillars) | `PaperLib/.../PisotSubstitution/BalancedPair.lean`, `CoincidencePillar.lean` | `IsBalancedPair`, `decomposeBalancedPair`, `TerminatesWithCoincidence`, `hollanderSolomyak_hasPureDiscreteSpectrum_iff_terminatesWithCoincidence`, `bargeDiamond_hasPureDiscreteSpectrum_of_card_eq_two` |
| `\label{thm:binary}`, `\label{lem:binary}` (Theorem 7 & Lemma 8) | `ThueMorseEchoing.lean`, `BalancedPairBlocks.lean`, `BalancedPairs.lean` | `isEventuallyPeriodic_or_isEchoing_of_terminatesWithCoincidence`, `isEchoing_of_terminatesWithCoincidence`, `isEchoing_of_isIrreduciblePisot_card_eq_two`, `isEchoing_of_isIrreduciblePisot_pisotConjecture`, `not_isEchoing_thueMorseFixedPoint` |
| `\label{thm:main}` (Theorem 9, dichotomy for echoing words) | `EchoingArithmetic.lean`, `Transcendence.lean` | `transcendental_or_mem_adjoin_of_isEchoing` |
| `\label{def:echoing2}`, `\label{thm:main2}` (Definition 10 & Theorem 11) | `Echoing.lean`, `StrongTranscendence.lean` | `IsStronglyEchoing`, `IsStronglyEchoingUniform`, `transcendental_of_isStronglyEchoing` |
| `\label{sec:kbon}`, `\label{fig:augment}` ($k$-bonacci lift & unique cycle cover) | `KBonacciDefs.lean`, `KBonacciLift.lean`, `KBonacciCycleCover.lean` | `kBonacciSubst`, `kBonacciWord`, `kBonacciLift`, `balancedLift_toPair_eq_map_kBonacciLift`, `terminatesWithCoincidence_kBonacciSubst`, `unique_cycleCover_iff_isEmpty_alternatingCycle`, `unique_cycleCover_kBonacciMismatchGraph` |
| `\label{prop:non-vanish}`, `\label{thm:kbon}` ($k$-bonacci polynomial non-vanishing & strong echoing) | `KBonacciNonVanishing.lean`, `KBonacci.lean` | `kBonacciMismatchPoly`, `kBonacciPolyMatrix`, `exists_det_kBonacciPolyMatrix_eq_sign_X_pow`, `exists_kBonacciMismatchPoly_aeval_inv_ne_zero`, `isStronglyEchoing_kBonacciWord`, `isStronglyEchoing_tribonacciWord` |

## Module Layout

| Module | Description |
|:--- |:--- |
| `Papers/arxiv_2405_05279.lean` | Root umbrella re-exporting all formalization modules |
| `Papers/arxiv_2405_05279/Echoing.lean` | Discrete intervals, density, `IsEchoing`, `IsStronglyEchoing`, and Fibonacci word |
| `Papers/arxiv_2405_05279/WordValueSubspace.lean` | `wordValue`, single-form $S$-integer Subspace Theorem, Laurent gap, and Liouville bounds |
| `Papers/arxiv_2405_05279/EchoingArithmetic.lean` | $S$-adic tuple arithmetic and projective height estimates |
| `Papers/arxiv_2405_05279/Transcendence.lean` | Rational-transcendental dichotomy for echoing words |
| `Papers/arxiv_2405_05279/StrongTranscendence.lean` | Outright transcendence for strongly echoing words and Fibonacci series |
| `Papers/arxiv_2405_05279/ThueMorseEchoing.lean` | Non-periodicity and non-echoing of the binary Thue–Morse fixed point |
| `Papers/arxiv_2405_05279/BalancedPairBlocks.lean` | Infinite block concatenation, slice realizations, and mismatch contraction |
| `Papers/arxiv_2405_05279/BalancedPairs.lean` | Balanced-pair echoing lemma, Pisot echoing, and Cobham–Pisot dichotomy |
| `Papers/arxiv_2405_05279/KBonacciDefs.lean` | $k$-bonacci and Tribonacci substitutions/words, Tribonacci numbers, and tiles |
| `Papers/arxiv_2405_05279/KBonacciLift.lean` | Iterated palindromic closure, lifted morphism, and coincidence termination |
| `Papers/arxiv_2405_05279/KBonacciCycleCover.lean` | Berge's alternating-cycle criterion and unique cycle cover of $\mathcal{G}_{\widetilde{\varphi}}$ |
| `Papers/arxiv_2405_05279/KBonacciNonVanishing.lean` | Mismatch polynomials, recurrence matrix, signed monomial determinant, and non-vanishing |
| `Papers/arxiv_2405_05279/KBonacci.lean` | $3k$-step swap-class reachability, $k$-bonacci strong echoing, and transcendence |

Shared paper-independent prerequisites added in `PaperLib/`:
- `PaperLib/NumberTheory/Height/LaurentGap.lean`
- `PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/Basic.lean`
- `PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/BalancedPair.lean`
- `PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/CoincidencePillar.lean`

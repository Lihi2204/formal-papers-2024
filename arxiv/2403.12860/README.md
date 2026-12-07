# Mutually Orthogoval Projective and Affine Spaces (`arXiv:2403.12860v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All references below are to the compiled LaTeX source `higher-dimensions.tex` (`arXiv:2403.12860v1`). Every item corresponds to a small-parameter or typographical boundary case under the paper's standing assumptions, together with a compiling Lean counterexample and a sharp amended theorem proved under standard Lean axioms.

### 1. Boundary case `(p, n, k) = (2, 1, 2)` in Theorem 5 and Corollary 6

- **Compiled location**: `higher-dimensions.tex`, Section 2, Theorem 5 (lines 126–129) and Corollary 6 (lines 199–201).
- **Note**: Theorem 5 states that for any prime $p$, integer $n \ge 1$, and integer $k \ge 2$, there is a pair of $p$-orthogoval $\mathrm{AG}(k, \mathbb{F}_{p^n})$, and Corollary 6 specializes this at $p = 2$ to a pair of orthogoval $\mathrm{AG}(k, \mathbb{F}_{2^n})$. When $(p, n, k) = (2, 1, 2)$, every affine plane $\mathrm{AG}(2, \mathbb{F}_2)$ on a $4$-point set has lines equal to all $2$-element subsets (`AffineSpaceOn.lines_eq_pairs_of_natCard_eq_two`), so `AffineSpaceOn (GaloisField 2 1) 2 X` is a subsingleton (`AffineSpaceOn.subsingleton_of_natCard_eq_two`) and no pair of distinct (line-)orthogoval or $2$-orthogoval $\mathrm{AG}(2, \mathbb{F}_2)$ spaces exists. In the proof at line 133, for $n = 1$ the map $f(x_1, x_2) = (x_1^2 - x_2, x_2^2 + A x_2 + B x_1)$ simplifies via $x^2 = x$ on $\mathbb{F}_2$ to an $\mathbb{F}_2$-linear automorphism preserving the standard affine plane.
- **Counterexamples**: `not_exists_pair_isKOrthogoval_ag_two_f2` and `not_exists_pair_isOrthogoval_ag_two_galoisField_two_one` in `Papers/arxiv-2403.12860/AffineConstructions.lean`.
- **Amended statements**: Excluding `(p, n, k) = (2, 1, 2)` (resp. `(k, n) = (2, 1)`) yields the sharp theorems `exists_pair_isKOrthogoval_ag_char_p_of_card` / `exists_pair_isKOrthogoval_ag_char_p` and `exists_pair_isOrthogoval_ag_char_two_of_card` / `exists_pair_isOrthogoval_ag_char_two` in `Papers/arxiv-2403.12860/AffineConstructions.lean`.

### 2. Boundary case `(n, k) = (1, 1)` in Corollary 8

- **Compiled location**: `higher-dimensions.tex`, Section 2, Corollary 8 (lines 241–243).
- **Note**: Corollary 8 states that if $n$ is relatively prime to $6$, there exists a set of $3$ mutually orthogoval $\mathrm{AG}(2k, \mathbb{F}_{2^n})$. At $n = 1$ (which is coprime to $6$) and $k = 1$ (so $2k = 2$), there are no $3$ mutually orthogoval $\mathrm{AG}(2, \mathbb{F}_2)$ spaces because `AffineSpaceOn (GaloisField 2 1) 2 X` has cardinality $1$. Note also that `\cite[Corollary 3.16]{CIJSSS2022}` cited in line 240 applies for $n \ge 5$ coprime to $6$, whereas for $n = 1$ and $k \ge 2$ the conclusion holds via direct construction in $\mathrm{AG}(4, \mathbb{F}_2)$ and $\mathrm{AG}(6, \mathbb{F}_2)$ combined with Lemma 7.
- **Counterexamples**: `not_exists_three_isOrthogoval_ag_two_f2`, `not_exists_three_isOrthogoval_ag_two_galoisField_two_one`, and `not_exists_three_isOrthogoval_ag_two_zmod_two` in `Papers/arxiv-2403.12860/AffineFamilies.lean`.
- **Amended statements**: Requiring `¬ (n = 1 ∧ k = 1)` (equivalently `2 ≤ n ∨ 2 ≤ k` given `1 ≤ n`, `1 ≤ k`, `Nat.Coprime n 6`) yields the sharp theorems `exists_three_isMutuallyOrthogoval_ag_even_char_two_of_card` and `exists_three_isMutuallyOrthogoval_ag_even_char_two` in `Papers/arxiv-2403.12860/AffineFamilies.lean`.

### 3. Defining polynomial at line 402 in Lemma 19 ($\mathrm{PG}(3, \mathbb{F}_2)$ construction)

- **Compiled location**: `higher-dimensions.tex`, Section 3, Lemma 19 and proof at lines 398–405 (specifically line 402).
- **Note**: Line 402 states "with $z \in \mathbb{F}_{16}$ satisfying $z^5 + z + 1$ [implicitly $= 0$], any point $(x_1 : x_2 : x_3 : x_4) \in \mathrm{PG}(3, \mathbb{F}_2)$ can be identified with $\sum x_i z^i$, which itself can be represented by its logarithm to base $z$, giving a bijection $f$ from $\{0, \dots, 14\}$ with $f(i) = z^i$." Over $\mathbb{F}_2$, the polynomial $X^5 + X + 1$ factors as $(X^2 + X + 1)(X^3 + X^2 + 1)$ and is reducible; moreover, any root $z \in \mathbb{F}_{16}$ satisfies $z^3 = 1$, so $i \mapsto z^i$ is not injective on $\{0, \dots, 14\}$. Furthermore, using the degree-$4$ primitive polynomial $z^4 + z^3 + 1 = 0$ fails the stated permutation `(0,4,5,6,2,10,7)(1,11,8,12,14,9,13)` at the collinear triple `{10, 13, 14}`, whose image `{7, 1, 9}` is also collinear.
- **Counterexamples**: `X_pow_five_add_X_add_one_factor`, `not_irreducible_X_pow_five_add_X_add_one`, `pow_three_eq_one_of_pow_five_add_self_add_one_eq_zero`, `not_injective_zpow_of_pow_five_add_self_add_one_eq_zero`, `not_injective_mk_zpow_of_pow_five_add_self_add_one_eq_zero`, `not_isOrthomorphism_sigma15_of_rev_poly_of_root`, and `not_isOrthomorphism_sigma15_of_rev_poly` in `Papers/arxiv-2403.12860/ProjectiveOddExamples.lean`.
- **Formalized statement**: Using the unique primitive degree-$4$ irreducible polynomial $z^4 + z + 1 = 0$ validates the stated permutation `sigma15` and proves `exists_seven_isMutuallyOrthogoval_pg_three_f2_of_card` in `Papers/arxiv-2403.12860/ProjectiveOddExamples.lean`.

### 4. Boundary equality $d = |l|$ in Section 5.1 hyperplane-orthogovality

- **Compiled location**: `higher-dimensions.tex`, Section 5.1, line 471.
- **Note**: Line 471 states that if two spaces $S_1$ and $S_2$ of dimension $k \ge 2$ are hyperplane-orthogoval and $k$ is "not larger than the number of points on a line" ($k \le |l|$), then the spaces must be line-orthogoval (the proof argues by choosing $k - 2$ extra points on $l_1$ from a $3$-point intersection $l_1 \cap l_2$ to obtain $k + 1$ points determining a hyperplane, whereas any $3$ points of $l_1$ already span only a line, so extending by $k - 2$ points on $l_1$ adds no independent directions outside $l_1 \cap l_2$). At the equality boundary $k = |l|$, counterexamples occur in both the affine case ($\mathrm{AG}(3, \mathbb{F}_3)$, where $k = 3 = q$) and the projective case ($\mathrm{PG}(3, \mathbb{F}_2)$, where $k = 3 = q + 1$): the standard space is hyperplane-orthogoval to itself (and distinct hyperplane-orthogoval pairs exist) without being line-orthogoval.
- **Counterexamples**: `not_isHyperplaneOrthogoval_imp_isOrthogoval_affine_eq`, `exists_distinct_isHyperplaneOrthogoval_not_isOrthogoval_affine_eq`, `not_isHyperplaneOrthogoval_imp_isOrthogoval_projective_eq`, and `exists_distinct_isHyperplaneOrthogoval_not_isOrthogoval_projective_eq` in `Papers/arxiv-2403.12860/HyperplaneOrthogoval.lean`.
- **Amended statements**: Replacing $d \le |l|$ by strict inequality $d < |l|$ (`d < Nat.card K` for affine spaces and `d < Nat.card K + 1` for projective spaces, matching line 472) yields both line-orthogovality and askewness (`AffineSpaceOn.IsHyperplaneOrthogoval.isOrthogoval`, `ProjectiveSpaceOn.IsHyperplaneOrthogoval.isOrthogoval`, `AffineSpaceOn.IsHyperplaneOrthogoval.isAskew`, and `ProjectiveSpaceOn.IsHyperplaneOrthogoval.isAskew` in `Papers/arxiv-2403.12860/HyperplaneOrthogoval.lean`).

### 5. Boundary case `k = 1` in Theorem 21

- **Compiled location**: `higher-dimensions.tex`, Section 5.1, Theorem 21 (lines 482–484).
- **Note**: Theorem 21 states that if $k + 1$ is prime and $q$ is a prime power, then there is a pair of askew $\mathrm{PG}(k, \mathbb{F}_q)$. At $k = 1$ (where $k + 1 = 2$ is prime), every $\mathrm{PG}(1, \mathbb{F}_q)$ on a point set $X$ has a single line equal to $X$, so `ProjectiveSpaceOn K 1 X` is a subsingleton (`ProjectiveSpaceOn.instSubsingletonDimOne`) and no pair of distinct (askew or not) $\mathrm{PG}(1, \mathbb{F}_q)$ spaces exists.
- **Counterexamples**: `not_exists_pair_askew_pg_one` and `not_exists_finset_askew_pg_one` in `Papers/arxiv-2403.12860/AskewAndHalfDim.lean`.
- **Amended statements**: Adding `2 ≤ k` yields the sharp theorems `exists_pair_askew_pg_of_prime_add_one` and `exists_finset_askew_pg_of_prime_add_one` in `Papers/arxiv-2403.12860/AskewAndHalfDim.lean`.

### 6. Distinctness condition in Lemma 13(4)

- **Compiled location**: `higher-dimensions.tex`, Section 3, Lemma 13(4) (lines 290–291).
- **Note**: Lemma 13(4) states that if $f^i$ is an orthomorphism of $S$ for $1 \le i \le n$, then $\{f^i(S) \mid 0 \le i \le n\}$ is a set of $n + 1$ mutually orthogoval spaces. For the $n + 1$ spaces $f^i(S)$ to be pairwise distinct (and thus form a set of cardinality $n + 1$), $S$ must not be orthogoval to itself (`¬ S.IsOrthogoval S`). Over any finite field `K`, this holds unconditionally for `ProjectiveSpaceOn K d X` whenever `1 ≤ d` (`ProjectiveSpaceOn.not_isOrthogoval_self`), and for `AffineSpaceOn K d X` whenever `1 ≤ d` and `2 < Nat.card K` (`AffineSpaceOn.not_isOrthogoval_self`).
- **Formalized statements**: `AffineSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul`, `ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul`, and `ProjectiveSpaceOn.exists_finset_isMutuallyOrthogoval_pow_smul_of_one_le` in `Papers/arxiv-2403.12860/Orthogoval.lean`.

## Source & Attribution

- **Title**: *Mutually orthogoval projective and affine spaces*
- **Author(s)**: Mark Saaltink
- **Copyright**: Copyright © 2024 Mark Saaltink (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12860 (`arXiv:2403.12860v1`); arXiv math.CO (2024).
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes every compiled definition, construction, lemma, proposition, theorem, corollary, and counting bound from `higher-dimensions.tex` (`\end{document}` at line 559) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms and zero `sorry`s:

- **Affine and projective geometry carriers** (`Defs.lean`, `Orthogoval.lean`, `GeneralPosition.lean`, `FieldEquiv.lean`): extensional point-set and flat carriers `AffineSpaceOn K d X` and `ProjectiveSpaceOn K d X` on canonical affine subspaces and projective subspaces, `MulAction (Equiv.Perm X)`, caps, $k$-orthogovality, line-orthogovality, orthomorphisms, hyperplane-orthogovality, general linear position, arcs, askewness, half-dimension-orthogovality, and transport across finite-field ring equivalences.
- **Section 2 — Affine spaces** (`AffineConstructions.lean`, `AffineFamilies.lean`): linear perturbation root-avoidance lemma (Lemma 3), characteristic-$p$ $p$-orthogoval construction (Theorem 5) and $p = 2$ corollary (Corollary 6), additive dimension-lifting (Lemma 7), direct Lean proofs of the planar base cases cited from Colbourn–Ingalls–Jedwab–Saaltink–Smith–Stevens (`CIJSSS2022`), the $8$ mutually orthogoval $\mathrm{AG}(3, \mathbb{F}_3)$ spaces (Theorem 10), and infinite families over $\mathbb{F}_{2^n}$ (Corollary 8), $\mathbb{F}_4$, $\mathbb{F}_8$ (Corollary 9), and $\mathbb{F}_3$ (Corollary 11).
- **Section 3 — Projective spaces** (`ProjectivePhi.lean`, `KroneckerPoly.lean`, `KroneckerField.lean`, `ProjectiveSymmetry.lean`, `ProjectiveOrbit.lean`, `ProjectiveOddExamples.lean`, `ProjectiveSmallExamples.lean`, `ProjectiveFiveFive.lean`, `ProjectiveThreeSeven.lean`, `ProjectiveFourSeven*.lean`, `ProjectiveBigSets.lean`): Frobenius power maps $\Phi_i$ (Definition 14), even-dimensional pairs via $\Phi_{-1}$ (Theorem 15), factorial-coprime orthomorphisms (Theorem 16), arbitrarily large mutually orthogoval projective sets (Corollary 17), full verification of all seven rows of Theorem 18 (including the tabulated $\Phi_{w^i}$ orthomorphisms via Kronecker-packed field certificates and $S_3 \times \mathrm{Frob}$ orbit-closure), and the odd-dimensional examples in $\mathrm{PG}(3, \mathbb{F}_2)$ (Lemma 19) and $\mathrm{PG}(3, \mathbb{F}_3)$ (Lemma 20).
- **Section 4 — Upper bounds** (`Bounds.lean`): collinear-triple counting upper bounds for mutually orthogoval $\mathrm{AG}(d, \mathbb{F}_q)$ and $\mathrm{PG}(d, \mathbb{F}_q)$ spaces, the constant-weight Johnson $3$-packing bound, its affine application, and algebraic comparison between the Johnson and collinear-triple bounds.
- **Section 5 — Alternative generalizations** (`HyperplaneOrthogoval.lean`, `AskewAndHalfDim.lean`): hyperplane-orthogovality vs. line-orthogovality and projective arcs, sharp implications to askewness (Definition 2), pairs of askew $\mathrm{PG}(k, \mathbb{F}_q)$ when $k + 1$ is prime (Theorem 21), half-dimension-orthogovality implying line-orthogovality, and exhaustive proof of the nonexistence of half-dimension-orthogoval pairs of $\mathrm{AG}(4, \mathbb{F}_2)$.

Five small-parameter / statement discrepancies in `arXiv:2403.12860v1` (boundary cases `(p, n, k) = (2, 1, 2)`, `(n, k) = (1, 1)`, `d = |l|`, `k = 1`, and the defining polynomial $z^5 + z + 1$ at line 402) are documented in `## Formalization Notes`, each accompanied by a compiling counterexample and a sharp amended theorem. The open research problems listed in Section 6 (Conclusions) are open conjectures outside the paper's proved claims; the author's original external Cryptol/Z3 searches in Sections 2 and 5.2 are replaced by self-contained Lean kernel proofs.

## Module Map

- `Papers/arxiv-2403.12860.lean` — Umbrella export module importing all modules below.
- `Papers/arxiv-2403.12860/Defs.lean` — `AffineSpaceOn`, `ProjectiveSpaceOn`, flat pushforwards, permutation group action, cardinality formulas.
- `Papers/arxiv-2403.12860/Orthogoval.lean` — `IsCap`, `IsKOrthogoval`, `IsOrthogoval`, `IsMutuallyOrthogoval`, `IsOrthomorphism`, and Lemma 13.
- `Papers/arxiv-2403.12860/GeneralPosition.lean` — `IsHyperplaneOrthogoval`, `InGeneralLinearPosition`, `IsArc`, `IsAskew`, `IsHalfDimOrthogoval`.
- `Papers/arxiv-2403.12860/FieldEquiv.lean` — Ring-equivalence transport across finite fields of equal cardinality.
- `Papers/arxiv-2403.12860/AffineConstructions.lean` — Lemma 3, Theorem 5, Corollary 6, Lemma 7, and `(2, 1, 2)` counterexamples.
- `Papers/arxiv-2403.12860/AffineFamilies.lean` — Planar base cases from `CIJSSS2022`, Corollary 8 (plus `(1, 1)` counterexample), Corollary 9, $\mathrm{AG}(3, \mathbb{F}_3)$ octuple (Theorem 10), and Corollary 11.
- `Papers/arxiv-2403.12860/ProjectivePhi.lean` — Definition 14, Theorem 15, Theorem 16, and Corollary 17.
- `Papers/arxiv-2403.12860/Bounds.lean` — Section 4 collinear-triple and Johnson bounds.
- `Papers/arxiv-2403.12860/HyperplaneOrthogoval.lean` — Section 5.1 hyperplane-orthogoval/askew bridges and equality `d = |l|` counterexamples.
- `Papers/arxiv-2403.12860/AskewAndHalfDim.lean` — Theorem 21 (plus `k = 1` counterexamples) and Section 5.2 half-dimension-orthogoval results including $\mathrm{AG}(4, \mathbb{F}_2)$ nonexistence.
- `Papers/arxiv-2403.12860/KroneckerPoly.lean` — Structural-recursion Kronecker-packed arithmetic in $(\mathbb{Z}/p\mathbb{Z})[X]/(X^d - R)$.
- `Papers/arxiv-2403.12860/KroneckerField.lean` — Irreducibility and primitive-order certificates on `AdjoinRoot (kroneckerModPoly p base d R)`.
- `Papers/arxiv-2403.12860/ProjectiveSymmetry.lean` — Congruence, inversion, Frobenius, and cross-ratio $S_3$ reductions for `phiPerm`.
- `Papers/arxiv-2403.12860/ProjectiveOrbit.lean` — Binary-search-tree (`PackTree`) orbit-closure certificates and master theorem `exists_pg_and_orths_of_packed`.
- `Papers/arxiv-2403.12860/ProjectiveOddExamples.lean` — Odd-dimensional constructions in $\mathrm{PG}(3, \mathbb{F}_2)$ (Lemma 19) and $\mathrm{PG}(3, \mathbb{F}_3)$ (Lemma 20) and line 402 polynomial counterexamples.
- `Papers/arxiv-2403.12860/ProjectiveSmallExamples.lean` — Theorem 18 rows `(2, 5)`, `(2, 7)`, `(3, 5)`, and `(4, 5)`.
- `Papers/arxiv-2403.12860/ProjectiveFiveFive.lean` — Theorem 18 row `(5, 5)`.
- `Papers/arxiv-2403.12860/ProjectiveThreeSeven.lean` — Theorem 18 row `(3, 7)`.
- `Papers/arxiv-2403.12860/ProjectiveFourSevenTrees.lean`, `ProjectiveFourSevenCovLeft.lean`, `ProjectiveFourSevenCovRight.lean`, `ProjectiveFourSevenOrb{A,B,C,D}.lean`, `ProjectiveFourSeven.lean` — Theorem 18 row `(4, 7)`.
- `Papers/arxiv-2403.12860/ProjectiveBigSets.lean` — Unified Theorem 18 across all seven parameter pairs.

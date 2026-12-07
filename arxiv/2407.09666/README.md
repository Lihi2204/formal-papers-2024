# Two-Term Polynomial Identities (`arXiv:2407.09666`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of **Allan Berele, Peter Danchev, and Bridget Eileen Tenner**,
*"Two-Term Polynomial Identities"* (`arXiv:2407.09666`), proved entirely under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external
axiomatizations.

## Scope

Every definition, construction, lemma, proposition, theorem, and corollary from Sections 1–5 of
`main.tex` is formalized on canonical non-unital associative
algebras (`NonUnitalFreeAlgebra`, `NonUnitalAlgebra.SatisfiesPoly`, `TwoSidedIdeal`,
`MvPolynomial.IsSIdeal`, `ExteriorAlgebra`, and `Equiv.Perm`), all strictly inside
`namespace Papers.arxiv_2407_09666`.

Five mathematical discrepancies found in the source preprint are documented in
[Formalization Notes](#formalization-notes), each paired with a compiling counterexample in
[`Errata.lean`](Papers/arxiv_2407_09666/Errata.lean) and a sharp amended theorem in the corresponding section module.

## Module Map

| Module | Source Section | Main Formalized Results |
| --- | --- | --- |
| [`Papers/arxiv-2407.09666.lean`](Papers/arxiv_2407_09666/) | Umbrella | Re-exports all eight paper modules |
| [`Defs.lean`](Papers/arxiv_2407_09666/Defs.lean) | §§1–2.1 | `permPoly`, `qPermPoly`, `SatisfiesPermId`, `SatisfiesQPermId`, `permSubgroup` (`lem:transitive equality`, `cor:subgroup`), coset equivalence (`cor:2.3`), splitting operator `permStep`/`polyStep` (`lem:2.4`), `IsEventuallyCommutativeDeg`, `NonUnitalTIdeal`, `FreeQuotient` |
| [`Consequences.lean`](Papers/arxiv_2407_09666/Consequences.lean) | §§1, 2.1 | `consequences_multilinear_eq` & `consequences_permSubgroup_eq` (`thm:Consequences`, with subgroup closure), `latyshev_left_*` & `latyshev_right_*` (`thm:Latyshev`), commutator-ideal nilpotency (`idealPow_commutator_eq_bot_of_isEventuallyCommutativeDeg`, `mul_comm_of_isEventuallyCommutative_of_isSemiprimeRing`) |
| [`SpecialCases.lean`](Papers/arxiv_2407_09666/SpecialCases.lean) | §3 | `IsGeneralizedCommutative`, `alternatingGroup_le_permSubgroup_of_isGeneralizedCommutative` (`lem:general commutativity and even permutations`), `isEventuallyCommutativeDeg_of_alternatingGroup_le_of_odd` & `isEventuallyCommutativeDeg_succ_of_alternatingGroup_le` (`lem:if one odd`), `isEventuallyCommutativeDeg_of_isGeneralizedCommutative` (`thm:eventually commutative`), `isEventuallyCommutativeDeg_of_swap_zero_last` (`(1 n)`), `isEventuallyCommutativeDeg_of_finRotate` (`(1 2 ⋯ n)`) |
| [`BlockSubgroups.lean`](Papers/arxiv_2407_09666/BlockSubgroups.lean) | §2.2 (part 1) | `cor_4identities` (`cor:4identities`), `firstBlock_le_permSubgroup_add_two` & `lastBlock_le_permSubgroup_add_two` (`lem:2.10`), `blockGenSubgroup` (`S(n; a, b)`), `lem:2.13`, `blockGenSubgroup_succ_le_permSubgroup` (`lem:increasing n`, repaired) |
| [`EventualCommutativity.lean`](Papers/arxiv_2407_09666/EventualCommutativity.lean) | §2.2 (part 2) | `blockGenSubgroup_four_le_permSubgroup` (`lem:S44`), `main_eventual_commutativity` (`thm:main`, repaired at `n = 4, σ = (1 3)(2 4)`), `sharpness_twoDisjointSwaps` (sharpness of `2n - 3` at `(1 2)(n-1, n)`) |
| [`GeneralAndQNeOne.lean`](Papers/arxiv_2407_09666/GeneralAndQNeOne.lean) | §4 | `embedMiddle`, `middleCommDeg`, `sandwich_mem_nonUnitalTIdealSpan`, `general_sigma` (`thm:general sigma`, repaired), `q_latyshev_left_*`, `isEventuallyCommutativeDeg_of_satisfiesQPermId`, `q_general_sigma` (`q ≠ 1` general Lemma, repaired), `nilpotent_of_satisfiesQPermId` (`thm:nil`) |
| [`FiniteGeneration.lean`](Papers/arxiv_2407_09666/FiniteGeneration.lean) | §5 | `abelianizeHom`, `isSIdeal_abelianizedIdeal`, `cohen_sIdeal_fg` (`thm:Coh`, via `PaperLib/RingTheory/MvPolynomial/CohenSIdeal.lean`), `freeSIdealClosure_commutatorDeg_inter_varsBelow` (`lem:5.2`), `exists_finset_sub_deg_lt_of_commutatorDeg_subset` (`lem:5.3`), `mem_nonUnitalTIdealSpan_deg_lt_inter_varsBelow` (`lem:5.4`), `finite_generation_of_isEventuallyCommutative` (Specht property) |
| [`Errata.lean`](Papers/arxiv_2407_09666/Errata.lean) | Formalization Notes | Compiling genuine-carrier counterexamples for all five discrepancies recorded in `## Formalization Notes` |

Shared paper-independent prerequisite added in `PaperLib`:
- [`PaperLib/RingTheory/MvPolynomial/CohenSIdeal.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/RingTheory/MvPolynomial/CohenSIdeal.lean): Cohen's theorem that every `S`-ideal in `MvPolynomial ℕ R` over a commutative Noetherian ring `R` is finitely generated as an `S`-ideal, proved under standard Lean axioms via Higman's lemma and Dickson's lemma.

## Formalization Notes

This file records mathematical discrepancies observed in the compiled source
`main.tex` of Allan Berele, Peter Danchev, and Bridget Eileen
Tenner, *"Two-Term Polynomial Identities"* (`arXiv:2407.09666`), together with the corresponding
compiling counterexamples in [`Errata.lean`](Papers/arxiv_2407_09666/Errata.lean) and sharp amended statements proved in
the formalization under standard Lean axioms.

---

### 1. Theorem `thm:Consequences` (Section 2.1, `main.tex:240-242`)

- **Statement in source**: For a PI algebra $A$ whose $T_0$-ideal of identities is generated by
  $\{f_\sigma \mid \sigma \in H_n\}$, the paper states that *"all elements of $H_k$ are gotten
  from $H_n$ by repeated applications of the $T_i$ to $H_n$."*
- **Issue**: Applying the operators $T_i$ alone to $H_n$ produces a subset of $S_k$ that is not
  closed under composition in $S_k$. For the free commutative non-unital $\mathbb{Q}$-algebra
  $A = \mathbb{Q}\langle X \rangle / \langle x_1 x_2 - x_2 x_1 \rangle_{T_0}$ at $n = 2, k = 3$,
  the transposition $(1\,3) \in H_3 = S_3$ cannot be obtained as a single $T_i(\tau)$ for any
  $i \in \{0, 1, 2, 3\}$ and $\tau \in H_2 = S_2$.
- **Counterexample**: [`erratum_thm_consequences`](Papers/arxiv_2407_09666/Errata.lean) on
  `FreeQuotient commIdeal`.
- **Formalization**: $H_k$ is the **subgroup of $S_k$ generated by** all repeated applications of
  the $T_i$ to $H_n$ (`iteratedPermStepSubgroup` in
  [`consequences_permSubgroup_eq`](Papers/arxiv_2407_09666/Consequences.lean)).

---

### 2. Lemma `lem:increasing n` (Section 2.2, `main.tex:348-350`)

- **Statement in source**: *"If $S(k; a, b) \subseteq H_k$, then
  $S(n + 1; a + 1, b + 1) \subseteq H_{k + 1}$."*
- **Issue**: Besides the typographical index $n + 1$ in place of $k + 1$, the implication fails
  when $a = 1$ or $b = 1$: in `NonUnitalFreeAlgebra ℚ ℕ` at $k = 3, a = 1, b = 1$, the subgroup
  $S(3; 1, 1) = \{1\}$ is trivially contained in $H_3 = \{1\}$, whereas
  $(1\,2) \in S(4; 2, 2) \setminus H_4$.
- **Counterexample**: [`erratum_lem_increasing_n`](Papers/arxiv_2407_09666/Errata.lean) on
  `NonUnitalFreeAlgebra ℚ ℕ`.
- **Formalization**: Assuming $a \neq 1$ and $b \neq 1$ (and using $k + 1$ in place of $n + 1$),
  $S(k; a, b) \subseteq H_k \implies S(k + 1; a + 1, b + 1) \subseteq H_{k + 1}$
  ([`blockGenSubgroup_succ_le_permSubgroup`](Papers/arxiv_2407_09666/BlockSubgroups.lean)). Note that in the application
  within `thm:main`, $a = b \ge 4$, so the proof of `thm:main` for $n \ge 5$ is unaffected.

---

### 3. Theorem `thm:main` at $n = 4$, $\sigma = (1\,3)(2\,4)$ (Section 2.2, `main.tex:379-382`)

- **Statement in source**: *"If an algebra $A$ satisfies $f_\sigma$ for some $\sigma \in S_n$
  fixing neither $1$ nor $n$, then if $n \ge 5$, the algebra $A$ is eventually commutative of
  degree $2n - 3$, and if $n = 3$ or $n = 4$, then $A$ is eventually commutative of degree
  $n + 1$."*
- **Issue**: At $n = 4$, the permutation $\sigma = (1\,3)(2\,4)$ fixes neither $1$ nor $4$, yet
  the positive-degree ideal $E^+ = \bigoplus_{d \ge 1} \Lambda^d(\mathbb{Q}^5)$ of the exterior
  algebra $\Lambda(\mathbb{Q}^5)$ satisfies $x_1 x_2 x_3 x_4 = x_3 x_4 x_1 x_2$ (every product of
  two basis elements of $E^+$ is either central of degree $2$, or vanishes when multiplied by
  another product of degree $\ge 2$ because total degree exceeds $5$), fails eventual
  commutativity of degree $5 = n + 1$ (since $e_1 e_2 e_3 e_4 e_5 = - e_2 e_1 e_3 e_4 e_5 \neq 0$),
  and attains eventual commutativity at degree $6 = n + 2$.
- **Counterexample**: [`erratum_thm_main_four`](Papers/arxiv_2407_09666/Errata.lean) on `extPlus5`.
- **Formalization**: For $n = 4$, every $\sigma \in S_4$ fixing neither $1$ nor $4$ with
  $\sigma \neq (1\,3)(2\,4)$ forces eventual commutativity of degree $5 = n + 1$, whereas
  $\sigma = (1\,3)(2\,4)$ forces eventual commutativity of degree $6 = n + 2$
  ([`isEventuallyCommutativeDeg_of_not_fix_endpoints_four_of_ne`](Papers/arxiv_2407_09666/EventualCommutativity.lean),
  [`isEventuallyCommutativeDeg_of_not_fix_endpoints_four`](Papers/arxiv_2407_09666/EventualCommutativity.lean), and
  [`main_eventual_commutativity`](Papers/arxiv_2407_09666/EventualCommutativity.lean)).

---

### 4. Boundary-Case Lower Bounds on $k$ and $n$ (Sections 3 and 5)

- **Statements in source**:
  1. Lemma `lem:if one odd` (`main.tex:459-461`) states without requiring $k \ge 3$ that if
     $A_k \subseteq H_k$ and $H_k$ contains no odd permutation then $A$ is eventually commutative
     of degree $k + 1$; at $k = 2$, $A_2 = \{1\} \subseteq H_2$ holds for every algebra, including
     `NonUnitalFreeAlgebra ℚ ℕ`, which is not eventually commutative of degree $3$.
  2. Theorem `thm:eventually commutative` (`main.tex:479-481`) omits $n \ge 2$: at $n = 1$
     ($1 \equiv 1 \pmod 4$), the identity $x_1 = x_1$ is tautological, so
     `NonUnitalFreeAlgebra ℚ ℕ` is $1$-generalized commutative yet not eventually commutative of
     degree $3$.
  3. Lemmas `lem:5.2` and `lem:5.3` (`main.tex:633, 643`) omit $n \ge 2$: at $n = 1$,
     $C_1 = \{0\}$ while $C_{\ge 1} = C$ contains $[x_0, x_1] \neq 0$, so the $S$-ideal generated
     by $C_1 \cap F\langle x_1 \rangle$ is $\{0\} \neq C_{\ge 1}$, and for $I = C$ the commutator
     $[x_0, x_1] \in I$ is not congruent modulo the $T_0$-ideal generated by $C_1$ to any
     polynomial of degree $< 1$.
- **Counterexample**: [`erratum_boundary_cases`](Papers/arxiv_2407_09666/Errata.lean) on
  `NonUnitalFreeAlgebra ℚ ℕ` and `commutatorTIdeal ℚ`.
- **Formalization**: Require $k \ge 3$ in `lem:if one odd`
  ([`isEventuallyCommutativeDeg_succ_of_alternatingGroup_le`](Papers/arxiv_2407_09666/SpecialCases.lean)) and $n \ge 2$ in
  `thm:eventually commutative` ([`SpecialCases.lean`](Papers/arxiv_2407_09666/SpecialCases.lean)) and `lem:5.2`/`lem:5.3`
  ([`FiniteGeneration.lean`](Papers/arxiv_2407_09666/FiniteGeneration.lean)).

---

### 5. Degree Threshold in Theorem `thm:general sigma` and the $q \neq 1$ Counterpart (Section 4, `main.tex:541-543, 584-586`)

- **Statements in source**: For
  $x_\sigma = x_1 \cdots x_i x_{\sigma(i+1)} \cdots x_{\sigma(j)} x_{j+1} \cdots x_n$ with
  $\sigma(i + 1) \neq i + 1$ and $\sigma(j) \neq j$, both Theorem `thm:general sigma` ($q = 1$,
  `main.tex:541-543`) and its $q \neq 1$ Lemma counterpart (`main.tex:584-586`) state that $A$
  satisfies $f_\tau$ for every permutation $\tau \in S_k$ fixing the first $i$ and last $n - j$
  letters whenever $k \ge 2(j - i) + 1$.
- **Issue**: The threshold $2(j - i) + 1$ accounts only for the middle block of length
  $m = j - i$ and omits the $i$ fixed prefix letters and $r = n - j$ fixed suffix letters. When
  $i = 3, j = 6, n = 10$ (so $m = 3, r = 4$) and $\sigma$ acts as a $3$-cycle on $\{4, 5, 6\}$,
  the quotient `FreeQuotient degGe10Ideal` of `NonUnitalFreeAlgebra ℚ ℕ` by all words of length
  $\ge 10$ satisfies both $f_\sigma$ ($q = 1$) and $x_1 \cdots x_{10} = 2 x_\sigma$ ($q = 2$),
  yet at $k = 9 \ge 2(j - i) + 1 = 7$ it fails $f_{(4\,5)}$, even though $(4\,5) \in S_9$ fixes
  the first $3$ and last $4$ letters.
- **Counterexample**: [`erratum_general_sigma_degree_bound`](Papers/arxiv_2407_09666/Errata.lean) on
  `FreeQuotient degGe10Ideal`.
- **Formalization**: The total degree threshold includes the fixed prefix and suffix blocks:
  $k \ge i + \mathrm{middleCommDeg}(m, \sigma_{\mathrm{mid}}) + (n - j)$ for $q = 1$
  ([`general_sigma_embedMiddle`](Papers/arxiv_2407_09666/GeneralAndQNeOne.lean) and
  [`general_sigma`](Papers/arxiv_2407_09666/GeneralAndQNeOne.lean), where
  $\mathrm{middleCommDeg}(m, \sigma_{\mathrm{mid}}) \le \max(2m - 3, 6) \le 2m + 1$)
  and $k \ge i + (2(j - i) + 1) + (n - j)$ for $q \neq 1$
  ([`q_general_sigma_embedMiddle`](Papers/arxiv_2407_09666/GeneralAndQNeOne.lean) and
  [`q_general_sigma`](Papers/arxiv_2407_09666/GeneralAndQNeOne.lean)). Note that the proof of Theorem `thm:nil`
  (`nilpotent_of_satisfiesQPermId`) applies the result at a sufficiently large degree $k$ and is
  unaffected.

## Source & Attribution

- **Title**: *Two-Term Polynomial Identities*
- **Author(s)**: Allan Berele, Peter Danchev, Bridget Eileen Tenner
- **Copyright**: Copyright © 2024 Allan Berele, Peter Danchev, Bridget Eileen Tenner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.09666 (`arXiv:2407.09666v3`); arXiv math.RA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

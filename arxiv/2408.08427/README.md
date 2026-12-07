# Almost Abelian Numbers (`arXiv:2408.08427`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of Iulia Cătălina Pleşca and Marius Tărnăuceanu's paper *Almost abelian numbers*, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2408_08427`.

## Source & Attribution

- **Title**: *Almost abelian numbers*
- **Author(s)**: Iulia Cătălina Pleşca, Marius Tărnăuceanu
- **Copyright**: Copyright © 2024 Iulia Cătălina Pleşca, Marius Tărnăuceanu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.08427 (`arXiv:2408.08427`); arXiv math.GR (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers every formalizable definition, proposition, theorem, corollary, example, and remark in the compiled source (`arXiv:2408.08427v1`, submitted 2024-08-15; `paper_Bull._Aust..tex`, ending at `\end{document}`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

Three printed statements in the preprint require hypothesis or case adjustments for mathematical validity (detailed with compiling counterexamples in [Formalization Notes](#formalization-notes)):
1. The surveyed two-group order and almost-cyclic characterization in Section 1 (Theorem 1.7 and Corollary 1.8; `paper_Bull._Aust..tex`, lines 121–141) is repaired to `Sit1Factorization n ∨ AbelianOneSquareFactorization n`, with counterexamples at $n = 4, 45, 147$.
2. Equation (2.1) in Theorem 2.1 (`paper_Bull._Aust..tex`, lines 146–156) is repaired to include $p_i \nmid p_j - 1$ (derived inside the paper's proof), with counterexample at $n = 18$.
3. Theorem 2.5 (`paper_Bull._Aust..tex`, lines 282–300) is proved unconditionally in the `⇐` direction (`IsAlmostAbelianNumber n → IsAlmostNilpotentNumber n`) and as an equivalence under `n.Cubefree` (with repaired (2.1)), accompanied by the non-cube-free counterexample $n = 405$ (and $n = 18$ for literal (2.1)).

The formalization uses canonical finite-group, number-theoretic, and representation-theoretic objects directly—`Group`, `Subgroup`, `Sylow`, `SemidirectProduct`, `MulAut`, `GaloisField`, `ZMod`, `DihedralGroup`, `QuaternionGroup`, `Nat.Cubefree`, `Squarefree`, `Nat.totient`, `Group.IsNilpotent`, `IsMulCommutative`, `IsCyclic`, `TauCeti.HeisenbergGroup`, `TauCeti.affineAction`, `SplitMetacyclicGroup`, `ModularMaximalCyclicGroup`, `Group.IsSchmidtGroup`, `frattini`, and `Group.IsPClosed`—reproducing the full structural proof via Burnside normal $p$-complements, Frattini quotients, and automorphism-group bounds.

## Module & Section Mapping

| Module | Paper Section / Content | Key Declarations |
| :--- | :--- | :--- |
| [`Papers/arxiv_2408_08427.lean`](Papers/arxiv_2408_08427/) | Top-level export module | Re-exports all seven submodules |
| [`Defs.lean`](Papers/arxiv_2408_08427/Defs.lean) | §1 (Defs 1.1, 1.2, 1.6), §§1–2 scenarios | `IsPNumber`, `IsNilpotentNumber`, `IsAbelianNumber`, `IsCyclicNumber`, `HasNilpotentFactorization`, `IsAlmostPNumber`, `IsAlmostNilpotentNumber`, `IsAlmostAbelianNumber`, `IsAlmostCyclicNumber`, `HasTwoGroupsOfOrder`, `Sit1Factorization`, `Sit2Factorization`, `Sit2PrimeLiteralFactorization`, `Sit2PrimeFactorization`, `AbelianOneSquareFactorization`, `hasTwoGroupsOfOrder_iff_isAlmostCyclicNumber` |
| [`SemidirectConstructions.lean`](Papers/arxiv_2408_08427/SemidirectConstructions.lean) | §§1–2 necessity constructions & center/order invariants | `FieldPowSemidirect`, `FieldPrimeSemidirect`, `CyclicSqSemidirect`, `eq_of_fieldPrimeSemidirect_prod_mulEquiv`, `not_nonempty_fieldPrimeSemidirect_two_mulEquiv_cyclicSqSemidirect`, `exists_two_nonisomorphic_nonabelian_of_not_cubefree` |
| [`AutomorphismSplitting.lean`](Papers/arxiv_2408_08427/AutomorphismSplitting.lean) | §§1–2 sufficiency & Burnside/automorphism splittings | `isNilpotent_of_hasNilpotentFactorization`, `isMulCommutative_of_cubefree_of_hasNilpotentFactorization`, `isCyclic_of_isMulCommutative_of_squarefree`, `nonempty_mulEquiv_of_comm_prime_sq_mul_squarefree`, `burnside_minFac_semidirect`, `semidirectProduct_coprime_prod_of_not_dvd_right`, `not_dvd_card_mulAut_semidirect`, `nonempty_mulEquiv_semidirect_prime_prime`, `nonempty_mulEquiv_semidirect_prime_sq_prime` |
| [`NilpotentNumbers.lean`](Papers/arxiv_2408_08427/NilpotentNumbers.lean) | §1 (Props 1.3–1.4, Ex 1.5): $\mathcal{P}$-numbers & Szele's criterion | `isNilpotentNumber_iff_hasNilpotentFactorization`, `isAbelianNumber_iff_cubefree_and_hasNilpotentFactorization`, `isCyclicNumber_iff_squarefree_and_hasNilpotentFactorization`, `isCyclicNumber_iff_coprime_totient`, `isCyclicNumber_iff_gcd_totient_eq_one`, `isCyclicNumber_of_prime` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2408_08427/ErrataWitnesses.lean) | Concrete counterexamples for $n \in \{4, 45, 147, 18, 405\}$ | `hasTwoGroupsOfOrder_four`, `exists_hasTwoGroupsOfOrder_not_sit1_or_sit2`, `exists_sit2Factorization_not_isAlmostCyclicNumber`, `exists_sit2PrimeLiteralFactorization_not_isAlmostAbelianNumber`, `not_isAlmostNilpotentNumber_eighteen`, `isAlmostNilpotentNumber_fourHundredFive`, `exists_isAlmostNilpotentNumber_not_isAlmostAbelianNumber` |
| [`AlmostAbelian.lean`](Papers/arxiv_2408_08427/AlmostAbelian.lean) | §2 (Thm 2.1, Cors 2.2–2.3): almost abelian numbers | `isAlmostAbelianNumber_iff_sit1_or_sit2Prime`, `isAlmostAbelianNumber_iff_of_two_mem_primeFactors`, `isAlmostAbelianNumber_iff_of_minFac_eq_two`, `isAlmostAbelianNumber_iff_of_squarefree`, `isAlmostAbelianNumber_six`, `isAlmostAbelianNumber_seventyFive`, `isAlmostAbelianNumber_oneHundredFive` |
| [`AlmostNilpotent.lean`](Papers/arxiv_2408_08427/AlmostNilpotent.lean) | §1 (Thm 1.7, Cor 1.8) & §2 (Rem 2.4, Thm 2.5) | `isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare`, `hasTwoGroupsOfOrder_iff_sit1_or_abelianOneSquare`, `isAbelianNumber_or_isAlmostAbelianNumber_of_isAlmostCyclicNumber`, `remark_seventyFive_almostAbelian_not_almostCyclic_or_cyclic`, `isAlmostNilpotentNumber_of_isAlmostAbelianNumber`, `isAlmostNilpotentNumber_iff_isAlmostAbelianNumber_of_cubefree`, `isAlmostNilpotentNumber_iff_sit1_or_sit2Prime_of_cubefree` |

## Formalization Notes

Three statement discrepancies in the compiled source (`arXiv:2408.08427v1`) are documented below with compiling counterexamples and repaired theorems.

All citations below refer to the compiled source `paper_Bull._Aust..tex` (`arXiv:2408.08427v1`, submitted 2024-08-15). All counterexamples and repaired theorems are verified in Lean 4 under standard Lean axioms.

### 1. Surveyed Two-Group Order Theorem and Almost-Cyclic Corollary (Theorem 1.7 and Corollary 1.8, Section 1, lines 121–141)

- **Compiled statement (`paper_Bull._Aust..tex`, Theorem 1.7 and Corollary 1.8, lines 121–141, citing Binjedaen [1])**: Theorem 1.7 (lines 121–137) states that there are exactly two groups of order $n = p_1^{n_1} \cdots p_k^{n_k}$ ($p_1 < \dots < p_k$) up to isomorphism if and only if $k \ge 2$ and either (1.1) or (1.2) holds, where (1.2) requires a unique squared prime factor $p_j$ and a unique $i \neq j$ with $p_i \mid p_j - 1$, $p_i \nmid p_j + 1$, and $p_\alpha \nmid p_\beta - 1$ for all $(\alpha, \beta) \neq (i, j)$. Corollary 1.8 (lines 139–141) states that $n$ is almost cyclic if $k \ge 2$ and either (1.1) or (1.2) holds.
- **Discrepancy**:
  1. The necessity direction omits abelian orders having nilpotent factorization and a unique squared prime factor (`AbelianOneSquareFactorization`), which admit exactly two isomorphism classes of groups ($C_n$ and $C_{p_j} \times C_{p_j} \times C_{n / p_j^2}$):
     - At $n = 4 = 2^2$ ($k = 1 < 2$), there are two groups up to isomorphism ($C_4$ and $C_2 \times C_2$), whereas neither (1.1) nor (1.2) holds.
     - At $n = 45 = 3^2 \cdot 5$ ($k = 2 \ge 2$), there are two groups up to isomorphism ($C_{45}$ and $C_3 \times C_3 \times C_5$), whereas neither (1.1) nor (1.2) holds.
  2. The sufficiency direction (including Corollary 1.8) fails under (1.2): when $p_i \mid p_j - 1$, there exist both non-cyclic abelian groups (such as $(C_{p_j})^2 \times C_{n / p_j^2}$) and non-abelian groups (such as $(C_{p_j})^2 \rtimes C_{p_i}$ and $C_{p_j^2} \rtimes C_{p_i}$) of order $n$, giving more than one non-cyclic isomorphism class. At $n = 147 = 3 \cdot 7^2$ ($k = 2 \ge 2$, $j = 7$, $i = 3$), $3 \mid 7 - 1$ and $3 \nmid 7 + 1$ so (1.2) holds, yet $(C_7)^2 \times C_3$ and $(C_7)^2 \rtimes C_3$ are non-isomorphic non-cyclic groups of order $147$.
- **Compiling counterexamples (`ErrataWitnesses.lean`)**:
  - `hasTwoGroupsOfOrder_four`, `isAlmostCyclicNumber_four`, `not_sit1Factorization_four`, `not_sit2Factorization_four`, `card_primeFactors_four` ($n = 4$).
  - `hasTwoGroupsOfOrder_fortyFive`, `isAlmostCyclicNumber_fortyFive`, `not_sit1Factorization_fortyFive`, `not_sit2Factorization_fortyFive`, `exists_hasTwoGroupsOfOrder_not_sit1_or_sit2` ($n = 45$).
  - `sit2Factorization_oneHundredFortySeven`, `not_isAlmostCyclicNumber_oneHundredFortySeven`, `not_hasTwoGroupsOfOrder_oneHundredFortySeven`, `exists_sit2Factorization_not_isAlmostCyclicNumber` ($n = 147$).
- **Repaired formalization (`AlmostNilpotent.lean`)**: `isAlmostCyclicNumber_iff_sit1_or_abelianOneSquare` and `hasTwoGroupsOfOrder_iff_sit1_or_abelianOneSquare` establish the equivalence `Sit1Factorization n ∨ AbelianOneSquareFactorization n`.

### 2. Omitted Non-Divisibility Condition $p_i \nmid p_j - 1$ in (2.1) (Theorem 2.1, Section 2, lines 146–156)

- **Compiled statement (`paper_Bull._Aust..tex`, Theorem 2.1 and (2.1), lines 146–156)**: Theorem 2.1 states that $n$ is almost abelian if and only if either (1.1) or (2.1) holds, where printed (2.1) specifies $n_j = 2$, $n_l = 1$ for $l \neq j$, a unique $i \neq j$ with $p_i \mid p_j + 1$, and $p_\alpha \nmid p_\beta - 1$ for $(\alpha, \beta) \neq (i, j)$, without requiring $p_i \nmid p_j - 1$.
- **Discrepancy**: In the proof of Theorem 2.1 (line 197, and used at lines 242 and 263), the authors explicitly derive and apply $p_i \nmid p_j - 1$ to exclude $C_{p_j^2} \rtimes C_{p_i}$. Without $p_i \nmid p_j - 1$ in (2.1), $n = 18 = 2 \cdot 3^2$ ($j = 3$, $i = 2$) satisfies the printed condition (`Sit2PrimeLiteralFactorization 18`), since $2 \mid 3 + 1$ and no other pair $(\alpha, \beta) \neq (2, 3)$ satisfies $\alpha \mid \beta - 1$. However, $2 \mid 3 - 1$ yields two non-isomorphic non-abelian (and non-nilpotent) groups $(C_3)^2 \rtimes C_2$ and $C_9 \rtimes C_2$ of order $18$, so $18$ is neither almost abelian nor almost nilpotent.
- **Compiling counterexamples (`ErrataWitnesses.lean`)**:
  - `sit2PrimeLiteralFactorization_eighteen`, `not_sit2PrimeFactorization_eighteen`, `not_isAlmostAbelianNumber_eighteen`, `not_isAlmostNilpotentNumber_eighteen`, `exists_sit2PrimeLiteralFactorization_not_isAlmostAbelianNumber`.
- **Repaired formalization (`Defs.lean`, `AlmostAbelian.lean`)**: `Sit2PrimeFactorization` includes `¬ (i ∣ j - 1)` alongside the literal printed condition `Sit2PrimeLiteralFactorization`, and `isAlmostAbelianNumber_iff_sit1_or_sit2Prime` proves `IsAlmostAbelianNumber.{u} n ↔ Sit1Factorization n ∨ Sit2PrimeFactorization n`.

### 3. Omitted Cube-Free Hypothesis in the Almost-Nilpotent Characterization (Theorem 2.5, Section 2, lines 282–300)

- **Compiled statement (`paper_Bull._Aust..tex`, Theorem 2.5, lines 282–300)**: Theorem 2.5 states unconditionally that $n = p_1^{n_1} \cdots p_k^{n_k}$ is almost nilpotent if and only if $n$ is almost abelian, i.e. $k \ge 2$ and $n$ satisfies (1.1) or (2.1).
- **Discrepancy**: While every almost abelian number is almost nilpotent, the converse does not hold without assuming that $n$ is cube-free (and also fails for the printed (2.1) equivalence at $n = 18$ noted above). In the proof at lines 287 and 294, the argument assumes that $p_i \mid p_j^{n_j} - 1$ implies the existence of a non-nilpotent semidirect product of smaller rank $(C_{p_j})^{d_j} \rtimes C_{p_i}$ with $1 \le d_j < n_j$. When $p_i$ does not divide $p_j^r - 1$ for $1 \le r < n_j$, this fails: at $n = 405 = 3^4 \cdot 5$, we have $5 \mid 3^4 - 1$ while $5 \nmid 3^r - 1$ for $1 \le r \le 3$. Every non-nilpotent group of order $405$ has a normal Sylow $3$-subgroup of rank $4$ (since $|\mathrm{GL}_r(\mathbb{F}_3)|$ is coprime to $5$ for $r \le 3$) and is isomorphic to $(C_3)^4 \rtimes C_5$, so $405$ is almost nilpotent (`IsAlmostNilpotentNumber 405`). However, $405$ is not cube-free and admits multiple non-isomorphic nilpotent non-abelian groups (such as $\mathrm{Heisenberg}(\mathbb{F}_3) \times C_3 \times C_5$ and $M_{27} \times C_3 \times C_5$), so $405$ is not almost abelian.
- **Compiling counterexamples (`ErrataWitnesses.lean`)**:
  - `not_cubefree_fourHundredFive`, `not_isAlmostAbelianNumber_fourHundredFive`, `isAlmostNilpotentNumber_fourHundredFive`, `exists_isAlmostNilpotentNumber_not_isAlmostAbelianNumber` ($n = 405$).
  - `not_isAlmostNilpotentNumber_eighteen` ($n = 18$, for printed (2.1)).
- **Repaired formalization (`AlmostNilpotent.lean`)**: `isAlmostNilpotentNumber_of_isAlmostAbelianNumber` establishes the unconditional implication `IsAlmostAbelianNumber.{u} n → IsAlmostNilpotentNumber.{u} n`, while `isAlmostNilpotentNumber_iff_isAlmostAbelianNumber_of_cubefree` and `isAlmostNilpotentNumber_iff_sit1_or_sit2Prime_of_cubefree` establish the equivalences under `(hcf : n.Cubefree)`.

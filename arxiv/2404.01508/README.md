# A Complete Congruence System for the Erdős–Straus Conjecture (`arXiv:2404.01508`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 (`v4.36.0`) of Miguel Ángel López, *A Complete Congruence System for
the Erdős–Straus Conjecture* (`arXiv:2404.01508`, `math.NT`, 2024).

## Formalization Notes

The notes below record mathematical discrepancies between statements or remarks in the compiled
preprint `main.tex` (`arXiv:2404.01508`) and the exact
formalized statements verified in Lean 4.

### 1. Theorem 6 and Corollary 2: Individual vs. Product Divisibility (`main.tex`, lines 152–165)

- **Source location**: `main.tex`, Theorem 6 (lines 152–155) and Corollary 2 (lines 163–165).
- **Note**: Theorem 6 asks for "two positive divisors $a, b$ of $k + 1 + t$ such that
  $a + b = 3 + 4t$," and Corollary 2 asserts that the equivalence continues to hold when
  $n = 4k + 1$ is composite because primality of $p$ is unused in the proof. However, the proof
  itself (line 158 and line 160) uses the strictly stronger product-divisibility condition
  $a b \mid k + 1 + t$. When $4k + 1$ is prime, $a \mid k + 1 + t$, $b \mid k + 1 + t$, and
  $a + b = 3 + 4t$ force $\gcd(a, b) = 1$, so $a b \mid k + 1 + t$ follows automatically; when
  $4k + 1$ is composite, individual divisibility does not imply $a b \mid k + 1 + t$ or existence
  of a Type B solution.
- **Counterexample and formalization**:
  - At $k = 6$ ($4 \cdot 6 + 1 = 25 = 5^2$) with $t = 3$, $a = 5$, $b = 10$, we have
    $a \mid 6 + 1 + 3 = 10$, $b \mid 10$, and $a + b = 15 = 3 + 4 \cdot 3$, while $25 = 5^2$ has no
    Type B solution (`Papers.arxiv_2404_01508.cor2_composite_counterexample` in
    [`TypeB.lean`](Papers/arxiv_2404_01508/TypeB.lean)).
  - Replacing $a \mid k + 1 + t \land b \mid k + 1 + t$ by $a b \mid k + 1 + t$ makes the
    equivalence valid for all $k \in \mathbb{N}$, prime or composite
    (`Papers.arxiv_2404_01508.hasTypeB_four_mul_add_one_iff`), while under `(4 * k + 1).Prime`
    the individual-divisibility statement holds (`coprime_of_dvd_add_of_four_mul_add_one_prime`,
    `hasTypeB_four_mul_add_one_iff_of_prime`).

### 2. Proposition 4: Individual Divisibility and Inherited Hypotheses (`main.tex`, lines 268–274)

- **Source location**: `main.tex`, Proposition 4 (lines 268–274).
- **Note**:
  1. Mirroring Theorem 6, Proposition 4 assumes only individual divisibility $a \mid k + 1 + t$ and
     $b \mid k + 1 + t$ with $a + b = 3 + 4t$, whereas its proof invokes
     $\max\{a + b \mid a b \mid n\} = n + 1$, which requires $a b \mid k + 1 + t$.
  2. Proposition 4 begins "Under the conditions of Proposition 3," where Proposition 3 only assumes
     $p$ is an odd prime and does not introduce $k$; implicitly $p = 4k + 1$ is prime with
     $k \ge 1$ (since $4 \cdot 0 + 1 = 1$ is not prime and $\lfloor (0 - 1)/3 \rfloor = -1 < 0$,
     and odd primes $p \equiv 3 \pmod{4}$ such as $p = 3$ are not of the form $4k + 1$).
- **Counterexample and formalization**:
  - `Papers.arxiv_2404_01508.prop4_counterexamples` in [`Bounds.lean`](Papers/arxiv_2404_01508/Bounds.lean) verifies
    that for the odd composite $4 \cdot 6 + 1 = 25$, $(t, a, b) = (3, 5, 10)$ satisfies $5 \mid 10$,
    $10 \mid 10$, and $5 + 10 = 3 + 4 \cdot 3$ yet violates $t \le \lfloor (6 - 1)/3 \rfloor = 1$,
    and also verifies the $k = 0$ and $p = 3$ boundary conditions.
  - Both `prop4_typeB_t_bound_of_mul_dvd` (assuming $a b \mid k + 1 + t$ and $k > 0$) and
    `prop4_typeB_t_bound_of_prime` (assuming `(4 * k + 1).Prime`) hold unconditionally.

### 3. Appendix I, Corollary 3: Primality of $4u - 1$ (`main.tex`, lines 325–327)

- **Source location**: `main.tex`, Appendix I, Corollary 3 (lines 325–327).
- **Note**: Corollary 3 states that if $n = 4k + 1$ is a non-square in $\mathbb{Z}_{4u - 1}$,
  then $-n \equiv x^2 \pmod{4u - 1}$ has two roots $x_0$ and $4u - 1 - x_0$ of opposite parity,
  and when $n$ has a Type C solution the even half divides $u$. Without requiring $4u - 1$ to be
  prime, a non-square modulo $4u - 1$ need not yield any square roots of $-n$, and when a Type C
  solution exists $-n \equiv x^2 \pmod{4u - 1}$ can have more than two roots whose even halves fail
  to divide $u$.
- **Counterexample and formalization**:
  - At $u = 4$ ($4u - 1 = 15$, composite):
    1. Prime $n = 13 = 4 \cdot 3 + 1$ is coprime to $15$ and a non-square in `ZMod 15`, yet $-13$
       has zero square roots in `ZMod 15` (`Papers.arxiv_2404_01508.cor3_counterexample_no_roots`
       in [`TypeC.lean`](Papers/arxiv_2404_01508/TypeC.lean)).
    2. Prime $n = 29 = 4 \cdot 7 + 1$ admits the Type C triple $(2, 4, 2)$ (with $u = 2 \cdot 2 = 4$),
       yet $x^2 \equiv -29 \pmod{15}$ has four roots $\{1, 4, 11, 14\}$ and the even root $x_0 = 14$
       satisfies $14 / 2 = 7 \nmid 4$ (`Papers.arxiv_2404_01508.cor3_counterexample_four_roots`
       in [`TypeC.lean`](Papers/arxiv_2404_01508/TypeC.lean)).
  - Adding `(4 * u - 1).Prime` makes all conclusions of Corollary 3 true (`cor3_necessary_of_hasTypeC`,
    `cor3_prime_modulus`, `cor3_prime_modulus_dvd`).

### 4. Appendix II, Corollary 4: Primality of $4k + 1$ (`main.tex`, lines 356–361)

- **Source location**: `main.tex`, Appendix II, Corollary 4 (lines 356–361).
- **Note**: Corollary 4 asserts that existence of $d > 0$ such that $(4d - 1)/(k + d)$ is
  Egyptian of order $2$ is equivalent to $4k + 1$ having a Type II solution, omitting the
  hypothesis that $4k + 1$ is prime.
- **Counterexample and formalization**:
  - `Papers.arxiv_2404_01508.corollary_4_counterexamples` in
    [`OrderTwoReduction.lean`](Papers/arxiv_2404_01508/OrderTwoReduction.lean) certifies composite squares
    $9 = 4 \cdot 2 + 1 = 3^2$ (with $d = 1$, $3/3 = 1/2 + 1/2$) and $25 = 4 \cdot 6 + 1 = 5^2$
    (with $d = 4$, $15/10 = 1/1 + 1/2$), both admitting order-two reductions (producing the
    solutions $(3, 18, 18)$ and $(10, 25, 50)$) while lacking Type II solutions by the
    Schinzel–Yamamoto square obstruction.
  - Without primality, the order-two reduction is equivalent to existence of a solution of the form
    $(x, (4k + 1) y_1, (4k + 1) z_1)$ (`exists_isEgyptianTwo_iff_sol`); adding `(4 * k + 1).Prime`
    yields the exact equivalence with `Nat.HasErdosStrausTypeII (4 * k + 1)`
    (`exists_isEgyptianTwo_iff_hasTypeII_of_prime`).

### 5. Additional Formalization Notes (`83449`, Theorem 8(iii), and Proposition 1 Proof)

- **Multiplicity of Type A/II solutions for $p = 83449$ (`main.tex`, line 182)**: The prose states
  that $83449$ has "only two Type A solutions that are at the same time of Type II." In fact,
  $83449$ admits four distinct Type A triples `(321, 65, 500694)`, `(13, 1605, 12183554)`,
  `(53, 394, 417245)`, and `(17, 1229, 834490)`, yielding four pairwise distinct sorted Type II
  solutions (`Papers.arxiv_2404_01508.example_83449`, `example_83449_four_typeII` in
  [`Polynomials.lean`](Papers/arxiv_2404_01508/Polynomials.lean)).
- **Theorem 8(iii) statement and proof (`main.tex`, lines 207, 217)**: Line 207 writes
  $p = R(x, y, t)$ omitting the fourth variable $z$, and line 217 prints $(4abcd - 1)d = an + b$
  (a typographical slip for $(4abc - 1)d = an + b$ in Mordell's equation $4abcd = a + b + cn$,
  which corresponds to $a = x$, $b = u$, $c = z$, $d = y$). Moreover, the proof's remark on line 188
  that Type II requires $\gcd(abd, n) = 1$ holds automatically for primes (`t8_polyR_iff`), while for
  composite $n$ the image of $R$ can fail to yield Type II solutions: `21 = polyR 1 3 0 1` yet
  `¬ Nat.HasErdosStrausTypeII 21` (`polyR_twenty_one_not_hasErdosStrausTypeII` in
  [`Polynomials.lean`](Papers/arxiv_2404_01508/Polynomials.lean)).
- **Proposition 1 proof typo (`main.tex`, line 241)**: Line 241 writes $t > 0$ when recalling
  Theorem 1, although Theorem 1 allows $t \ge 0$ and the same proof later sets
  $t = 0$. The statement of Proposition 1 holds as written (`prop1_typeA_d_bound`).

## Source & Attribution

- **Title**: *A Complete Congruence System for the Erdos-Straus Conjecture*
- **Author(s)**: Miguel Angel Lopez
- **Copyright**: Copyright © 2024 Miguel Angel Lopez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.01508 (`arXiv:2404.01508v3`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All definitions, theorems, propositions, corollaries, remarks, explicit numerical witnesses, and
conjecture-reduction implications in `main.tex` are formalized in
`namespace Papers.arxiv_2404_01508` and proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

Because Conjectures 1 and 2 (`PaperConjectureOne` and `PaperConjectureTwo`, as well as
`Nat.ErdosStrausConjecture`) are open conjectures, they are defined as explicit `Prop` predicates
and the implications from `PaperConjectureOne` / `PaperConjectureTwo` to
`Nat.ErdosStrausConjecture` are proved unconditionally under standard Lean axioms. All finite
verification claims reported in prose (such as verifying Conjecture 1 on the first $10{,}000$
primes up to $104{,}729$ and reporting no primes besides $193$ and $2521$ below $9000$ without
Type A solutions) are treated as finite experimental observations rather than symbolic theorems;
the specific witnesses cited in the paper ($2$, $3$, $5$, $6$, $9$, $13$, $15$, $17$, $21$, $25$,
$29$, $193$, $2521$, $23929$, $66529$, and $83449$) are verified in Lean. Note also that the
introductory $n \equiv 2 \pmod{3}$ modular identity and Mordell's $\bmod\, 840$ covering theorem are
proved upstream in `PaperLib.NumberTheory.EgyptianFraction.Basic` (`hasThreeTermEgyptianRep_four_of_mod_840`),
while the Mordell/Jacobi non-squareness obstruction for $4 d n - 1$ is proved in
`PaperLib.NumberTheory.ErdosStraus.JacobiObstruction`. Statement discrepancies discovered in
the preprint are documented with compiling counterexamples and adjusted formulations in
`## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2404_01508.lean`](Papers/arxiv_2404_01508/) — Top-level umbrella module
  re-exporting all seven formalization modules.
- [`Papers/arxiv_2404_01508/Defs.lean`](Papers/arxiv_2404_01508/Defs.lean) — Type A/B/C solution predicates (`IsTypeATriple`,
  `HasTypeA`, `IsTypeBTriple`, `HasTypeB`, `IsTypeCTriple`, `HasTypeC`), positive-multiple scaling
  and Type II obstruction, `PaperConjectureOne`, `PaperConjectureTwo`, polynomial families
  (`polyP`, `polyQ`, `polyR`, `polyS`), and modulo-$24$ odd square congruences (Theorem 3).
- [`Papers/arxiv_2404_01508/TypeA.lean`](Papers/arxiv_2404_01508/TypeA.lean) — Prime Type II classification (Theorem 2);
  divisibility and modular characterization $p \equiv -4d \pmod{4dn - 1}$ (Theorem 7);
  $4k + 1$ divisor-congruence equivalence (Theorem 1); prime-candidate reduction modulo $3$;
  Type A coverage for primes $p \not\equiv 1 \pmod{24}$; and examples ($25$, $193$, $2521$).
- [`Papers/arxiv_2404_01508/TypeB.lean`](Papers/arxiv_2404_01508/TypeB.lean) — Prime Type II classification and modular
  characterization $a \equiv -n \pmod{4dn - 1}$ (Theorem 4); square obstruction (Theorem 5);
  Jacobi and Legendre symbol consequences (Corollary 1); $4k + 1$ divisor-sum characterization
  (Theorem 6) and composite-modulus analysis (Corollary 2); dual Type B congruence involution
  (Proposition 5); shared Type A/B solutions (Proposition 6); and examples ($6$, $15$, $193$,
  $2521$).
- [`Papers/arxiv_2404_01508/Bounds.lean`](Papers/arxiv_2404_01508/Bounds.lean) — Upper bounds $d \le \lfloor (p + 3)/8 \rfloor$
  and $t \le \lfloor (k - 1)/3 \rfloor$ with attainment/optimality proofs and sharpness witnesses
  (Propositions 1–4; Remark 3).
- [`Papers/arxiv_2404_01508/Polynomials.lean`](Papers/arxiv_2404_01508/Polynomials.lean) — Reduction of
  `Nat.ErdosStrausConjecture` to `PaperConjectureOne` (Conjecture 1); mutual-inverse property in
  `ZMod (4dn - 1)`; complementary prime witnesses ($66529$, $23929$, $83449$); the Elsholtz–Tao
  parametrization; and polynomial characterizations `polyP`, `polyQ`, `polyR` (Theorem 8;
  Remarks 1–2).
- [`Papers/arxiv_2404_01508/TypeC.lean`](Papers/arxiv_2404_01508/TypeC.lean) — Appendix I Type C solutions; four-way
  equivalence (Theorem 9); quadratic-residue necessary conditions and prime-modulus repair
  (Corollary 3); reduction of `Nat.ErdosStrausConjecture` to `PaperConjectureTwo` (Conjecture 2);
  and infinite $4s$-spaced Type B / Type C pairs.
- [`Papers/arxiv_2404_01508/OrderTwoReduction.lean`](Papers/arxiv_2404_01508/OrderTwoReduction.lean) — Appendix II
  order-two Egyptian fraction reduction $(4d - 1)/(k + d) = 1/y + 1/z$ and odd-$k$ identity;
  factorial intervals and arbitrarily long consecutive runs of Erdős–Straus representable integers
  (Theorem 10); and prime-repaired Type II equivalence (Corollary 4).
- `## Formalization Notes` — Statement discrepancies and formalization
  notes for `arXiv:2404.01508` with compiling counterexamples.

### Companion Reusable Modules

- [`PaperLib/NumberTheory/ErdosStraus/Defs.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Diophantine/ErdosStraus/Defs.lean) —
  Order-two Egyptian fractions (`Nat.IsEgyptianTwoSol`, `Nat.IsEgyptianTwo`,
  `Nat.isEgyptianTwo_iff_exists_dvd_add_dvd`), unordered Erdős–Straus triples (`Nat.IsErdosStrausSol`),
  and general Type I / Type II solution classes (`Nat.IsErdosStrausTypeISol`,
  `Nat.IsErdosStrausTypeIISol`, `Nat.HasErdosStrausTypeI`, `Nat.HasErdosStrausTypeII`).
- [`PaperLib/NumberTheory/ErdosStraus/JacobiObstruction.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Diophantine/ErdosStraus/JacobiObstruction.lean) —
  Odd squares modulo $8$ and $24$, Jacobi symbol evaluations $J(-1 \mid 4u - 1) = -1$ and
  $J(-n \mid 4dn - 1) = -1$, and modular non-squareness obstructions.
- [`PaperLib/NumberTheory/ErdosStraus/SolutionTypes.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Diophantine/ErdosStraus/SolutionTypes.lean) —
  Monks–Velingker prime dichotomy (`Nat.hasThreeTermEgyptianRep_four_iff_hasTypeI_or_hasTypeII_of_prime`)
  and Schinzel–Yamamoto square obstructions (`Nat.not_hasErdosStrausTypeI_or_hasTypeII_sq`).

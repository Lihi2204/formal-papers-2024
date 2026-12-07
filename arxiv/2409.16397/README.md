# Carmichael Numbers and Least Common Multiples of $p - 1$ (`arXiv:2409.16397v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Thomas Wright, *Carmichael numbers and least common multiples of $p-1$* (`arXiv:2409.16397v2`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Formalization Notes

All items below refer to the compiled LaTeX source `main.tex` (`arXiv:2409.16397v2`, submitted 2024-09-24).

### 1. Exclusion of $\nu = 0$ in the Main Theorem (`arXiv:2409.16397v2`, Abstract line 31; Section 1, Main Theorem, line 85)

- **Source statement**: The Abstract (*"for any even natural number $\nu$"*, line 31) and Main Theorem (*"for any even $\nu$"*, line 85) state the asymptotic lower bound
  \[
    C_\nu(X) \ge X^{1 - (2 + o(1))\frac{\log\log\log\log X}{\log\log\log X}}
  \]
  without excluding $\nu = 0$.
- **Mathematical note**: Every Carmichael number $n$ satisfies $n > 2$ and possesses at least one prime divisor $p \mid n$. Since $p \ge 2$ implies $p - 1 \ge 1$ and $K(n) = \gcd_{q \mid n}(q - 1)$ divides $p - 1$, one always has $K(n) \ge 1$ (indeed $K(n) \ge 2$ because Carmichael numbers are odd). Consequently $K(n) \neq 0$ for every Carmichael number $n$, and $C_0(X) = 0$ for all $X \in \mathbb{R}$, whereas the right-hand side of the Main Theorem is strictly positive for $X > 0$. In the paper's convention, "natural number" is intended as $\mathbb{N}_{>0} = \{1, 2, \dots\}$, so "even natural number $\nu$" means $\nu \in \{2, 4, 6, \dots\}$.
- **Formalization & verified witness**: `carmichaelCountWithGcd_lower_bound` and `carmichaelCountWithGcd_lower_bound_along_scale` (`Papers/arxiv_2409_16397/MainTheorem.lean`) include the hypothesis `2 ≤ ν` alongside `Even ν`. The boundary evaluation is proved in `carmichaelPrimeSubOneGcd_pos_of_isCarmichael` and `carmichaelCountWithGcd_zero_eq_zero` (`Papers/arxiv_2409_16397/MainTheorem.lean`), confirming `∀ X : ℝ, carmichaelCountWithGcd 0 X = 0`.

### 2. Coprimality in the Congruence of Lemma 6.1 (`arXiv:2409.16397v2`, Section 6, lines 276--282)

- **Source statement**: The proof of Lemma 6.1 (line 276) applies Conjecture 1 to the single congruence $p \equiv 1 + d_2 \nu \pmod{d_2 \nu^2 k_1}$.
- **Mathematical note**: Applying Conjecture 1 modulo $d_2 \nu^2 k_1$ requires $\gcd(1 + d_2 \nu, d_2 \nu^2 k_1) = 1$, i.e., $\gcd(1 + d_2 \nu, k_1) = 1$, which need not hold for every divisor $d_2 \mid L_2$ (for example, when $\nu = 2$, $L_1 = 5$, $L_2 = 7$, $d_2 = 7 \mid L_2$, and $k_1 = 3$ coprime to $\nu L_1 L_2 = 70$, one has $\gcd(1 + d_2 \nu, d_2 \nu^2 k_1) = \gcd(15, 84) = 3 \neq 1$). Because $\nu$ is even and $\gcd(k_1, \nu L_1 L_2) = 1$, $k_1$ is odd and coprime to $d_2 \nu^2$, so combining $p \equiv 1 + d_2 \nu \pmod{d_2 \nu^2}$ with $p \equiv 2 \pmod{k_1}$ via the Chinese Remainder Theorem produces a single coprime residue class modulo $d_2 \nu^2 k_1$ for every $d_2 \mid L_2$, with $p - 1 = d_2 \nu k \equiv 1 \pmod{k_1}$ and hence $\gcd(k, k_1) = 1$. Thus Lemma 6.1 holds unconditionally as stated without any change to its statement.
- **Formalization & verified witness**: `not_coprime_one_add_mul_modulus_witness` (`Papers/arxiv_2409_16397/PrimeSets.lean`) verifies the counterexample $(\nu, L_1, L_2, d_2, k_1) = (2, 5, 7, 7, 3)$ to coprimality of $1 + d_2 \nu$ with $d_2 \nu^2 k_1$, and `exists_arithProgPrimeSet_two_lower_bound` (`Papers/arxiv_2409_16397/PrimeSets.lean`) proves the exact conclusion of Lemma 6.1 via `Nat.chineseRemainder` on $p \equiv 1 + d_2 \nu \pmod{d_2 \nu^2}$ and $p \equiv 2 \pmod{k_1}$.

### 3. Cyclicity Equality Case in Theorem 7.1 (`arXiv:2409.16397v2`, Section 7, line 321)

- **Source statement**: Theorem 7.1 (line 321) cites van Emde Boas--Kruyswijk and Meshulam with strict inequality $s(L) < \lambda(L)\bigl(1 + \log(\varphi(L)/\lambda(L))\bigr)$ *"for any $L$"*.
- **Mathematical note**: When $(\mathbb{Z}/L\mathbb{Z})^\times$ is cyclic (for example $L = 3$, where $\varphi(3) = \lambda(3) = 2$ and $s(3) = 2$), $\log(\varphi(L)/\lambda(L)) = 0$ and equality holds: $s(3) = 2 = \lambda(3)(1 + \log(\varphi(3)/\lambda(3)))$. Strict inequality holds whenever $(\mathbb{Z}/L\mathbb{Z})^\times$ is non-cyclic ($\lambda(L) < \varphi(L)$), which is always the case for the composite moduli $L_1 L_2 k_1 k_2$ in Lemma 7.2, and the non-strict inequality $s(L) \le \lambda(L)(1 + \log(\varphi(L)/\lambda(L)))$ suffices for Lemma 7.2 (`davenportConstant_units_modulus_lt_exp`).
- **Formalization & verified witness**: `PaperLib/GroupTheory/FiniteAbelian/VanEmdeBoas.lean` proves both the universal non-strict inequality `ZMod.units_davenportConstant_le`, the non-cyclic strict inequality `ZMod.units_davenportConstant_lt_of_carmichael_lt_totient`, and the concrete cyclic equality witness `ZMod.units_davenportConstant_three_eq` at $L = 3$ alongside the non-cyclic strict witness `ZMod.units_davenportConstant_eight_lt` at $L = 8$.

### 4. Typographical Title Note (`arXiv:2409.16397v2`)

- The paper's title reads *"Carmichael numbers and least common multiples of $p-1$"*, whereas the Abstract (line 30), Introduction (line 53), Lemma 6.2 (line 308), and Section 7 uniformly define and study $K(n) = \mathrm{GCD}[p_1 - 1, \dots, p_m - 1]$ (note that $\mathrm{lcm}_{p \mid n}(p - 1) = \lambda(n)$ necessarily grows to infinity with $n$). All declarations formalize $K(n) = \gcd_{p \mid n}(p - 1)$ as defined throughout the body of the paper.

## Source & Attribution

- **Title**: *Carmichael numbers and least common multiples of $p-1$*
- **Author(s)**: Thomas Wright
- **Copyright**: Copyright © 2024 Thomas Wright (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.16397 (`arXiv:2409.16397v2`); arXiv math.NT (2024-09-24)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Conditional Hypothesis

All declarations in `Papers/arxiv_2409_16397/` live in `namespace Papers.arxiv_2409_16397` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Explicit open-conjecture hypothesis**: As in Conjecture 1 of the paper, the main counting lower bound assumes Heath-Brown's conjecture on the least prime in an arithmetic progression (`Nat.HeathBrownLeastPrimeAPConjecture` from `PaperLib/NumberTheory/ExplicitPrimeBounds/HeathBrownConjecture.lean`), asserting the existence of $A \ge 2$ and $L_0 \ge 3$ such that every coprime arithmetic progression $b \bmod l$ ($l \ge L_0$) contains a prime $p < l (\log l)^A$. This conjecture is passed explicitly as a `Prop` binder `(hHB : Nat.HeathBrownLeastPrimeAPConjecture)`.
- **Unconditional background pillars proved from first principles**:
  - Explicit two-sided prime-counting estimates on $[\lceil z / 2 \rceil, z]$ via Rosser's 1941 bounds (`PaperLib/NumberTheory/ExplicitPrimeBounds/Rosser1941.lean`).
  - Both parts of Theorem 7.1 (`PaperLib/GroupTheory/FiniteAbelian/VanEmdeBoas.lean`): the fiberwise zero-sum / one-product subsequence counting inequality $\binom{v}{t} / \binom{v}{s} \le |\mathcal{P}_{t, s}(g)|$ of van Emde Boas--Kruyswijk (1969) and Alford--Granville--Pomerance (1994), and the character-theoretic harmonic-potential upper bound $D(G) \le \exp(G)\bigl(1 + \log(|G|/\exp(G))\bigr)$ (strict when $G$ is non-cyclic) of van Emde Boas--Kruyswijk (1969) and Meshulam (1990), specialized to $(\mathbb{Z}/L\mathbb{Z})^\times$.
- **Statement refinements documented in `## Formalization Notes`**:
  - Positive even $\nu \ge 2$ (`2 ≤ ν` and `Even ν`), since $C_0(X) = 0$ for all $X \in \mathbb{R}$ (`carmichaelCountWithGcd_zero_eq_zero`).
  - Chinese Remainder Theorem repair of the internal congruence in Lemma 6.1 (`not_coprime_one_add_mul_modulus_witness`) and cyclicity equality case in Theorem 7.1 (`ZMod.units_davenportConstant_three_eq`).

## Module Map

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2409_16397/Defs.lean` | $K(n) = \gcd_{p \mid n}(p - 1)$ (`carmichaelPrimeSubOneGcd`), $C(X)$ (`carmichaelCount`), $C_\nu(X)$ (`carmichaelCountWithGcd`), Korselt's criterion (`korselt_criterion`), concrete Carmichael evaluations ($K(561) = 2$, $K(1105) = 4$, $K(1729) = 6$), and construction sets $J(z)$, $\mathcal{R}_j(z)$, $\mathcal{P}_k^{(i)}$, $F_i(z, Y)$, and $X(z)$. |
| `Papers/arxiv_2409_16397/SmoothConstruction.lean` | Sections 3--4: divisor bounds for $J(z)$, pairwise disjointness of $\mathcal{R}_j(z)$, binomial lower bound $\binom{n}{k} \ge (n/k)^k$, prime-interval counting bounds, construction of disjoint $\mathcal{Q}_1, \mathcal{Q}_2 \subseteq \mathcal{R}_{j_0}(z)$, and bounds on $q \in \mathcal{Q}_i$, $L_i$, $\log L_i$, and $\lambda(L_1 L_2) \le e^{4z/5}$. |
| `Papers/arxiv_2409_16397/PrimeSets.lean` | Sections 5--6: existence of $k_1 \le 3 \nu z^A (\log z)^{2A}$ with large $\mathcal{P}_{k_1}^{(1)}$ (`exists_arithProgPrimeSet_one_lower_bound`), Chinese Remainder Theorem construction of $k_2 \le 7 \nu^2 z^{2A} (\log z)^{4A}$ coprime to $k_1$ with large $\mathcal{P}_{k_2}^{(2)}$ (`exists_arithProgPrimeSet_two_lower_bound`, `not_coprime_one_add_mul_modulus_witness`), and $\gcd(p_1 - 1, p_2 - 1) = \nu$ (`gcd_sub_one_eq_of_mem_arithProgPrimeSet`). |
| `Papers/arxiv_2409_16397/DavenportBound.lean` | Section 7 (Lemma 7.2): $D\bigl((\mathbb{Z}/(L_1 L_2 k_1 k_2)\mathbb{Z})^\times\bigr) < e^z$ (`davenportConstant_units_modulus_lt_exp`) and $D\bigl((\mathbb{Z}/(L_1 L_2 k_1 k_2 \nu)\mathbb{Z})^\times\bigr) < e^z$ (`davenportConstant_units_full_modulus_lt_exp`). |
| `Papers/arxiv_2409_16397/CarmichaelFactors.lean` | Section 7 (Lemma 7.3): subsequence-counting lower bounds $|F_i(z, Y)| \ge z^{t z (\log z - (2 + \delta)\log\log z)}$ (`card_carmichaelFactorSet_lower_bound_of_subseq_len`) and $|F_i(z, Y)| \ge z^{z^{z+1}(\log z - (2 + \delta)\log\log z)}$ (`card_carmichaelFactorSet_lower_bound`). |
| `Papers/arxiv_2409_16397/MainTheorem.lean` | Section 7 & Main Theorem: disjointness of $\mathcal{P}_{k_1}^{(1)}$ and $\mathcal{P}_{k_2}^{(2)}$, Korselt & $K(n_1 n_2) = \nu$ verification (`carmichael_and_gcd_of_mem_carmichaelFactorSet`), multiplication injectivity (`injOn_mul_carmichaelFactorSet`), iterated-logarithm asymptotics (`iterated_log_targetBoundX`), conditional main theorems (`carmichaelCountWithGcd_lower_bound` for all sufficiently large real $X$, `carmichaelCountWithGcd_lower_bound_along_scale`), and $C_0(X) = 0$ (`carmichaelCountWithGcd_zero_eq_zero`). |
| `PaperLib/NumberTheory/ExplicitPrimeBounds/HeathBrownConjecture.lean` | Canonical open-conjecture `Prop` definitions `Nat.HeathBrownLeastPrimeAPConjecture` and `Nat.HeathBrownLeastPrimeAPConjectureStrong`, implication, and modulus-$11$ witness. |
| `PaperLib/GroupTheory/FiniteAbelian/VanEmdeBoas.lean` | Bounded-length zero-sum / one-product subsequence counting and the van Emde Boas--Kruyswijk / Meshulam exponent-logarithm bound on Davenport's constant (general and $(\mathbb{Z}/L\mathbb{Z})^\times$ forms, with cyclic equality at $L = 3$ and non-cyclic strict inequality at $L = 8$). |

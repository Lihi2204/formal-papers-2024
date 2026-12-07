# Formalization of *On self-homeomorphisms of the Macías space* (`arXiv:2411.06661`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified between the compiled LaTeX source of Jhixon Macías, *"On self-homeomorphisms of the Macías space"* (`arXiv:2411.06661v1`, `ref.tex`), and their formal statements in Lean 4, together with compiling counterexamples on `MaciasSpace` and sharp amended theorems.

### 1. Overlap Compatibility in Prime-Power Permutation Maps

- **Source location**: `arXiv:2411.06661v1`, Section 3, Examples 3.13 and 3.14 (`ref.tex`, lines 299–324).
- **Stated claim**: Given a prime $p$ (or a nonempty collection $\mathcal{P}$ of primes) and a bijection $\sigma^p \colon A_p \subset p^{\mathbb{N}_+} \to A'_p \subset p^{\mathbb{N}_+}$ with inverse $\sigma^{-p}$, the piecewise map
  $$h(n) = \begin{cases} \sigma^p(n) & \text{if } n \in A_p, \\ \sigma^{-p}(n) & \text{if } n \in A'_p, \\ n & \text{if } n \notin (A_p \cup A'_p) \end{cases}$$
  defines a self-homeomorphism of $M(\mathbb{N}_+)$.
- **Note**: Neither disjointness $A_p \cap A'_p = \emptyset$ nor agreement $\sigma^p(x) = \sigma^{-p}(x)$ on $A_p \cap A'_p$ is assumed (and the remark immediately following Example 3.13 explicitly sets $A_2 = A'_2 = \{2, 4\}$ with $2 \leftrightarrow 4$). Whenever $x \in A_p \cap A'_p$ satisfies $\sigma^p(x) \neq \sigma^{-p}(x)$, the first two branches conflict; furthermore, even if the piecewise definition is disambiguated by giving priority to $n \in A_p$ over $n \in A'_p \setminus A_p$, $h$ need not be injective or surjective. Specifically, taking $p = 2$, $A_2 = \{2, 4\}$, $A'_2 = \{4, 8\}$, and $\sigma^2(2) = 4$, $\sigma^2(4) = 8$ yields $h(2) = \sigma^2(2) = 4$ and $h(8) = \sigma^{-2}(8) = 4$.
- **Lean counterexamples** (in `Papers/arxiv_2411_06661/PrimePowerPermutations.lean`, `namespace Papers.arxiv_2411_06661`):
  - `primePowerFun_not_injective_without_compat`: constructs $A = \{2, 4\} \subseteq 2^{\mathbb{N}_+}$, $A' = \{4, 8\} \subseteq 2^{\mathbb{N}_+}$, and $\sigma : A \simeq A'$ sending $2 \mapsto 4, 4 \mapsto 8$, and proves `primePowerFun A A' σ (MaciasSpace.ofNat 2) = primePowerFun A A' σ (MaciasSpace.ofNat 8)`.
  - `primePowerFun_not_homeomorph_without_compat`: proves `¬ ∃ h : MaciasSpace ≃ₜ MaciasSpace, (h : MaciasSpace → MaciasSpace) = primePowerFun A A' σ`.
  - `multiPrimePowerFun_not_injective_without_compat`: gives the corresponding counterexample for $\mathcal{P} = \{2\}$.
- **Formalization**: Assuming overlap compatibility
  $$\forall x \in A_p \cap A'_p,\quad \sigma^p(x) = \sigma^{-p}(x)$$
  (which subsumes both $A_p \cap A'_p = \emptyset$ and involutions on $A_p = A'_p$ such as Example 3.1), $h$ is a well-defined involution and a self-homeomorphism of `MaciasSpace`, formalized in `primePowerHomeomorph` and `multiPrimePowerHomeomorph` (and specialized to recover Example 3.1 in `primePowerHomeomorph_two_swap_eq_swapTwoFour`).

### 2. Image of Prime Divisors in the Main Characterization Theorem

- **Source location**: `arXiv:2411.06661v1`, Section 3, Theorem 3.15, Part (3) (`ref.tex`, line 333).
- **Stated claim**: For every self-homeomorphism $h \colon M(\mathbb{N}_+) \to M(\mathbb{N}_+)$ and every $n \in \mathbb{N}_+$, $h(\mathbb{P}_n) = \mathbb{P}_{h(n)}$, where $\mathbb{P}_n$ denotes the set of prime numbers dividing $n$.
- **Note**: For a prime $p \in \mathbb{P}_n$, $h(p)$ need not be prime; rather, $h(p) = h(p^{\gamma_p})^{\alpha_p}$ where $h(p^{\gamma_p})$ is prime (Lemma 3.5), and the prime divisors of $h(n)$ are the primes $h(p^{\gamma_p})$ for $p \in \mathbb{P}_n$ (Lemma 3.8). For the self-homeomorphism $h$ of Example 3.1 ($h(2) = 4$, $h(4) = 2$, and $h(m) = m$ for $m \notin \{2, 4\}$) and $n = 2$, we have $\mathbb{P}_2 = \{2\}$ and $h(\mathbb{P}_2) = \{4\}$, whereas $h(2) = 4$ and $\mathbb{P}_{h(2)} = \mathbb{P}_4 = \{2\}$.
- **Lean counterexamples** (in `Papers/arxiv_2411_06661/MainTheorem.lean`, `namespace Papers.arxiv_2411_06661`):
  - `swapTwoFour_primeDivisorSet_two_ne`: proves `swapTwoFour '' primeDivisorSet 2 ≠ primeDivisorSet (swapTwoFour ⟨2⟩).val` by showing `MaciasSpace.ofNat 4 ∈ swapTwoFour '' primeDivisorSet 2` while `MaciasSpace.ofNat 4 ∉ primeDivisorSet (swapTwoFour ⟨2⟩).val`.
  - `mainth_part3_counterexample`: witnesses `∃ (h : MaciasSpace ≃ₜ MaciasSpace) (n : ℕ+), h '' primeDivisorSet n ≠ primeDivisorSet (h ⟨n⟩).val`.
- **Adjusted formulations** (in `Papers/arxiv_2411_06661/MainTheorem.lean`):
  - `mainth_part3_repaired`: proves the general identity valid for all $h : M(\mathbb{N}_+) \simeq_t M(\mathbb{N}_+)$ and $n \in \mathbb{N}_+$,
    $$\mathbb{P}_{h(n)} = \{q \in \mathbb{P} \mid \exists p \in \mathbb{P}_n,\, \exists \gamma \in \mathbb{N}_+,\; h(p^\gamma) = q\},$$
    and `mainth_part3_repaired_image` gives the equivalent set-image formula $\mathbb{P}_{h(n)} = \mathbb{P} \cap h\bigl(\bigcup_{p \in \mathbb{P}_n} p^{\mathbb{N}_+}\bigr)$.
  - `mainth_part3_iff`: proves the sharp equivalence $h(\mathbb{P}_n) = \mathbb{P}_{h(n)} \iff \forall p \in \mathbb{P}_n,\, h(p) \in \mathbb{P}$.

## Source & Attribution

- **Title**: *On self-homeomorphisms of the Macías space*
- **Author(s)**: Jhixon Macías
- **Copyright**: Copyright © 2024 Jhixon Macías (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.06661 (`arXiv:2411.06661v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview and Mathematical Scope

This formalization covers all compiled sections, definitions, theorems, propositions, lemmas, corollaries, and examples of Jhixon Macías, *"On self-homeomorphisms of the Macías space"* (`arXiv:2411.06661v1`, submitted 2024-11-10), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The Macías space $M(\mathbb{N}_+) = (\mathbb{N}_+, \tau_M)$ is the set of positive integers $\mathbb{N}_+$ equipped with the topology generated by the coprime sets
$$\sigma_n := \{m \in \mathbb{N}_+ \mid \gcd(n, m) = 1\} \qquad (n \in \mathbb{N}_+).$$
Building on general ultraconnected space theory (`UltraconnectedSpace`) and the topological space `MaciasSpace` (alongside the Golomb and Kirch spaces `GolombSpace` and `KirchSpace`), the formalization establishes:

1. **Topological and arithmetic preliminaries**: hyperconnectedness (`IrreducibleSpace`) and ultraconnectedness of $M(\mathbb{N}_+)$, multiplicativity and power-invariance of $\sigma_n$, infinitude and arithmetic-progression decomposition of $\sigma_n$, the prime-complement identity $\mathbb{N}_+ \setminus \sigma_p = p\mathbb{N}_+$, density of $\{1\}$, and exact prime-factor and multiplicativity laws for singleton closures $\overline{\{n\}}$.
2. **Non-rigidity and action on closures and prime powers**: the transposition $2 \leftrightarrow 4$ is a self-homeomorphism of $M(\mathbb{N}_+)$, showing $M(\mathbb{N}_+)$ is not topologically rigid; every self-homeomorphism $h$ fixes $1$, preserves singleton closures of products, maps every prime $p$ to a power $h(p^\gamma)^\alpha$ with $h(p^\gamma)$ prime, and induces a bijection $p^{\mathbb{N}_+} \to q^{\mathbb{N}_+}$ on prime-power sets.
3. **Characterization via coprime sets**: every self-homeomorphism $h$ satisfies $h(\sigma_n) = \sigma_{h(n)}$ for all $n \in \mathbb{N}_+$, and conversely a bijection $h : \mathbb{N}_+ \to \mathbb{N}_+$ is a homeomorphism if and only if $h(\sigma_n) = \sigma_{h(n)}$ for all $n \in \mathbb{N}_+$; in contrast, swapping $2 \leftrightarrow 3$ is not continuous.
4. **Prime-power permutation homeomorphisms and main characterization**: bijections between subsets $A_p, A'_p \subseteq p^{\mathbb{N}_+}$ across one or more primes $p$ induce self-homeomorphisms of $M(\mathbb{N}_+)$ whenever they agree on $A_p \cap A'_p$, and the concluding theorem summarizes the fixed-point, prime-power, prime-divisor, and coprime-set properties of arbitrary self-homeomorphisms.

Two discrepancies identified during formalization (the overlap-compatibility condition on $A_p \cap A'_p$ in the prime-power permutation examples, and the prime-divisor image identity in part (3) of the concluding theorem) are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`.

## Module Map

| Module | Paper Source (`arXiv:2411.06661v1`) | Key Lean Declarations (`Papers.arxiv_2411_06661`) |
|:--- |:--- |:--- |
| [Papers/arxiv_2411_06661/Preliminaries.lean](Papers/arxiv_2411_06661/Preliminaries.lean) | Section 2 (Theorem 2.1); Section 3 (Example 3.1, Proposition 3.2, Lemmas 3.3–3.5, Remark 3.6) | `mulSet`, `sigma_pow`, `compl_sigma_prime`, `ultraconnectedSpace_maciasSpace`, `thpreli_part1`–`thpreli_part7`, `thpreli`, `swapTwoFour`, `not_isTopologicallyRigid_maciasSpace`, `homeomorph_apply_one`, `closure_singleton_homeomorph_mul`, `homeomorph_prime_eq_pow_prime`, `primePowerSet`, `homeomorph_prime_unique`, `homeomorph_prime_pow_exists`, `homeomorph_prime_inj`, `homeomorph_image_primePowerSet` |
| [Papers/arxiv_2411_06661/CoprimeImages.lean](Papers/arxiv_2411_06661/CoprimeImages.lean) | Section 3 (Lemmas 3.7–3.9, Corollary 3.10, Lemma 3.11, Example 3.12) | `pnatPrimeFactors`, `homeomorph_image_coprimeSet_prime`, `homeomorph_of_one_lt`, `homeomorph_of_one_lt_list`, `homeomorph_image_coprimeSet`, `homeomorph_image_coprimeSet_mul`, `isHomeomorph_iff_image_coprimeSet`, `homeomorphOfImageCoprimeSet`, `swapTwoThreeEquiv`, `not_continuous_swapTwoThree`, `not_exists_homeomorph_swapTwoThree` |
| [Papers/arxiv_2411_06661/PrimePowerPermutations.lean](Papers/arxiv_2411_06661/PrimePowerPermutations.lean) | Section 3 (Example 3.13, $2 \leftrightarrow 4$ specialization remark, Example 3.14) | `primePowerFun`, `primePowerEquiv`, `primePowerHomeomorph`, `primePowerHomeomorph_two_swap_eq_swapTwoFour`, `disjoint_primePowerSet_of_ne`, `multiPrimePowerFun`, `multiPrimePowerEquiv`, `multiPrimePowerHomeomorph`, and overlap counterexamples |
| [Papers/arxiv_2411_06661/MainTheorem.lean](Papers/arxiv_2411_06661/MainTheorem.lean) | Section 3 ($\mathbb{P}_n$, $\mathbb{P}^{\mathbb{N}}$, Theorem 3.15) | `primeDivisorSet`, `primePowerSetAll`, `mainth_part1`, `mainth_part2`, `swapTwoFour_primeDivisorSet_two_ne`, `mainth_part3_counterexample`, `mainth_part3_repaired`, `mainth_part3_repaired_image`, `mainth_part3_iff`, `mainth_part4`, `mainth` |
| [Papers/arxiv_2411_06661.lean](Papers/arxiv_2411_06661/) | Umbrella re-export | Re-exports all four paper modules |

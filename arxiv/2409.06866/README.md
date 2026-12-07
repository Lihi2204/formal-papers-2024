# The Number of Solutions of a Random System of Polynomials over a Finite Field

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Ritik Jain, *"The number of solutions of a random system of polynomials over a finite field"*, `arXiv:2409.06866v2` (2026-01-24).

## Formalization Notes

The notes below record three mathematical discrepancies and one set of implicit non-degeneracy hypotheses encountered while formalizing the compiled source of Ritik Jain, *"The number of solutions of a random system of polynomials over a finite field"*, `arXiv:2409.06866v2` (2026-01-24). None of these items affects the truth of the paper's two main theorems (**Theorem 1** and **Theorem 2**), both of which hold unconditionally as stated. All Lean declarations referenced below live in `namespace Papers.arxiv_2409_06866`.

---

### 1. Non-freeness of total-degree truncations over non-field finite commutative rings

- **Source location (`arXiv:2409.06866v2`)**: Section 2 (`main.tex` lines 221 and 230) and Section 4, proof of Lemma 4.3 (`main.tex` line 511).
- **Source statement**: For an infinitely generated free $R$-submodule $M \subseteq R[\overline{X}_n]$ over a finite commutative ring $R$, Section 2 states that each total-degree truncation $M_t = \{f \in M \mid \deg f \le t\}$ is "finite and free over $R$" (line 221) and that "if $M$ extends $R$, so will the $M_t$" (line 230, where Definition 1.2(b) defines extending $R$ for free $R$-submodules containing $1_R$). The proof of Lemma 4.3 (line 511) subsequently applies Lemma 4.2 to $M_t$ (also writing $\mathbf{p} \in R$ for $\mathbf{p} \in R^n$ in line 505 and $|M_t| = |R|^t$ in place of $|R|^{\mathrm{rank}\,M_t}$).
- **Note**: Over a finite commutative ring $R$ with zero divisors, the intersection $M_t = M \cap R[\overline{X}_n]_{\le t}$ of a free $R$-submodule $M$ containing $1_R$ with the bounded-degree submodule $R[\overline{X}_n]_{\le t}$ need not be a free $R$-module. In particular, $|M_t|$ need not be a power of $|R|$.
- **Counterexample in Lean**: Over $R = \mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) in $n = 1$ variable, let
  $$
    M \;=\; \mathrm{span}_{\mathbb{Z}/4\mathbb{Z}}\bigl(\{1,\; X_0 + 2 X_0^2\} \cup \{X_0^{k+3} \mid k \in \mathbb{N}\}\bigr) \;\subseteq\; (\mathbb{Z}/4\mathbb{Z})[X_0]
  $$
  (`Papers.arxiv_2409_06866.nonFreeTruncExampleSubmodule` in `Papers/arxiv_2409_06866/CommRing.lean`). The generators form a $\mathbb{Z}/4\mathbb{Z}$-basis (`Papers.arxiv_2409_06866.linearIndependent_nonFreeTruncExampleBasis`), so $M$ is free, infinitely generated (`Papers.arxiv_2409_06866.not_moduleFinite_nonFreeTruncExampleSubmodule`), and extends $\mathbb{Z}/4\mathbb{Z}$ (`Papers.arxiv_2409_06866.extendsRing_nonFreeTruncExampleSubmodule`). However, a linear combination of the basis elements has total degree at most $1$ if and only if the coefficient $b$ of $X_0 + 2X_0^2$ satisfies $2b = 0$ in $\mathbb{Z}/4\mathbb{Z}$, giving
  $$
    M_1 \;=\; \{a + b X_0 \mid a \in \mathbb{Z}/4\mathbb{Z},\; 2b = 0\}, \qquad |M_1| = 4 \cdot 2 = 8.
  $$
  Since $8$ is not a power of $|\mathbb{Z}/4\mathbb{Z}| = 4$, $M_1$ is not free over $\mathbb{Z}/4\mathbb{Z}$ and does not satisfy `ExtendsRing` (`Papers.arxiv_2409_06866.natCard_degreeTrunc_nonFreeTruncExampleSubmodule_one`, `Papers.arxiv_2409_06866.counterexampleDegreeTruncNotFree`).
- **Amended proof & formalized statements**: Freeness of $M_t$ is unnecessary for computing vanishing probabilities. For *any* finite $R$-submodule $L \subseteq R[\overline{X}_n]$ containing $1_R$, the map $(g, r) \mapsto g + r \cdot 1_R$ gives a bijection $\{g \in L \mid g(\mathbf{p}) = 0\} \times R \simeq L$ (`Papers.arxiv_2409_06866.vanishingAtProdEquiv`), so $|\{g \in L \mid g(\mathbf{p}) = 0\}| / |L| = 1 / |R|$ without any freeness hypothesis (`Papers.arxiv_2409_06866.uniformCounting_vanishingAt_of_one_mem`). Because $1_R \in M$ implies $1_R \in M_t$ for all $t \ge 0$ (`Papers.arxiv_2409_06866.one_mem_degreeTrunc`), Lemma 4.3 (`Papers.arxiv_2409_06866.hasTupleDensity_vanishingAt_ring`, `Papers.arxiv_2409_06866.tupleDensity_vanishingAt_ring_eq`) and Theorem 2 (`Papers.arxiv_2409_06866.tendsto_integral_degreeTrunc_solutionCount_eq_zpow`, `Papers.arxiv_2409_06866.sum_mul_tupleDensity_solutionLevelSet_eq_zpow`) hold in full generality without modification to their statements.

---

### 2. Converse of vanishing-event independence in Corollary 3.6

- **Source location (`arXiv:2409.06866v2`)**: Section 3, Corollary 3.6 (`main.tex` lines 344–354).
- **Source statement**: For a finite-dimensional subspace $V \subset \mathbb{F}_q[\overline{X}_n]$ and $E_j = \{f \in V \mid f(\mathbf{p}_j) = 0\}$, Corollary 3.6 states: *"for any $I \subseteq \{1, \dots, q^n\}$, the events $\{E_i\}_{i \in I}$ are independent exactly when $V$ contains functions."* The proof in lines 348–354 establishes the forward implication (which is the direction used in the proof of Theorem 1).
- **Note**: The converse implication does not hold without an additional hypothesis excluding common basepoints of $V$ (and, if read pointwise for fixed $I$, excluding proper subsets $|I| < q^n$):
  1. **Global reading ($\forall I \subseteq \mathbb{F}_q^n$, $\{E_{\mathbf{p}}\}_{\mathbf{p} \in I}$ independent $\implies$ $V$ contains functions)**: If every polynomial in $V$ vanishes at some basepoint $\mathbf{p}_0 \in \mathbb{F}_q^n$, then $E_{\mathbf{p}_0} = V$ has probability $1$ and is therefore independent of every family of events, even when the restrictions of $V$ to $\mathbb{F}_q^n \setminus \{\mathbf{p}_0\}$ are surjective.
  2. **Fixed-subset reading (for a proper subset $I$ with $|I| < q^n$)**: Even when $1 \in V$ (so no basepoint exists), $V$ can surject onto $\mathbb{F}_q^I$ for all subsets $I$ of size at most $d$ while failing to surject onto $\mathbb{F}_q^{\mathbb{F}_q^n}$.
- **Counterexamples in Lean**: Over $\mathbb{F}_3$ (`ZMod 3`) with $n = 1$ ($q^n = 3$) in `Papers/arxiv_2409_06866/FiniteField.lean`:
  1. For $V = \{f \in (\mathbb{Z}/3\mathbb{Z})[X_0]_{\le 2} \mid f(0) = 0\} = \mathrm{span}_{\mathbb{Z}/3\mathbb{Z}}\{X_0, X_0^2\}$ (`Papers.arxiv_2409_06866.basepointCounterexampleSubspace`), $\dim_{\mathbb{F}_3} V = 2$, the full family of vanishing events $\{E_p\}_{p \in \mathbb{F}_3^1}$ is mutually independent under normalized counting measure (`ProbabilityTheory.iIndepSet`, hence independent on every $I \subseteq \mathbb{F}_3^1$), yet $V$ does not contain functions since $f(0) = 0$ for all $f \in V$ (`Papers.arxiv_2409_06866.counterexampleCor36Basepoint`).
  2. For $W = (\mathbb{Z}/3\mathbb{Z})[X_0]_{\le 1}$ (`MvPolynomial.restrictTotalDegree (Fin 1) (ZMod 3) 1`), $1 \in W$ and $\dim_{\mathbb{F}_3} W = 2$; for every $r \le 2$ and every injective $p : \mathrm{Fin}\,r \to \mathbb{F}_3^1$, the events $\{E_{p(i)}\}_{i < r}$ are mutually independent, yet $W$ does not contain all functions $\mathbb{F}_3^1 \to \mathbb{F}_3$ (`Papers.arxiv_2409_06866.counterexampleCor36ProperSubset`).
- **Amended statements**:
  - Forward theorem (unconditional, for all subsets): `Papers.arxiv_2409_06866.iIndepSet_vanishingAt_of_containsFunctions` and `Papers.arxiv_2409_06866.iIndepSet_vanishingAt_comp_of_containsFunctions`.
  - Sharp equivalence with point marginals $P(E_{\mathbf{p}}) = 1/q$: `Papers.arxiv_2409_06866.iIndepSet_vanishingAt_and_marginal_iff_containsFunctions` proves that $V$ contains functions if and only if $\{E_{\mathbf{p}}\}_{\mathbf{p} \in \mathbb{F}_q^n}$ is mutually independent *and* $\mu(E_{\mathbf{p}}) = 1/q$ for every $\mathbf{p} \in \mathbb{F}_q^n$.
  - Sharp equivalence for basepoint-free subspaces: over a field $\mathbb{F}_q$, each linear evaluation functional $\mathrm{ev}_{\mathbf{p}} : V \to \mathbb{F}_q$ is either identically zero or surjective, so under $\forall \mathbf{p} \in \mathbb{F}_q^n,\, \exists f \in V,\, f(\mathbf{p}) \neq 0$ (in particular whenever $1 \in V$), mutual independence of $\{E_{\mathbf{p}}\}_{\mathbf{p} \in \mathbb{F}_q^n}$ alone is equivalent to `ContainsFunctions V` (`Papers.arxiv_2409_06866.iIndepSet_vanishingAt_iff_containsFunctions_of_forall_exists_eval_ne_zero`, `Papers.arxiv_2409_06866.iIndepSet_vanishingAt_iff_containsFunctions_of_one_mem`).

---

### 3. Unweighted level-set averages in Remark 4.4

- **Source location (`arXiv:2409.06866v2`)**: Section 4, Remark 4.4 (`main.tex` lines 551–560).
- **Source statement**: Letting $A_r \subseteq K^m$ denote the set of $m$-tuples in $K^m$ with exactly $r$ common zeros ($0 \le r \le |R|^n$), lines 554 and 558 restate Theorem 2 as
  $$
    \frac{1}{|R|^n + 1} \sum_{r=0}^{|R|^n} \mu(A_r) \;=\; |R|^{n - m}
    \qquad\text{and}\qquad
    \frac{1}{|R|^n + 1} \sum_{r=0}^{|R|^n} d_m(A_r) \;=\; |R|^{n - m}.
  $$
- **Note**: Because every system $(f_1, \dots, f_m) \in K^m$ has a unique number of distinct solutions $r \in \{0, 1, \dots, |R|^n\}$, the sets $\{A_r\}_{0 \le r \le |R|^n}$ form a pairwise disjoint partition of $K^m$. By additivity of $\mu$ and finite additivity of $d_m$, the unweighted sums $\sum_{r=0}^{|R|^n} \mu(A_r)$ and $\sum_{r=0}^{|R|^n} d_m(A_r)$ always equal $1$ (`Papers.arxiv_2409_06866.sum_uniformCounting_solutionLevelSet_eq_one`, `Papers.arxiv_2409_06866.sum_tupleDensity_solutionLevelSet_eq_one`), so the displayed left-hand sides equal $(|R|^n + 1)^{-1}$ rather than $|R|^{n - m}$.
- **Counterexamples in Lean**: Over $R = \mathbb{Z}/4\mathbb{Z}$ (`ZMod 4`) with $n = 1$ and $m = 1$ in `Papers/arxiv_2409_06866/CommRing.lean`, both the finitely generated module $K = (\mathbb{Z}/4\mathbb{Z})[X_0]_{\le 1}$ (`Papers.arxiv_2409_06866.counterexampleRemark44Finite`) and the infinitely generated module $K = (\mathbb{Z}/4\mathbb{Z})[X_0]$ (`Papers.arxiv_2409_06866.counterexampleRemark44Infinite`) satisfy `ExtendsRing K`, while the displayed left-hand sides evaluate to $\frac{1}{4^1 + 1} = \frac{1}{5} \neq 4^{1 - 1} = 1$.
- **Amended statements**: Weighting each level set $A_r$ by the solution count $r$ (without the $(|R|^n + 1)^{-1}$ prefactor) recovers the expectation identities
  $$
    \sum_{r=0}^{|R|^n} r\,\mu(A_r) \;=\; |R|^{n - m}
    \qquad\text{and}\qquad
    \sum_{r=0}^{|R|^n} r\,d_m(A_r) \;=\; |R|^{n - m},
  $$
  proved in `Papers.arxiv_2409_06866.sum_mul_uniformCounting_solutionLevelSet_eq_zpow` and `Papers.arxiv_2409_06866.sum_mul_tupleDensity_solutionLevelSet_eq_zpow`.

---

### 4. Implicit non-degeneracy hypotheses (distinctness, nontriviality, and positive dimensions)

- **Source locations (`arXiv:2409.06866v2`)**: Section 1 (`main.tex` line 152), Section 3 Lemma 3.5 (`main.tex` line 319), Corollary 3.6 (`main.tex` line 345), Remark 3.7 (`main.tex` lines 403–416), Corollary 3.9 (`main.tex` lines 429–431), and Section 4 Lemma 4.1 (`main.tex` line 454).
- **Note**: Several statements in the paper implicitly assume non-degeneracy conditions that are required for mathematical validity in full generality and are therefore made explicit in Lean 4:
  - **Distinct evaluation points (`Function.Injective p`)**: Lemma 3.3 (`main.tex` line 274) explicitly states that $\mathbf{p}_1, \dots, \mathbf{p}_r \in \mathbb{F}_q^n$ are distinct, and Lemma 3.5 / Corollary 3.6 rely on the same distinctness assumption (without injectivity, repeated points collapse the fiber codimension below $r$ and break independence). In `Papers/arxiv_2409_06866/FiniteField.lean`, `surjective_multiEvalLinearMap_of_containsFunctions`, `forall_surjective_multiEvalLinearMap_iff_containsFunctions`, `natCard_multiVanishing_eq_pow_of_containsFunctions`, `forall_cast_natCard_multiVanishing_eq_zpow_iff_containsFunctions`, and `iIndepSet_vanishingAt_comp_of_containsFunctions` carry `(hp : Function.Injective p)`, while full-domain `iIndepSet_vanishingAt_of_containsFunctions` indexes directly over `Fin n → F`.
  - **Nontrivial rings (`[Nontrivial R]`)**: Over the trivial zero ring $R = \{0\}$ (`|R| = 1`), `IsField R` fails ($0 = 1$) while every function $R^n \to R$ is represented by $0$, `Module.finrank R K = 0`, and $|R|^{n - m} = 1$ for all $n, m \in \mathbb{N}$. Accordingly, `[Nontrivial R]` is included in `one_le_finrank_of_extendsRing`, the `= 1 ↔ n = m` equivalences (`integral_solutionCount_ring_eq_one_iff`, `sum_mul_tupleDensity_solutionLevelSet_eq_one_iff`), and the non-field impossibility theorems of Remark 3.7 (`isField_of_exists_eval_eq_nonzeroIndicator`, `isField_of_containsFunctions`, `containsFunctions_top_iff_isField`, `exists_containsFunctions_iff_isField`, `isField_of_hasLaw_solutionCount_binomial`, `not_hasLaw_solutionCount_binomial_of_not_isField`, `isField_of_tupleDensity_solutionLevelSet_eq_binomial`, `exists_tupleDensity_solutionLevelSet_ne_binomial_of_not_isField`).
  - **Positive variable count (`1 ≤ n`) and equation count (`1 ≤ m`)**: When $n = 0$, every map `Fin 0 → R → R` is constant and represented in `R[X₁, …, X₀]` for every ring $R$ (`containsFunctions_top_fin_zero`), and for $m = n = 0$ the distribution $\mathrm{Bin}(q^0, q^{-0}) = \delta_1$ does not converge to $\mathrm{Poisson}(1)$ as $q \to \infty$. Similarly, when $m = 0$, the empty system vanishes at all $|R|^n$ points deterministically and realizes $\mathrm{Bin}(|R|^n, 1)$ over any ring and submodule. Hence `1 ≤ n` is included in Remark 3.7 and Corollary 3.9 (`tendsto_*_poissonMeasure_one` / `exp_div_factorial`), and `1 ≤ m` is included in the binomial-law impossibility statements of Remark 3.7 (`containsFunctions_of_uniformCounting_solutionLevelSet_card_pow_eq`, `isField_of_hasLaw_solutionCount_binomial`, `not_hasLaw_solutionCount_binomial_of_not_isField`, `isField_of_tupleDensity_solutionLevelSet_eq_binomial`, `exists_tupleDensity_solutionLevelSet_ne_binomial_of_not_isField`).
- **Unconditional main theorems**: Both **Theorem 1** / **Corollary 3.8** and the expectation formulas of **Theorem 2** (as well as Lemmas 3.1, 3.4, 4.1, 4.2, and 4.3) hold unconditionally without any of these non-degeneracy hypotheses.

## Source & Attribution

- **Title**: *The number of solutions of a random system of polynomials over a finite field*
- **Author**: Ritik Jain (Department of Mathematics, University of Connecticut)
- **Copyright**: Copyright © 2024–2026 Ritik Jain (retained under the source license)
- **Source**: [https://arxiv.org/abs/2409.06866v2](https://arxiv.org/abs/2409.06866v2) (formalized version: `arXiv:2409.06866v2`, dated 2026-01-24; v1 submitted September 2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 (*Disclaimer of Warranties and Limitation of Liability*) of the `CC BY 4.0` legal code ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)), the original work is provided "as-is" and "as-available", without warranties or representations of any kind.
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2409_06866/*.lean`) and companion documentation (`README.md`) constitute an AI-generated formalization adapted from `arXiv:2409.06866v2`, translating the preprint's mathematical definitions, statements, remarks, and proofs into machine-checked Lean 4. No endorsement by, or affiliation with, the original author or licensors is implied.

---

## Mathematical Scope & Verification Summary

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, and mathematical remarks of `arXiv:2409.06866v2` (Sections 1–5) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero external assumptions. All paper declarations live in `namespace Papers.arxiv_2409_06866`:

1. **Uniform random systems & asymptotic tuple density (Sections 1–2)**:
   - Normalized counting probability measure `uniformCounting` on discrete finite spaces and uniqueness as the translation-invariant Haar probability measure on finite additive commutative groups (`eq_uniformCounting_of_isProbability_of_add_left_invariant`).
   - Multivariate polynomial zeros (`IsZeroAt`), common solutions (`IsSystemSolution`), solution counts $X_R(M, n, m)$ (`solutionCount`), and solution-count level sets (`solutionLevelSet`).
   - Sample-space conditions `ContainsFunctions` (every map $R^n \to R$ is represented by a polynomial in $V$) and `ExtendsRing` ($K$ is free over $R$ and $1 \in K$), instantiated on the full polynomial ring `⊤`, coordinatewise bounded-degree spaces `MvPolynomial.restrictDegree`, and bounded total-degree spaces `MvPolynomial.restrictTotalDegree`.
   - Total-degree truncations $M_t = M \cap R[\overline{X}_n]_{\le t}$ (`degreeTrunc`), asymptotic tuple density $d_m(A) = \lim_{t \to \infty} |A \cap M_t^m| / |M_t^m|$ (`HasTupleDensity`, `tupleDensity`), and universal evaluation stabilization (`eventually_degreeTruncDensityAt_eval_mem_eq`, showing that every evaluation-determined subset of $M^m$ over a finite commutative ring stabilizes at a uniform degree cutoff $T_0$).

2. **Binomial distribution over finite fields (Section 1 & Section 3 — Theorem 1 & Corollary 3.8)**:
   - Unique polynomial representation in $\mathbb{F}_q[\overline{X}_n]_{\overline{q-1}}$ (`restrictDegreeEvalLinearEquiv`, `existsUnique_mem_restrictDegree_eval_eq`, Lemma 3.1), characterization of the field-vanishing ideal $I = (X_1^q - X_1, \dots, X_n^q - X_n)$ (`fieldVanishingIdeal`, `mem_fieldVanishingIdeal_iff`, Eq. (3)), and congruence criterion for `ContainsFunctions` (`containsFunctions_iff_forall_restrictDegree_exists_sub_mem`, Proposition 3.2).
   - Multi-point evaluation surjectivity (`forall_surjective_multiEvalLinearMap_iff_containsFunctions`, Lemma 3.3), single-point vanishing probability $1/q$ (`uniformCounting_vanishingAt_field_real`, Lemma 3.4), multi-point vanishing fiber cardinality $q^{\dim V - r}$ (`natCard_multiVanishing_eq_pow_of_containsFunctions` and `forall_cast_natCard_multiVanishing_eq_zpow_iff_containsFunctions`, Lemma 3.5), and mutual independence of point-vanishing events (`iIndepSet_vanishingAt_of_containsFunctions`, Corollary 3.6).
   - **Theorem 1** and **Corollary 3.8**: for any subspace $V \subseteq \mathbb{F}_q[\overline{X}_n]$ containing functions, $X_{\mathbb{F}_q}(V, n, m)$ has law $\mathrm{Bin}(q^n, 1/q^m)$ (`ProbabilityTheory.binomial`) when $\dim_{\mathbb{F}_q} V < \infty$ (`hasLaw_solutionCount_binomial`, `uniformCounting_solutionLevelSet_eq_binomial`) and asymptotic tuple density $\mathrm{Bin}(q^n, 1/q^m)(\{r\})$ for arbitrary (including infinite-dimensional) $V$ (`hasTupleDensity_solutionLevelSet_binomial`, `tupleDensity_solutionLevelSet_eq_binomial`), with expectation $q^{n - m}$ ($= 1 \iff n = m$) and variance $q^{n - m}(1 - q^{-m})$ (`integral_solutionCount_field_eq_zpow`, `integral_solutionCount_field_eq_one_iff`, `variance_solutionCount_field_eq`, `sum_mul_tupleDensity_solutionLevelSet_field_eq_zpow`, `sum_sq_sub_mul_tupleDensity_solutionLevelSet_field_eq`).

3. **Non-field impossibility, Poisson limit, and cryptographic benchmark (Section 3, Remark 3.7 & Corollary 3.9; Section 5)**:
   - **Remark 3.7**: over a nontrivial finite commutative ring $R$ with $n \ge 1$, `ContainsFunctions` holds for some $M \subseteq R[\overline{X}_n]$ if and only if $R$ is a field (`exists_containsFunctions_iff_isField`); moreover, for $n \ge 1$ and $m \ge 1$, no submodule $M \subseteq R[\overline{X}_n]$ (finitely or infinitely generated) can realize the binomial law or binomial asymptotic tuple densities $\mathrm{Bin}(|R|^n, 1/|R|^m)$ unless $R$ is a field (`isField_of_hasLaw_solutionCount_binomial`, `isField_of_tupleDensity_solutionLevelSet_eq_binomial`).
   - **Corollary 3.9**: for square systems ($m = n \ge 1$), as the field size $q \to \infty$, the probability or asymptotic tuple density of having $k$ common zeros converges to $(\mathrm{Poisson}(1))(\{k\}) = e^{-1}/k!$ (`ProbabilityTheory.poissonMeasure 1`), formalized for arbitrary finite-field families with $|F_i| \to \infty$ (`tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one`), across all prime powers $q = p^r \to \infty$ via `PrimePowField` (`tendsto_primePowField_tupleDensity_top_solutionLevelSet_poissonMeasure_one`), and across primes $p \to \infty$ via `ZMod p` (`tendsto_zmod_prime_tupleDensity_top_solutionLevelSet_poissonMeasure_one`).
   - **Section 5 benchmark**: for $3$ random polynomials in $\mathbb{F}_{19}[X_1, X_2]$ ($q = 19, n = 2, m = 3$), the probability / asymptotic density of having at most one solution equals $(6858/6859)^{361} + 361 \cdot (1/6859) \cdot (6858/6859)^{360} \in (0.99865, 0.99870)$, rounding to $0.9987$ (`zmod19_atMostOneSolution_prob_eq`, `zmod19_atMostOneSolution_tupleDensity_eq`, `zmod19_atMostOneSolution_approx_09987`).

4. **Expected number of solutions over finite commutative rings (Section 4 — Theorem 2)**:
   - **Lemmas 4.1–4.3**: vanishing fiber cardinality $|R|^{\mathrm{rank}\,K - 1}$ (`natCard_vanishingAt_eq_pow`), point-vanishing probability $1/|R|$ (`uniformCounting_vanishingAt_ring_real`), and asymptotic vanishing density $1/|R|$ (`hasTupleDensity_vanishingAt_ring`).
   - **Theorem 2**: for any finite commutative ring $R$ and any $R$-submodule $K \subseteq R[\overline{X}_n]$ extending $R$ (or more generally with $1 \in K$), the expected number of common solutions of $m$ random polynomials in $K$ equals $|R|^{n - m}$ (and equals $1$ when $n = m$, with $= 1 \iff n = m$ over nontrivial $R$) in both the finitely generated (`integral_solutionCount_ring_eq_zpow`, `integral_solutionCount_ring_eq_one_iff`) and general asymptotic-density (`tendsto_integral_degreeTrunc_solutionCount_eq_zpow`, `sum_mul_tupleDensity_solutionLevelSet_eq_zpow`, `sum_mul_tupleDensity_solutionLevelSet_eq_one_iff`) regimes.

---

## Section-to-Module Mapping

All declarations listed below live in `namespace Papers.arxiv_2409_06866`.

| Source section (`arXiv:2409.06866v2`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1 (Definitions 1.1–1.2, bounded-degree examples) | `Papers/arxiv_2409_06866/Defs.lean` | `IsZeroAt`, `IsSystemSolution`, `solutionCount`, `ContainsFunctions`, `ExtendsRing`, `containsFunctions_restrictDegree`, `containsFunctions_restrictTotalDegree`, `extendsRing_restrictTotalDegree` |
| Section 2 (Eqs. (1) & (2)) | `Papers/arxiv_2409_06866/Defs.lean` | `uniformCounting`, `eq_uniformCounting_of_isProbability_of_add_left_invariant`, `degreeTrunc`, `HasTupleDensity`, `tupleDensity`, `eventually_degreeTruncDensityAt_eval_mem_eq` |
| Section 1 (moments) & Section 3 (Lemmas 3.1–3.5, Prop. 3.2, Cor. 3.6 & 3.8, Theorem 1) | `Papers/arxiv_2409_06866/FiniteField.lean` | `restrictDegreeEvalLinearEquiv`, `fieldVanishingIdeal`, `containsFunctions_iff_forall_restrictDegree_exists_sub_mem`, `forall_surjective_multiEvalLinearMap_iff_containsFunctions`, `forall_cast_natCard_multiVanishing_eq_zpow_iff_containsFunctions`, `iIndepSet_vanishingAt_of_containsFunctions`, `hasLaw_solutionCount_binomial`, `hasTupleDensity_solutionLevelSet_binomial`, `integral_solutionCount_field_eq_zpow`, `variance_solutionCount_field_eq`, `zmod_three_two_two_witness` |
| Section 3 (Remark 3.7, Cor. 3.9) & Section 5 | `Papers/arxiv_2409_06866/Asymptotics.lean` | `nonzeroIndicator`, `exists_containsFunctions_iff_isField`, `isField_of_hasLaw_solutionCount_binomial`, `isField_of_tupleDensity_solutionLevelSet_eq_binomial`, `PrimePowField`, `tendsto_tupleDensity_top_solutionLevelSet_poissonMeasure_one`, `tendsto_primePowField_tupleDensity_top_solutionLevelSet_poissonMeasure_one`, `zmod19_atMostOneSolution_approx_09987`, `galoisField_two_two_witness` |
| Section 4 (Lemmas 4.1–4.3, Theorem 2, Remark 4.4) | `Papers/arxiv_2409_06866/CommRing.lean` | `natCard_vanishingAt_eq_pow`, `uniformCounting_vanishingAt_ring_real`, `hasTupleDensity_vanishingAt_ring`, `integral_solutionCount_ring_eq_zpow`, `integral_solutionCount_ring_eq_one_iff`, `sum_mul_tupleDensity_solutionLevelSet_eq_zpow`, `zmod_four_restrictTotalDegree_two_two_witness`, `zmod_four_top_two_two_witness` |

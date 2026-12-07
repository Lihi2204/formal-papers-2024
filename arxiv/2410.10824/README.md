# Some Structural Aspects of the Ring of Arithmetical Functions: Prime Ideals and Beyond (`arXiv:2410.10824v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Amartya Goswami, Danielle Kleyn, and Kerry Porrill, *"Some structural aspects of the ring of arithmetical functions: prime ideals and beyond"* (`arXiv:2410.10824v2`, staged source `saar.tex` dated `2025-05-04`), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on Mathlib's complex Dirichlet convolution ring `ArithmeticFunction ℂ`.

## Formalization Notes

The notes below record statement discrepancies and convention notes encountered while formalizing Amartya Goswami, Danielle Kleyn, and Kerry Porrill, *"Some structural aspects of the ring of arithmetical functions: prime ideals and beyond"* (`arXiv:2410.10824v2`, staged source `saar.tex` dated `2025-05-04`).

### Statement Discrepancies and Repairs

#### 1. Additivity of $\log$ in Prose Remark (`saar.tex`, line 160)

- **Source statement**: After proving that every additive or completely additive arithmetical function is non-invertible, the prose remark on line 160 states: *"For example, the functions $\Lambda$ and $\log$ are non-invertible, but they are not additive (and hence not completely additive)."*
- **Note**: Von Mangoldt's function $\Lambda$ is indeed non-invertible (`not_isUnit_vonMangoldtComplex`) and not additive (`not_isAdditive_vonMangoldtComplex`, since $\Lambda(2 \cdot 3) = 0 \ne \log 2 + \log 3$), witnessing failure of the converse (`exists_not_isUnit_and_not_isAdditive_complex`). However, the classical logarithmic function $\log(n)$ satisfies $\log(1) = 0$ and $\log(mn) = \log(m) + \log(n)$ for all positive integers $m, n$, and is therefore completely additive (`isCompletelyAdditive_logComplex` and `isAdditive_logComplex` in [`ClassicalFunctions.lean`](Papers/arxiv_2410_10824/ClassicalFunctions.lean)).

#### 2. Range of Norms Realized by Atoms in Lemma 2.11 (`saar.tex`, lines 238–240)

- **Source statement**: *"If $f$ is an atom of $\mathcal{A}$, then $\omega(f)$ may not be an atom in $\mathds{Z}$. In fact, for all $c \in \mathds{N}$, there exists an atom $f \in \mathcal{A}$ such that $\omega(f) = c$."*
- **Counterexamples at $c = 0$ and $c = 1$**:
  - For $c = 0$, $\omega(f) = 0$ implies $f = 0$, which is not irreducible (`not_exists_irreducible_dirichletNormZ_eq_zero`).
  - For $c = 1$, $\omega(f) = 1$ implies $f(1) \ne 0$, so $f$ is a unit and not irreducible (`not_exists_irreducible_dirichletNormZ_eq_one`).
  - Consequently, the universal statement over all $c \in \mathbb{N}$ (and over all positive integers $c > 0$) does not hold (`not_forall_nat_exists_irreducible_dirichletNormZ_eq`, `not_forall_pos_exists_irreducible_dirichletNormZ_eq`).
- **Amended formalization**: Matching the paper's proof cases ($c$ prime or composite), there exists an irreducible element $f \in \mathrm{ArithmeticFunction}\;\mathbb{C}$ with $\omega(f) = c$ if and only if $c \ge 2$ (`exists_irreducible_dirichletNormZ_eq_iff` in [`Structures.lean`](Papers/arxiv_2410_10824/Structures.lean)).

#### 3. Missing Non-Unit Hypothesis $f(1) = 0$ in Proposition 3.1 (`saar.tex`, lines 262–263)

- **Source statement**: *"If $p$ is a prime integer such that $f(p)\neq 0$, then $\langle f \rangle$ is a prime ideal of $\mathcal{A}$."*
- **Counterexample**: Any invertible element $f \in \mathcal{A}^\times$ with $f(p) \ne 0$ generates the unit ideal $\langle f \rangle = \mathcal{A}$, which is not prime. Concretely, Euler's totient $\phi$ satisfies $\phi(1) = 1 \ne 0$ and $\phi(2) = 1 \ne 0$ at the prime $p = 2$, yet $\langle \phi \rangle = \top$ is not a prime ideal (`totient_two_ne_zero_and_not_isPrime_span` and `not_forall_prime_apply_ne_zero_isPrime_span_singleton` in [`Structures.lean`](Papers/arxiv_2410_10824/Structures.lean)).
- **Amended formalization**: As used in the paper's proof (which assumes $f = g * h$ with $g, h \in \mathfrak{m}$, implicitly ruling out $f \notin \mathfrak{m}$), adding the non-unit condition $f(1) = 0$ yields the exact necessary and sufficient characterization: for $p$ prime and $f(p) \ne 0$, $\langle f \rangle$ is a prime ideal if and only if $f(1) = 0$ (`isPrime_span_singleton_of_prime_apply_ne_zero_complex` and `isPrime_span_singleton_iff_apply_one_eq_zero_complex` in [`Structures.lean`](Papers/arxiv_2410_10824/Structures.lean)).

#### 4. Principal Prime Ideals vs. Minimal Prime Ideals in Proposition 3.2 (`saar.tex`, lines 271–295)

- **Source statement**: *"Let $P$ be a principal prime ideal in $\mathcal{A}$. Then $P$ is a minimal prime ideal."*
- **Counterexample**: Because $\mathcal{A} = \mathrm{ArithmeticFunction}\;\mathbb{C}$ is an integral domain, the zero ideal $\{0\} = \bot$ is a prime ideal contained in every prime ideal, so `minimalPrimes (ArithmeticFunction ℂ) = {⊥}` (`minimalPrimes_complex_eq_singleton_bot`). Every nonzero principal prime ideal—such as $P_2 = \langle \delta_2 \rangle$—properly contains $\{0\}$ and is therefore not in `minimalPrimes (ArithmeticFunction ℂ)` (`coprimeVanishingIdeal_two_notMem_minimalPrimes`, `not_forall_mem_minimalPrimes_of_isPrincipal_isPrime`).
- **Amended formalization**: In the paper's proof, the iterated divisibility $h = g_n * f^n$ gives $\omega(h) = \omega(g_n)\,\omega(f)^n$ for every $h \in Q \subsetneq P = \langle f \rangle$; since $\omega(f) \ge 2$, this forces $\omega(h) = 0$, i.e., $h = 0$, which rules out nonzero elements of $Q$ while allowing $Q = \{0\}$. We formalize both the height-one descent theorem (`eq_bot_of_isPrime_lt_of_isPrincipal`: any prime ideal $Q < P$ inside a principal prime ideal $P$ satisfies $Q = \bot$) and the resulting minimality among nonzero prime ideals (`minimal_isPrime_ne_bot_of_isPrincipal` in [`PrimeIdeals.lean`](Papers/arxiv_2410_10824/PrimeIdeals.lean)).

### Conventions and Boundary Guards

- **Convention at $n = 0$**: Section 1 defines arithmetical functions on $\mathbb{N}^+ = \mathbb{N} \setminus \{0\}$. In Mathlib, `ArithmeticFunction R` sets $f(0) = 0$ identically; accordingly, `coprimeVanishingIdeal m` (`mem_coprimeVanishingIdeal_iff_ne_zero`) agrees identically with the paper's definition on $\mathbb{N}^+$, and `gcdFactorIdeal m k` explicitly restricts its vanishing condition to $n \ne 0$.
- **1-indexed prime sequence $\pi_k$ (`saar.tex`, line 535)**: `nthPrimeOne` sets `nthPrimeOne 0 = 0` and `nthPrimeOne k = Nat.nth Nat.Prime (k - 1)` for $k \ge 1$ so $\pi_1 = 2, \pi_2 = 3, \dots$ without natural-subtraction wraparound at $k = 0$.
- **Boundary guard $m \ne 0$ in $P_{m, k} = \{0\}$ (`saar.tex`, line 617)**: For $m = 0$ and $k = 0$, $\zeta(0) = 0 \le 0$ holds, while $P_{0, 0} = P_0 = \mathfrak{m} \ne \{0\}$. `gcdFactorIdeal_eq_bot_of_le` records the implicit positive-integer hypothesis `m ≠ 0` explicitly.

## Source & Attribution

- **Title**: *Some structural aspects of the ring of arithmetical functions: prime ideals and beyond*
- **Author(s)**: Amartya Goswami, Danielle Kleyn, Kerry Porrill
- **Copyright**: Copyright © 2025 Amartya Goswami, Danielle Kleyn, Kerry Porrill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.10824v2 (`arXiv:2410.10824v2`, staged source dated `2025-05-04`); arXiv math.RA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

Every compiled definition, example, remark, lemma, proposition, theorem, and corollary of `saar.tex` (`arXiv:2410.10824v2`, lines 76–618) is formalized inside `namespace Papers.arxiv_2410_10824` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with four statement discrepancies documented and repaired with explicit counterexamples in `## Formalization Notes`.

### Module Structure

- [`Papers/arxiv_2410_10824/ClassicalFunctions.lean`](Papers/arxiv_2410_10824/ClassicalFunctions.lean): Section 1 (lines 76–128) and Example 2.2 (lines 150–152) — the Dirichlet identity $e$ and the ten classical arithmetical functions ($\mu$, $\phi$, $\Lambda$, $\lambda$, $\tau$, $\psi$, $\Omega$, $\zeta = \omega$, $\nu_p$, and $\log$) together with their product/series identities, additivity properties, and invertibility classification.
- [`Papers/arxiv_2410_10824/Structures.lean`](Papers/arxiv_2410_10824/Structures.lean): Section 2 (lines 130–256) and Proposition 3.1 (lines 262–270; plus the composite-norm proposition commented out at lines 564–566 of `saar.tex`) — the unit group $G = \{f \mid f(1) \ne 0\}$, non-invertibility of additive functions, the additive group $\mathrm{Add}(\mathcal{A})$, local ring structure and essential maximal ideal $\mathfrak{m}$, integer-valued minimum-support norm $\omega : \mathcal{A} \to \mathbb{Z}$, descending filtration ideals $I_n$ and non-Artinianity, absence of nontrivial idempotents, atomicity, exact range $c \ge 2$ of norms of irreducibles, principal prime ideals $\langle f \rangle$ at primes, and non-primality of $\omega(f * g)$ for non-units.
- [`Papers/arxiv_2410_10824/CoprimeIdeals.lean`](Papers/arxiv_2410_10824/CoprimeIdeals.lean): Section 3 (lines 260, 299–305, 316–362, 400–522) — primality of $\bot$ and $\mathfrak{m}$, coprime-vanishing prime ideals $P_m$, ideal-sum decomposition $P_m = P_{q_1} + \cdots + P_{q_k}$ (Proposition 3.9), principal generator $\delta_p$ of $P_p$, surjective prime-evaluation generator lower bound (Lemma 3.16), minimal generating set $\{\delta_q \mid q \in m.\mathrm{primeFactors}\}$ of exact minimum cardinality $k$, non-principality of $P_6$, and failure of the Bézout property.
- [`Papers/arxiv_2410_10824/PrimeIdeals.lean`](Papers/arxiv_2410_10824/PrimeIdeals.lean): Section 3 (lines 271–295, 307–314, 323–330, 364–398, 501–514, 524–532) — prime-product sets $\Pi_Q$, prime-closure ideals $J_Q$ and boundary cases $J_{\emptyset} = \mathfrak{m}$ and $J_{\mathcal{P}} = \{0\}$, non-finite generation when $\mathcal{P} \setminus Q$ is infinite, reduction $J_Q = P_m$ when $\mathcal{P} \setminus Q$ is finite, inclusion chain $P_p \le P_m \le J_Q \le J_{\{q\}}$, radical prime-divisor equality criterion $P_{m_1} = P_{m_2}$, and height-one minimality of nonzero principal prime ideals.
- [`Papers/arxiv_2410_10824/Dimension.lean`](Papers/arxiv_2410_10824/Dimension.lean): Section 3 (lines 534–562, plus weakly associated primes commented out at lines 568–574 of `saar.tex`) — $1$-indexed prime sequence $\pi_k$, ascending chain of non-prime ideals $K_n$ and non-Noetherianity, infinite ascending and descending prime-ideal chains and infinite Krull dimension (`ringKrullDim (ArithmeticFunction ℂ) = ⊤`), non-primality of unit principal ideals, infinite generation of $\mathfrak{m}$, and nonemptiness of weakly associated primes $\mathrm{Ass}_{\mathcal{A}}^w(M)$ for nontrivial modules.
- [`Papers/arxiv_2410_10824/SemiprimeIdeals.lean`](Papers/arxiv_2410_10824/SemiprimeIdeals.lean): Section 3 (lines 576–618) — semiprime (radical) ideals $P_{m, k}$ for squarefree $m$, non-primality when $1 \le k < \zeta(m)$, boundary identifications $P_{m, 0} = P_m$ and $P_{m, k} = \bot$ ($k \ge \zeta(m)$, $m \ne 0$), and the joint intended-domain benchmark at $m = 30$.

### Reusable Library Extensions

- `PaperLib.NumberTheory.ArithmeticFunction.DirichletRing`: general commutative-algebraic and factorization API for `ArithmeticFunction R` (evaluation-at-$1$ homomorphisms, additive subgroups, Cashwell–Everett minimum-support norm `minSupport`, local ring and essential maximal ideal over domains, norm filtration ideals and non-Artinianity, `WfDvdMonoid` and atomicity over fields, norms of irreducibles, and Weierstrass division at prime generators).
- `PaperLib.RingTheory.Support.WeaklyAssociated`: Bourbaki / Stacks Project Tag 0546 weakly associated primes `Submodule.weaklyAssociatedPrimes` and `weaklyAssociatedPrimes` over arbitrary commutative semirings and rings, unconditional nonemptiness, Zariski support stratification, left-exactness sequences, and a non-Noetherian Boolean separation witness.

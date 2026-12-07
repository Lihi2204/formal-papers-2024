# Formalization of `arXiv:2401.10069v1`: *A Second Note on Homological Systems*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source: Jesús Efrén Pérez Terrazas and Luis Fernando Tzec Poot, *A second note on homological systems*, `arXiv:2401.10069v1` (`main.tex`).

Three compiled statements in `arXiv:2401.10069v1` omit a hypothesis needed at their stated generality. Each item below records the exact compiled location, a machine-checked counterexample satisfying the stated assumptions, and the sharp amended statement formalized in `Papers/arxiv-2401.10069/`.

---

### 1. Divisor-Inversion Order Reversal in Example 2.4 (`main.tex` lines 194–204)

- **Source statement**: For divisibility-incomparable positive integers $n, m$ with $q(m) < q(n)$ (where $q$ counts prime factors with multiplicity), $d = \gcd(n, m)$, $n = n' d$, and $m = m' d$ with $\gcd(n', m') = 1$, the map $i(a) = a$ if $m' \nmid a$ and $i(a) = n' a$ if $m' \mid a$ is injective and pulls back any lexicographic divisibility order of Example 2.3 to a linear extension $\preceq$ of divisibility satisfying both $n' \prec m'$ and $n \prec m$.
- **Note**: While $i$ is always injective, preserves divisibility, and satisfies $n' \prec m'$, the conclusion $n \prec m$ requires $m' \nmid n$ (equivalently $m' \nmid d$, since $\gcd(n', m') = 1$). Whenever $m' \mid d$, one has $m' \mid n' d = n$ as well as $m' \mid m$, so $i(n) = n' n$ and $i(m) = n' m$, giving $q(i(m)) = q(n') + q(m) < q(n') + q(n) = q(i(n))$ and therefore $m \prec n$ rather than $n \prec m$.
- **Counterexample (`Papers.arxiv_2401_10069.inverterOrder_counterexample` in `Preorders.lean`)**: Take $n = 12$ and $m = 9$. Then $12 \nmid 9$, $9 \nmid 12$, $q(9) = 2 < 3 = q(12)$, $d = \gcd(12, 9) = 3$, $n' = 4$, $m' = 3$, and $\gcd(4, 3) = 1$, but $m' = 3 \mid 3 = d$, so $i(12) = 48$ ($q = 5$) and $i(9) = 36$ ($q = 4$), yielding $9 \prec 12$ in every induced order.
- **Adjusted formulation (`Papers.arxiv_2401_10069.inverterOrder_lt_pair_of_not_dvd` in `Preorders.lean`)**: Under the additional condition $\neg (m' \mid d)$, both $n' \prec m'$ and $n \prec m$ hold for every choice of fiber linear orders.

---

### 2. Finite Presentation vs. Finite Generation for $\mathrm{Ext}^n$ Direct-Sum Commutation (`HS2`, `main.tex` lines 219–222; Lemma 2.13, `main.tex` lines 313–333)

- **Source statement**: Working over an arbitrary ring $R$ (`main.tex` line 210), axiom HS2 assumes only that each $\Delta_\omega$ is a finitely generated $R$-module, and Lemma 2.13 asserts that whenever each $A_i$ is a finitely generated $R$-module,
  $$\mathrm{Ext}^n_R\Bigl(\bigoplus_{i \in I} A_i^{(S_i)},\, \bigoplus_{j \in J} B_j^{(T_j)}\Bigr) \cong \prod_{i \in I} \Bigl[\bigoplus_{j \in J} \mathrm{Ext}^n_R(A_i, B_j)^{(T_j)}\Bigr]^{S_i}$$
  for all $n \in \mathbb{N}$ and arbitrary index sets $S_i, T_j$ (used at $n = 1$ in Proposition 2.14 and ordered $\widetilde{\Delta}$-filtrations).
- **Note**: Over left Noetherian rings (and in particular over Artin algebras), every finitely generated module is finitely presented and $n$-pseudocoherent for all $n \in \mathbb{N}$, so Lemma 2.13 and HS2 hold verbatim as stated (`ext_doubleBlockDirectSum_addEquiv_of_noetherian`, `HomologicalSystem.ofNoetherian`). Over an arbitrary non-Noetherian ring $R$, however, finite generation suffices at $n = 0$ (`Hom`), whereas commuting $\mathrm{Ext}^1_R(A_i, -)$ with infinite direct sums requires finite presentation of $A_i$ (and $n$-pseudocoherence for general $n$).
- **Counterexample (`Papers.arxiv_2401_10069.blockExtOne_finite_not_finitePresentation_counterexample` in `BlockDirectSum.lean`, using `CategoryTheory.Abelian.Ext.finite_not_finitePresentation_ext_one_counterexample` in `PaperLib/Algebra/Homology/ExtDirectSum.lean`)**: Let $R \subset \prod_{n \in \mathbb{N}} \mathbb{Z}/2\mathbb{Z}$ be the commutative ring of eventually constant binary sequences, $I_{\mathrm{fin}} \triangleleft R$ the ideal of finitely supported sequences, $A_* = R / I_{\mathrm{fin}}$ (cyclic, hence finitely generated), and $B_j \cong \mathbb{Z}/2\mathbb{Z}$ ($j \in \mathbb{N}$) the coordinate evaluation modules. Then $\mathrm{Ext}^1_R(A_*, B_j) = 0$ for every $j \in \mathbb{N}$, yet $\mathrm{Ext}^1_R(A_*, \bigoplus_{j \in \mathbb{N}} B_j) \neq 0$.
- **Formalization**: `HomologicalSystem` in `HomologicalSystems.lean` assumes `[Module.FinitePresentation R (Δ ω)]` in HS2 (with `HomologicalSystem.ofNoetherian` recovering the finite-generation constructor over left Noetherian rings), and `BlockDirectSum.lean` establishes Lemma 2.13 for $n = 0$ under finite generation, for $n = 1$ under finite presentation, for arbitrary $n$ under $n$-pseudocoherence (`TauCeti.Huber.IsPseudoCoherentOver`), and for arbitrary $n$ under finite generation when `[IsNoetherianRing R]`.

---

### 3. Simple Modules vs. Standard Modules over Quasi-Hereditary Algebras in Example 2.10 (`main.tex` lines 290–291)

- **Source statement**: For a quasi-hereditary algebra $\Lambda$ and a complete irredundant list $\Delta = \{S_1, \dots, S_m\}$ of representatives of isomorphism classes of simple $\Lambda$-modules, there exists a total order $\le$ on $\Omega = \{1, \dots, m\}$ such that $(\Delta; \Omega, \le)$ is a b-homological system.
- **Note**: For a general quasi-hereditary algebra $\Lambda$, the *standard modules* $\{\Delta(1), \dots, \Delta(m)\}$ form a b-homological system with respect to the defining weight order (see Dlab–Ringel [DR]), whereas the *simple modules* $\{S_1, \dots, S_m\}$ satisfy axiom HS4 ($\mathrm{Ext}^1_\Lambda(S_i, S_j) \neq 0 \implies i < j$) for some preorder or total order if and only if the $\mathrm{Ext}^1$-quiver of $\Lambda$ is acyclic (i.e. $\Lambda$ is directed).
- **Counterexample (`Papers.arxiv_2401_10069.isQuasiHereditary_auslanderQ2`, `no_preorder_homologicalSystem_auslanderQ2`, `no_homologicalSystem_simples_auslanderQ2`, and `no_homologicalSystem_complete_simples_auslanderQ2` in `Examples.lean`)**: Let `AuslanderQ2` be the 5-dimensional $\mathbb{Q}$-subalgebra of lower-triangular $3 \times 3$ matrices with equal $(0, 0)$ and $(2, 2)$ entries (isomorphic to the Auslander algebra of $\mathbb{Q}[x]/(x^2)$). It is a quasi-hereditary Artin $\mathbb{Q}$-algebra (`isQuasiHereditary_auslanderQ2`) with exactly two isomorphism classes of simple modules $S_0, S_1$ (`auslander_simple_exhaustive`), yet both $\mathrm{Ext}^1(S_0, S_1) \neq 0$ and $\mathrm{Ext}^1(S_1, S_0) \neq 0$, so no preorder on $\{1, 2\}$ makes $(\{S_0, S_1\}; \{1, 2\}, \le)$ satisfy HS4.
- **Adjusted formulation (`Papers.arxiv_2401_10069.exists_totalOrder_simples_homologicalSystem_iff` and `utSimplesHomologicalSystem` in `Examples.lean`)**: A finite irredundant family of finitely presented simple modules admits a total order forming a `HomologicalSystem` if and only if its `Ext¹`-relation has no directed cycles; this holds in particular for directed quasi-hereditary algebras such as upper-triangular $2 \times 2$ matrices (`UpperTriangular2`).

## Source & Attribution

- **Title**: *A second note on homological systems*
- **Author(s)**: Jesús Efrén Pérez Terrazas, Luis Fernando Tzec Poot
- **Copyright**: Copyright © 2024 Jesús Efrén Pérez Terrazas, Luis Fernando Tzec Poot (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.10069 (`arXiv:2401.10069v1`, submitted 2024-01-18; arXiv `math.RT` (2024);)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv-2401.10069.lean` and `Papers/arxiv-2401.10069/*.lean`) and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the mathematical content of `arXiv:2401.10069v1` in Lean 4 (`v4.36.0`, `module` system) inside `namespace Papers.arxiv_2401_10069` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero `megatheorem` axioms, and zero open-conjecture hypotheses:

- **Preorders, antisymmetrization quotients, Szpilrajn linear extensions, and divisibility linearizations** (Lemmas 2.1 and 2.2, Examples 2.3 and 2.4), including the repaired divisor-inversion theorem under `¬ (m' ∣ d)` and the `(n, m) = (12, 9)` counterexample to the unguarded claim.
- **b-Homological systems and total-order reformulation** (Definition 2.5 (HS1–HS4) and Remark 2.6), incorporating the sharp finite-presentation hypothesis `[Module.FinitePresentation R (Δ ω)]` in HS2 over general rings together with the finite-generation constructor `HomologicalSystem.ofNoetherian` over left Noetherian rings.
- **Extended $\Delta$-filtered modules $\widetilde{\mathcal{F}}(\Delta)$ and slim refinements** (Definition 2.7 of $\widetilde{\mathcal{F}}(\Delta)$, slim $\widetilde{\Delta}$-filtrations, cardinalities $\ell_\omega$, and Remark 2.8).
- **Examples of b-homological systems**:
  - Complete irredundant lists of indecomposable projective modules over left Artinian rings, where $\widetilde{\mathcal{F}}(\Delta)$ coincides with the full subcategory of projective modules (Example 2.9).
  - Simple modules and quasi-hereditary algebras: the exact `Ext¹`-quiver acyclicity characterization (`exists_totalOrder_simples_homologicalSystem_iff`), the 5-dimensional quasi-hereditary counterexample `AuslanderQ2` whose simple modules admit no preorder satisfying HS4, and the positive quasi-hereditary witness `UpperTriangular2` (Example 2.10).
  - Infinite b-homological systems `(Δ; Ω, ≤)` of arbitrary infinite cardinality `κ` (`infiniteHomologicalSystem`, `exists_infinite_homologicalSystem_of_cardinal`, `natInfiniteHomologicalSystem`, Example 2.11).
- **Direct-sum `Hom`/`Ext` commutation, arrangement of slim filtrations, ordered $\widetilde{\Delta}$-filtrations, and well-definedness of $\ell_\omega(M)$** (Definition 2.12 (order vector), Lemma 2.13, Proposition 2.14, Definition 2.15, Lemma 2.16, Proposition 2.17, and Corollary 2.18), backed by general `Extⁿ` direct-sum commutation in `PaperLib.Algebra.Homology.ExtDirectSum` and infinite Krull–Schmidt–Azumaya cardinal uniqueness in `PaperLib.RingTheory.KrullSchmidt.InfiniteDirectSum`.
- **Closure of $\widetilde{\mathcal{F}}(\Delta)$ under direct summands** (Lemma 2.19, trace submodules $\mathrm{tr}_L(N)$, and Corollary 2.20), backed by full proofs under standard Lean axioms of Kaplansky's decomposition lemma and the Crawley–Jónsson–Warfield theorem in `PaperLib.RingTheory.KrullSchmidt.CrawleyJonssonWarfield`, together with a concrete non-commutative infinite-dimensional witness (`tri2QWitness_closed_summands`).

See `## Formalization Notes` for the three statement discrepancies in `arXiv:2401.10069v1` and their verified counterexamples and adjusted formulations.

## Module Mapping

| Source Item (`main.tex`) | Mathematical Content | Lean Module |
|:--- |:--- |:--- |
| §2 Lemmas 2.1, 2.2; Examples 2.3, 2.4 | Preorder antisymmetrization quotients, Szpilrajn linear extensions, prime-factor lexicographic orders on `ℕ+`, divisor-inversion map, repaired reversal theorem, and `(12, 9)` counterexample | [`Preorders.lean`](Papers/arxiv_2401_10069/Preorders.lean) |
| §2 Definition 2.5 (HS1–HS4), Remark 2.6 | `HomologicalSystem`, left-Noetherian constructor `HomologicalSystem.ofNoetherian`, equivalence of HS3/HS4 with HS3'/HS4' over all linear extensions | [`HomologicalSystems.lean`](Papers/arxiv_2401_10069/HomologicalSystems.lean) |
| §2 Definition 2.7 ($\widetilde{\mathcal{F}}(\Delta)$, slim $\widetilde{\Delta}$-filtrations, $\ell_\omega$), Remark 2.8 | `ExtendedDeltaFiltration`, `SlimExtendedDeltaFiltration`, `IsExtendedDeltaFiltered`, closure under zero/isomorphisms/extensions, slim refinement preserving $\ell_\omega$ | [`Filtrations.lean`](Papers/arxiv_2401_10069/Filtrations.lean) |
| §2 Examples 2.9, 2.10 | Indecomposable projectives over left Artinian rings (`ℱ̃(Δ) = Proj`); heredity ideals, quasi-hereditary algebras, `Ext¹`-acyclicity characterization for simples, `AuslanderQ2` counterexample, and `UpperTriangular2` witness | [`Examples.lean`](Papers/arxiv_2401_10069/Examples.lean) |
| §2 Example 2.11 | Infinite b-homological systems `(Δ; Ω, ≤)` of arbitrary infinite cardinality `κ` over `CofiniteConstRat Ω` and countable witness on `ℕ` | [`InfiniteExamples.lean`](Papers/arxiv_2401_10069/InfiniteExamples.lean) |
| §2 Lemma 2.13 and splitting/Azumaya glue | Block direct-sum `Hom`/`Extⁿ` commutation under finite generation, finite presentation, $n$-pseudocoherence, and Noetherian hypotheses, non-finitely-presented `Ext¹` counterexample, `Ext¹ = 0` subquotient swapping, and Azumaya block cardinal uniqueness | [`BlockDirectSum.lean`](Papers/arxiv_2401_10069/BlockDirectSum.lean) |
| §2 Def. 2.12 (order vector $h(\underline{F})$), Prop. 2.14, Def. 2.15, Lemma 2.16, Prop. 2.17, Cor. 2.18 | Descending rearrangement of slim filtrations, `OrderedExtendedDeltaFiltration`, morphism restriction out of the bottom slice, existence and uniqueness of ordered filtrations, invariance and exact-sequence additivity of $\ell_\omega(M)$ | [`Arrangement.lean`](Papers/arxiv_2401_10069/Arrangement.lean) |
| §2 Lemma 2.19, trace $\mathrm{tr}_L(N)$, Cor. 2.20 | Crawley–Jónsson–Warfield / Azumaya direct-summand decomposition and multiplicity additivity, trace additivity on direct sums, closure of $\widetilde{\mathcal{F}}(\Delta)$ under direct summands, and `Tri2Q` infinite-rank witness | [`DirectSummands.lean`](Papers/arxiv_2401_10069/DirectSummands.lean) |
| Umbrella re-export | Re-exports all eight paper modules | [`Papers/arxiv-2401.10069.lean`](Papers/arxiv_2401_10069/) |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2401_10069'
lake exe axioms --module 'Papers.arxiv_2401_10069'
```

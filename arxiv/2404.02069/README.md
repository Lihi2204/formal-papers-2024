# Formalization of `arXiv:2404.02069`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Alexander Levin, *Multivariate Bernstein-type Polynomials of Finitely Generated $D$-Modules*, `arXiv:2404.02069` (`v1`, 2024-04-02; `main.tex`, compiled lines 1–658).

All definitions, intermediate constructions, theorems, propositions, algorithms, and examples in the paper are formally proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Multivariate Bernstein-type Polynomials of Finitely Generated D-Modules*
- **Author(s)**: Alexander Levin
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2404.02069 (`arXiv:2404.02069v1`); arXiv math.AC (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axioms**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
- **Canonical carriers**: Built on Mathlib, TauCeti, and reusable `PaperLib` infrastructure (`WeylAlgebra`, `Algebra.Filtration`, `WeylAlgebra.bernsteinFiltration`, `WeylAlgebra.IsHolonomic`, `MvPolynomial.IsNumericalPoly` in `PaperLib.RingTheory.MvPolynomial.NumericalPolynomial`, and `Order.dimensionPoly`/`Order.dimensionPolyIE` in `PaperLib.Order.WellQuasiOrder.DimensionPolynomial`).
- **Errata**: Four compiled statement/proof discrepancies identified during formalization—all repaired with explicit compiling counterexamples and proved repairs—are documented in [Formalization Notes](#formalization-notes).
- **Standing assumptions**: In accordance with Section 2 (`main.tex:92`), results depending on commutator/Joseph rank bounds or holonomicity (`thm_2_1_ii`, `thm_2_1_iii`, `thm_2_2_i`–`thm_2_2_iii`, `thm_4_2_ii`, `thm_4_2_iii`, `ex45_bernstein_invariants`) carry explicit `[Field K] [CharZero K]` hypotheses; purely combinatorial/PBW/Gröbner results (`linearIndependent_freeWeylEval_avoidingTermsU`, `span_freeWeylEval_avoidingTermsU`, `stdMultiFiltBasis`, `finrank_stdMultiFilt_eq_ncard_avoidingTermsU`, `thm_4_2_i`, `thm_4_4`, `ex45_isMultiGrobnerBasis`, `multiDimPoly_ex45Cyclic`, `ex45_bernsteinPoly`) hold over arbitrary `[CommRing K]` or `[Field K]`.

## Module Map

| File | Contents |
| :--- | :--- |
| [`Papers/arxiv_2404_02069.lean`](Papers/arxiv_2404_02069/) | Root export umbrella for all 6 paper modules |
| [`Basic.lean`](Papers/arxiv_2404_02069/Basic.lean) | Weyl monomials, partitioned filtration `weylMultiFilt`, `IsMultiFiltration` / `IsExcellentMultiFiltration` (`Def 3.1`), PBW drop, monomial orders `<_i` |
| [`FreeModule.lean`](Papers/arxiv_2404_02069/FreeModule.lean) | Free `WeylAlgebra` modules `FreeWeyl`, `Term`, `leader` (`Def 3.2`), `IsMultiReducedFor` (`Def 3.3`), `rhoMap`, `IsMultiGrobnerBasis` (`Def 3.4`), Dickson existence (`Rem 3.5`) |
| [`GrobnerBasis.lean`](Papers/arxiv_2404_02069/GrobnerBasis.lean) | Multi-reduction chains, generalized division (`Alg 1`), `sPoly`, `prop_3_6_i`–`ii`, `prop_3_7`, `Example 3.8` |
| [`DimensionCounting.lean`](Papers/arxiv_2404_02069/DimensionCounting.lean) | Bridges for `Thm 2.4` / `Thm 2.5` / `Thm 2.7` / `Rem 2.8`, avoiding-term IE polynomial `dimPolyU`, Joseph map `josephMultiMap_injective`, and `V'_r` counterexample |
| [`BernsteinPolynomial.lean`](Papers/arxiv_2404_02069/BernsteinPolynomial.lean) | Basis theorem (`linearIndependent_freeWeylEval_avoidingTermsU`, `stdMultiFiltBasis`, `finrank_stdMultiFilt_eq_ncard_avoidingTermsU`), multivariate polynomial `multiDimPoly` (`thm_4_2_i`–`iii`, `Def 4.3`), univariate Bernstein invariants (`thm_2_1_i`–`iii`) |
| [`BernsteinInvariants.lean`](Papers/arxiv_2404_02069/BernsteinInvariants.lean) | Holonomic exactness/finite-length/bound (`thm_2_2_i`–`iii`), generator-independent invariants (`thm_4_4`), `Example 4.5`, and counterexamples for Errata #1, #3, #4 |

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 2.1 (`114–128`) | `bernsteinPoly`, `bernsteinDim`, `bernsteinMult`, `thm_2_1_i`, `thm_2_1_ii`, `thm_2_1_iii`, `isHolonomic_iff_bernsteinDim_eq` | `BernsteinPolynomial.lean` |
| Theorem 2.2 (`133–145`) | `bernsteinMult_add_of_shortExact`, `thm_2_2_i`, `thm_2_2_ii` (repaired), `thm_2_2_iii`, `erratum1_chain_length_counterexample` | `BernsteinInvariants.lean` |
| Definition 2.3 (`159–161`) | `MvPolynomial.IsNumericalPoly` | `PaperLib` (`NumericalPolynomial.lean`) |
| Theorem 2.4 (`168–175`) | `canonical_numericalPoly_rep` | `DimensionCounting.lean` |
| Theorem 2.5 & Definition 2.6 (`187–209`) | `Order.dimensionPoly`, `avoidingCount_dimPoly_props` | `PaperLib` / `DimensionCounting.lean` |
| Theorem 2.7 & Remark 2.8 (`211–221`) | `Order.dimensionPolyIE`, `avoidingCount_dimPoly_IE` | `PaperLib` / `DimensionCounting.lean` |
| Partitioned filtration & Definition 3.1 (`225–271`) | `weylMultiFilt`, `finrank_weylMultiFilt`, `IsMultiFiltration`, `IsExcellentMultiFiltration`, `stdMultiFilt` | `Basic.lean` |
| Monomial orders & division (`275–293`) | `monLT`, `monDivides`, `monQuo`, `monLcm`, `pbwBasis_mul_sub_monMul_mem_span` | `Basic.lean` |
| Free terms, Definitions 3.2–3.4, Remark 3.5 (`295–332`) | `FreeWeyl`, `Term`, `leader`, `leadingCoeff`, `IsMultiReducedFor`, `rhoMap`, `IsMultiGrobnerBasis`, `exists_isMultiGrobnerBasis` | `FreeModule.lean` |
| Algorithm 1 (`346–382`) | `MultiReduceOneStep`, `MultiReduce`, `multiReduceAlgFrom`, `multiReduceAlg`, `multiReduceAlg_eq`, `multiReduceAlg_multiReduce`, `multiReduceAlg_isMultiReducedSet` | `GrobnerBasis.lean` |
| S-polynomials & Propositions 3.6–3.7 (`384–404`) | `sPoly`, `prop_3_6_i`, `prop_3_6_ii`, `prop_3_7`, `isMultiGrobnerBasis_of_sPoly_desc` | `GrobnerBasis.lean` |
| Example 3.8 (`407–420`) | `ex38_sPoly_one_eq`, `ex38_sPoly_zero_eq`, `ex38_isMultiGrobnerBasisFrom_one`, `ex38_isMultiGrobnerBasis`, `ex38_isMultiReducedFor_zero_singleton` | `GrobnerBasis.lean` |
| Theorem 4.1 (`430–450`) | `freeWeylEval`, `stdMultiFiltBasis`, `finrank_stdMultiFilt_eq_ncard_avoidingTermsU` | `BernsteinPolynomial.lean` |
| Theorem 4.2 & Definition 4.3 (`452–514`) | `multiDimPoly`, `multiDimPoly_unique`, `dimPolyU`, `josephMultiMap_injective`, `thm_4_2_i`, `thm_4_2_ii`, `thm_4_2_iii`, `not_exists_linear_comb_levinPhi` | `DimensionCounting.lean` / `BernsteinPolynomial.lean` |
| Theorem 4.4 (`520–555`) | `canonCoeffs`, `canonSupport`, `permLexMaxSet`, `thm_4_4` (repaired), `erratum3_blockCard_upperBound_counterexample`, `erratum3_proof_gap_witness` | `BernsteinInvariants.lean` |
| Example 4.5 (`562–580`) | `Ex45Mod`, `ex45Cyclic`, `ex45_isMultiGrobnerBasis`, `multiDimPoly_ex45Cyclic`, `ex45_homogeneousComponent_three`, `ex45_multiDimPoly_totalDegree_eq_three`, `ex45_bernsteinPoly`, `ex45_bernstein_invariants` | `BernsteinInvariants.lean` |

## Formalization Notes

Formalized source: Alexander Levin, *Multivariate Bernstein-type Polynomials of Finitely Generated $D$-Modules*, `arXiv:2404.02069` (`v1`, 2024-04-02; `main.tex`, compiled lines 1–658).

All four discrepancies below are accompanied by compiling counterexamples on the paper's canonical `WeylAlgebra` / `FreeWeyl` / `MvPolynomial` carriers and by formal proofs of the repaired statements under standard Lean axioms.

---

### 1. Theorem 2.2(ii): Strict chain length vs. term count (`main.tex:139`)

- **Compiled statement**: *"every strictly increasing sequence of $A_n(K)$-modules contains at most $e(M)$ terms."*
- **Discrepancy**: A strictly ascending chain $N_0 \subsetneq N_1 \subsetneq \dots \subsetneq N_r$ of $A_n(K)$-submodules of a holonomic module $M$ has at most $e(M)$ *strict inclusions* ($r \le e(M)$), hence up to $e(M) + 1$ *terms* ($N_0, \dots, N_r$). Since $M / N_{i}$ is nontrivial with multiplicity $\ge 1$ for each strict step, $e(M)$ bounds the number of quotients $N_{i+1}/N_i$, not the number of submodules in the chain. (In addition, "$A_n(K)$-modules" refers to $A_n(K)$-submodules of $M$.)
- **Counterexample (`BernsteinInvariants.lean`)**: `erratum1_mvPolynomial_bernsteinMult_eq_one` proves that the holonomic polynomial module $M = \mathbb{Q}[x_0]$ (`MvPolynomial (Fin 1) ℚ`) over $A_1(\mathbb{Q})$ has $e(M) = 1$, and `erratum1_chain_length_counterexample` constructs the strictly ascending chain `![⊥, ⊤] : Fin 2 → Submodule (WeylAlgebra ℚ (Fin 1)) (MvPolynomial (Fin 1) ℚ)` containing $2 > 1$ terms.
- **Repair**: `thm_2_2_ii` proves that every holonomic module $M$ is Noetherian and Artinian and every strictly ascending chain `N : Fin (r + 1) → Submodule (WeylAlgebra K σ) M` satisfies `r ≤ bernsteinMult K σ M` (at most $e(M)$ strict steps, i.e., at most $e(M) + 1$ terms).

---

### 2. Proof of Theorem 4.2: Counting $\mathrm{Card}\,V'_{r_1,\dots,r_p}$ by single-generator inclusion–exclusion (`main.tex:478–493`)

- **Compiled proof step**: The proof defines $V_{j; k_1,\dots,k_s}(r_1,\dots,r_p)$ for each single generator $g_j \in G$ and asserts that $\mathrm{Card}\,V'_{r_1,\dots,r_p}$ is an alternating sum over $j$ and $k_1 < \dots < k_s$ of $\mathrm{Card}\,V_{j; k_1,\dots,k_s}(r_1,\dots,r_p) = \phi_{j; k_1,\dots,k_s}(r_1,\dots,r_p)$.
- **Discrepancy**: With $d \ge 2$ generators $g_1, \dots, g_d$, membership in $V'_r$ requires that *every* $g \in G$ dividing $u$ violates at least one block bound $r_k$ ($k \ge 2$), rather than membership in a union of single-generator sets $V_{j; k_1,\dots,k_s}(r)$: a term divisible by $u_{g_1}^{(1)}$ that lies in $V_{1; \{2\}}(r)$ (written `levinVSet ℚ cePart ceG₁_ne_zero {1} r` in 0-based `Fin 2` indexing) may still be divisible by $u_{g_2}^{(1)}$ and $(<_1,\dots,<_p)$-reducible by $g_2$, so it is excluded from $V'_r$.
- **Counterexample (`DimensionCounting.lean`)**: For $n = 3$, $p = 2$, partition `cePart = ![0, 1, 1]`, free rank $m = 1$, and generalized Gröbner basis `ceG = {ceG₁, ceG₂}` with `ceG₁ = (x₀ + x₁) e₀` and `ceG₂ = x₂ e₀` (`ceG_isMultiGrobnerBasis`):
  - `avoidingTermsVPrime_ceG_ssubset_union` and `ncard_avoidingTermsVPrime_ceG_lt_union` prove that `avoidingTermsVPrime ℚ cePart 1 ceG r` is strictly contained in `levinVSet ℚ cePart ceG₁_ne_zero {1} r ∪ levinVSet ℚ cePart ceG₂_ne_zero {1} r` for all $r \ge (1, 1)$ (witnessed by `ceWitnessTerm r`).
  - `ceG_eval_mismatch` establishes exact evaluation mismatches between the true counting polynomial `dimPolyVPrime` and the single-generator formula `levinSingleSum` ($3 \neq 4$ at $(1,1)$, $6 \neq 10$ at $(1,2)$, $9 \neq 12$ at $(2,1)$).
  - `ceG_totalDegree_mismatch` proves `(dimPolyVPrime ℚ cePart 1 ceG).totalDegree = 4` whereas `(levinSingleSum ℚ cePart ceG).totalDegree = 5`.
  - `not_exists_linear_comb_levinPhi` proves that no $\mathbb{Q}$-linear combination of the polynomials `levinPhi` ($\phi_{j; k_1,\dots,k_s}$) equals `dimPolyVPrime ℚ cePart 1 ceG`.
- **Repair**: `DimensionCounting.lean` and `BernsteinPolynomial.lean` count $U_r = V_r \cup V'_r$ directly by inclusion–exclusion over subsets $S \subseteq \mathrm{componentGen}(G, e)$ using `lcmMon` and `shiftBound` (`dimPolyU`), establishing `exists_forall_ge_ncard_avoidingTermsU_eq_eval`, `multiDimPoly_eq_dimPolyU`, and all three parts of Theorem 4.2 (`thm_4_2_i`, `thm_4_2_ii`, `thm_4_2_iii`).

---

### 3. Theorem 4.4: Summation upper bound and degree-$d$ interior coefficients (`main.tex:530–555`)

- **3(a) Compiled statement (`main.tex:532–534`)**: Theorem 4.4 writes the canonical representation of $\phi_M(t_1,\dots,t_p)$ with summation limits $0 \le i_k \le n_k$ and defines $S(\phi_M) = \{(i_1,\dots,i_p) \mid 0 \le i_k \le n_k \text{ and } a_{i_1\dots i_p} \neq 0\}$, instead of the bound $2n_k$ proved in Theorem 4.2(ii) (`main.tex:463`).
  - **Counterexample (`BernsteinInvariants.lean`)**: `erratum3_blockCard_upperBound_counterexample` takes the free cyclic $A_1(\mathbb{Q})$-module ($p = 1$, `n₀ = Order.blockCard id 0 = 1`) and proves `multiDimPoly ℚ id ![1] = Ring.choose (MvPolynomial.X 0 + 2) 2`, whose coordinate degree is $2 > 1$ and whose canonical coefficient at index `![2]` is `canonCoeffs ℚ id ![1] ![2] = 1 ≠ 0`.
- **3(b) Compiled proof (`main.tex:553–554`)**: To prove invariance of all coefficients of terms of total degree $d = \deg \phi_M$, the proof compares only the $<_\pi$-maximal monomials of total degree $d$ across the $p!$ coordinate permutations $\pi \in S_p$.
  - **Discrepancy**: For $p \ge 2$ and $d \ge 2$, the $<_\pi$-maximal monomials of total degree $d$ only detect the extreme vertices of the degree-$d$ simplex and leave interior degree-$d$ monomials undetermined.
  - **Witness (`BernsteinInvariants.lean`)**: `erratum3_proof_gap_witness` exhibits $P(t_0, t_1) = t_0^2 + t_0 t_1 + t_1^2$ and $Q(t_0, t_1) = t_0^2 + 2 t_0 t_1 + t_1^2$, both of total degree $2$, sharing the exact same $<_\pi$-maximal monomial and coefficient for every $\pi \in \mathrm{Perm}(\mathrm{Fin}\,2)$, yet satisfying `P.homogeneousComponent 2 ≠ Q.homogeneousComponent 2`.
- **Repair**: `canonCoeffs` and `canonSupport` use the full `2 * Order.blockCard part j` range (`2n_k`), and `thm_4_4` proves generator-independence of `totalDegree`, `a_{2n_1,…,2n_p}`, `permLexMaxSet (canonSupport ...)`, its coefficients, and the entire degree-$d$ homogeneous component via asymptotic ray scaling (`MvPolynomial.totalDegree_eq_and_homogeneousComponent_eq_of_eventually_shift_le`).

---

### 4. Example 4.5: Total degree of $\phi_M(t_1, t_2)$ (`main.tex:578`)

- **Compiled statement**: *"At the same time, the dimension polynomial $\phi_M(t_1, t_2)$, according to Theorem 4.4, carries three such invariants, its total degree 4, $\alpha$, and $\gamma$."*
- **Discrepancy**: Earlier on `main.tex:571`, Example 4.5 expands
  $$\phi_M(t_1, t_2) = \binom{t_1 + 2}{2}\binom{t_2 + 2}{2} - \binom{t_1 + 2 - \alpha}{2}\binom{t_2 + 2 - \gamma}{2} = \frac{1}{2}\gamma t_1^2 t_2 + \frac{1}{2}\alpha t_1 t_2^2 + o(t_1, t_2),$$
  where the degree-$4$ term $\frac{1}{4}t_1^2 t_2^2$ cancels identically, leaving total degree $3$ whenever $\gamma > \beta \ge 0$ (and $\le 2$ if $\alpha = \gamma = 0$, which is excluded by $\gamma > \beta \ge 0$). The total degree invariant of $\phi_M$ is therefore $3$, not $4$.
- **Formal verification (`BernsteinInvariants.lean`)**: For every field $K$ and all $\alpha, \beta, \gamma \in \mathbb{N}$ with $\beta < \gamma$, `ex45_homogeneousComponent_three` establishes the exact degree-$3$ homogeneous component $\frac{\gamma}{2} t_0^2 t_1 + \frac{\alpha}{2} t_0 t_1^2$, and `ex45_multiDimPoly_totalDegree_eq_three` proves `(multiDimPoly K id (ex45Cyclic K α β γ)).totalDegree = 3`.

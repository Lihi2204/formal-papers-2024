# Limited Type Subsets of Locally Convex Spaces (`arXiv:2403.02016v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Saak Gabriyelyan**, *Limited type subsets of locally convex spaces*,
`arXiv:2403.02016v1`.

## Formalization Notes

### Statement Discrepancies and Formalization Notes (`arXiv:2403.02016v1`)

This file records three repairable statement discrepancies encountered while formalizing Saak
Gabriyelyan, *Limited type subsets of locally convex spaces*, `arXiv:2403.02016v1`
(`main.tex`), together with brief notes on redundant hypotheses that
follow from standard duality results. Every discrepancy below is accompanied in
`namespace Papers.arxiv_2403_02016` by both an unconditional counterexample proved under standard
Lean axioms and the corresponding repaired theorem.

---

### 1. Lemma 4.1(v) (`main.tex:1132`, `arXiv:2403.02016v1`)

- **Statement in `arXiv:2403.02016v1`**: Citing Remark 2 of Galindo and Miranda, Lemma 4.1(v)
  claims mutual non-inclusion between the classes $\mathsf{CL}_p(E)$ and $\mathsf{CL}_q(E)$ for
  distinct exponents $p \neq q$ (even in the class of Banach spaces), i.e., that neither
  $\mathsf{CL}_p(E) \subseteq \mathsf{CL}_q(E)$ nor $\mathsf{CL}_q(E) \subseteq \mathsf{CL}_p(E)$
  holds in general.
- **Discrepancy**: In fact, the inclusion $\mathsf{CL}_q(E) \subseteq \mathsf{CL}_p(E)$ always
  holds for every locally convex space $E$ and all $1 \le p \le q \le \infty$. By Definition
  1.5(ii), if a subset $A \subseteq E$ fails to be coarse $p$-limited (so $T(A)$ is not relatively
  compact for some operator $T : E \to \ell_p$), then a disjoint-block contraction from $\ell_p$
  into $\ell_q$ (or $c_0$ for $q = \infty$) yields an operator $E \to \ell_q$ (or $c_0$) whose
  image of $A$ is not relatively compact; hence $A$ cannot be coarse $q$-limited either. By
  contrast, the reverse inclusion $\mathsf{CL}_p(E) \subseteq \mathsf{CL}_q(E)$ genuinely fails for
  every $1 \le p < q \le \infty$ even on Banach spaces (for example, on $E = \ell_q$ or $c_0$, the
  canonical unit basis is coarse $p$-limited but not coarse $q$-limited).
- **Counterexamples and repaired theorems** (`Papers/arxiv_2403_02016/CoarseLimited.lean`):
  - General antitonicity refuting mutual non-inclusion for all $1 \le p \le q \le \infty$:
    `Papers.arxiv_2403_02016.isCoarsePLimited_of_le` and
    `Papers.arxiv_2403_02016.coarsePLimitedSets_antitone` ($\mathsf{CL}_q(E) \subseteq
    \mathsf{CL}_p(E)$), together with the concrete witness
    `Papers.arxiv_2403_02016.coarsePLimitedSets_lp_two_subset_one_counterexample` at $p = 1, q = 2$
    on $\ell_2$.
  - Sharp one-way non-inclusion for all $1 \le p < q \le \infty$ on Banach spaces:
    `Papers.arxiv_2403_02016.exists_banach_isCoarsePLimited_not_isCoarsePLimited_of_lt` (plus
    weak-topology separation
    `Papers.arxiv_2403_02016.exists_weakSpace_isCoarsePLimited_not_isCoarsePLimited`). No downstream
    result in `arXiv:2403.02016v1` relies on the refuted half of Lemma 4.1(v).

---

### 2. Theorem 5.5(iii), (v) (`main.tex:1313, 1320, 1326`, `arXiv:2403.02016v1`)

- **Statement in `arXiv:2403.02016v1`**: Under the standing assumption $p \in [1, \infty]$
  (`main.tex:1313`), Theorem 5.5 states that if $L'_{w^\ast}$ is sequentially complete and
  $T^\ast : L'_{w^\ast} \to (E'_\beta)_w$ is sequentially continuous, then `(i)` (every bounded
  $B \subseteq E$ has $(p, \infty)$-limited image $T(B)$) and `(ii)` ($T^\ast : L'_{w^\ast} \to
  E'_\beta$ is $p$-convergent) are equivalent to `(iii)` $T^\ast \circ S$ is sequentially precompact
  for every operator $S : \ell_{p^\ast} \to L'_{w^\ast}$ (or $S : c_0 \to L'_{w^\ast}$ if $p = 1$).
  Part `(v)` further requires $L'_{w^\ast}$ to be weakly sequentially $1$-complete alongside
  sequential completeness of $E'_\beta$ and $L'_{w^\ast}$.
- **Discrepancy**: At $p = \infty$ ($p^\ast = 1$), `(i)` and `(ii)` do **not** imply `(iii)`. Taking
  $E = L = (\ell_\infty(\mathbb{N}, \mathbb{R}), \sigma(\ell_\infty, \ell_1)) =
  (\ell_1)'_{w^\ast}$ and $T = \mathrm{Id}_E$, one has $E'_{w^\ast} \cong (\ell_1)_w$ and
  $E'_\beta \cong \ell_1$. By the Schur property of $\ell_1$, $L'_{w^\ast}$ is sequentially
  complete, $T^\ast : L'_{w^\ast} \to E'_\beta$ is sequentially continuous (hence $\infty$-convergent,
  so `(i)` and `(ii)` both hold), yet the canonical continuous map $S : \ell_1 \to (\ell_1)_w \cong
  L'_{w^\ast}$ satisfies $T^\ast \circ S = \mathrm{Id}_{\ell_1} : \ell_1 \to \ell_1$, whose unit
  ball is not sequentially precompact. Restricting `(iii)` to $1 \le p < \infty$ restores full
  equivalence.
- **Counterexample and repaired theorems**:
  - Counterexample at $p = \infty$:
    `Papers.arxiv_2403_02016.theorem5_5_iii_infty_counterexample`
    (`Papers/arxiv_2403_02016/PolarAndConvergentOps.lean`).
  - Repaired equivalences for $1 < p < \infty$ (`(i) ↔ (ii) ↔ (iii) ↔ (iv)`) and $p = 1$
    (`(i) ↔ (ii) ↔ (iii)` and `(v)`):
    `Papers.arxiv_2403_02016.tfae_isPQLimited_image_of_holderConjugate`,
    `Papers.arxiv_2403_02016.tfae_isPQLimited_image_one`, and
    `Papers.arxiv_2403_02016.tfae_isPQLimited_image_one_seqCompact`
    (`Papers/arxiv_2403_02016/ConvergentAdjointCriteria.lean`), alongside unconditional `(i) ↔ (ii)`
    for all $p \in [1, \infty]$ in
    `Papers.arxiv_2403_02016.forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent`.

---

### 3. Corollary 5.7(iii)–(v) (`main.tex:1365, 1369, 1373`, `arXiv:2403.02016v1`)

- **Statement in `arXiv:2403.02016v1`**: Specializing Theorem 5.5 to $T = \mathrm{Id}_E : E \to E$,
  Corollary 5.7 states `(iii)` every operator $S : \ell_{p^\ast} \to E'_{w^\ast}$ (or $c_0 \to
  E'_{w^\ast}$ if $p = 1$) is sequentially precompact, `(iv)` every $S : \ell_{p^\ast} \to
  E'_{w^\ast}$ is sequentially compact ($1 < p < \infty$), and `(v)` every $S : c_0 \to
  E'_{w^\ast}$ is sequentially compact ($p = 1$), omitting composition with
  $(\mathrm{Id}_E)^\ast = \mathrm{Id}_{E'} : E'_{w^\ast} \to E'_\beta$ (and omitting $p < \infty$ in
  `(iii)`).
- **Discrepancy**: Into the weak-$\ast$ dual $E'_{w^\ast}$ itself, every operator $S : \ell_2 \to
  (\ell_2)_{w^\ast}$ on the Hilbert space $E = \ell_2(\mathbb{N}, \mathbb{R})$ ($p = p^\ast = 2$)
  maps the closed unit ball into a weak-$\ast$ compact metrizable ball and is therefore automatically
  sequentially compact (and sequentially precompact), even though $E = \ell_2$ is reflexive (hence
  Grothendieck with sequentially complete dual) and its closed unit ball is not $(2, \infty)$-limited
  (so `(i)` and `(ii)` fail). Restoring composition with $\mathrm{Id}_{E'} : E'_{w^\ast} \to
  E'_\beta$ (i.e., sequential (pre)compactness of $\mathrm{Id}_{E'} \circ S : X \to E'_\beta$) for
  $1 \le p < \infty$ yields the intended specialization of Theorem 5.5.
- **Counterexample and repaired theorems** (`Papers/arxiv_2403_02016/ConvergentAdjointCriteria.lean`):
  - Counterexample on $E = \ell_2(\mathbb{N}, \mathbb{R})$ at $p = 2$:
    `Papers.arxiv_2403_02016.corollary5_7_iii_iv_weakDual_counterexample`.
  - Repaired equivalences with $\mathrm{Id}_{E'} \circ S : X \to E'_\beta$ for $1 \le p < \infty$:
    `Papers.arxiv_2403_02016.tfae_forall_isVonNBounded_isPQLimited_of_holderConjugate`,
    `Papers.arxiv_2403_02016.tfae_forall_isVonNBounded_isPQLimited_one`, and
    `Papers.arxiv_2403_02016.tfae_forall_isVonNBounded_isPQLimited_one_seqCompact` (alongside
    unconditional `(i) ↔ (ii)` for all $p \in [1, \infty]$ in
    `Papers.arxiv_2403_02016.forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id`).

---

### Formalization Notes on Redundant Hypotheses

1. **Theorem 5.5(v) (`main.tex:1326`)**: Weak sequential $1$-completeness of $L'_{w^\ast}$ is not
   needed in `(i) ↔ (ii) ↔ (iii) ↔ (v)` once $L'_{w^\ast}$ and $E'_\beta$ are sequentially complete
   and $T^\ast : L'_{w^\ast} \to (E'_\beta)_w$ is sequentially continuous;
   `tfae_isPQLimited_image_one_seqCompact` proves the equivalence without that extra assumption.
2. **Theorem 5.11 (`main.tex:1494-1496`)**: By Mackey's dual boundedness
   theorem on $E'_\beta$, the hypothesis that $E'_\beta$ is $\ell_\infty$-$V_p$-barrelled is
   automatic for the equivalence $\mathsf{V}^\ast_{(p, \infty)}(E) = \mathsf{CL}_p(E)$ ($1 < p <
   \infty$) whenever $E$ is quasibarrelled. Both the paper-stated theorem
   `Papers.arxiv_2403_02016.isPVStarSet_iff_isCoarsePLimited` (retaining
   `[IsLInftyVPBarrelled 𝕜 p (StrongDual 𝕜 E)]`) and the strengthened quasibarrelled-only theorem
   `Papers.arxiv_2403_02016.isPVStarSet_iff_isCoarsePLimited_of_quasibarrelled` are provided in
   `Papers/arxiv_2403_02016/CoarseRosenthal.lean`.

## Source & Attribution

- **Title**: *Limited type subsets of locally convex spaces*
- **Author(s)**: Saak Gabriyelyan
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2403.02016 (`arXiv:2403.02016v1`); arXiv `math.FA` (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`/`## Formalization Notes` files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes all Definitions, Notations, Lemmas, Propositions, Theorems, Corollaries,
Remarks, Examples, and inline commutative/implication diagrams in Sections 1--5 of
`arXiv:2403.02016v1` (`main.tex`, lines 1--1999) in
`namespace Papers.arxiv_2403_02016`, re-exported via `Papers/arxiv_2403_02016.lean`.

- **Repaired statement discrepancies**: Three repairable statement discrepancies in
  `arXiv:2403.02016v1` — **Lemma 4.1(v)** (`main.tex:1132`), **Theorem 5.5(iii), (v)**
  (`main.tex:1313, 1320, 1326`), and **Corollary 5.7(iii)--(v)** (`main.tex:1365, 1369, 1373`) — are
  accompanied by both unconditional counterexamples under standard Lean axioms and sharp repaired
  theorems; see `## Formalization Notes` for details.

## Module Architecture

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Dual supremum seminorms (`dualSupENorm`, `dualSupNorm`), $(p, q)$-limited, $(p, q)$-$\mathcal{E}$-limited, coarse $p$-limited, $(p, q)$-$(V^\ast)$, $(p, q)$-$(EV^\ast)$, and $(p, q)$-$(V)$ sets (Definitions 1.1, 1.3--1.6, and 2.5) |
| `OperatorsAndPolars.lean` | $p$-barrelled and $p$-quasibarrelled spaces, coordinate sequence adjoints `seqAdjointLp` / `seqAdjointC0`, compact-type operator classes, polar topologies, feral and Grothendieck spaces, Schur sequential lemmas, and $\ell_p / c_0$ compactness criteria (Lemmas 2.1--2.2, Definition 2.3, Proposition 2.4, and Definition 5.1) |
| `LimitedBasic.lean` | Section 1 implication diagram (`main.tex:365-367`), basic stability and duality properties of limited-type sets, products, and locally convex direct sums (Lemma 3.1, Notation 3.2, and Proposition 3.3) |
| `FreeAndCpLimited.lean` | Precompact vs. $p$-limited sets, Buchwalter--Schmets duality on $C_p(X)$ / $L(X)$, $C_p(X)$ Gelfand--Phillips criteria, and the $C_p(\mathbf{s})$ convergent-sequence counterexample (Proposition 3.6, Corollary 3.7, Theorem 3.8, Corollary 3.9, and Example 3.10) |
| `LimitedOperators.lean` | Operator characterizations of $(p, q)$-limited sets via $\ell_p / c_0$ and $(q, p)$-convergent maps, `lpOneSeqCLM`, and $(p, q)$-Gelfand--Phillips operator criteria (Theorems 3.4, 3.5, and 3.11, Proposition 5.9, and Theorem 5.10) |
| `MackeyAndDualLimited.lean` | $(1, \infty)$-limited sets via $\ell_1$-valued operators, weakly sequentially $p$-compact sets, and Mackey / weak-$p$-angelic Gelfand--Phillips theorems (Lemma 3.12, Proposition 3.13, Corollary 3.14, Proposition 3.15, Theorem 3.16, and Corollaries 3.17--3.19) |
| `CoarseLimited.lean` | Basic properties of coarse $p$-limited sets, counterexample and antitonicity repair for Lemma 4.1(v), comparison with $p$-$(V^\ast)$ and $p$-limited sets, and products / direct sums (Lemma 4.1 and Propositions 4.2--4.3) |
| `PolarAndConvergentOps.lean` | Polar topologies $L_{(p,q)}(E', E)$ and $V^\ast_{(p,q)}(E', E)$, strict separation on $C_p(X)$, $p$-convergence of $T^\ast$, Theorem 5.5 `(i) ↔ (ii)`, and the $p = \infty$ counterexample to literal Theorem 5.5(iii) (Lemma 5.2, Remark 5.3, Proposition 5.4, and Theorem 5.5(i)--(ii)) |
| `ConvergentAdjointCriteria.lean` | Repaired sequential (pre)compactness equivalences of Theorem 5.5(iii)--(v), feral-space continuity (Remark 5.6), counterexample and repaired equivalences for Corollary 5.7, and Corollary 5.8 |
| `CoarseRosenthal.lean` | Coincidence of $p$-$(V^\ast)$ and coarse $p$-limited sets for $1 < p < \infty$, $(\ell_q)_w$ separation, Ruess's Rosenthal-property theorem, strict $(LF)$-spaces, complemented-$\ell_1$ criteria for coarse $1$-limited sets, and $(c_0)_p$ quadratic-box counterexample (Theorems 5.11, 5.14, and 5.15, Lemma 5.12, Examples 5.13 and 5.18, and Corollaries 5.16, 5.17, and 5.19) |
| `BanachLimited.lean` | Locally convex injectivity of injective Banach spaces, Pietsch--Hilbert--$L_\infty$ factorization (`main.tex:1650-1651`) and weak sequential precompactness of coarse $p$-limited sets ($2 \le p \le \infty$) under the Rosenthal property, relative weak compactness of $p$-limited sets ($1 \le p < \infty$) on Banach spaces, the $\mathbb{R}^{\mathfrak{c}}$ counterexample, and Theorem 1.2(i)--(iv) (Lemma 5.20, Theorem 5.21, Corollary 5.22, Remark 5.23, and Theorem 1.2) |

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declarations (`namespace Papers.arxiv_2403_02016`) | Module |
| :--- | :--- | :--- |
| Definition 1.1 (`def:limited-Banach-BD`) | `IsLimited`, `isLimited_iff_isLimitedSet_normed` | `Defs`, `BanachLimited` |
| Theorem 1.2(i)--(iv) (`t:limited-BD`) | `banach_isLimited_closure_properties`, `banach_isCompact_closure_toWeakSpace_of_isLimited`, `banach_isWeaklySeqPrecompact_of_isLimited`, `banach_isCompact_closure_iff_isLimited_of_separable_or_reflexive`, `banach_isCompact_closure_of_isLimited_of_separable_or_reflexive` | `BanachLimited` |
| Definition 1.3 (`def:small-bounded-p`) | `IsPLimited`, `IsCoarsePLimited` | `Defs` |
| Definition 1.4 (`def:limited-lcs`) | `IsLimited`, `IsELimited` (`IsPQELimited 𝕜 ∞ ∞`) | `Defs` |
| Definition 1.5 (`def:p-limit-coarse-set`) | `IsPQLimited`, `IsPQELimited`, `IsCoarsePLimited` | `Defs` |
| Section 1 Diagram (`main.tex:365-367`) | `IsLimited.isPQLimited_top`, `IsPQLimited.isPQLimited_top`, `IsPQLimited.isPQLimited_one_top`, `IsLimited.isPQLimited_one_top`, `IsPQLimited.isPQELimited`, `IsPLimited.isCoarsePLimited`, `IsPQELimited.isPQEVStarSet`, `IsPQLimited.isPQVStarSet` | `Defs`, `LimitedBasic`, `CoarseLimited` |
| Definition 1.6 (`def:qp-summable`) | `LinearMap.IsQPConvergent` (re-exported via `Defs`) | `Defs` |
| Lemma 2.1 (`l:Schur-rel-seq-comp`) | `hasSchurProperty_iff_isRelSeqCompact_eq`, `hasSchurProperty_iff_isRelSeqCompact_of_locallyConvex` | `OperatorsAndPolars` |
| Lemma 2.2 (`l:seq-precom-Schur`) | `isSeqPrecompact_of_isWeaklySeqPrecompact_of_hasSchurProperty`, `isSeqComplete_weakSpace_of_hasSchurProperty`, `isWeaklySeqPComplete_top_of_hasSchurProperty` | `OperatorsAndPolars` |
| Definition 2.3 (`def:operators`) | `IsCompactLCSOp`, `IsSeqCompactOp`, `IsPrecompactOp`, `IsSeqPrecompactOp`, `IsWeaklyCompactLCSOp`, `IsWeaklySeqCompactOp`, `IsWeaklySeqPrecompactOp`, `IsBoundedLCSOp` | `OperatorsAndPolars` |
| Proposition 2.4 (`p:compact-ell-p`) | `isRelCompact_lp_iff`, `isRelCompact_c0_iff` | `OperatorsAndPolars` |
| Definition 2.5 (`def:tvs-V*-subset`) | `IsPQVStarSet`, `IsPQEVStarSet`, `IsPVStarSet`, `IsPEVStarSet`, `IsVStarSet`, `IsEVStarSet`, `IsPQVSet`, `IsPVSet`, `IsVSet` | `Defs` |
| Lemma 3.1(i)--(xii) (`l:limited-set-1`) | `IsPQLimited.mono_params`, `IsPQLimited.mono`, `IsPQLimited.union`, `IsPQLimited.add`, `IsPQLimited.smul`, `IsPQLimited.absConvexHull`, `IsPQLimited.closedAbsConvexHull`, `IsPQLimited.image`, `IsPQLimited.image_subtypeVal`, `isPQLimited_iff_forall_countable`, `IsPQLimited.isVonNBounded`, `IsPQLimited.eq_singleton_zero_of_lt`, `isPQLimited_iff_isPQELimited_of_isPBarrelled`, `isPQVStarSet_iff_isPQLimited_of_isSemiReflexive`, `isPQLimited_iff_of_isCompatibleTopology` | `LimitedBasic` |
| Notation 3.2 (`n:limited-set`) | `pqLimitedSets`, `pLimitedSets`, `limitedSets`, `pqELimitedSets`, `pELimitedSets`, `eLimitedSets` | `LimitedBasic` |
| Proposition 3.3(i)--(ii) (`p:product-sum-limited-set`) | `isPQLimited_pi_iff`, `isPQELimited_pi_iff`, `isPQLimited_locallyConvexDirectSum_iff`, `isPQELimited_locallyConvexDirectSum_iff` | `LimitedBasic` |
| Theorem 3.4 (`t:pq-limited-summing`) | `diskLpOneAdjoint`, `isPQLimited_iff_isQPConvergent_diskLpOneAdjoint`, `isPQELimited_iff_isQPConvergent_diskLpOneAdjoint` | `LimitedOperators` |
| Theorem 3.5 (`t:qp-convergent-pq-limited-1`) | `weakDualAdjoint`, `isPQLimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint`, `isPQELimited_image_closedBall_iff_isQPConvergent_weakDualAdjoint` | `LimitedOperators` |
| Proposition 3.6(i)--(ii) (`p:precompact-p-limited`) | `isPQELimited_top_of_totallyBounded`, `isPQELimited_top_of_uniform_totallyBounded`, `isPQLimited_top_of_totallyBounded`, `isPQLimited_top_of_uniform_totallyBounded` | `FreeAndCpLimited` |
| Corollary 3.7 (`c:precompact-p-limited`) | `isLimited_of_totallyBounded`, `isLimited_of_uniform_totallyBounded` | `FreeAndCpLimited` |
| Theorem 3.8(i)--(iii) (`t:Cp-p-barreled`) | `pointwiseContinuousMap_isPBarrelled_tfae`, `isPBarrelled_pointwiseContinuousMap_iff`, `forall_isPQLimited_pointwiseContinuousMap_iff`, `isQuasiComplete_freeLocallyConvexSpace_iff_isLocallyComplete`, `isLocallyComplete_freeLocallyConvexSpace_iff_isPBarrelled` | `FreeAndCpLimited` |
| Corollary 3.9 (`c:Cp-V*-sets-non-GP`) | `isPQVStarSet_pointwiseContinuousMap_iff_isVonNBounded`, `exists_isPQVStarSet_and_not_isPQLimited_pointwiseContinuousMap` | `FreeAndCpLimited` |
| Example 3.10 (`exa:compact-not-limited`) | `convergentSeqCompactSet`, `isCompact_convergentSeqCompactSet`, `not_isLimited_convergentSeqCompactSet`, `exists_isCompact_and_not_isLimited_pointwiseContinuousMap_onePoint` | `FreeAndCpLimited` |
| Theorem 3.11 (`t:limited-set-precompact`) | `isPQLimited_totallyBounded_tfae`, `isPQLimited_totallyBounded_of_isLocallyComplete_tfae`, `isPQELimited_totallyBounded_tfae`, `isPQELimited_totallyBounded_of_isLocallyComplete_tfae` | `LimitedOperators` |
| Lemma 3.12 (`l:1-limited-l1`) | `IsPQLimited.isCompact_closure_image_lp_one`, `IsPQLimited.isCoarsePLimited_one` | `MackeyAndDualLimited` |
| Proposition 3.13 (`p:char-1-limited`) | `char_one_top_limited_tfae`, `isPQLimited_one_top_iff_forall_lp_one`, `isPQLimited_one_top_iff_isCoarsePLimited_one` | `MackeyAndDualLimited` |
| Corollary 3.14 (`c:weakly-seq-V*`) | `isPQLimited_one_top_of_isWeaklySeqPPrecompact`, `isPQLimited_one_top_of_totallyBounded` | `MackeyAndDualLimited` |
| Proposition 3.15 (`p:ws-p-compact-q-limited`) | `forall_isRelWeaklySeqPCompact_isPQLimited_iff`, `forall_isRelWeaklySeqPCompact_isPQELimited_iff` | `MackeyAndDualLimited` |
| Theorem 3.16 (`t:weakly-mu-p-limited`) | `isPBarrelled_mackeySpace_topDualPairing`, `totallyBounded_mackeySpace_dual_iff_isPQLimited`, `totallyBounded_mackeySpace_dual_iff_isPQLimited_of_one_le` | `MackeyAndDualLimited` |
| Corollary 3.17 (`c:weakly-mu-p-limited-dual`) | `isPBarrelled_of_mackey_of_isLocallyComplete_weakDual`, `totallyBounded_iff_isPQLimited_of_mackey_isLocallyComplete_weakDual`, `totallyBounded_iff_isPQLimited_of_quasibarrelled_isLocallyComplete_weakDual` | `MackeyAndDualLimited` |
| Corollary 3.18 (`c:weakly-mu-p-ld`) | `totallyBounded_iff_isPQLimited_of_mackey_isPBarrelled`, `totallyBounded_iff_isPQLimited_of_barrelledSpace` | `MackeyAndDualLimited` |
| Corollary 3.19(i)--(iii) (`c:weakly-mu-inf-limited`) | `totallyBounded_iff_isLimited_of_mackey_isC0Barrelled`, `totallyBounded_iff_isLimited_of_isReflexiveLCS`, `totallyBounded_iff_isLimited_of_separable_mackey_isC0Barrelled`, `isCompact_closure_iff_isLimited_of_mackey_or_reflexive_or_separable` | `MackeyAndDualLimited` |
| Lemma 4.1(i)--(vi) (`l:coarse-p-limited`) | `coarsePLimitedSets`, `IsCoarsePLimited.subset`, `IsCoarsePLimited.union`, `IsCoarsePLimited.add`, `IsCoarsePLimited.smul_set`, `IsCoarsePLimited.absConvexHull`, `IsCoarsePLimited.closedAbsConvexHull`, `IsCoarsePLimited.image`, `IsCoarsePLimited.isVonNBounded`, `isCoarsePLimited_iff_forall_countable`, `isCoarsePLimited_of_finite`, `coarsePLimitedSets_lp_two_subset_one_counterexample`, `exists_banach_isCoarsePLimited_not_isCoarsePLimited_of_lt`, `isCoarsePLimited_toWeakSpace_of_isVonNBounded`, `exists_weakSpace_isCoarsePLimited_not_isCoarsePLimited` | `CoarseLimited` |
| Proposition 4.2(i)--(iv) (`p:pV*-coarse-p-lim`) | `IsPQVStarSet.isCoarsePLimited_of_ne_top`, `IsPVStarSet.isCoarsePLimited_top`, `IsPQVStarSet.isCoarsePLimited`, `IsPQVStarSet.isCoarsePLimited_of_one_lt`, `isPVStarSet_top_iff_isCoarsePLimited`, `IsPLimited.isCoarsePLimited` | `CoarseLimited` |
| Proposition 4.3(i)--(ii) (`p:product-coarse-p-lim`) | `isCoarsePLimited_pi_iff`, `isCoarsePLimited_locallyConvexDirectSum_iff` | `CoarseLimited` |
| Definition 5.1 (`def:V-L-topology`) | `pqVStarPolarTopology`, `pqEVStarPolarTopology`, `pqLimitedPolarTopology`, `pqELimitedPolarTopology`, `coarsePLimitedPolarTopology` | `OperatorsAndPolars` |
| Lemma 5.2(i)--(ii) (`l:V*-topology`) | `pqLimitedPolarTopology_chain`, `mackeyTopology_le_pqLimitedPolarTopology_iff`, `pqLimitedPolarTopology_eq_mackeyTopology_iff` | `PolarAndConvergentOps` |
| Remark 5.3 (`rem:V*-not-L-top`) | `pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap`, `pqVStarPolarTopology_lt_pqLimitedPolarTopology_pointwiseContinuousMap_real` | `PolarAndConvergentOps` |
| Proposition 5.4(i)--(ii) (`p:T*-p-convergent`) | `pqLimitedDualAdjoint`, `weakDualToPQLimitedDualAdjoint`, `isQPConvergent_weakDualToPQLimitedDualAdjoint` | `PolarAndConvergentOps` |
| Theorem 5.5(i)--(v) (`t:bounded-to-p-lim`) | `forall_isVonNBounded_isPQLimited_image_iff_isQPConvergent`, `theorem5_5_iii_infty_counterexample`, `tfae_isPQLimited_image_of_holderConjugate`, `tfae_isPQLimited_image_one`, `tfae_isPQLimited_image_one_seqCompact` | `PolarAndConvergentOps`, `ConvergentAdjointCriteria` |
| Remark 5.6 (`rem:Lw-Eb-cont`) | `strongDual_topology_eq_weakDual_of_isFeralSpace`, `continuous_weakDualAdjoint_of_isFeralSpace` | `ConvergentAdjointCriteria` |
| Corollary 5.7(i)--(v) (`c:Bo=Lim-2`) | `forall_isVonNBounded_isPQLimited_iff_isQPConvergent_id`, `corollary5_7_iii_iv_weakDual_counterexample`, `tfae_forall_isVonNBounded_isPQLimited_of_holderConjugate`, `tfae_forall_isVonNBounded_isPQLimited_one`, `tfae_forall_isVonNBounded_isPQLimited_one_seqCompact` | `ConvergentAdjointCriteria` |
| Corollary 5.8 (`c:Bo=Lim-infty`) | `forall_isVonNBounded_isLimited_iff`, `isGrothendieckSpace_of_forall_isVonNBounded_isLimited` | `ConvergentAdjointCriteria` |
| Proposition 5.9 (`p:seq-p-convergent`) | `lpOneSeqCLM`, `lpOneSeqAdjoint`, `isPQLimited_range_iff_isQPConvergent_lpOneSeqAdjoint`, `IsPQLimited.isQPConvergent_lpOneSeqAdjoint`, `IsPQLimited.isPConvergent_lpOneSeqAdjoint` | `LimitedOperators` |
| Theorem 5.10 (`t:qp*-convergent-Limited`) | `isWeaklySeqCompactOp_isPQLimited_tfae`, `isSeqCompactOp_isPQLimited_tfae`, `isWeaklySeqPrecompactOp_isPQLimited_tfae`, `isSeqPrecompactOp_isPQLimited_tfae`, `isRelWeaklySeqPCompact_isPQLimited_tfae`, `isWeaklySeqPPrecompact_isPQLimited_tfae` | `LimitedOperators` |
| Theorem 5.11 (`t:p-V*-set`) | `IsLInftyVPBarrelled`, `isPVStarSet_iff_isCoarsePLimited`, `isPVStarSet_iff_isCoarsePLimited_of_quasibarrelled` | `CoarseRosenthal` |
| Lemma 5.12 (`l:weak-to-norm`) | `finiteDimensional_range_of_weakTopology`, `finiteDimensional_range_weakSpace` | `CoarseRosenthal` |
| Example 5.13 (`exa:coarse-p-lim-not-pV*`) | `example_weakSpace_lp_coarsePLimited_not_isPVStarSet`, `example_weakSpace_lp_two_witness` | `CoarseRosenthal` |
| Theorem 5.14 (`ruess`) | `hasRosenthalProperty_of_isLocallyComplete_of_metrizable`, `ruess_onto_of_isLocallyComplete`, `hasRosenthalProperty_of_strictLF` | `CoarseRosenthal` |
| Theorem 5.15 (`t:image-l1`) | `HasComplementedSubspace`, `not_exists_isEllOneSeq_complemented_of_isCoarsePLimited_one`, `isCoarsePLimited_one_iff_not_exists_isEllOneSeq_complemented`, `tfae_isCoarsePLimited_one_of_barrelled` | `CoarseRosenthal` |
| Corollary 5.16 (`c:operator-strict-LF-L1`) | `isCoarsePLimited_and_isPQLimited_of_strictLF` | `CoarseRosenthal` |
| Corollary 5.17 (`c:operator-Banach-l1`) | `isBounded_iff_isCoarsePLimited_one_of_banach`, `isCompactOperator_lp_one_of_banach` | `CoarseRosenthal` |
| Example 5.18 (`exa:1-lim-coarse`) | `PointwiseC0`, `pointwiseC0QuadBox`, `pointwiseC0QuadBox_isCoarsePLimited_not_isPQLimited_one_top` | `CoarseRosenthal` |
| Corollary 5.19(i)--(ii) (`c:Banach-p-coarse-limited`) | `banach_isCoarsePLimited_one_iff`, `banach_isCoarsePLimited_iff_isPVStarSet` | `CoarseRosenthal` |
| Lemma 5.20 (`l:injective-Banach-lcs`) | `isInjectiveLCS_of_isInjectiveNormed` | `BanachLimited` |
| Theorem 5.21 (`t:coarse-p-lim-wsc` & diagram `main.tex:1650-1651`) | `exists_factorization_lp_top_two_of_two_summing`, `isWeaklySeqPrecompact_of_isCoarsePLimited_of_hasRosenthalProperty` | `BanachLimited` |
| Corollary 5.22(i)--(ii) (`c:Banach-lim-wsp` & line 1675 note) | `isWeaklySeqPrecompact_of_isPLimited_of_hasRosenthalProperty`, `isCompact_closure_toWeakSpace_of_isPQVStarSet`, `isCompact_closure_toWeakSpace_of_isPLimited`, `isRelSeqCompact_toWeakSpace_of_isPLimited`, `isCompact_closure_toWeakSpace_of_isLimited_of_not_isEllOneSeq` | `BanachLimited` |
| Remark 5.23 (`rem:limited-not-weakly-seq-precompact`) | `cantorSignSeq`, `cantorSignSeq_isPQLimited_not_isWeaklySeqPrecompact` | `BanachLimited` |

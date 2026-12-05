# Restricted van der Waerden Theorem for Nilprogressions (`arXiv:2408.13974`)

Lean 4 formalization of Sayan Goswami, *"Restricted van der Waerden theorem for nilprogressions"* (`arXiv:2408.13974`, *The Electronic Journal of Combinatorics*, 2025, DOI: https://doi.org/10.37236/13512), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Source: Sayan Goswami, *"Restricted van der Waerden theorem for nilprogressions"*, `arXiv:2408.13974` (*The Electronic Journal of Combinatorics*, 2025, DOI: https://doi.org/10.37236/13512).

Below we document four mathematical discrepancies encountered when formalizing the compiled statements and Section 2 constructions of `arXiv:2408.13974`, together with compiling counterexamples and amended theorems in `Papers.arxiv_2408_13974`.

---

### 1. Small-Step Obstructions in Conjecture 1.2 (`s = k` at `k = 1` and `k = 2`)

- **Source location**: Section 1, Conjecture 1.2 (`main.tex`, lines 130–132) of `arXiv:2408.13974`.
- **Source statement**: For every $k \ge 1$ and $d \ge 2$, there exists a $k$-step nilpotent group $(G, \cdot)$ with $d$ generators and a subset $V \subset G$ avoiding non-degenerate nilprogressions of step $k$, length $k + 1$, and rank $d$ such that every finite partition of $V$ contains a class with a non-degenerate nilprogression of step $k$, length $k$, and rank $d$.
- **Note**: Under the standard definition of nilpotency class (where $1$-step nilpotent groups have $\gamma_2(G) = [G, G] = \{1\}$ and $2$-step nilpotent groups have $\gamma_3(G) = [G, [G, G]] = \{1\}$), setting the nilpotency step equal to the progression length $k$ precludes non-degenerate nilprogressions of length $k$ and rank $d \ge 2$ when $k \in \{1, 2\}$:
  - At $k = 1$, every group of nilpotency class at most $1$ is abelian ($g h = h g$), so the distinct two-letter words $*_1 *_2$ and $*_2 *_1$ in $\Sigma_{< 2}$ evaluate identically for all choices of steps $x_1, \dots, x_d \in G$. Applying the partition hypothesis to the trivial one-piece partition $\{V\}$ shows no such $(G, V)$ exists.
  - At $k = 2$, every group of nilpotency class at most $2$ has central commutators $[u, v] \in Z(G)$, hence satisfies $u v^2 u = [u, v] (v u)^2 = (v u) [u, v] (v u) = v u^2 v$ for all $u, v \in G$. Consequently, the distinct words $*_1 *_2^2 *_1$ and $*_2 *_1^2 *_2$ in $\Sigma_{< 3}$ always evaluate identically, so no group of nilpotency class at most $2$ contains any non-degenerate nilprogression of length $2$ and rank $d \ge 2$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2408_13974.not_isNondegNilprogression_step_one` and `Papers.arxiv_2408_13974.not_restrictedNilprogressionVdW_one` (`Nilprogression.lean`, for all $d \ge 2$).
  - `Papers.arxiv_2408_13974.mul_sq_mul_eq_of_nilpotencyClass_le_two`, `Papers.arxiv_2408_13974.not_isNondegNilprogression_step_two`, and `Papers.arxiv_2408_13974.not_restrictedNilprogressionVdW_two` (`Nilprogression.lean`, for all $d \ge 2$).
- **Amended statements proved in Lean**:
  - Parameterizing `Papers.arxiv_2408_13974.RestrictedNilprogressionVdW s k d` separately by nilpotency step $s$, progression length $k$, and rank $d$: at $k = 1$, raising the step to $s = k + 1 = 2$ yields `Papers.arxiv_2408_13974.restrictedNilprogressionVdW_two_one` (and exact-class refinement `Papers.arxiv_2408_13974.exists_exact_class_two_restrictedNilprogressionVdW_one`) unconditionally for all $d \ge 2$ (`StepTwoRestrictedVdW.lean`).
  - Beginning at $k = 3$, literal $s = k = 3$ requires no step adjustment and holds unconditionally for all $d \ge 2$: `Papers.arxiv_2408_13974.restrictedNilprogressionVdW_three_three` and `Papers.arxiv_2408_13974.exists_exact_class_three_restrictedNilprogressionVdW_three` (`StepThreeRestrictedVdW.lean`).

---

### 2. Nilpotency Class of the Polynomial Shift-Translation Group $\langle R, S \rangle$

- **Source location**: Section 2 (`main.tex`, lines 148–150 and line 176) of `arXiv:2408.13974`.
- **Source statement**: On $\mathbb{Z}[x]$, the maps $R(p(x)) = p(x) + x^k$ and $S(p(x)) = p(x + 1)$ generate a $k$-step nilpotent group, and therefore each coordinate subgroup $G_i$ and the generated product subgroup $G$ are $k$-step nilpotent.
- **Note**: On $\mathbb{Z}[x]$ (without passing to the quotient modulo constant polynomials), each commutator with $S$ applies the finite-difference operator $q(x) \mapsto q(x) - q(x + 1)$, lowering polynomial degree by $1$. After $k$ commutators ($k + 1$ group factors), $[[\dots [R, S], \dots], S]$ is translation by the nonzero constant $(-1)^k k!$, and only the $(k + 1)$-st iterated commutator vanishes. Thus $\langle R, S \rangle$ (as well as the higher-rank groups generated over $\mathbb{Z}[x]^m$) has exact nilpotency class $k + 1$, rather than $k$. (In Johnson Jr. and Richter, *Adv. Math.* 321, 2017, Theorem B, $\langle R, S \rangle$ on $\mathbb{Z}[x]$ has nilpotency class $k + 1$, whereas quotienting by constants or using $R(p(x)) = p(x) + x^{k - 1}$ lowers the nilpotency class to $k$.)
- **Counterexamples in Lean**:
  - `Papers.arxiv_2408_13974.lowerCentralSeries_polyShiftSubgroup_ne_bot` and `Papers.arxiv_2408_13974.not_nilpotencyClass_polyShiftSubgroup_le` (`PolyShiftRankTwo.lean`, for all $k \ge 0$).
  - `Papers.arxiv_2408_13974.not_nilpotencyClass_evenPolyShiftSubgroup_le`, `Papers.arxiv_2408_13974.not_nilpotencyClass_oddPolyShiftSubgroup_le`, and `Papers.arxiv_2408_13974.not_nilpotencyClass_pairPolyShiftSubgroup_le` (`HigherRankGroups.lean`).
- **Amended statements proved in Lean**:
  - Exact nilpotency class $k + 1$: `Papers.arxiv_2408_13974.nilpotencyClass_polyShiftSubgroup`, `Papers.arxiv_2408_13974.nilpotencyClass_evenPolyShiftSubgroup`, `Papers.arxiv_2408_13974.nilpotencyClass_oddPolyShiftSubgroup`, and `Papers.arxiv_2408_13974.nilpotencyClass_pairPolyShiftSubgroup`.
  - Exact nilpotency class $k$ via degree $k - 1$ ($k \ge 1, d \ge 2$): `Papers.arxiv_2408_13974.nilpotencyClass_pairPolyShiftSubgroup_pred`.

---

### 3. Word-Evaluation Collisions on Disjoint-Coordinate Generators for Rank $d \ge 3$

- **Source location**: Section 2 (`main.tex`, lines 149, 155–161, and 168–176) of `arXiv:2408.13974`.
- **Source statement**: Defining $R_i, S_i$ on disjoint coordinates of $\mathbb{Z}[x]^{d/2}$ for even $d$ (and $R_i, S_i, R_d$ on $\mathbb{Z}[x]^{(d+1)/2}$ for odd $d$), Section 2 notes that generators on distinct coordinates commute and claims (line 155) that for all $w_1, w_2 \in \Sigma_{< k + 1}$, if $w_1(R_1, S_1, \dots) = w_2(R_1, S_1, \dots)$ then $w_1 = w_2$ (arguing that factoring $w(R_1, S_1, \dots) = w^1(R_1, S_1) \cdots w^{d/2}(R_{d/2}, S_{d/2})$ recovers $w$ from its disjoint rank-$2$ factors $w^1, \dots, w^{d/2}$).
- **Note**: While each disjoint two-letter factor $w^i$ is uniquely determined, knowing the projections of a word onto $\lfloor d/2 \rfloor$ *disjoint* subsets of letters does not determine the relative order of letters belonging to different coordinates whenever $d \ge 3$:
  - For every even $d = 2m \ge 4$ ($m \ge 2$) and every $k \ge 1$, $R_1$ and $R_2$ act on distinct coordinates ($1 \ne 2$) and commute ($R_1 R_2 = R_2 R_1$), so the distinct two-letter words $*_1 *_3 \ne *_3 *_1$ in $\Sigma_{< k + 1}$ evaluate to the same permutation.
  - For every odd $d = 2m + 1 \ge 3$ ($m \ge 1$) and every $k \ge 1$, $R_1$ and $R_d$ act on distinct coordinates and commute ($R_1 R_d = R_d R_1$), so the distinct words $*_1 *_d \ne *_d *_1$ in $\Sigma_{< k + 1}$ evaluate to the same permutation.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2408_13974.not_injOn_evalWord_evenPolyShiftGen` and `Papers.arxiv_2408_13974.not_injOn_evalWord_evenPolyShiftSubgroupGen` (`HigherRankGroups.lean`, for all $k \ge 1$ and $m \ge 2$).
  - `Papers.arxiv_2408_13974.not_injOn_evalWord_oddPolyShiftGen` and `Papers.arxiv_2408_13974.not_injOn_evalWord_oddPolyShiftSubgroupGen` (`HigherRankGroups.lean`, for all $k \ge 1$ and $m \ge 1$).
- **Amended construction and theorems proved in Lean**:
  - Any word over `Fin d` ($d \ge 2$) *is* uniquely determined by its projections onto all $\binom{d}{2}$ ordered coordinate pairs (`Papers.arxiv_2408_13974.eq_of_forall_pairFilter_eq` in `Nilprogression.lean`).
  - Replacing the $\lfloor d/2 \rfloor$ disjoint coordinates by all $\binom{d}{2}$ ordered pairs (`OrderedPair d → Polynomial ℤ`) yields `Papers.arxiv_2408_13974.pairPolyShiftSubgroup d k`, which uniformly handles both even and odd $d \ge 2$ without a parity split, has exact $d$ generators (`hasExactGenerators_pairPolyShiftSubgroup`) and exact nilpotency class $k + 1$ (`nilpotencyClass_pairPolyShiftSubgroup`), and satisfies word-evaluation injectivity on `(fun _ ↦ Polynomial.X ^ k)` over $\Sigma_{< k + 1}$ for all $d \ge 2$ and $k \ge 1$ (`Papers.arxiv_2408_13974.injOn_evalWord_pairPolyShiftGen_X_pow`, `Papers.arxiv_2408_13974.injOn_evalWord_pairPolyShiftSubgroupGen`, and `Papers.arxiv_2408_13974.isNondegNilprogression_pairPolyShiftSubgroup` in `HigherRankGroups.lean`).

---

### 4. Existence of Length-$(k + 1)$ Non-Degenerate Nilprogressions in $\langle R, S \rangle$ at $k = 2$

- **Source location**: Section 2 (`main.tex`, line 161) of `arXiv:2408.13974`.
- **Source statement**: Line 161 states that in Theorem B of Johnson Jr. and Richter (*Adv. Math.* 321, 2017) it was proved that the rank-$2$ groups $G_i \cong \langle R, S \rangle$ do not admit non-degenerate nilprogressions of length $k + 1$ and rank $2$, concluding that the whole group $G$ does not contain non-degenerate nilprogressions of length $k + 1$ and rank $2$.
- **Note**: In Johnson Jr. and Richter (*Adv. Math.* 321, 2017, Theorem B), avoidance of length-$(k + 1)$ non-degenerate nilprogressions holds for a sparse *subset* $V \subset \langle R, S \rangle$ rather than for the ambient group $\langle R, S \rangle$ itself. At $k = 2$, the group `polyShiftSubgroup 2` generated by $R(p(x)) = p(x) + x^2$ and $S(p(x)) = p(x + 1)$ has nilpotency class $3$, and for every word $w \in \Sigma_{< 4}$ ($69$ words, corresponding to length $k + 1 = 3$), the map $p(x) \mapsto w(R, S)(p(x))$ uniquely determines both $w.\mathrm{count}(1) \le 3$ and the sorted shift list $0 \le s_1 \le \dots \le s_r \le 3$ ($r \le 3$) from its length, linear sum, and sum of squares. Thus $\langle R, S \rangle$ at $k = 2$ (and likewise `pairPolyShiftSubgroup d 2` for every $d \ge 2$) *does* contain non-degenerate nilprogressions of length $k + 1 = 3$.
- **Counterexamples in Lean**:
  - `Papers.arxiv_2408_13974.injOn_evalWord_polyShiftSubgroupGen_two_four` and `Papers.arxiv_2408_13974.isNondegNilprogression_polyShiftSubgroup_two_three` (`PolyShiftRankTwo.lean`).
  - `Papers.arxiv_2408_13974.injOn_evalWord_pairPolyShiftSubgroupGen_two_four` and `Papers.arxiv_2408_13974.isNondegNilprogression_pairPolyShiftSubgroup_two_three` (`HigherRankGroups.lean`, for all $d \ge 2$).
- **Amended companion theorem proved in Lean**:
  - In `pairPolyShiftSubgroup d 2` (which has nilpotency class $3$), non-degenerate nilprogressions fail at the *next* length $4$ ($\Sigma_{< 5}$) across *every* group of nilpotency class at most $3$ via the universal identity $u v^3 u^2 v = v u^2 v^3 u$ (`Papers.arxiv_2408_13974.mul_cube_sq_mul_eq_of_nilpotencyClass_le_three`, `Papers.arxiv_2408_13974.not_isNondegNilprogression_step_three` in `PolyShiftRamsey.lean`), which combines with length-$3$ partition regularity on `pairPolyShiftSubgroup d 2` to establish `Papers.arxiv_2408_13974.restrictedNilprogressionVdW_three_three` unconditionally for all $d \ge 2$ (`StepThreeRestrictedVdW.lean`).

## Source & Attribution

- **Title**: *Restricted van der Waerden Theorem for Nilprogressions*
- **Author(s)**: Sayan Goswami
- **Copyright**: Copyright © 2025 Sayan Goswami (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.13974 (`arXiv:2408.13974`); DOI: https://doi.org/10.37236/13512; The Electronic Journal of Combinatorics
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

All declarations in `Papers.arxiv_2408_13974` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external megatheorems:

1. **Scope of the source article vs. omitted external Hales--Jewett reduction**: In `arXiv:2408.13974` (Section 1, line 134; Section 2, line 164), the author explicitly omits the Nilpotent Polynomial Hales--Jewett theorem (J. H. Johnson Jr. and F. K. Richter, *Adv. Math.* 321, 2017, Theorem A) and the algebra of the Stone--Čech compactification, focusing instead on constructing $d$-generator nilpotent groups of polynomial permutations and proving word-evaluation injectivity over bounded-occurrence words $\Sigma_{< k + 1}$. Following that boundary, the Nilpotent Polynomial Hales--Jewett sparse-subset construction for general progression lengths (`RestrictedNilprogressionVdW (k + 1) k d` for $k = 2$ and $k \ge 4$, and `RestrictedNilprogressionVdW k k d` for $k \ge 4$) is not formalized here.
2. **Repaired higher-rank group construction and unrestricted Ramsey theorem for all $k \ge 1, d \ge 2$**: Formalizing Section 2 reveals that the disjoint-coordinate product on $\mathbb{Z}[x]^{\lfloor d/2 \rfloor}$ has nilpotency class $k + 1$ (rather than $k$) and loses word-evaluation injectivity on $\Sigma_{< k + 1}$ for $d \ge 3$ because generators on distinct coordinates commute (see `## Formalization Notes`). Indexing the Cartesian product over all $\binom{d}{2}$ ordered coordinate pairs (`OrderedPair d`) yields `pairPolyShiftSubgroup d k`, which uniformly covers all even and odd ranks $d \ge 2$ with exact $d$ generators, exact nilpotency class $k + 1$, word-evaluation injectivity on `(fun _ ↦ Polynomial.X ^ k)` over $\Sigma_{< k + 1}$ for all $k \ge 1$, and—via the multidimensional Bergelson--Leibman polynomial van der Waerden theorem and Newton forward-difference decomposition—monochromatic non-degenerate nilprogressions of step $k + 1$, length $k$, and rank $d$ under every finite partition of `pairPolyShiftSubgroup d k`.
3. **Unconditional restricted van der Waerden theorems for all ranks $d \ge 2$ at small lengths**:
   - Literal Conjecture 1.2 (`s = k`) fails at $k = 1$ (`not_restrictedNilprogressionVdW_one`) and $k = 2$ (`not_restrictedNilprogressionVdW_two`) for all $d \ge 2$ due to the universal laws $g h = h g$ (class $\le 1$) and $u v^2 u = v u^2 v$ (class $\le 2$).
   - Raising the step by $1$ at length $k = 1$ gives `RestrictedNilprogressionVdW 2 1 d` (and its exact-class-$2$ refinement) unconditionally for all $d \ge 2$ on `FreeStepTwoGroup d`.
   - At length $k = 3$, combining the universal step-$3$ identity $u v^3 u^2 v = v u^2 v^3 u$ (`mul_cube_sq_mul_eq_of_nilpotencyClass_le_three`, ruling out length-$4$ non-degenerate nilprogressions in every class-$\le 3$ group) with monochromatic length-$3$ nilprogressions in `pairPolyShiftSubgroup d 2` proves **literal Conjecture 1.2 at $k = 3$** (`RestrictedNilprogressionVdW 3 3 d`, exact nilpotency class $3$) unconditionally for all ranks $d \ge 2$.

## Module Mapping

| Source section (`main.tex`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Section 1, lines 119–132: partitions, Theorem 1.1 (Van der Waerden's theorem), $\Sigma_{< k}$, nilprogressions, Conjecture 1.2, small-step obstructions | `Papers/arxiv-2408.13974/Nilprogression.lean` | `IsFinitePartition`, `IsPartitionRegularFamily`, `van_der_waerden_partition`, `isPartitionRegularFamily_arithProgFamily`, `boundedWords`, `pairFilter`, `eq_of_forall_pairFilter_eq`, `evalWord`, `nilprogression`, `IsNondegNilprogression`, `HasExactGenerators`, `RestrictedNilprogressionVdW`, `not_restrictedNilprogressionVdW_one`, `not_restrictedNilprogressionVdW_two` |
| Section 1, Conjecture 1.2 at length $k = 1$ (step-repaired $s = 2$, all ranks $d \ge 2$) | `Papers/arxiv-2408.13974/StepTwoRestrictedVdW.lean` | `FreeStepTwoGroup`, `hasExactGenerators_freeStepTwoGroup`, `nilpotencyClass_freeStepTwoGroup`, `injOn_shiftedStepTwoGen_evalWord`, `restrictedNilprogressionVdW_two_one`, `exists_exact_class_two_restrictedNilprogressionVdW_one` |
| Section 2, lines 148–161: rank-$2$ group $\langle R, S \rangle \le \mathrm{Perm}(\mathbb{Z}[x])$, exact nilpotency class $k + 1$, Newton--Vieta--derivative word injectivity on $\Sigma_{< k + 1}$, length-$3$ witness at $k = 2$ | `Papers/arxiv-2408.13974/PolyShiftRankTwo.lean` | `polyTrans`, `polyAddXPow`, `polyShift`, `polyShiftOne`, `polyShiftSubgroup`, `hasExactGenerators_polyShiftSubgroup`, `nilpotencyClass_polyShiftSubgroup`, `evalWord_polyShiftGen_apply`, `injOn_evalWord_polyShiftGen_X_pow`, `isNondegNilprogression_polyShiftSubgroup`, `isNondegNilprogression_polyShiftSubgroup_two_three` |
| Section 2, lines 142–176: literal even/odd higher-rank groups and repaired $\binom{d}{2}$-pair group `pairPolyShiftSubgroup d k` for all $d \ge 2, k \ge 1$ | `Papers/arxiv-2408.13974/HigherRankGroups.lean` | `coordPermHom`, `evenPolyShiftSubgroup`, `oddPolyShiftSubgroup`, `not_injOn_evalWord_evenPolyShiftGen`, `not_injOn_evalWord_oddPolyShiftGen`, `pairPolyShiftSubgroup`, `hasExactGenerators_pairPolyShiftSubgroup`, `nilpotencyClass_pairPolyShiftSubgroup`, `injOn_evalWord_pairPolyShiftGen_X_pow`, `isNondegNilprogression_pairPolyShiftSubgroup` |
| Universal step-$3$ obstruction, Newton forward-difference decomposition, and rank-$2$ polynomial nilprogression Ramsey theorems | `Papers/arxiv-2408.13974/PolyShiftRamsey.lean` | `mul_cube_sq_mul_eq_of_nilpotencyClass_le_three`, `not_isNondegNilprogression_step_three`, `scaledBinomPoly`, `zpow_sum_eq_sum_scaledBinomPoly_smul_addSubgroup`, `exists_mono_nondegNilprogression_polyShiftSubgroup_partition`, `restrictedNilprogressionVdW_three_three_rank_two` |
| Arbitrary-rank unrestricted nilprogression Ramsey theorem ($k \ge 1, d \ge 2$) and unconditional Conjecture 1.2 at $k = 3$ ($s = k = 3, d \ge 2$) | `Papers/arxiv-2408.13974/StepThreeRestrictedVdW.lean` | `exists_mono_nondegNilprogression_pairPolyShiftSubgroup_partition`, `restrictedNilprogressionVdW_three_three`, `exists_exact_class_three_restrictedNilprogressionVdW_three` |
| Top-level paper export | `Papers/arxiv-2408.13974.lean` | Re-exports all six modules above |

## Verification

Build and audit from the workspace root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_13974'
lake exe axioms --module 'Papers.arxiv_2408_13974'
```

# Formalization of `arXiv:2406.18932`: Chow and Augmented Chow Polynomials as Evaluations of Poincaré-Extended $\mathbf{a}\mathbf{b}$-Indices

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Christian Stump's paper *"Chow and augmented Chow polynomials as evaluations of Poincaré-extended $\mathbf{a}\mathbf{b}$-indices"* (`arXiv:2406.18932`, `2025-10-20` revision, `24-06_Stu.tex`).

## Source & Attribution

- **Title**: *Chow and augmented Chow polynomials as evaluations of Poincaré-extended $\mathbf{a}\mathbf{b}$-indices*
- **Author(s)**: Christian Stump
- **Copyright**: Copyright © 2024–2025 Christian Stump (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.18932 (`arXiv:2406.18932v3`, `2025-10-20` revision); arXiv `math.CO` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, lemma, proposition, theorem, corollary, generalized remark, and numerical example in `24-06_Stu.tex` is formalized inside `namespace Papers.arxiv_2406_18932` **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axioms.
- A minor tie-breaking discrepancy in the literal wording of `Theorem 2.4` (`24-06_Stu.tex:385--388`) is documented in [Formalization Notes](#formalization-notes), proved via two concrete counterexamples in `AbIndexErrata.lean`, and repaired cleanly across `ExtendedAbIndex.lean` and `ExtendedAbExpansion.lean` so that all downstream results hold in full.
- As noted in the paper (`Remark` after `Theorem 2.6`, `24-06_Stu.tex:530--535`), `Theorem 2.6` and `Corollary 2.8` (together with palindromicity and constant/leading-coefficient identities) are proved for **all** finite graded bounded posets without assuming an $R$-labeling, and `Theorems 1.1`, `1.2`, and `Corollary 1.3` are proved both for general $R$-labeled graded posets (`Remark 1.4`) and for flat lattices `M.Flat` of finite matroids.
- `Remark 1.5` / `Question 1.6` (`24-06_Stu.tex:242--252`) and `Remark 3.3` (`24-06_Stu.tex:618--622`) survey external real-rootedness conjectures and related literature rather than proving new claims.

## Module Map

Root umbrella module: [Papers/arxiv-2406.18932.lean](Papers/arxiv_2406_18932/)

| Module | Mathematical Content |
| :--- | :--- |
| `GradedPoset.lean` | Relative/total rank, order Möbius function, interval/global Poincaré, characteristic, and reduced characteristic polynomials, and interval reflection bridge |
| `TopChains.lean` | Chains ending at `⊤`, chain polynomial products, Chow & augmented Chow polynomials (`Definition 2.1`), `OrderIso` invariance, and chain reflection bridge |
| `PosetPalindromicity.lean` | Direct incidence-algebra proof of palindromicity of `chowPoly P` and `augChowPoly P` for arbitrary finite graded bounded posets (no $R$-labeling) |
| `RLabeling.lean` | Edge labelings, interval/maximal chains, `IsRLabeling`, `IsPosRLabeling`, descent sets `MaxChain.desSet`, `IsIsolatedDes`, and `OrderIso` transport |
| `StanleyMobius.lean` | Stanley's Möbius theorem $(-1)^d \mu(u, v) = \#\mathcal{D}(u, v)$ for finite graded posets admitting an $R$-labeling |
| `MatroidFlatLabeling.lean` | Stanley's positive $R$-labeling `stanleyMatroidLabeling` on `M.Flat` and bridges from poset invariants to `M.rk`, `M.rank`, `M.flatMobius`, `M.charPoly`, `M.reducedCharPoly` |
| `AbAlgebra.lean` | Noncommutative polynomial ring `AbAlgebra := FreeAlgebra (ℤ[X]) Bool`, `iotaLin`, `abEval`, `zeroEval`, `omegaSub`, and specialization of $\omega$ at $(-x, 1, x)$ |
| `ExtendedAbIndex.lean` | Chain weights `wtSet`, Poincaré-extended $\mathbf{ab}$-index `extPsi` (`Definition 2.2`), `extPsiIota`, `abIndex`, `Proposition 2.3`, `statMon`/`statMonLiteral`, and per-chain $\omega$-identity |
| `ExtendedAbExpansion.lean` | Repaired combinatorial expansion `Theorem 2.4`, `y = 0` expansion, `Corollary 2.5` ($\mathrm{ex}\Psi_P = \omega(\Psi_P)$), and coefficient nonnegativity |
| `AbIndexErrata.lean` | Literal tie-breaking counterexamples (`Fin 3` and $U_{2,2} \cong B_2$) and repairs for `Theorem 2.4` |
| `EvaluationAndGamma.lean` | `Theorem 2.6` (general graded posets), `Corollary 2.8` (`cfHP` in `RatFunc (RatFunc ℚ)`), `Theorems 1.1` & `1.2`, `Corollary 1.3`, and `Remark 1.4` |
| `BraidArrangement.lean` | Real braid hyperplane arrangement $\mathcal{B}_n$, vector matroid `braidMatroid`, and canonical order isomorphism `(braidMatroid n).Flat ≃o BraidPartitionLattice n` |
| `BraidPartitionOrder.lean` | Cover characterization of `Finpartition s` via `mergeParts`, grading of `BraidPartitionLattice n`, block-minimum disappearance, and Chow polynomial transfer |
| `BraidPermutations.lean` | Permutations `BraidPerm n` of $\{2, \dots, n+1\}$, inversion tuples `BraidInvTuple n`, bijection `invSeqEquiv`, `n = 3` table (`Example 3.4`), and descent preservation |
| `BraidPartitionLabeling.lean` | Björner's max-of-min positive $R$-labeling `braidMaxOfMinLabel` on $\Pi_n$, extracted permutation `MaxChain.braidPerm`, and chain-counting `Proposition 3.5` |
| `BraidChow.lean` | `Theorem 3.1` closed formulas for Chow and augmented Chow polynomials of $\Pi_n$ and $\mathcal{B}_n$, and `Example 3.2` explicit computations for $n = 2, 3$ |

## Source Correspondence

| Paper Reference (`24-06_Stu.tex`) | Lean Declaration(s) (`Papers.arxiv_2406_18932.*`) |
| :--- | :--- |
| Section 1, geometric lattice $R$-labeling (lines 193–194) | `stanleyMatroidLabeling`, `stanleyMatroidLabeling_isPosRLabeling`, `stanleyMatroidLabeling_isRLabeling` |
| `Theorem 1.1` (`thm:main1`, lines 202–210) | `chowPoly_matroidFlat_eq_sum_gamma`, `chowPoly_eq_sum_gamma` |
| `Theorem 1.2` (`thm:main2`, lines 212–220) | `augChowPoly_matroidFlat_eq_sum_gamma`, `augChowPoly_eq_sum_gamma` |
| `Corollary 1.3` & `Remark 1.4` (lines 222–236) | `isGammaPositiveAt_chowPoly`, `isGammaPositiveAt_augChowPoly`, `coeff_chowPoly_nonneg`, `coeff_augChowPoly_nonneg`, `isPalindromicAt_chowPoly`, `isPalindromicAt_augChowPoly`, `isSelfReciprocal_chowPoly`, `isSelfReciprocal_augChowPoly`, `isUnimodalFin_chowPoly`, `isUnimodalFin_augChowPoly`, `isLefschetzAt_chowPoly`, `isLefschetzAt_augChowPoly` (and `*_matroidFlat` counterparts) |
| Section 2 preliminaries (lines 265–297) | `relRank`, `totalRank`, `posetMu`, `intervalPoin`, `intervalChi`, `intervalReducedChi`, `poinPoly`, `chiPoly`, `reducedChiPoly`, `TopChain`, `TopChain.chainPoin`, `TopChain.chainReducedChi` |
| `Definition 2.1` (`def:Chow`, lines 304–321) | `chowPoly`, `augChowPoly`, `chiPoly_matroidFlat_eq`, `reducedChiPoly_matroidFlat_eq` |
| `Definition 2.2` & `(2.1)` (`def:extab`, `eq:abindex`, lines 331–362) | `AbAlgebra`, `wtSet`, `TopChain.wtChain`, `extPsi`, `abIndex` |
| `Proposition 2.3` (`prop:iotaapp`, `eq:extpsiiota`, lines 364–377) | `iotaLin`, `extPsiIota`, `varB_mul_extPsiIota_eq` |
| `Theorem 2.4` (`thm:combinatorial-interp`, lines 380–401) | `statMon`, `statMonLiteral`, `extPsi_eq_sum_statMon`, `constOneLabel_isPosRLabeling_fin3`, `extPsi_fin3_ne_sum_statMonLiteral`, `extPsi_fin3_eq_sum_statMon`, `free2TieLabel_isPosRLabeling`, `extPsi_free2_ne_sum_statMonLiteral`, `extPsi_free2_eq_sum_statMon` |
| `Corollary 2.5` & `(2.3)` (`thm:refinement-of-ber`, `eq:abindexeval`, lines 403–422) | `omegaSub`, `abIndex_eq_sum_statMon_empty`, `extPsi_eq_omegaSub_abIndex` |
| `Theorem 2.6` & Remark (`thm:main3`, lines 428–535) | `abEval_neg_X_extPsi`, `abEval_neg_X_extPsiIota`, `reflect_chowPoly`, `reflect_augChowPoly` |
| `Corollary 2.8` (`cor:coarsflagHP`, lines 537–557) | `cfHPNum`, `cfHPNum_eval_neg_X_X`, `cfHP`, `eval₂_denom_cfHP_ne_zero`, `cfHP_eval_neg_X_X` |
| Section 3 braid arrangement & $\Pi_n$ (lines 562–566, 612–616) | `braidSpace`, `braidMatroid`, `BraidPartitionLattice`, `braidFlatOrderIso`, `braidMaxOfMinLabel`, `braidMaxOfMinLabel_isPosRLabeling` |
| `Theorem 3.1` (`thm:typeA`, lines 569–583, 682–686) | `augChowPoly_braidPartitionLattice_eq`, `chowPoly_braidPartitionLattice_eq`, `augChowPoly_braidMatroid_eq_formula`, `chowPoly_braidMatroid_eq_formula` |
| `Example 3.2` (lines 585–610) | `chowPoly_braidMatroid_two`, `augChowPoly_braidMatroid_two`, `chowPoly_braidMatroid_three`, `augChowPoly_braidMatroid_three` (and `BraidPartitionLattice` variants) |
| `Example 3.4` & inversion bijection (lines 624–650) | `BraidPerm`, `BraidInvTuple`, `invSeq`, `invSeq_apply_eq_sub_prefix`, `example_invSeq_three`, `invSeqEquiv`, `invSeq_lt_iff` |
| `Proposition 3.5` (`prop:countingmaxchains`, lines 652–680) | `MaxChain.braidPerm`, `card_maxChain_braidPerm_eq`, `ncard_maxChain_braidPerm_eq` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2406_18932'
lake exe axioms --module 'Papers.arxiv_2406_18932'
```

## Formalization Notes

### 1. Tie-breaking discrepancy in `Theorem 2.4` (`thm:combinatorial-interp`)

- **Source location**: `24-06_Stu.tex` (`2025-10-20` revision of `arXiv:2406.18932`), lines `381--401` (`thm:combinatorial-interp`).
- **Discrepancy**: On lines `385--388`, for a maximal chain $\mathcal{F} = \{\mathcal{F}_0 \prec \dots \prec \mathcal{F}_n\}$ with positive $R$-labeling $\lambda_{\mathcal{F}} = (\lambda_1, \dots, \lambda_n)$ and a subset $E \subseteq \{1, \dots, n\}$, the paper forms the signed sequence $\lambda_{\mathcal{F}, E} = (\lambda'_0, \lambda'_1, \dots, \lambda'_n)$ ($\lambda'_0 = 0$, $\lambda'_i = -\lambda_i$ if $i \in E$, $\lambda'_i = \lambda_i$ if $i \notin E$) and defines the monomial $\mathrm{StatMon}_{\mathcal{F}, E}(\mathbf{a}, \mathbf{b}) = u_0 \cdots u_{n-1}$ literally using weak inequality throughout:
  $$u_i = \begin{cases} \mathbf{a} & \text{if } \lambda'_i \le \lambda'_{i+1}, \\ \mathbf{b} & \text{if } \lambda'_i > \lambda'_{i+1}. \end{cases}$$
  When the positive $R$-labeling $\lambda$ has a tie $\lambda_i = \lambda_{i+1} > 0$ along $\mathcal{F}$ and both $i, i + 1 \in E$, the signed labels satisfy $\lambda'_i = -\lambda_i = -\lambda_{i+1} = \lambda'_{i+1} < 0$. The literal rule $\lambda'_i \le \lambda'_{i+1}$ produces $u_i = \mathbf{a}$, whereas the underlying $\omega$-substitution rule in `Theorem 2.4` (Dorpalen-Barry--Maglione--Stump) requires ties among negated entries to count as descents, i.e., $u_i = \mathbf{b}$ when $i + 1 \in E$ and $\lambda'_i = \lambda'_{i+1}$. Equivalently, the comparison for $u_i$ is strict inequality $\lambda'_i < \lambda'_{i+1}$ whenever $i + 1 \in E$, and weak inequality $\lambda'_i \le \lambda'_{i+1}$ when $i + 1 \notin E$. (Notice that at $i = 0$ with $1 \in E$ and $\lambda_1 > 0$, $\lambda'_0 = 0 > -\lambda_1 = \lambda'_1$, so strictness at $i = 0$ agrees automatically when $\lambda$ is positive, whereas at $i \ge 1$ with $i, i + 1 \in E$ and $\lambda_i = \lambda_{i+1}$, the tie breaks differently.)
- **Formalization & Counterexamples (`Papers/arxiv-2406.18932/AbIndexErrata.lean`)**:
  - Literal definition (`24-06_Stu.tex:385--388`): `Papers.arxiv_2406_18932.statMonLiteral` (`ExtendedAbIndex.lean`).
  - Repaired tie-breaking definition: `Papers.arxiv_2406_18932.statMon` (`ExtendedAbIndex.lean`), matching `Theorem 2.4` and `Corollary 2.5` for all finite graded bounded posets admitting an $R$-labeling (even without strict positivity on edges).
  - Counterexample 1 (the `3`-element graded chain `Fin 3` with constant-`1` positive $R$-labeling `constOneLabel`):
    - `Papers.arxiv_2406_18932.constOneLabel_isPosRLabeling_fin3`: `constOneLabel` is a positive $R$-labeling on `Fin 3`.
    - `Papers.arxiv_2406_18932.fin3_statMonLiteral_ne_statMon`: for $E = \{1, 2\}$, `statMonLiteral` gives $\mathbf{b}\mathbf{a}$ whereas `statMon` gives $\mathbf{b}\mathbf{b}$.
    - `Papers.arxiv_2406_18932.extPsi_fin3_ne_sum_statMonLiteral`: the literal sum over `(F, E)` disagrees with `extPsi (Fin 3)` (specifically at the $y^2$-coefficient of $\mathbf{b}\mathbf{b}$).
    - `Papers.arxiv_2406_18932.extPsi_fin3_eq_sum_statMon`: holds under the tie-breaking definition `statMon`.
  - Counterexample 2 (rank-`2` Boolean geometric lattice `free2Matroid.Flat` for $U_{2,2} \cong B_2$, where `free2Matroid := Matroid.freeOn (Set.univ : Set (Fin 2))`, with positive $R$-labeling `free2TieLabel` mapping $\bot \lessdot \{0\} \mapsto 1$, $\{0\} \lessdot \top \mapsto 1$, $\bot \lessdot \{1\} \mapsto 2$, $\{1\} \lessdot \top \mapsto 1$):
    - `Papers.arxiv_2406_18932.free2TieLabel_isPosRLabeling`: `free2TieLabel` is a positive $R$-labeling on `free2Matroid.Flat`.
    - `Papers.arxiv_2406_18932.extPsi_free2_ne_sum_statMonLiteral`: refutation of the literal `statMonLiteral` expansion on the geometric lattice `free2Matroid.Flat`.
    - `Papers.arxiv_2406_18932.extPsi_free2_eq_sum_statMon`: repaired identity via `statMon`.
- **Scope impact**: All subsequent results in the paper (`Corollary 2.5`, `Theorem 2.6`, `Corollary 2.8`, `Theorems 1.1` & `1.2`, `Corollary 1.3`, `Remark 1.4`, `Theorem 3.1`, `Example 3.2`) are unaffected and hold in full. All refutation and repair theorems above are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 2. Positive-rank hypothesis in `Proposition 2.3` (`prop:iotaapp`)

- **Source location**: `24-06_Stu.tex` (`2025-10-20` revision of `arXiv:2406.18932`), lines `364--377` (`prop:iotaapp`).
- **Details**: `Proposition 2.3` states
  $$\mathbf{b} \cdot \iota(\mathrm{ex}\Psi_P(y, \mathbf{a}, \mathbf{b})) = \sum_{\mathcal{C}_1 = \hat{0}} \mathrm{Poin}_{P,\mathcal{C}}(y) \cdot \mathrm{wt}_{\mathcal{C}}(\mathbf{a}, \mathbf{b}).$$
  When $\mathrm{rank}(P) = 0$ (so $\hat{0} = \hat{1}$), $\mathrm{ex}\Psi_P = 1$ and $\iota(1) = 1$, making the left-hand side $\mathbf{b} \cdot 1 = \mathbf{b}$, whereas the unique chain $\{\hat{1}\}$ has $\mathcal{C}_1 = \hat{0}$ and empty weight $\mathrm{wt}_{\{\hat{1}\}} = 1$, making the right-hand side $1 \ne \mathbf{b}$. As noted in `24-06_Stu.tex` lines `373--375`, the factor $\mathbf{b}$ on the left-hand side comes from $\mathrm{wt}_{\mathcal{C}}(\mathbf{a},\mathbf{b})$ starting with $\mathbf{b}$ at index $0 = \mathrm{rank}(\mathcal{C}_1)$, which requires $\mathrm{rank}(P) \ge 1$.
- **Formalization**: `Papers.arxiv_2406_18932.varB_mul_extPsiIota_eq` (`ExtendedAbIndex.lean`) includes the mathematically required hypothesis `hr : 1 ≤ totalRank P`. All downstream results (`Theorem 2.6`, `Theorems 1.1` & `1.2`, etc.) handle the `totalRank P = 0` case separately.

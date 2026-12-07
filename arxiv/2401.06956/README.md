# Formalization of `arXiv:2401.06956v9`

> This formalization is of v9 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *"A note on rational maps with three branching points on the Riemann
sphere"* by Zhiqiang Wei, Yingyi Wu, and Bin Xu (`arXiv:2401.06956v9`, 2024).

## Source & Attribution

- **Title**: *A note on Rational Maps with three branching points on the Riemann sphere*
- **Author(s)**: Zhiqiang Wei, Yingyi Wu, Bin Xu
- **Copyright**: Copyright © 2024 Zhiqiang Wei, Yingyi Wu, Bin Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.06956 (`arXiv:2401.06956`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Version formalized**: `arXiv:2401.06956v9` (submitted 2024-01-12).
- **Open conjectures**: Conjecture 1 (the Prime Degree Conjecture of Edmonds–Kulkarni–Stong 1984)
  is formalized as the `Prop` definition `Papers.arxiv_2401_06956.PrimeDegreeConjecture` and is
  never assumed as an axiom.
- **Mathematical model**: Rational maps on the Riemann sphere are modeled as finite holomorphic
  maps `TauCeti.RiemannSurface.FiniteHolomorphicMap (OnePoint ℂ) (OnePoint ℂ)` with their canonical
  degree, local multiplicities, branch values, and Möbius `GL (Fin 2) ℂ` action. Existence results
  in Section 3 are constructed via genus-0 weighted bipartite trees (a self-contained proof of the
  genus-0 case of Boccara's cycle-product theorem), filled Belyi pairs, and uniformization of
  compact simply connected Riemann surfaces onto `OnePoint ℂ`.
- **Formalization notes**: One minor omitted hypothesis ($r \neq 0$ in Lemma 1) is documented with a
  verified counterexample and repaired statement in [Formalization Notes](#formalization-notes).

## Section-to-Module Map

| Source section / item | Lean module | Main declarations (`Papers.arxiv_2401_06956.*`) |
| --- | --- | --- |
| §1 Setup, Riemann–Hurwitz, candidate/exceptional data, Conjecture 1 | `Defs.lean` | `fiberPartition`, `branchingDatum`, `totalBranching`, `totalBranching_eq_sum_sub_card`, `IsCandidateBranchingDatum`, `IsSphereCandidateDatum`, `IsRealizableOnSphere`, `IsExceptionalOnSphere`, `CanSplitInto`, `PrimeDegreeConjecture`, `mobiusHom` |
| §1 Theorem 1, Corollaries 1–3 | `PowerFactorization.lean` | `exists_pow_factorization_of_three_branchValues`, `canSplitInto_of_three_branchValues`, `part_le_of_three_branchValues`, `eq_two_and_pair_of_card_two`, `eq_replicate_of_card_eq` |
| §1 Propositions 1–5, Corollary 4 | `ExceptionalData.lean` | `isExceptionalOnSphere_two_k_pair`, `isExceptionalOnSphere_two_k_three_even`, `isExceptionalOnSphere_three_k_odd`, `isExceptionalOnSphere_r_k_ones`, `isExceptionalOnSphere_three_k_diff_parity`, `isExceptionalOnSphere_three_k_mod_three`, `exists_isExceptionalOnSphere_of_not_prime` |
| §2 Lemma 1, Theorem 2 | `PowerFactorization.lean` | `localMultiplicity_zpow_eq`, `localMultiplicity_pow_eq`, `localMultiplicity_pow_zero_counterexample`, `exists_mobius_pow_branchingDatum` |
| §3 Boccara cycle-product existence & Belyi-to-sphere realization | `WeightedTreeBoccara.lean`, `BelyiSphereBridge.lean` | `exists_connected_permutationTriple_with_trivialOrbifoldCoverings`, `exists_rationalMap_of_hasTrivialOrbifoldCoverings` |
| §3 Theorems 3–5, Examples 1–2 | `ExistenceResults.lean` | `isRealizableOnSphere_two_k_pair_iff`, `isRealizableOnSphere_two_k_triple_iff`, `isRealizableOnSphere_two_k_general_iff`, `example_deg_nine_iff`, `example_deg_fifteen_iff` |
| Non-vacuity witnesses (degrees 4, 6, 9, 15) | `ExistenceResults.lean` | `isRealizableOnSphere_deg_{four,six,fifteen}_witness`, `isExceptionalOnSphere_deg_{four,nine,fifteen}_witness` |

## Formalization Notes

This document records mathematical discrepancies encountered during the formalization of
Zhiqiang Wei, Yingyi Wu, and Bin Xu, *"A note on rational maps with three branching points on the
Riemann sphere"*, `arXiv:2401.06956v9` (`main.tex`).

### 1. Missing $r \neq 0$ hypothesis in Lemma 1

- **Location**: `arXiv:2401.06956v9`, Section 2, Lemma 1 (`main.tex`, lines 328–337).
- **Statement in source**: Lemma 1 asserts that for a non-constant holomorphic function
  $g : \mathbb{C} \to \mathbb{C}$ and $z_0 \in \mathbb{C}$ with $g(z_0) \neq 0$, "$g$ and $g^r$,
  for every integer $r$, have the same local degree at $z_0$." In the proof (line 336), the
  leading non-constant Taylor coefficient is written as $rab \neq 0$ (where $a = g(z_0) \neq 0$
  and $b \neq 0$; in fact the coefficient of $(z - z_0)^n$ in $g(z)^r$ is $r a^{r-1} b$).
- **Discrepancy**: For $r = 0$, the function $g^0 \equiv 1$ is constant, so $r a^{r-1} b = 0$ and
  the local degree of $g^0$ at $z_0$ is undefined (zero under `localMultiplicity_const`), whereas
  $g$ has positive local degree at $z_0$. Hence the hypothesis $r \neq 0$ is needed. All
  subsequent applications of Lemma 1 in the paper take $r \ge 2$ and are unaffected.
- **Formalized counterexample**: `Papers.arxiv_2401_06956.localMultiplicity_pow_zero_counterexample`
  in `Papers/arxiv-2401.06956/PowerFactorization.lean` verifies that the non-constant entire
  function $g(z) = z + 1$ satisfies $g(0) = 1 \neq 0$ and `localMultiplicity g 0 = 1`, while
  `localMultiplicity (fun z ↦ (g z) ^ (0 : ℤ)) 0 = 0 ≠ 1`.
- **Repaired formalization**: `Papers.arxiv_2401_06956.localMultiplicity_zpow_eq` (for
  $r \in \mathbb{Z}$ with $r \neq 0$) and `Papers.arxiv_2401_06956.localMultiplicity_pow_eq`
  (for $r \in \mathbb{N}$ with $r \neq 0$) in `Papers/arxiv-2401.06956/PowerFactorization.lean`.

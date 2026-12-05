# Improving Lagarias–Odlyzko Algorithm for Average-Case Subset Sum: Modular Arithmetic Approach

Lean 4 formalization of Antoine Joux and Karol Węgrzycki, *Improving Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach* (`arXiv:2408.16108v1`), exported via `Papers.arxiv_2408_16108`.

## Source & Attribution

- **Title**: *Improving Lagarias-Odlyzko Algorithm For Average-Case Subset Sum: Modular Arithmetic Approach*
- **Author(s)**: Antoine Joux, Karol Węgrzycki
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.16108 (`arXiv:2408.16108v1`)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

All declarations reside in `namespace Papers.arxiv_2408_16108` across ten leaf modules re-exported by `Papers/arxiv_2408_16108.lean`:

| Module | Contents |
| :--- | :--- |
| `CenteredMod.lean` | Centered modular residue `⟦a⟧_p` (`centeredMod`), multiplier matrix `M_p` (`multiplierMatrix`), `IsGoodMultipliers`, Bareiss-based deterministic tester `modularTesterQuery`, polynomial-time computability (`modularTesterQuery_computableInPolyTime`), and 1-to-1 bridge to `Cslib.Complexity.SubsetSum` (`hasSubsetSum_iff_cslib_mem_SubsetSum`). |
| `LagariasOdlyzko.lean` | Uniform probability measures `unifProb` / `jointUnifProb` on `{1, …, Γ}ⁿ`, literal `(n+1) × (n+1)` Lagarias–Odlyzko lattice (`loRows`, `loLattice`), public counterexamples to literal Claim 3.1, and sharp repairs (`claim_LO_repaired`, `claim_LO_augmented`, `claim_LO_augmented_random_e`). |
| `BallCounting.lean` | Integer lattice-point counting in Euclidean balls (`intBallFinset`, `card_intBallFinset_le_volume_ball`), unit-ball volume decay (`four_mul_two_pow_mul_unitBallVol_decay`), and uniform-to-modular probability reduction (`modProb`, `unifProb_le_modProb_add_tail`). |
| `LatticeDuality.lean` | Gram–Schmidt volume `basisVol`, dual and reversed-dual bases (`dualBasis`, `revDualBasis`), LLL reducedness (`IsLLLReduced`, `IsLLLReduced.gso_step`), `impliedGamma`, and deterministic GSO bound core `lem_main_bound_det`. |
| `GeneratingFamily.lean` | Generating modular lattice `modLattice` / `modLatticeReal` (Equation (4.1)) and dual `modLatticeDual`, modular inverse `modInv`, Observation 4.2 (`obs_mu_*`), initial unimodular basis `basisB0Vec`, and volume formula `basisVol_of_span_modLatticeReal`. |
| `ModularAnalysis.lean` | Basis-independent shortness structure `IsGoodModLattice`, Propositions 4.5 & 4.6, Claim 4.4 (`claim_event1`), Lemma 4.3 (`lem_main_bound`), Theorem 1.2 (`thm_multipliers`), and Theorem 1.1 (`thm_main_theorem`). |
| `HermiteBlock.lean` | Hermite constants `hermiteConst` (`γ_w`), Rogers-style upper bound `hermiteConst_le`, `blockSizeFor`, projected block bases `projBlockBasis`, `IsBlockMordellReduced`, and Claim 5.2 (`claim_primal_dual_ineq`). |
| `BlockTransform.lean` | Unimodular row extension via `TauCeti.LinearAlgebra.Submodule.Primitive` (`exists_unimodular_first_row`), block unimodular actions `applyBlockMatrix`, prefix Gram determinants `prefixGramDet`, and GSO block embeddings/projections (`gsoEmbed`, `gsoProj`). |
| `SlideReduction.lean` | Unconditional existence of block-Mordell (slide-reduced) bases for all full-rank integer lattices (`exists_blockMordell_basis`, `blockReduceBasis`, `blockReduceBasis_spec`). |
| `BlockReduction.lean` | Claim 5.3 (`claim_block_gso_ratio_mul`, `claim_block_gso_ratio`), Lemma 5.1 (`lem_main_bound_BKZ_det`, `lem_main_bound_BKZ`), Theorem 1.3 (`thm_block`), and concrete non-degenerate witnesses (`witness_isGoodMultipliers_n2`, `witness_isGoodModLattice_n2`). |

## Paper-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Declaration (`Papers.arxiv_2408_16108.*`) |
| :--- | :--- |
| Theorem 1.1 (`thm:main-theorem` / `thm:main`, `main.tex:273-287, 771-818`) | `thm_main_theorem`, `createModularTester`, `modularTesterQuery_computableInPolyTime`, `modularTesterQuery_iff_hasSubsetSum` |
| Theorem 1.2 / 4.1 (`thm:multipliers`, `main.tex:331-355, 1169-1208`) | `thm_multipliers`, `thm_multipliers_explicit`, `extractMultipliers_isGoodMultipliers` |
| Theorem 1.3 (`thm:block`, `main.tex:415-431`) | `thm_block`, `createBlockModularTester`, `extractMultipliersBlock` |
| Inequality (2.1) (`ineq:LLL3`, `main.tex:627-628`) | `IsLLLReduced.gso_step` |
| Claim 3.1 (`claim:LO`, `main.tex:701-708`) | Counterexamples: `claim_LO_literal_counterexample`, `claim_LO_literal_counterexample_random_e`, `claim_LO_standing_hypotheses_witness`; sharp repairs: `claim_LO_repaired`, `claim_LO_augmented`, `claim_LO_augmented_random_e` (see Formalization Notes) |
| Equation (4.1) (`eq:ll-definition`, `main.tex:845-856`) | `modGenRows`, `modLattice`, `modLatticeReal`, `modLatticeDual`, `basisB0Vec`, `span_basisB0Vec_eq_modLattice`, `basisVol_of_span_modLatticeReal` |
| Observation 4.2 (`obs:mu`, `main.tex:862-908`) | `obs_mu_mem`, `obs_mu_exists`, `obs_mu_unique_modEq`, `obs_mu_formula` |
| Lemma 4.3 (`lem:main-bound`, `main.tex:1017-1024`) | `lem_main_bound_det`, `lem_main_bound` |
| Claim 4.4 (`event1`, `main.tex:1030-1037`) | `claim_event1_of_isGoodModLattice`, `claim_event1_bound`, `claim_event1` |
| Proposition 4.5 (`prop:event-1`, `main.tex:1075-1109`) | `prop_event_1_bound`, `prop_event_1` |
| Proposition 4.6 (`prop:event-2`, `main.tex:1112-1163`) | `prop_event_2_bound`, `prop_event_2` |
| Lemma 5.1 (`lem:main-bound-BKZ`, `main.tex:1219-1230`) | `lem_main_bound_BKZ_det`, `lem_main_bound_BKZ` |
| Claim 5.2 (`ineq:block-ineq`, `main.tex:1248-1255`) | `claim_primal_dual_ineq` |
| Claim 5.3 (`ineq:inside2`, `main.tex:1261-1267`) | `claim_block_gso_ratio_mul`, `claim_block_gso_ratio` |

## Upstream Library Reuse

- **`CslibFrontier` (`CslibFrontier.*`)**:
  - `Cslib.Algorithms.LatticeReduction.lllWith`, `isReduced_lllWith`, `span_lllWith`, `IsReduced`, `realRows`, `intToEuclidean` (`CslibFrontier.Algorithms.LatticeReduction.LLL`) for the verified LLL reduction routine used directly inside `extractMultipliers`, Theorem 1.1, and Theorem 1.2.
  - `Cslib.LinearAlgebra.ratSolve`, `ratSolve_computableInPolyTime`, `ratSolve_eq_some_iff` (`CslibFrontier.LinearAlgebra.Bareiss.PolyTime`) and `Turing.MultiTapeTM.ComputableInPolyTime` (`CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime`) for the polynomial-time deterministic Subset Sum query algorithm `modularTesterQuery`.
  - `Cslib.Complexity.SubsetSum` (`CslibFrontier.Complexity.SubsetSum`) bridged 1-to-1 with `HasSubsetSum` and exported directly in Theorems 1.1 and 1.3.
  - `ZLattice.minimum`, `ZLattice.exists_norm_eq_minimum`, `ZLattice.minimum_le_norm` (`CslibFrontier.Algebra.Module.ZLattice.Minimum`) and `InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq` (`CslibFrontier.Analysis.InnerProductSpace.GramSchmidtOrtho`).
- **`TauCeti` (`TauCeti.*`)**:
  - `TauCeti.LinearAlgebra.Submodule.Primitive` for extending primitive integer vectors to unimodular matrices (`exists_unimodular_first_row`) in `BlockTransform.lean`.
- **`Mathlib` (`Mathlib.*`)**:
  - Gram–Schmidt orthogonalization (`gramSchmidt`, `gramSchmidtCoeff`), Lebesgue volume of Euclidean balls (`EuclideanSpace.volume_ball`, `MeasureTheory.volume_Ico`), `ZLattice` covolumes and Minkowski's convex body theorem (`exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure`), Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`), and `ZMod` arithmetic.

## Formalization Notes

### Claim 3.1 (`claim:LO`, `main.tex:701-708`, `arXiv:2408.16108v1`)

In Section 3 (`main.tex:666-749`), the source preprint reviews the classical Lagarias–Odlyzko reduction using the `(n + 1) × (n + 1)` basis matrix `B` (`loRows`) whose last row is `(0, …, 0, T · K)` and asserts in Claim 3.1 (`claim:LO`, `main.tex:701-708`) that for `e ∈ {0, 1}ⁿ` and `T = ⟨a, e⟩`,
$$\Pr_{a \sim \{1, \ldots, \Gamma\}^n}\!\left[\exists x \in L \setminus \{k \cdot \bar{e} \mid k \in \mathbb{Z}\},\; \|x\| < K\right] \le \frac{(2K + 1)^{n+1}}{\Gamma}.$$
In the proof (`main.tex:745-748`), the union bound restricts the integer multiplier `ℓ` in `∑ a_i w_i = ℓ · T` to `|ℓ| ≤ 2K` (counting `(2K+1)^{n+1}` tuples `(w, ℓ)`), whereas the `(n + 1) × (n + 1)` matrix `B` omits a coordinate recording `ℓ`, so `ℓ` is unconstrained by `‖x‖ < K`.

As a consequence, the literal `(n + 1) × (n + 1)` statement does not hold in general: for `n = 2` and `e = (1, 0)` (so `T = a_1`), whenever `a_1 ∣ a_2` with quotient `ℓ = a_2 / a_1`, the vector `x = (0, 1, 0)` belongs to `loLattice a T K`, is not an integer multiple of `ē = (1, 0, 0)`, and has `‖x‖ = 1 < K`. Because `Pr[a_1 ∣ a_2] ≥ (H_Γ - 1) / Γ = Θ((log Γ) / Γ)` grows faster than `(2K + 1)^3 / Γ` as `Γ → ∞`, the literal inequality fails for every `K ≥ 2` and sufficiently large `Γ`.

In `LagariasOdlyzko.lean`, we formalize both the counterexamples and the sharp repairs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Counterexamples to literal Claim 3.1**:
  - `Papers.arxiv_2408_16108.claim_LO_literal_counterexample`: for every `K ≥ 2`, constructs `Γ > 0` where the literal `(n+1) × (n+1)` probability at `n = 2, e = ![true, false]` strictly exceeds `(2 K + 1)^3 / Γ`.
  - `Papers.arxiv_2408_16108.claim_LO_literal_counterexample_random_e`: establishes the same strict violation when averaged uniformly over `e ∈ {0, 1}²` (matching `main.tex:646`).
  - `Papers.arxiv_2408_16108.claim_LO_standing_hypotheses_witness`: verifies that the standing hypotheses (`γ_LLL > √(4/3)`, `K = ⌈n · γ_LLLⁿ⌉₊ ≥ 2`) hold concretely at `n = 2`, `γ_LLL = 2`, `K = 8`.
- **Sharp repairs**:
  - `Papers.arxiv_2408_16108.claim_LO_repaired`: recovers the exact `(2 K + 1)^{n+1} / Γ` bound when `|ℓ| ≤ K` is imposed explicitly.
  - `Papers.arxiv_2408_16108.claim_LO_augmented` and `Papers.arxiv_2408_16108.claim_LO_augmented_random_e`: recover the exact `(2 K + 1)^{n+1} / Γ` bound on the augmented `(n + 1) × (n + 2)` Lagarias–Odlyzko lattice (`loAugmentedLattice`) whose last row is `(0, …, 0, 1, T · K)`, where `‖x‖ < K` enforces `|ℓ| < K` automatically.

Claim 3.1 is background exposition in Section 3; Theorems 1.1, 1.2, and 1.3 and Sections 4–5 do not depend on Claim 3.1.

### Non-Degenerate Intended-Domain Witnesses

`BlockReduction.lean` includes concrete non-degenerate witnesses establishing joint non-vacuity of the main definitions:

- `Papers.arxiv_2408_16108.witness_isGoodMultipliers_n2`: for `n = 2`, odd prime `p = 101`, weights `a = ![17, 29]`, and multipliers `μ = ![6, 7]`, verifies `IsGoodMultipliers a μ 101` (`det M₁₀₁ = 505 ≠ 0`, row `ℓ₁`-norms `29, 19 < 50.5`) and shows `modularTesterQuery` accepts `T = 46 = 17 + 29` and rejects `T = 20`.
- `Papers.arxiv_2408_16108.witness_isGoodModLattice_n2`: for `n = 2`, prime `p = 101`, and weights `a = ![1, 10]`, verifies `IsGoodModLattice` (`101 ∤ 1`, primal minimum `≥ √101`, dual minimum `≥ 1 / √101`).

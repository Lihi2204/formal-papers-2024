# Formalization of `arXiv:2410.11787v3`

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete Lean 4 formalization of Valery V. Ryzhikov, *"Non-recurrence and divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms"* (`arXiv:2410.11787v3`).

## Source & Attribution

- **Title**: *Non-recurrence and divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms*
- **Author(s)**: Valery V. Ryzhikov
- **Copyright**: Copyright © 2024 Valery V. Ryzhikov (retained under CC BY 4.0).
- **Source**: [https://arxiv.org/abs/2410.11787](https://arxiv.org/abs/2410.11787) (`arXiv:2410.11787`, pinned version `arXiv:2410.11787v3`, submitted 2024-10-15, `arXiv math.DS (2024)`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0, the source paper and this formalization are provided "as-is" without warranties of any kind.
- **Modifications / Adaptation Notice**: AI-generated Lean 4 formalization and accompanying documentation translating and formalizing the mathematical definitions, constructions, and proofs of the source preprint into Lean 4. No endorsement by the original author is implied.

## Scope

- **Axiom footprint**: Every theorem in `Papers.arxiv_2410_11787` depends strictly on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms or external axiom pillars. In particular, the fourth-power correlation summability and singular continuous base spectrum cited in Section 4 (Ryzhikov, *Mat. Sb.* 215:7 (2024)) are proved unconditionally from first principles in the quadratic and cubic $B_3$ Sidon modules (`SidonRankOne`, `CubicSidon*`).
- **Compiled source coverage**: Covers 100% of compiled claims in `main.tex` lines 1–250 (`arXiv:2410.11787v3`); uncompiled draft notes appearing after `\end{document}` are excluded.
- **Suspension models**: Both Theorem 1 (`DivergentAveragesMain.lean`) and the Section 4 non-recurrence constructions (`LinearNonRecurrence.lean`, `SidonSpectrum.lean`) are formalized on the Poisson suspension `(Measure PhaseSpace, phaseVol.poissonLaw)` via `poissonAut`, whose zero-mean Koopman representation is unitarily equivalent via `poissonFockEquiv` to the symmetric Fock exponential operator $\exp(\mathbf{S})$ (shared with the Gaussian suspension remarked in the abstract and Section 2).
- **Source discrepancy notes**: Two minor source discrepancies—the strict inequality `<` in `main.tex:200` and the literal two-block Katok spacer formula in `main.tex:170`—have formal counterexamples, sharp repairs, and complete downstream proofs documented under `## Formalization Notes` below.

## Main Theorems

- `Papers.arxiv_2410_11787.exists_divergent_pq_averages_simple_singular_zeroEntropy` (`DivergentAveragesMain.lean`): Theorem 1 (`main.tex` lines 63–67) for arbitrary sequences `p_seq, q_seq` with `p(n+1) - p(n) → +∞` and `q(n+1) - q(n) → +∞`, yielding zero-entropy Poisson suspensions `S, T` with simple singular spectrum on $L^2(\mu_\circ)$ and simple singular continuous spectrum on $L^2_0(\mu_\circ)$, conjugacy `Tb ∈ [Sb]` in the full group, and divergent Cesàro set-intersection averages $\frac{1}{N} \sum_{n=1}^N \mu_\circ(S^{p(n)} C \cap T^{q(n)} C)$ with Cesàro subsequences converging to $c^2$ and $c$.
- `Papers.arxiv_2410_11787.exists_divergent_pq_averages_L2` and `Papers.arxiv_2410_11787.frantzikinakis_host_n2_n3_divergent` (`DivergentAveragesMain.lean`): the $L^2 / L^\infty$ Koopman correlation formulation (`main.tex` lines 37–43) and explicit specialization to $p(n) = n^2, q(n) = n^3$ answering the Frantzikinakis–Host question.
- `Papers.arxiv_2410_11787.exists_linearNonRecurrent_zeroEntropy_pair` (`LinearNonRecurrence.lean`): Section 4 (`main.tex` lines 180–210) explicit 4-fold mixing zero-entropy Poisson suspension pair `(S_fin, T_fin)` over `sidonRankOneParams` and positive-measure `D'` with `Disjoint (S_fin^[n] '' D') (T_fin^[n] '' D')` for all `n ≥ 1`.
- `Papers.arxiv_2410_11787.exists_linearNonRecurrent_zeroEntropy_singular_lebesgue_pair` (`SidonSpectrum.lean`): full Section 4 theorem (`main.tex` line 43 & lines 181–210) over the cubic $B_3$ Sidon system `cubicSidonParams`, establishing linear non-recurrence together with zero entropy, strong mixing, purely continuous spectrum on $L^2_0(\mu_4)$, nonzero singular continuous spectral witnesses, and nonzero absolutely continuous spectral witnesses whose spectral measures are mutually equivalent with Lebesgue measure on $(-\pi, \pi]$.

## Module Map

Root re-export module: [`Papers/arxiv-2410.11787.lean`](Papers/arxiv_2410_11787/).

| Module | Summary & Key Declarations |
| --- | --- |
| `RankOne` | Cutting-and-stacking tower geometry on `(PhaseSpace, phaseVol)`: `RankOneParams`, `height`, `colStart`, `floorSetIoi`, `equiv`, `measurePreserving`, `floorSwapEquiv`. |
| `RankOneDynamics` | Basic rank-one dynamics: `ergodic`, `isNullFamily`, `dense_span_floorSetIoi_indicator`, `inner_koopman_pow_indicator`. |
| `UnitarySpectrum` | Cyclic and simple unitary Koopman spectrum utilities (`HasSimpleUnitarySpectrum`, `unitarySpectralPVM_diag_conj`). |
| `SpectralProperties` | Simple Koopman spectrum for rank-one automorphisms (`hasSimpleUnitarySpectrum_koopmanOp`) and binary half-identity weak limits (`HasBinaryHalfStages`). |
| `KatokLimits` | Multi-block Katok–Stepin spacer stages (`HasKatokStageAt`, `HasAllKatokStages`) and weak limits to dyadic sub-Markovian polynomials. |
| `GordinHomoclinic` | `poissonAut`, `GordinHomoclinic`, finite-support homoclinic membership for mixing systems (`mem_gordinHomoclinic_of_mixing`), and Poisson lifting. |
| `EntropyApprox` | Auxiliary finite-partition metric entropy approximation lemmas. |
| `RankOneEntropy` | Zero Kolmogorov–Sinai entropy for rank-one Poisson suspensions (`kolmogorovSinaiEntropy_poissonAut_eq_zero`) and finite products (`kolmogorovSinaiEntropy_prod_eq_zero`). |
| `PoissonSpectrum` | `poissonZeroMeanSubspace`, `poissonZeroMeanOp`, `poissonAut_singularSubspace_eq_top`, `poissonZeroMeanOp_continuousSubspace_eq_top`, `poissonZeroMeanOp_singularContinuousSubspace_eq_top`. |
| `PoissonSimpleSpectrum` | Simple spectrum of $\exp(\mathbf{S})$ on Fock/Poisson zero-mean spaces (`hasSimpleUnitarySpectrum_poissonZeroMeanOp`, `hasSimpleUnitarySpectrum_poissonAut`) and `HasTwoBlockKatokStage` / `katok_twoBlock_not_poly`. |
| `KatokTwoBlock` | Overlapping-bound inconsistency (`RankOneParams.literal_katok_formula_inconsistent`), weak limit $\frac{1}{2} I + \frac{1}{2} U$ (`RankOneParams.tendsto_inner_koopmanOp_twoBlock`), and concrete `twoBlockKatokParams_not_poly` witness. |
| `PoissonMixing` | Strong mixing of Poisson suspensions over mixing base automorphisms (`isStronglyMixing_poissonAut_of_mixing`) and iterate/product helpers. |
| `DivergentAverages` | Base Section 3 rank-one parameters `divergentParams` interleaving binary half-identity, Katok-spacer, and two-column permutation stages. |
| `ConjConstruction` | Shell floor-permutation conjugacy `conjPermEquiv`, `conjBaseEquiv ∈ [S]` (`conjBaseEquiv_mem_fullGroup`), and disjoint/aligned floor identities `(1)` and `(2)`. |
| `DivergentAveragesMain` | Theorem 1 (`exists_divergent_pq_averages_simple_singular_zeroEntropy`), $L^2/L^\infty$ formulation (`exists_divergent_pq_averages_L2`), and `(n^2, n^3)` specialization (`frantzikinakis_host_n2_n3_divergent`). |
| `SidonRankOne` | Explicit quadratic Sidon rank-one construction `sidonRankOneParams`, strong mixing (`sidonRankOne_mixing`), and fourth-power correlation summability (`sidonRankOne_summable_fourth`). |
| `LinearNonRecurrence` | Involutive swap cylinder `poissonSwapCylinder`, sharp overlap repair (`poisson_overlap_le_base_overlap`), strict overlap counterexample (`counterexample_strict_overlap_bound`), and 4-fold linear non-recurrence (`exists_linearNonRecurrent_zeroEntropy_pair`). |
| `CubicSidonRankOne` | Cubic $B_3$ Sidon rank-one parameters `cubicSidonParams` and 3-term Sidon column-offset separation (`cubic_colDiff3_sep`, `cubic_colDiff_sep`). |
| `CubicSidonOverlap` | Stage-$(j+1)$ overlap estimates (`cubicSidon_floor_overlap_le`), weak convergence to `0`, and strong mixing (`cubicSidon_mixing`). |
| `CubicSidonMoments` | Trigonometric Riesz-product majorants (`cubicSidonMajorant`) and exponential $L^1$ decay (`cubicSidon_riesz_sphere_prod_integral_le`). |
| `CubicSidonFourth` | Fourth-power summability (`cubicSidon_summable_fourth`) and explicit quantitative tail bounds (`cubicSidon_fourth_floorZero_two_tail_le`). |
| `CubicSidonSingular` | Purely singular continuous base Koopman spectrum (`cubicSidon_base_singularContinuousSubspace_eq_top`) via Borel–Cantelli Riesz-product bounds. |
| `SummableSpectrum` | Fejér $\ell^1$ diagonal dominance (`mutualAC_restrict_Ioc_of_summable_diag_dominant`), power/conjugacy spectral transfer, `zeroMeanSubspace`, `zeroMeanOp`, `lpLiftFst`, and `lpProd`. |
| `SidonSpectrum` | One-particle Poisson chaos transfer (`oneParticlePoisson`), 4-fold cubic Sidon pair (`cubicFourFold_spec`), and `exists_linearNonRecurrent_zeroEntropy_singular_lebesgue_pair`. |

## Formalization Notes

This section records two minor source-text discrepancies in Valery V. Ryzhikov, *"Non-recurrence and divergent $\bf ({p(n)},{q(n)})$-averages for deterministic automorphisms"* (`main.tex`, `arXiv:2410.11787v3`, compiled lines 1–250), each equipped with a formal counterexample under the standing hypotheses of the paper, a sharp repaired statement, and complete `sorry`-free proofs of all downstream theorems under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Non-strict inequality in the Section 4 cylinder overlap bound (`main.tex:200`, `arXiv:2410.11787v3`)

- **Compiled source location**: `main.tex`, line 200 (`\section{Linear non-recurrence}`), `arXiv:2410.11787v3`.
- **Literal source statement**:
  $$\mu_\circ(RD \cap T^{-n}RT^n D) < \mathrm{const} \cdot \mu(\mathbf{T}^n F \cap F).$$
- **Mathematical discrepancy**: When $\mu(\mathbf{T}^n F \cap F) = 0$, the left-hand side is $0$ (because $\mathbf{T}^{-n}\mathbf{R}\mathbf{T}^n$ acts identically on $F$ outside a null set, making $(T^{-n}RT^n)^{-1}D$ agree with $D$ up to a null set while $RD \cap D = \emptyset$), whereas any non-negative measure cannot be strictly less than $\mathrm{const} \cdot 0 = 0$.
- **Lean 4 counterexample**: `Papers.arxiv_2410_11787.counterexample_strict_overlap_bound` (`Papers/arxiv-2410.11787/LinearNonRecurrence.lean`), instantiated on `sidonRankOneParams` with distinct stage-`3` floors `E = floor 0`, `E' = floor 2`, `F = E ∪ E'`, and `n = 1`: all standing assumptions of Section 4 hold (strongly mixing base rank-one automorphism, involutive floor swap `R`, positive-measure cylinder `D = C(E, 0) ∩ C(E', 1)` with `Disjoint (R '' D) D`), while $\mathrm{phaseVol}(T_{\mathrm{base}}^{1} F \cap F) = 0$, refuting strict `< C * 0` for every `C : ℝ≥0∞`.
- **Sharp repair**: Replace `<` by non-strict `≤` with explicit constant `2`, formalized in `Papers.arxiv_2410_11787.poisson_overlap_le_base_overlap` (`Papers/arxiv-2410.11787/LinearNonRecurrence.lean`):
  $$\mu_\circ(RD \cap (T^{-n} \circ R \circ T^n)^{-1} D) \le 2 \cdot \mathrm{phaseVol}(T_{\mathrm{base}}^n F \cap F).$$
- **Downstream status**: All Section 4 results (`Papers.arxiv_2410_11787.sidonFourFold_spec`, `Papers.arxiv_2410_11787.exists_linearNonRecurrent_zeroEntropy_pair`, `Papers.arxiv_2410_11787.cubicFourFold_spec`, and `Papers.arxiv_2410_11787.exists_linearNonRecurrent_zeroEntropy_singular_lebesgue_pair`) are proved in full from the repaired bound.

### 2. Two-block Katok-spacer formula in Section 3 (`main.tex:170`, `arXiv:2410.11787v3`)

- **Compiled source location**: `main.tex`, line 170 (`\bf Modification. \rm`), `arXiv:2410.11787v3`.
- **Literal source statement**:
  *"For some rare set of stages $j$, we can modify the parameters of the above construction $\mathbf{S}$ so that the weak closure of its powers will possesses all possible polynomial. For this let $r_j = 2j$, $s_j(i) = 0$ as $i \le j$, and $s_j(i) = 1$ as $i \le 2j$ (Katok's spacers). This provides simple spectrum for the operator $\exp(\mathbf{S})$."*
- **Mathematical discrepancy**: Literally, the overlapping index ranges $i \le j$ ($s_j(i) = 0$) and $i \le 2j$ ($s_j(i) = 1$) contradict each other at $i = 1$ for every $j \ge 1$. On the intended piecewise two-block interpretation (`Papers.arxiv_2410_11787.RankOneParams.HasTwoBlockKatokStage`: $r_j = 2j$ columns whose spacers are $0$ on the first $j$ columns and $1$ on the remaining $j$ columns), the stage height satisfies $h_{j+1} = 2j \cdot h_j + j$. Along stage $j$, column $i < j$ advances by $h_j + 1$ steps (net shift $+1$ inside each subsequent column, giving $U$) and column $j \le i < 2j$ advances by $h_j + 1$ steps with spacer $1$ (net shift $0$, giving $I$). Consequently, as $j \to \infty$ along such stages, the weak operator limit of $U^{h_j + 1}$ is $\frac{1}{2} I + \frac{1}{2} U$ alone, rather than all sub-Markovian polynomials in $U$.
- **Lean 4 counterexamples**:
  - `Papers.arxiv_2410_11787.RankOneParams.literal_katok_formula_inconsistent` (`Papers/arxiv-2410.11787/KatokTwoBlock.lean`): proves `False` from the literal overlapping bounds $1 \le i \le j \implies s(i) = 0$ and $1 \le i \le 2j \implies s(i) = 1$.
  - `Papers.arxiv_2410_11787.RankOneParams.tendsto_inner_koopmanOp_twoBlock` (`Papers/arxiv-2410.11787/KatokTwoBlock.lean`): proves weak convergence of $U^{h_{j_k} + 1}$ to $\frac{1}{2} I + \frac{1}{2} U$ along any strictly increasing sequence of two-block Katok stages `HasTwoBlockKatokStage` (`PoissonSimpleSpectrum.lean`, height recursion `Papers.arxiv_2410_11787.RankOneParams.height_succ_of_hasTwoBlockKatokStage`).
  - `Papers.arxiv_2410_11787.RankOneParams.katok_twoBlock_not_poly` (`Papers/arxiv-2410.11787/PoissonSimpleSpectrum.lean`), `Papers.arxiv_2410_11787.twoBlockKatokParams`, and `Papers.arxiv_2410_11787.twoBlockKatokParams_not_poly` (`Papers/arxiv-2410.11787/KatokTwoBlock.lean`): constructs an explicit `RankOneParams` instance with `HasTwoBlockKatokStage` along odd stages `2 * k + 1` and proves concrete separation `(1 / 2) * ⟪f₀, f₀⟫ + (1 / 2) * ⟪U f₀, f₀⟫ ≠ ⟪U^2 f₀, f₀⟫` on the stage-`0` floor vector `f₀`.
- **Sharp repair**: Use the standard multi-block Katok–Stepin spacer configuration `Papers.arxiv_2410_11787.RankOneParams.HasKatokStageAt` and `Papers.arxiv_2410_11787.RankOneParams.HasAllKatokStages` (`Papers/arxiv-2410.11787/KatokLimits.lean`), partitioning $r_j = 2^M q_j$ columns into $2^M$ equal blocks with prescribed cumulative spacer shifts reproducing any finite list of exponents and dyadic weights $(a_i / 2^M)$, realized in `Papers.arxiv_2410_11787.divergentParams_hasAllKatokStages` (`Papers/arxiv-2410.11787/DivergentAverages.lean`).
- **Downstream status**: Simple spectrum of the Poisson suspension (`Papers.arxiv_2410_11787.hasSimpleUnitarySpectrum_poissonZeroMeanOp`, `Papers.arxiv_2410_11787.hasSimpleUnitarySpectrum_poissonAut`) and all forms of Theorem 1 (`Papers.arxiv_2410_11787.exists_divergent_pq_averages_simple_singular_zeroEntropy`, `Papers.arxiv_2410_11787.exists_divergent_pq_averages_L2`, `Papers.arxiv_2410_11787.frantzikinakis_host_n2_n3_divergent`) are proved in full under the repaired construction.

### 3. Minor typographical notes in compiled TeX

The following purely notational slips in `main.tex` do not affect any mathematical claim and are handled directly in the formalization:

- `main.tex:138`: the image block writes `(p(n)+2h_j, q(n)+2h_j+1, ..., q(n)+4h_j-1)` for `(p(n)+2h_j, p(n)+2h_j+1, ..., p(n)+4h_j-1)`, matching equation `(1)` on lines 148–149 (`ConjConstruction.lean`).
- `main.tex:177–178`: the cylinder argument of $T^{q(n)}$ is printed as $T^{q(n)}A$ in $\mu_\circ(S^{p(n)}C \cap T^{q(n)}A)$ instead of $T^{q(n)}C$, matching line 176 and Theorem 1 (`DivergentAveragesMain.lean`).

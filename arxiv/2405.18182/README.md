# Drawing with Distance (`arXiv:2405.18182`)

> This formalization is of v6 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Bart Jacobs, *Drawing with Distance*, Logical Methods in Computer Science,
Volume 21, Issue 2 (April 30, 2025) `lmcs:13680` (`arXiv:2405.18182`).

## Formalization Notes

Source: Bart Jacobs, *Drawing with Distance*, Logical Methods in Computer Science, Volume 21,
Issue 2 (April 30, 2025) `lmcs:13680`, DOI `10.46298/lmcs-21(2:11)2025` (`arXiv:2405.18182`,
version `v2`, staged TeX: `draw-isometries-journal.tex`).

Two minor boundary and normalization discrepancies in the compiled source text were identified and
resolved during formalization:

### 1. Boundary draw size $K = 0$ in Lemma 8.1(4) and Theorem 8.2

- **Source location**: `draw-isometries-journal.tex`, Section 8, Lemma 8.1 (lines 3689–3731; proof
  at lines 3782–3838) and Theorem 8.2 (lines 3873–3888).
- **Note**: Unlike Theorem 7.3 (line 3618) and Theorem 9.3 (line 4252), which explicitly require
  positive draw size $K > 0$, Lemma 8.1 is stated for an arbitrary natural number $K$
  ($\mathrm{DD} : \mathcal{M}[K + 1](X) \to \mathcal{D}(\mathcal{M}[K](X))$) and Theorem 8.2 is
  stated for $L \ge K$ ($\mathrm{hg}[K] : \mathcal{M}[L](X) \to \mathcal{D}(\mathcal{M}[K](X))$)
  without excluding $K = 0$. While $1$-Lipschitz shortness holds for all $K \in \mathbb{N}$
  (respectively all $0 \le K \le L$), the isometric equality fails at $K = 0$ whenever $L \ge 1$ and
  the metric space $X$ contains at least two distinct points: $\mathcal{M}[0](X)$ consists of the
  single empty multiset $\mathbf{0}$, so $\mathcal{D}(\mathcal{M}[0](X))$ is a singleton and both
  $\mathrm{DD}$ (at $K = 0$) and $\mathrm{hg}[0]$ (for $L \ge 1$) map all urns to $1|\mathbf{0}\rangle$
  at Kantorovich distance $0$, even when $d_{\mathcal{M}[L](X)}(\upsilon, \upsilon') > 0$. (In the
  source proof of Lemma 8.1(4), line 3805 divides by $K$, and Lemma 8.1(2) applies
  $\mathrm{Flrn} : \mathcal{M}[K](X) \to \mathcal{D}(X)$, which is defined at line 847 only for
  $K \in \mathbb{N}_{> 0}$.)
- **Counterexamples and formal resolution**: In
  `Papers/arxiv_2405_18182/MultinomialAndHypergeometric.lean`, $1$-Lipschitz shortness is proved for
  all $K \in \mathbb{N}$ (`Papers.arxiv_2405_18182.probProjDrawLem_drawDelete_short`) and all
  $0 \le K \le L$ (`Papers.arxiv_2405_18182.lipschitzWith_hypergeometric`); isometric preservation
  is proved for $0 < K$ (`Papers.arxiv_2405_18182.probProjDrawLem_drawDelete_isometry`) and
  $0 < K \le L$ (`Papers.arxiv_2405_18182.hypgeomIsomThm`), accompanied by the exact
  characterizations `Papers.arxiv_2405_18182.isometry_drawDelete_iff`
  ($0 < K \lor \mathrm{Subsingleton}\,X$) and
  `Papers.arxiv_2405_18182.isometry_hypergeometric_iff`
  ($0 < K \lor L = 0 \lor \mathrm{Subsingleton}\,X$) as well as explicit counterexamples on
  $\mathbb{N}$ at $K = 0, L = 1$ (`Papers.arxiv_2405_18182.not_isometry_drawDelete_zero_nat` and
  `Papers.arxiv_2405_18182.not_isometry_hypergeometric_zero_one_nat`).

### 2. Omitted $1 / K$ normalization factor ($K = 5$) in Example 6.5

- **Source location**: `draw-isometries-journal.tex`, Section 6, Example 6.5 (lines 3109–3142).
- **Note**: For $X = \{1, 2, 3\} \subseteq \mathbb{N}$ with standard distance and
  size-$5$ multisets $\varphi = 3|1\rangle + 2|3\rangle$ and
  $\varphi' = 1|1\rangle + 3|2\rangle + 1|3\rangle$, Definition 6.1 (lines 2484–2522) normalizes
  multiset coupling costs by $1 / K$ via
  $\mathrm{Flrn}(\tau) \models d_X = \frac{1}{K} \sum_{x, x'} \tau(x, x') d_X(x, x')$ (as in
  Example 6.2 at line 2575 and Example 9.4 at line 4333). Under Definition 6.1,
  $d(\varphi, \varphi') = 3 / 5$, and the four couplings in $\mathrm{mzip}(\varphi, \varphi')$ have
  normalized expected distances $7 / 5, 1, 1, 3 / 5$, yielding weighted expectation
  $\frac{3}{10} \cdot \frac{7}{5} + \frac{3}{10} \cdot 1 + \frac{1}{10} \cdot 1 +
  \frac{3}{10} \cdot \frac{3}{5} = 1$. Lines 3113 and 3132–3142 omit division by $K = 5$ and display
  the unnormalized multiset sums $5 \cdot d(\varphi, \varphi') = 3$ and $5 \cdot 1 = 5$ (matching
  the unnormalized script comment at lines 3155–3171). The mathematical point of Example 6.5 — that
  averaging coupling costs under $\mathrm{mzip}(\varphi, \varphi')$ does not recover the Kantorovich
  distance — holds under both conventions ($1 \ne 3 / 5$ and $5 \ne 3$).
- **Counterexample and formal resolution**: In `Papers/arxiv_2405_18182/Examples.lean`, the exact
  four-coupling distribution of $\mathrm{mzip}(\varphi, \varphi')$ is verified
  (`Papers.arxiv_2405_18182.mzip_ex65_eval`), Definition 6.1's normalized distance is proved to be
  $3 / 5$ (`Papers.arxiv_2405_18182.dist_ex65Phi`) rather than $3$
  (`Papers.arxiv_2405_18182.dist_ex65Phi_ne_three`) with normalized `mzip` expectation $1 \ne 3 / 5$
  (`Papers.arxiv_2405_18182.expect_mzip_ex65_flrn_dist`,
  `Papers.arxiv_2405_18182.expect_mzip_ex65_flrn_dist_ne_dist`), and the unnormalized coupling
  sums $7, 5, 5, 3$ with expectation $5 \ne 3$ are also recorded
  (`Papers.arxiv_2405_18182.ex65UnnormCost_eval`,
  `Papers.arxiv_2405_18182.expect_mzip_ex65_unnormCost`,
  `Papers.arxiv_2405_18182.expect_mzip_ex65_unnormCost_ne_five_mul_dist`).

## Source & Attribution

- **Title**: *Drawing with Distance*
- **Author(s)**: Bart Jacobs
- **Copyright**: Copyright © 2025 Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.18182 (`arXiv:2405.18182v6`); DOI: https://doi.org/10.46298/lmcs-21(2:11)2025; Logical Methods in Computer Science, Volume 21, Issue 2 (April 30, 2025) lmcs:13680
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, theorem, corollary, fact, remark, appendix proof, and worked
example in `draw-isometries-journal.tex` is formalized in Lean 4
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom
axioms, zero megatheorems, and zero conditional conjecture hypotheses:

- Notice that Fact 4.5 (integrality of optimal transport couplings for $K$-fractional marginals) and
  the continuous Dirichlet–multinomial mixture representation of Pólya draws in Section 11
  (Proposition 11.4), which the paper states from external textbooks, are both proved from first
  principles under standard Lean axioms (via Birkhoff–von Neumann convex-hull matching in
  `PaperLib.MeasureTheory.OptimalTransport.FractionalCoupling` and mixed moments of
  `TauCeti.Probability.dirichletMeasure`, respectively).
- The empirical heat-map plot referenced at line 5087 (`binary-polya-distance`) is an illustrative
  figure rather than a mathematical claim; the underlying limit formula of Proposition 11.4 is
  proved in `Papers.arxiv_2405_18182.largePolyaDrawProp`.
- Two minor statement / normalization notes (the $K = 0$ boundary case in Section 8 and an omitted
  $1 / 5$ normalization factor in Example 6.5) are documented with explicit counterexamples in
  `## Formalization Notes`.

## Shared Upstream Foundations

- `PaperLib.MeasureTheory.OptimalTransport.ArensEells` and
  `PaperLib.MeasureTheory.OptimalTransport.FiniteProbMonad`: finitely supported probability
  distributions `OptimalTransport.FiniteProbMeasure`, monadic/Kleisli structure, couplings,
  expectation (`FiniteProbMeasure.integral`), variance, and total variation distance.
- `PaperLib.MeasureTheory.OptimalTransport.FiniteKantorovich` and
  `PaperLib.Topology.BMetricSpace.Lipschitz`: $\ell^1$ product / power spaces (`WithLp 1`,
  `PiLp 1`), Farkas' lemma, strong linear-programming and Kantorovich–Rubinstein duality with
  attainment on `MetricSpace (FiniteProbMeasure X)`, tensorization isometry, i.i.d. scaling, and
  discrete-metric (`BMetric.DiscreteMetric`) total variation bounds.
- `PaperLib.MeasureTheory.OptimalTransport.FractionalCoupling`: $K$-fractional distributions
  `FiniteProbMeasure.IsFractional`, tuple empirical distributions
  `FiniteProbMeasure.empiricalOfFn`, and Birkhoff–von Neumann existence of $K$-fractional optimal
  Kantorovich couplings.
- `TauCeti.Probability.Distributions.Dirichlet.{Basic,MixedMoments}` and
  `Mathlib.InformationTheory.KullbackLeibler.Basic`: continuous Dirichlet measure and mixed
  polynomial moments, and measure-theoretic Kullback–Leibler divergence `InformationTheory.klDiv`.

## Module Map (`namespace Papers.arxiv_2405_18182`)

| Module | Sections Covered | Principal Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2405_18182/Defs.lean` | §2, §6 (Definition 6.1, Lemma 6.3), Appendix B (Lemma B.1, Theorem B.2) | `KantorovichSym`, `acc`, `arr`, `flrn`, `dcplPair`, `dcpl`, `decouple_acc_zip`, `decouple_preimage_eq`, `mltMetricEqn`, `isometry_flrn`, `isometry_nsmulSym`, `lipschitzWith_add_sym`, `lipschitzWith_map_sym`, `lipschitzWith_acc`, `dist_arr` |
| `Papers/arxiv_2405_18182/KantorovichAndMzip.lean` | §3, §4, §5, §6 (Proposition 6.4, `pml`), Appendix A (Lemma A.1, Kantorovich duality) | `IsShort`, `metLipProdLem_tuple`, `metLipProdLem_prodMap`, `zipLem`, `concatLem`, `farkasLem_eq`, `farkasLem_le_pos`, `dstMetricEqn`, `dstMetricTensorProp_two`, `dstMetricTensorProp_iid`, `fractionalDstFact`, `tvdLem`, `tvdDiscreteProp`, `kantorovichTotalVariationProp`, `mzip`, `mzipLp`, `mzipProp_short`, `mzipProp_isometry`, `pml`, `isShort_pml` |
| `Papers/arxiv_2405_18182/MultinomialAndHypergeometric.lean` | §7, §8, §12 (Proposition 12.1) | `multinomial`, `multinomial_apply`, `flrnMulnomProp_bind_flrn`, `mulnomIsomThm`, `projDelete`, `drawDelete`, `probProjDrawLem_drawDelete_isometry`, `hypergeometric`, `hypergeometric_apply`, `hypgeomIsomThm`, `isometry_hypergeometric_iff`, `finiteProbKLDiv`, `klDivMultinomialProp`, `klDiv_toMeasure_multinomial` |
| `Papers/arxiv_2405_18182/PolyaIsometry.lean` | §9 | `polya`, `polya_apply`, `polyaFlrnProp`, `projStoreAdd`, `projStoreAddIter`, `seqPolya`, `lipschitzWith_seqPolya`, `projStoreAddLem_iter`, `polyaIsomThm` |
| `Papers/arxiv_2405_18182/LargeUrnsAndDraws.lean` | §10, §11 | `coefficientLimitEqn`, `coefficientLimitLem`, `urnOfCounts`, `drawLimitProp_hyp`, `drawLimitProp_pol`, `drawDistanceLimitThm_hyp`, `drawDistanceLimitThm_pol`, `varLem_eq`, `varLem_abs_le`, `largeDrawThm`, `largeDrawCor`, `polyaViaMulnomEqn_urn`, `polyaViaMulnomEqn`, `largePolyaDrawProp`, `largePolyaDrawProp_full` |
| `Papers/arxiv_2405_18182/Examples.lean` | §1 RGB Intro, Examples 4.2, 4.6, 6.2, 6.5, 7.1, 9.4 | `dist_hypergeometric_introUrn_eq_dist`, `dist_ex42Omega`, `ex46Sigma_notMem_range_flrn_four`, `dist_ex62Phi`, `mzip_ex65_eval`, `expect_mzip_ex65_flrn_dist_ne_dist`, `dist_multinomial_ex71Omega_eq_dist`, `dist_polya_ex94Urn_eq_dist` |
| `Papers/arxiv_2405_18182.lean` | Umbrella export | Re-exports all six leaf modules |

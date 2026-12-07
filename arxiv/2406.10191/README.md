# Sobolev Spaces of Vector-Valued Functions on Compact Groups (`arXiv:2406.10191v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization of Yaogan Mensah, *"Sobolev spaces of vector-valued functions on compact groups"* (`arXiv:2406.10191v3`, 2024-06-14), in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero additional axioms.

## Formalization Notes

All references below are to the compiled text of Yaogan Mensah, *"Sobolev spaces of vector-valued functions on compact groups"* (`main.tex`, `arXiv:2406.10191v3`, `2024-06-14`). Section 2 (`main.tex:121-123, 137`) recalls the $L^2(G, E)$ Fourier inversion formula and isometric Plancherel correspondence $L^2(G, E) \simeq \mathscr{S}_2(\widehat{G}, E)$ from Assiamoua and Olubummo (`\cite{Assiamoua}`), where $E$ is assumed to be a Hilbert space, and Section 3 then applies them—along with the vector-valued inverse Hausdorff–Young inequality from Garc\'{\i}a-Cuerva and Parcet (`\cite{Garcia}`)—to an arbitrary complex Banach space $E$ in Theorems 3.1, 3.3, and 3.9. By Kwapie\'n's theorem, $L^2(G, E)$ satisfies Plancherel's isometry for infinite compact $G$ only when $E$ is isomorphic to a Hilbert space, and the inverse Hausdorff–Young inequality $\|f\|_{L^{\alpha'}} \le C \|\widehat{f}\|_{\mathscr{S}_\alpha}$ ($1 < \alpha < 2$) holds only when $E$ has Fourier type $\alpha$ (with constant $1$ when $E$ is a Hilbert space).

### 1. Theorem 3.1 (`main.tex:158-163`, `arXiv:2406.10191v3`): Completeness of $H_\gamma^s(G, E)$

- **Source statement** (`arXiv:2406.10191v3`, `main.tex:158-163`): Theorem 3.1 states that $H_\gamma^s(G, E)$ is a Banach space for an arbitrary complex Banach space $E$ and $s \ge 0$, arguing that $f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ is an isometric bijection onto $\mathscr{S}_2(\widehat{G}, E)$.
- **Note**: While $f \mapsto (1 + \gamma(\sigma)^2)^{s/2}\widehat{f}$ is always a linear isometry into $\mathscr{S}_2(\widehat{G}, E)$ by definition of the $H_\gamma^s(G, E)$ norm, its image need not be all of $\mathscr{S}_2(\widehat{G}, E)$ or even closed in $\mathscr{S}_2(\widehat{G}, E)$ when $E$ is not Hilbert-isomorphic and $\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^s = \infty$. In fact, $H_\gamma^s(G, E)$ can fail to be complete.
- **Lean counterexample**: `Papers.arxiv_2406_10191.not_completeSpace_sobolevSpace_circle_l1` in `Papers/arxiv_2406_10191/Counterexamples.lean` proves that for $G = \mathrm{Circle}$, $E = \ell^1(\mathbb{N}, \mathbb{C})$, $\gamma \equiv 0$, and every $s \in \mathbb{R}$, the sequence $f_N(z) = \sum_{m=0}^{N-1} (m + 1)^{-3/4} z^m e_m$ is Cauchy in $H_0^s(\mathrm{Circle}, \ell^1)$ because $\sum_{m=0}^\infty (m + 1)^{-3/2} < \infty$, yet has no limit $g \in H_0^s(\mathrm{Circle}, \ell^1)$ because any limit would belong to $L^1(\mathrm{Circle}, \ell^1)$ and satisfy $\sum_{m=0}^{N-1} (m + 1)^{-3/4} \le \int_{\mathrm{Circle}} \|g(z)\|_{\ell^1}\,dz < \infty$ for all $N$, contradicting divergence of $\sum (m + 1)^{-3/4}$. Thus `¬ CompleteSpace (SobolevSpace Circle l1Seq (fun _ ↦ 0) s)`.
- **Amended statements formalized**:
  - When $E$ is a complex Hilbert space and $0 \le s$, `sobolevEquivSchatten` constructs the surjective linear isometric equivalence $H_\gamma^s(G, E) \simeq_{\mathbb{C}} \mathscr{S}_2(\widehat{G}, E)$ and `completeSpace_sobolevSpace_hilbert` proves `CompleteSpace (SobolevSpace G E γ s)`.
  - For an arbitrary complex Banach space $E$ satisfying the supercritical weight summability condition $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$, `sobolevEquivSchattenOfSummable` and `completeSpace_sobolevSpace_of_summable` prove completeness via uniform $\mathscr{S}_1$ Fourier synthesis.

### 2. Theorem 3.3 (`main.tex:171-182`, `arXiv:2406.10191v3`): Continuous Embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$

- **Source statement** (`arXiv:2406.10191v3`, `main.tex:171-182`): Theorem 3.3 states that $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ with $\|f\|_{L^2} \le \|f\|_{H_\gamma^s}$ for an arbitrary complex Banach space $E$ and $s \ge 0$, using $\|f\|_{L^2}^2 = \|\widehat{f}\|_{\mathscr{S}_2}^2$.
- **Note**:
  1. Even in finite dimension, the constant-$1$ inequality $\|f\|_{L^2} \le \|f\|_{H_\gamma^s}$ can fail when $E$ is not Hilbertian.
  2. In infinite dimension, the embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ can fail to be bounded altogether (for any constant $C$) when $E$ lacks cotype/Hilbert structure.
- **Lean counterexamples** (in `Papers/arxiv_2406_10191/Counterexamples.lean`):
  - `not_norm_toLp_le_sobolev_finiteDim`: For $G = O(1)$ (order $2$), $E = \ell^\infty_2(\mathbb{C})$, $\gamma \equiv 0$, and every $s \in \mathbb{R}$, $f(1) = (1, 0), f(-1) = (0, 1)$ satisfies $\|f\|_{L^2} = 1 > 1/\sqrt{2} = \|f\|_{H_0^s}$.
  - `not_bounded_sobolev_to_L2_circle_l1`: For $G = \mathrm{Circle}$, $E = \ell^1(\mathbb{N}, \mathbb{C})$, $\gamma \equiv 0$, and every $s \in \mathbb{R}$, $f_N(z) = \sum_{m=0}^{N-1} z^m e_m$ satisfies $\|f_N\|_{L^2} = N$ and $\|f_N\|_{H_0^s} = \sqrt{N}$, so no $C \in \mathbb{R}$ satisfies $\|f\|_{L^2} \le C \|f\|_{H_0^s}$.
- **Amended statements formalized**:
  - When $E$ is a complex Hilbert space and $0 \le s$, `sobolevToL2Hilbert` and `norm_sobolevToL2Hilbert_le` prove $\|f\|_{L^2} \le \|f\|_{H_\gamma^s}$.
  - For an arbitrary complex Banach space $E$ under supercritical weight summability $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$, `sobolevToL2OfSummable` and `norm_sobolevToL2OfSummable_le` prove the continuous embedding with $\|f\|_{L^2} \le C(\gamma, s) \|f\|_{H_\gamma^s}$.

### 3. Theorem 3.9 (`main.tex:260-299`, `arXiv:2406.10191v3`): Subcritical Embedding $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$

- **Source statement** (`arXiv:2406.10191v3`, `main.tex:260-299`): For $t > s > 0$, $\alpha' = 2t/(t - s)$, and $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$, Theorem 3.9 states for an arbitrary complex Banach space $E$ that $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$ with
  $$\|f\|_{L^{\alpha'}} \le \left(\sum_{\sigma \in \widehat{G}} \frac{d_\sigma^3}{(1 + \gamma(\sigma)^2)^t}\right)^{\frac{s}{2t}} \|f\|_{H_\gamma^s},$$
  citing the inverse Hausdorff–Young inequality $\|f\|_{L^{\alpha'}} \le \|\widehat{f}\|_{\mathscr{S}_\alpha}$ for $\alpha = 2t/(s + t) \in (1, 2)$.
- **Note**: In Garc\'{\i}a-Cuerva and Parcet (`\cite{Garcia}` in the paper), the vector-valued Hausdorff–Young and inverse Hausdorff–Young inequalities in $L^{\alpha'}(G, E)$ require $E$ to have Fourier type $\alpha$ (with constant $1$ when $E$ is a Hilbert space). Without a Fourier-type or Hilbert hypothesis, both the stated constant and boundedness of $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$ can fail even when $\sum_{\sigma \in \widehat{G}} d_\sigma^3 / (1 + \gamma(\sigma)^2)^t < \infty$.
- **Lean counterexamples** (in `Papers/arxiv_2406_10191/Counterexamples.lean`):
  - `not_subcritical_lp_le_sobolev_finiteDim`: For $G = O(1)$, $E = \ell^\infty_2(\mathbb{C})$, $\gamma \equiv 0$, $s = 1$, $t = 3$ ($\alpha' = 3$), the function $f(1) = (1, 0), f(-1) = (0, 1)$ satisfies $\|f\|_{L^3} = 1 > 2^{-1/3} = (\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^t)^{s/(2t)} \|f\|_{H_0^1}$.
  - `not_bounded_sobolev_to_subcritical_Lp_circle_l1`: For $G = \mathrm{Circle}$, $E = \ell^1(\mathbb{N}, \mathbb{C})$, $\gamma(\sigma) = |n_\sigma|$ on $\widehat{\mathrm{Circle}} \cong \mathbb{Z}$, $s = 1/4$, $t = 2$ ($\alpha' = 16/7$), the weight sum $\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^2$ converges, yet $f_N(z) = \sum_{m=0}^{N-1} (m + 1)^{-1/2} z^m e_m$ satisfies $\|f_N\|_{L^{16/7}} = S_N$ and $\|f_N\|_{H_\gamma^{1/4}} \le 2^{1/8} \sqrt{S_N}$ with $S_N = \sum_{m=0}^{N-1} (m + 1)^{-1/2} \to \infty$, so no constant $C \in \mathbb{R}$ gives $\|f\|_{L^{16/7}} \le C \|f\|_{H_\gamma^{1/4}}$.
- **Amended statements formalized**:
  - For an arbitrary complex Banach space $E$, `memSchattenSpace_subcritical_of_sobolev` and `schattenNorm_subcritical_le_sobolev` establish the unconditional Fourier-side step $\widehat{f} \in \mathscr{S}_\alpha(\widehat{G}, E)$ and $\|\widehat{f}\|_{\mathscr{S}_\alpha} \le \bigl(\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^t\bigr)^{s/(2t)} \|f\|_{H_\gamma^s}$.
  - When $E$ is a complex Hilbert space, `norm_toLp_subcritical_le_sobolev`, `sobolevToSubcriticalLpHilbert`, and `norm_sobolevToSubcriticalLpHilbert_le` prove the full embedding $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$ with the paper's sharp constant $1$ inverse Hausdorff–Young theorem (`CompactGroupHarmonic.memLp_and_eLpNorm_le_of_memSchattenSeq`).

## Source & Attribution

- **Title**: *Sobolev spaces of vector-valued functions on compact groups*
- **Author(s)**: Yaogan Mensah
- **Copyright**: Copyright © 2024 Yaogan Mensah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.10191 (`arXiv:2406.10191v3`, submitted `2024-06-14`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Faithfulness & Repaired Banach Hypotheses**: Every formalizable definition, lemma, and theorem of Sections 2 and 3 in `arXiv:2406.10191v3` (`main.tex`) is formalized on shared `Mathlib`, `TauCeti`, and `PaperLib` carriers. Theorems 3.1, 3.3, and 3.9 in Section 3 are proved faithfully under their sharp hypotheses—complex Hilbert spaces $E$ or supercritical weight summability $\sum_\sigma d_\sigma^3 / (1 + \gamma(\sigma)^2)^s < \infty$—and refuted in full generality for arbitrary complex Banach spaces $E$ via compiling Lean counterexamples in `Papers/arxiv_2406_10191/Counterexamples.lean` and documented in `## Formalization Notes`.

## Module Structure

### Shared `PaperLib` Library Modules

- `PaperLib/Analysis/Interpolation/HilbertRieszThorin.lean`: Riesz–Thorin convexity interpolation theorem for $\mathbb{C}$-linear operators taking values in a complex Hilbert space (`MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert_of_ne_top`, `MeasureTheory.eLpNorm_le_rpow_mul_rpow_mul_eLpNorm_hilbert`).
- `PaperLib/Analysis/Fourier/CompactGroupVector.lean`: Sesquilinear vector-valued Fourier transform on compact topological groups (`CompactGroupHarmonic.fourierSesqFun`, `fourierSesq`, `lpFourierSesq`), Bochner–Peter–Weyl $L^1$/$L^p$ uniqueness, weighted matrix-coefficient sequence spaces $\mathscr{S}_p$ parameterized by $p \in [0, \infty]$ (`ℝ≥0∞`), block $\ell^p$–$\ell^q$ comparisons, and finite-support / $\mathscr{S}_1$ Fourier synthesis.
- `PaperLib/Analysis/Fourier/CompactGroupPlancherel.lean`: Hilbert-space isometric Plancherel isomorphism $L^2(G; E) \simeq \mathscr{S}_2$ (`CompactGroupHarmonic.lpToSchattenTwoEquiv`), Parseval identities, and Hilbert-space inverse Hausdorff–Young inequality $\mathscr{S}_p \to L^q(G; E)$ for $1 \le p \le 2$ (`CompactGroupHarmonic.memLp_and_eLpNorm_le_of_memSchattenSeq`).

### Paper Modules (`Papers/arxiv_2406_10191/`)

- `Papers/arxiv_2406_10191/Preliminaries.lean` (Section 2):
  - $SU(2)$ matrix characterization and non-commutativity (`SpecialUnitaryTwo`, `mem_specialUnitaryTwo_iff`, `specialUnitaryTwo_noncomm`).
  - Unitary dual $\widehat{G}$ and chosen orthonormal representation bases and matrix coefficients (`UnitaryDual`, `repModel`, `repDim`, `repSpace`, `repBasis`, `matrixCoeffFn`, `continuous_matrixCoeffFn`, `norm_matrixCoeffFn_le_one`).
  - Vector-valued Fourier transform, $L^p$ uniqueness, finite-support inversion sum, and Hilbert-space $L^2$ Plancherel isometry and inversion series (`fourierTransformFun`, `fourierTransform`, `fourierTransformLp`, `eq_zero_of_fourierTransformLp_eq_zero`, `fourierInversionSum`, `fourierTransformFun_fourierInversionSum`, `exists_continuousMap_fourierTransformFun_eq`, `fourierPlancherelEquiv`, `norm_sq_fourierTransformLp`, `fourierSingleModeLp`, `hasSum_fourierSingleModeLp`, `tsum_fourierSingleModeLp`).
  - Weighted sequence spaces $\mathscr{S}_p(\widehat{G}, E)$ for $p : \mathbb{R}_{\ge 0}^\infty$ and completeness for $1 \le p \le \infty$ (`SesqFormSpace`, `MemSchattenSpace`, `SchattenSpace`, `schattenNorm_rpow_eq`, `schattenNorm_eq`, `completeSpace_schattenSpace`).
  - Finite-dimensional $\ell^p$–$\ell^q$ comparisons (`finLpNorm`, `bddAbove_range_norm_fin`, `finLpNorm_le_of_le`, `finLpNorm_le_card_rpow_mul`).
- `Papers/arxiv_2406_10191/SobolevSpace.lean` (Section 3, Definition & Theorems 3.1–3.3):
  - Bessel-potential Sobolev space $H_\gamma^s(G, E)$ and normed-space structure (`SobolevSpace`, `sobolevWeight`, `sobolevNorm_sq_eq`, `sobolevNorm_eq`).
  - Completeness (`sobolevEquivSchatten`, `completeSpace_sobolevSpace_hilbert` for complex Hilbert spaces $E$; `sobolevEquivSchattenOfSummable`, `completeSpace_sobolevSpace_of_summable` for arbitrary complex Banach spaces $E$ under supercritical weight summability).
  - Monotonicity $H_\gamma^t(G, E) \hookrightarrow H_\gamma^s(G, E)$ for $t > s$ (`sobolevEmbedOfLt`, `sobolevEmbedOfLe`, `norm_sobolevEmbedOfLt_le`, `sobolevEmbedOfLt_injective`).
  - Hilbert-space embedding $H_\gamma^s(G, E) \hookrightarrow L^2(G, E)$ (`norm_toLp_le_sobolev`, `sobolevToL2Hilbert`, `norm_sobolevToL2Hilbert_le`, `sobolevToL2Hilbert_injective`).
- `Papers/arxiv_2406_10191/SobolevEmbeddings.lean` (Section 3, Lemmas 3.4–3.8 & Theorems 3.3, 3.7, 3.9):
  - Continuity of matrix coefficients (`exists_nhds_norm_inner_rep_sub_lt`, `exists_nhds_dist_matrixCoeffFn_lt`).
  - Supercritical continuity and uniform $L^\infty$ supremum bounds (`memSchattenSpace_one_of_sobolev`, `sobolevContinuousRep`, `exists_continuous_ae_eq_of_mem_sobolev`, `bddAbove_range_norm_sobolevContinuousRep`, `iSup_norm_sobolevContinuousRep_eq_norm`, `sSup_range_norm_sobolevContinuousRep_eq_norm`, `iSup_norm_sobolevContinuousRep_le`, `sSup_range_norm_sobolevContinuousRep_le`, `exists_const_sup_norm_le_sobolev`).
  - Continuous embedding $H_\gamma^s(G, E) \hookrightarrow C(G, E)$ and supercritical $L^2(G, E)$ embedding for arbitrary complex Banach spaces (`sobolevToContinuous`, `norm_sobolevToContinuous_le`, `sobolevToContinuous_injective`, `sobolevToL2OfSummable`, `norm_sobolevToL2OfSummable_le`).
  - Block $\ell^p$–$\ell^q$ comparison (`block_schatten_norm_rpow_le`).
  - Subcritical $\mathscr{S}_\alpha$ estimate (`memSchattenSpace_subcritical_of_sobolev`, `schattenNorm_subcritical_le_sobolev`) and embedding $H_\gamma^s(G, E) \hookrightarrow L^{\alpha'}(G, E)$ with $\alpha' = 2t/(t - s)$ (`norm_toLp_subcritical_le_sobolev`, `fact_one_le_subcriticalExp`, `sobolevToSubcriticalLpHilbert`, `norm_sobolevToSubcriticalLpHilbert_le`, `opNorm_sobolevToSubcriticalLpHilbert_le`, `sobolevToSubcriticalLpHilbert_injective`).
  - Joint intended-domain non-vacuity witness on $SU(2)$ and $\ell^2(\mathbb{N}, \mathbb{C})$ (`su2_hilbert_sobolev_nonvacuous`).
- `Papers/arxiv_2406_10191/Counterexamples.lean`:
  - Finite-dimensional counterexamples on $O(1)$ with $\ell^\infty_2(\mathbb{C})$ (`not_norm_toLp_le_sobolev_finiteDim`, `not_subcritical_lp_le_sobolev_finiteDim`) and infinite-dimensional counterexamples on $\mathrm{Circle}$ with $\ell^1(\mathbb{N}, \mathbb{C})$ (`not_bounded_sobolev_to_L2_circle_l1`, `not_bounded_sobolev_to_subcritical_Lp_circle_l1`, `not_completeSpace_sobolevSpace_circle_l1`).
- `Papers/arxiv_2406_10191.lean`: Root module exporting all paper modules.
- `## Formalization Notes`: Detailed statement discrepancies in `arXiv:2406.10191v3`, amended versions, and counterexamples.

# Taylor Spectrum of a Banach Module over the Quantum Plane (`arXiv:2412.04824v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *Taylor spectrum of a Banach module over the quantum plane*
- **Author(s)**: Anar Dosi
- **Copyright**: Copyright © 2024 Anar Dosi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.04824 (`arXiv:2412.04824v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion README documentation (including [Formalization Notes](#formalization-notes)) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This folder formalizes every compiled definition, construction, lemma, proposition, theorem, corollary, and remark of Anar Dosi's paper *Taylor spectrum of a Banach module over the quantum plane* (`arXiv:2412.04824v1`, `main.tex`). All declarations live in `namespace Papers.arxiv_2412_04824` and are proved exclusively under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on paper-independent locally convex and spectral theory modules in `PaperLib/Analysis/LocallyConvex/{ArensMichael,BalancedTensorModule,ProjectiveTensorLift,TopologicalHomology}.lean` and `PaperLib/Analysis/Spectral/BanachComplexSpectrum.lean`.

Three minor typographical discrepancies in the preprint (Lemma 3.1, Remark 5.1, and the unit-circle boundary of $\Sigma_l^1(T, S)$ in Theorem 5.1) are documented in [Formalization Notes](#formalization-notes), each accompanied by a formal counterexample theorem and the repaired sharp statement. In addition, the formalization answers Remark 5.2 affirmatively: for $1 \le p < \infty$ and $0 < |q| < 1$, the left complex $\mathcal{L}_\lambda(T, S)$ is exact on the entire open unit disk $\mathbb{D}_1^\circ$, so $\sigma_l(T, S) \cap \mathbb{D}_1^\circ = \varnothing$ and $\sigma_l(T, S) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$.

## Module Map

| Module | Contents | Source (`main.tex`) |
| --- | --- | --- |
| `Papers.arxiv_2412_04824.Defs` | Algebraic quantum plane `DiscreteQuantumPlane q`, Arens–Michael envelope `QuantumPlaneAnalytic q`, coordinate cross `cxy`, character equivalence `specEquivCxy`, continuous module `QuantumPlaneModuleOfPair`, Koszul/left/right complexes, Taylor, Słodkowski, essential, and resolvent spectra | Sections 2–3 (`L245–L455`, `L526–L577`) |
| `Papers.arxiv_2412_04824.QuantumPlaneDiscreteLift` | Weighted $\ell^1$ submultiplicative seminorms in the $y^j x^k$ and $x^k y^j$ bases, continuous lifting from `DiscreteQuantumPlane q`, and differentials/augmentation for the 3-term free resolution | Section 3.2 (`L456–L525`) |
| `Papers.arxiv_2412_04824.QuantumPlaneHomotopyGe` | Continuous telescoping contracting homotopy in the regime $1 \le |q|$ | Section 3.2 (`L456–L525`) |
| `Papers.arxiv_2412_04824.QuantumPlaneHomotopyLt` | Continuous telescoping contracting homotopy in the regime $|q| < 1$ | Section 3.2 (`L456–L525`) |
| `Papers.arxiv_2412_04824.QuantumPlaneResolution` | Admissible free resolution `quantumPlaneResolution`, topological `Tor` comparison (`mem_resolventSet_iff_isExact`), sharp Lemma 3.1 (`lemma_lemRESTS_sharp_module`, `lemma_lemRESTS_sharp`), and counterexample (`erratum_lemRESTS_counterexample`) | Section 3.3 (`L526–L623`) |
| `Papers.arxiv_2412_04824.ProjectionProperty` | Pseudo-commuting pairs (`pseudoCommutingSpectrum_subset_union`, `pseudoCommutingSpectrum_eq_empty_of_isUnit`), polynomial/power identities, axis isomorphisms (`quantumKoszulComplexLeftIso`, `quantumKoszulComplexRightIso`), slice identities, compactness, $q$-projection (`jointSpectrum_subset_qProjection`), non-emptiness (`proposition_propNVs`), and Remark 4.1 | Section 4 (`L630–L1078`) |
| `Papers.arxiv_2412_04824.LpShiftOperators` | Unilateral shift `lpShift`, backward shift `lpBackwardShift`, compact diagonal $q$-operator `lpDiagQ`, single-operator spectra (`spectrum_lpShift`, `spectrum_lpDiagQ`), $(0, 0) \notin \sigma(T, S)$, and direct left/right complex cohomology computations | Sections 5.1–5.2 (`L1098–L1390`) |
| `Papers.arxiv_2412_04824.LpShiftExample` | Assembled left-spectrum bounds (`proposition_propEx1`), right-spectrum finiteness (`corollary_corRSQ`), and right-spectrum / Słodkowski invariants (`proposition_propEx2`) | Sections 5.1–5.2 (`L1139–L1389`) |
| `Papers.arxiv_2412_04824.InteriorDisk` | Interior-disk functional `phiLam` and resolvent `interiorResolventOp`, vanishing of $H^0, H^2$ (`lemma_lemH0H2`), open-disk exactness (`isExact_leftComplex_of_norm_lt_one`), Remark 5.1 duality calculation and counterexamples (`erratum_remark51_counterexample`, `erratum_remark51_dualEquiv_ne`), $\ell^2$ subspace `subspaceMLam` with geometric witness `geomWitnessVec`, and topological isomorphism `lemma_lemH1` | Section 5.3 (`L1392–L1554`) |
| `Papers.arxiv_2412_04824.MainTheorem` | Exact left spectrum `leftSpectrum_eq_annulus` (Remark 5.2), unit-circle $H^1$ vanishing (`subsingleton_leftComplex_circle_H1`), unit-circle counterexample (`erratum_thTSE_counterexample`), joint essential spectrum `jointEssentialSpectrum_lpShift_lpDiagQ`, full spectral description `theorem_thTSE`, projection failure `not_forward_and_not_backward_projection_lpShift_lpDiagQ`, and non-vacuity witness `quantumPlane_banachModule_witness` | Section 5.4 (`L1556–L1676`) |

## Statement Correspondence

| Paper Result (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2412_04824.*`) | Notes |
| --- | --- | --- |
| $\operatorname{Spec}(\mathcal{O}_q(\mathbb{C}^2)) = \mathbb{C}_{xy}$ (`L290–L297`, `L401–L403`) | `specEquivCxy` | Bijection for $q \neq 1$ |
| Lemma 3.1 (`L578–L587`) | `lemma_lemRESTS_sharp`, `lemma_lemRESTS_sharp_module`, `erratum_lemRESTS_counterexample` | Sharp form $\sigma(T, S) = \mathbb{C}_{xy} \setminus \operatorname{res}(T, S)$; see [Formalization Notes](#formalization-notes) |
| Lemma 4.1 (`L673–L682`) | `pseudoCommutingSpectrum_subset_union`, `pseudoCommutingSpectrum_eq_empty_of_isUnit` | Includes power and polynomial identities (`L746–L791`) |
| Theorem 4.1 (`L800–L818`) | `sigmaX_eq_leftSpectrum_prod`, `sigmaY_eq_rightSpectrum_prod`, `isCompact_jointSpectrum`, `jointSpectrum_subset_qProjection` | Includes explicit `ThreeTermComplexIso` axis maps and slice compactness |
| Proposition 4.1 (`L977–L983`) | `proposition_propNVs`, `norm_eq_one_and_jointSpectrum_eq_empty_of_isUnit` | Includes invertibility consequence $\|q\| = 1$ (explicit `[Nontrivial X]`; see [Formalization Notes](#formalization-notes)) |
| Remark 4.1 (`L1073–L1078`) | `sigmaY_nonempty_of_zero_mem_spectrum`, `sigmaX_nonempty_of_zero_mem_spectrum` | Slice non-emptiness from $0 \in \sigma(T)$ or $0 \in \sigma(S)$ |
| Proposition 5.1 (`L1139–L1147`) | `proposition_propEx1` | Left-complex cohomology on $1 < |\lambda| \le |q|^{-1}$ and $(0, 0) \notin \sigma(T, S)$ |
| Corollary 5.1 (`L1260–L1263`) | `corollary_corRSQ` | $\sigma_r(T, S) \subseteq \{1, q, \dots, q^m\}$ for some $m$ |
| Proposition 5.2 (`L1293–L1300`) | `proposition_propEx2` | $\sigma_r(T, S) = \{1\}$, $\sigma_y(T, S) = \{(0, 1)\}$, cohomology, Fredholmness, and Słodkowski spectra |
| Lemma 5.1 (`L1398–L1403`) | `lemma_lemH0H2` | $H^0(\lambda) = H^2(\lambda) = \{0\}$ for $|\lambda| < 1$ |
| Remark 5.1 (`L1429–L1438`) | `dualEquiv_zetaLam_lpDiagQ_etaLam_eq_inv`, `lpDiagQ_etaLam_notMem_range_sub_lpShift`, `erratum_remark51_counterexample`, `erratum_remark51_dualEquiv_ne` | Corrected pairing value $\sum |\lambda|^{2n} = (1 - |\lambda|^2)^{-1} \ge 1$; see [Formalization Notes](#formalization-notes) |
| Subspace $M_\lambda$ & witness (`L1449–L1484`) | `subspaceMLam`, `geomWitnessVec_mem_subspaceMLam`, `epsilonLam_geomWitnessVec` | Includes explicit $z^n$ witness and `subspaceMLam_eq_top` |
| Lemma 5.2 (`L1486–L1495`) | `lemma_lemH1` | Canonical topological linear isomorphism $H^1(\lambda) \simeq \{\zeta_{\lambda q}\}^\perp / M_\lambda$ on $\ell^2$ |
| Theorem 5.1 (`L1560–L1599`) | `theorem_thTSE`, `jointEssentialSpectrum_lpShift_lpDiagQ`, `erratum_thTSE_counterexample`, `not_forward_and_not_backward_projection_lpShift_lpDiagQ` | Sharp $\Sigma_l^1$ boundary on $\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1$; see [Formalization Notes](#formalization-notes) |
| Remark 5.2 (`L1666–L1671`) | `leftSpectrum_inter_openDisk_eq_empty`, `leftSpectrum_eq_annulus` | Resolves the open-disk question: $\sigma_l(T, S) \cap \mathbb{D}_1^\circ = \varnothing$ |

## Formalization Notes

This section records three minor typographical discrepancies and one tacit non-zero space convention observed between compiled statements in Anar Dosi, *Taylor spectrum of a Banach module over the quantum plane* (`arXiv:2412.04824v1`, `main.tex`) and the formally verified statements in `Papers/arxiv_2412_04824/`. Every counterexample and repaired statement below is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Ambient set in Lemma 3.1 (`main.tex:578-587`, line `583`, `arXiv:2412.04824v1`)

- **Compiled statement**: Lemma 3.1 writes
  $$\sigma(T, S) = \mathbb{C}^2 \setminus \operatorname{res}(T, S),$$
  even though both the joint spectrum $\sigma(T, S)$ and the resolvent set $\operatorname{res}(T, S)$ are subsets of the coordinate cross $\mathbb{C}_{xy} = \{(\gamma_1, \gamma_2) \in \mathbb{C}^2 : \gamma_1 \gamma_2 = 0\}$ (as stated earlier in the introduction at `main.tex:163-164`, in `main.tex:381`, and at the end of the proof of Lemma 3.1 itself at `main.tex:619-622`).
- **Counterexample**: For any $q \neq 0$ and the zero operator pair $(0, 0)$ on $\mathbb{C}$, the point $(1, 1) \notin \mathbb{C}_{xy}$ lies in $\mathbb{C}^2 \setminus \operatorname{res}(0, 0)$ but not in $\sigma(0, 0) \subseteq \mathbb{C}_{xy}$, so $\sigma(0, 0) \neq \mathbb{C}^2 \setminus \operatorname{res}(0, 0)$. Formalized in `Papers.arxiv_2412_04824.erratum_lemRESTS_counterexample` (`Papers/arxiv_2412_04824/QuantumPlaneResolution.lean`).
- **Sharp repair**: Replacing $\mathbb{C}^2$ by $\mathbb{C}_{xy}$ yields the true identity
  $$\sigma(T, S) = \mathbb{C}_{xy} \setminus \operatorname{res}(T, S),$$
  proved for arbitrary complete Hausdorff polynormable continuous left $\mathcal{O}_q(\mathbb{C}^2)$-modules and for Banach-space operator pairs in `Papers.arxiv_2412_04824.lemma_lemRESTS_sharp_module` and `Papers.arxiv_2412_04824.lemma_lemRESTS_sharp`. All downstream uses in the paper rely only on the $\mathbb{C}_{xy}$ version.

### 2. Exponent typo in Remark 5.1 (`main.tex:1429-1438`, lines `1432-1433`, `arXiv:2412.04824v1`)

- **Compiled statement**: For $|\lambda| < |q|$ with $\eta_\lambda = \sum_{n \ge 0} (\lambda/q)^n e_n \in \ell_p$ and $\zeta_\lambda = \sum_{n \ge 0} (\lambda^*)^n e_n \in \ell_{p'}$, Remark 5.1 writes
  $$\langle S\eta_\lambda, \zeta_\lambda \rangle = \sum_{n \ge 0} |\lambda|^n \ge 1.$$
- **Counterexample**: Because $(S\eta_\lambda)_n = q^n (\lambda/q)^n = \lambda^n$ and $(\zeta_\lambda)_n = (\lambda^*)^n$, the $n$-th term of the duality pairing is $\lambda^n (\lambda^*)^n = |\lambda|^{2n}$ rather than $|\lambda|^n$. For every $0 < |\lambda| < |q| < 1$, $\sum_{n \ge 0} |\lambda|^{2n} = (1 - |\lambda|^2)^{-1} \neq (1 - |\lambda|)^{-1} = \sum_{n \ge 0} |\lambda|^n$. Formalized in `Papers.arxiv_2412_04824.erratum_remark51_counterexample` and `Papers.arxiv_2412_04824.erratum_remark51_dualEquiv_ne` (`Papers/arxiv_2412_04824/InteriorDisk.lean`).
- **Sharp repair**: Under the canonical duality `lp.dualEquiv`,
  $$\langle S\eta_\lambda, \zeta_\lambda \rangle = \sum_{n \ge 0} |\lambda|^{2n} = (1 - |\lambda|^2)^{-1} \ge 1,$$
  which still yields $S\eta_\lambda \notin \operatorname{im}(\lambda I - T)$ and $H^2(\lambda) = \{0\}$. Formalized in `Papers.arxiv_2412_04824.dualEquiv_zetaLam_lpDiagQ_etaLam`, `Papers.arxiv_2412_04824.dualEquiv_zetaLam_lpDiagQ_etaLam_eq_inv`, and `Papers.arxiv_2412_04824.lpDiagQ_etaLam_notMem_range_sub_lpShift`.

### 3. Unit-circle boundary of $\Sigma_l^1(T, S)$ in Theorem 5.1 (`main.tex:1560-1599`, lines `1575-1577`, `arXiv:2412.04824v1`)

- **Compiled statement**: Theorem 5.1 asserts that for the unilateral shift $T$ and compact diagonal $q$-operator $S$ on $\ell_p$ ($1 \le p < \infty$, $0 < |q| < 1$),
  $$\sigma_l^{\pi, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) = \Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) = \sigma_l^{\delta, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ.$$
- **Counterexample**: For every $\lambda$ on the unit circle $\partial\mathbb{D}_1$ (in particular $\lambda = 1 \in \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$), any $(\zeta, \eta) \in \ker l_\lambda^1$ satisfies $\sum_{k=0}^\infty (q\lambda)^k \eta_k = 0$ (since $\zeta_n \to 0$ in $\ell_p$ for $p < \infty$), and the bounded backward-shift resolvent yields $\theta \in \ell_p$ with $l_\lambda^0 \theta = (\zeta, \eta)$. Thus $H^1(\lambda) = \{0\}$ for all $|\lambda| = 1$, so $1 \notin \Sigma_l^1(T, S)$ and $\Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) \neq \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$. Formalized in `Papers.arxiv_2412_04824.subsingleton_leftComplex_circle_H1`, `Papers.arxiv_2412_04824.one_notMem_leftSigma_one`, and `Papers.arxiv_2412_04824.erratum_thTSE_counterexample` (`Papers/arxiv_2412_04824/MainTheorem.lean`).
- **Sharp repair**: The Słodkowski equalities
  $$\sigma_l^{\pi, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) = \sigma_l^{\delta, 1}(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1^\circ$$
  hold as stated (on $\partial\mathbb{D}_1$, $H^2(\lambda) \neq \{0\}$ and $\operatorname{im}(l_\lambda^1)$ is dense and non-closed), while the first cohomology support satisfies the sharp identity
  $$\Sigma_l^1(T, S) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1, \qquad \Sigma_l^1(T, S) \cap (\mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1) = \mathbb{D}_{|q|^{-1}} \setminus \mathbb{D}_1.$$
  Formalized in `Papers.arxiv_2412_04824.leftSigma_one_eq_open_annulus`, `Papers.arxiv_2412_04824.leftSigma_one_inter_open_annulus`, `Papers.arxiv_2412_04824.leftSlodkowskiPi_one_inter_annulus`, `Papers.arxiv_2412_04824.leftSlodkowskiDelta_one_inter_annulus`, and `Papers.arxiv_2412_04824.theorem_thTSE`.

### 4. Non-zero space assumption in Proposition 4.1 (`main.tex:977-983`, `arXiv:2412.04824v1`)

- **Standing convention**: Proposition 4.1 states that if $T, S \in \mathcal{B}(X)$ are invertible with $TS = q^{-1}ST$ then $|q| = 1$, and that $\sigma(T, S) \neq \varnothing$ whenever $|q| \neq 1$. On the zero Banach space $X = \{0\}$, both conclusions fail because $T = S = 0 = 1$ are invertible for every $q \neq 0$ and $\sigma(0, 0) = \varnothing$. Both `Papers.arxiv_2412_04824.norm_eq_one_and_jointSpectrum_eq_empty_of_isUnit` and `Papers.arxiv_2412_04824.proposition_propNVs` (`Papers/arxiv_2412_04824/ProjectionProperty.lean`) therefore make the standard tacit non-zero Banach space hypothesis `[Nontrivial X]` explicit.

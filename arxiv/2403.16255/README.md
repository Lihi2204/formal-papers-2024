# `arxiv-2403.16255`: *Phase retrieval on circles and lines*

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of I. Chalendar and J. R. Partington, *Phase retrieval on circles and lines* (`arXiv:2403.16255v3`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

Formal audit notes comparing the Lean 4 formalization against the compiled source `phase_apr30.tex` (`arXiv:2403.16255v3`, I. Chalendar and J. R. Partington). Every discrepancy below is accompanied by a compiling formal counterexample in [`ErrataWitnesses.lean`](Papers/arxiv_2403_16255/ErrataWitnesses.lean) and a proved repair in the corresponding formalization module.

### 1. Sign of the rotation angle in Lemma 2.4

- **Compiled location**: `phase_apr30.tex`, Subsection 2.1, Lemma 2.4 (lines 278–283).
- **Description**: Under the stated hypothesis that $h(a_n e^{i\theta}) \in \mathbb{R}$ for a real sequence $a_n \to 0$ (with tacitly nonzero $a_n \neq 0$, used at line 287), the printed conclusion states that all derivatives at $0$ of $z \mapsto h(z e^{-i\theta})$ are real, rather than $z \mapsto h(z e^{i\theta})$.
- **Witness**: `Papers.arxiv_2403_16255.lemma24_printed_statement_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2403_16255/ErrataWitnesses.lean) takes $h(z) = z e^{-i\pi/4}$, $\theta = \pi / 4$, and $a_n = 1 / (n + 1)$, where $h(a_n e^{i\theta}) = a_n \in \mathbb{R}$ for all $n$, while the first derivative at $0$ of $z \mapsto h(z e^{-i\theta})$ is $-i \notin \mathbb{R}$.
- **Formalization**: Proved for $z \mapsto h(z e^{i\theta})$ as `iteratedDeriv_comp_exp_mul_I_im_eq_zero` in [`IntersectingCurves.lean`](Papers/arxiv_2403_16255/IntersectingCurves.lean) (matching the usage in Corollary 2.5).

### 2. Strip orientation and Cayley map in Subsection 2.3 (Theorem 2.13 setup)

- **Compiled location**: `phase_apr30.tex`, Subsection 2.3, lines 506–527.
- **Description**: Line 510 defines $\mathbb{S} = \{s \in \mathbb{C} : 0 < \operatorname{Re} s < 1\}$, while lines 514–523 define $F(s) = \frac{i - e^{\pi s}}{i + e^{\pi s}}$ and state that $F$ maps $\mathbb{S}$ conformally onto $\mathbb{D}$ with unit modulus on $\mathbb{R}$ and $i + \mathbb{R}$ and zeros $\{i(1/2 + 2n) : n \ge 0\}$ (and line 527 cites equal moduli on $\mathbb{R}$ and $1 + i\mathbb{R}$). Since $|e^{\pi s}| = e^{\pi \operatorname{Re} s}$, $F$ instead maps the horizontal strip $\{0 < \operatorname{Im} s < 1\}$ onto $\mathbb{D}$, while on the vertical strip $\{0 < \operatorname{Re} s < 1\}$ it takes values outside $\mathbb{D}$ (e.g., at $s_0 = 1/2 - i/2$) and satisfies $|F(i/6)|^2 = 1/3 \neq 1$ on $i\mathbb{R}$.
- **Witnesses**: `strip_printed_domain_counterexample`, `norm_stripPrintedFn_one_sixth_I_sq`, and `strip_printed_formula_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2403_16255/ErrataWitnesses.lean) exhibit $s_0 = 1/2 - i/2 \in \{0 < \operatorname{Re} s < 1\}$ with $F(s_0) \notin \mathbb{D}$, show $|F(i/6)|^2 = 1/3$, and contrast $F(i/6)$ against the zeros $i(1/2 + 2n)$ on $i\mathbb{R}$.
- **Formalization**: [`StripConformalMap.lean`](Papers/arxiv_2403_16255/StripConformalMap.lean) establishes the biholomorphic conformal equivalences onto $\mathbb{D}$ for both the vertical strip (`stripConformalMap` / `bijOn_stripConformalMap` for $s \mapsto F(-is)$) and the horizontal strip (`upperStripConformalMap` / `bijOn_upperStripConformalMap` for $F$), and [`HorocyclePeriodic.lean`](Papers/arxiv_2403_16255/HorocyclePeriodic.lean), [`HorocycleRigidity.lean`](Papers/arxiv_2403_16255/HorocycleRigidity.lean), and [`DisjointLines.lean`](Papers/arxiv_2403_16255/DisjointLines.lean) formalize Theorem 2.13 on $\mathbb{C}_+$.

### 3. Omitted interior accumulation hypothesis in Remark 2.15

- **Compiled location**: `phase_apr30.tex`, Subsection 2.3, Remark 2.15 (lines 592–595).
- **Description**: Remark 2.15 states that Corollary 2.14 continues to hold when $f, g$ belong to the Nevanlinna class $\mathcal{N}$ and $|f| = |g|$ on an arbitrary sequence $(u_n)$ of distinct points on the internally tangent circle $\{z \in \mathbb{C} : |z - r| = 1 - r\}$ ($0 < r < 1$). Because that circle intersects $\mathbb{T}$ at $z = 1$, a sequence $(u_n)$ converging to $1 \in \mathbb{T}$ does not accumulate inside $\mathbb{D}$ and allows singular inner functions adapted to the horocycle tangency at $1$ to share boundary moduli a.e. on $\mathbb{T}$ and interior moduli along $(u_n)$ without differing by a unimodular constant.
- **Witness**: `tangent_circle_seq_boundary_counterexample` in [`ErrataWitnesses.lean`](Papers/arxiv_2403_16255/ErrataWitnesses.lean) constructs, for every $r \in (0, 1)$, explicit distinct points $(u_n)$ on $\{|z - r| = 1 - r\} \setminus \{1\}$ converging to $1$ together with inner functions $f, g$ in $H^\infty(\mathbb{D}) \subset H^1(\mathbb{D}) \subset \mathcal{N}$ (built from $z \mapsto \exp\!\bigl(-\frac{\zeta(z) \pm 1}{\zeta(z) \mp 1}\bigr)$ with $\zeta(z) = \exp(\pi \frac{1-z}{1+z})$ composed with $\Psi_{1, 2r-1}$), satisfying $|f| = |g| = 1$ a.e. on $\mathbb{T}$ and $|f(u_n)| = |g(u_n)|$ for all $n$ while $f$ and $g$ differ by no unimodular constant on $\mathbb{D}$.
- **Formalization**: `eq_const_mul_of_nevanlinna_eqOn_norm_unitCircle_and_seq_tangentCircle` in [`DisjointLines.lean`](Papers/arxiv_2403_16255/DisjointLines.lean) includes an interior accumulation point $z_0 \in \mathbb{D}$ of $(u_n)$, under which uniqueness holds.

## Source & Attribution

- **Title**: *Phase retrieval on circles and lines*
- **Author(s)**: I. Chalendar, J. R. Partington
- **Copyright**: Copyright © 2024 I. Chalendar, J. R. Partington (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.16255 (`arXiv:2403.16255v3`); DOI: https://doi.org/10.4153/s0008439524000304; Canadian Mathematical Bulletin
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled definition, construction, lemma, proposition, theorem, corollary, example, and remark in Subsection 2.1–2.4 of `phase_apr30.tex` (and figure `5-conf.pdf`) is formalized inside `namespace Papers.arxiv_2403_16255` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (`Complex.DiskHardySpace`, `TauCeti.HardySpace`, `Complex.IsInnerFunction`, `Complex.blaschkeProduct`, `Complex.rightHalfPlaneCayley`, `EuclideanGeometry.Sphere ℂ`), together with paper-level predicates `InRightHalfPlaneHardyOne` and `IsInNevanlinnaClass`.
- Three compiled-source discrepancies found during formalization (and witnessed by formal counterexamples in `ErrataWitnesses.lean`) are documented alongside their adjusted formulations in `## Formalization Notes`.

## Module Map & Correspondence

| Module | Source Coverage | Main Declarations |
| --- | --- | --- |
| [`Papers/arxiv-2403.16255.lean`](Papers/arxiv_2403_16255/) | Umbrella export | Re-exports all 17 submodules |
| [`DiskInnerOuter.lean`](Papers/arxiv_2403_16255/DiskInnerOuter.lean) | Background (Subsec. 1 & 2.2) | `IsDiskInner`, `IsOuterDiskHardyOne`, `IsOuterDiskHardyOne.eq_of_ae_norm_boundaryLp_eq` |
| [`InnerOuterFactorization.lean`](Papers/arxiv_2403_16255/InnerOuterFactorization.lean) | Background (Subsec. 1 & 2.2) | `exists_inner_outer_diskHardyOne`, `exists_inner_reduction_diskHardyOne` |
| [`MobiusAutomorphisms.lean`](Papers/arxiv_2403_16255/MobiusAutomorphisms.lean) | Background / Subsec. 2.2 | `psiOmegaAlpha`, `compPsiOmegaAlphaDiskHardyOne`, `exists_psiOmegaAlpha_image_sphere_eq_sphere` |
| [`NevanlinnaAndBlaschke.lean`](Papers/arxiv_2403_16255/NevanlinnaAndBlaschke.lean) | Background / Subsec. 2.2–2.4 | `IsInNevanlinnaClass`, `exists_inner_reduction_nevanlinna`, `exists_blaschkeProduct_eq_of_analyticOnNhd_closedBall_of_norm_eq_one` |
| [`IntersectingCurves.lean`](Papers/arxiv_2403_16255/IntersectingCurves.lean) | Subsec. 2.1: Thm 2.1, Ex 2.2, Cor 2.3, Lem 2.4, Cor 2.5 | `AreLineSegmentsIntersectingAtAngle`, `AreC1CurvesIntersectingAtAngle`, irrational-angle rigidity (`eq_const_mul_of_eqOn_norm_lineSegments`, `eq_const_mul_of_eqOn_norm_c1Curves`) and rational-angle sharpness |
| [`ConcentricCircles.lean`](Papers/arxiv_2403_16255/ConcentricCircles.lean) | Subsec. 2.2: Thm 2.6, Thm 2.12 | Concentric circle $H^1(\mathbb{D})/\mathcal{N}$ rigidity (`eq_circle_mul_of_eqOn_norm_circle_diskHardyOne`, `eq_circle_mul_of_eqOn_norm_circle_nevanlinna`) & `exists_blaschkeProduct_param_on_closedBall` |
| [`DisjointCircles.lean`](Papers/arxiv_2403_16255/DisjointCircles.lean) | Subsec. 2.2: Lem 2.7, Thm 2.8, Cor 2.9, Rem 2.10, Thm 2.11 | `norm_eq_one_on_sphere_of_meromorphicNFOn`, infinite-subset & off-centre circle $H^1(\mathbb{D})/\mathcal{N}$ rigidity, `finite_subset_inner_counterexample`, `eq_circle_mul_blaschkeProduct_of_eqOn_norm_sphere`, `eq_circle_mul_of_eqOn_norm_finset_sphere_diskHardyOne` |
| [`StripConformalMap.lean`](Papers/arxiv_2403_16255/StripConformalMap.lean) | Subsec. 2.3 (strip maps) | Biholomorphisms `stripConformalMap` / `upperStripConformalMap` for vertical and horizontal strips, Blaschke divergence, entire counterexamples |
| [`RightHalfPlaneHardy.lean`](Papers/arxiv_2403_16255/RightHalfPlaneHardy.lean) | Subsec. 2.3 (RHP $H^1(\mathbb{C}_+)$) | `InRightHalfPlaneHardyOne`, `IsRightHalfPlaneHardyOne`, Cayley pullback & boundary trace on $i\mathbb{R}$ |
| [`HorocyclePeriodic.lean`](Papers/arxiv_2403_16255/HorocyclePeriodic.lean) | Subsec. 2.3 (Thm 2.13 core) | `schwarzVertReflect`, `shift_two_cross_mul`, $2$-periodic meromorphic/analytic structure |
| [`HorocycleRigidity.lean`](Papers/arxiv_2403_16255/HorocycleRigidity.lean) | Subsec. 2.3 (Thm 2.13 strip step) | `exists_circle_mul_eq_of_eqOn_sphere_neg_half` |
| [`DisjointLines.lean`](Papers/arxiv_2403_16255/DisjointLines.lean) | Subsec. 2.3: Thm 2.13, Cor 2.14, Rem 2.15 | Vertical-line $H^1(\mathbb{C}_+)$ rigidity, internally tangent circle $H^1(\mathbb{D})$ rigidity, and sequential $\mathcal{N}$ repair |
| [`CircleConfigurations.lean`](Papers/arxiv_2403_16255/CircleConfigurations.lean) | Subsec. 2.4 & Fig. `5-conf.pdf` | `sphere_five_cases_classification` & conformal inversion angle equivalence on `EuclideanGeometry.Sphere ℂ` |
| [`TangentCircleBlaschke.lean`](Papers/arxiv_2403_16255/TangentCircleBlaschke.lean) | Subsec. 2.4 (`thm:fivecases` setup) | Hardy lifting, circle reflection `exists_sphere_inv_conj`, tangent-circle Blaschke product rigidity |
| [`TwoCirclesInDisc.lean`](Papers/arxiv_2403_16255/TwoCirclesInDisc.lean) | Subsec. 2.4: Thm 2.16 (`thm:fivecases`), Ex 2.17 | `exists_const_mul_of_fiveCases`, `orthogonalCirclesCounterexample`, `rationalAngleCounterexample_twoCircles`, `nonConcentricInversePointsExample` |
| [`TwoCirclesSequential.lean`](Papers/arxiv_2403_16255/TwoCirclesSequential.lean) | Subsec. 2.4 sequential note (`phase_apr30.tex:683–684`) | `eqOn_norm_sphere_of_infinite_subset`, `exists_const_mul_of_fiveCases_infinite_subset`, `exists_const_mul_of_fiveCases_injective_seq`, `exists_const_mul_of_fiveCases_seq`, `eq_const_mul_of_areIntersectingAtAngle_irrational_seq` |
| [`ErrataWitnesses.lean`](Papers/arxiv_2403_16255/ErrataWitnesses.lean) | Formalization notes witnesses | Formal counterexamples for the three compiled-source discrepancies |

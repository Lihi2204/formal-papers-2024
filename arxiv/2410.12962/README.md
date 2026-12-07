# Formalization of arXiv:2410.12962 — *Graphs of continuous but non-affine functions are never self-similar*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Paper**: C. G. Moreira, J. Xi, and Y. Zhang, *Graphs of continuous but non-affine functions are never self-similar* ([arXiv:2410.12962](https://arxiv.org/abs/2410.12962))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2410.12962.lean` (`Papers.arxiv_2410_12962`)
- **Reused foundations**:
  - `PaperLib.Geometry.Euclidean.PlanarCurve` (`EuclideanGeometry.planarRot`, `EuclideanGeometry.planarCross`, `EuclideanGeometry.stdPlanarOrientation`)
  - `TauCeti.Geometry.Sphere.Circle` (`TauCeti.EuclideanSpace.sphereHomeomorphCircle`)
  - `Mathlib.Analysis.Calculus.Rademacher` (`LipschitzWith.ae_differentiableAt`) and `Mathlib.Topology.Instances.AddCircle.DenseSubgroup` (`AddCircle.denseRange_zsmul_coe_iff`)
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s.

## Formalization Notes

All differences from the source statements found in `main.tex` (*Graphs of
continuous but non-affine functions are never self-similar*, C. G. Moreira, J. Xi, and Y. Zhang)
are documented below: (1) exact source location,
(2) mathematical explanation of the counterexample, (3) compiling Lean 4 counterexample satisfying
all remaining original hypotheses, and (4) sharp amended theorem(s).

---

### 1. Missing hypothesis $\rho_\theta \neq I$ ($\theta \notin 2\pi \mathbb{Z}$) in Lemma 3.2 (Section 3.2, lines 1088–1105)

1. **Source location**: `main.tex`, Section 3.2, Lemma 3.2 (lines 1088–1105), within the context of Proposition 3.1 (lines 1054–1087).
2. **Counterexample explanation**: Lemma 3.2 asserts: *"If $G$ is not a straight line, then $\mathrm{Im}\,\Phi$ contains an arc in $S^1$."* Here $G = \{(x, f(x)) : x \in [0, 1]\}$ is the graph of a continuous function $f : [0, 1] \to \mathbb{R}$, $S(x) = r \rho_\theta(x) + b$ ($0 < r < 1$) is a contracting rotation similitude with $S(G) \subseteq G$ and fixed point $p^* \in G$, and $\Phi(p) = (p - p^*)/\|p - p^*\|$ is the unit direction map on $G \setminus \{p^*\}$.

   In Case 2 of the source proof (`main.tex:1100`), the authors write: *"If $\mathrm{Im}\,\Phi$ consists of two points, these must be antipodal due to the invariance of $\mathrm{Im}\,\Phi$ under $\rho_\theta$. This implies all points in $G$ are collinear, so $G$ is again a straight line."* When $\rho_\theta = I$ ($\theta \in 2\pi \mathbb{Z}$), forward invariance $\rho_\theta(\mathrm{Im}\,\Phi) \subseteq \mathrm{Im}\,\Phi$ holds trivially for every subset of $S^1$ and therefore does not force two distinct direction points to be antipodal.

   Explicitly, take $f(x) = |x - 1/2|$ on $[0, 1]$ and $S(x) = \frac{1}{2} x + (1/4, 0)$ ($r = 1/2$, $\theta = 0$, $\rho_0 = I$):
   - $f$ is continuous on $[0, 1]$ and non-affine ($f(0) = 1/2$, $f(1/2) = 0$, $f(1) = 1/2$), so $G$ is not a straight line;
   - $S$ maps $(x, |x - 1/2|)$ to $(\frac{1}{2}x + \frac{1}{4}, \frac{1}{2}|x - 1/2|) = (\frac{1}{2}x + \frac{1}{4}, |(\frac{1}{2}x + \frac{1}{4}) - \frac{1}{2}|) \in G$, so $S(G) \subseteq G$, with unique fixed point $p^* = (1/2, 0) \in G$;
   - for $x \in [0, 1/2)$ we have $\Phi(x, |x - 1/2|) = (-1/\sqrt{2}, 1/\sqrt{2})$, and for $x \in (1/2, 1]$ we have $\Phi(x, |x - 1/2|) = (1/\sqrt{2}, 1/\sqrt{2})$. Thus $\mathrm{Im}\,\Phi$ consists of two non-antipodal unit vectors, is finite of cardinality $2$, and contains no circle arc $J \subseteq S^1$.

   Adding the sharp hypothesis $\rho_\theta \neq I$ (`planarClockRot θ ≠ .refl ℝ (EuclideanSpace ℝ (Fin 2))`) repairs Lemma 3.2: if $\mathrm{Im}\,\Phi$ contains no circle arc, each of its two preconnected hemisphere branches is a subsingleton, so under $\rho_\theta \neq I$ either $\mathrm{Im}\,\Phi$ is a single fixed point (impossible for $\rho_\theta \neq I$) or two points swapped by $\rho_\theta$ (forcing $\rho_\theta^2 = I$ with $\rho_\theta \neq I$, hence $\rho_\theta = -I$ and $G$ collinear). Since $\rho_\theta = I$ is already an allowed alternative in Proposition 3.1, this sharp amended lemma suffices for Proposition 3.1 without weakening it.
3. **Compiling Lean counterexample** (`Papers/arxiv_2410_12962/RotationRigidity.lean`):
   - `Papers.arxiv_2410_12962.erratum_containarc_v_shape`
4. **Sharp amended theorem** (`Papers/arxiv_2410_12962/RotationRigidity.lean`):
   - `Papers.arxiv_2410_12962.lem_containarc_repaired`

## Source & Attribution

- **Title**: *Graphs of continuous but non-affine functions are never self-similar*
- **Author(s)**: Carlos Gustavo Moreira, Jinghua Xi and Yiwei Zhang
- **Source**: [https://arxiv.org/abs/2410.12962](https://arxiv.org/abs/2410.12962) (latest arXiv record: [`arXiv:2410.12962v1`](https://arxiv.org/abs/2410.12962v1), 2024-10-16)
- **Copyright**: Copyright © 2024 Carlos Gustavo Moreira, Jinghua Xi and Yiwei Zhang (retained by the original author(s) / copyright holder(s) under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2410.12962.lean` and `Papers/arxiv-2410.12962/**/*.lean`) and accompanying `README.md` is a modified, adapted work generated autonomously by AI from the source preprint: informal definitions, lemmas, and theorems were translated into Lean 4 declarations with machine-checked proofs (and any formalization discrepancies recorded in `## Formalization Notes`). Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Mathematical Overview & Highlights

1. **Contracting Similitudes, Clockwise Rotations, Word IFS & Function Graphs (`SelfSimilarDefs.lean`)**:
   - Formalizes contracting similitudes `contractingSimilitude r O b x = r • O x + b` on `EuclideanSpace ℝ (Fin m)` (`IsContractingSimilitude`, `IsSelfSimilar`, Banach fixed point `similitudeFixedPoint`) alongside clockwise planar rotations `planarClockRot θ = EuclideanGeometry.planarRot (-θ)` (`IsRotSimilitude`, `IsSelfSimilarRot`).
   - Formalizes word iteration (`wordMap`, `wordRatio`, `wordOrtho`, `wordClockAngle`) matching $S_\alpha = S_{i_n} \circ \dots \circ S_{i_1}$, planar graphs `functionGraphOn f I`, affineness `IsAffineOn`, the unit circle `planeUnitCircle` with poles `northPole`/`southPole` and open connected arcs `IsCircleArc`, `oscillationOn`, framing rectangles `rectBox`/`framingRect`, and the direction map `directionMap`.
2. **Minimal Subcovers, Irrational Circle Orbits & `O(2)` Classification (`MinimalCover.lean`)**:
   - Proves the ordered minimal closed-interval subcover theorem `exists_minimal_subcover_Icc` (total length `≤ 2 * (y - x) + 2 * δ`, specializing via `sum_sub_le_four_mul_of_le` to `4 * δ` when `y - x ≤ δ`) and oscillation telescoping `abs_sub_le_sum_osc_of_chain`.
   - Proves forward `ℕ`-orbit full-circle covering (`irrational_planarRot_iUnion_eq_sphere`) from `AddCircle.denseRange_zsmul_coe_iff` and compactness of `Circle`.
   - Classifies linear isometry equivalences of `EuclideanSpace ℝ (Fin 2)`: `det_sq_eq_one_of_linearIsometryEquiv`, `linearIsometryEquiv_det_eq_one_or_neg_one`, `exists_planarRot_of_det_eq_one`, and `det_trans_eq_one_of_det_eq_neg_one`.
3. **Rotation Rigidity & Lemma 3.2 Formalization note (`RotationRigidity.lean`)**:
   - Proves `cor_fullcircle` (Lemma 2.1) and builds explicit open-hemisphere homeomorphisms `rightHemisphereHomeomorphIoo`, `leftHemisphereHomeomorphIoo : ... ≃ₜ Set.Ioo (-1) 1` to extract circle arcs from preconnected non-subsingleton subsets of either branch of $\Phi(G \setminus \{p^*\})$.
   - Documents and proves the V-shaped counterexample `erratum_containarc_v_shape` ($f(x) = |x - 1/2|$, identity similitude) refuting the unguarded statement of Lemma 3.2, and proves the sharp amended lemma `lem_containarc_repaired` under `planarClockRot θ ≠ .refl ℝ (EuclideanSpace ℝ (Fin 2))`.
   - Proves `prop_rigidrotation` (Proposition 3.1) across irrational rotations (`cor_fullcircle`), rational denominators `n ≥ 3` (via straddling open intervals in `AddCircle 1` and contradiction with connectedness of the branch image), `n ≤ 2` (`I` and `-I`), and the affine case. Deduces the `O(2)` consequences `eq_refl_or_neg_of_det_eq_one` and `exists_pair_ortho_covering_wordOrtho` (all word orthogonal parts lie in `{I, -I, R, R ∘ (-I)}`).
4. **Vitali Covering, Lipschitz Continuity & Affine Rescaling (`LipschitzCover.lean`)**:
   - Proves exact word framing `wordMap_framingRect_spec`, minimal-cover secant bound `claim_lip`, and `prop_Vitalicovering_rot` (`4 * oscillationOn f (Set.Icc 0 1)`-Lipschitz for `IsSelfSimilarRot`).
   - Generalizes Proposition 3.3 to arbitrary `O(2)` self-similar graphs in `prop_Vitalicovering` (using `exists_firstCoord_ne_of_not_isAffineOn` and `exists_pair_ortho_covering_wordOrtho`), and establishes affine rescaling invariance (`rescaledGraphFun`, `lipschitzOnWith_of_isSelfSimilar_Icc`).
5. **Affine Rigidity & Intended-Domain Witnesses (`AffineRigidity.lean`)**:
   - Formalizes Sec. 3.4 slope preservation `claimfinal`, rotation attacher `lem_attacher_rot` (`0 ≤ a → a < b → b ≤ 1`), binary Cantor decomposition `cantorStage`, converse constructions (`isAffineOn_imp_isSelfSimilarRot`, `isAffineOn_imp_isSelfSimilar`), and Cantor-stage rigidity (`thm_maintheormrigidity_rot`, `thm_maintheormrigidity_rot_Icc`).
   - Proves full `O(2)` rigidity (`thm_maintheormrigidity_zero_one`, `thm_maintheormrigidity_Icc`, `thm_maintheormrigidity`, `cor_non_affine_not_selfSimilar`, and general `O(2)` `lem_attacher`) by applying `prop_Vitalicovering` and Rademacher's theorem (`LipschitzWith.ae_differentiableAt`) to the clamped extension of $f$, followed by subsequential word blowup against the tangent line at an interior differentiability point.
   - Includes positive affine witness `witness_affine_selfSimilarRot`, negative V-shape witness `witness_abs_not_selfSimilar`, and the continuous non-affine Takagi function `takagiFun` (`witness_takagi_not_selfSimilar`, Figure 1.1).

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1, Def. contracting similitude / self-similar (Eq. (1.1)) | `SelfSimilarDefs.lean` | `contractingSimilitude`, `IsContractingSimilitude`, `similitudeFixedPoint`, `IsSelfSimilar` |
| Sec. 1, Thm. 1.1 (any compact interval $I$) | `AffineRigidity.lean` | `thm_maintheormrigidity`, `thm_maintheormrigidity_Icc`, `thm_maintheormrigidity_zero_one`, `cor_non_affine_not_selfSimilar` |
| Sec. 1, Fig. 1.1 (Takagi function example, lines 800, 846) | `AffineRigidity.lean` | `takagiFun`, `continuous_takagiFun`, `not_isAffineOn_takagiFun`, `witness_takagi_not_selfSimilar` |
| Sec. 2, Planar rotation similitudes & words (Section 2) | `SelfSimilarDefs.lean` | `planarClockRot`, `IsRotSimilitude`, `IsSelfSimilarRot`, `wordMap`, `wordRatio`, `wordOrtho`, `wordClockAngle` |
| Sec. 2, Lem. 2.1 (irrational rotation covering) | `MinimalCover.lean`, `RotationRigidity.lean` | `irrational_planarRot_iUnion_eq_sphere`, `cor_fullcircle` |
| Sec. 3.2, `S¹`, poles, (3.1), (3.2), (3.5) | `SelfSimilarDefs.lean`, `RotationRigidity.lean` | `planeUnitCircle`, `northPole`, `southPole`, `IsCircleArc`, `directionMap`, `ortho_image_directionImage_subset`, `ortho_symm_image_compl_directionImage_subset` |
| Sec. 3.2, Lem. 3.2 (Formalization note counterexample & repair) | `RotationRigidity.lean` | `erratum_containarc_v_shape`, `lem_containarc_repaired` |
| Sec. 3.2, Prop. 3.1 & `O(2)` extensions | `MinimalCover.lean`, `RotationRigidity.lean` | `prop_rigidrotation`, `eq_refl_or_neg_of_det_eq_one`, `exists_pair_ortho_covering_wordOrtho` |
| Sec. 3.3, Oscillation, framing rectangles, (3.8) | `SelfSimilarDefs.lean`, `LipschitzCover.lean` | `oscillationOn`, `rectBox`, `framingRect`, `wordMap_framingRect_spec` |
| Sec. 3.3, Claim 3.4, Prop. 3.3 | `MinimalCover.lean`, `LipschitzCover.lean` | `exists_minimal_subcover_Icc`, `sum_sub_le_four_mul_of_le`, `abs_sub_le_sum_osc_of_chain`, `claim_lip`, `prop_Vitalicovering_rot`, `prop_Vitalicovering`, `lipschitzOnWith_of_isSelfSimilar_Icc` |
| Sec. 3.4, Claim 3.6, Prop. 3.5, Cantor proof | `AffineRigidity.lean` | `claimfinal`, `lem_attacher_rot`, `lem_attacher`, `cantorStage`, `thm_maintheormrigidity_rot`, `thm_maintheormrigidity_rot_Icc` |

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe module-system PaperLib Papers
lake exe axioms --module 'Papers.arxiv_2410_12962'
```

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2410.12962/SelfSimilarDefs.lean` | 1,254 |
| `Papers/arxiv-2410.12962/MinimalCover.lean` | 763 |
| `Papers/arxiv-2410.12962/RotationRigidity.lean` | 1,494 |
| `Papers/arxiv-2410.12962/LipschitzCover.lean` | 1,121 |
| `Papers/arxiv-2410.12962/AffineRigidity.lean` | 1,175 |
| `Papers/arxiv-2410.12962.lean` | 102 |
| **Total (`Papers/arxiv-2410.12962*`)** | **5,909** |

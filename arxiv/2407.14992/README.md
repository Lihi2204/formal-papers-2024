# On the Strength of Burer's Lifted Convex Relaxation to Quadratic Programming with Ball Constraints (`arXiv:2407.14992v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Fatma Kılınç-Karzan and Shengding Sun, *"On the strength of Burer's lifted
convex relaxation to quadratic programming with ball constraints"*, `arXiv:2407.14992v1`.

## Formalization Notes

The notes below record four statement discrepancies and implicit-domain clarifications encountered
while formalizing `arXiv:2407.14992v1` (*"On the strength of Burer's lifted convex relaxation to
quadratic programming with ball constraints"*, Fatma Kılınç-Karzan and Shengding Sun). None affects
the mathematical validity of the paper's main conclusions on Burer's lifted relaxation
$\mathcal{C}_m \cap \{Z \in \mathbb{S}^{n+2} : Z_{n+2, n+2} = 1\}$.

---

### 1. Homogeneous Right-Hand Side $\beta = 0$ in Lemma 1

- **Compiled source location (`arXiv:2407.14992v1`)**: `main2.4.tex`, lines 256–261 (`Lemma 1`, Section 3.2).
- **Note**: Lemma 1 states that if $K$ is a rank-one generated (ROG) cone and
  $\langle \alpha, \xi \rangle \le \beta$ is a valid inequality for $K$, then
  $K \cap \{\xi : \langle \alpha, \xi \rangle = \beta\}$ is ROG, citing part of Lemma 3 of Argue,
  Kılınç-Karzan, and Wang (`arXiv:2007.07433`). Because $K$ is a cone ($0 \in K$ and
  $t \xi \in K$ for all $t \ge 0$), validity of $\langle \alpha, \xi \rangle \le \beta$ on $K$
  implies $\beta \ge 0$ and $\langle \alpha, \xi \rangle \le 0$ for every $\xi \in K$. When
  $\beta > 0$, no element of $K$ can satisfy $\langle \alpha, \xi \rangle = \beta$, so the slice
  $K \cap \{\xi : \langle \alpha, \xi \rangle = \beta\}$ is empty (omitting $0$) and is not a cone.
  Every application of Lemma 1 in Section 3.2 uses the homogeneous case $\beta = 0$ (namely
  $\langle -Q, Z \rangle \le 0$ and $-(d^1)^\top Z d^2 \le 0$).
- **Counterexample in Lean**: `Papers.arxiv_2407_14992.burerSingleCone_hyperplaneSlice_eq_empty_of_pos`
  (`Papers/arxiv_2407_14992/ExtremeRays.lean`) instantiates $n = 1$, $c^1 = c^2 = 0$, $r_1 = r_2 = 1$
  (so $S = [-1, 1] \ne \emptyset$), the nontrivial ROG cones $K_1 = \mathcal{C}_1(d^1)$ and
  $K_2 = \tilde{\mathcal{C}}_2$, $\alpha = 0$, and $\beta = 1 > 0$, verifying that
  $\langle \alpha, \xi \rangle \le \beta$ holds for all $\xi \in K_i$ while
  $\{\xi \in K_i : \langle \alpha, \xi \rangle = \beta\} = \emptyset$ is not the carrier of any
  pointed cone.
- **Amended statement in Lean**: `Papers.arxiv_2407_14992.isRankOneGenerated_hyperplaneFace_of_le_zero`
  (`Papers/arxiv_2407_14992/ExtremeRays.lean`, specializing `ProperCone.IsRankOneGenerated.hyperplaneFace`)
  establishes that for $\beta = 0$, if $K$ is ROG and $\langle \alpha, \xi \rangle \le 0$ for all
  $\xi \in K$, then $K \cap \{\xi : \langle \alpha, \xi \rangle = 0\}$ is ROG.

---

### 2. Slice Normalization $Z_{n+2, n+2} = 1$ ($\sum_{i=1}^r \alpha_i = 1$) in Lemma 2 and Theorems 1, 2, and 5

- **Compiled source location (`arXiv:2407.14992v1`)**: `main2.4.tex`, lines 168–170 (`Theorem 1`), lines 179–184 (`Theorem 2`), lines 340–345
  (`Lemma 2`), and lines 348–350 (`Theorem 5`).
- **Note**: Section 2 (Equation (3), lines 111–116) defines $\mathcal{C}_m$
  as a homogeneous cone in $\mathbb{S}_+^{n+2}$ and defines Burer's lifted convex relaxation as the
  intersection $\mathcal{C}_m \cap \{Z \in \mathbb{S}^{n+2} : Z_{n+2, n+2} = 1\}$. In Section 3.4,
  Theorem 6 (lines 487–492) explicitly includes the slice condition
  $Z_{n+2, n+2} = 1$. By contrast, Anstreicher's Kronecker RLT map $\mathcal{K}_{i, j}(X, x)$
  (lines 323–335) is inhomogeneous affine in $(X, x)$, with constant term
  $\mathcal{K}_{i, j}(0, 0) = \mathcal{A}(-c^j, r_j) \otimes \mathcal{A}(-c^i, r_i)$:
  1. In Lemma 2, for arbitrary $\alpha_1, \dots, \alpha_r \in
     \mathbb{R}$,
     $$\mathcal{K}\!\left(\sum_{i=1}^r \alpha_i x_i x_i^\top, \sum_{i=1}^r \alpha_i x_i\right) -
       \sum_{i=1}^r \alpha_i \bigl(\mathcal{A}_2(x_i) \otimes \mathcal{A}_1(x_i)\bigr)
       = \left(1 - \sum_{i=1}^r \alpha_i\right)\bigl(\mathcal{A}_2(0) \otimes \mathcal{A}_1(0)\bigr),$$
     so the unhomogenized equality requires the affine-combination condition
     $\sum_{i=1}^r \alpha_i = 1$ (additionally, line 343 writes $x$ in place of $x_i$ inside the
     right-hand sum).
  2. Consequently, in Theorems 1, 2, and 5, positive conic scaling $Z \mapsto \lambda Z$ along a ray
     of $\mathcal{C}_m$ scales $(X, x)$ by $\lambda$ while leaving the constant terms in
     $\mathcal{K}_{i, j}(\pi_X(Z), \pi_x(Z))$ unscaled, so $\mathcal{K}_{i, j}(\pi_X(Z), \pi_x(Z))
     \succeq 0$ holds on the normalized relaxation slice $Z_{n+2, n+2} = 1$ (or homogeneously across
     all of $\mathcal{C}_m$ when constant terms are multiplied by $Z_{n+2, n+2}$), rather than for
     arbitrary unnormalized $Z \in \mathcal{C}_m$.
- **Counterexamples in Lean**:
  - For Lemma 2 without $\sum_{i=1}^r \alpha_i = 1$:
    `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_ne_of_sum_ne_one_witness`
    (`Papers/arxiv_2407_14992/KroneckerLemmas.lean`) on $n = 1$, $c^1 = 0$, $r_1 = 1$, $c^2 = 1$,
    $r_2 = 1$ ($S = [0, 1] \ne \emptyset$), $x_1 = 1/2 \in S$, and $\alpha_1 = 2$.
  - For Theorems 1, 2, and 5 without $Z_{n+2, n+2} = 1$:
    `Papers.arxiv_2407_14992.unnormalized_kroneckerRLT_counterexample_rankThreeWitnessZ`
    (`Papers/arxiv_2407_14992/KroneckerMain.lean`) constructs the explicit rational matrix
    `rankThreeWitnessZ` on $n = 1$, $m = 2$, $c^1 = 0$, $r_1 = 1$, $c^2 = 1$, $r_2 = 1$
    ($S = [0, 1] \ne \emptyset$), proving that it spans a rank-$3$ extreme ray of $\mathcal{C}_2$
    (hence belongs to $\mathcal{C}_2$ and $\mathcal{C}_{\{1, 2\}}$) with $Z_{3, 3} = 293 / 73$, yet
    $\mathcal{K}_{1, 2}(\pi_X(Z), \pi_x(Z))$ is not positive semidefinite.
- **Amended statements in Lean**:
  - Normalized slice ($Z_{n+2, n+2} = 1$ / $\sum_{i=1}^r \alpha_i = 1$):
    `Papers.arxiv_2407_14992.kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one`,
    `Papers.arxiv_2407_14992.posSemidef_kroneckerRLTTwo_of_isExtremeRay_rank_gt_one`,
    `Papers.arxiv_2407_14992.posSemidef_kroneckerRLT_of_mem_burerPairCone`, and
    `Papers.arxiv_2407_14992.posSemidef_kroneckerRLT_of_mem_burerCone` (verified jointly on the
    normalized rank-$3$ extreme ray `rankThreeWitnessNormalizedZ` in
    `Papers.arxiv_2407_14992.joint_normalized_nonvacuity_rankThreeWitnessNormalizedZ`).
  - Homogenized cone form (for all $Z \in \mathcal{C}_{\{i, j\}}$ and $Z \in \mathcal{C}_m$ without
    slice normalization):
    `Papers.arxiv_2407_14992.homogKroneckerRLTTwo_sum_outerSelf_liftVec_one`,
    `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLTTwo_of_isExtremeRay_rank_gt_one`,
    `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLT_of_mem_burerPairCone`, and
    `Papers.arxiv_2407_14992.posSemidef_homogKroneckerRLT_of_mem_burerCone`.

---

### 3. Positive Radii $r_1, r_2 > 0$ in Lemma 3

- **Compiled source location (`arXiv:2407.14992v1`)**: `main2.4.tex`, lines 353–364 (`Lemma 3`,
  Section 3.3) and Appendix A, lines 660–707.
- **Note**: Both the statement of Lemma 3 (line 362) and its completed-square proof in Appendix A
  (lines 670, 685, 703) divide by $r_1$ and $r_2$, so `dotProduct_ballArrow_mulVec_slice`,
  `dotProduct_kronecker_ballArrow_eq`, and `dotProduct_kronecker_ballArrow_ge` in
  `Papers/arxiv_2407_14992/KroneckerLemmas.lean` explicitly assume `0 < r₁` and `0 < r₂` (in
  Theorem 5, `0 < r₁` and `0 < r₂` follow automatically from $\|x^1 - c^1\|_2 < r_1$ and
  $\|x^1 - c^2\|_2 < r_2$).

---

### 4. Coordinate Index $j \in [n]$ and Dimension $n = 0$ vs. $n \ge 1$ in Section 4

- **Compiled source location (`arXiv:2407.14992v1`)**: `main2.4.tex`, Section 4, item 4, lines
  625–636.
- **Note**: Lines 625 and 628 write $j \in [m]$ in $a x_j + b$ and in the $2 \times 2$
  localizing matrices instead of $j \in [n]$ (matching the spatial coordinates $x_1, \dots, x_n$
  in the displayed vector on lines 631–633). In `Papers/arxiv_2407_14992/MomentSOS.lean`, the
  coordinate index ranges over `j : Fin n`; for general `n` (including `n = 0`),
  `burerPseudoMomentMatrix_mem_burerCone` includes `0 ≤ M (ballPoly c r i)`, whereas
  `burerPseudoMomentMatrix_mem_burerCone_of_one_le` omits it when `1 ≤ n` (as it follows from
  `(coordLocalizingMatrix M (ballPoly c r i) ⟨0, hn⟩).PosSemidef`).

## Source & Attribution

- **Title**: *On the strength of Burer's lifted convex relaxation to quadratic programming with ball constraints*
- **Authors**: Fatma Kılınç-Karzan, Shengding Sun
- **Source**: https://arxiv.org/abs/2407.14992 (`arXiv:2407.14992v1`); published in *Mathematical Programming* (2025), DOI: `10.1007/s10107-025-02278-1` (https://doi.org/10.1007/s10107-025-02278-1)
- **Copyright**: Copyright © 2024 Fatma Kılınç-Karzan, Shengding Sun, retained under the Creative Commons Attribution 4.0 International license.
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/, full legal code at https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5 of CC BY 4.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2407_14992/*.lean`) together with `README.md` constitute an AI-generated formalization adapted from the `arXiv:2407.14992v1` preprint.
- **Non-Endorsement**: No endorsement by the original authors or journal is implied.

## Mathematical Scope

Every definition, lemma, proposition, theorem, and appendix proof in `arXiv:2407.14992v1` is
formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external megatheorems or unproven conjecture hypotheses:

- **Lifted semidefinite and second-order cone geometry (Sections 1, 2, and 3.1)**: the $m$-ball
  feasible set $S \subseteq \mathbb{R}^n$, the lifted quadratic cone $\mathcal{D}$, the homogenized
  lift $\widetilde{S} \subseteq \mathbb{R}^{n+2}$ and its convex-hull projection identity, the
  Lorentz cone $\mathbb{L}^{n+2}$ and its topological boundary, Burer's cones $\mathcal{C}_m$,
  $\mathcal{C}_{\{i, j\}}$, $\mathcal{C}_2$, $\tilde{\mathcal{C}}_2$, and $\mathcal{C}_1$, Fact 1
  relating $w^\top Q w$ to $P w \in \mathbb{L}^{n+2} \cup (-\mathbb{L}^{n+2})$, and Proposition 1
  characterizing rank-one extreme rays of $\mathcal{C}_m$.
- **Rank-one generation and non-rank-one extreme ray decomposition (Section 3.2)**: unconditional
  proofs under standard Lean axioms that $\mathcal{C}_1(d)$ (Proposition 2, restated from Burer
  2024 Lemma 3) and $\tilde{\mathcal{C}}_2$ (Theorem 3, restated from Burer 2024 Theorem 1) are
  rank-one generated (ROG), preservation of ROG under homogeneous valid-inequality hyperplane faces
  (Lemma 1), the exact rank-$r$ decomposition of non-rank-one extreme rays of $\mathcal{C}_2$ into
  one strictly interior point of both balls and $r - 1$ boundary points of the first ball (Theorem
  4), and an explicit rational rank-$3$ extreme ray of $\mathcal{C}_2$ for $n = 1$.
- **Domination of Anstreicher's Kronecker RLT inequalities (Sections 3, 3.3, and Appendix A)**:
  affine and homogenized Kronecker RLT decompositions (Lemma 2), the Appendix A sum-of-squares lower
  bound on $\mathcal{A}_2(x) \otimes \mathcal{A}_1(x)$ (Lemma 3), the $(n + 1) \times (n + 1)$
  moment-matrix positive-semidefiniteness argument, and Theorems 1, 2, and 5 proving
  $\mathcal{K}_{i, j}(\pi_X(Z), \pi_x(Z)) \succeq 0$ on the normalized slice $Z_{n+2, n+2} = 1$ (as
  well as homogeneously across $\mathcal{C}_{\{i, j\}}$ and $\mathcal{C}_m$) whenever $S \ne
  \emptyset$.
- **Domination of Zhen et al.'s RLT inequalities (Section 3.4)**: Euclidean matrix operator-norm
  equivalence $\lVert X - x(c^j)^\top - c^i x^\top + c^i(c^j)^\top \rVert_{2 \to 2} \le r_i r_j \iff
  \mathcal{Z}_{i, j}(X, x) \succeq 0$, implied trace and diagonal-block upper bounds, and Theorem 6
  establishing $\mathcal{Z}_{i, j}(\pi_X(Z), \pi_x(Z)) \succeq 0$ for all $Z \in
  \mathcal{C}_{\{i, j\}}$ with $Z_{n+2, n+2} = 1$.
- **Moment–SOS hierarchy interpretation (Section 4)**: formalization of the $(n + 2) \times (n + 2)$
  pseudomoment matrix $Z(\mathcal{M})$ over `MvPolynomial (Fin n) ℝ →ₗ[ℝ] ℝ`, verification of all
  four conic constraints from polynomial nonnegativity conditions, and implication from the
  second-level Lasserre–Parrilo moment–sum-of-squares hierarchy.

Minor statement discrepancies in `arXiv:2407.14992v1` (homogeneity $\beta = 0$ in Lemma 1, the
slice normalization $Z_{n+2, n+2} = 1$ / $\sum_i \alpha_i = 1$ for the inhomogeneous operator
$\mathcal{K}_{i, j}$ in Lemma 2 and Theorems 1, 2, and 5, positive radii $r_1, r_2 > 0$ in Lemma 3,
and the Section 4 coordinate index $j \in [n]$) are documented with compiling rational
counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper section (`arXiv:2407.14992v1`) | Lean module | Key declarations |
|:--- |:--- |:--- |
| Sections 1, 2 & 3.1 (eqs. 1–6, Fact 1, Prop. 1) | `Papers/arxiv_2407_14992/Defs.lean` | `ballConstraintSet`, `liftedQuadCone`, `homogBallSet`, `lorentzConeLast`, `burerCone`, `burerPairCone`, `burerConeTwo`, `burerExactConeTwo`, `inner_burerQ_outerSelf_nonneg_iff`, `inner_burerQ_outerSelf_eq_zero_iff_mem_frontier`, `rank_one_extreme_ray_burerCone` |
| Section 3.2 (Thm. 3, Prop. 2, Lemma 1, Thm. 4) | `Papers/arxiv_2407_14992/ExtremeRays.lean` | `isRankOneGenerated_burerSingleCone`, `isRankOneGenerated_burerExactConeTwo`, `isRankOneGenerated_hyperplaneFace_of_le_zero`, `non_rank_one_extreme_ray_burerConeTwo`, `rankThreeWitnessZ` |
| Section 3.3 & Appendix A (Lemmas 2 & 3, PSD engine) | `Papers/arxiv_2407_14992/KroneckerLemmas.lean` | `kroneckerRLTTwo_sum_outerSelf_fin_of_sum_eq_one`, `homogKroneckerRLTTwo_sum_outerSelf_liftVec_one`, `dotProduct_kronecker_ballArrow_ge`, `kronMomentMatrix`, `posSemidef_sum_kronecker_of_burerAct_mem` |
| Sections 3 & 3.3 (Theorems 1, 2, and 5) | `Papers/arxiv_2407_14992/KroneckerMain.lean` | `posSemidef_kroneckerRLTTwo_of_isExtremeRay_rank_gt_one`, `posSemidef_kroneckerRLT_of_mem_burerPairCone`, `posSemidef_kroneckerRLT_of_mem_burerCone`, `posSemidef_homogKroneckerRLT_of_mem_burerCone`, `joint_normalized_nonvacuity_rankThreeWitnessNormalizedZ` |
| Section 3.4 (eqs. 11–14, Theorem 6) | `Papers/arxiv_2407_14992/ZhenRLT.lean` | `posSemidef_zhenMatrix_iff_l2_opNorm_le`, `trace_zhenBlock_self_le_sq`, `posSemidef_sq_smul_one_sub_zhenBlock_self`, `posSemidef_fromBlocks_zhenBlock`, `posSemidef_zhenMatrix_of_mem_burerPairCone`, `posSemidef_zhenMatrix_of_mem_burerCone` |
| Section 4 (Moment–SOS viewpoint) | `Papers/arxiv_2407_14992/MomentSOS.lean` | `burerBasisPoly`, `ballPoly`, `burerPseudoMomentMatrix`, `coordLocalizingMatrix`, `burerPseudoMomentMatrix_mem_burerCone`, `burerPseudoMomentMatrix_mem_burerCone_of_levelTwo` |

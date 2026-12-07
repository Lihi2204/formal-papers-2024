# Formalization of arXiv:2403.03665 (`Papers.arxiv_2403_03665`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Formalized preprint source: Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio Quarteroni,
*Robust Radial Basis Function Interpolation Based on Geodesic Distance for the Numerical Coupling
of Multiphysics Problems*, `arXiv:2403.03665`
([https://arxiv.org/abs/2403.03665](https://arxiv.org/abs/2403.03665); published in *SIAM Journal
on Scientific Computing*, 2024, DOI:
[https://doi.org/10.1137/24m1643888](https://doi.org/10.1137/24m1643888)), staged LaTeX file
`paper-rbf-geodesic.tex` (`arXiv:2403.03665v1`, submitted `2024-03-06`).

Below are the five statement discrepancies identified in the compiled LaTeX source of
`arXiv:2403.03665`, each accompanied by its exact source location, mathematical explanation,
compiling Lean counterexample on canonical carriers satisfying the remaining assumptions of the
paper, and sharp amended formulation.

---

### 1. Wendland Basis Domain and Singular Radius $r = 0$ (Section 2.1, Eq. (2))

1. **Source location**: `paper-rbf-geodesic.tex`, Section 2.1,
   lines 101–104 (Eq. (2)).
2. **Mathematical explanation**: The text states the signature
   $\phi : \mathbb{R} \times [0, +\infty) \to [0, 1]$ alongside $r_j > 0$, and then writes
   \[
     \phi(t, r) = \max\left\{1 - \frac{t}{r}, 0\right\}^4 \left(1 + 4 \frac{t}{r}\right)
     \quad \text{for } r \ge 0.
   \]
   Two boundary mismatches occur in the printed signature and qualifier:
   - On negative radial arguments $t < 0$ with $r > 0$, $1 - t / r > 1$, so
     $\max\{1 - t / r, 0\}^4 (1 + 4 t / r)$ neither stays in $[0, 1]$ nor has compact support;
     for example, at $(t, r) = (-1, 1)$ one obtains $\phi(-1, 1) = 2^4 \cdot (-3) = -48 \notin [0, 1]$.
   - At $r = 0$, the expression $t / r$ has a division-by-zero singularity despite the printed
     qualifier "for $r \ge 0$", and $\phi$ admits no continuous extension to $(0, 0)$ from $r > 0$:
     $\lim_{r \to 0^+} \phi(0, r) = 1$, whereas $\lim_{r \to 0^+} \phi(r, r) = 0$ and
     $\lim_{r \to 0^+} \phi(1, r) = 0$.
3. **Compiling Lean witnesses** (`Papers/arxiv-2403.03665/RBF.lean`):
   - `Papers.arxiv_2403_03665.wendlandRBF_erratum_neg_arg`: proves
     `wendlandRBF (-1) 1 = -48 ∧ wendlandRBF (-1) 1 ∉ Set.Icc (0 : ℝ) 1`.
   - `Papers.arxiv_2403_03665.wendlandRBF_erratum_zero_radius`: proves that along $r \to 0^+$,
     `wendlandRBF 0 r → 1` while `wendlandRBF r r → 0` and `wendlandRBF 1 r → 0`, showing that
     the singularity at $r = 0$ has no continuous extension to $(0, 0)$.
4. **Sharp amended theorems** (`Papers/arxiv-2403.03665/RBF.lean`):
   - `Papers.arxiv_2403_03665.wendlandRBF_mem_Icc`, `Papers.arxiv_2403_03665.wendlandRBF_pos_iff`,
     `Papers.arxiv_2403_03665.wendlandRBF_eq_zero_iff`, and `Papers.arxiv_2403_03665.wendlandRBF_antitoneOn`: prove exact
     $[0, 1]$-valuedness, compact support $[0, r)$, and monotonicity on the intended radial domain
     $t \ge 0$ and $r > 0$ (and `extWendlandRBF_mem_Icc` on $0 \le d \in \mathrm{WithTop}\ \mathbb{R}$,
     $r > 0$), while `Papers.arxiv_2403_03665.contDiff_wendlandRBF_abs` proves $C^2(\mathbb{R})$ regularity of
     the symmetrized radial profile $t \mapsto \phi(|t|, r)$ on all of $\mathbb{R}$ for $r > 0$.

---

### 2. Branch Overlap in Definition 4 (Thresholded Euclidean Distance, Eq. (8))

1. **Source location**: `paper-rbf-geodesic.tex`, Section 2.2,
   Definition 4 and Eq. (8), lines 168–179.
2. **Mathematical explanation**: Equation (8) defines
   \[
     d(\mathbf{x}, \mathbf{y}; R) = \begin{cases}
       +\infty & \text{if } g_h(\mathbf{x}, \mathbf{y}) > R, \\
       g_h(\mathbf{x}, \mathbf{y}) & \text{if } \beta h_{\max} + \|\mathbf{x} - \mathbf{y}\| <
         g_h(\mathbf{x}, \mathbf{y}) \le R, \\
       \|\mathbf{x} - \mathbf{y}\| & \text{if } g_h(\mathbf{x}, \mathbf{y}) \le
         \beta h_{\max} + \|\mathbf{x} - \mathbf{y}\|,
     \end{cases}
   \]
   omitting the upper guard $g_h(\mathbf{x}, \mathbf{y}) \le R$ from Branch 3. Whenever
   $R < g_h(\mathbf{x}, \mathbf{y}) \le \beta h_{\max} + \|\mathbf{x} - \mathbf{y}\|$ (which occurs
   for pairs of points in the same low-curvature region separated by Euclidean distance
   $\|\mathbf{x} - \mathbf{y}\| > R$, e.g., when $g_h(\mathbf{x}, \mathbf{y}) =
   \|\mathbf{x} - \mathbf{y}\| > R$ and $\beta, h_{\max} > 0$), Branch 1 and Branch 3 hold
   simultaneously and prescribe the distinct values $+\infty \neq \|\mathbf{x} - \mathbf{y}\|$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2403.03665/GeodesicDistance.lean`):
   - `Papers.arxiv_2403_03665.thresholdedDist_branches_overlap_counterexample`: on the connected
     2-vertex mesh `G = ⊤ : SimpleGraph (Fin 2)` in `EuclideanSpace ℝ (Fin 2)` with injective vertex
     map $\mathbf{x} = (0, 0)$, $\mathbf{y} = (2, 0)$, maximum edge length $h_{\max} = 2$,
     $\beta = 1 > 0$, and cutoff $R = 1 > 0$, proves simultaneously that
     $R < g_h(\mathbf{x}, \mathbf{y}) = 2$ and
     $g_h(\mathbf{x}, \mathbf{y}) = 2 \le 4 = \beta h_{\max} + \|\mathbf{x} - \mathbf{y}\|$, while
     $(+\infty : \mathrm{WithTop}\ \mathbb{R}) \neq \|\mathbf{x} - \mathbf{y}\|$.
4. **Sharp amended definition and theorem** (`Papers/arxiv-2403.03665/GeodesicDistance.lean`):
   - `Papers.arxiv_2403_03665.thresholdedDistCore` and `Papers.arxiv_2403_03665.thresholdedDist`: guard Branch 3 with
     $g_h(\mathbf{x}, \mathbf{y}) \le R$, and `Papers.arxiv_2403_03665.thresholdedDistCore_trichotomy` certifies
     that the three repaired regimes ($g_h > R$; $b + d < g_h \le R$; and
     $g_h \le R \wedge g_h \le b + d$) are pairwise disjoint and exhaustive over `WithTop ℝ`.

---

### 3a. $\max$ Instead of $\min$ in Support-Radius Cap (Algorithm 1, Line 18)

1. **Source location**: `paper-rbf-geodesic.tex`, Section 3.1,
   Algorithm 1, line 18 (`.tex` line 239).
2. **Mathematical explanation**: Algorithm 1 line 18 prints
   $r_j \gets \max\{\alpha\,g_h(\mathbf{x}_j^{\mathrm{src}}, \mathbf{z}), r_{\max}\}$. Using $\max$
   forces $r_j \ge r_{\max}$ for every node $j$, conflicting with:
   - Section 3.4 (`.tex` line 302), which treats $r_{\max}$ as the *maximum* RBF support radius
     ($r_j \le r_{\max}$) so that storing the $r_{\max}$-neighborhood of local vertices suffices to
     evaluate geodesic distances; and
   - Section 3.2 (`.tex` line 267) and Section 4.1.1 (`.tex` line 438), which require
     $r_j = \alpha g_h(\mathbf{x}_j^{\mathrm{src}}, \mathbf{z})$ when the $M$-th neighbor is within
     $r_{\max}$ and require $r_j \to 0$ as the mesh is refined.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2403.03665/ParallelAssembly.lean` and
   `Papers/arxiv-2403.03665/Dijkstra.lean`):
   - `Papers.arxiv_2403_03665.alg1_line18_max_erratum_counterexample`: proves `alg1LiteralRadius 2 3 4 = 6 > 4`
     and `∀ α dM rMax, rMax ≤ alg1LiteralRadius α dM rMax` (preventing shrinkage below $r_{\max}$).
   - `Papers.arxiv_2403_03665.submeshGeodesicQuery_gt_rMax_sharpness`: proves on a connected 2-vertex mesh in
     `EuclideanSpace ℝ (Fin 2)` with $r_{\max} = 1$ and uncapped $r_j = \max(3, 1) = 3 > r_{\max}$
     that Section 3.4's local $r_{\max}$-submesh query returns $\top$ and yields RBF weight $0$,
     whereas the global weight is $\phi(2, 3) > 0$.
4. **Sharp amended definition and theorems** (`Papers/arxiv-2403.03665/ParallelAssembly.lean` and
   `Papers/arxiv-2403.03665/Dijkstra.lean`):
   - `Papers.arxiv_2403_03665.cappedSupportRadius`: replaces $\max$ with $\min(\alpha d_M, r_{\max})$, proved in
     `alg1_line18_max_erratum_counterexample` to satisfy $r_j \le r_{\max}$ universally, agree with
     $\alpha d_M$ whenever $\alpha d_M \le r_{\max}$, remain strictly positive on positive inputs,
     and converge to $0$ as $d_M \to 0^+$, enabling exact distributed $r_{\max}$-submesh assembly
     in `Papers.arxiv_2403_03665.rbfInterpMatrix_localRMaxSubmesh` and
     `Papers.arxiv_2403_03665.rbfEvalMatrix_localRMaxSubmesh`.

---

### 3b. Un-Inflated Coarse Bounding Boxes Omit Off-Rank Halo Points (Algorithm 1, Lines 1–14)

1. **Source location**: `paper-rbf-geodesic.tex`, Section 3.1
   (line 202) and Algorithm 1, lines 1–14 (`.tex` lines
   219–233).
2. **Mathematical explanation**: Section 3.1 specifies only that rank $p$'s coarse bounding-box
   union $B_p \subset \mathbb{R}^n$ satisfies $X_p^{\mathrm{src}} \subseteq B_p$, and Algorithm 1
   lines 7 and 10 send $Y_{rp}^{\mathrm{src}} = X_r^{\mathrm{src}} \cap B_p$ and
   $Y_{rp}^{\mathrm{dst}} = X_r^{\mathrm{dst}} \cap B_p$ from rank $r$ to rank $p$. Because $B_p$ is
   not inflated by the query halo $r_j + 2 h_{\max}^{\mathrm{src}}$ used in line 20 ($C_j$), any
   remote point $\mathbf{x}_i^{\mathrm{src}}$ (or $\mathbf{x}_i^{\mathrm{dst}}$) owned by $r \neq p$
   that lies outside $B_p$ (for instance when $B_p$ is the tight bounding box of $X_p^{\mathrm{src}}$)
   is not communicated to rank $p$, even when $\|\mathbf{x}_i - \mathbf{x}_j^{\mathrm{src}}\| < r_j$
   for some $\mathbf{x}_j^{\mathrm{src}} \in X_p^{\mathrm{src}}$, dropping nonzero off-rank entries
   in column $j$ of $\Phi_{\mathrm{int}}$ and $\Phi_{\mathrm{eval}}$.
3. **Compiling Lean counterexample** (`Papers/arxiv-2403.03665/ParallelAssembly.lean`):
   - `Papers.arxiv_2403_03665.alg1_tight_coarse_box_erratum_counterexample`: on `EuclideanSpace ℝ (Fin 2)` with
     two MPI ranks `Proc = Fin 2`, connected 2-vertex mesh `G = ⊤`, rank-0 node $(0, 0)$, rank-1
     node $(1, 0)$, support radius $r \equiv 2$, and tight coarse representations
     $B_p = \{\mathbf{x}_p^{\mathrm{src}}\}$ satisfying $X_p^{\mathrm{src}} \subseteq B_p$ for all
     $p$, proves that rank 0 omits node $1$ from `mpiRecvSrc`, yielding
     `parallelInterpMatrix ... 1 0 = 0 ≠ 3 / 16 = rbfInterpMatrix ... 1 0` and
     `parallelEvalMatrix ≠ rbfEvalMatrix`.
4. **Sharp repaired predicate and theorems** (`Papers/arxiv-2403.03665/ParallelAssembly.lean`):
   - `Papers.arxiv_2403_03665.HasHaloContainment` and `Papers.arxiv_2403_03665.hasHaloContainment_of_inflate`: inflate the
     coarse representation $B_p$ by $r_j + 2 h_{\max}^{\mathrm{src}}$ around $X_p^{\mathrm{src}}$,
     under which `Papers.arxiv_2403_03665.parallelInterpMatrix_eq_rbfInterpMatrix`,
     `Papers.arxiv_2403_03665.parallelEvalMatrix_eq_rbfEvalMatrix`, and
     `Papers.arxiv_2403_03665.mthNearestDist_mpiRecvSrc_eq_univ` prove exact equality between distributed MPI
     assembly and global serial assembly for arbitrary independent source and destination partitions.

---

### 4a & 4b. Cutoff Return Value $R$ and Disconnected-Frontier Exhaustion in Algorithm 2

1. **Source location**: `paper-rbf-geodesic.tex`, Section 3.4
   (line 295) and Algorithm 2, lines 1–3 and 8–24 (`.tex` lines 314–337).
2. **Mathematical explanation**: Algorithm 2 exhibits two boundary discrepancies when paired with
   Eq. (8) and Algorithm 1:
   - **4a (Returning exact $R$ on Euclidean pre-check failure)**: Line 295 states *"we return an
     arbitrary value greater than or equal to $R$"*, and Algorithm 2 lines 1–3 execute
     `if ‖x - y‖ > R then return R`. However, both Eq. (8) ($g_h > R$ vs $g_h \le R$) and
     Algorithm 1 lines 24 & 31 (`if g_h(x_j^src, y) ≤ r_j`) test *non-strict* inequality $\le R$
     (with $R = r_j$). Because Definition 3 evaluates Algorithm 2 on the closest mesh vertices
     $\mathbf{x}', \mathbf{y}'$, across a disconnected slit one can have
     $\|\mathbf{x}' - \mathbf{y}'\| > r_j$ while the ambient points satisfy
     $\|\mathbf{x} - \mathbf{y}\| < r_j$. Returning $R = r_j$ satisfies $g_h \le r_j$, enters
     Eq. (8) Branch 3 (when $r_j \le \beta h_{\max} + \|\mathbf{x} - \mathbf{y}\|$), sets
     $d(\mathbf{x}, \mathbf{y}; r_j) = \|\mathbf{x} - \mathbf{y}\| < r_j$, and produces a strictly
     positive cross-slit RBF entry $\phi(\|\mathbf{x} - \mathbf{y}\|, r_j) > 0$ where the exact
     geodesic distance is $+\infty$ and the exact RBF entry is $0$.
   - **4b (Missing post-loop $+\infty$ return on disconnected components)**: Algorithm 2 initializes
     $A = \{\mathbf{x}\}$, inserts only graph neighbors into $A$, and returns *only* inside the
     `while A is not empty` loop at line 21 (`if z = y or s_z > R then return s_z`). When
     $\mathbf{x}$ and $\mathbf{y}$ lie in distinct connected components with
     $\|\mathbf{x} - \mathbf{y}\| \le R$ and every vertex reachable from $\mathbf{x}$ has geodesic
     distance $\le R$, neither pre-check nor in-loop return fires; $A$ becomes empty and the `while`
     loop terminates without returning a value.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2403.03665/Dijkstra.lean`):
   - `Papers.arxiv_2403_03665.alg2_line2_return_R_corrupts_rbf_counterexample`: on the disconnected 2-vertex
     mesh `G = ⊥ : SimpleGraph (Fin 2)` in `EuclideanSpace ℝ (Fin 2)` with vertices $(0, 0)$ and
     $(4, 0)$, $\beta = 1$, $h_{\max} = 2$, $R = 3$, and ambient points $\mathbf{x} = (1, 0)$,
     $\mathbf{y} = (3, 0)$ ($\|\mathbf{x}' - \mathbf{y}'\| = 4 > R > 2 = \|\mathbf{x} -
     \mathbf{y}\|$), proves that returning $R$ yields positive RBF weight $\phi(2, 3) > 0$ whereas
     the exact weight is $0$.
   - `Papers.arxiv_2403_03665.alg2_disconnected_exhausts_frontier_counterexample`: on `G = ⊥: SimpleGraph
     (Fin 2)` with vertices $(0, 0)$ and $(1, 0)$ and $R = 2$ ($\|\mathbf{x} - \mathbf{y}\| = 1 \le
     R$), proves that after step 1 the open frontier is empty (`A₁ = ∅`), target vertex `1` never
     enters $A_k \cup B_k$ for any $k$, every reachable vertex has $s_z = 0 \le R$, and exact
     `meshVertexGeodesicDist G pos 0 1 = ⊤`.
4. **Sharp amended definition and theorems** (`Papers/arxiv-2403.03665/Dijkstra.lean`):
   - `Papers.arxiv_2403_03665.truncatedDijkstra`: returns `⊤` ($+\infty > R$) whenever
     $R < \|\mathbf{x}' - \mathbf{y}'\|$, when the first stopping step extracts $s_{\mathbf{z}} > R$,
     or when no stopping step occurs on the reachable component; and
     `Papers.arxiv_2403_03665.truncatedDijkstra_eq_of_le`, `Papers.arxiv_2403_03665.truncatedDijkstra_le_iff`,
     `Papers.arxiv_2403_03665.truncatedThresholdedDist_eq_thresholdedDist`,
     `Papers.arxiv_2403_03665.rbfInterpMatrix_truncatedGeodesicDistToSrc`,
     `Papers.arxiv_2403_03665.rbfEvalMatrix_truncatedGeodesicDistToSrc`, and
     `Papers.arxiv_2403_03665.rescaledRBFInterpolant_truncatedGeodesicDistToSrc` prove exact agreement with
     `meshVertexGeodesicDist` across all `RL-RBF-G` matrices and interpolants.

---

### Formalization Note on the Singular Vertical Axis in Eq. (15)

In Section 4.1, Eq. (15) (`paper-rbf-geodesic.tex`, line 388),
$f(x, y, z) = \mathrm{arctan}_2(z, -x)$ is explicitly marked `undefined` on the vertical axis
$x = z = 0$. In `Papers.arxiv_2403_03665.atan2Benchmark` (`Papers/arxiv-2403.03665/Benchmarks.lean`), this
singular locus is totalized to `0` in Lean, while `Papers.arxiv_2403_03665.ne_zero_xz_of_mem_slitToroidDomain`
proves that every point of `slitToroidDomain rMajor halfSide slitHalfWidth` satisfies
$x \neq 0 \vee z \neq 0$ whenever `halfSide ≤ rMajor`, and all analytic characterizations
(`atan2Benchmark_eq_complex_arg`, `atan2Benchmark_mem_Ioc`) explicitly guard against $x = z = 0$
via `p 0 ≠ 0 ∨ p 2 ≠ 0`.

## Source & Attribution

- **Title**: *Robust Radial Basis Function Interpolation Based on Geodesic Distance for the
  Numerical Coupling of Multiphysics Problems*
- **Authors**: Michele Bucelli, Francesco Regazzoni, Luca Dede', Alfio Quarteroni
- **Copyright**: Copyright © 2024 Michele Bucelli, Francesco Regazzoni, Luca Dede', and Alfio
  Quarteroni (retained by the authors under the source license; no separate copyright line is
  supplied in the staged preprint `.tex` source).
- **Source**: [https://arxiv.org/abs/2403.03665](https://arxiv.org/abs/2403.03665)
  (`arXiv:2403.03665`; staged LaTeX preprint in
  `paper-rbf-geodesic.tex`, with `preamble.tex` and `NOTICE`;
  `arXiv:2403.03665v1`, submitted `2024-03-06`; published in *SIAM Journal on Scientific Computing*, 2024,
  DOI: [https://doi.org/10.1137/24m1643888](https://doi.org/10.1137/24m1643888)).
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (full legal text:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The source preprint is licensed "as-is" and provided without
  warranties of any kind (see Section 5 of CC BY 4.0,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv-2403.03665.lean` and
  `Papers/arxiv-2403.03665/*.lean`, together with `Papers/arxiv-2403.03665/README.md` and
  `## Formalization Notes`, are an AI-generated Lean 4 formalization adapted from the
  source preprint (translating mathematical definitions, algorithms, and analytical properties into
  Lean 4, proving their mathematical properties, and documenting statement discrepancies with
  repaired formulations). No endorsement by or affiliation with the original authors or copyright
  holders is implied.

---

## Mathematical Scope & Verification

This directory provides a `sorry`-free Lean 4 formalization proved under **standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`; zero custom axioms, zero megatheorems, and zero open
conjectures) of the mathematical definitions, intergrid transfer operators, discrete geodesic and
curvature-thresholded metrics, distributed MPI and truncated-Dijkstra algorithms, idealized
slit-toroid benchmark geometry and analytical properties, whole-heart cardiac electromechanics
coupling operators, and amended statement discrepancies of `arXiv:2403.03665`.

**Scope boundary**: Empirical HPC experiments and library-level implementation benchmarks in the
paper are outside the scope of this formalization—specifically, the concrete tetrahedral and
hexahedral FEM mesh statistics (Table 1), empirical convergence plots and GALILEO100 strong
scalability wall-time timings (Sections 4.1.1–4.1.2, Figs. 3–4), concrete GMRES/ILU preconditioner
iteration counts and R-tree / binary-heap runtime data structures (Sections 3.2, 3.3, 3.5), and the
time-dependent finite-element discretization and PDE/ODE simulation of the coupled monodomain /
TTP06 / CRN / RDQ20-MF / elastodynamics / 0D-circulation system on the Zygote heart geometry
(Section 4.2, Figs. 5–9, Table 2, and PDE well-posedness in Appendix A). All mathematical
definitions, exact operator/matrix identities, algorithmic correctness theorems, analytical
slit-toroid properties, and Appendix A algebraic/tensor coupling operators are formalized on
canonical mathematical types.

### Mathematical Libraries Used

- **`Mathlib` & `TauCeti`**: Euclidean spaces `EuclideanSpace ℝ (Fin n)`, smooth regularity
  `ContDiff ℝ 2`, bounded-variation curve length `eVariationOn`, `Complex.arg` / `Real.arctan`,
  symmetric positive definite matrices `Matrix.PosDef` / `Matrix.PosSemidef`, orthogonal and
  special orthogonal groups `Matrix.orthogonalGroup` / `Matrix.specialOrthogonalGroup`, simple
  graphs `SimpleGraph V`, and symmetric doubled quivers `TauCeti.DoubledQuiver G`.
- **`PaperLib` reusable modules**:
  - `PaperLib.NumericalAnalysis.Approximation.Kernel`: `Wendland.wendlandPhi31`,
    `Wendland.contDiff_wendlandPhi31_abs`, and `Metric.separationRadius`.
  - `PaperLib.NumericalAnalysis.Approximation.RelativeLinfError`: discrete $\ell^\infty$ grid
    norm `NumericalAnalysis.lInfGridNorm` and relative $\ell^\infty$ error
    `NumericalAnalysis.relativeLInfError` bridged to Mathlib sup norms, `PiLp ⊤`, `l2GridNorm`,
    `rootMeanSquareError`, and `relativeL2Error` with sharp $\sqrt{|\iota|}$ constants.
  - `PaperLib.Optimization.Combinatorial.ShortestPath`: `Quiver.shortestPathDist`,
    `Quiver.bellmanFordDist`, and `Quiver.IsConservativeWeight`.
  - `PaperLib.Optimization.Combinatorial.Dijkstra`: induced vertex subquivers
    `Quiver.SubquiverVerts`, walk lifting and first-exit decomposition, tie-breaking-independent
    Dijkstra loop invariant `Quiver.IsDijkstraInvariant`, greedy extraction and relaxation
    iteration (`Quiver.dijkstraRun`, `Quiver.dijkstraDist`), early-stop optimality, monotone
    settlement order, and feasible potential extraction.
  - `PaperLib.Analysis.Matrix.ContinuumStrain`: `Matrix.deformationMatrix`,
    `Matrix.displacementMatrix`, and `Matrix.rightCauchyGreen`.

---

## Section-to-Module Mapping (`Papers/arxiv-2403.03665/`)

| Module | Source Sections | Scope & Key Results |
|:--- |:--- |:--- |
| `RBF.lean` | Sec. 2.1, Eq. (9), Sec. 4.1.1 Eq. (16) | `wendlandRBF` bridged to `20 * Wendland.wendlandPhi31`, $C^2(\mathbb{R})$ smoothness, Note 1 witnesses, `extWendlandRBF` on `WithTop ℝ`, `rbfInterpolant`, `rbfInterpMatrix`, `rbfEvalMatrix`, `rescaledRBFInterpolant`, `vecRescaledRBFInterpolant`, exact nodal interpolation, constant reproduction, convex-hull enclosure, `Metric.separationRadius` nonsingularity, overlapping $2 \times 2$ overshoot witness, `mthNearestDist`, `localizedSupportRadius`, and `intergridRelLInfError`. |
| `GeodesicDistance.lean` | Sec. 2.2 (Defs. 1–4, Eqs. (8)–(9), Fig. 1(c)), Sec. 3.3 Eqs. (10)–(12), Sec. 4.2.2 Eq. (17) | `domainGeodesicDist` via `eVariationOn` (convex equality to `edist`, separated `⊤`), `meshVertexGeodesicDist` on `TauCeti.DoubledQuiver`, `closestMeshVertex`, `discreteGeodesicDist` & positivity failure witness, Note 2 counterexample & `thresholdedDistCore_trichotomy` repair, strict definiteness `thresholdedDist_eq_zero_iff`, `noCurvatureThresholdedDist`, and V-fold `fossaOvalis_highCurvature_separation`. |
| `Dijkstra.lean` | Sec. 3.4, Alg. 2 | `meshDijkstraDist_eq_meshVertexGeodesicDist`, Formalization notes 4a & 4b counterexamples, repaired early-stopping `truncatedDijkstra` with zero-loss `rbfInterpMatrix` / `rbfEvalMatrix` / `rescaledRBFInterpolant` identities, settled-set cache reuse `cachedDijkstraQuery_eq_meshVertexGeodesicDist`, distributed $r_{\max}$-submesh sufficiency (`localRMaxSubmesh`, `rbfInterpMatrix_localRMaxSubmesh`, `rbfEvalMatrix_localRMaxSubmesh`), and $r_j > r_{\max}$ sharpness. |
| `Benchmarks.lean` | Sec. 4.1 Eq. (15), Sec. 4.2, App. A Eqs. (A.1)–(A.10) | Open `slitToroidDomain`, `atan2Benchmark` bridged to `Complex.arg`, continuity on slit complement and sharp $2\pi$ jump across opposite slit faces, `jacobianDet` bridged to `Matrix.deformationMatrix`, `myocardialUnion`, `piecewiseMyocardialField`, `sarcomereLength` ($O(3)$ invariance), `CardiacChamber` / `IsVolumeCoupled`, `myocardialConductivity` & Lagrangian MEF `pullbackConductivity` (reference-frame reduction, `Matrix.PosDef` ellipticity, $SO(3)$ frame-indifference), and `normalProjector` / `epicardialRobinTraction`. |
| `ParallelAssembly.lean` | Secs. 3.1–3.3 (Alg. 1, Eqs. (10)–(14)), Sec. 4.1 synthesis | `AxisAlignedBox`, recursive half-splitting `refineCoarseBoxes`, exterior Euclidean/geodesic box exclusion, Formalization notes 3a & 3b counterexamples, `cappedSupportRadius`, `HasHaloContainment` (`hasHaloContainment_of_inflate`), MPI exchange `mpiRecvSrc` / `mpiRecvDst`, exact parallel assembly `parallelInterpMatrix_eq_rbfInterpMatrix` & `parallelEvalMatrix_eq_rbfEvalMatrix`, rank-local `mthNearestDist_mpiRecvSrc_eq_univ`, small-$h$ coincidence `rlrbfg_eq_rlrbf_of_small_support`, and end-to-end slit-toroid theorem `slitToroid_atan2_rlrbfg_exact_vs_rlrbf_oscillation`. |
| `../arxiv-2403.03665.lean` | Umbrella | Top-level module re-exporting all five paper modules. |

---

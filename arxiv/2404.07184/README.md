# Homology of Moment Frames (`arXiv:2404.07184v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Homology of Moment Frames** by Zoe Cooperband, Allan McRobie, Cameron
Millar, and Bernd Schulze (`arXiv:2404.07184v1`).

## Formalization Notes

1. **Section 2, Example 2 (`main2.tex`, line 119, `arXiv:2404.07184v1`) — Coordinate order in the 2D edge direction vector**:
   - **Note**: In Example 2, for an edge $u, v \lhd e$ in a 2D bar-joint framework $(G, p)$, the axial force stalk maps $\mathcal{F}_{e \rhd v}$ and $\mathcal{F}_{e \rhd u}$ are written as the $2 \times 1$ matrix
     $$\ell_e = (p_{uy} - p_{vy},\; p_{ux} - p_{vx})^\top,$$
     with range denoted by $\mathbf{e} \subset \mathbb{R}^2$. In Section 4 (`main2.tex`, line 244), the cosheaf inclusion $\phi : \mathcal{F} \to \mathcal{M}$ uses $(p_u - p_v) \in \mathbf{e}$ so that $F_e \wedge \frac{p_u - p_v}{2} = 0$ and $\mathcal{M}_{e \rhd v} \circ \phi_e = \phi_v \circ \mathcal{F}_{e \rhd v}$. With the coordinates swapped as $(p_{uy} - p_{vy}, p_{ux} - p_{vx})^\top$, $\ell_e$ is instead orthogonal to $p_u - p_v$ on axis-aligned bars, so $\mathcal{M}_{e \rhd v} \circ \phi_e \neq \phi_v \circ \mathcal{F}_{e \rhd v}$.
   - **Counterexample (`Papers/arxiv_2404_07184/Errata.lean`)**: `Papers.arxiv_2404_07184.swappedAxialVector2_not_cosheaf_comm` constructs a horizontal bar in $\mathbb{R}^2$ ($p_0 = (1, 0)$, $p_1 = (-1, 0)$) and proves that `swappedAxialVector2 F 0 1 = (0, 2)ᵀ` acquires a nonzero moment component $2 (e_1 \wedge e_0)$ under `momentCosheaf.extendMap`, violating the cosheaf map condition.
   - **Formalization**: Using the unswapped edge direction vector $p_u - p_v = (p_{ux} - p_{vx}, p_{uy} - p_{vy})^\top$ (`Papers.arxiv_2404_07184.edgeDirection` in `Papers/arxiv_2404_07184/Defs.lean`), `Papers.arxiv_2404_07184.unswappedAxialVector2_cosheaf_comm` proves that $\phi : \mathcal{F} \to \mathcal{M}$ commutes with all incidence extension maps across every bar-joint framework.

## Source & Attribution

- **Title**: Homology of Moment Frames
- **Authors**: Zoe Cooperband, Allan McRobie, Cameron Millar, Bernd Schulze
- **Copyright**: Copyright © 2024 Zoe Cooperband, Allan McRobie, Cameron Millar, and Bernd Schulze
  (retained by the authors under CC BY 4.0)
- **Source**: [https://arxiv.org/abs/2404.07184](https://arxiv.org/abs/2404.07184) (`arXiv:2404.07184v1`,
  compiled from `main2.tex`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The source paper and this adapted formalization are provided as-is
  and without warranties of any kind, as set out in Section 5 of the CC BY 4.0 license
  ([https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2404_07184/`,
  together with `README.md`, are an AI-generated formalization adapted from the source preprint.
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical Scope**: Every formalizable definition, theorem, proposition, and worked example
  in Sections 2–5 of `main2.tex` (`arXiv:2404.07184v1`) is
  formalized in arbitrary ambient dimension `n` as well as specialized to `ℝ^2` and `ℝ^3`,
  including:
  - general cellular cosheaves on graphs, constant cosheaf homology, Euler characteristic
    identities, and the six-term homology long exact sequence;
  - the Maxwell--Calladine counting rule `dim H_0(F) - dim H_1(F) = n|V| - |E|`, the axial force
    cosheaf `F`, the moment cosheaf `M` over `⋀^2 ℝ^n × ℝ^n` and its canonical isomorphism with
    the constant cosheaf, the quotient anchored cosheaf `N = M / φ(F)`, and the short exact
    sequence `0 → F → M → N → 0`;
  - vanishing of `H_0(N)` under moment-spanning non-degeneracy, the reduced four-term exact
    sequence `0 → H_1(F) → H_1(M) → H_1(N) → M(F) → 0`, orthogonal splitting of `H_1(N)`,
    recovery of all pin-jointed mechanisms as nodal shear resultants of anchored-frame
    self-stresses, and the anchored stress counting formulas `dim H_1(N) = 2|E| - |V|` in `ℝ^2`
    and `dim H_1(N) = 5|E| - 3|V|` in `ℝ^3`;
  - complete homology dimension verifications for the horizontal beam boundary matrix, the 2D unit
    square box frame (with its parallelogram shear mechanism), and both the concurrent and
    perturbed 6-vertex, 9-edge Desargues configurations.

## Module Map

| Source section | Lean module | Main declarations |
|:--- |:--- |:--- |
| Section 2 (`Cosheaves and Truss Statics`) | `PaperLib.AlgebraicTopology.Cellular.Cosheaf.Basic` | `PaperLib.SimpleGraph.CellularCosheaf`, `boundary`, `H1`, `H0`, `PaperLib.SimpleGraph.constantCosheaf` |
| Section 5 (`Cosheaf homology LES`) | `PaperLib.AlgebraicTopology.Cellular.Cosheaf.ExactSequence` | `PaperLib.SimpleGraph.CellularCosheaf.IsShortExact`, `connectingHom`, `range_h0Map_eq_ker`, `h0Map_surjective`, `alternating_finrank_eq_zero` |
| Section 2–3 (`Exterior bivectors and frameworks`) | `Papers.arxiv_2404_07184.Defs` | `Bivector`, `wedge2`, `BarJointFramework`, `edgeDirection`, `edgeLineSubmodule` |
| Section 2–4 (`F, M, N, and 0 → F → M → N → 0`) | `Papers.arxiv_2404_07184.Cosheaves` | `forceCosheaf`, `ForceCouple`, `momentCosheaf`, `momentCosheafIsoConstant`, `anchoredCosheaf`, `forceMomentAnchoredShortExact` |
| Section 2, 3 & 5 (`Maxwell--Calladine, Theorem 9, Theorem 11`) | `Papers.arxiv_2404_07184.Homology` | `maxwell_calladine_count`, `finrank_momentH0_eq`, `finrank_momentH1_two_eq`, `subsingleton_anchoredH0_two_of_connected`, `forceMomentAnchored_sixTerm_exact`, `surjective_forceToMoment_h0Map_of_subsingleton`, `mechanisms_from_anchored_frame`, `orthogonal_range_h1Map_eq_range_adjoint`, `anchoredH1OrthogonalSplittingAdjoint`, `alternating_finrank_reduced_exact_sequence`, `anchor_frame_stress_count_two`, `anchor_frame_stress_count_three` |
| Section 3 & 5 (`Examples 4, 10; Figure 3`) | `Papers.arxiv_2404_07184.Examples` | `horizontalEdge_momentBoundary_endpoints`, `box_homology_dimensions`, `boxMomentH1_injective_to_anchored`, `box_shear_mechanism_from_anchored` |
| Section 5.1 (`Example 12; Figure 4`) | `Papers.arxiv_2404_07184.Desargues` | `desargues_concurrent_homology_dimensions`, `desargues_perturbed_homology_dimensions` |
| Section 2 (`Example 2 coordinate order`) | `Papers.arxiv_2404_07184.Errata` | `swappedAxialVector2_not_cosheaf_comm`, `unswappedAxialVector2_cosheaf_comm` |

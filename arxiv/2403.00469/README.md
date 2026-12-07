# Formalization of *On an estimate on Götzky's domain* (`arXiv:2403.00469`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

None. All compiled mathematical statements, intermediate propositions, numerical subinterval decompositions, equality characterizations, and finiteness claims in Dávid Tóth, *On an estimate on Götzky's domain* (`arXiv:2403.00469`), hold verbatim as stated and are formalized directly without modification.

## Source & Attribution

- **Title**: *On an estimate on Götzky's domain*
- **Author(s)**: Dávid Tóth
- **Copyright**: Copyright © 2024 Dávid Tóth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.00469 (`arXiv:2403.00469v2`); arXiv math.NT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This repository contains a complete, `sorry`-free Lean 4 formalization of all definitions, lemmas, propositions, and the main theorem of Dávid Tóth's paper *On an estimate on Götzky's domain* (`arXiv:2403.00469`). Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including the explicit rational subinterval decompositions and the characterization and finiteness of the equality locus in $\mathcal{F}_5$.

## Section-to-Module Map

- **`Papers/arxiv_2403_00469.lean`**: Top-level entry module re-exporting the entire formalization inside `namespace Papers.arxiv_2403_00469`.
- **`Papers/arxiv_2403_00469/HilbertModularDomain.lean`** (Section 1):
  - General Hilbert modular groups $\Gamma_K \le \mathrm{PSL}(2, \mathbb{R})^n$, coordinatewise Möbius action on $\mathbb{H}^n$, totally elliptic elements (`IsTotallyElliptic`), height `pointHeight`, imaginary-part ratio `imRatio`, and norm-squared product `prodNormSq`.
  - Real quadratic fields `QuadField d := QuadraticAlgebra ℚ (d : ℚ) 0`, real embeddings `quadEmb₁` and `quadEmb₂`, integral basis generator `alphaInt`, discriminant `discr_quadField`, and fundamental unit `fundUnitInt` / `fundUnitReal` generating $(\mathcal{O}_{\mathbb{Q}(\sqrt{d})})^\times / \{\pm 1\}$ for squarefree $d > 1$, with explicit evaluations for $d = 5$ ($\varphi$) and $d = 2$ ($1 + \sqrt{2}$).
  - Generator matrices `matS1`, `matSAlpha`, `matT`, `matU`, translation subgroup `translationSubgroup`, regions `gotzkyU`, `domainT`, `horocycleSlice`, `gotzkySSlice`, `gotzkyS`, and Götzky's domain `gotzkyF`, together with orbit-minimality and fundamental-domain theorems.
- **`Papers/arxiv_2403_00469/EndpointEstimates.lean`** (Sections 2.2, 2.4, and 2.7):
  - Two-variable norm-squared function $f_{y_1,y_2}(x_1,x_2)$ (`normSqFunc`), boundary restrictions `edgeFuncG` and `edgeFuncH`, centered form `shiftedG`, vertex values `vertexG₁`, `vertexG₂`, and difference `vertexDelta`.
  - Auxiliary criterion $H_a(c)$ (`auxH`), quadratic lower-bound criterion $R(\lambda, \mu) \ge 0$ (`quadBoundR_reduction`), and parallelogram-to-vertex maximization (`parallelogram_max_le_vertices`, `edgeFuncG_max_at_endpoint`, `edgeFuncH_max_at_endpoint`).
  - Complete polynomial-calculus proofs of all eight endpoint propositions and the height bounds on $[1.48, \varphi]$ (`endpoint_right_bound`) and $[\varphi^{-1}, 0.68]$ (`endpoint_left_bound`).
- **`Papers/arxiv_2403_00469/MiddleIntervals.lean`** (Section 2.5):
  - Lower-bound function $\tilde{H}_a(c)$ (`auxHTilde`), $c$-derivatives `vertexG₁Deriv` and `vertexG₂Deriv` and their monotonicity, strict antitonicity of $\Delta_{a,b,c}$, and comparison function $D(a,c)$ (`middleD`).
  - Verified decomposition of $[0.68, 1.48]$ into 20 explicit rational subintervals (`middleRightIntervals` and `middleLeftIntervals`) and proof of the strict height bound $\sqrt{5}/4 < y_1 y_2$ (`middle_interval_bound`).
- **`Papers/arxiv_2403_00469/ParallelogramAndReduction.lean`** (Sections 2.1 and 2.3):
  - Fundamental parallelograms $P_{a,d}^{s_1,s_2}$ (`gotzkyParallelogram`), lattice shifting by $\mathcal{O}_{\mathbb{Q}(\sqrt{d})}$, scaling maps $T_n$ (`scaleMapT`), and reduction of $c = y_2 / y_1$ to $[\varepsilon_d^{-1}, \varepsilon_d]$ (`reduction_to_fundamental_ratio_strip`).
  - Preliminary height bounds of Götzky ($d = 5$) and Gundlach ($d = 2$) (`gotzky_lemma_five`, `gotzky_lemma_two`, `gotzky_lemma`).
- **`Papers/arxiv_2403_00469/EqualityAndMainTheorem.lean`** (Sections 2.1 and 2.6):
  - Sharp lower bound $y_1 y_2 \ge \sqrt{5}/4$ on $\mathcal{S}_5 \cap \mathcal{T}$ (`gotzkyS5_inter_domainT_height_ge`) and on $\mathcal{F}_5$ (`gotzkyF5_height_ge`).
  - Explicit equality points `eqPointRight` and `eqPointLeft` and matrices `eqMatRight` and `eqMatLeft` of trace $\varepsilon_5^{\pm 1}$, characterization of equality in $\mathcal{F}_5$ (`gotzkyF5_height_eq_iff`), finiteness of the equality locus (`finite_gotzkyF5_height_eq`), and combined main theorem (`main_result`).

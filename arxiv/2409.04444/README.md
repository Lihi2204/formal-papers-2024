# A Note on the Carathéodory Number of the Joint Numerical Range (`arXiv:2409.04444`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 (`v4.36.0`, `module` system) formalization of Beatrice Maier and Tim Netzer, *"A Note on the Carathéodory Number of the Joint Numerical Range"*, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — no custom axioms, no megatheorems, and no open-conjecture hypotheses.

## Source & Attribution

- **Title:** A Note on the Carathéodory Number of the Joint Numerical Range
- **Authors:** Beatrice Maier and Tim Netzer (Department of Mathematics, University of Innsbruck, Austria)
- **Copyright:** Copyright © 2024 Beatrice Maier and Tim Netzer (retained by the authors under CC BY 4.0)
- **Source:** [arXiv:2409.04444v1](https://arxiv.org/abs/2409.04444v1) (`arXiv:2409.04444`, source file `Joint_Numerical_Range.tex`, dated `2024-08-19`)
- **Source Paper License:** Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) ([legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Formalization Authors & License:** Google DeepMind, licensed under Apache-2.0
- **Disclaimer of Warranties:** The source work and this formalization are provided as-is without warranties of any kind (see Section 5 of [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice:** The Lean 4 modules (`Papers/arxiv_2409_04444.lean`, `Papers/arxiv_2409_04444/*.lean`) and this accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint, translating its definitions, propositions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice:** No endorsement by, or affiliation with, the original authors or copyright holders is implied.

## Mathematical Overview & Scope

For any complex Hilbert space $H$ (of arbitrary finite or infinite dimension) and bounded self-adjoint linear operators $T_1, \dots, T_d \in \mathcal{B}(H)_{\mathrm{sa}}$, the real Hermitian joint numerical range is
$$\mathcal{W}(T_1, \dots, T_d) = \left\{ (\langle T_1 h, h \rangle, \dots, \langle T_d h, h \rangle) \in \mathbb{R}^d \;\middle|\; h \in H,\ \|h\| = 1 \right\}.$$
Using general Fenchel–Bunt theory (`Convex.caratheodoryNumber`, `Convex.caratheodoryNumber_le_finrank_direction_of_isPreconnected`) together with Hausdorff's and Lyubich–Markus's connectedness theorems for isotropic unit spheres on arbitrary-dimensional complex Hilbert spaces (`ContinuousLinearMap.joinedIn_unitSphere_inner_eq_zero_of_isSelfAdjoint` and `ContinuousLinearMap.joinedIn_unitSphere_inner_eq_zero_of_rank_ge_three`), the formalization establishes every claim in `Joint_Numerical_Range.tex`:

1. **Affine section path-connectedness (Proposition 2.1)**:
   - Every hyperplane section $\mathcal{W}(T_1, \dots, T_d) \cap P$ (`Module.finrank ℝ P.direction + 1 = d`, `P` nonempty) has `JoinedIn` and `IsPreconnected`, and is `IsPathConnected` whenever nonempty (`Papers.arxiv_2409_04444.joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_one`, `Papers.arxiv_2409_04444.isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_one`, `Papers.arxiv_2409_04444.isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_one`).
   - Every codimension-$2$ affine section $\mathcal{W}(T_1, \dots, T_d) \cap P$ (`Module.finrank ℝ P.direction + 2 = d`, `P` nonempty) likewise satisfies `JoinedIn`, `IsPreconnected`, and nonempty `IsPathConnected` whenever `3 ≤ Module.rank ℂ H` (`Papers.arxiv_2409_04444.joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_two`, `Papers.arxiv_2409_04444.isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_two`, `Papers.arxiv_2409_04444.isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_two`), using cardinal rank `Module.rank ℂ H` so infinite-dimensional Hilbert spaces are fully covered.
2. **Carathéodory number bounds (Theorem 2.2)**:
   - Baseline Fenchel–Bunt bound $\mathfrak{c}(\mathcal{W}(T_1, \dots, T_d)) \le d$ for $d \ge 1$ (`Papers.arxiv_2409_04444.caratheodoryNumber_hermitianJointNumericalRange_le_dim`).
   - Main bound $\mathfrak{c}(\mathcal{W}(T_1, \dots, T_d)) \le d - 1$ for $d \ge 2$ (`Papers.arxiv_2409_04444.caratheodoryNumber_hermitianJointNumericalRange_le`).
   - Improved bound $\mathfrak{c}(\mathcal{W}(T_1, \dots, T_d)) \le d - 2$ for $d \ge 3$ and $\dim_{\mathbb{C}} H \ge 3$ (`Papers.arxiv_2409_04444.caratheodoryNumber_hermitianJointNumericalRange_le_sub_two`).
3. **Classical convexity corollaries and witnesses**:
   - Toeplitz–Hausdorff convexity for $d \le 2$ (`Papers.arxiv_2409_04444.convex_hermitianJointNumericalRange_of_le_two`) and Au-Yeung–Poon convexity for $d = 3$, $\dim_{\mathbb{C}} H \ge 3$ (`Papers.arxiv_2409_04444.convex_hermitianJointNumericalRange_fin_three`).
   - Joint infinite-dimensional witness on $\ell^2(\mathbb{N}, \mathbb{C})$ (`Papers.arxiv_2409_04444.infiniteDim_hermitianJointNumericalRange_witness`) and rank-$2$ Pauli sphere sharpness witnesses (`Papers.arxiv_2409_04444.exists_not_isPathConnected_hermitianJointNumericalRange_inter_fin_two`, `Papers.arxiv_2409_04444.caratheodoryNumber_pauliFinTwoOperators`).

## Section-to-Module Mapping

| Source section / statement | Lean module | Main declarations (in `Papers.arxiv_2409_04444`) |
|:--- |:--- |:--- |
| Section 2, Proposition 2.1 | `Papers/arxiv_2409_04444/PathConnectedSection.lean` | `joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_one`, `isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_one`, `isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_one`, `joinedIn_hermitianJointNumericalRange_inter_of_finrank_add_two`, `isPathConnected_hermitianJointNumericalRange_inter_of_finrank_add_two`, `isPreconnected_hermitianJointNumericalRange_inter_of_finrank_add_two`, `exists_not_isPathConnected_hermitianJointNumericalRange_inter_fin_two` |
| Section 1 & Section 2, Theorem 2.2 | `Papers/arxiv_2409_04444/CaratheodoryBound.lean` | `caratheodoryNumber_hermitianJointNumericalRange_le_dim`, `caratheodoryNumber_hermitianJointNumericalRange_le`, `caratheodoryNumber_hermitianJointNumericalRange_le_sub_two`, `convex_hermitianJointNumericalRange_of_le_two`, `convex_hermitianJointNumericalRange_fin_three`, `infiniteDim_hermitianJointNumericalRange_witness`, `caratheodoryNumber_pauliFinTwoOperators` |
| Public re-export umbrella | `Papers/arxiv_2409_04444.lean` | Exports `PathConnectedSection` and `CaratheodoryBound` |

## Verification

- `lake build`
- `lake exe runLinter --no-build`
- `lake exe axioms --module Papers.arxiv_2409_04444`

# Learning to Control the Smoothness of Graph Convolutional Network Features (`arXiv:2410.14604v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of the theoretical results in Shih-Hsin Wang, Justin Baker, Cory Hauck, and Bao Wang, *Learning to Control the Smoothness of Graph Convolutional Network Features* (`arXiv:2410.14604v1`, compiled source `main.tex`).

All sound mathematical definitions, constructions, lemmas, propositions, and proofs in Sections 1–5 and Appendices A–C are formalized in `Papers/arxiv_2410_14604/` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. **Three compiled claims in `arXiv:2410.14604v1` are mathematically false as stated** under the paper's standing assumptions—the unconditional `<` and `=` controllability assertions of `cor:smoothness effective control` (`main.tex:783–787`), the `[0, 1)` smoothness range assertion for ELU and SELU (`main.tex:769–772`), and the general continuous activation remark (`main.tex:2041–2049`). Each is formally refuted on a concrete connected finite-graph counterexample (`K_2` or `path3`) and replaced with sharp necessary-and-sufficient or sharp-bound theorems in `Papers.arxiv_2410_14604.SmoothnessErrata` (detailed below and in [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Learning to Control the Smoothness of Graph Convolutional Network Features*
- **Author(s)**: Shih-Hsin Wang, Justin Baker, Cory Hauck, Bao Wang
- **Copyright**: Copyright © 2024 Shih-Hsin Wang, Justin Baker, Cory Hauck, Bao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14604 (`arXiv:2410.14604v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The following three compiled statements from `arXiv:2410.14604v1` (`main.tex`) are false as written under the paper's standing assumptions; each is formalized with a concrete finite-graph counterexample (`K_2` or `path3`) and replaced with sharp repaired theorems under standard Lean axioms in [`SmoothnessErrata.lean`](Papers/arxiv_2410_14604/SmoothnessErrata.lean) (see [Formalization Notes](#formalization-notes)). No downstream theorems in the paper depend on these discrepancies:

1. **Unconditional `< s(z)` and `= s(z)` claims in `cor:smoothness effective control` (`main.tex:783–787`, proof `main.tex:2053–2059`)**:
   - Disproved for ReLU by `Papers.arxiv_2410_14604.disproof_cor_effective_control_relu` and for Leaky ReLU (`0 < a < 1`) by `Papers.arxiv_2410_14604.disproof_cor_effective_control_leakyRelu` on `K_2` (`⊤ : SimpleGraph (Fin 2)`) with `z = (1, -1)` (`s(z) = 0`), where `1 / √2 ≤ s(ReLU(z(α)))` and `0 ≤ s(σ_a(z(α)))` for all `α ∈ ℝ`.
   - Sharp unconditional contraction and exact IFF repairs proved in `Papers.arxiv_2410_14604.cor_effective_control_part1`, `Papers.arxiv_2410_14604.cor_effective_control_relu_iff`, and `Papers.arxiv_2410_14604.cor_effective_control_leakyRelu_iff`.
2. **Exact `[0, 1)` smoothness range claimed for ELU and SELU (`main.tex:769–772`, footnotes 2–3)**:
   - Disproved by `Papers.arxiv_2410_14604.disproof_elu_range_eq_Ico` and `Papers.arxiv_2410_14604.disproof_selu_range_eq_Ico` on the 3-vertex path `Papers.arxiv_2410_14604.path3` (`0 ~ 1 ~ 2`, non-regular augmented degrees `(2, 3, 2)`) with `z_v = log (1 - e_v / 2)` at `α = 0`, `a = 1` (and `c = 2`), where `actVec = (-1/2) • e` attains normalized smoothness `1 ∉ [0, 1)`.
   - Sharp general containment `[0, 1) ⊆ range ⊆ [0, 1]` and regular-graph equality `[0, 1)` proved in `Papers.arxiv_2410_14604.elu_smoothness_control_sharp`, `Papers.arxiv_2410_14604.selu_smoothness_control_sharp`, `Papers.arxiv_2410_14604.elu_smoothness_control_eq_Ico_of_regular`, and `Papers.arxiv_2410_14604.selu_smoothness_control_eq_Ico_of_regular`.
3. **General Continuous Activation Remark (`main.tex:2041–2049`, Conditions 1–2)**:
   - Disproved by `Papers.arxiv_2410_14604.disproof_remark_general_activation` and `Papers.arxiv_2410_14604.not_remark_general_activation` using the continuous odd deadzone activation `Papers.arxiv_2410_14604.deadzoneAct` on `K_2` with `z = (1/2, -1/2)`, where `actVec deadzoneAct (shiftedVec K_2 z 0) = 0` (`s = 1`) and `1 / √2 ≤ s(actVec deadzoneAct (shiftedVec K_2 z α))` for all `α ∈ ℝ`.
   - Sharp repair assuming `∀ x, f x = 0 → x = 0` proved in `Papers.arxiv_2410_14604.remark_general_activation_repair`.

Standing-hypothesis non-vacuity is verified by `Papers.arxiv_2410_14604.standing_hypotheses_nonempty` (`K_2`, `z = (1, -1)`, `a = 1 / 2`).

This document records three mathematical discrepancies identified while formalizing the compiled source `main.tex` (`arXiv:2410.14604v1`, Section 4 and Appendix C), together with the verified Lean counterexamples and sharp repaired theorems in [`SmoothnessErrata.lean`](Papers/arxiv_2410_14604/SmoothnessErrata.lean) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Unconditional `< s(z)` and `= s(z)` Claims in `cor:smoothness effective control`

- **Source location**: `main.tex:783–787`, proof at `main.tex:2053–2059`.
- **Compiled claim**: Assuming only $\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}$ on a connected graph, Corollary `cor:smoothness effective control` asserts that for $\mathbf{h}(\alpha) = \sigma(\mathbf{z}(\alpha))$ (ReLU) or $\sigma_a(\mathbf{z}(\alpha))$ (Leaky ReLU, $0 < a < 1$), $s(\mathbf{h}(\alpha))$ can be strictly smaller than, equal to, and strictly larger than $s(\mathbf{z})$ for suitable choices of $\alpha \in \mathbb{R}$.
- **Discrepancy**: Because $s(\mathbf{z})$ can already equal $0$ while $\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}$, strict decrease $s(\mathbf{h}(\alpha)) < s(\mathbf{z})$ is impossible whenever $s(\mathbf{z}) = 0$ (for both ReLU and Leaky ReLU). Moreover, for ReLU, Proposition `prop:smoothness-control-relu` shows that the minimum achievable value is $\mathrm{reluMinSmoothness}(G, \mathbf{z}) > 0$, so neither $s(\mathbf{h}(\alpha)) < s(\mathbf{z})$ nor $s(\mathbf{h}(\alpha)) = s(\mathbf{z})$ can hold whenever $s(\mathbf{z}) < \mathrm{reluMinSmoothness}(G, \mathbf{z})$. (The appendix proof at `main.tex:2053–2059` only proves $\|\mathbf{h}(\alpha)\|_{\mathcal{M}^\perp} \le \|\mathbf{z}\|_{\mathcal{M}^\perp}$ and $s(\mathbf{z}) \in [0, 1)$.)
- **Counterexample (`K_2`)**: Take $G = K_2$ (`⊤ : SimpleGraph (Fin 2)`, connected) and $\mathbf{z} = (1, -1)$. Then $\mathbf{e} = (1/\sqrt{2}, 1/\sqrt{2})$, $\mathbf{z}_{\mathcal{M}^\perp} = \mathbf{z} \neq \mathbf{0}$, and $s(\mathbf{z}) = 0$, whereas:
  - for ReLU, $\mathrm{reluMinSmoothness}(K_2, \mathbf{z}) = 1/\sqrt{2} \le s(\sigma(\mathbf{z}(\alpha)))$ for all $\alpha \in \mathbb{R}$, refuting both `< s(z)` and `= s(z)` (`disproof_cor_effective_control_relu`);
  - for Leaky ReLU ($0 < a < 1$), $0 \le s(\sigma_a(\mathbf{z}(\alpha)))$ for all $\alpha \in \mathbb{R}$, refuting `< s(z)` (`disproof_cor_effective_control_leakyRelu`).
- **Sharp repairs**:
  - `cor_effective_control_part1`: unconditional contraction $\|\mathbf{h}(\alpha)_{\mathcal{M}^\perp}\| \le \|\mathbf{z}_{\mathcal{M}^\perp}\|$ for both ReLU and Leaky ReLU ($0 \le a \le 1$).
  - `cor_effective_control_relu_iff`: exact equivalences for ReLU: $(\exists \alpha,\, s(\mathbf{h}(\alpha)) < s(\mathbf{z})) \iff \mathrm{reluMinSmoothness}(G, \mathbf{z}) < s(\mathbf{z})$, $(\exists \alpha,\, s(\mathbf{h}(\alpha)) = s(\mathbf{z})) \iff \mathrm{reluMinSmoothness}(G, \mathbf{z}) \le s(\mathbf{z})$, and $(\exists \alpha,\, s(\mathbf{z}) < s(\mathbf{h}(\alpha)))$ unconditionally.
  - `cor_effective_control_leakyRelu_iff`: exact equivalence for Leaky ReLU ($0 < a < 1$): $(\exists \alpha,\, s(\mathbf{h}(\alpha)) < s(\mathbf{z})) \iff 0 < s(\mathbf{z})$, while $= s(\mathbf{z})$ and $> s(\mathbf{z})$ hold unconditionally.

---

### 2. Exact `[0, 1)` Smoothness Range Claimed for ELU and SELU

- **Source location**: `main.tex:769–772` and footnotes 2–3.
- **Compiled claim**: The remark following `prop:smoothness-control-leaky-relu` states that the same conclusion—namely $\min_\alpha s(\mathbf{h}(\alpha)) = 0$, $\sup_\alpha s(\mathbf{h}(\alpha)) = 1$, and exact range $[0, 1)$—also holds for $\mathrm{ELU}_a(x) = \max(x, 0) + \min(0, a(e^x - 1))$ ($a > 0$) and $\mathrm{SELU}_{a,c}(x) = c\,\mathrm{ELU}_a(x)$ ($a, c > 0$).
- **Discrepancy**: On a non-regular connected graph (where the normalized Perron eigenvector $\mathbf{e}$ is non-constant), nonlinear injective activations like ELU and SELU can map a non-constant shifted signal $\mathbf{z}(\alpha) = \mathbf{z} - \alpha \mathbf{e}$ into $\mathcal{M} = \mathrm{span}\{\mathbf{e}\}$, attaining normalized smoothness $1 \notin [0, 1)$.
- **Counterexample (`P_3`)**: Let `path3` be the 3-vertex path $0 \sim 1 \sim 2$, with augmented degrees $(2, 3, 2)$ and normalized eigenvector $e_v = \sqrt{d_v / 7} \in (0, 1)$. Setting $z_v = \log(1 - e_v / 2) < 0$, strict convexity of $\exp$ implies $\mathbf{z} \notin \mathrm{span}\{\mathbf{e}\}$, so $\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}$. Yet at $\alpha = 0$ and $a = 1$ (and $c = 2$ for SELU), $\mathrm{ELU}_1(\mathbf{z}(0)) = -\frac{1}{2}\mathbf{e} \in \mathcal{M} \setminus \{\mathbf{0}\}$, giving $s(\mathbf{h}(0)) = 1 \notin [0, 1)$ (`disproof_elu_range_eq_Ico`, `disproof_selu_range_eq_Ico`).
- **Sharp repairs**:
  - `elu_smoothness_control_sharp` and `selu_smoothness_control_sharp`: for any connected graph and $\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}$, $s(\mathbf{h}(\alpha))$ attains minimum $0$, satisfies $\sup_\alpha s(\mathbf{h}(\alpha)) = 1$, and obeys $[0, 1) \subseteq \mathrm{range} \subseteq [0, 1]$.
  - `elu_smoothness_control_eq_Ico_of_regular` and `selu_smoothness_control_eq_Ico_of_regular`: if the connected graph is regular ($\forall u, v,\, \tilde{d}_u = \tilde{d}_v$), injectivity prevents $\mathbf{h}(\alpha) \in \mathcal{M}$, restoring exact equality $\mathrm{range} = [0, 1)$.

---

### 3. General Continuous Activation Remark (`main.tex:2041–2049`)

- **Source location**: `main.tex:2041–2049` (Appendix C, Remark after the proof of `prop:smoothness-control-leaky-relu`).
- **Compiled claim**: Asserts that $\min_\alpha s(f(\mathbf{z}(\alpha))) = 0$ and $\mathrm{range} = [0, 1)$ hold for any continuous function $f : \mathbb{R} \to \mathbb{R}$ satisfying:
  1. $f(x) > 0$ for $x \gg 0$ and $f(x) < 0$ for $x \ll 0$ (or vice versa);
  2. $f$ is a non-trivial linear map $f(x) = c x$ ($c \neq 0$) for $x \gg 0$ or $x \ll 0$.
- **Discrepancy**: If $f$ vanishes on a nontrivial interval (or has zeros away from $0$), $f(\mathbf{z}(\alpha))$ can vanish identically for some $\alpha_0$—making $s(f(\mathbf{z}(\alpha_0))) = 1$ by `def:normalized-smoothness` (`main.tex:623`)—or remain bounded away from $0$ in normalized smoothness across all $\alpha \in \mathbb{R}$.
- **Counterexample (`deadzoneAct` on `K_2`)**: Define the continuous odd piecewise-linear function
  $$f(x) = \max(0, \min(x, 2(x - 1))) - \max(0, \min(-x, 2(-x - 1))),$$
  which vanishes on $[-1, 1]$ and equals $x$ for $|x| \ge 2$ (satisfying continuity and Conditions 1–2). On $G = K_2$ with $\mathbf{z} = (1/2, -1/2)$, $\mathbf{z}_{\mathcal{M}^\perp} \neq \mathbf{0}$, yet $f(\mathbf{z}(0)) = \mathbf{0}$ so $s(f(\mathbf{z}(0))) = 1 \notin [0, 1)$, and at every $\alpha \in \mathbb{R}$ the two coordinates $z_0 - \alpha/\sqrt{2}$ and $z_1 - \alpha/\sqrt{2}$ differ by $1$ and hence can never have opposite strict signs after applying $f$, forcing $s(f(\mathbf{z}(\alpha))) \ge 1/\sqrt{2}$ (`disproof_remark_general_activation`, `not_remark_general_activation`).
- **Sharp repair**:
  - `remark_general_activation_repair`: adding the single zero-locus hypothesis $\forall x,\, f(x) = 0 \to x = 0$ guarantees $f(\mathbf{z}(\alpha)) \neq \mathbf{0}$ for all $\alpha$, yielding minimum $0$, $\sup_\alpha s = 1$, $[0, 1) \subseteq \mathrm{range} \subseteq [0, 1]$, and $\mathrm{range} = [0, 1)$ whenever $f(\mathbf{z}(\alpha)) \notin \mathcal{M}$ for all $\alpha$.

## Scope & Module Map

- **`PaperLib.Combinatorics.SpectralGraph.AugmentedAdjacency`**: reusable spectral theory for `SimpleGraph.augNormAdjMatrix`, `SimpleGraph.augNormLapMatrix`, strict `(-1, 1]` eigenvalue enclosure, the nonnegative orthonormal component basis `SimpleGraph.augComponentVec`, connected-component eigenspace multiplicity, connected-graph `SimpleGraph.augConstEigenvector`, and finite concrete witnesses (`Fin 1`, `K_2`, `K_2 ⊔ K_1`).
- **`Papers.arxiv_2410_14604`** ([root module](Papers/arxiv_2410_14604/)): re-exports the seven paper submodules below:
  - [`Defs.lean`](Papers/arxiv_2410_14604/Defs.lean): orthogonal projections `projVecM`, `projVecMPerp`, `projM`, `projMPerp` onto `featureEigenspace`, smoothness measures (`orthDist`, `dirichletEnergy`, `normalizedDirichletEnergy`, `normalizedSmoothness`), positive/negative splits, and GCN / GCNII / EGNN / SCT layer definitions and pooling weights (`main.tex` §§1–5).
  - [`SpectralEquivalence.lean`](Papers/arxiv_2410_14604/SpectralEquivalence.lean): `prop:eigenvector`, eigenbasis expansions of `orthDist` and `dirichletEnergy`, seminorm equivalence `prop:equivalent-norms`, and Section 2.2 linear and nonlinear (ReLU and Leaky ReLU) GCL contraction bounds (`main.tex` §§2–3, Appendix B).
  - [`ActivationGeometry.lean`](Papers/arxiv_2410_14604/ActivationGeometry.lean): `lemma:positive-negative-part`, ReLU and Leaky ReLU high-dimensional sphere lemmas and geometric smoothness propositions (`prop:relu-smoothness-geometric`, `prop:leaky-relu-smoothness-geometric`), and eigenspace-shift implications (`main.tex` §3, Appendix B).
  - [`SmoothnessLinearAndLeaky.lean`](Papers/arxiv_2410_14604/SmoothnessLinearAndLeaky.lean): connected-graph `shiftedVec` identities, `prop:smoothness-control-linear`, and `prop:smoothness-control-leaky-relu` (`main.tex` §4, Appendix C).
  - [`SmoothnessReLU.lean`](Papers/arxiv_2410_14604/SmoothnessReLU.lean): weighted coordinate characterization, threshold plateau, breakpoint monotonicity, continuity, and exact range `[reluMinSmoothness G z, 1]` for `prop:smoothness-control-relu` (`main.tex` §4, Appendix C).
  - [`SmoothnessSCT.lean`](Papers/arxiv_2410_14604/SmoothnessSCT.lean): SCT eigenspace membership, pooling inner-product identity, shift invariance, layerwise unnormalized bounds for GCN/GCNII/EGNN-SCT, connected-graph row reductions, and rowwise normalized smoothness control (`main.tex` §5).
  - [`SmoothnessErrata.lean`](Papers/arxiv_2410_14604/SmoothnessErrata.lean): `standing_hypotheses_nonempty`, counterexamples on `K_2` and `path3`, and repaired theorems for all three discrepancies.

### Empirical Benchmarks, Algorithms, and Experimental Sections

The following sections in `arXiv:2410.14604v1` consist of empirical plots, algorithmic runtime notes, or experimental tables containing no formal mathematical theorems:
- Section 4.1 (`sec:empirical-study`, `main.tex:698–715`) and Figure 1 (`fig:sec5:normalized-smoothness`, `main.tex:653–667`): 100-node synthetic random-graph plot.
- Section 5 DSU remark (`main.tex:851–853`): disjoint-set-union algorithmic runtime note (the mathematical connected-component eigenspace basis is formalized in `AugmentedAdjacency.lean`).
- Section 5.1 linear-EGNN Dirichlet display (`main.tex:921–926`): paraphrased linear energy bound from Zhou et al. (`[zhou2021dirichlet]`) assuming diagonal singular-value weight initialization and training orthogonality regularization without activation; the EGNN and EGNN-SCT layer formulas and smoothness bounds are formalized in `Defs.lean` and `SmoothnessSCT.lean`.
- Section 6 (`sec:experiments`, `main.tex:942–1366`) and Appendices D–E (`main.tex:2063–2776`), including Figures 2–4 and Tables 1–7: experimental node-classification accuracies, feature trajectories, training-gradient norms, hyperparameter grids, and GPU runtimes.

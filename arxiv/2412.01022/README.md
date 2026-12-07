# On Weakly $1$-Convex and Weakly $1$-Semiconvex Sets

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **On weakly $1$-convex and weakly $1$-semiconvex sets** (`arXiv:2412.01022`) inside the namespace `Papers.arxiv_2412_01022`.

## Source & Attribution

- **Title**: *On weakly $1$-convex and weakly $1$-semiconvex sets*
- **Author(s)**: Tetiana M. Osipchuk
- **Copyright**: Copyright © 2024 T.M. Osipchuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.01022 (`arXiv:2412.01022v1`); arXiv math.GN (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions in Section 1 and every theorem, lemma, proposition, and corollary in Section 2 of `Osipchuk_arxiv_2024.tex` (`arXiv:2412.01022`):

1. **Definitions and dimension-$1$ characterizations (Section 1)**: formalizes $m$-dimensional planes (`IsPlane`) and half-planes (`IsHalfPlane`), closed rays $\eta_\alpha(y)$ (`ray`) and straight lines $\gamma_\alpha(y)$ (`line`), open weakly $m$-convex and weakly $m$-semiconvex sets (`IsWeaklyMConvexOpen`, `IsWeaklyMSemiconvexOpen`), outside approximations of closed sets (`IsApproximatedFromOutside`, proving closedness in `isClosed_of_isApproximatedFromOutside`), closed weakly $m$-convex and weakly $m$-semiconvex sets (`IsWeaklyMConvexClosed`, `IsWeaklyMSemiconvexClosed`), and $m$-nonconvexity / $m$-nonsemiconvexity point sets (`mNonconvexityPoints`, `mNonsemiconvexityPoints`, `nonconvexityPoints`, `nonsemiconvexityPoints`), together with exact $m = 1$ characterizations in terms of rays and lines.
2. **Topological properties of $1$-nonconvexity and $1$-nonsemiconvexity point sets (Section 2, Lemma 9, Theorems 1–4, Corollaries 1–2, Propositions 1–2)**: proves uniform interior ball radii along rays and lines (`lemm1_ray`, `lemm1_line`), openness and weak $1$-(semi)convexity of $E^\diamondsuit$ and $E^\triangle$ for open $E \in \mathbf{WS}^n_1$ and $E \in \mathbf{WC}^n_1$ (`theor6`, `corol1`, `theor6_2`, `corol1_1`, generalizing the source statements from $\mathbf{WS}^n_1 \setminus \mathbf{S}^n_1$ and $\mathbf{WC}^n_1 \setminus \mathbf{C}^n_1$ since $\varnothing$ is trivially open and weakly $1$-(semi)convex), weak $1$-(semi)convexity of the nonempty interior of closed weakly $1$-(semi)convex sets (`theor7`, `theor7_1`), existence of boundary ray/line families (`theor8`, `theor9`), and the planar ($n = 2$) specializations (Lemmas 6(a), 7(a), and 8: `lemm3_a`, `lemm4_a`, `lemm6_convex`, `lemm6_semiconvex`). Prior-literature 2D connected-component count results cited in Section 1 for historical motivation (Lemmas 1–5) are not re-proved as they are not used in Section 2.
3. **Higher-dimensional non-convex examples (Section 2, Lemmas 10–11, Theorem 5)**: constructs the $2$-dimensional base set $E^2$, the $3$-dimensional bounded oblique-prism example (Lemma 10, `lemm2`) and unbounded periodic oblique-prism example (Lemma 11, `lemm7`) — taking full horizontal cross-sections $D = \mathbb{R}^2$ in the $3$-dimensional lifts so rays grazing $1$-dimensional lateral edges cannot escape horizontally — and proves by induction on $n \ge 3$ (`inductive_step_existence`, `theor_main_bounded`, `theor_main_unbounded`) that in every dimension $n \ge 3$ there exist open sets $E^n \in (\mathbf{WS}^n_1 \setminus \mathbf{S}^n_1) \cap (\mathbf{WC}^n_1 \setminus \mathbf{C}^n_1)$ whose $1$-nonsemiconvexity and $1$-nonconvexity point sets coincide and are connected, non-convex, and either bounded or unbounded.

Every theorem is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). See [Formalization Notes](#formalization-notes).

## Module Map

- `Papers/arxiv_2412_01022.lean`: root umbrella importing all four modules below.
- `Papers/arxiv_2412_01022/Defs.lean`: core geometric definitions (`unitSphere`, `ray`, `line`, `IsPlane`, `IsHalfPlane`, `IsWeaklyMConvexOpen`, `IsWeaklyMSemiconvexOpen`, `IsApproximatedFromOutside`, `IsWeaklyMConvexClosed`, `IsWeaklyMSemiconvexClosed`, `mNonconvexityPoints`, `mNonsemiconvexityPoints`, `nonconvexityPoints`, `nonsemiconvexityPoints`) and $m = 1$ characterization theorems.
- `Papers/arxiv_2412_01022/TopologicalProperties.lean`: Lemma 9 (`lemm1_ray`, `lemm1_line`), Theorem 1 (`theor6`), Corollary 1 (`corol1`), Theorem 2 (`theor6_2`), Corollary 2 (`corol1_1`), Theorem 3 (`theor7`), Theorem 4 (`theor7_1`), Proposition 1 (`theor8`), Proposition 2 (`theor9`), and $n = 2$ specializations for Lemma 6(a) (`lemm3_a`), Lemma 7(a) (`lemm4_a`), and Lemma 8 (`lemm6_convex`, `lemm6_semiconvex`).
- `Papers/arxiv_2412_01022/Counterexamples3D.lean`: planar base set (`baseSet2D`) and $3$-dimensional bounded (Lemma 10: `boundedExample3D`, `lemm2`) and unbounded (Lemma 11: `unboundedExample3D`, `lemm7`) oblique-prism examples.
- `Papers/arxiv_2412_01022/HigherDimExistence.lean`: inductive cylinder-cap dimension-lifting construction (`liftCylinderSet`, `inductive_step_existence`) and Theorem 5 (`theor_main_bounded`, `theor_main_unbounded`).

## Theorem Correspondence

| Source (`Osipchuk_arxiv_2024.tex`) | Lean declaration (`Papers.arxiv_2412_01022`) | Module |
|:--- |:--- |:--- |
| Definition 1 | `IsWeaklyMConvexOpen`, `IsWeaklyMSemiconvexOpen` | `Defs.lean` |
| Outside approximation (Section 1) | `IsApproximatedFromOutside`, `isClosed_of_isApproximatedFromOutside` | `Defs.lean` |
| Definition 2 | `IsWeaklyMConvexClosed`, `IsWeaklyMSemiconvexClosed` | `Defs.lean` |
| Definition 3 | `mNonconvexityPoints`, `mNonsemiconvexityPoints`, `nonconvexityPoints`, `nonsemiconvexityPoints` | `Defs.lean` |
| Lemma 6(a) | `lemm3_a` | `TopologicalProperties.lean` |
| Lemma 7(a) | `lemm4_a` | `TopologicalProperties.lean` |
| Lemma 8 | `lemm6_convex`, `lemm6_semiconvex` | `TopologicalProperties.lean` |
| Lemma 9 | `lemm1_ray`, `lemm1_line` | `TopologicalProperties.lean` |
| Theorem 1 | `theor6` | `TopologicalProperties.lean` |
| Corollary 1 | `corol1` | `TopologicalProperties.lean` |
| Theorem 2 | `theor6_2` | `TopologicalProperties.lean` |
| Corollary 2 | `corol1_1` | `TopologicalProperties.lean` |
| Theorem 3 | `theor7` | `TopologicalProperties.lean` |
| Theorem 4 | `theor7_1` | `TopologicalProperties.lean` |
| Proposition 1 | `theor8` | `TopologicalProperties.lean` |
| Proposition 2 | `theor9` | `TopologicalProperties.lean` |
| Lemma 10 | `lemm2` | `Counterexamples3D.lean` |
| Lemma 11 | `lemm7` | `Counterexamples3D.lean` |
| Theorem 5 | `theor_main_bounded`, `theor_main_unbounded` | `HigherDimExistence.lean` |

## Formalization Notes

- **Horizontal cross-section choice ($D = \mathbb{R}^2$) in the 3D lifts (Lemmas 10 and 11)**: While the $2$-dimensional base set `baseSet2D` uses the bounded outer square $D = (-4, 4)^2$, the $3$-dimensional constructions `boundedExample3D` (Lemma 10) and `unboundedExample3D` (Lemma 11) take the full horizontal cross-section $D = \mathbb{R}^2$ (so the cap slabs are $\mathbb{R}^2 \times (1, 3/2)$ and $\mathbb{R}^2 \times (-3/2, -1)$, and the lateral cross-sections omit the outer $|x_0| < 4, |x_1| < 4$ cutoff). This ensures that rays grazing a $1$-dimensional lateral edge of an oblique prism cannot escape horizontally before reaching the cap slabs, giving a direct verification that $(E^3)^\diamondsuit = (E^3)^\triangle = P_-^3 \cup P_+^3$ (respectively $\bigcup_{k=0}^\infty P_k^3$) while satisfying every conclusion of Lemmas 10 and 11 and Theorem 5.
- **Dropped non-emptiness hypotheses**: In the source paper, Theorems 1–2, Corollaries 1–2, and Lemmas 6(a) and 7(a) assume $E \in \mathbf{WS}^n_1 \setminus \mathbf{S}^n_1$ (i.e., $E^\diamondsuit \neq \varnothing$) or $E \in \mathbf{WC}^n_1 \setminus \mathbf{C}^n_1$ (i.e., $E^\triangle \neq \varnothing$). The Lean declarations `theor6`, `corol1`, `theor6_2`, `corol1_1`, `lemm3_a`, and `lemm4_a` omit this non-emptiness assumption, strictly generalizing the source statements because $\varnothing$ is trivially open and weakly $1$-(semi)convex.
- **Scoping of `lemm3_a` and `lemm4_a` and omitted Section 1 background lemmas**: Lemmas 1–5 of Section 1 are cited prior-literature results on connected components in the plane and are not used in Section 2, so they are omitted. For the cited planar background results Lemma 6 and Lemma 7, `lemm3_a` and `lemm4_a` formalize part (a) (which follow directly from Theorems 1–2 and Corollaries 1–2 for $n = 2$), while Lemma 6(b) and Lemma 7(b)–(d) are cited planar background properties not needed for the Section 2 results.
- **Declaration naming**: Several Lean declaration names (`lemm1_ray`, `lemm1_line`, `lemm2`, `lemm3_a`, `lemm4_a`, `lemm6_convex`, `lemm6_semiconvex`, `lemm7`, `theor6`, `theor6_2`, `theor7`, `theor7_1`, `theor8`, `theor9`, `corol1`, `corol1_1`) mirror the source `.tex` labels rather than the compiled lemma/theorem counters; the correspondence table above maps each compiled statement number to its Lean declaration(s).

# Shadowing and Stability of Non-Invertible $p$-adic Dynamics (`arXiv:2408.04779`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

The notes below record statement discrepancies identified in the compiled LaTeX source `Shadowing_and_Stability_of_Non-Invertible_p-adic_Dynamics__tex_modified_.tex` (`arXiv:2408.04779`, 2026-04-29), together with Lean counterexamples and amended formulations.

### 1. Non-strict jump inequality in `\label{Lem3_Local Images of Continuous s}` (lines 766–773)

- **Source statement**: For a continuous, nowhere locally constant map $f : \mathbb{X}_p \to \mathbb{X}_p$, $\delta > 0$, a $\delta$-pseudo-orbit $(x_n)_{n=0}^{+\infty}$, and $0 < \rho < \delta$, the lemma asserts the existence of a proper sequence $(z_n)_{n=0}^{+\infty}$ with $\|x_n - z_n\|_p < \rho$, $(f(z_n))$ proper, and the strict inequality
  $$\|z_{n+1} - f(z_n)\|_p < \max\{\delta, \rho\} = \delta \quad \text{for all } n \in \mathbb{N}.$$
- **Note**: In an ultrametric space, if $\|f(x_n) - x_{n+1}\|_p = \delta$ while $\|z_{n+1} - x_{n+1}\|_p < \rho < \delta$ and $\|f(x_n) - f(z_n)\|_p < \rho < \delta$, the strong ultrametric triangle inequality forces
  $$\|z_{n+1} - f(z_n)\|_p = \|f(x_n) - x_{n+1}\|_p = \delta = \max\{\delta, \rho\},$$
  so the strict inequality $< \max\{\delta, \rho\}$ cannot hold in general. Notably, line 797 of the preprint's own proof states the non-strict bound $\|z_{n+1} - f(z_n)\|_p \le \max\{\delta, \rho\}$ before writing $<$ on line 800.
- **Counterexample (`Papers/arxiv_2408_04779/TopStabilityShadowing.lean`)**: `Dynamics.PadicNonInvertible.not_strict_bound_lemma_local_images_padicInt` (on $\mathbb{Z}_p$) and `Dynamics.PadicNonInvertible.not_strict_bound_lemma_local_images_padic` (on $\mathbb{Q}_p$), using $f = \mathrm{id}$, $\delta = 1$, $\rho = 1/2$, and $x_0 = 0, x_n = 1$ ($n \ge 1$).
- **Formalized statement**: `Dynamics.PadicNonInvertible.exists_proper_approx_pseudoOrbit` (and its $\mathbb{Z}_p$ / $\mathbb{Q}_p$ specializations `exists_proper_approx_pseudoOrbit_padicInt`, `exists_proper_approx_pseudoOrbit_padic`) establishes the sharp non-strict bound $\|z_{n+1} - f(z_n)\|_p \le \max\{\delta, \rho\}$ (which suffices unconditionally in the proof of `\label{Prop1_Topological Stability implies Shadowing}`, since $\delta < \delta_1 / 2$ yields $\max\{\delta, \rho\} < \delta_1$).

### 2. Non-contractive $\tilde{R}_a$ formula in `\label{Theor1_Single Right Inverse does not suffice for shadowing}` on $\mathbb{Q}_p$ (lines 919–936)

- **Source statement**: In the proof of `\label{Theor1_Single Right Inverse does not suffice for shadowing}` for $\mathbb{X}_p = \mathbb{Q}_p$, the preprint defines
  $$\tilde{f}(x) := \begin{cases} f(x), & u_p(x) \ge 0, \\ p^{u_p(x)} f(p^{-u_p(x)} x), & u_p(x) \le -1, \end{cases}$$
  and asserts that $\tilde{f}$ admits the contractions
  $$\tilde{R}_a(x) := \begin{cases} R_a(x), & u_p(x) \ge 0, \\ a p^{u_p(x)} + p^2 x, & u_p(x) \le -1 \end{cases}$$
  as right inverses for $a \in \{1, \dots, p - 1\}$.
- **Note**: For any $a \in \{1, \dots, p - 1\}$, $\tilde{R}_a$ is not a contraction on $\mathbb{Q}_p$: at $x = p^{-1}$ ($u_p(p^{-1}) = -1$) and $y = 0 \in \mathbb{Z}_p$,
  $$\tilde{R}_a(p^{-1}) - \tilde{R}_a(0) = a p^{-1} + p - a,$$
  which has $p$-adic norm $\|\tilde{R}_a(p^{-1}) - \tilde{R}_a(0)\|_p = p = \|p^{-1} - 0\|_p$, violating $\mathrm{Lip}(\tilde{R}_a) < 1$ (and similarly $\|\tilde{R}_a(x) - \tilde{R}_a(y)\|_p = \|x - y\|_p$ on distinct $p$-adic norms in general).
- **Counterexample (`Papers/arxiv_2408_04779/TopStabilityShadowing.lean`)**: `Dynamics.PadicNonInvertible.paper_tildeR_not_contraction_padic` proves both $\|\tilde{R}_a(p^{-1}) - \tilde{R}_a(0)\|_p = \|p^{-1} - 0\|_p$ and $\neg \mathrm{IsContraction}(\tilde{R}_a)$ for every prime $p$ and every $a \in \{1, \dots, p - 1\}$.
- **Amended construction**: `Dynamics.PadicNonInvertible.exists_rightInverse_contraction_not_shadowing_not_stable_padic` proves the theorem unconditionally on $\mathbb{Q}_p$ by decomposing $x = \{x\}_p + \lfloor x \rfloor_p$ via `padicFract` and `padicIntPart`, shifting $\{x\}_p$ by $p$ while inserting digit $1$ at $p^1$ via the genuine $p^{-1}$-contraction `sriRightInvQp x = p * {x}_p + p + p^2 * ⌊x⌋_p` and corresponding continuous nowhere locally constant map `sriMapQp`.

### 3. Left-inverse continuity in `\label{Lem2_Domain of the Contraction}` on $\mathbb{Q}_p$ (lines 1174–1187)

- **Source statement**: For a left-invertible contraction $R : \mathbb{X}_p \to \mathbb{X}_p$ ($\mathbb{X}_p \in \{\mathbb{Z}_p, \mathbb{Q}_p\}$), the lemma concludes the partition $\mathbb{X}_p = B_R \cup \bigcup_{n=0}^{+\infty} R^n(\mathcal{V})$, $R^n(\mathcal{V}) = R^n(\mathbb{X}_p) \setminus R^{n+1}(\mathbb{X}_p)$, $x_R \in B_R$, and that *"the restriction of $R$ to $B_R$, i.e., $R : B_R \to B_R$, is a homeomorphism"*.
- **Note**: On compact $\mathbb{Z}_p$, continuity of $R$ alone makes any injective contraction a homeomorphism onto its range, so the homeomorphism claim holds unconditionally without assuming continuity of the left inverse. On non-compact $\mathbb{Q}_p$, however, a left-invertible contraction need not have a continuous inverse on $B_R$: for every prime $p$, one can construct an injective (hence left-invertible) $p^{-1}$-contraction $R : \mathbb{Q}_p \to \mathbb{Q}_p$ fixing $0 \in B_R$ and sending $p^{-2^n} \in B_R$ to $p^{2n+2} \in B_R$ via backward-finite chains $\{v_p = -2^n(2k+1)\}_{k \ge 0}$. Then $R(p^{-2^n}) = p^{2n+2} \to 0 = R(0)$ inside $B_R$ while $\|p^{-2^n}\|_p = p^{2^n} \to \infty$, so $R|_{B_R}^{-1}$ is discontinuous at $0$. In Section 4.3 (line 1191), `\label{Theor3_Contractions in p-adics}` only applies the lemma to bi-Lipschitz contractions, which automatically possess continuous left inverses on their ranges.
- **Counterexample (`Papers/arxiv_2408_04779/LeftInverse.lean`)**: `Dynamics.PadicNonInvertible.not_homeo_coreSet_lemma_domain_of_contraction_padic` constructs this counterexample for every prime $p$ (`IsContraction R ∧ (∃ L, L ∘ R = id)` with no `e : coreSet R ≃ₜ coreSet R` extending `R`).
- **Formalized statement**: `Dynamics.PadicNonInvertible.lemma_domain_of_contraction` requires a continuous left inverse on `Set.range R` (`∃ L : Set.range R → X, Continuous L ∧ ∀ x, L ⟨R x, ...⟩ = x`), while `Dynamics.PadicNonInvertible.lemma_domain_of_contraction_padicInt` proves the literal $\mathbb{Z}_p$ statement assuming only `∃ L : ℤ_[p] → ℤ_[p], L ∘ R = id`.

## Source & Attribution

- **Title**: *Shadowing and Stability of Non-Invertible $p$-adic Dynamics*
- **Authors**: D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos
- **Copyright**: Copyright © 2026 D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos (retained under CC BY 4.0)
- **Source**: <https://arxiv.org/abs/2408.04779> (`arXiv:2408.04779v3`, 2026-04-29)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legalcode: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: The original work is provided as-is without warranties of any kind under Section 5 of CC BY 4.0 (see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2408_04779.lean`, `Papers/arxiv_2408_04779/*.lean`, and `README.md`) is an AI-generated adaptation translating and formalizing the mathematical definitions, theorems, and proofs of the source preprint into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

This directory formalizes the results of Sections 1–4 of the compiled LaTeX preprint `arXiv:2408.04779` (2026-04-29) in Lean 4 on canonical `Mathlib` types (`ℤ_[p]` and `ℚ_[p]`, ultrametric normed additive groups, and $\ell^\infty$ sequence spaces), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.

All main theorems, lemmas, corollaries, propositions, and Section 3 examples/counterexamples are formalized. Three minor statement discrepancies in the preprint (concerning the strict jump inequality in the proper pseudo-orbit approximation lemma, the non-contractive $\tilde{R}_a$ formula in the $\mathbb{Q}_p$ single-right-inverse counterexample, and the continuity requirement on $L : R(\mathbb{Q}_p) \to \mathbb{Q}_p$ in the contraction domain decomposition lemma) are documented with Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Structure

| Module | Paper Coverage | Main Contents |
|:--- |:--- |:--- |
| `Papers/arxiv_2408_04779/Basic.lean` | Sections 1–2 & §3 definitions | Extended Lipschitz constants, $\delta$-Lipschitz perturbations, contractions, bi-Lipschitz contractions, conjugacy, structural/topological/Lipschitz stability, shadowing, nowhere locally constant maps, $\rho$-open sets, locally scaling and $p$-scaling maps, canonical $p$-adic fractional/integer parts $\{x\}_p$ and $\lfloor x \rfloor_p$, and ultrametric $\ell^\infty$ fixed-point theory. |
| `Papers/arxiv_2408_04779/RightInverse.lean` | Section 3 (Theorem 3.1, Corollary 3.2) & §4.1 | Persistence of contracting right inverses under small perturbations, positive shadowing, strong Lipschitz structural stability and topological stability for dilations on $\mathbb{Z}_p$ and $\mathbb{Q}_p$, and Furno's factorization $f = \sigma^k \circ w$ and stability for $(p^{-k}, p^k)$-locally scaling maps on $\mathbb{Z}_p$. |
| `Papers/arxiv_2408_04779/LeftInverse.lean` | Section 3 (Theorem 3.6 / `\label{Theor3_Contractions in p-adics}`) & §4.3 | Openness and $\rho$-openness of bi-Lipschitz scaling contractions, perturbation invariance of bi-Lipschitz bounds, ranges, and iterate distances, wandering/core domain decomposition (including unconditional $\mathbb{Z}_p$ specialization and $\mathbb{Q}_p$ left-inverse continuity counterexample), and strong Lipschitz structural stability on $\mathbb{Z}_p$ and $\mathbb{Q}_p$. |
| `Papers/arxiv_2408_04779/TopStabilityShadowing.lean` | Section 3 (Theorem 3.3, Proposition 3.5) & §4.2 | Infinite ball images, proper approximations of $\delta$-pseudo-orbits, small-displacement homeomorphisms translating finite proper sequences, topological stability + nowhere local constancy $\implies$ shadowing, and continuous maps with a contractive right inverse failing shadowing, Lipschitz structural stability, and topological stability on $\mathbb{Z}_p$ and $\mathbb{Q}_p$. |
| `Papers/arxiv_2408_04779/Examples.lean` | Section 3 examples ($S, f$, affine/piecewise, $R_1, R_2$) | Shift dilation $S(x) = p^{-1}x$, non-homeomorphic dilation $f(x) = \{p^{-1}x\}_p + \lfloor p^{-2}x \rfloor_p$ with right inverses $R_a$, affine contractions $vx + w$, piecewise contractions $u\{x\}_p + v\lfloor x \rfloor_p + w$, and hypothesis-independence counterexamples $R_1, R_2$. |
| `Papers/arxiv_2408_04779/UnstableExamples.lean` | Section 3 examples ($R_3$ & unstable scaling contraction) | Hypothesis-independence counterexample $R_3$ (bi-Lipschitz with open image, not $p$-scaling) and the unstable left-invertible $p$-scaling contraction $p\{x\}_p + p \sum_{i=0}^\infty a_i(x) p^{2i}$. |
| `Papers/arxiv_2408_04779.lean` | Umbrella export | Public re-export of all paper modules. |
| `## Formalization Notes` | Formalization notes & repairs | Statement discrepancies between the compiled preprint and the Lean formalization, with compiling counterexamples and repaired proofs. |

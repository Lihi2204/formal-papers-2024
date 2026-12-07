# Remetrizing Dynamical Systems to Control Distances of Points in Time (`arXiv:2412.03711`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances of points in time*, `arXiv:2412.03711` (2025-03-19), from `main.tex`.

## Formalization Notes

Source: Krzysztof Gołębiowski, *Remetrizing dynamical systems to control distances of points in time*, `arXiv:2412.03711` (2025-03-19, `main.tex`).

### 1. Section 2, Proposition 2.1 (`main.tex`, lines 115–121)

- **Compiled statement**: For a metrizable space $X$, a metric space $(Y, \rho)$, and a family $\mathcal{F}$ of functions from $X$ to $Y$, the proposition states the equivalence of:
  1. $\mathcal{F}$ is equicontinuous with respect to $\rho$ (printed as $d$ in item `(i)`); and
  2. there exists a compatible metric $d$ on $X$ with respect to which all functions from $\mathcal{F}$ are $1$-Lipschitz.
- **Discrepancy on disconnected domains with unbounded codomains**: Because the target metric $\rho$ on $Y$ is held fixed in Proposition 2.1, simultaneous $1$-Lipschitzness $\rho(f(x), f(y)) \le d(x, y)$ forces the pointwise displacement $\sup_{f \in \mathcal{F}} \rho(f(x), f(y))$ to be finite for every pair $x, y \in X$. Equicontinuity is purely local and does not bound $\sup_{f \in \mathcal{F}} \rho(f(x), f(y))$ across distinct connected components of $X$ when $(Y, \rho)$ is unbounded.
- **Counterexample (`Papers/arxiv_2412_03711/LipschitzEquicontinuity.lean`)**: On the compact metrizable subspace $X = [0, 1] \cup [2, 3] \subset \mathbb{R}$ (`Papers.arxiv_2412_03711.DisconnectedUnitIntervals`) and $(Y, \rho) = (\mathbb{R}, |\cdot|)$, the family $\mathcal{F} = \{f_n \mid n \in \mathbb{N}\}$ (`Papers.arxiv_2412_03711.disconnectedShiftFamily`) defined by $f_n(x) = x$ on $[0, 1]$ and $f_n(x) = x + n$ on $[2, 3]$ is equicontinuous (`Papers.arxiv_2412_03711.equicontinuous_disconnectedShiftFamily`), yet $|f_n(2) - f_n(0)| = n + 2 \to +\infty$, so no compatible metric $d$ on $X$ makes every $f_n \in \mathcal{F}$ $1$-Lipschitz (`Papers.arxiv_2412_03711.not_exists_lipschitzWith_one_disconnectedShiftFamily`).
- **Sharp characterization and unconditional specializations**: Adding finite pairwise supremum displacement $\sup_{f \in \mathcal{F}} \mathrm{edist}_\rho(f(x), f(y)) < \infty$ for all $x, y \in X$ yields the exact necessary and sufficient equivalence (`Papers.arxiv_2412_03711.equicontinuous_and_iSup_edist_ne_top_iff_exists_compatible_lipschitzWith_one`). Moreover, the unmodified equivalence `(i) ⇔ (ii)` holds unconditionally whenever $(Y, \rho)$ is bounded (`Papers.arxiv_2412_03711.equicontinuous_iff_exists_compatible_lipschitzWith_one_of_boundedSpace`) or $X$ is preconnected (`Papers.arxiv_2412_03711.equicontinuous_iff_exists_compatible_lipschitzWith_one_of_preconnectedSpace`). None of the subsequent results of the paper (Proposition 2.2, Lemmas 2.3–2.4, Theorem 2.7, or Theorems 1.1–1.3) are affected, as Proposition 2.2 and Theorem 2.7 first replace the initial compatible metric on $X$ by a bounded topologically equivalent metric via Lemma 1.4.

## Source & Attribution

- **Title**: *Remetrizing dynamical systems to control distances of points in time*
- **Author(s)**: Krzysztof Gołębiowski
- **Copyright**: Copyright © 2025 Krzysztof Gołębiowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03711 (`arXiv:2412.03711v2`, 2025-03-19); arXiv math.GN (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Scope**: Formalizes all mathematical content of `main.tex`:
  - Section 1 (Introduction and Notation/Terminology): moduli of continuity `(MC1)`–`(MC3)` and quasiconcave functions, closure properties, Theorems 1.1–1.3 (logarithmic Lipschitz bounds for continuous maps, integer powers of homeomorphisms, and finitely generated homeomorphism groups with word length), and Lemma 1.4 (`ω ∘ ρ` metric composition and equicontinuity pushforward).
  - Section 2 (Main Result): Proposition 2.1 (with verified counterexample on disconnected domains with unbounded codomain and adjusted formulations documented in `## Formalization Notes`), Proposition 2.2 (semigroup equicontinuity vs. `1`-Lipschitzness), Lemma 2.3 (submultiplicative minorant), Lemma 2.4 (tent map iterates are not `1`-Lipschitz in any compatible metric), Definitions 2.5–2.6 (finite equicontinuity and simple moduli of continuity), Theorem 2.7 (four-way equivalence characterizing admissible modulus sequences), Remarks 2.8–2.10 (compact spaces, quasiconcave `liminf`, equivalence with uniform equicontinuity, and finite continuous families), Example 2.11 (families `𝓕_k` on `ℕ₁ × ℝ` separating `k`-fold from `(k + 1)`-fold equicontinuity), and Problem 2.12 (the open powerwise-to-finite equicontinuity question, defined as `PowerwiseEquicontinuityProblem : Prop` and unconditionally proved for compact metrizable spaces).
- **Note**: See `## Formalization Notes` for details on Proposition 2.1.

## Module Structure

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv_2412_03711.lean`](Papers/arxiv_2412_03711/) | Root module exporting all paper submodules |
| [`Defs.lean`](Papers/arxiv_2412_03711/Defs.lean) | `IsQuasiconcave`, `ModulusOfContinuity`, `derivAtZero`, `supVal`, `IsSimple`, `simpleModulus`, `linearModulus` |
| [`Equicontinuity.lean`](Papers/arxiv_2412_03711/Equicontinuity.lean) | `IsCompatibleMetric`, `AdmitsModulus`, `FamilyAdmitsModulus`, `familyPow`, `semigroupGenerated`, `IsFinitelyEquicontinuous`, Lemma 1.4 (`compMetricSpace`) |
| [`LipschitzEquicontinuity.lean`](Papers/arxiv_2412_03711/LipschitzEquicontinuity.lean) | Proposition 2.1 counterexample (`DisconnectedUnitIntervals`) and adjusted formulations, Proposition 2.2 (`exists_compatible_equicontinuous_semigroupGenerated_iff`), Lemma 2.3, Lemma 2.4 |
| [`FiniteEquicontinuityExample.lean`](Papers/arxiv_2412_03711/FiniteEquicontinuityExample.lean) | Example 2.11 (`PosNatPlane`, `exampleFamily`, `verticalCutMetricSpace`) and Problem 2.12 (`PowerwiseEquicontinuityProblem`, compact equivalence) |
| [`MainTheorem.lean`](Papers/arxiv_2412_03711/MainTheorem.lean) | Theorem 2.7 (`tfae_admitsModulus_tentMap_simpleModulus_liminf`) and Remark 2.9 (`isQuasiconcave_toNNReal_liminf_of_ne_top`, `exists_lt_liminf_iff_not_exists_modulusOfContinuity`) |
| [`Applications.lean`](Papers/arxiv_2412_03711/Applications.lean) | General Lipschitz-sequence remetrization, Remarks 2.8 and 2.10, Theorems 1.1–1.3, and noncompact non-abelian joint witness (`affineDyadicGroup` on `ℝ`) |

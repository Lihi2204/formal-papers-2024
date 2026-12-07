# Formalization of `arXiv:2402.12006`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

### 1. Sign typo in Definition 2.1(2) (`LMX24.tex`, line 596)

- **Compiled location**: Section 2.1 ("Formulation of problem (1)"), Definition 2.1(2), equation on lines 595–597 of `LMX24.tex` (`arXiv:2402.12006v1`, dated 2024-02-19).
- **Statement in source**: A function $u \in H^s(\mathbb{R}^3)$ is defined to be a weak solution of the reduced equation Eq. (12) if for all $v \in H^s(\mathbb{R}^3)$,
  $$\iint_{\mathbb{R}^3 \times \mathbb{R}^3} \frac{(u(x)-u(y))(v(x)-v(y))}{|x-y|^{3+2s}}\,dx\,dy + \int_{\mathbb{R}^3} \bigl(V(x)u v + K(x)\phi_u u v - g(x)|u|^{q-2}u v\bigr)\,dx = 0.$$
- **Note**: The coupling term prints $+ K(x)\phi_u u v$ instead of $- K(x)\phi_u u v$. This disagrees with the coupled system Eq. (1) and reduced equation Eq. (12) (both of which carry $-K(x)\phi_u u$) as well as with the directional derivative $\varphi'(u)[v]$ (`LMX24.tex:583-584`).
- **Effect on Theorem 1.2 under the literal sign**: Because $\phi_u \ge 0$ a.e. and $\int K(x)\phi_u(x)u(x)^2\,dx = \Psi(u) \ge 0$, testing $v = u$ in the literal formula with $V \equiv 1$ and $g \le 0$ a.e. yields
  $$\|u\|_{H^s(\mathbb{R}^3)}^2 + \Psi(u) - \int_{\mathbb{R}^3} g(x)|u(x)|^q\,dx = 0,$$
  forcing $u = 0$ (`isWeakSolutionEq1Literal_eq_zero_of_nonpos`).
- **Formalization & counterexample**:
  - `Papers/arxiv_2402_12006/EnergyFunctional.lean` defines both `IsWeakSolutionEq1Literal` (matching line 596 verbatim) and the intended repaired predicate `IsWeakSolutionEq1` (matching `- K(x) φ_u u v`, Eq. (1), and `φ'(u)[v]`).
  - `Papers/arxiv_2402_12006/Errata.lean` proves `isWeakSolutionEq1Literal_eq_zero_of_nonpos` and constructs an explicit counterexample in `exists_counterexample_isWeakSolutionEq1Literal` on `(s = 4/5, t = 1/2, q = 3/2, V ≡ 1, K(x) = exp (-‖x‖), g(x) = -exp (-‖x‖))`, where all hypotheses `(H₁)`, `(H₂)`, `(H₄)` of Theorem 1.2 hold, every solution of `IsWeakSolutionEq1Literal` vanishes (`u = 0`), while `IsWeakSolutionEq1` and `IsWeakSolutionSystem` possess an unbounded sequence of nontrivial solutions `u_n ≠ 0` with `‖u_n‖ → +∞`.

### 2. Hypotheses and indexing in Proposition 3.1 (`LMX24.tex`, lines 818–846)

- **Compiled location**: Section 3 ("Proofs of the main results"), Proposition 3.1, lines 818–846 of `LMX24.tex`, citing Gu–Zhou (*Adv. Nonlinear Stud.* **17**, 2017, Theorem 2.1).
- **Note**: In `LMX24.tex`, Proposition 3.1 states that $\Phi'$ is weakly sequentially continuous (`hPhi_wsc`) and indexes $Y_k = Y \oplus \operatorname{span}\{f_0, \dots, f_{k-1}\}$ versus $Z_k = \overline{\operatorname{span}}\{f_k, f_{k+1}, \dots\}$. The full Gu–Zhou Theorem 2.1 proof also uses $\tau$-upper semicontinuity of $\Phi$ on norm-bounded sequences (`hPhi_tau_usc`: if $(u_n)$ is bounded and $\|u_n - u_0\|_\tau \to 0$, then $\limsup \Phi(u_n) \le \Phi(u_0)$).
- **Formalization**: `Papers/arxiv_2402_12006/ImprovedFountain.lean` (`improvedFountainTheorem`) restores `hPhi_tau_usc` alongside `hPhi_wsc` (and proves both for the Euler–Lagrange functional `energyFunctional` in `MainTheorems.lean`), and uses 0-based `ℕ` indexing matching `fountainY Y f (k + 1)` vs. `fountainZ f k`.

## Source & Attribution

- **Title**: *Infinitely many solutions for a class of fractional Schrodinger equations coupled with neutral scalar field*
- **Author(s)**: Liejun Shen, Marco Squassina, Xiaoyu Zeng
- **Copyright**: Copyright © 2024 Liejun Shen, Marco Squassina, Xiaoyu Zeng (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.12006 (`arXiv:2402.12006v1`); arXiv math.AP (2024, dated 2024-02-19)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, proposition, and theorem in `LMX24.tex` is formalized in Lean 4 and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

- Theorems 1.1–1.3 are proved for every $t > 0$ (strictly generalizing the stated condition $0 < t < 1$).
- Under Mathlib's `exp(-2πi⟨x, ξ⟩)` Fourier convention, both `(-Δ)^s` on `Hs s` (multiplier `(2π‖ξ‖)^{2s}`) and `(I - Δ)^t` / `G_{2t}` on `Lt2 t` (`besselInner`, `besselKernelPhys`, multiplier `(1 + (2π‖ξ‖)²)^t`) use the consistent physical-space `2π‖ξ‖` derivative scaling.
- Concrete intended-domain inhabitation witnesses in `Papers/arxiv_2402_12006/MainTheorems.lean` ($V \equiv 1$, $K(x) = \exp(-\|x\|)$, $g(x) = \pm\exp(-\|x\|)$) verify that standing assumptions $(H_1)$–$(H_5)$ are jointly non-vacuous.
- One minor sign typo in Definition 2.1(2) of `LMX24.tex` (line 596) and the restored $\tau$-upper semicontinuity hypothesis in Proposition 3.1 (lines 818–846) are documented in `## Formalization Notes` and `Papers/arxiv_2402_12006/Errata.lean`.

## Module Map

- `Papers/arxiv_2402_12006/Assumptions.lean` — Canonical spaces `R3`, `Hs`, `Lt2`, physical-space Bessel rescaling and inner product (`besselRescale`, `besselInner`, `besselNorm`), critical and Hölder exponents (`critExp`, `weightExp`, `nonlinExp`), and assumptions `(H₁)`–`(H₅)`.
- `Papers/arxiv_2402_12006/SpectralSplitting.lean` — Quadratic form `formBilin`, Riesz operator `formOperator`, spectral-gap predicate `HasSpectralGapPotential`, spectral projections `negProj`/`posProj`, equivalent norm `specNorm`, Eq. (7), and Sobolev/Bessel embeddings Eqs. (8)–(9).
- `Papers/arxiv_2402_12006/NonlocalTerm.lean` — Bessel reduction `phiOf` (Lax–Milgram identity Eq. (10)), nonlocal functional `nonlocalFunctional` (`Ψ`), quartic bound Eq. (11), Fréchet derivative `nonlocalDerivCLM`, and Lemma 2.2(i).
- `Papers/arxiv_2402_12006/NonlocalWeak.lean` — Weak sequential continuity of `Ψ`, `Ψ'`, and positive lower bounds on `Y ⊔ Z₀` (Lemma 2.2(ii)–(iii)).
- `Papers/arxiv_2402_12006/Reduction.lean` — Unified subcritical hypothesis `HasSubcritNonlinWeight`, nonlinearity functional `nonlinFunctional` (`G`), derivative `nonlinDerivCLM` (`G'`), and `C¹` smoothness.
- `Papers/arxiv_2402_12006/EnergyFunctional.lean` — Weak sequential continuity of `G` and `G'`, Euler–Lagrange functional `energyFunctional` (`φ`), Definition 2.1 (`IsWeakSolutionEq1`, `IsWeakSolutionEq1Literal`, `IsWeakSolutionSystem`), and critical-point equivalence.
- `Papers/arxiv_2402_12006/LinkingGeometry.lean` — Upper bound Eq. (17) and linking conditions `(A₁)`–`(A₄)` (Lemmas 3.2, 3.3, and 3.4).
- `Papers/arxiv_2402_12006/PalaisSmale.lean` — Uniform boundedness of `(PS)_c` sequences and Palais–Smale condition `isPalaisSmaleAt_energyFunctional` (Lemma 2.3).
- `Papers/arxiv_2402_12006/ImprovedFountain.lean` — Gu–Zhou Improved Fountain Theorem (`improvedFountainTheorem`, Proposition 3.1) using the Borsuk–Ulam / Brouwer degree intersection lemma.
- `Papers/arxiv_2402_12006/SpectralBasis.lean` — Isometric equivalence `sqrtAbsFormOperatorCLE`, separability `secondCountableTopology_Hs`, infinite dimensionality of the positive spectral subspace `posProj` range, and `FountainSplitting` witness `exists_fountainSplitting`.
- `Papers/arxiv_2402_12006/MainTheorems.lean` — Lemma 3.5 (`exists_unbounded_critPoints_energyFunctional`), Theorems 1.1–1.3 (`exists_unbounded_weakSolutions_sublinear`, `exists_unbounded_weakSolutions_subquadraticNeg`, `exists_unbounded_weakSolutions_superquadraticPos`), and concrete joint non-vacuity witnesses.
- `Papers/arxiv_2402_12006/Errata.lean` — Formal counterexample and triviality proof for the literal Definition 2.1(2) sign typo (`IsWeakSolutionEq1Literal`).

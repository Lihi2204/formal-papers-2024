# Persistence of Pulses for Certain Reaction-Diffusion Equations in Dimensions Two and Three (`arxiv-2412.16831`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of:

> Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in dimensions two and three*, [`arXiv:2412.16831v1`](https://arxiv.org/abs/2412.16831v1) (`main.tex`, staged 2024-12-21 snapshot).

## Formalization Notes

The notes below record a quantifier-order statement discrepancy identified during formalization of Vitali Vougalter, *Persistence of pulses for certain reaction-diffusion equations in dimensions two and three*, `arXiv:2412.16831v1` (`main.tex`, staged 2024-12-21 snapshot).

---

### Statement Discrepancy 1 — Theorem 1.4: Dependence of $\varepsilon^*$ on the Ball Radius $\rho$

1. **Source location**: `main.tex`, Section 1, Theorem 1.4, lines 244–248 (cf. Section 2, lines 338–341).
2. **Explanation**:
   Theorem 1.4 states that auxiliary problem Eq. (1.16) defines a strict contraction $t : B_\rho \to B_\rho$ *"for all $0 < \rho < \rho^*$ and $0 < \varepsilon < \varepsilon^*$ for certain $\rho^* > 0$ and $\varepsilon^* > 0$."* Read literally with $\rho^*$ and $\varepsilon^*$ chosen independently, this quantification is false whenever Assumptions 1.1, 1.2, and 1.3 hold. Specifically, because $\sigma_1$ is nontrivial (Assumption 1.2) and $w_0(x) > 0$ everywhere (Assumption 1.1), the forcing term $\sigma_1 w_0$ is nonzero in $L^2(\mathbb{R}^d)$, and injectivity of $L_0^{-1}$ gives $h_0 := L_0^{-1}(\sigma_1 w_0) \neq 0$ in $H^2(\mathbb{R}^d)$. Evaluating $t$ at $0 \in B_\rho$ yields
   $$\|t(0)\|_{H^2(\mathbb{R}^d)} = \varepsilon \|h_0\|_{H^2(\mathbb{R}^d)},$$
   so $t(0) \in B_\rho$ forces $\varepsilon \|h_0\|_{H^2(\mathbb{R}^d)} \le \rho$. Hence, for any $\varepsilon^* > 0$, taking $\varepsilon = \varepsilon^*/2$ and $0 < \rho < \min(\rho^*, \varepsilon \|h_0\|_{H^2(\mathbb{R}^d)})$ yields $t(0) \notin B_\rho$.

   As the paper's own proof explicitly notes in Section 2 (`main.tex:339-340`: *"Clearly, the upper bound on the values of $\varepsilon > 0$ here will depend on $\rho$."*), the intended quantifier order has $\varepsilon^* = \varepsilon^*(\rho) > 0$ chosen after $0 < \rho < \rho^*$.
3. **Compiling Lean counterexamples** (`Papers/arxiv_2412_16831/Errata.lean`):
   - `Papers.arxiv_2412_16831.not_exists_uncoupled_mapsTo`: under any parameters satisfying Assumptions 1.1, 1.2, and 1.3, refutes $\exists \rho^* > 0,\, \exists \varepsilon^* > 0,\, \forall \rho \in (0, \rho^*),\, \forall \varepsilon \in (0, \varepsilon^*),\, t(B_\rho) \subseteq B_\rho$.
   - `Papers.arxiv_2412_16831.not_exists_uncoupled_theorem14`: refutes the full uncoupled Theorem 1.4 conjunction under the same hypotheses.
   - `Papers.arxiv_2412_16831.concrete_counterexample_uncoupled_d2` and `Papers.arxiv_2412_16831.concrete_counterexample_uncoupled_d3`: concrete counterexamples in dimensions $d = 2$ and $d = 3$ on explicit smooth functions ($a = 1$, $\delta = 1$, $w_0(x) = 10000 \exp(-\sqrt{1 + \|x\|^2})$, $\sigma_1(x) = \exp(-\|x\|^2)$) satisfying all standing assumptions (`Witness.lean`).
4. **Sharp amended theorem** (`Papers/arxiv_2412_16831/MainTheorem.lean`):
   - `Papers.arxiv_2412_16831.persistence_of_pulses` proves the amended Theorem 1.4 with the $\rho$-dependent bound $\varepsilon^* = \varepsilon^*(\rho) > 0$:
     $$\exists \rho^* > 0,\ \exists C > 0,\ \forall \rho \in (0, \rho^*),\ \exists \varepsilon^* > 0,\ \forall \varepsilon \in (0, \varepsilon^*),$$
     establishing $t(B_\rho) \subseteq B_\rho$, strict contractivity on $B_\rho$, unique fixed point $w_p \in B_\rho$ solving the perturbation equation Eq. (1.10), $w_p \neq 0$, nontrivial perturbed stationary pulse $w = w_0 + w_p \in H^2(\mathbb{R}^d)$ solving the perturbed stationary problem Eq. (1.7), and the $\rho$-uniform leading-order asymptotic estimate $\|w_p + \varepsilon L_0^{-1}(\sigma_1 w_0)\|_{H^2(\mathbb{R}^d)} \le C \varepsilon^2$.
   - `Papers.arxiv_2412_16831.witness_persistence_d2` and `Papers.arxiv_2412_16831.witness_persistence_d3` (`Errata.lean`) instantiate the amended theorem on the concrete $d = 2, 3$ witnesses.

## Source & Attribution

- **Title**: *Persistence of pulses for certain reaction-diffusion equations in dimensions two and three*
- **Author**: Vitali Vougalter
- **Source**: [`https://arxiv.org/abs/2412.16831v1`](https://arxiv.org/abs/2412.16831v1) (`arXiv:2412.16831v1`, staged 2024-12-21 snapshot)
- **License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication ([canonical URL](https://creativecommons.org/publicdomain/zero/1.0/), [legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode))
- **Copyright / Dedication Notice**: The source preprint is dedicated to the public domain by the author under CC0 1.0 Universal.
- **Disclaimer of Warranties**: Under Section 4(b) of CC0 1.0, the work is offered as-is and as-available, without representations or warranties of any kind.
- **Adaptation Notice**: The Lean 4 modules under `Papers/arxiv-2412.16831/`, `Papers/arxiv-2412.16831.lean`, and `README.md` are an AI-generated formalization adapted from the source preprint.
- **Non-Endorsement Notice**: Under Section 4(c) of CC0 1.0, no endorsement by the original author is implied.

## Scope & Mathematical Overview

All definitions, intermediate spectral and compactness results, contraction estimates, main persistence theorems, asymptotic bounds, non-vacuity witnesses, and counterexamples are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with zero `sorry`s, zero `megatheorem`s, and zero unproven conjectures or extra hypotheses.

- **Sobolev & Spectral Framework (`PaperLib.Analysis.WholeSpaceSchrodinger`)**:
  - `TauCeti.LaplacianH2Space`: real $H^2(\mathbb{R}^d)$ endowed with the exact graph inner product $\langle u, v \rangle_{H^2} = \langle u, v \rangle_{L^2} + \langle \Delta u, \Delta v \rangle_{L^2}$ and norm $\|u\|_{H^2}^2 = \|u\|_{L^2}^2 + \|\Delta u\|_{L^2}^2$, two-sided norm equivalence with $W^{2,2}(\mathbb{R}^d)$, Sobolev embedding $H^2(\mathbb{R}^d) \hookrightarrow C_0(\mathbb{R}^d)$ for $d \le 3$, and the shifted-Laplacian isomorphism $-\Delta + c : H^2(\mathbb{R}^d) \simeq L^2(\mathbb{R}^d)$ for $c > 0$.
  - Rellich compactness of multiplication by $C_0(\mathbb{R}^d, \mathbb{R})$ potentials from $H^2(\mathbb{R}^d)$ to $L^2(\mathbb{R}^d)$ via Stone--Weierstrass density of $\mathcal{S}(\mathbb{R}^d, \mathbb{R})$ in $C_0(\mathbb{R}^d, \mathbb{R})$, yielding Fredholmness of index $0$ and the bounded inverse $L_0^{-1} : L^2(\mathbb{R}^d) \to H^2(\mathbb{R}^d)$ when $\ker(L_0) = \{0\}$.
  - Self-adjointness of $L_0 = -\Delta + \delta + V$ on $L^2(\mathbb{R}^d, \mathbb{C})$ and Weyl's essential spectrum theorem $\sigma_{\mathrm{ess}}(L_0) = [\delta, +\infty)$.
- **Repaired Main Theorem**: Theorem 1.4 (`Papers.arxiv_2412_16831.persistence_of_pulses`) is proved with the $\rho$-dependent perturbation threshold $\varepsilon^*(\rho) > 0$ (`∃ ρ* > 0, ∃ C > 0, ∀ ρ ∈ (0, ρ*), ∃ ε* > 0, ∀ ε ∈ (0, ε*), ...`), matching the argument in Section 2 (`main.tex:338-341`). As documented in `## Formalization Notes`, the literal uncoupled quantifier order (`∃ ρ* > 0, ∃ ε* > 0, ∀ ρ ∈ (0, ρ*), ∀ ε ∈ (0, ε*)`) in the printed statement (`main.tex:244-248`) does not hold whenever $\sigma_1$ is nontrivial.

## Module Map

- **Root umbrella**: [`Papers/arxiv-2412.16831.lean`](Papers/arxiv_2412_16831/) (`Papers.arxiv_2412_16831`)
- **Section 1 — Setup, Linearized Operator, and Spectral Foundations**: [`Assumptions.lean`](Papers/arxiv_2412_16831/Assumptions.lean)
  - Sobolev embedding `sobolevEmbed`, `sobolevConst`, and closed balls `sobolevBall`.
  - Assumptions 1.1–1.2 (`IsBackgroundPotential`, `IsUnperturbedPulse`, `IsPerturbationPotential`), membership $w_0 \in H^2(\mathbb{R}^d)$ (`unperturbedPulseH2`), linearized operator `linearizedOp`, essential spectrum `essentialSpectrum_linearizedOpPMap` ($\sigma_{\mathrm{ess}}(L_0) = [\delta, +\infty)$), Fredholm bounded inverse `linearizedOpInv` under $\ker L_0 = \{0\}$, equivalence `solvesPerturbedStationary_add_iff_solvesPerturbationEq` between the perturbed stationary PDE (1.7) and the perturbation equation (1.10), and the constant-$\sigma_0$ zero-mode remark (`partialDeriv_mem_ker_linearizedOp_of_const`).
- **Sections 1–2 — Auxiliary Problem and Contraction Estimates**: [`Contraction.lean`](Papers/arxiv_2412_16831/Contraction.lean)
  - Leading linear forcing `leadingPertTerm`, nonlinear remainder `pertRemainderRhs`, full right-hand side `pertRhs`, auxiliary equation `IsAuxSolution` with uniqueness (`eq_of_isAuxSolution`), fixed-point map `auxMap` ($t = L_0^{-1} \circ \mathrm{pertRhs}$), self-map estimates (`norm_auxMap_le_of_mem_sobolevBall`, `mapsTo_auxMap_sobolevBall`), and contraction bounds (`norm_auxMap_sub_le_of_mem_sobolevBall`, `contractingWith_auxMap_on_sobolevBall`).
- **Sections 1–2 — Persistence of Pulses and $O(\varepsilon^2)$ Asymptotics**: [`MainTheorem.lean`](Papers/arxiv_2412_16831/MainTheorem.lean)
  - Threshold parameter selection (`exists_threshold_radius_and_eps`), Banach fixed point `pertFixedPoint`, nontriviality (`pertFixedPoint_ne_zero`, `add_pertFixedPoint_ne_zero`), uniform $O(\varepsilon^2)$ asymptotics (`norm_pertFixedPoint_add_eps_leading_le`), amended Theorem 1.4 (`persistence_of_pulses`), $\varepsilon = 0$ uniqueness (`exists_eps_zero_solution`), and radius independence (`pertFixedPoint_radius_independent`).
- **Non-Vacuity Witnesses in Dimensions 2 and 3**: [`Witness.lean`](Papers/arxiv_2412_16831/Witness.lean)
  - Explicit radial pulse $w_0(x) = 10000 \exp(-\sqrt{1 + \|x\|^2})$, potential $\sigma_0(x) = \Delta w_0(x)/w_0(x) + w_0(x)(1 - w_0(x))$ ($\delta = 1, a = 1$), and $\sigma_1(x) = \exp(-\|x\|^2)$ verifying joint consistency of Assumptions 1.1, 1.2, and 1.3 (`ker_linearizedOp_witness_eq_bot` in $d = 2, 3$ via uniform potential coercivity $\ge 1/5$ and Dirichlet-energy nonnegativity).
- **Witness Instantiation and Quantifier-Order Counterexamples**: [`Errata.lean`](Papers/arxiv_2412_16831/Errata.lean)
  - Instantiation of `persistence_of_pulses` on the $d = 2, 3$ witness (`witness_persistence_d2`, `witness_persistence_d3`) and compiling counterexamples to the uncoupled quantifier order (`not_exists_uncoupled_mapsTo`, `not_exists_uncoupled_theorem14`, `concrete_counterexample_uncoupled_d2`, `concrete_counterexample_uncoupled_d3`).

## Verification

```bash
lake build
lake exe runLinter --no-build
```

# Controllability of a Class of Nonlinear Networked Systems (`arXiv:2412.12135v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, equivalences, solution operator, and
Boyd–Wong controllability theorems from Aleena Thomas, Abhijith Ajayakumar, and Raju K. George,
*Controllability of a Class of Nonlinear Networked Systems* (`arXiv:2412.12135v1`).

## Formalization Notes

The notes below record mathematical and notational adjustments identified while formalizing
`main.tex` (*Controllability of a Class of Nonlinear Networked
Systems*, by Aleena Thomas, Abhijith Ajayakumar, and Raju K. George, `arXiv:2412.12135v1`),
together with the exact amended statements and machine-checked counterexamples in
`Papers/arxiv_2412_12135/`.

---

### 1. Missing $(t_1 - t_0)$ horizon factor in Theorem 2.1 (`main.tex:84, 98`)

- **Source location**: `main.tex`, Section 2, Theorem 2.1 (line 84) and Eq. (5) (line 98).
- **Statement in source**: Theorem 2.1 defines
  $$M = \alpha \alpha_0^2 \beta \gamma \delta (t_1 - t_0) + \alpha \alpha_0$$
  and asserts that if $M t^\rho < t$ for all $t > 0$, then the nonlinear networked system
  Eq. (2) is controllable on $[t_0, t_1]$.
- **Note**: In the proof (`main.tex:95`), the pointwise bound at $t \in [t_0, t_1]$ gives
  $$\|(\mathcal{K} X)(t) - (\mathcal{K} Y)(t)\| \le \alpha \alpha_0^2 \beta \gamma \delta
    \|X - Y\|^\rho (t_1 - t_0)(t - t_0) + \alpha \alpha_0 \|X - Y\|^\rho (t - t_0).$$
  Taking the supremum over $t \in [t_0, t_1]$ replaces $(t - t_0)$ by $(t_1 - t_0)$, which
  produces an additional factor of $(t_1 - t_0)$ in both terms:
  $$M_{\mathrm{rep}} = \alpha \alpha_0^2 \beta \gamma \delta (t_1 - t_0)^2 + \alpha \alpha_0 (t_1 - t_0).$$
  When $t_1 - t_0 \le 1$, we have $(t_1 - t_0)^2 \le t_1 - t_0$ and $t_1 - t_0 \le 1$, so
  $M_{\mathrm{rep}} \le M$ and the paper's formula remains valid. When $t_1 - t_0 > 1$, $M < 1$
  does not imply $M_{\mathrm{rep}} < 1$ or controllability.
- **Formalization repair & counterexample**:
  - `repairedContractionFactor` (`Defs.lean`) defines $M_{\mathrm{rep}}$, while
    `paperContractionFactor` (`Defs.lean`) preserves the exact formula $M$ from `main.tex:84`.
  - `isCompactControllable_of_repaired_boydWong` and `isNodewiseControllable_of_repaired_boydWong`
    (`MainResult.lean`) prove Theorem 2.1 for arbitrary horizons $t_0 < t_1$ using
    $M_{\mathrm{rep}}$.
  - `isCompactControllable_of_boydWong_le_one` and `isNodewiseControllable_of_boydWong_le_one`
    (`MainResult.lean`) prove the exact un-amended Theorem 2.1 statement under $t_1 - t_0 \le 1$.
  - `counterexample_missing_horizon_factor` (`WitnessesAndErrata.lean`) exhibits a controllable
    2-state linear pair $(\mathcal{A}, \mathcal{B})$ on $[0, 1000]$ with Lipschitz nonlinearity
    $F(t, x) = -\mathcal{A} x$ ($\alpha = 1/1000$, $\rho = 1$, $\alpha_0 = 2$, $\beta = 1$,
    $\gamma = 2$, $\delta = 1/40$) for which $M = 101/500 < 1$, yet the perturbed system $\dot{X}
    = \mathcal{B} U$ has $\dot{X}_0 = 0$ and is uncontrollable.

---

### 2. Single-point vs. uniform operator-norm bounds on $\Phi$ (`main.tex:77, 79`)

- **Source location**: `main.tex`, Section 2, lines 77–80, and Theorem 2.1 (line 84).
- **Statement in source**: Lines 77–80 write
  $$\|\Phi(t_1, t_0)\| \le \alpha_0, \qquad \|\Psi \Psi^T\| \le \beta, \qquad
    \|\Phi^T(t_1, t)\| \le \gamma, \qquad \|\mathbb{W}^{-1}\| \le \delta,$$
  without specifying uniform quantification over $\tau, t \in [t_0, t_1]$.
- **Note**: In the integral estimates (`main.tex:93–95`), $\alpha_0$ bounds
  $\|\Phi(t, \tau)\|$ for all $t_0 \le \tau \le t \le t_1$ and $\|\Phi(t_1, s)\|$ for all
  $s \in [t_0, t_1]$ (which is covered by $t = t_1$), while $\gamma$ bounds $\|\Phi(t_1, \tau)^T\|$
  for all $\tau \in [t_0, t_1]$. Assuming $\|\Phi(t_1, t_0)\| \le \alpha_0$ only at the single
  pair $(t_1, t_0)$ does not control $\|\Phi(t, \tau)\|$ on the interior of $[t_0, t_1]$, even
  when $t_1 - t_0 = 1$ (where $M = M_{\mathrm{rep}}$).
- **Formalization repair & counterexample**:
  - `isCompactControllable_of_repaired_boydWong` (`MainResult.lean`) assumes
    `∀ t τ, t₀ ≤ τ → τ ≤ t → t ≤ t₁ → ‖stateTransitionMatrix 𝒜 t τ‖ ≤ α₀` and
    `∀ τ ∈ Icc t₀ t₁, ‖(stateTransitionMatrix 𝒜 t₁ τ)ᵀ‖ ≤ γ`.
  - `counterexample_endpoint_only_phi_bound` (`WitnessesAndErrata.lean`) constructs a controllable
    2-state linear system on $[0, 1]$ ($t_1 - t_0 = 1$, so $M = M_{\mathrm{rep}}$) with
    $\|\Phi(1, 0)\|_2 \le 2 e^{-20} =: \alpha_0$, $\alpha = 1$, $\rho = 1$, $\beta = 1$,
    $\gamma = 2$, $\delta = 3072000$, and $M < 1$, for which the perturbed system has
    $\dot{X}_0 = -20 X_0$ and fails to be controllable.

---

### 3. Omitted time-regularity hypothesis on $F(t, x)$ (`main.tex:46, 84`)

- **Source location**: `main.tex`, Section 1 (line 46) and Theorem 2.1 (line 84).
- **Statement in source**: The nonlinear perturbation $F: [t_0, t_1] \times \mathbb{R}^d \to
  \mathbb{R}^d$ (or $f_i : [t_0, t_1] \times \mathbb{R}^{n_i} \to \mathbb{R}^{n_i}$) is assumed
  $\rho$-Hölder continuous in $x$, with no measurability or continuity hypothesis in $t$ (and
  implicit $t_0 < t_1$).
- **Note**: Without continuity (or Carathéodory regularity) of $t \mapsto F(t, x)$ on
  $[t_0, t_1]$, the composition $\tau \mapsto F(\tau, X(\tau))$ need not be Bochner integrable,
  and even when it is integrable, the variation-of-constants integral
  $\int_{t_0}^t \Phi(t, \tau) F(\tau, X(\tau))\,d\tau$ need not be classically differentiable at
  jump discontinuities of $F(\cdot, x)$.
- **Formalization repair & counterexample**:
  - `isCompactControllable_of_repaired_boydWong` (`MainResult.lean`) assumes $t_0 < t_1$ and
    `∀ x, ContinuousOn (fun t ↦ F t x) (Icc t₀ t₁)` (which together with spatial $\rho$-Hölder
    continuity implies joint continuity on $[t_0, t_1] \times \mathbb{R}^d$ via
    `continuousOn_nonlinearity_of_holder`).
  - `counterexample_discontinuous_forcing` (`WitnessesAndErrata.lean`) exhibits a controllable
    2-state integrator $(\mathcal{A}, \mathcal{B})$ on $[0, 1]$ with autonomous jump-discontinuous
    forcing $F(t, x) = (1_{[1/2, 1]}(t), 0)$ ($\alpha = 0$, $\rho = 1$, $M = M_{\mathrm{rep}} = 0
    < 1$) satisfying all uniform operator bounds and Lipschitz conditions, yet possessing no
    classical solution on $(0, 1)$ because any $C^1$ trajectory would have derivative $X_1(t) +
    1_{[1/2, 1]}(t)$, contradicting the Mean Value Theorem across $t = 1/2$.

---

### 4. Node matrix dimensions, external-input weights, and $\Psi$ notation (`main.tex:36, 56, 70–78`)

- **Source location**: `main.tex`, Section 1 (lines 36, 55–61, Eqs. (1) and (2)) and Section 2 (lines 70–78, 90–93).
- **Note**:
  - `main.tex:36` states $B_i \in \mathbb{R}^{p_i \times n_i}$ and $C_i \in \mathbb{R}^{n_i \times m}$,
    which have transposed dimensions relative to the products $B_i u_i$ and $H_i C_j x_j$ in
    Eq. (1) (where $x_i \in \mathbb{R}^{n_i}$ and $H_i \in \mathbb{R}^{n_i \times m}$).
    In `Defs.lean`, `aggregatedInputMatrix` and `aggregatedStateMatrix` use the multiplicatively
    conformable matrix dimensions $B_i \in \mathbb{R}^{n_i \times p_i}$ and
    $C_i \in \mathbb{R}^{m \times n_i}$.
  - `main.tex:56` writes $\mathcal{B} = \mathrm{blockdiag}\{B_1, \dots, B_N\}$, omitting the
    external-input weights $\delta_i$ even though Eq. (1) carries $\delta_i B_i u_i$.
    In `Defs.lean`, `aggregatedInputMatrix` retains the weights as
    $\mathcal{B} = \mathrm{blockdiag}\{\delta_1 B_1, \dots, \delta_N B_N\}$ so that the node-wise
    system Eq. (1) and the compact system Eq. (2) are exactly equivalent
    (`isNodewiseClassicalSolution_iff_isCompactClassicalSolution`,
    `isNodewiseMildSolution_iff_isCompactMildSolution`,
    `isNodewiseControllable_iff_isCompactControllable`), and reduces to
    $\mathrm{blockdiag}\{B_1, \dots, B_N\}$ when $\delta_i = 1$ for all $i$
    (`aggregatedInputMatrix_ones`).
  - `main.tex:70,73,78,90–93` writes $\Psi$ in place of $\mathcal{B}$ in Eqs. (3)–(4), the
    bound $\|\Psi \Psi^T\| \le \beta$, and the proof of Theorem 2.1, without defining $\Psi$
    separately. The formalization consistently uses $\mathcal{B}$ from Eq. (2).

## Source & Attribution

- **Title**: Controllability of a Class of Nonlinear Networked Systems
- **Authors**: Aleena Thomas, Abhijith Ajayakumar, Raju K. George
- **Copyright**: Copyright © 2024 Aleena Thomas, Abhijith Ajayakumar, Raju K. George (`arXiv:2412.12135v1`, retained under CC BY 4.0)
- **arXiv E-print**: `arXiv:2412.12135v1` (<https://arxiv.org/abs/2412.12135v1>), submitted 2024-12-07
- **Published Version**: *Mathematics of Control, Signals, and Systems* (2026), DOI: <https://doi.org/10.1007/s00498-026-00463-x> (this formalization targets the 2024 arXiv e-print `arXiv:2412.12135v1`)
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Warranties**: Pursuant to Section 5 of CC BY 4.0, the source material and this adaptation are provided as-is without warranties of any kind (<https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Adaptation & Non-Endorsement Notice**: This repository directory contains an AI-generated Lean 4 formalization adapting the mathematical definitions, theorem statements, and proofs of the source paper above into machine-checked Lean 4 code. No endorsement by the original authors or publisher is implied.

## Scope

- **Complete coverage of compiled mathematical results**: every formalizable definition,
  system equivalence, solution operator, and theorem in `main.tex`
  (`arXiv:2412.12135v1`, Sections 1 and 2, Eqs. (1), (2), and (3), and Theorem 2.1) is formalized
  and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with
  zero `sorry`s and zero extra axioms.
- **Mathematical and notational refinements documented in `## Formalization Notes`**:
  1. In `main.tex:84,98`, integrating the uniform bound $\int_{t_0}^t \dots d\tau$ over
     $[t_0, t_1]$ drops the $(t_1 - t_0)$ factor, writing $M = \alpha \alpha_0^2 \beta \gamma
     \delta (t_1 - t_0) + \alpha \alpha_0$ instead of $M_{\mathrm{rep}} = \alpha \alpha_0^2 \beta
     \gamma \delta (t_1 - t_0)^2 + \alpha \alpha_0 (t_1 - t_0)$. We formalize both the repaired
     Theorem 2.1 (`isCompactControllable_of_repaired_boydWong`,
     `isNodewiseControllable_of_repaired_boydWong`), the exact un-amended bound when
     $t_1 - t_0 \le 1$ (`isCompactControllable_of_boydWong_le_one`,
     `isNodewiseControllable_of_boydWong_le_one`), and a counterexample for $t_1 - t_0 > 1$
     (`counterexample_missing_horizon_factor`).
  2. In `main.tex:77,79`, the operator-norm bounds $\|\Phi(t_1, t_0)\| \le \alpha_0$ and
     $\|\Phi^T(t_1, t)\| \le \gamma$ are stated at a single endpoint / free $t$, whereas the
     proof requires uniform bounds $\|\Phi(t, \tau)\| \le \alpha_0$ on $t_0 \le \tau \le t \le t_1$
     and $\|\Phi(t_1, \tau)^T\| \le \gamma$ on $\tau \in [t_0, t_1]$. A counterexample on $[0, 1]$
     (`counterexample_endpoint_only_phi_bound`) confirms that an endpoint-only bound
     $\|\Phi(t_1, t_0)\| \le \alpha_0$ is insufficient.
  3. In `main.tex:46,84`, the source omits time-regularity of the nonlinear perturbation
     $F(t, x)$ in $t$ (needed for Bochner integrability and classical differentiability) and
     $t_0 < t_1$. A counterexample on $[0, 1]$ (`counterexample_discontinuous_forcing`) shows
     that an autonomous jump-discontinuous forcing $F(t, x) = (1_{[1/2, 1]}(t), 0)$ satisfies all
     uniform operator bounds and Euclidean Lipschitz conditions ($\alpha = 0, \rho = 1$, $M = 0 < 1$)
     yet fails to be controllable.
  4. In `main.tex:36,56,70–78`, the source states transposed dimensions for $B_i, C_i$, omits the
     $\delta_i$ weights from $\mathcal{B}$, and writes $\Psi$ for $\mathcal{B}$ in Eqs. (3)–(4) and
     the proof; `Defs.lean` uses conformable matrix dimensions, retains $\delta_i$ in
     `aggregatedInputMatrix` to preserve exact node-wise/compact equivalence, and uses
     $\mathcal{B}$ throughout.

## Function Spaces: $C([t_0, t_1])$ and $\mathcal{L}^2[t_0, t_1]$

Eq. (3) (`main.tex:69`) declares $\mathcal{K}: \mathcal{L}^2[t_0, t_1] \to
\mathcal{L}^2[t_0, t_1]$, whereas `main.tex:90–98` estimates the pointwise supremum norm without
applying Cauchy–Schwarz in $L^2$. Both realizations are formalized:

- `SolutionOperator.lean` formalizes $\mathcal{K}$ on the Banach space
  `BoundedContinuousFunction (Icc t₀ t₁) (EuclideanSpace ℝ d)` (`solutionMapBCF`) for all
  $\rho > 0$.
- `L2Contraction.lean` formalizes $\mathcal{K}$ on the Hilbert space
  `MeasureTheory.Lp (EuclideanSpace ℝ d) 2 (volume.restrict (Icc t₀ t₁))` (`solutionMapLp`)
  for $\rho = 1$ (the unique positive exponent satisfying $M t^\rho < t$ for all $t > 0$ when
  $M > 0$) or $\alpha = 0$, proving the sharper Cauchy–Schwarz $L^2$ bound with weights
  $1/\sqrt{3}$ and $1/\sqrt{2}$ (`dist_solutionMapLp_le_sharp`) bounded by $M_{\mathrm{rep}}$
  (`dist_solutionMapLp_le`) and extracting a continuous classical trajectory
  (`exists_isCompactClassicalSolution_of_lp_repaired_boydWong`).

## Module Structure

| Module | Declarations | Summary |
|:--- |:--- |:--- |
| `Papers/arxiv_2412_12135/Defs.lean` | `aggregatedStateMatrix`, `aggregatedInputMatrix`, `aggregatedNonlinearity`, `IsNodewiseClassicalSolution`, `IsCompactClassicalSolution`, `IsNodewiseMildSolution`, `IsCompactMildSolution`, `IsCompactControllable`, `IsNodewiseControllable`, `stateTransitionMatrix`, `continuousTimeGramian`, `steeringControl`, `solutionMap`, `paperContractionFactor`, `repairedContractionFactor` | Network aggregation (Eq. (1) to Eq. (2)), exact node-wise/compact solution and controllability equivalences, variation-of-constants propagator $\Phi(t, \tau)$, Gramian $\mathbb{W}$, feedback steering control $\tilde{u}$, solution operator $\mathcal{K}$ (Eq. (3)), and contraction factors $M$ and $M_{\mathrm{rep}}$. |
| `Papers/arxiv_2412_12135/SolutionOperator.lean` | `isBoydWongGauge_mul_rpow`, `eq_one_and_lt_one_of_forall_mul_rpow_lt`, `continuousOn_solutionMap`, `isCompactClassicalSolution_of_solutionMap_eq`, `solutionMapBCF`, `dist_solutionMapBCF_le` | Boyd–Wong gauge characterization of $\chi(t) = M t^\rho$, regularity and endpoint recovery for $\mathcal{K}$, and the sup-norm contraction inequality on $C([t_0, t_1], \mathbb{R}^d)$. |
| `Papers/arxiv_2412_12135/MainResult.lean` | `isCompactControllable_of_repaired_boydWong`, `isCompactControllable_of_boydWong_le_one`, `isNodewiseControllable_of_repaired_boydWong`, `isNodewiseControllable_of_boydWong_le_one`, `isNodewiseControllable_of_nodewise_lipschitz` | Theorem 2.1 for compact and node-wise heterogeneous nonlinear networked systems, its $t_1 - t_0 \le 1$ specialization, and its Lipschitz ($\rho = 1$) corollary. |
| `Papers/arxiv_2412_12135/L2Contraction.lean` | `intervalIntegrable_nonlinearity_of_lp`, `solutionMapLp`, `coeFn_solutionMapLp`, `dist_solutionMapLp_le_sharp`, `dist_solutionMapLp_le`, `exists_isCompactClassicalSolution_of_lp_repaired_boydWong` | $\mathcal{L}^2([t_0, t_1], \mathbb{R}^d)$ realization of Eq. (3), sharp Cauchy–Schwarz $L^2$ contraction estimate with $(1/\sqrt{3}, 1/\sqrt{2})$ weights bounded by $M_{\mathrm{rep}}$, and classical trajectory recovery from the unique $\mathcal{L}^2$ fixed point. |
| `Papers/arxiv_2412_12135/WitnessesAndErrata.lean` | `witness_isNodewiseControllable`, `exists_nonvacuous_nodewise_boydWong_witness`, `counterexample_missing_horizon_factor`, `counterexample_endpoint_only_phi_bound`, `counterexample_discontinuous_forcing` | Concrete 2-node heterogeneous coupled nonlinear witness establishing joint non-vacuity, plus formal counterexamples for the three Theorem 2.1 discrepancies in `## Formalization Notes`. |

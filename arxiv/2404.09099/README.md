# The Physisorbate-Layer Problem Arising in Kinetic Theory of Gas-Surface Interaction

Lean 4 formalization of the mathematical results in Kazuo Aoki, Vincent Giovangigli, François
Golse, and Shingo Kosuge, *The Physisorbate-Layer Problem Arising in Kinetic Theory of Gas-Surface
Interaction* (`arXiv:2404.09099`, math.AP, 2024).

## Formalization Notes

Source: Kazuo Aoki, Vincent Giovangigli, François Golse, and Shingo Kosuge, *The Physisorbate-Layer
Problem Arising in Kinetic Theory of Gas-Surface Interaction*, `arXiv:2404.09099`
(`half-space-230831.tex`).

### 1. Continuity of $F_\infty$ in Theorem 3.1 (`thm_exist`, `half-space-230831.tex:1130-1137` and `2077-2080`)

### Observation

In Theorem 3.1 (`thm_exist`), the stated hypothesis on the incoming boundary datum is
$0 \le F_\infty(c_z) \le (A/\sqrt{2\pi})\exp(-c_z^2/2)$ for some $A > 0$, without assuming
continuity of $F_\infty$ on $(-\infty, 0)$. In Section 3.3.6 (`half-space-230831.tex:2058-2080`),
the authors prove the fixed-energy limits
$$\lim_{\zeta \to +\infty} F_-(\zeta, \varepsilon) = F_\infty(-\sqrt{2\varepsilon}), \qquad
\lim_{\zeta \to +\infty} F_+(\zeta, \varepsilon) \text{ exists}$$
for every fixed $\varepsilon > 0$ (eqs. `(limits-a)`–`(limits-b)`), and then conclude that the
fixed-velocity boundary condition (HS-2-d) ($\lim_{\zeta \to +\infty} F(\zeta, c_z) = F_\infty(c_z)$
for $c_z < 0$) holds and that $\lim_{\zeta \to +\infty} F(\zeta, c_z)$ exists for $c_z > 0$.

When $c_z \neq 0$ is held fixed and $\zeta \to +\infty$, the energy variable
$\varepsilon(\zeta) = c_z^2/2 + W(\zeta)$ approaches $\varepsilon_0 = c_z^2/2$ strictly from below
because $W(\zeta) < 0$ for all $\zeta \ge \zeta_{\min}$ and $W(\zeta) \uparrow 0$. Consequently,
$-\sqrt{2\varepsilon(\zeta)} = -\sqrt{c_z^2 + 2W(\zeta)}$ approaches $-|c_z|$ strictly from the
right. If $F_\infty$ is not right-continuous at $c_z < 0$, the fixed-velocity incoming boundary
condition (HS-2-d) fails at $c_z$.

### Counterexample (formalized)

For any potential $W$ and relaxation time $\tau$ satisfying all standing assumptions of Section 2.1
(instantiated concretely on the Lennard-Jones (12, 6) potential and $\tau(\zeta) = e^\zeta$ in
`lj126_exp_discontinuous_counterexample`), take the measurable step-Maxwellian datum
$$F_\infty(c_z) = \mathbf{1}_{c_z \le -1}\,\mathcal{M}(c_z),$$
which satisfies $0 \le F_\infty(c_z) \le (1/\sqrt{2\pi})\exp(-c_z^2/2)$ everywhere on $\mathbb{R}$.
At $c_z = -1 < 0$, for every $\zeta > \zeta_{\min}$ with $\frac{1}{2} + W(\zeta) > 0$, one has
$-\sqrt{1 + 2W(\zeta)} > -1$, so $F_\infty(-\sqrt{1 + 2W(\zeta)}) = 0$. Therefore the unique
Maxwellian-bounded solution of (HS-3) satisfies $F(\zeta, -1) \to 0$ as $\zeta \to +\infty$,
whereas $F_\infty(-1) = \mathcal{M}(-1) > 0$. Hence no Maxwellian-bounded solution of (HS-2)
satisfying (HS-2-d) at $c_z = -1$ exists.

Formalized in `Papers/arxiv_2404_09099/Existence.lean` (`counterexample_thm_exist_discontinuous`)
and instantiated on the Lennard-Jones (12, 6) + exponential model in
`Papers/arxiv_2404_09099/Examples.lean` (`lj126_exp_discontinuous_counterexample`).

### Formalization

- In energy coordinates `(HS-3)`, no continuity hypothesis on $F_\infty$ is needed: `thm_exist_HS3`
  in `Papers/arxiv_2404_09099/Existence.lean` establishes existence, uniqueness, Maxwellian bounds,
  and the exact fixed-$\varepsilon$ limits `(limits-a)`–`(limits-b)` assuming only measurability
  and $0 \le F_\infty(-\sqrt{2\varepsilon}) \le (A/\sqrt{2\pi})e^{-\varepsilon}$.
- In velocity coordinates `(HS-2)`, assuming `ContinuousOn Finf (Iio 0)` (continuity of $F_\infty$
  on $(-\infty, 0)$) is sufficient to transfer the fixed-$\varepsilon$ limits to fixed $c_z \neq 0$,
  yielding the full statement of Theorem 3.1 in `Papers/arxiv_2404_09099/Existence.lean` (`thm_exist`).

## Source & Attribution

- **Title**: *The Physisorbate-Layer Problem Arising in Kinetic Theory of Gas-Surface Interaction*
- **Author(s)**: Kazuo Aoki, Vincent Giovangigli, François Golse, Shingo Kosuge
- **Copyright**: Copyright © 2024 Kazuo Aoki, Vincent Giovangigli, François Golse, Shingo Kosuge (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.09099v1 (`arXiv:2404.09099v1`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every mathematical theorem and lemma in Section 3 of `arXiv:2404.09099` (`half-space-230831.tex`)
is proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero
`sorry`s and zero external axioms:

- **Theorem 3.1 (`thm_exist`)**: Existence, uniqueness (off the measure-zero separatrix
  $c_z^2/2 + W(\zeta) = 0$ and the potential minimum $(\zeta_{\min}, 0)$, hence a.e. for every
  $\zeta > 0$ with identical density), Maxwellian upper bound, and far-field limit as
  $\zeta \to +\infty$ for $c_z > 0$ for the half-space problem (HS-2) (and unconditionally for
  measurable $F_\infty$ in energy coordinates (HS-3); see `## Formalization Notes` for the continuity
  hypothesis on $F_\infty$ required in fixed-$c_z$ coordinates).
- **Theorem 3.2 (`thrm_exp_conv`)**: Nonnegativity, monotonicity, and strict exponential
  convergence of $\{n^k\}$ in $L^1(\mathbb{R}^+; \mathrm{d}\zeta/\tau(\zeta))$ and $\{F_\pm^k\}$
  in $L^1(\mathbb{R}^+ \times \mathbb{R}; \mathbf{1}_{\varepsilon > W(\zeta)} \mathrm{d}\varepsilon\,\mathrm{d}\zeta / (\tau(\zeta)\sqrt{2[\varepsilon - W(\zeta)]}))$
  with explicit contraction rate $0 < \mathcal{L} < 1$.
- **Lemma 1 (`lem_unique`)**: Uniqueness of Maxwellian-bounded solutions to (HS-2) and (HS-3) via
  the quadratic characteristic energy balance and Cauchy–Schwarz argument.
- **Lemma 2 (`lem_monoton`)**: Nonnegativity, monotonicity, and Maxwellian upper bounds for the
  Picard approximating sequences $\{F_\pm^k\}$ and $\{n^k\}$.

Section 4 of the paper consists of numerical finite-difference simulations and plots visualizing
the theoretical results (Figures 3–11, Table 1); Section 4.1's explicit Lennard-Jones (12, 6)
potential and exponential relaxation time are formalized in `Examples.lean` to instantiate the
main theorems on a concrete physical model.

## Module Map

All declarations live in `namespace Papers.arxiv_2404_09099` and are exported by
`Papers/arxiv_2404_09099.lean`.

- `Papers/arxiv_2404_09099/Defs.lean`: Standing structures `Potential` and `RelaxationTime`,
  turning points `ζa` and `ζb`, Maxwellians `maxwellian1D`, `energyMaxwellian`, `eqMaxwellian`,
  transport weight `μ`, attenuation factors `θ` and `θInf`, constants `ℓ`, `Kconst`, `Lrate`, and
  the solution predicates `IsSolutionHS3` and `IsSolutionHS2`.
- `Papers/arxiv_2404_09099/Attenuation.lean`: Integrability of `μ(·, ε)` near turning points and
  at infinity, semigroup/inversion/derivative/FTC properties of `θ` and `θInf`, and the explicit
  lower bound `θInf_ζa_ge_exp`: $\theta(\zeta_a(\varepsilon), \infty; \varepsilon) \ge e^{-K/\sqrt{\varepsilon}}$.
- `Papers/arxiv_2404_09099/Kernel.lean`: Integral kernels `Kplus` and `Kminus`, nonnegativity,
  normalization identities, turning-point symmetry, one-step operators `FplusStep`, `FminusStep`,
  `densityOf`, Picard iteration `nIter`, `FplusIter`, `FminusIter`, mild-form equivalence, and
  joint measurability.
- `Papers/arxiv_2404_09099/Uniqueness.lean`: Velocity-to-energy change of variables, linearity of
  (HS-3)/(HS-2), Fubini-based characteristic quadratic energy-dissipation identities, and Lemma 1
  (`lem_unique`, `lem_unique_hs3`, `lem_unique_hs3_zero`).
- `Papers/arxiv_2404_09099/Monotonicity.lean`: Lemma 2 (`lem_monoton`), monotone convergence
  limits `FplusLim`, `FminusLim`, `nLim`, fixed-point equations, fixed-$\varepsilon$ far-field
  limits (`tendsto_FminusLim_atTop`, `tendsto_FplusLim_atTop`), and (HS-3) existence
  (`isSolutionHS3_lim`).
- `Papers/arxiv_2404_09099/Existence.lean`: Unconditional (HS-3) existence and uniqueness
  (`thm_exist_HS3`), reconstructed `(ζ, c_z)` solution `FLim`, fixed-$c_z$ far-field limits under
  continuity of $F_\infty$ on $(-\infty, 0)$, Theorem 3.1 (`thm_exist`), and the discontinuous-$F_\infty$
  counterexample (`counterexample_thm_exist_discontinuous`).
- `Papers/arxiv_2404_09099/ExponentialConvergence.lean`: Inner $\zeta$-integrals and trapped-orbit
  cancellation identity, density kernel `cK`, uniform contraction bound `Upsilon` $\le$ `Lrate`,
  weighted $L^1$ recurrence, and Theorem 3.2 (`thrm_exp_conv`).
- `Papers/arxiv_2404_09099/Examples.lean`: Concrete instantiation of `Potential` on the
  Lennard-Jones (12, 6) potential $W(\zeta) = 4(\zeta^{-12} - \zeta^{-6})$ and `RelaxationTime`
  on $\tau(\zeta) = e^\zeta$ from Section 4.1, verifying joint satisfiability of `thm_exist`,
  `thrm_exp_conv`, and `counterexample_thm_exist_discontinuous`.

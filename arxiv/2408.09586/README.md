# Existence of Solutions for Fractional Optimal Control Problems with Superlinear-subcritical Controls (`arXiv:2408.09586v1`)

Lean 4 formalization of Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with Superlinear-subcritical Controls*, `arXiv:2408.09586v1` (submitted `2024-08-18`), within `namespace Papers.arxiv_2408_09586`.

## Formalization Notes

The notes below record four statement discrepancies identified while formalizing Joshua M. Siktar, *Existence of Solutions for Fractional Optimal Control Problems with Superlinear-subcritical Controls*, `arXiv:2408.09586v1` (`2024-08-18`), together with compiling counterexamples on genuine carriers in `Papers/arxiv_2408_09586/ErrataWitnesses.lean` and the amended formulations used in `Papers/arxiv_2408_09586/Defs.lean`, `Papers/arxiv_2408_09586/StateExistence.lean`, `Papers/arxiv_2408_09586/ControlClosure.lean`, and `Papers/arxiv_2408_09586/Existence.lean`, as well as a scope note on the cost functional seminorm in Corollary 4.3.

---

### Note 1: Primitive Integrand in the Nonlocal and Local Energy Functionals

- **Source location**: `arXiv:2408.09586v1`, Section 2.1 (`main.tex:440, 459`, Eqs. (2.18) and (2.22)).
- **Compiled source statement**: In `main.tex:438-441` (Eq. (2.18)) and `main.tex:457-460` (Eq. (2.22)), the nonlocal and local energy functionals whose critical points solve the weak state equations Eqs. (2.19) and (2.23) are written as
  $$J^K_g(u) := \frac{1}{2}[u]^2_{X(\Omega)} - \int_{\Omega} g(x, u(x)) u(x)\,dx, \qquad J^{\mathrm{loc}}_g(u) := \frac{1}{2}[u]^2_{H^1(\Omega)} - \int_{\Omega} g(x, u(x)) u(x)\,dx$$
  (with an extraneous trailing `dx` after $\frac{1}{2}[u]^2_{H^1(\Omega)}$ in Eq. (2.22)).
- **Note**: The Fréchet derivative of $u \mapsto \int_{\Omega} \Phi(x, u(x))\,dx$ in the direction $v$ is $\int_{\Omega} \partial_t \Phi(x, u(x)) v(x)\,dx$. Taking $\Phi(x, t) = g(x, t) t$ yields $\partial_t \Phi(x, t) = g(x, t) + t\,\partial_t g(x, t)$, which does not equal $g(x, t)$ for superlinear controls. For the Fréchet derivatives to match Eqs. (2.20), (2.19), and (2.23), the potential integrand must be the antiderivative
  $$G(x, u(x)) := \int_0^{u(x)} g(x, \tau)\,d\tau$$
  introduced in Eq. (2.15) (`main.tex:413`) and used in the Ambrosetti–Rabinowitz condition Eq. (2.16) (`main.tex:417`).
- **Counterexample and formalization**:
  - `nonlocalEnergyLiteral` and `localEnergyLiteral` in `Papers/arxiv_2408_09586/Defs.lean` record the literal expressions from Eqs. (2.18) and (2.22).
  - `erratum_energy_primitive_mismatch` in `Papers/arxiv_2408_09586/ErrataWitnesses.lean` constructs an explicit admissible control $g(x, t) = \lvert t\rvert^{q-2} t$ on $\Omega = B_1(0) \subset \mathbb{R}^3$ ($n = 3$, $s = 1/2$, $q = 5/2$, $K(x) = \lVert x\rVert^{-4}$) and a nonzero state $u \in \widetilde{X}(\mathbb{R}^3)$ for which `nonlocalEnergyLiteral g u ≠ nonlocalEnergy g u` and their directional derivatives differ.
  - `nonlocalEnergy` and `localEnergy` in `Papers/arxiv_2408_09586/Defs.lean` use `antiderivG g x (u.val x)` so that their Fréchet derivatives agree with `nonlocalEnergyFrechet` and `localEnergyFrechet`.

---

### Note 2: Uniform Threshold and Coercivity Floor for Closedness of Admissible Controls

- **Source location**: `arXiv:2408.09586v1`, Section 3.1 (`main.tex:577, 599`, Lemmas 3.1 and 3.2, referring to condition **A4** in Assumption 2.2 at `main.tex:415-418` and Assumption 2.3 at `main.tex:426`).
- **Compiled source statement**: Condition **A4** (`main.tex:415-418`) requires that *there exists* $\omega > 0$ (allowed to depend on $g$) such that for all $t \in \mathbb{R}$ with $\lvert t\rvert \ge \omega$ and all $x \in \Omega$,
  $$0 < \mu G(x, t) \le t g(x, t).$$
  Lemmas 3.1 and 3.2 state that $Z_{\mathrm{ad}}$ and $Z^{\mathrm{loc}}_{\mathrm{ad}}$ are closed subsets of $W^{1,r}(\Omega \times (-M, M))$ for every $M > 0$.
- **Note**: Because neither the threshold $\omega > 0$ nor a positive lower bound on $\mu G(x, t)$ at $\lvert t\rvert = \omega$ is uniform across the admissible class, strict positivity $0 < \mu G(x, t)$ is not preserved under limits in $W^{1,r}(\Omega \times (-M, M))$. Specifically, if $g_0(x, t) = \lvert t\rvert^{q-2} t$ satisfies Assumptions 2.2 and 2.3, then $g_k(x, t) := \frac{1}{k+1} \lvert t\rvert^{q-2} t$ belongs to $Z_{\mathrm{ad}}$ (and $Z^{\mathrm{loc}}_{\mathrm{ad}}$) for every $k \in \mathbb{N}$ with the same constants $(a_1, a_2, \mu, r, q, C)$ and $\omega = 1$, and $g_k \to 0$ in $W^{1,r}(\Omega \times (-M, M))$ and uniformly on $\Omega \times (-M, M)$ for every $M > 0$. Yet the limit $g \equiv 0$ has $G(x, t) \equiv 0$, so $0 < \mu G(x, t)$ fails for every $\omega > 0$ (consistent with Remark 4.4 at `main.tex:750`, which notes that condition **A4** precludes $0$ from being admissible).
- **Counterexample and formalization**:
  - `IsAdmissibleControl` and `IsLocalAdmissibleControl` in `Papers/arxiv_2408_09586/Defs.lean` formalize the literal existential condition from `main.tex:415-418`.
  - `erratum_literal_zad_not_closed` in `Papers/arxiv_2408_09586/ErrataWitnesses.lean` constructs $g_k(x, t) = \frac{1}{k+1} \lvert t\rvert^{q-2} t$ on $\Omega = B_1(0) \subset \mathbb{R}^3$ ($n = 3$, $s = 1/2$, $q = 5/2$, $\mu = 5/2$, $r = 5$), proving `IsAdmissibleControl Ω s a₁ a₂ μ r q C (g k)` for all $k \in \mathbb{N}$, locally uniform convergence $g_k \to 0$ on $\Omega \times (-M, M)$ for every $M > 0$, and `¬ IsAdmissibleControl Ω s a₁ a₂ μ r q C 0`.
  - `IsAdmissibleControlRepaired` and `IsLocalAdmissibleControlRepaired` in `Papers/arxiv_2408_09586/Defs.lean` fix a uniform threshold $\omega > 0$ and a uniform positive coercivity floor $c_0 > 0$ such that $c_0 \le \mu G(x, t) \le t g(x, t)$ for all $x \in \Omega$ and $\lvert t\rvert \ge \omega$. With this uniform specification, both admissible control sets are nonempty, convex, and closed under locally uniform limits (`Papers/arxiv_2408_09586/ControlClosure.lean`).

---

### Note 3: Critical-Point Equation vs. Global Energy Minimization in the Local Sequential Closedness Lemma

- **Source location**: `arXiv:2408.09586v1`, Section 3.2 (`main.tex:668-675`, Lemma 3.4, Eqs. (3.11) and (3.12)).
- **Compiled source statement**: Problem 2.5 (`main.tex:509-512`, Eq. (2.30)) defines the local admissible state-control set via the weak first-order stationarity equation
  $$\mathcal{A}^{\mathrm{loc}} := \{(u, g) \in \widetilde{H^1}(\mathbb{R}^n) \times Z^{\mathrm{loc}}_{\mathrm{ad}} \mid (J^{\mathrm{loc}}_g)'(u)(v) = 0 \quad \forall v \in \widetilde{H^1}(\mathbb{R}^n)\},$$
  parallel to Eq. (2.28) (`main.tex:497`) and Lemma 3.3 (`main.tex:608-617`). In Lemma 3.4 (`main.tex:668-675`), however, $(u_k, g_k) \in \mathcal{A}^{\mathrm{loc}}$ and $(u, g) \in \mathcal{A}^{\mathrm{loc}}$ are written as the global energy minimization inequalities
  $$J^{\mathrm{loc}}_{g_k}(u_k) \le J^{\mathrm{loc}}_{g_k}(v) \quad \forall v \in \widetilde{H^1}(\mathbb{R}^n) \qquad \text{(Eq. (3.11))},$$
  $$J^{\mathrm{loc}}_g(u) \le J^{\mathrm{loc}}_g(v) \quad \forall v \in \widetilde{H^1}(\mathbb{R}^n) \qquad \text{(Eq. (3.12))}.$$
- **Note**: Under the Ambrosetti–Rabinowitz superquadraticity condition **A4** (`main.tex:415-418`), $G(x, t)$ grows at least like $\lvert t\rvert^{\mu}$ with $\mu > 2$ for large $\lvert t\rvert$. Consequently, for any $g \in Z^{\mathrm{loc}}_{\mathrm{ad}}$ and any nonzero $\varphi \in H^1_0(\Omega)$, scaling $v = \lambda \varphi$ gives
  $$J^{\mathrm{loc}}_g(\lambda \varphi) = \frac{\lambda^2}{2}[\varphi]^2_{H^1(\Omega)} - \int_{\Omega} G(x, \lambda \varphi(x))\,dx \longrightarrow -\infty \quad (\lambda \to \infty).$$
  Thus $J^{\mathrm{loc}}_g$ is unbounded below on $H^1_0(\Omega)$ and possesses no global minimizer, making the global-minimizer hypothesis Eq. (3.11) vacuously empty for every $g_k \in Z^{\mathrm{loc}}_{\mathrm{ad}}$.
- **Counterexample and formalization**:
  - `LocalAdmissiblePairsLiteral` in `Papers/arxiv_2408_09586/Defs.lean` formalizes the literal global-minimizer predicate from Eq. (3.11).
  - `erratum_local_lsc_global_min_vacuous` in `Papers/arxiv_2408_09586/ErrataWitnesses.lean` proves on $\Omega = B_1(0) \subset \mathbb{R}^3$ ($n = 3$, $q = 5/2$, $\mu = 5/2$, $r = 5$) that for every $g$ satisfying `IsLocalAdmissibleControl Ω a₁ a₂ μ r q C g` and every $u \in H^1_0(\Omega)$, there exists $v \in H^1_0(\Omega)$ with `localEnergy g v < localEnergy g u`, so `LocalAdmissiblePairsLiteral Ω a₁ a₂ μ r q C = ∅`.
  - `LocalAdmissiblePairs` in `Papers/arxiv_2408_09586/Defs.lean` defines $\mathcal{A}^{\mathrm{loc}}$ via the weak critical-point condition `∀ v : H1ZeroSpace Ω, localEnergyFrechet p.2 p.1 v = 0` (Eq. (2.30)), and `localAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak` in `Papers/arxiv_2408_09586/ControlClosure.lean` proves sequential closedness of `LocalAdmissiblePairs` under locally uniform convergence of controls and weak convergence of states in $H^1_0(\Omega)$.

---

### Note 4: Non-Closedness of Condition `A3` ($\lim_{t \to 0} g(x, t)/t = 0$) in Lemmas 3.1 and 3.2

- **Source location**: `arXiv:2408.09586v1`, Section 3.1 (`main.tex:590, 603`, Lemmas 3.1 and 3.2, Eq. (3.2), referring to condition **A3** in Assumption 2.2 at `main.tex:413-414` and Assumption 2.3 at `main.tex:426`).
- **Compiled source statement**: Condition **A3** (`main.tex:413-414`) requires $\lim_{t \to 0} g(x, t)/t = 0$ uniformly in $x \in \Omega$: for every $\varepsilon > 0$ there exists $\delta > 0$ (depending on $g$ and $\varepsilon$) such that $\lvert g(x, t)/t\rvert < \varepsilon$ whenever $x \in \Omega$ and $0 < \lvert t\rvert < \delta$. In Lemmas 3.1 and 3.2, the proof applies a Moore–Osgood limit interchange (Eq. (3.2)) to conclude from locally uniform convergence $g_k \to g$ on $\Omega \times (-M, M)$ ($r > n + 1$) that
  $$\lim_{t \to 0} \frac{g(x, t)}{t} = \lim_{t \to 0} \lim_{k \to \infty} \frac{g_k(x, t)}{t} = \lim_{k \to \infty} \lim_{t \to 0} \frac{g_k(x, t)}{t} = 0.$$
- **Note**: Because the modulus $\delta(\varepsilon) > 0$ in **A3** is allowed to shrink as $k \to \infty$, locally uniform convergence $g_k \to g$ on $\Omega \times (-M, M)$ does not commute with the limit $t \to 0$. On $\Omega = B_1(0) \subset \mathbb{R}^3$ ($n = 3$, $s = 1/2$, $q = 5/2$, $r = 5$, $\mu = 9/4$, $a_1 = 1$, $a_2 = 11$), the sequence
  $$g_k(x, t) := \frac{(k+1)^2 t^3}{1 + (k+1)^2 t^2} + 10\lvert t\rvert^{1/2} t$$
  satisfies **A1**–**A4** for every $k \in \mathbb{N}$ (including fixed Ambrosetti–Rabinowitz constants $\omega_0 = 4$ and $c_0 = 1$, since $g_k(x, t)/t = O((k+1)^2 t^2)$ as $t \to 0$) and converges strongly in $W^{1,5}(B_1(0) \times (-M, M))$ and uniformly on $B_1(0) \times (-M, M)$ for every $M > 0$ to $g_\infty(x, t) := t + 10\lvert t\rvert^{1/2} t$. Yet $\lim_{t \to 0} g_\infty(x, t)/t = 1 \ne 0$, violating **A3**.
- **Counterexample and formalization**:
  - `erratum_a3_not_closed` in `Papers/arxiv_2408_09586/ErrataWitnesses.lean` constructs $g_k$ and $g_\infty$ on $\Omega = B_1(0) \subset \mathbb{R}^3$, proving `IsAdmissibleControl` and `IsLocalAdmissibleControl` for every $g_k$, strong $W^{1,5}(B_1(0) \times (-M, M))$ and locally uniform convergence $g_k \to g_\infty$ for every $M > 0$, and failure of `IsAdmissibleControl`, `IsLocalAdmissibleControl`, `IsAdmissibleControlRepaired`, and `IsLocalAdmissibleControlRepaired` on $g_\infty$.
  - In `Papers/arxiv_2408_09586/ControlClosure.lean`, `isAdmissibleControlRepaired_closed_uniform` and `isLocalAdmissibleControlRepaired_closed_uniform` establish closedness of the repaired admissible control classes with respect to a uniform small-$t$ modulus $\delta : \mathbb{R} \to \mathbb{R}$ (`∀ ε > 0, 0 < δ ε ∧ ∀ x ∈ Ω, ∀ t ≠ 0, |t| < δ ε → |g x t / t| < ε`) alongside the uniform Ambrosetti–Rabinowitz constants $(\omega_0, c_0)$ (`IsAdmissibleControlRepaired`, `IsLocalAdmissibleControlRepaired` in `Papers/arxiv_2408_09586/Defs.lean`), while `isAdmissibleControlRepaired_closed_weak` and `isLocalAdmissibleControlRepaired_closed_weak` establish closedness in $W^{1,r}(\Omega \times (-M, M))$ via compact Morrey embedding into $C^0(\overline{\Omega \times (-M, M)})$. (In addition, the quantifier $\forall M > 0$ on the cylinder norm bound $\lVert g\rVert_{W^{1,r}(\Omega \times (-M, M))} \le C(M)$ in Assumption 2.2, condition **A1**, is carried explicitly across `Defs.lean`, `ControlClosure.lean`, and `Existence.lean`.)

---

### Note 5: Cost Functional Seminorm in Corollary 4.3 (Fractional Kernel)

- **Source location**: `arXiv:2408.09586v1`, Section 4.2, Corollary 4.3.
- **Formalization note**: Corollary 4.3 specializes Theorem 4.1 to the fractional kernel $K_s(x) = \lvert x\rvert^{-(n+2s)}$ and states parenthetically that $X(\Omega)$ is replaced by $H^s(\Omega)$ in the cost functional Eq. (2.25). In `Papers/arxiv_2408_09586/Existence.lean`, `exists_minimizer_fractionalKernel` specializes Theorem 4.1 to `fractionalKernel n s` and proves that the optimal state satisfies $\overline{u_s} \in H^s(\Omega)$ (`u_bar.val ∈ HsSpace Ω s`), while retaining `nonlocalCost`—which uses the $X(\Omega)$ seminorm over $Q = (\Omega \times \mathbb{R}^n) \cup (\mathbb{R}^n \times \Omega)$ with kernel $K_s$—rather than replacing $X(\Omega)$ with the $H^s(\Omega)$ seminorm over $\Omega \times \Omega$ in the cost functional.

## Source & Attribution

- **Title**: *Existence of Solutions for Fractional Optimal Control Problems with Superlinear-subcritical Controls*
- **Author(s)**: Joshua M. Siktar
- **Copyright**: Copyright © 2024 Joshua M. Siktar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.09586 (`arXiv:2408.09586`); arXiv math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, function spaces, assumptions, lemmas, propositions, main existence theorems, corollary, and remarks in Sections 2–4 of `arXiv:2408.09586v1` (`2024-08-18`; Section 1 is an expository introduction and literature survey). All declarations are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Four statement discrepancies in `arXiv:2408.09586v1`—concerning the primitive $G(x, u(x))$ in the Euler–Lagrange energies, a uniform threshold and coercivity floor in the Ambrosetti–Rabinowitz condition **A4**, the first-order critical-point formulation in the local sequential closedness lemma, and a uniform small-$t$ modulus in condition **A3** for closedness of the admissible control classes—together with a note on the $X(\Omega)$ seminorm retained in `exists_minimizer_fractionalKernel` (Corollary 4.3), are documented in detail and accompanied by compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2408.09586v1`) | Source Items | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Section 2.1 (`Notation`) | Assumptions 2.1–2.3 (`K1`–`K3`, `A1`–`A4`), nonlocal operator $\mathcal{L}_K$, spaces $H^s(\Omega)$, $\widetilde{H^s}(\mathbb{R}^n)$, $X(\Omega)$, $\widetilde{X}(\mathbb{R}^n)$, $H^1(\Omega)$, $\widetilde{H^1}(\mathbb{R}^n)$, admissible controls $Z_{\mathrm{ad}}$, $Z^{\mathrm{loc}}_{\mathrm{ad}}$, energies $J^K_g$, $J^{\mathrm{loc}}_g$, Fréchet derivatives, costs $I_s$, $I_{\mathrm{loc}}$ | `Papers/arxiv_2408_09586/Defs.lean` | `IsAdmissibleKernel`, `nonlocalOperator`, `HsSpace`, `HsZeroSpace`, `XSpace`, `XZeroSpace`, `H1Space`, `H1ZeroSpace`, `antiderivG`, `IsAdmissibleControlRepaired`, `IsLocalAdmissibleControlRepaired`, `nonlocalEnergy`, `localEnergy`, `nonlocalEnergyFrechet`, `localEnergyFrechet`, `nonlocalCost`, `localCost` |
| Section 2.2 (`Problem Statements`) | Problems 2.4–2.5, admissible state-control sets $\mathcal{A}$ and $\mathcal{A}^{\mathrm{loc}}$ | `Papers/arxiv_2408_09586/Defs.lean` | `NonlocalAdmissiblePairs`, `LocalAdmissiblePairs`, `LocalAdmissiblePairsLiteral` |
| Section 2.3 (`Preliminaries`) | Lemma 2.6 (`P1`–`P3` embeddings), Propositions 2.7–2.8 (Mountain Pass existence of nontrivial nonlocal and local states) | `Papers/arxiv_2408_09586/StateExistence.lean` | Embeddings and nontrivial state existence theorems for `IsAdmissibleControlRepaired` and `IsLocalAdmissibleControlRepaired` |
| Section 3.1 (`Construction of Admissible Set of Controls`) | Nonemptiness of $Z_{\mathrm{ad}}$ and $Z^{\mathrm{loc}}_{\mathrm{ad}}$ via $a(x)\lvert t\rvert^{q-2}t$, Lemmas 3.1–3.2 (convexity and closedness in $W^{1,r}(\Omega \times (-M, M))$) | `Papers/arxiv_2408_09586/ControlClosure.lean` | Nonemptiness, convexity, and sequential closedness of `IsAdmissibleControlRepaired` and `IsLocalAdmissibleControlRepaired` |
| Section 3.2 (`Preserving Admissibility in the Limit`) | Lemmas 3.3–3.4 (sequential closedness of $\mathcal{A}$ and $\mathcal{A}^{\mathrm{loc}}$ under locally uniform control convergence and weak state convergence) | `Papers/arxiv_2408_09586/ControlClosure.lean` | `nonlocalAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak`, `localAdmissiblePairs_closed_of_tendstoUniformlyOn_of_weak` |
| Section 4.1 (`Main Existence Results`) | Theorems 4.1–4.2 (existence of optimal state-control pairs for the nonlocal and local control problems) | `Papers/arxiv_2408_09586/Existence.lean` | Existence of minimizers in `NonlocalAdmissiblePairs` for `nonlocalCost` and in `LocalAdmissiblePairs` for `localCost` |
| Section 4.2 (`Discussion`) | Corollary 4.3 (fractional Laplacian kernel $K_s(x) = \lvert x\rvert^{-(n+2s)}$; retains `nonlocalCost` over $Q$ while proving $\overline{u_s} \in H^s(\Omega)$), Remarks 4.4–4.6 (compliance reformulation, lower-order perturbations, non-coercivity of $L^2$-only tracking cost) | `Papers/arxiv_2408_09586/Existence.lean` | `exists_minimizer_fractionalKernel`, `nonlocalCost_eq_compliance_of_zero_des`, `localCost_eq_compliance_of_zero_des`, `compliance_zero_penalty_min_zero`, `local_compliance_zero_penalty_min_zero`, `perturbedNonlocalEnergy_and_frechet_eq`, `nonlocal_state_superquadratic_scaling` |
| Joint Non-Vacuity Witness | Simultaneous satisfiability of all hypotheses of Theorems 4.1–4.2 and Corollary 4.3 on $B_1(0) \subset \mathbb{R}^3$ | `Papers/arxiv_2408_09586/JointWitness.lean` | `exists_ball3_admissible_control`, `exists_nonlocal_joint_witness_ball3`, `exists_local_zero_witness_ball3`, `exists_local_nontrivial_witness_ball3`, `exists_local_minimizer_witness_ball3` |
| Discrepancy Counterexamples | Compiled discrepancies in Eqs. (2.18)/(2.22), Lemmas 3.1–3.2 (`A4` and `A3`), and Lemma 3.4 | `Papers/arxiv_2408_09586/ErrataWitnesses.lean` | `erratum_energy_primitive_mismatch`, `erratum_literal_zad_not_closed`, `erratum_local_lsc_global_min_vacuous`, `erratum_a3_not_closed` |
| Top-Level Export | Unified export of all definitions, main theorems, joint witness, and discrepancy witnesses | `Papers/arxiv_2408_09586.lean` | Public re-exports of `Defs`, `StateExistence`, `ControlClosure`, `Existence`, `JointWitness`, and `ErrataWitnesses` |

## Supporting Mathematical Infrastructure

The formalization builds on reusable Sobolev and variational analysis modules in `PaperLib` and `TauCeti`:

- `PaperLib.Analysis.Sobolev.CylinderMorrey`: Morrey-type supremum and Hölder estimates on product cylinders $\Omega \times (-M, M)$ for $r > n + 1$.
- `PaperLib.Analysis.Sobolev.FractionalExtension` and `PaperLib.Analysis.Sobolev.FractionalRellich`: fractional Gagliardo spaces $W^{s,p}(\Omega)$, zero-extension properties, and compact Rellich embeddings.
- `PaperLib.Analysis.PDE.NemytskiiPotential` and `PaperLib.Analysis.PDE.NemytskiiMountainPass`: Carathéodory/Nemytskii continuity, Ambrosetti–Rabinowitz primitives, and Mountain Pass critical-point existence.
- `TauCeti.Analysis.Sobolev.W1p.Zero`: first-order Sobolev spaces $W^{1,p}(\Omega)$ and $W^{1,p}_0(\Omega)$.

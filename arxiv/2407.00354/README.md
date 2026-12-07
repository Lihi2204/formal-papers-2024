# Formalization of arXiv:2407.00354 — *On selection dynamics for a nonlocal phenotype-structured model*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On selection dynamics for a nonlocal phenotype-structured model*
- **Author(s)**: Shen Bian and Jiale Bu
- **Source**: https://arxiv.org/abs/2407.00354
- **Source Paper License**: CC0-1.0 (https://creativecommons.org/publicdomain/zero/1.0/)
- **Copyright**: Dedicated to the public domain under CC0-1.0.
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source work. No endorsement by or affiliation with the original authors or copyright holders is implied.

- **Paper**: Shen Bian and Jiale Bu, *On selection dynamics for a nonlocal phenotype-structured model*, *Comptes Rendus. Mathématique* (2025), DOI `10.5802/crmath.696` ([arXiv:2407.00354v1](https://arxiv.org/abs/2407.00354))
- **Source**: `main.tex`
- **Root umbrella**: `Papers/arxiv-2407.00354.lean` (`Papers.arxiv_2407_00354`)
- **Layer 1 & Layer 2 foundations reused**:
  - `Mathlib` Lebesgue/Borel measure theory, `FiniteMeasure ℝ` weak convergence, `MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`, parametric differentiation under the integral, interval integrals, and Banach contraction mapping.
  - `TauCeti.Analysis.ODE.Gronwall` (`TauCeti.le_mul_exp_of_le_add_mul_integral` for $L^1$ uniqueness).
  - No new Layer 3 `PaperLib` modules were required.
- **Verification**: `0` errors, `0` warnings, `0` `sorry`s, standard Lean axioms (`[propext, Classical.choice, Quot.sound]`, zero `megatheorem`s).

## Mathematical Overview & Highlights

1. **Canonical Carriers, Solution Predicate & Lyapunov Functions (`Defs.lean`)**:
   - Models phenotypic densities in $C(\mathbb{R}_+; L^1(\mathbb{R}))$ with $t = 0$ pointwise trace, right continuity at $t = 0$, and $t > 0$ pointwise ODE differentiation via `Papers.arxiv_2407_00354.IsSelectionSolution`, backed by genuine Borel `FiniteMeasure ℝ` carriers (`densityMeasure`, `densityFiniteMeasure`, `scaledDiracFiniteMeasure`, `solFiniteMeasure`) and equational `@[simp]` / `_def` APIs.
   - Defines nonlocal fitness `fitness b d c₀ x r = b x / (1 + c₀ * r) - d x * r`, total mass `totalMass`, Lyapunov auxiliaries `lyapunovP`, `lyapunovQ`, `lyapunovPhi` with `r * P'(r) + P(r) = Q(r)`, and the unique nonnegative quadratic root `posQuadRoot`.
   - Proves topological support characterization `(densityMeasure f).support = closure {x | 0 < f x}` (`support_densityMeasure_eq_closure`) when `{x | 0 < f x}` is open.
2. **Global Well-Posedness & Semi-Explicit Representation (`WellPosedness.lean`)**:
   - Proves the semi-explicit exponential representation (`semiExplicit_formula`, `semiExplicit_formula_split`), conservation of positivity `{x | 0 < u t x} = {x | 0 < u₀ x}` (`support_conservation`), and differentiation under the integral (`hasDerivAt_integral_mul`, `hasDerivAt_totalMass`).
   - Proves global uniqueness (`selectionSolution_unique` via `TauCeti` integral Gronwall) and constructs the unique global solution on $[0, \infty)$ by iterated Banach contraction mappings on $C([0, N], \mathbb{R})$ (`exists_selectionSolution`, `existsUnique_selectionSolution`, `existsUnique_selectionSolution_of_assume1`).
3. **A Priori Mass Bounds & Lyapunov Convergence (`Lyapunov.lean`)**:
   - Formalizes Lemma 1 (`tendsto_of_hasDerivAt_of_integrableOn_deriv`).
   - Proves uniform positive mass persistence `min r_m ρ(0) ≤ totalMass u t ≤ max r_M ρ(0)` (`totalMass_mem_Icc`, Equation (9), Step 1) via a supremum-escape mean-value argument using the positive quadratic roots $r_m, r_M > 0$.
   - Formalizes Steps 2–3 (`exists_tendsto_totalMass`): monotonicity and $L^1$ dissipation of the first Lyapunov functional $\int (b/d - P(\rho)) u\,dx$, $L^1(\mathbb{R}_+)$ integrability of the derivative of the second Lyapunov functional $\int (b/d - Q(\rho))^2 u\,dx$, Cauchy convergence of `lyapunovPhi (totalMass u t)`, uniform coercivity of $\Phi$, and existence of $\rho^* \in [\rho_m, \rho_M]$ with $\rho(t) \to \rho^*$ and $\int |b/d - Q(\rho^*)| u\,dx \to 0$.
4. **Selection Principle, Boundary Concentration & Blowup (`Asymptotics.lean`)**:
   - Establishes Theorem 2 (`asymptoticBehaviour`, Equations (9) and (12)): equilibrium identification $\rho^* = \bar{\rho}$ (Step 4), tightness and weak convergence `solFiniteMeasure hu t → scaledDiracFiniteMeasure barRho barX` in `FiniteMeasure ℝ` on bounded and unbounded supports under the tail-decay assumption (6) (Steps 5–6), and pointwise extinction `u t x → 0` for $x \in \mathrm{supp}(u_0\,dx) \setminus \{\bar{x}\}$.
   - Specializes to open positivity domains (`asymptoticBehaviour_of_open_pos_closure`, pointwise decay for every $x \ne \bar{x}$) and formalizes Remark 3 (`boundary_concentration`) together with infinite-time $L^\infty$ blowup inside punctured neighborhoods (`blowup_near_peak`), failure of uniform convergence (`not_tendstoUniformlyOn_of_dirac_concentration`), and `boundary_blowup` (Abstract, Item (iii), Remark 3).
5. **Joint Intended-Domain Non-Vacuity Witnesses & Formalization notes Disproofs (`Counterexamples.lean`)**:
   - Exhibits three concrete genuine PDE solutions via `existsUnique_selectionSolution_of_assume1` verifying every main-theorem hypothesis simultaneously: `witness_interior_peak` ($\Omega = (-1, 1)$, peak at $0 \in \Omega$), `witness_boundary_peak` ($\Omega = (0, 1)$, boundary peak at $0 \in \partial\Omega$, mass saturation, everywhere pointwise extinction, near-boundary blowup), and `witness_unbounded_support` ($\mathrm{supp}(u_0\,dx) = \mathbb{R}$, non-trivially verifying the tail-decay assumption (6)).
   - Proves seven compiling counterexamples refuting the literal source discrepancies documented in `## Formalization Notes`.

## Source-to-Lean Correspondence

| Paper Item (`main.tex`) | Lean Module(s) | Key Declarations |
|:--- |:--- |:--- |
| Sec. 1–2, Eqs. (1), (2), (3), (5), (17), (9) setup (lines 128–135, 168–195, 208–211, 241–247) | `Defs.lean` | `fitness`, `totalMass`, `lyapunovP`, `lyapunovQ`, `lyapunovPhi`, `posQuadRoot`, `densityMeasure`, `densityFiniteMeasure`, `scaledDiracFiniteMeasure`, `IsSelectionSolution`, `solFiniteMeasure`, `support_densityMeasure_eq_closure` |
| Sec. 1–2, Item (i), Eq. (1) well-posedness, Eq. (7) support conservation, Eq. (13) (lines 128–135, 140, 192–195, 221–223, 326–329) | `WellPosedness.lean` | `semiExplicit_formula`, `semiExplicit_formula_split`, `support_conservation`, `solution_le_exp_mul`, `hasDerivAt_integral_mul`, `hasDerivAt_totalMass`, `selectionSolution_unique`, `exists_selectionSolution`, `existsUnique_selectionSolution`, `existsUnique_selectionSolution_of_assume1` |
| Sec. 2, Lemma 1 (lines 156–160; note the second lemma in lines 161–165 is inside `\iffalse`) | `Lyapunov.lean` | `tendsto_of_hasDerivAt_of_integrableOn_deriv` |
| Sec. 2, Theorem 2 Step 1 (Eqs. (9), (14)–(16), lines 204–211, 220–238) | `Lyapunov.lean` | `totalMass_mem_Icc` |
| Sec. 2, Theorem 2 Steps 2–3 (Eqs. (18)–(29), lines 240–310) | `Lyapunov.lean` | `assume1_ratio_props`, `exists_tendsto_totalMass` |
| Sec. 2, Theorem 2 Steps 4–6, Eqs. (4), (6), (8), (9), (12), Item (ii) (lines 141, 180–216, 312–345) | `Asymptotics.lean` | `asymptoticBehaviour`, `asymptoticBehaviour_of_open_pos_closure`, `blowup_near_peak`, `not_tendstoUniformlyOn_of_dirac_concentration` |
| Abstract, Item (iii), Sec. 2 Remark 3 (lines 120, 142, 347–349) | `Asymptotics.lean` | `boundary_concentration`, `boundary_blowup` |
| Intended-domain witnesses & Formalization notes 1a–1c, 2a–2c, 3 disproofs | `Counterexamples.lean` | `witness_interior_peak`, `witness_boundary_peak`, `witness_unbounded_support`, `erratum_measure_zero_spike`, `erratum_boundary_tie_continuous_open`, `erratum_remark_th2_open_boundary_empty`, `erratum_negative_barRho_false`, `erratum_negative_rM_false`, `erratum_negative_rm_false`, `erratum_step6_not_uniform_convergence` |

## Formalization Notes

All differences from the source statements found in `main.tex` (*On selection
dynamics for a nonlocal phenotype-structured model*, Shen Bian and Jiale Bu) are documented below:
(1) exact source location, (2) mathematical explanation of
the counterexample, (3) compiling Lean 4 counterexample satisfying all remaining original
hypotheses, and (4) sharp amended theorem(s).

*(Source note: the commented-out lemma at `main.tex` lines 161–165 lies inside `\iffalse ... \fi`
and is commented out in the original LaTeX manuscript, while `main.tex` line 125 contains a minor
prose omission `"denoted by ."`.)*

---

### 1a. Literal $\Omega = \{x \in \mathbb{R} \mid u_0(x) > 0\}$ in assumption (4) and measure-zero spikes (Section 2, lines 169, 180–182, 198–215)

1. **Source location**: `main.tex`, Section 2, definition of
   $\Omega := \{x \in \mathbb{R} \mid u_0(x) > 0\}$ (line 169), strict-peak assumption (4)
   (lines 180–182), and Theorem 2 / Equation (12) (lines 198–215).
2. **Counterexample explanation**: Because the PDE solution satisfies
   $u(x, t) = u_0(x) \exp(\int_0^t G(x, \rho(s))\,ds)$ and $\rho(t) = \int_{\mathbb{R}} u(x, t)\,dx$
   depends on $u_0$ only up to Lebesgue almost-everywhere equality, altering $u_0$ on a set of
   Lebesgue measure zero leaves $\rho(t)$ and the Borel measure $u(t)\,dx$ completely unchanged
   while shifting the pointwise strict maximum of $b/d$ over $\{x \mid u_0(x) > 0\}$. Explicitly,
   taking `stdBirth` $b(x) = 2 + (1 + x^2)^{-1}$, `stdDeath` $d(x) = 1$, and `spikeInit`
   $u_0 = \mathbf{1}_{\{0\} \cup (1, 2)}$, all boundedness/positivity hypotheses (3), (8), (5), and (6)
   hold and $b/d$ attains a unique
   strict maximum $3$ over $\{x \mid u_0(x) > 0\} = \{0\} \cup (1, 2)$ at $\bar{x} = 0$, giving
   positive root $\bar{\rho} = \frac{-1 + \sqrt{13}}{2}$. However, $u_0 = \mathbf{1}_{(1, 2)}$ a.e.,
   so the genuine selection solution concentrates at $1 \in \overline{(1, 2)}$ (`b(1)/d(1) = 5/2`)
   with $\rho(t) \to \frac{-1 + \sqrt{11}}{2} \ne \frac{-1 + \sqrt{13}}{2}$ and
   $u(t)\,dx \rightharpoonup \frac{-1 + \sqrt{11}}{2} \delta_1 \ne \frac{-1 + \sqrt{13}}{2} \delta_0$.
   Replacing $\{x \mid u_0(x) > 0\}$ in assumption (4) by the measure-theoretic topological
   support `(densityMeasure u₀).support` repairs Theorem 2.
3. **Compiling Lean counterexample** (`Papers/arxiv-2407.00354/Counterexamples.lean`):
   - `Papers.arxiv_2407_00354.erratum_measure_zero_spike`
4. **Sharp amended theorem** (`Papers/arxiv-2407.00354/Asymptotics.lean`):
   - `Papers.arxiv_2407_00354.asymptoticBehaviour`

---

### 1b. Boundary ties for continuous compactly supported $u_0$ with open bounded $\Omega = (0, 1)$ under literal assumption (4) on $\Omega$ (Section 2, lines 180–182, 198–215)

1. **Source location**: `main.tex`, Section 2, strict-peak assumption (4)
   (lines 180–182) and Theorem 2 / Equation (12) (lines 198–215).
2. **Counterexample explanation**: Even when $u_0 \in C_c(\mathbb{R})$ has no measure-zero spikes
   and $\Omega = \{x \mid u_0(x) > 0\} = (0, 1)$ is bounded and open (say
   `boundaryPeakInit` $u_0(x) = \max(0, x(1 - x))$), maximizing $b/d$ only over $\Omega$ fails if a
   boundary point in $\partial \Omega$ ties the interior maximum and is locally flatter, capturing the
   long-time mass. Explicitly, take `stdDeath` $d(x) = 1$ and `boundaryTieBirth`
   $$b(x) = \max\bigl(2,\ \max(3 - 1024 x^4,\ 3 - |x - 1/2|)\bigr).$$
   Then $b \in C(\mathbb{R})$ with $1 < b(x) < 4$, on $\Omega = (0, 1)$ the ratio $b/d$ attains its
   unique strict maximum $3$ at $\bar{x} = 1/2 \in \Omega$ with $\bar{\rho} = \frac{-1 + \sqrt{13}}{2}$,
   and $\rho(0) > 0$. Yet near the boundary tie $b(0) = 3$, the quartic flatness $3 - 1024 x^4$
   outgrows the linear cusp $3 - |x - 1/2|$ around $1/2$: along arbitrarily large times $t_k \to \infty$,
   $\int_{1/4}^{3/4} u(t_k, x)\,dx \to 0$, giving a counterexample to $u(t)\,dx \rightharpoonup \bar{\rho} \delta_{1/2}$.
   Requiring strict maximization of $b/d$ over `(densityMeasure u₀).support` — equivalently over
   `closure Ω` when $\Omega = \{x \mid u_0(x) > 0\}$ is open — repairs Theorem 2.
3. **Compiling Lean counterexample** (`Papers/arxiv-2407.00354/Counterexamples.lean`):
   - `Papers.arxiv_2407_00354.erratum_boundary_tie_continuous_open`
4. **Sharp amended theorems** (`Papers/arxiv-2407.00354/Asymptotics.lean`):
   - `Papers.arxiv_2407_00354.asymptoticBehaviour`
   - `Papers.arxiv_2407_00354.asymptoticBehaviour_of_open_pos_closure`

---

### 1c. Vacuous open-domain boundary condition in Remark 3 (Section 2, line 348)

1. **Source location**: `main.tex`, Section 2, Remark 3
   (line 348: *"If the unique maximum point of the function $\frac{b(x)}{d(x)}$ in $\Omega$ (we
   denote it as $\bar{x}$) belongs to the boundary $\partial \Omega$, the[n] the solution to
   (1) converges to a half delta function with a mass of $\bar{\rho}$."*).
2. **Counterexample explanation**: For any open positivity domain $\Omega = \{x \mid u_0(x) > 0\}$
   (for instance whenever $u_0$ is continuous), $\Omega \cap \partial\Omega = \emptyset$, so no point
   $\bar{x}$ can simultaneously lie in $\Omega$ and in $\partial\Omega$. (Likewise, the limit in the
   Borel weak topology of `FiniteMeasure ℝ` is the full point mass $\bar{\rho}\,\delta_{\bar{x}}$ at
   $\bar{x} \in \partial\Omega$, while all mass $\bar{\rho}$ concentrates on
   $\Omega \cap B(\bar{x}, \delta)$ for every $\delta > 0$.) The sharp amended formulation maximizes
   $b/d$ on $\overline{\Omega}$ (`closure Ω`) with $\bar{x} \in \partial\Omega$ (`frontier Ω`), and is
   realized non-vacuously by `witness_boundary_peak`.
3. **Compiling Lean counterexample** (`Papers/arxiv-2407.00354/Counterexamples.lean`):
   - `Papers.arxiv_2407_00354.erratum_remark_th2_open_boundary_empty`
4. **Sharp amended theorems** (`Papers/arxiv-2407.00354/Asymptotics.lean`):
   - `Papers.arxiv_2407_00354.boundary_concentration`
   - `Papers.arxiv_2407_00354.boundary_blowup`

---

### 2a–2c. Unconstrained quadratic equations for $\bar{\rho}, r_M, r_m$ in (5) and (9) admit negative roots (Section 2, lines 183–186, 204–211, 317)

1. **Source location**: `main.tex`, Section 2, equilibrium equation (5)
   (lines 183–186), Theorem 2 mass bounds (9) (lines 204–211), and Step 4
   (line 317).
2. **Counterexample explanation**: For every $c > 0$, the quadratic equation $r(1 + r) = c$ has both
   the positive root `posQuadRoot c` $= (-1 + \sqrt{1 + 4c})/2 > 0$ and a negative root
   $r_- = (-1 - \sqrt{1 + 4c})/2 < 0$, yet (5) and (9) omit positivity:
   - **Formalization note 2a ($\bar{\rho} < 0$)**: For `stdBirth`, `stdDeath`, `scaledInteriorInit` ($u_0 = \frac{1}{100}\max(0, (1+x)(1-x))$), $\bar{\rho}_- = (-1 - \sqrt{13})/2$ satisfies $\bar{\rho}_-(1 + \bar{\rho}_-) = b(0)/d(0) = 3$, yet $\rho(t) \ge 0$ prevents $\rho(t) \to \bar{\rho}_-$.
   - **Formalization note 2b ($r_M < 0$)**: For the same solution (`b_M = 4`, `d_m = 1/2`), choosing the negative root $r_M = (-1 - \sqrt{33})/2 < 0$ solving $r_M(1 + r_M) = 8$ makes $\max(r_M, \rho(0)) = \rho(0) \le 1/50 < \frac{-1+\sqrt{13}}{2} = \lim_{t\to\infty}\rho(t)$, falsifying the upper bound $\rho(t) \le \max(r_M, \rho(0))$ in (9).
   - **Formalization note 2c ($r_m < 0$)**: Choosing $r_m = (-1 - \sqrt{3})/2 < 0$ solving $r_m(1 + r_m) = 1/2$ forces $\rho_m = \min(r_m, \rho(0)) = r_m < 0$ for all $\rho_0$, violating $0 < \rho_m$ needed in Step 4 (`main.tex:317`).
   Requiring $0 < r_m$, $0 < r_M$, and $0 < \bar{\rho}$ (canonicalized by `posQuadRoot`) repairs Steps 1 and 4 and Theorem 2.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2407.00354/Counterexamples.lean`):
   - `Papers.arxiv_2407_00354.erratum_negative_barRho_false`
   - `Papers.arxiv_2407_00354.erratum_negative_rM_false`
   - `Papers.arxiv_2407_00354.erratum_negative_rm_false`
4. **Sharp amended theorems** (`Papers/arxiv-2407.00354/Lyapunov.lean`, `Papers/arxiv-2407.00354/Asymptotics.lean`):
   - `Papers.arxiv_2407_00354.totalMass_mem_Icc`
   - `Papers.arxiv_2407_00354.asymptoticBehaviour`
   - `Papers.arxiv_2407_00354.asymptoticBehaviour_of_open_pos_closure`

---

### 3. Step 6 uniform convergence claim (Section 2, Step 6, lines 340–343)

1. **Source location**: `main.tex`, Section 2, proof of Theorem 2,
   Step 6 (lines 340–343: *"Therefore the family $u(x, t)$ converges uniformly. Indeed,
   for $x \neq \bar{x}$, we have $\frac{b(x)}{d(x)} < \frac{b(\bar{x})}{d(\bar{x})}$ and thus
   $u(x, t) \to 0$, as $t \to \infty$."*).
2. **Counterexample explanation**: Whenever $u(t)\,dx \rightharpoonup \bar{\rho}\,\delta_{\bar{x}}$
   weakly with $\bar{\rho} > 0$, testing against continuous tent functions around $\bar{x}$ of
   shrinking width $\delta' = \min(\delta/2, \bar{\rho}/(4 M_0))$ shows that for every $\delta > 0$
   and $M \in \mathbb{R}$, eventually $\sup_{x \in B(\bar{x}, \delta) \setminus \{\bar{x}\}} u(t, x) > M$.
   Because $u(t, x) \to 0$ pointwise on $B(\bar{x}, \delta) \setminus \{\bar{x}\}$, uniform
   convergence fails not only on $\mathbb{R}$ (where $u(t, \bar{x}) \to \infty$ if $u_0(\bar{x}) > 0$)
   but also on the punctured domain $\mathbb{R} \setminus \{\bar{x}\}$, for every Dirac-concentrating
   solution including `witness_interior_peak`. The true conclusion proved by lines 340–343 is
   pointwise extinction $u(t, x) \to 0$ for every $x \in \mathrm{supp}(u_0\,dx) \setminus \{\bar{x}\}$
   (and all $x \ne \bar{x}$ when $\{x \mid u_0(x) > 0\}$ is open), together with near-peak $L^\infty$
   blowup.
3. **Compiling Lean counterexample** (`Papers/arxiv-2407.00354/Counterexamples.lean`):
   - `Papers.arxiv_2407_00354.erratum_step6_not_uniform_convergence`
4. **Sharp amended theorems** (`Papers/arxiv-2407.00354/Asymptotics.lean`):
   - `Papers.arxiv_2407_00354.asymptoticBehaviour`
   - `Papers.arxiv_2407_00354.asymptoticBehaviour_of_open_pos_closure`
   - `Papers.arxiv_2407_00354.blowup_near_peak`
   - `Papers.arxiv_2407_00354.not_tendstoUniformlyOn_of_dirac_concentration`
   - `Papers.arxiv_2407_00354.boundary_blowup`

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2407.00354/Defs.lean` | 558 |
| `Papers/arxiv-2407.00354/WellPosedness.lean` | 1,086 |
| `Papers/arxiv-2407.00354/Lyapunov.lean` | 1,301 |
| `Papers/arxiv-2407.00354/Asymptotics.lean` | 969 |
| `Papers/arxiv-2407.00354/Counterexamples.lean` | 1,158 |
| `Papers/arxiv-2407.00354.lean` | 79 |
| **Total (`Papers/arxiv-2407.00354*`)** | **5,151** |

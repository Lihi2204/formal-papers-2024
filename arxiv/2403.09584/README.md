# Functions Analytic at Infinity and Normality (`arXiv:2403.09584v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2403_09584`.

## Formalization Notes

This section records minor mathematical and typographical discrepancies encountered while formalizing Tristram de Piro, *Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`, `main.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). None of these discrepancies invalidates the main 2D or 3D Fourier transform theorems of the paper; each is repaired in `Papers.arxiv_2403_09584` and accompanied by a public counterexample theorem proved under standard Lean axioms.

---

### 1. Left-Ray Sign Typo in Definition 0.1 (`main.tex:118`) and Lemma 0.5 (`main.tex:199`)

- **Source text**: Definition 0.1 (`main.tex:118`) defines non-oscillation by requiring $f|_{(r, \infty)}$ to be monotone for some $r \in \mathbb{R}_{> 0}$ and adds *"similarly for $f|_{(-\infty, r)}$"*, instead of $f|_{(-\infty, -r)}$.
- **Discussion**: As confirmed by the author's own proof of Lemma 0.5 (`main.tex:205–208`), which concludes $\mathrm{Zero}(f') \subseteq [-s, s]$ and hence monotonicity on $(s, \infty)$ and $(-\infty, -s)$, the intended left ray is $(-\infty, -r)$. Requiring monotonicity on $(-\infty, r)$ for $r > 0$ fails for even positive functions with a peak at the origin, such as $f(x) = (1 + x^2)^{-1}$.
- **Counterexample & non-vacuity witness**:
  - `Papers.arxiv_2403_09584.inv_one_add_sq_isAnalyticAtInfinity` proves `IsAnalyticAtInfinity ∅ (fun x : ℝ ↦ (1 + x ^ 2)⁻¹)`.
  - `Papers.arxiv_2403_09584.not_monotone_Iio_pos_inv_one_add_sq` proves that for every $r > 0$, $x \mapsto (1 + x^2)^{-1}$ is neither monotone nor antitone on $(-\infty, r)$.
- **Repaired formalization**: `Papers.arxiv_2403_09584.IsNonOscillatory` uses `Ioi r` and `Iio (-r)`, and `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.isNonOscillatory` proves Lemma 0.5 for all functions analytic at infinity.

---

### 2. Exterior Threshold vs. $\lvert x\rvert > 1$ in Lemmas 0.4 (`main.tex:174`) and 0.5 (`main.tex:198`)

- **Source text**: Definition 0.1 (`main.tex:119–123`) defines 1D very moderate decrease ($\lvert f(x)\rvert \le C / \lvert x\rvert$) and moderate decrease ($\lvert f(x)\rvert \le C / \lvert x\rvert^2$) for *all* $\lvert x\rvert > 1$, whereas Lemmas 0.4 and 0.5 state that for any closed bounded $W \subset \mathbb{R}$ and $f : \mathbb{R} \setminus W \to \mathbb{R}$ analytic at infinity, $f'$ is of moderate decrease and $f$ is of very moderate decrease.
- **Discussion**: The proofs in `main.tex:186–195` and `main.tex:209–215` bound $f$ and $f'$ outside a sufficiently large interval $[-R, R]$ containing $W$ and extend the bound down to $\lvert x\rvert > 1$ by compactness of $[1, R] \cup [-R, -1]$. When $W$ has a pole outside $(-1, 1)$ — for instance $f_2(x) = \lvert x - 2\rvert^{-1}$ on $\mathbb{R} \setminus \{2\}$ from Lemma 0.3 — both $f_2(x)$ and $f_2'(x)$ are unbounded on $\{2\}^c \cap \{\lvert x\rvert > 1\}$ as $x \to 2$.
- **Counterexamples & non-vacuity witness**:
  - `Papers.arxiv_2403_09584.isAnalyticAtInfinity_inv_abs_sub` (at $d = 2$) proves `IsAnalyticAtInfinity {2} (fun x : ℝ ↦ |x - 2|⁻¹)`.
  - `Papers.arxiv_2403_09584.not_isVeryModerateDecrease1D_inv_abs_sub_two` and `Papers.arxiv_2403_09584.not_isVeryModerateDecrease1D_inv_abs_sub_two_global` disprove the $\lvert x\rvert > 1$ bound $\lvert f_2(x)\rvert \le C / \lvert x\rvert$ on $\{2\}^c \cap \{\lvert x\rvert > 1\}$.
  - `Papers.arxiv_2403_09584.not_isModerateDecrease1D_deriv_inv_abs_sub_two` and `Papers.arxiv_2403_09584.not_isModerateDecrease1D_deriv_inv_abs_sub_two_global` disprove the $\lvert x\rvert > 1$ bound $\lvert f_2'(x)\rvert \le C / \lvert x\rvert^2$ on $\{2\}^c \cap \{\lvert x\rvert > 1\}$.
- **Repaired formalization**:
  - Exterior decay for arbitrary closed bounded $W$: `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.deriv_moderate_outside` and `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.veryModerate_outside`.
  - Global $\lvert x\rvert > 1$ decay when $W \subseteq (-1, 1)$ (in particular when $W = \emptyset$): `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.deriv_isModerateDecrease1D` and `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.isVeryModerateDecrease1D`.

---

### 3. Third-Derivative Zero Count in Remarks 0.9 (`main.tex:437–447`)

- **Source text**: For the 2D point-charge potential $f(x, y) = ((x - a)^2 + (y - b)^2)^{-1/2}$ outside $\overline{B((a, b), s)}$, Remarks 0.9 (`main.tex:445`) computes $\frac{\partial^3 f}{\partial x^3}(x, y) = 0$ by dividing out the linear factor $(x - a)$ to obtain $(x - a)^2 = \frac{3}{2}(y - b)^2$, concluding that $\frac{\partial^3 f}{\partial x^3}(\cdot, y)$ has at most $2$ zeros for all $y \in \mathbb{R}$.
- **Discussion**: Because $\frac{\partial^3 f}{\partial x^3}(x, y) = 3(x - a)\bigl(3(y - b)^2 - 2(x - a)^2\bigr)\bigl((x - a)^2 + (y - b)^2\bigr)^{-7/2}$, for $\lvert y - b\rvert > s$ the point $x = a$ also lies in $\overline{B((a, b), s)}^c$ and is a third distinct root alongside $x = a \pm \sqrt{3/2}\,\lvert y - b\rvert$. Thus the sharp uniform upper bound is $3$ rather than $2$. (Similarly, in the proof of Lemma 0.15 at `main.tex:757` and `main.tex:783`, $(z - c)$ is divided out for $m = 3$ and a factor of $1/2$ is omitted inside $\sqrt{(6 \pm \sqrt{30})/4}\,s$ for $m = 4$, without affecting the compiled `IsNormal3D` conclusion, which holds with uniform zero bound `val = 4`. In the statement of Lemma 0.18 at `main.tex:991`, the integrand of $C(k_1, k_2, k_3)$ is written $B(x, y, k_3)$ as a typographical slip for $C(x, y, k_3)$, as confirmed at `main.tex:1007`.)
- **Counterexample & non-vacuity witness**:
  - `Papers.arxiv_2403_09584.pointPotential2D_isNormal2D` proves `IsNormal2D (Metric.closedBall a s) (pointPotential2D a)` for all $a \in \mathbb{R}^2$ and $s > 0$.
  - `Papers.arxiv_2403_09584.not_thirdDeriv_ncard_le_two_pointPotential2D` proves that for $(a, b) = 0$, $s = 1/2$, and $y = 1$, the zero set of `iteratedDeriv 3 (sliceY2 (pointPotential2D 0) 1)` outside $\overline{B(0, 1/2)}$ has cardinality $3 > 2$.
- **Repaired formalization**: `Papers.arxiv_2403_09584.pointPotential2D_thirdDeriv_zero_bound` proves the sharp bound `ncard ≤ 3` across all slices.

---

### 4. Boundary Derivative Growth for Merely Continuous Densities in Lemmas 0.8 (`main.tex:257–261`) and 0.15 (`main.tex:636–640`)

- **Source text**: Lemma 0.8 (`main.tex:257–261`) asserts that if $\rho \in C_c(\mathbb{R}^2)$ is continuous, compactly supported, nonnegative, and $\rho \neq 0$, then $f(p) = \int_{\mathbb{R}^2} \rho(q)\lVert p - q\rVert^{-1}\,dq$ is 2D quasi-normal outside $W = \mathrm{supp}(\rho)$. Lemma 0.15 (`main.tex:636–640`) makes the analogous 3D quasi-normality claim outside $W = \mathrm{supp}(\rho)$ for $\rho \in C_c(\mathbb{R}^3)$.
- **Discussion**: `IsQuasiNormal2D W f` requires $\lvert \partial_x f(p)\rvert \le C / \lVert p\rVert^2$ for *all* $p \in W^c$ with $\lVert p\rVert > 1$, and `IsQuasiNormal3D W f` requires $\lvert \partial^{i+j+k} f(p)\rvert \le C / \lVert p\rVert^{i+j+k+1}$ for *all* $p \in W^c$ with $\lVert p\rVert > 1$ (in particular for $\partial_x^2 f$, whose kernel has critical $d = 3$ homogeneity $\lVert p - q\rVert^{-3}$). When $\rho$ is merely continuous (not Hölder/Dini continuous) and $\partial(\mathrm{tsupport}\,\rho)$ meets $\{\lVert p\rVert > 1\}$ — for example with modulus $(1 - \log(2 - q_0))^{-1}$ near $q_0 = 2^-$ — the singular integral diverges logarithmically as $p \to (2, 0)^+$ in 2D (for $\partial_x f$) and as $p \to (2, 0, 0)^+$ in 3D (for $\partial_x^2 f$), while $p \in (\mathrm{tsupport}\,\rho)^c$ and $\lVert p\rVert > 2 > 1$. When either $\mathrm{tsupport}\,\rho \subseteq B(0, 1)$ (so every point with $\lVert p\rVert > 1$ has positive distance from $\mathrm{tsupport}\,\rho$ when bounded away from $1$, or when $W$ is taken to be an enclosing closed ball $\overline{B(0, R_W)}$ with $\mathrm{tsupport}\,\rho \subset B(0, R_W)$), all partial derivatives satisfy the required global decay on $W^c \cap \{\lVert p\rVert > 1\}$. Note that the global ($W = \emptyset$) quasi-split normality statements in both lemmas assume $\rho \in C_c^\infty$ and use closed-ball exclusions $W = \overline{B(0, R_0)}$, so they hold without modification.
- **Counterexamples (including standing-hypothesis witnesses)**:
  - `Papers.arxiv_2403_09584.not_isQuasiNormal2D_newtonianPotential2D_of_continuous` constructs a continuous, compactly supported, nonnegative, nonzero $\rho : \mathbb{R}^2 \to \mathbb{R}$ for which $\partial_x(\mathrm{newtonianPotential2D}\,\rho)$ fails `IsModerateDecrease2D (tsupport ρ)` and `newtonianPotential2D ρ` fails `IsQuasiNormal2D (tsupport ρ)`.
  - `Papers.arxiv_2403_09584.not_isQuasiNormal3D_newtonianPotential3D_of_continuous` constructs a continuous, compactly supported, nonnegative, nonzero $\rho : \mathbb{R}^3 \to \mathbb{R}$ for which `partialDeriv3 2 0 0 (newtonianPotential3D ρ)` fails `IsModerateDecreaseN3D 3 (tsupport ρ)` and `newtonianPotential3D ρ` fails `IsQuasiNormal3D (tsupport ρ)`.
- **Repaired formalization**:
  - Enclosing-ball form (used by the smooth $C_c^\infty$ quasi-split decomposition): `Papers.arxiv_2403_09584.newtonianPotential2D_isQuasiNormal2D_closedBall` and `Papers.arxiv_2403_09584.newtonianPotential3D_isQuasiNormal3D_closedBall`.
  - Support-exclusion form ($W = \mathrm{tsupport}\,\rho$ under $\mathrm{tsupport}\,\rho \subseteq B(0, 1)$): `Papers.arxiv_2403_09584.newtonianPotential2D_isQuasiNormal2D` and `Papers.arxiv_2403_09584.newtonianPotential3D_isQuasiNormal3D`.

## Source & Attribution

- **Title**: *Functions Analytic at Infinity and Normality*
- **Author(s)**: Tristram de Piro
- **Copyright**: Copyright © 2024 Tristram de Piro (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.09584 (`arXiv:2403.09584v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (with `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, lemmas, remarks, global non-vacuity witnesses, and counterexamples in `Papers.arxiv_2403_09584` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The oscillatory-integral and Fourier identities cited from earlier preprints of the author (`[dep]` and `[dep2]` in `main.tex`) are proved directly from Mathlib calculus and Bochner integration in `OscillatoryIntegrals.lean`, `MonotoneOscillation.lean`, and `OscillatoryZeroBounds.lean`. Four minor source discrepancies in `main.tex` are repaired and accompanied by compiling counterexamples under standard Lean axioms; see `## Formalization Notes`.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv-2403.09584.lean` | Top-level umbrella re-exporting all 18 modules of `Papers.arxiv_2403_09584`. |
| `Papers/arxiv-2403.09584/Defs.lean` | `Euclid2`, `Euclid3`, 1D decay and non-oscillation (Definition 0.1), `IsAnalyticAtInfinity` (Definition 0.2), 2D normality classes (Definition 0.7), and 3D normality classes (Definition 0.14). |
| `Papers/arxiv-2403.09584/AnalyticAtInfinity.lean` | Power-series constructor, analyticity at infinity of $\lvert x - d\rvert^{-1}$ (Lemma 0.3), and derivative stability (Lemma 0.4). |
| `Papers/arxiv-2403.09584/AnalyticAtInfinityDecay.lean` | Very moderate decrease and non-oscillation (Lemma 0.5), plus counterexamples for Definition 0.1, Lemma 0.4, and Lemma 0.5. |
| `Papers/arxiv-2403.09584/OscillatoryIntegrals.lean` | Oscillatory kernel $e^{-i k x}$, finite and improper integration by parts, and the Moore–Osgood joint-limit theorem. |
| `Papers/arxiv-2403.09584/MonotoneOscillation.lean` | Oscillatory integral bounds for monotone functions on bounded and unbounded intervals ($\leq 4\pi M / \lvert k\rvert$). |
| `Papers/arxiv-2403.09584/OscillatoryZeroBounds.lean` | Oscillatory integral bounds under finite zero counts (`Set.ncard`) and bounded zero-interval covers (`InBoundedIntervals`). |
| `Papers/arxiv-2403.09584/PotentialCalculus.lean` | 2D and 3D point-charge and Newtonian potentials, slice closedness/boundedness, and parametric `partialDeriv3` differentiation under the integral sign. |
| `Papers/arxiv-2403.09584/InvSqrtAnalyticity.lean` | Generalized binomial expansion of $(1 + A u + B u^2)^{-1/2}$ and parametric analyticity at infinity for compactly supported potentials. |
| `Papers/arxiv-2403.09584/Examples2D.lean` | 1D inverse-square-root slice derivatives up to order $4$, Lemma 0.8 (2D point-charge and Newtonian potentials), and Remarks 0.9. |
| `Papers/arxiv-2403.09584/FourierSlices2D.lean` | 2D Fourier slice transforms `fourierSliceX2`, `fourierSliceY2` and Lemmas 0.10 and 0.11. |
| `Papers/arxiv-2403.09584/Fourier2D.lean` | Iterated and symmetric-rectangle 2D Fourier transform theorems (Lemmas 0.12 and 0.13). |
| `Papers/arxiv-2403.09584/PointPotentials3D.lean` | 4D homogeneous-scaling derivative bounds, Lemma 0.15 part 1 (`pointPotential3D_isNormal3D`), and global ($W = \emptyset$) 3D witnesses. |
| `Papers/arxiv-2403.09584/NewtonianCalculus3D.lean` | Coordinate symmetries on $\mathbb{R}^3$ and smoothness, decay, slice analyticity, and order-`4` zero-interval bounds for `newtonianPotential3D`. |
| `Papers/arxiv-2403.09584/Examples3D.lean` | Lemma 0.15 parts 2 and 3 (`newtonianPotential3D_isQuasiNormal3D_closedBall`, `newtonianPotential3D_isQuasiNormal3D`, `newtonianPotential3D_isQuasiSplitNormal3D`). |
| `Papers/arxiv-2403.09584/PotentialCounterexamples.lean` | Logarithmic boundary-singularity counterexamples for Lemmas 0.8 and 0.15 under merely continuous densities without $\mathrm{tsupport}\,\rho \subseteq B(0, 1)$. |
| `Papers/arxiv-2403.09584/FourierSlices3D.lean` | 3D slice transforms $A, B, C$ and plane transforms $F, G, H$, and Lemmas 0.16 and 0.17. |
| `Papers/arxiv-2403.09584/Fourier3DBounds.lean` | 2D Fubini for cubic-decay integrands, 2D/3D improper tail bounds, and 2D boundary $(y, z)$ oscillatory $O(1/\lvert x\rvert)$ bounds. |
| `Papers/arxiv-2403.09584/Fourier3D.lean` | Six 3D Fourier transforms `fourier3D_A..H`, six-way equality, and triple symmetric-box convergence (Lemmas 0.18 and 0.19). |

## Source-to-Lean Correspondence

| Source Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Definition 0.1 (`main.tex:115`) | `Papers.arxiv_2403_09584.IsNonOscillatory`, `Papers.arxiv_2403_09584.IsVeryModerateDecrease1D`, `Papers.arxiv_2403_09584.IsModerateDecrease1D` | Uses `Iio (-r)` for the left ray (`## Formalization Notes` §1). |
| Definition 0.2 (`main.tex:128`) | `Papers.arxiv_2403_09584.IsAnalyticAtInfinity` | Smoothness on $W^c$ and convergent Laurent-type series in $1/x$ on $(0, \epsilon_1)$ and $(-\epsilon_2, 0)$. |
| Lemma 0.3 (`main.tex:152`) | `Papers.arxiv_2403_09584.isAnalyticAtInfinity_inv_abs_sub` | Analyticity at infinity of $f_d(x) = \lvert x - d\rvert^{-1}$ on $\mathbb{R} \setminus \{d\}$. |
| Lemma 0.4 (`main.tex:174`) | `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.deriv`, `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.deriv_moderate_outside`, `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.deriv_isModerateDecrease1D` | Exterior bound for general $W$ plus global $\lvert x\rvert > 1$ bound when $W \subseteq (-1, 1)$ (`## Formalization Notes` §2). |
| Lemma 0.5 (`main.tex:198`) | `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.veryModerate_outside`, `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.isVeryModerateDecrease1D`, `Papers.arxiv_2403_09584.IsAnalyticAtInfinity.isNonOscillatory` | Exterior bound and non-oscillation for general $W$, plus global $\lvert x\rvert > 1$ bound when $W \subseteq (-1, 1)$ (`## Formalization Notes` §1–§2). |
| Definition 0.7 (`main.tex:220`) | `Papers.arxiv_2403_09584.IsVeryModerateDecrease2D`, `Papers.arxiv_2403_09584.IsModerateDecrease2D`, `Papers.arxiv_2403_09584.IsNormal2D`, `Papers.arxiv_2403_09584.IsQuasiNormal2D`, `Papers.arxiv_2403_09584.IsQuasiSplitNormal2D` | 2D normality, quasi-normality, and quasi-split normality on $\mathbb{R}^2 \setminus W$. |
| Lemma 0.8 (`main.tex:251`) | `Papers.arxiv_2403_09584.pointPotential2D_isNormal2D`, `Papers.arxiv_2403_09584.newtonianPotential2D_isQuasiNormal2D_closedBall`, `Papers.arxiv_2403_09584.newtonianPotential2D_isQuasiNormal2D`, `Papers.arxiv_2403_09584.newtonianPotential2D_isQuasiSplitNormal2D` | 2D point-charge normality and Newtonian potential quasi-normality / quasi-split normality (`## Formalization Notes` §4). |
| Remarks 0.9 (`main.tex:437`) | `Papers.arxiv_2403_09584.pointPotential2D_thirdDeriv_zero_bound`, `Papers.arxiv_2403_09584.not_thirdDeriv_ncard_le_two_pointPotential2D` | Sharp uniform zero bound $3$ for $\partial_x^3 f$ (`## Formalization Notes` §3). |
| Lemma 0.10 (`main.tex:449`) | `Papers.arxiv_2403_09584.tendsto_fourierSliceX2_of_decay`, `Papers.arxiv_2403_09584.tendsto_fourierSliceY2_of_decay`, `Papers.arxiv_2403_09584.isModerateDecrease1DC_fourierSliceX2_of_isNormal2D`, `Papers.arxiv_2403_09584.isModerateDecrease1DC_fourierSliceY2_of_isNormal2D` | Convergence, continuity, and quadratic decay of 2D Fourier slice transforms for `IsNormal2D ∅ f`. |
| Lemma 0.11 (`main.tex:506`) | `Papers.arxiv_2403_09584.isModerateDecrease1DC_fourierSliceX2_of_isQuasiNormal2D`, `Papers.arxiv_2403_09584.isModerateDecrease1DC_fourierSliceY2_of_isQuasiNormal2D`, `Papers.arxiv_2403_09584.isModerateDecrease1DC_fourierSliceX2_of_isQuasiSplitNormal2D`, `Papers.arxiv_2403_09584.isModerateDecrease1DC_fourierSliceY2_of_isQuasiSplitNormal2D` | Extension of Lemma 0.10 to `IsQuasiNormal2D ∅` and `IsQuasiSplitNormal2D ∅`. |
| Lemma 0.12 (`main.tex:532`) | `Papers.arxiv_2403_09584.fourier2D_eq_of_isNormal2D` | $L^1$ integrability, `fourier2D_X = fourier2D_Y`, and joint rectangle convergence for `IsNormal2D ∅ f`. |
| Lemma 0.13 (`main.tex:587`) | `Papers.arxiv_2403_09584.fourier2D_eq_of_isQuasiNormal2D`, `Papers.arxiv_2403_09584.fourier2D_eq_of_isQuasiSplitNormal2D` | Extension of Lemma 0.12 to `IsQuasiNormal2D ∅` and `IsQuasiSplitNormal2D ∅`. |
| Definition 0.14 (`main.tex:595`) | `Papers.arxiv_2403_09584.IsVeryModerateDecrease3D`, `Papers.arxiv_2403_09584.IsModerateDecreaseN3D`, `Papers.arxiv_2403_09584.partialDeriv3`, `Papers.arxiv_2403_09584.IsNormal3D`, `Papers.arxiv_2403_09584.IsQuasiNormal3D`, `Papers.arxiv_2403_09584.IsQuasiSplitNormal3D` | 3D normality, quasi-normality, and quasi-split normality on $\mathbb{R}^3 \setminus W$. |
| Lemma 0.15 (`main.tex:630`) | `Papers.arxiv_2403_09584.pointPotential3D_isNormal3D`, `Papers.arxiv_2403_09584.newtonianPotential3D_isQuasiNormal3D_closedBall`, `Papers.arxiv_2403_09584.newtonianPotential3D_isQuasiNormal3D`, `Papers.arxiv_2403_09584.newtonianPotential3D_isQuasiSplitNormal3D` | 3D point-charge normality and Newtonian potential quasi-normality / quasi-split normality (`## Formalization Notes` §4). |
| Lemma 0.16 (`main.tex:899`) | `Papers.arxiv_2403_09584.fourierSlices3D_of_isNormal3D` | Cubic decay of $A, B, C$, quadratic decay of $F, G, H$, and six slice/plane identities for `IsNormal3D ∅ f`. |
| Lemma 0.17 (`main.tex:972`) | `Papers.arxiv_2403_09584.fourierSlices3D_of_isQuasiNormal3D`, `Papers.arxiv_2403_09584.fourierSlices3D_of_isQuasiSplitNormal3D` | Extension of Lemma 0.16 to `IsQuasiNormal3D ∅` and `IsQuasiSplitNormal3D ∅`. |
| Lemma 0.18 (`main.tex:980`) | `Papers.arxiv_2403_09584.fourier3D_eq_of_isNormal3D` | Integrability, six-way equality of `fourier3D_A..H`, and triple symmetric-box convergence for `IsNormal3D ∅ f`. |
| Lemma 0.19 (`main.tex:1058`) | `Papers.arxiv_2403_09584.fourier3D_eq_of_isQuasiNormal3D`, `Papers.arxiv_2403_09584.fourier3D_eq_of_isQuasiSplitNormal3D` | Extension of Lemma 0.18 to `IsQuasiNormal3D ∅` and `IsQuasiSplitNormal3D ∅`. |

## Non-Vacuity Witnesses

Global ($W = \emptyset$) hypotheses of the 2D and 3D Fourier transform theorems are inhabited by concrete non-zero analytic potentials:

- **2D Normal (`IsNormal2D ∅`)**: `Papers.arxiv_2403_09584.sliceZ3_pointPotential3D_origin_isNormal2D` shows that $(x, y) \mapsto (x^2 + y^2 + 1)^{-1/2}$ (the $z = 1$ horizontal slice of the 3D origin point potential) satisfies `IsNormal2D ∅`.
- **2D Quasi-Split Normal (`IsQuasiSplitNormal2D ∅`)**: `Papers.arxiv_2403_09584.newtonianPotential2D_isQuasiSplitNormal2D` shows that `newtonianPotential2D ρ` satisfies `IsQuasiSplitNormal2D ∅` for every smooth compactly supported $\rho : \mathbb{R}^2 \to \mathbb{R}$.
- **3D Normal & Quasi-Normal (`IsNormal3D ∅`, `IsQuasiNormal3D ∅`)**: `Papers.arxiv_2403_09584.inv_sqrt_norm_sq_add_one_isNormal3D` and `Papers.arxiv_2403_09584.inv_sqrt_norm_sq_add_one_isQuasiNormal3D` show that $p \mapsto (\lVert p\rVert^2 + 1)^{-1/2}$ satisfies `IsNormal3D ∅` and `IsQuasiNormal3D ∅`.
- **3D Quasi-Split Normal (`IsQuasiSplitNormal3D ∅`)**: `Papers.arxiv_2403_09584.newtonianPotential3D_isQuasiSplitNormal3D` shows that `newtonianPotential3D ρ` satisfies `IsQuasiSplitNormal3D ∅` for every smooth compactly supported $\rho : \mathbb{R}^3 \to \mathbb{R}$.

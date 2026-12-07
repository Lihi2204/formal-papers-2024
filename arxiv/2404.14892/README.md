# Caputo and Liouville Fractional Integral Inequalities for $m$-Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of M. Emin Özdemir, *"Some Integral Inequalities via Caputo and Liouville
Fractional Integral Operators for $m$-convex functions"*, `arXiv:2404.14892v1` (2024-04-23),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero custom
axioms or imported megatheorems.

## Formalization Notes

The notes below record statement discrepancies and typographical notes observed while formalizing
M. Emin Özdemir, *"Some Integral Inequalities via Caputo and Liouville Fractional Integral
Operators for $m$-convex functions"*, `arXiv:2404.14892v1` (2024-04-23,
https://arxiv.org/abs/2404.14892), in Lean 4 (`main.tex`, lines
1–864). For each item below, the formalization provides both a smooth counterexample satisfying all
standing assumptions of `arXiv:2404.14892v1` and the corresponding amended statement proved in
standard Lean axioms.

---

### 1. Section 1, Definition 2: Boundary Terms at $\alpha = 0, n = 1$ (`main.tex`, lines 128–129, 219–221)

- **Source location (`arXiv:2404.14892v1`)**: Section 1, lines 128–129 (*"Specially, $\alpha = 0$
  then the left and right Caputo derivatives are equal to each other"*) and lines 219–221 (*"If
  $n = 1$ and $\alpha = 0$, we have $({}^C D_{a^+}^0 f)(x) = ({}^C D_{b^-}^0 f)(x) = f(x)$"*).
- **Mathematical note**: Under Definition 2 (Eq. (1.2), lines 180–196), for $n = 1$ and
  $\alpha = 0$ ($\Gamma(1) = 1$) on an absolutely continuous function $f \in AC^1[a, b]$, the
  fundamental theorem of calculus gives
  $$({}^C D_{a^+}^{1, 0} f)(x) = \int_a^x f'(t)\,\mathrm{d}t = f(x) - f(a), \qquad
    ({}^C D_{b^-}^{1, 0} f)(x) = -\int_x^b f'(t)\,\mathrm{d}t = f(x) - f(b),$$
  rather than $f(x)$ (as noted in Kilbas–Srivastava–Trujillo [11], Eq. (2.4.12)). In particular,
  $({}^C D_{a^+}^{1, 0} f)(x) = ({}^C D_{b^-}^{1, 0} f)(x)$ holds if and only if $f(a) = f(b)$, and
  both equal $f(x)$ only when $f(a) = f(b) = 0$.
- **Lean counterexample & exact evaluations (`Papers/arxiv_2404_14892/Defs.lean`)**:
  - `Papers.arxiv_2404_14892.caputoDerivOrder_zero_counterexample` ($f(t) = t + 1$ on $[0, 2]$ at
    $x = 1$, giving $({}^C D_{0^+}^{1, 0} f)(1) = 1$, $({}^C D_{2^-}^{1, 0} f)(1) = -1$, and
    $f(1) = 2$).
  - `Papers.arxiv_2404_14892.caputoDerivOrder_one_zero_eq_sub` and
    `Papers.arxiv_2404_14892.caputoDerivRightOrder_one_zero_eq_sub`.

---

### 2. Section 1, Lemma 1: Unbound $(x, y)$ Variables on the Right-Hand Side (`main.tex`, lines 240–257)

- **Source location (`arXiv:2404.14892v1`)**: Section 1, Lemma 1 (lines 240–257, citing Farid et
  al. [10]).
- **Mathematical note**: The left-hand side of Lemma 1 depends only on the interval endpoints
  $a < b$, whereas line 252 writes $f^{(n+1)}(t x + (1 - t) y)$ with unbound variables $x, y$ in
  place of $f^{(n+1)}(t a + (1 - t) b)$ (as used later in the proof of Theorem 3 at line 440). In
  addition, $f \in AC^n[a, b]$ requires differentiability of $f^{(n)}$ rather than merely $f$, and
  convergence of the Caputo boundary integrals requires $\alpha < n$.
- **Lean counterexample & amended identity (`Papers/arxiv_2404_14892/Defs.lean`)**:
  - `Papers.arxiv_2404_14892.lemma1_unbound_xy_counterexample` ($f(t) = t^3$ on $[a, b] = [0, 2]$
    with $\alpha = 1/2, n = 1$ and interior sub-interval $[x, y] = [0, 1]$, giving $8/5 \neq 4/5$).
  - `Papers.arxiv_2404_14892.lemma1_caputo_trapezoid_identity`.

---

### 3. Section 2, Theorem 1 (Eq. (2.1)): Fractional Integral Order and $(-1)^\alpha$ (`main.tex`, lines 281–331)

- **Source location (`arXiv:2404.14892v1`)**: Section 2, Theorem 1, Eq. (2.1) (lines
  281–295) and proof display (lines 311–328).
- **Mathematical note**: Applying AM–GM to $(x - t)^{n - \alpha - 1}$ and $(x - t)^{\alpha - n + 1}$
  (on $[a, x]$) and to $(t - x)^{n - \alpha - 1}$ and $(t - x)^{\alpha - n + 1}$ (on $[x, b]$)
  produces two Caputo derivative terms of kernel exponent $n - \alpha - 1$ together with two
  Riemann–Liouville fractional integrals of order $\alpha - n + 2 > 1$:
  $$\int_a^x (x - t)^{\alpha - n + 1} f^{(n)}(t)\,\mathrm{d}t =
      \Gamma(\alpha - n + 2)\,(I_{a^+}^{\alpha - n + 2} f^{(n)})(x),$$
  $$\int_x^b (t - x)^{\alpha - n + 1} f^{(n)}(t)\,\mathrm{d}t =
      \Gamma(\alpha - n + 2)\,(I_{b^-}^{\alpha - n + 2} f^{(n)})(x).$$
  Lines 325–327 and Eq. (2.1) instead write $\Gamma(\alpha - n + 2)[({}^C D_{a^+}^\alpha f)(x) +
  (-1)^\alpha ({}^C D_{b^-}^\alpha f)(x)]$, which both introduces the non-real factor $(-1)^\alpha$
  for $\alpha \notin \mathbb{N}$ and replaces the order-$(\alpha - n + 2)$ integrals by the order-
  $(n - \alpha)$ Caputo derivatives. Even at the right endpoint $x = b$, where
  $({}^C D_{b^-}^{n, \alpha} f)(b) = 0$ so the $(-1)^\alpha$ term vanishes under any real scalar
  interpretation, Eq. (2.1) does not hold in general.
- **Lean counterexample & amended theorems (`Papers/arxiv_2404_14892/ElementaryBounds.lean`)**:
  - `Papers.arxiv_2404_14892.theorem1_counterexample` ($f(t) = t$ on $[1, 5]$ with $\alpha = 1/2,
    n = 1, x = 5$, where LHS $= 4 > 3 =$ RHS for every real replacement of $(-1)^\alpha$).
  - `Papers.arxiv_2404_14892.theorem1_repaired_le` and
    `Papers.arxiv_2404_14892.theorem1_repaired_strict`.

---

### 4. Section 2, Theorem 2 (Eq. (2.2)): Shifted Fractional Order, Factor of $2$, and $f^{(n)} \ge 1$ (`main.tex`, lines 333–396)

- **Source location (`arXiv:2404.14892v1`)**: Section 2, Theorem 2, Eq. (2.2) (lines
  333–348) and proof display (lines 354–394).
- **Mathematical note**: Three independent steps in lines 360–394 affect the displayed bound:
  1. Line 360–362 bounds $|x - t|^{n - \alpha} \le |x - t|^{n - \alpha} f^{(n)}(t)$, which requires
     $f^{(n)}(t) \ge 1$ on $[a, b]$ rather than $f^{(n)}(t) > 0$.
  2. Lines 374–385 split the integral over $[a, b]$ into $[a, x]$ and $[x, b]$ and duplicate both
     pieces while keeping the $1/2$ prefactor.
  3. Line 392 identifies $\int_a^x (x - t)^{n - \alpha} f^{(n)}(t)\,\mathrm{d}t$ with
     $\Gamma(n - \alpha + 1)({}^C D_{a^+}^{n, \alpha} f)(x)$ (whose kernel exponent is
     $n - \alpha - 1$), whereas the exponent $n - \alpha$ corresponds to
     $\Gamma(n - \alpha + 1)(I_{a^+}^{n - \alpha + 1} f^{(n)})(x) =
      \Gamma(n - \alpha + 1)({}^C D_{a^+}^{n, \alpha - 1} f)(x)$ (and similarly on $[x, b]$).
- **Lean counterexamples & amended theorems (`Papers/arxiv_2404_14892/ElementaryBounds.lean`)**:
  - `Papers.arxiv_2404_14892.theorem2_counterexample` ($f(t) = t$ on $[1, 5]$ with $\alpha = 1/2,
    n = 1, x = 5$, satisfying $f'(t) = 1 \ge 1$, where LHS $= 16/3 > 1 =$ RHS of Eq. (2.2)).
  - `Papers.arxiv_2404_14892.theorem2_f_deriv_lt_one_counterexample` ($f(t) = t / 4$ on $[1, 5]$,
    showing $0 < f'(t) < 1$ violates even the order-shifted bound).
  - `Papers.arxiv_2404_14892.theorem2_repaired` and
    `Papers.arxiv_2404_14892.theorem2_repaired_caputo_shifted`.

---

### 5. Section 2, Theorem 3 (Eq. (2.3)): $\Gamma(\alpha - n + 1)$ Typo and Kernel Integral (`main.tex`, lines 398–462)

- **Source location (`arXiv:2404.14892v1`)**: Section 2, Theorem 3, Eq. (2.3) (lines
  398–415) and proof display (lines 427–458).
- **Mathematical note**: Line 407 prints $\Gamma(\alpha - n + 1)$ in the numerator of the trapezoid
  functional (and $f^n(b)$ for $f^{(n)}(b)$), whereas Lemma 1 (line 246) and the proof's own
  definition of $K$ (line 428) have $\Gamma(n - \alpha + 1)$. In addition, evaluating
  $\int_0^1 t |1 - 2t|^{n - \alpha}\,\mathrm{d}t = \int_0^1 (1 - t)|1 - 2t|^{n - \alpha}\,
  \mathrm{d}t = \frac{1}{2(n - \alpha + 1)}$ gives the sharp prefactor $\frac{b - a}{4(n - \alpha +
  1)}$, which strictly implies the paper's stated prefactor
  $\frac{b - a}{2}\bigl(\frac{1}{2(n - \alpha + 1)} + \frac{1}{2(n - \alpha + 2)}\bigr)$. Also,
  the rescaled $m$-convexity step at line 445 evaluates $|f^{(n+1)}|$ at $a$ and $b / m$.
- **Lean counterexample & amended theorems (`Papers/arxiv_2404_14892/TrapezoidBounds.lean`)**:
  - `Papers.arxiv_2404_14892.theorem3_gamma_typo_counterexample` ($f(t) = t$ on $[0, 1]$ with
    $\alpha = 1/2, n = 1, m = 1$, where RHS $= 0$ while the $\Gamma(\alpha - n + 1)$ display gives
    $1$).
  - `Papers.arxiv_2404_14892.theorem3_sharp` and
    `Papers.arxiv_2404_14892.theorem3_paper_bound`.

---

### 6. Section 2, Corollaries 1 and 2: Specialization at $\alpha = 0, n = 1$ (`main.tex`, lines 463–478, 554–586)

- **Source location (`arXiv:2404.14892v1`)**: Section 2, Corollary 1 (lines 463–478) and Corollary 2
  (lines 554–586).
- **Mathematical note**: Specializing Theorems 3 and 4 to $\alpha = 0$ gives
  $n = \lfloor 0 \rfloor + 1 = 1$, so $\frac{f^{(n)}(a) + f^{(n)}(b)}{2} = \frac{f'(a) + f'(b)}{2}$
  and, by Item 1 above,
  $$\frac{\Gamma(2)}{2(b - a)}\bigl[({}^C D_{a^+}^{1, 0} f)(b) - ({}^C D_{b^-}^{1, 0} f)(a)\bigr]
    = \frac{(f(b) - f(a)) - (f(a) - f(b))}{2(b - a)} = \frac{f(b) - f(a)}{b - a},$$
  recovering the classical trapezoid functional $\bigl|\frac{f'(a) + f'(b)}{2} - \frac{f(b) -
  f(a)}{b - a}\bigr|$. Because Corollaries 1 and 2 substitute the coincidence formula from line 220
  and omit the first derivative on $\frac{f(a) + f(b)}{2}$, their literal left-hand side
  $\bigl|\frac{f(a) + f(b)}{2} - \frac{f(b) + (-1)^n f(a)}{2(b - a)}\bigr|$ does not vanish on
  affine functions.
- **Lean counterexamples & amended corollaries (`Papers/arxiv_2404_14892/TrapezoidBounds.lean`)**:
  - `Papers.arxiv_2404_14892.corollary1_literal_counterexample` and
    `Papers.arxiv_2404_14892.corollary2_literal_counterexample` ($f(t) = t + 2$ on $[0, 2]$).
  - `Papers.arxiv_2404_14892.corollary1_repaired_sharp`,
    `Papers.arxiv_2404_14892.corollary1_repaired`,
    `Papers.arxiv_2404_14892.corollary2_repaired_holder`, and
    `Papers.arxiv_2404_14892.corollary2_repaired_relaxed` (together with Remark 1 in
    `Papers.arxiv_2404_14892.remark1_corollary1_le_corollary2`).

---

### 7. Section 2, Theorem 5 (Eq. (2.5)) and Corollary 3: Derivative Order $f^{(n+1)}$ and Exponent Sum (`main.tex`, lines 593–642)

- **Source location (`arXiv:2404.14892v1`)**: Section 2, Theorem 5, Eq. (2.5) (lines
  593–630) and Corollary 3 (lines 632–642).
- **Mathematical note**: Applying modified $m$-convexity to $f^{(n+1)}(t x + (1 - t) y)$ inside
  Lemma 2 bounds the integrand by $(1 - t)^{n - \alpha}\bigl[t f^{(n+1)}(x) + m (1 - t)
  f^{(n+1)}(y / m)\bigr]$, where $(1 - t)^{n - \alpha}(1 - t) = (1 - t)^{n - \alpha + 1}$ integrates
  to $\frac{1}{n - \alpha + 2}$. Lines 602–604, 616–622, and 638–640 print $f(x)$ and $f(y/m)$ (or
  $f(a), f(b)$ in Corollary 3) in place of $f^{(n+1)}(x)$ and $f^{(n+1)}(y/m)$, and line 617 writes
  $(1 - t)^{2(n - \alpha)}$ then evaluates its integral as $\frac{1}{n - \alpha + 1}$.
- **Lean counterexamples & amended theorems (`Papers/arxiv_2404_14892/RightSidedBounds.lean`)**:
  - `Papers.arxiv_2404_14892.theorem5_literal_counterexample` and
    `Papers.arxiv_2404_14892.corollary3_literal_counterexample` ($f(t) = t^2 - 10$ on $[0, 1]$
    with $\alpha = 1/2, n = 1, m = 1$, where LHS $= 4/3 > 0$ while the literal RHS is negative).
  - `Papers.arxiv_2404_14892.theorem5_repaired_sharp`,
    `Papers.arxiv_2404_14892.theorem5_repaired_paper_factor` (valid under
    $f^{(n+1)}(y / m) \ge 0$), `Papers.arxiv_2404_14892.corollary3_repaired_sharp`, and
    `Papers.arxiv_2404_14892.corollary3_repaired_paper_factor`.

---

### 8. Section 2, Theorem 6 (Eq. (2.6)) and Corollary 4: Ceiling Relation $n = \lfloor \alpha \rfloor + 1$ and Terminal Point $b^-$ (`main.tex`, lines 645–735)

- **Source location (`arXiv:2404.14892v1`)**: Section 2, Theorem 6, Eq. (2.6) (lines
  645–715) and Corollary 4 (lines 717–735).
- **Mathematical note**:
  1. In Theorem 6, Hölder's inequality with weight $(1 - t)^{n - \alpha}$ yields the sharp second-
     term factor $\int_0^1 (1 - t)^{n - \alpha + 1}\,\mathrm{d}t = \frac{1}{n - \alpha + 2}$ for all
     $\alpha < n$ (`theorem6_sharp`). Under the paper's standing Caputo ceiling relation
     $n = \lfloor \alpha \rfloor + 1$ ($\alpha \ge 0$), we have $n - \alpha \in (0, 1]$, hence
     $2(n - \alpha) + 1 \le n - \alpha + 2$ and $\frac{1}{n - \alpha + 2} \le
     \frac{1}{2(n - \alpha) + 1}$, so Eq. (2.6) holds **verbatim** when $n = \lfloor \alpha
     \rfloor + 1$ is made explicit (`theorem6_caputo_right_power_mean`). If $n = \lfloor \alpha
     \rfloor + 1$ is omitted so that $n - \alpha > 1$ is allowed, Eq. (2.6) can fail.
  2. In Corollary 4 (line 718 sets $x = a, y = b, m = 1$), line 722 prints
     $(C_{D_{y^-}^\alpha} f)(a)$ with unbound $y^-$ instead of $(C_{D_{b^-}^\alpha} f)(a)$.
- **Lean counterexamples & theorems (`Papers/arxiv_2404_14892/RightSidedBounds.lean`)**:
  - `Papers.arxiv_2404_14892.theorem6_sharp` (arbitrary $\alpha < n$) and
    `Papers.arxiv_2404_14892.theorem6_caputo_right_power_mean` (Eq. (2.6) verbatim for
    $n = \lfloor \alpha \rfloor + 1$).
  - `Papers.arxiv_2404_14892.theorem6_missing_ceiling_counterexample` ($f(t) = t^6 / 720$ on
    $[0, 1]$ with $n = 4, \alpha = 1/2, q = 2, p = 2, m = 1$, where LHS $= 2/11 > 1/6 =$ RHS).
  - `Papers.arxiv_2404_14892.corollary4_unbound_y_counterexample` ($f(t) = t$ on $[0, 2]$ with
    $y = 1$), `Papers.arxiv_2404_14892.corollary4_repaired_sharp`, and
    `Papers.arxiv_2404_14892.corollary4_repaired`.

## Source & Attribution

- **Title**: Some Integral Inequalities via Caputo and Liouville Fractional Integral Operators for
  $m$-convex functions
- **Author**: M. Emin Özdemir (Bursa Uludağ University, Department of Mathematics and Science
  Education, Bursa, Türkiye)
- **Source**: https://arxiv.org/abs/2404.14892 — formalized from exact version `arXiv:2404.14892v1`
  (dated 2024-04-23)
- **Copyright / Public-Domain Dedication**: Dedicated to the public domain by the author via the
  Creative Commons CC0 1.0 Universal Public Domain Dedication (2024, M. Emin Özdemir)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication
  - Canonical deed: https://creativecommons.org/publicdomain/zero/1.0/
  - Legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode
- **Disclaimer of Warranties**: The original preprint is provided "as-is", without warranties or
  representations of any kind, as set forth in Section 4(b) of the CC0 1.0 legal code
  (https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: The Lean 4 source files (`Papers/arxiv_2404_14892.lean`
  and `Papers/arxiv_2404_14892/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from `arXiv:2404.14892v1` in which mathematical definitions,
  identities, inequalities, and statement repairs are translated into machine-checked Lean 4. No
  endorsement by, or affiliation with, the original author is implied.

---

## Mathematical Scope

This formalization covers all definitions, preliminary identities, theorems, corollaries, and
remarks of `arXiv:2404.14892v1` (Sections 1 and 2; Section 3 consists solely of concluding prose)
under standard Lean axioms, inside `Papers.arxiv_2404_14892`:

1. **Section 1 — $m$-Convexity, Caputo–Liouville Bridges, and Integration-by-Parts Identities**
   (`Papers/arxiv_2404_14892/Defs.lean`):
   - Toader's $m$-convexity predicate `MConvexOn m s f` on subsets $s \subseteq \mathbb{R}$,
     characterizations on $[0, b]$ (`mConvexOn_Icc_zero_iff`) and $[0, \infty)$
     (`mConvexOn_Ici_zero_iff`), equivalence with `ConvexOn ℝ s f` at $m = 1$
     (`mConvexOn_one_iff_convexOn`), convex-cone closure, a smooth function on $[0, 2]$ that is
     $\frac{1}{2}$-convex yet not classically convex (`exists_mConvexOn_not_convexOn`), and the
     rescaled modified $m$-convexity inequalities for $f$, $|f^{(n+1)}|$, and $|f^{(n+1)}|^q$.
   - The ceiling order `caputoOrderNat α` ($\lfloor \alpha \rfloor + 1$) and higher-order absolute
     continuity `AbsolutelyContinuousIteratedDeriv n f a b` ($AC^n[a, b]$), built on Mathlib's
     `AbsolutelyContinuousOnInterval` and `iteratedDeriv` and bridged to `caputoDerivOrder`,
     `caputoDerivRightOrder`, `riemannLiouvilleIntegral`, and `riemannLiouvilleIntegralRight`.
   - Exact $\alpha = 0, n = 1$ boundary-value evaluations (`caputoDerivOrder_one_zero_eq_sub`,
     `caputoDerivRightOrder_one_zero_eq_sub`), Lemma 2 (`lemma2_caputo_right_identity` and its
     left-sided counterpart `lemma2_caputo_left_identity`), Lemma 1
     (`lemma1_caputo_trapezoid_identity`), and unit-interval Beta and symmetric $|1 - 2t|^\gamma$
     kernel evaluations.
2. **Section 2, Part I — Elementary AM–GM Fractional Bounds**
   (`Papers/arxiv_2404_14892/ElementaryBounds.lean`):
   - Non-strict and strict Caputo–Liouville AM–GM bounds (`theorem1_repaired_le`,
     `theorem1_repaired_strict`) and Riemann–Liouville / shifted-order Caputo bounds for
     $\int_a^b \sqrt{|x - t|^{2(n - \alpha)}}\,\mathrm{d}t$ (`theorem2_repaired`,
     `theorem2_repaired_caputo_shifted`).
3. **Section 2, Part II — Caputo Trapezoid Bounds via $m$-Convexity and Hölder's Inequality**
   (`Papers/arxiv_2404_14892/TrapezoidBounds.lean`):
   - Unit-interval Hölder inequality (`unit_interval_holder_le`), sharp and paper-prefactor Caputo
     trapezoid bounds (`theorem3_sharp`, `theorem3_paper_bound`), Hölder Caputo trapezoid bound
     (`theorem4_caputo_trapezoid_holder` proving Eq. (2.4) verbatim), classical $\alpha = 0,
     n = 1$ specializations (`corollary1_repaired_sharp`, `corollary1_repaired`,
     `corollary2_repaired_holder`, `corollary2_repaired_relaxed`), and Remark 1
     (`remark1_corollary1_le_corollary2`).
4. **Section 2, Part III — Right-Sided Caputo Bounds and Joint Witness**
   (`Papers/arxiv_2404_14892/RightSidedBounds.lean`):
   - Right-sided Caputo bounds for $m$-convex $f^{(n+1)}$ (`theorem5_repaired_sharp`,
     `theorem5_repaired_paper_factor`, `corollary3_repaired_sharp`,
     `corollary3_repaired_paper_factor`), power-mean / Hölder right-sided Caputo bounds
     (`theorem6_sharp` for all $\alpha < n$, `theorem6_caputo_right_power_mean` proving
     Eq. (2.6) verbatim under $n = \lfloor \alpha \rfloor + 1$, `corollary4_repaired_sharp`,
     `corollary4_repaired`), and a single smooth strict-$m$-convex witness ($f(t) = t^4 + t$ on
     $[1, 2]$ with $m = 1/2, \alpha = 1/2, n = 1, x_0 = 3/2, q = 2, p = 2$) simultaneously
     instantiating Theorems 1–6 (`joint_nonvacuity_mConvex_caputo_witness`).

Where a printed formula in `arXiv:2404.14892v1` contains a typographical or operator-order
discrepancy, both a smooth counterexample on the paper's domain and the amended inequality are
formalized; see `## Formalization Notes` for details.

---

## Section-to-Module Map

| Source section / item (`arXiv:2404.14892v1`) | Lean module | Key declarations (in `Papers.arxiv_2404_14892`) |
|:--- |:--- |:--- |
| §1 Eq. (1.1) (lines 113–121) | `Papers/arxiv_2404_14892/Defs.lean` | `caputoDerivOrder_eq_riemannLiouvilleIntegral_iteratedDeriv`, `caputoDerivRightOrder_eq_riemannLiouvilleIntegralRight_iteratedDeriv`, `neg_one_pow_mul_caputoDerivRightOrder` |
| §1 Definition 1 & modified $m$-convexity (lines 141–177) | `Papers/arxiv_2404_14892/Defs.lean` | `MConvexOn`, `mConvexOn_Icc_zero_iff`, `mConvexOn_one_iff_convexOn`, `exists_mConvexOn_not_convexOn`, `MConvexOn.modified_apply_le`, `MConvexOn.modified_abs_iteratedDeriv_le`, `MConvexOn.modified_abs_iteratedDeriv_rpow_le` |
| §1 Definition 2 & Eq. (1.2) (lines 179–221) | `Papers/arxiv_2404_14892/Defs.lean` | `caputoOrderNat`, `AbsolutelyContinuousIteratedDeriv`, `caputoDerivOrder_eq_intervalIntegral`, `caputoDerivRightOrder_eq_intervalIntegral`, `caputoDerivOrder_one_zero_eq_sub`, `caputoDerivRightOrder_one_zero_eq_sub`, `caputoDerivOrder_zero_counterexample` |
| §1 Hölder preliminary (lines 224–235) | `Papers/arxiv_2404_14892/TrapezoidBounds.lean` | `holderConjugate_of_div_sub_one`, `unit_interval_holder_le` |
| §1 Lemma 1 (lines 240–257) | `Papers/arxiv_2404_14892/Defs.lean` | `lemma1_caputo_trapezoid_identity`, `lemma1_unbound_xy_counterexample` |
| §1 Lemma 2 (lines 259–271) | `Papers/arxiv_2404_14892/Defs.lean` | `lemma2_caputo_right_identity`, `lemma2_caputo_left_identity` |
| §2 Theorem 1, Eq. (2.1) (lines 281–331) | `Papers/arxiv_2404_14892/ElementaryBounds.lean` | `theorem1_repaired_le`, `theorem1_repaired_strict`, `theorem1_counterexample` |
| §2 Theorem 2, Eq. (2.2) (lines 333–396) | `Papers/arxiv_2404_14892/ElementaryBounds.lean` | `theorem2_repaired`, `theorem2_repaired_caputo_shifted`, `theorem2_counterexample`, `theorem2_f_deriv_lt_one_counterexample` |
| §2 Theorem 3, Eq. (2.3) (lines 398–462) | `Papers/arxiv_2404_14892/TrapezoidBounds.lean` | `theorem3_sharp`, `theorem3_paper_bound`, `theorem3_gamma_typo_counterexample` |
| §2 Corollary 1 (lines 463–478) | `Papers/arxiv_2404_14892/TrapezoidBounds.lean` | `corollary1_repaired_sharp`, `corollary1_repaired`, `corollary1_literal_counterexample` |
| §2 Theorem 4, Eq. (2.4) (lines 480–552) | `Papers/arxiv_2404_14892/TrapezoidBounds.lean` | `theorem4_caputo_trapezoid_holder` |
| §2 Corollary 2 & Remark 1 (lines 554–591) | `Papers/arxiv_2404_14892/TrapezoidBounds.lean` | `corollary2_repaired_holder`, `corollary2_repaired_relaxed`, `corollary2_literal_counterexample`, `remark1_corollary1_le_corollary2` |
| §2 Theorem 5, Eq. (2.5) & Corollary 3 (lines 593–642) | `Papers/arxiv_2404_14892/RightSidedBounds.lean` | `theorem5_repaired_sharp`, `theorem5_repaired_paper_factor`, `theorem5_literal_counterexample`, `corollary3_repaired_sharp`, `corollary3_repaired_paper_factor`, `corollary3_literal_counterexample` |
| §2 Theorem 6, Eq. (2.6) & Corollary 4 (lines 645–735) | `Papers/arxiv_2404_14892/RightSidedBounds.lean` | `theorem6_sharp`, `theorem6_caputo_right_power_mean`, `theorem6_missing_ceiling_counterexample`, `corollary4_repaired_sharp`, `corollary4_repaired`, `corollary4_unbound_y_counterexample`, `joint_nonvacuity_mConvex_caputo_witness` |

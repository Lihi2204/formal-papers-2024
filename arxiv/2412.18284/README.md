# Pre-Schwarzian and Schwarzian Norm Estimates for Class of Ozaki Close-to-Convex Functions

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Molla Basir Ahamed and Rajesh Hossain, *"Pre-Schwarzian and Schwarzian norm
Estimates for class of Ozaki Close-to-Convex functions"*, `arXiv:2412.18284v1` (`arXiv:2412.18284v1`,
2024), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record statement discrepancies identified while formalizing Molla Basir Ahamed and
Rajesh Hossain, *"Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex
functions"*, `arXiv:2412.18284v1` (`arXiv:2412.18284v1`, submitted 2024-12-24,
`main.tex`), together with the corresponding Lean counterexamples
and amended theorems in `namespace Papers.arxiv_2412_18284`.

---

### 1. Omitted Hypothesis $f''(0) = 0$ in Section 2 Distortion and Pre-Schwarzian Norm Statements

- **Source location (`arXiv:2412.18284v1`)**: `main.tex`, Section 2:
  - Theorem 2.2 (`\label{Th-4.2}`, lines 270–279; proof at line 281),
  - Theorem 2.3 (`\label{Th-4.3}`, lines 341–347; proof at line 349),
  - Corollary 2.3 (unlabelled, lines 362–369), and
  - Remark 2.2 (unlabelled, lines 381–386).
- **Note**: As noted in the Abstract (line 92) and the prose preceding Theorem 2.3 (lines 333
  and 340), Section 2 investigates functions $f \in \mathcal{F}_0(\lambda)$ ($\frac{1}{2} \le \lambda \le 1$)
  with $f''(0) = 0$. In terms of the reduced function
  $$\phi(z) = \frac{f''(z) / f'(z)}{(1 + 2\lambda) + z f''(z) / f'(z)}$$
  of equation (2.3) (line 213), one has $\phi(0) = f''(0) / (1 + 2\lambda)$, so $\phi(0) = 0$ holds
  if and only if $f''(0) = 0$. The proofs of Theorem 2.2 (line 281) and Theorem 2.3 (line 349) invoke
  $\phi(0) = 0$ (and hence $|\phi(z)| \le |z|$ by Schwarz's lemma), but the hypothesis $f''(0) = 0$
  is omitted from the formal theorem, corollary, and remark statements.
- **Counterexample on $\mathcal{F}_0(\lambda)$ (`OzakiDistortion.lean`)**: The canonical convex
  half-plane map $f(z) = \frac{z}{1 - z}$ (`halfPlaneConvexMap`) belongs to
  $\mathcal{C} = \mathcal{F}_0(1/2) \subseteq \mathcal{F}_0(\lambda)$ for every
  $\lambda \in [1/2, 1]$ (`isConvexAnalytic_halfPlaneConvexMap`,
  `isOzakiCloseToConvex_halfPlaneConvexMap`), with $f''(0) = 2 \neq 0$
  (`deriv_deriv_halfPlaneConvexMap_zero`):
  - At $z = 1/2$ and $z = -1/2$, $f$ violates all four derivative distortion and growth bounds of
    Theorem 2.2 across $\lambda \in [1/2, 1]$ (`halfPlaneConvexMap_violates_deriv_upper_bound`,
    `halfPlaneConvexMap_violates_deriv_lower_bound`,
    `halfPlaneConvexMap_violates_growth_upper_bound`,
    `halfPlaneConvexMap_violates_growth_lower_bound`).
  - Its pre-Schwarzian norm is $\|P_f\| = 4 > 1 + 2\lambda$ for all $\lambda \in [1/2, 1]$
    (`preSchwarzianNorm_halfPlaneConvexMap`,
    `not_preSchwarzianNorm_le_of_isOzakiCloseToConvex_halfPlaneConvexMap`), exceeding both
    $1 + 2\lambda$ in Theorem 2.3 and $2$ in Corollary 2.3.
  - At $z = 0$, $(1 - |0|^2)|f''(0)/f'(0)| = 2 > 2|0| = 0$, violating the pointwise inequality of
    Remark 2.2 (lines 381–386;
    `not_one_sub_norm_sq_mul_norm_preSchwarzian_le_two_mul_norm_halfPlaneConvexMap`).
- **Amended statements (`OzakiDistortion.lean`)**:
  - Under `deriv (deriv f) 0 = 0`, Theorem 2.2, Theorem 2.3, Corollary 2.3, and Remark 2.2 hold as
    stated and are sharp on $f_\lambda(z) = \int_0^z (1 - \xi^2)^{-(1 + 2\lambda)/2}\,d\xi$
    (`IsOzakiCloseToConvex.norm_deriv_bounds_of_deriv_deriv_zero`,
    `IsOzakiCloseToConvex.norm_bounds_of_deriv_deriv_zero`,
    `IsOzakiCloseToConvex.preSchwarzianNorm_le_of_deriv_deriv_zero`,
    `preSchwarzianNorm_le_two_of_isConvexAnalytic_of_deriv_deriv_zero`,
    `one_sub_norm_sq_mul_norm_preSchwarzian_le_two_mul_norm_of_isConvexAnalytic`,
    `preSchwarzianNorm_ozakiExtremal`).
  - Without assuming $f''(0) = 0$, every $f \in \mathcal{F}_0(\lambda)$ satisfies the unrestricted
    bounds $(1 + |z|)^{-(1 + 2\lambda)} \le |f'(z)| \le (1 - |z|)^{-(1 + 2\lambda)}$ and
    $\|P_f\| \le 2(1 + 2\lambda)$ (`IsOzakiCloseToConvex.norm_deriv_bounds`,
    `IsOzakiCloseToConvex.preSchwarzianNorm_le_two_mul`).

---

### 2. Modulus Bars in Lemma A (Carrasco–Hernández Ratio Estimate)

- **Source location (`arXiv:2412.18284v1`)**: `main.tex`, Section 2, Lemma A (eq. (2.17),
  lines 334–339; compare equation (2.31), at line 487).
- **Note**: Line 337 prints the numerator of Lemma A as $(\phi(0) + |z|)^2$ without modulus
  bars around $\phi(0)$, whereas equation (2.31) (`\label{Eq-4.27}`, line 487; citing Carrasco and
  Hernández, *Anal. Math. Phys.* 13:22, 2023) writes $(\gamma + |z|)^2 / ((1 - \gamma^2)(1 - |z|^2))$
  with $\gamma = |\phi(0)|$.
- **Counterexample (`SchwarzianNorm.lean`)**: Even for a real-valued analytic self-map of $\mathbb{D}$,
  the constant map $\phi(z) = -1/2$ at $z = 1/2$ satisfies $|\phi(z)|^2 / (1 - |\phi(z)|^2) = 1/3$,
  whereas $(\phi(0) + |z|)^2 / ((1 - |\phi(0)|)^2 (1 - |z|^2)) = 0$
  (`not_lemmaA_literal_real_const`).
- **Amended statements (`SchwarzianNorm.lean`)**: For every holomorphic self-map
  $\phi : \mathbb{D} \to \mathbb{D}$ and $z \in \mathbb{D}$,
  $$\frac{|\phi(z)|^2}{1 - |\phi(z)|^2} \le \frac{(|\phi(0)| + |z|)^2}{(1 - |\phi(0)|^2)(1 - |z|^2)}
    \le \frac{(|\phi(0)| + |z|)^2}{(1 - |\phi(0)|)^2 (1 - |z|^2)}$$
  (`norm_sq_div_one_sub_norm_sq_le`, `norm_sq_div_one_sub_norm_sq_le_sq_one_sub`).

---

### 3. Sign of $(1 - 2\lambda) / 2$ and Omitted $f''(0) = 0$ Hypothesis in Theorem 2.4

- **Source location (`arXiv:2412.18284v1`)**: `main.tex`, Section 2, Theorem 2.4 (`\label{Th-4.4}`,
  lines 389–468; equations (2.20) (`\label{Eq-4.20}`, line 407) and (2.30) (`\label{Eq-4.32}`,
  line 457)).
- **Note**:
  1. For $\frac{1}{2} < \lambda \le 1$, the coefficient $\frac{1 - 2\lambda}{2}$ is negative, so
     applying the triangle inequality to $\left|\phi'(z) + \frac{1 - 2\lambda}{2}\phi(z)^2\right|$
     in equation (2.20) (line 407) requires $\left|\frac{1 - 2\lambda}{2}\right| = \frac{2\lambda - 1}{2}$
     rather than $\frac{1 - 2\lambda}{2}$. Similarly, for the extremal function
     $f_\lambda(z) = \int_0^z (1 - \xi^2)^{-(1 + 2\lambda)/2}\,d\xi$ (which satisfies
     $f_\lambda \in \mathcal{F}_0(\lambda)$ and $f_\lambda''(0) = 0$), one has
     $$S_{f_\lambda}(z) = \frac{1 + 2\lambda}{(1 - z^2)^2}\left(1 + \frac{1 - 2\lambda}{2} z^2\right),$$
     and along $z = r \in [0, 1)$ the expression $(1 + 2\lambda)\left(1 + \frac{1 - 2\lambda}{2} r^2\right)$
     attains its supremum $1 + 2\lambda$ at $r = 0$, rather than its limit
     $\frac{(1 + 2\lambda)(3 - 2\lambda)}{2}$ as $r \to 1^-$ (line 461).
  2. As in Theorems 2.2 and 2.3, the proof of Theorem 2.4 uses $f''(0) = 0$ at line 431 while the
     formal statement omits $f''(0) = 0$. (Note that at $\lambda = 1/2$, $\frac{1 - 2\lambda}{2} = 0$,
     so Corollary 2.4 at lines 470–476 giving $\|S_f\| \le 2$ for $f \in \mathcal{C}$ holds
     unconditionally without requiring $f''(0) = 0$.)
- **Counterexamples (`SchwarzianNorm.lean`)**:
  - For every $\lambda \in (1/2, 1]$, the extremal function $f_\lambda$ (`ozakiExtremal lam`) lies in
    $\mathcal{F}_0(\lambda)$ with $f_\lambda''(0) = 0$, yet at $z = 0$ satisfies
    $$(1 - |0|^2)^2 |S_{f_\lambda}(0)| = 1 + 2\lambda > \frac{(1 + 2\lambda)(3 - 2\lambda)}{2}$$
    (`ozakiExtremal_zero_violates_literal_schwarzian_bound`,
    `not_isSchwarzianBoundedBy_literal_ozakiExtremal`,
    `lt_schwarzianNorm_ozakiExtremal_of_half_lt`).
  - Without $f''(0) = 0$, the boundary function
    $g_\lambda(z) = \frac{(1 - z)^{-2\lambda} - 1}{2\lambda}$ (`ozakiBoundaryMap lam`) lies in
    $\mathcal{F}_0(\lambda)$ and has $\|S_{g_\lambda}\| = 2(1 + 2\lambda)(2\lambda - 1)$, which at
    $\lambda = 1$ equals $6 > 3 = 1 + 2\lambda$ (and already at $z = 1/2$ gives $27/8 > 3$;
    `ozakiBoundaryMap_one_violates_zero_secondDeriv_schwarzian_bound`,
    `schwarzianNorm_ozakiBoundaryMap`, `lt_schwarzianNorm_ozakiBoundaryMap`).
- **Sharp amended statement (`SchwarzianNorm.lean`)**: For every $\lambda \in [1/2, 1]$ and every
  $f \in \mathcal{F}_0(\lambda)$ with $f''(0) = 0$, Dieudonné's lemma yields the sharp bound
  $$\|S_f\| \le 1 + 2\lambda,$$
  attained by $f_\lambda$ with $\|S_{f_\lambda}\| = 1 + 2\lambda$
  (`IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_deriv_deriv_zero`,
  `IsOzakiCloseToConvex.schwarzianNorm_le_of_deriv_deriv_zero`, `schwarzianNorm_ozakiExtremal`).
  At $\lambda = 1/2$, $\|S_f\| \le 2$ holds across all $f \in \mathcal{C}$ without assuming
  $f''(0) = 0$ (`schwarzianNorm_le_two_of_isConvexAnalytic`).

---

### 4. Sign of $(1 - 2\lambda) / 2$ and Boundary Case $\gamma = 1$ in Theorem 2.5

- **Source location (`arXiv:2412.18284v1`)**: `main.tex`, Section 2, Theorem 2.5 (`\label{Th-4.5}`,
  lines 477–498).
- **Note**:
  1. Substituting Lemma A (equation (2.31)) into equation (2.25)
     (`\label{Eq-4.21}`, line 429) without absolute-value bars around $\frac{1 - 2\lambda}{2} \le 0$
     carries the negative sign into the stated bound
     $(1 + 2\lambda)\left(1 + \frac{1 - 2\lambda}{2}\frac{1 + \gamma}{1 - \gamma}\right)$ for
     $\gamma = |f''(0)| / (1 + 2\lambda)$. For $\lambda \in (1/2, 1]$ this expression is strictly
     less than $1 + 2\lambda$ at $\gamma = 0$, and becomes strictly negative when
     $\frac{2\lambda - 1}{2}\frac{1 + \gamma}{1 - \gamma} > 1$ (for instance at $\lambda = 1$,
     $\gamma = 4/5$, where it equals $-21/2 < 0$).
  2. For $f \in \mathcal{F}_0(\lambda)$, the ratio $\gamma = |\phi(0)| = |f''(0)| / (1 + 2\lambda)$
     satisfies $0 \le \gamma \le 1$, and the boundary value $\gamma = 1$ is attained on
     $\mathcal{F}_0(\lambda)$ by $g_\lambda(z) = \frac{(1 - z)^{-2\lambda} - 1}{2\lambda}$ (where
     $\phi(z) \equiv 1$ and $1 - \gamma = 0$).
- **Counterexamples (`SchwarzianNorm.lean`)**:
  - `ozakiExtremal_violates_literal_secondDerivRatio_bound` provides a counterexample to the literal inequality for every
    $\lambda \in (1/2, 1]$ at $\gamma = 0$.
  - `exists_isOzakiCloseToConvex_literal_secondDerivRatio_rhs_neg` exhibits an explicit member of
    $\mathcal{F}_0(1)$ with $\gamma = 4/5 < 1$ for which the literal right-hand side is $-21/2 < 0$.
  - `ozakiSecondDerivRatio_ozakiBoundaryMap` and `schwarzianNorm_ozakiBoundaryMap` exhibit
    $\gamma = 1$ with $\|S_{g_\lambda}\| = 2(1 + 2\lambda)(2\lambda - 1)$.
- **Amended statements (`SchwarzianNorm.lean`)**: Let $\gamma = |f''(0)| / (1 + 2\lambda) \in [0, 1]$
  (`ozakiSecondDerivRatio lam f`) for $f \in \mathcal{F}_0(\lambda)$ ($\frac{1}{2} \le \lambda \le 1$):
  - Whenever $\gamma < 1$, $\phi$ maps $\mathbb{D}$ into $\mathbb{D}$ and
    $$(1 - |z|^2)^2 |S_f(z)| \le (1 + 2\lambda)\left(1 + \frac{2\lambda - 1}{2}\frac{(\gamma + |z|)^2}{1 - \gamma^2}\right)
      \le (1 + 2\lambda)\left(1 + \frac{2\lambda - 1}{2}\frac{1 + \gamma}{1 - \gamma}\right)$$
    (`IsOzakiCloseToConvex.one_sub_norm_sq_sq_mul_norm_schwarzian_le_of_secondDerivRatio_lt_one`,
    `IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_lt_one`).
  - When $\gamma = 1$, $\phi$ is a unimodular constant and
    $\|S_f\| \le 2(1 + 2\lambda)(2\lambda - 1)$, attained by $g_\lambda$
    (`IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_eq_one`,
    `schwarzianNorm_ozakiBoundaryMap`).

## Source & Attribution

- **Title**: *Pre-Schwarzian and Schwarzian norm Estimates for class of Ozaki Close-to-Convex functions*
- **Author(s)**: Molla Basir Ahamed, Rajesh Hossain
- **Copyright**: Copyright © 2024 Molla Basir Ahamed, Rajesh Hossain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.18284 (`arXiv:2412.18284v1`, `arXiv:2412.18284v1`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, lemmas, theorems, corollaries, remarks, and sharpness
constructions in Sections 1–3 of `arXiv:2412.18284v1` under standard Lean axioms (with no custom
axioms or imported megatheorems). Statement discrepancies in Section 2 (omission of the standing
assumption $f''(0) = 0$ in Theorem 2.2, Theorem 2.3, Corollary 2.3, Remark 2.2, and Theorem 2.4;
missing modulus bars around $\phi(0)$ in Lemma A; and missing absolute-value bars around
$(1 - 2\lambda)/2 \le 0$ in Theorem 2.4 and Theorem 2.5 together with the $\gamma = 1$ boundary
case) are documented in `## Formalization Notes` with explicit counterexamples and sharp repaired
theorems.

All paper-specific declarations are placed in `namespace Papers.arxiv_2412_18284` and exported
via [`Papers/arxiv_2412_18284.lean`](Papers/arxiv_2412_18284/).

## Section-to-Module Mapping

| Paper Section & Results (`arXiv:2412.18284v1`) | Lean Module | Key Declarations (`Papers.arxiv_2412_18284`) |
|:--- |:--- |:--- |
| Section 1 (hyperbolic Schwarzian norm, Definition 1.1 of $\mathcal{F}(\lambda)$ and $\mathcal{F}_0(\lambda)$, Ozaki–Kaplan univalence) & Section 2 (Theorem 2.1, Corollaries 2.1–2.2) | [`OzakiClasses.lean`](Papers/arxiv_2412_18284/OzakiClasses.lean) | `schwarzianNorm`, `IsOzakiClass`, `IsOzakiCloseToConvex`, `IsOzakiClass.isCloseToConvex`, `IsOzakiClass.isSchlicht`, `ozakiDominant`, `ozakiSchwarzMap`, `ozakiReducedFunction`, `isOzakiCloseToConvex_iff_re_ge`, `isOzakiCloseToConvex_iff_norm_sub_le` |
| Section 2 (Theorem 2.2 distortion and growth, Theorem 2.3 pre-Schwarzian norm, Corollary 2.3, Remark 2.2, extremal family $f_\lambda$, and $f''(0) \neq 0$ counterexamples) | [`OzakiDistortion.lean`](Papers/arxiv_2412_18284/OzakiDistortion.lean) | `IsOzakiCloseToConvex.norm_deriv_bounds_of_deriv_deriv_zero`, `IsOzakiCloseToConvex.norm_bounds_of_deriv_deriv_zero`, `IsOzakiCloseToConvex.norm_deriv_bounds`, `IsOzakiCloseToConvex.preSchwarzianNorm_le_of_deriv_deriv_zero`, `ozakiExtremal`, `preSchwarzianNorm_ozakiExtremal`, `halfPlaneConvexMap` |
| Section 2 (Lemma A, Theorem 2.4 Schwarzian norm under $f''(0) = 0$ via Dieudonné's lemma, Corollary 2.4 convex Schwarzian bound, Theorem 2.5 general $|f''(0)|$ estimates, and counterexamples) | [`SchwarzianNorm.lean`](Papers/arxiv_2412_18284/SchwarzianNorm.lean) | `norm_sq_div_one_sub_norm_sq_le`, `IsOzakiClass.schwarzian_eq_ozakiReducedFunction`, `IsOzakiCloseToConvex.schwarzianNorm_le_of_deriv_deriv_zero`, `schwarzianNorm_ozakiExtremal`, `schwarzianNorm_le_two_of_isConvexAnalytic`, `ozakiSecondDerivRatio`, `IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_lt_one`, `IsOzakiCloseToConvex.schwarzianNorm_le_of_secondDerivRatio_eq_one`, `ozakiBoundaryMap` |
| Section 1.2 (planar harmonic mappings, second complex dilatation, Hernández–Martín harmonic pre-Schwarzian and Schwarzian) & Section 3 (class $\mathcal{G}(\beta)$, non-univalence for $\beta > 1$, Theorem 3.1 and sharpness) | [`HarmonicPreSchwarzian.lean`](Papers/arxiv_2412_18284/HarmonicPreSchwarzian.lean) | `harmonicMap`, `IsNormalizedSensePreservingHarmonic`, `secondComplexDilatation`, `harmonicPreSchwarzian`, `harmonicSchwarzian`, `harmonicPreSchwarzianNorm`, `IsOzakiUmezawaAnalytic`, `exists_isOzakiUmezawaAnalytic_not_isSchlicht_of_one_lt`, `IsHarmonicOzakiUmezawa`, `IsHarmonicOzakiUmezawa.harmonicPreSchwarzianNorm_le`, `harmonicPreSchwarzianNorm_ozakiUmezawaExtremal`, `isGreatest_harmonicPreSchwarzianNorm_isHarmonicOzakiUmezawa` |

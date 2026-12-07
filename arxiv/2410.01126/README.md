# Upper Bounds on Polynomial Root Separation (`arXiv:2410.01126v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

A complete, `sorry`-free Lean 4 formalization of Greg Knapp and Chi Hoi Yip, *"Upper Bounds on Polynomial Root Separation"*, Bull. Aust. Math. Soc. 112 (2025) 274–289 (`arXiv:2410.01126v2`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Upper Bounds on Polynomial Root Separation*
- **Author(s)**: Greg Knapp, Chi Hoi Yip
- **Copyright**: Copyright © 2024 Greg Knapp, Chi Hoi Yip (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.01126 (`arXiv:2410.01126v2`); DOI: https://doi.org/10.1017/S0004972724001199; Bull. Aust. Math. Soc. 112 (2025) 274-289
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** Lehmer's Mahler measure conjecture (`Polynomial.LehmerMahlerConjecture`, `PaperLib.NumberTheory.Height.MahlerSeparation`, Section 1, Conjecture 1.4) is formalized as a `Prop` predicate and proved equivalent to the separation-window formulation (`Papers.arxiv_2410_01126.lehmerMahlerConjecture_iff_sep_window`, Section 1, lines 125–127).

---

## Scope & Verification Summary

- **Axiom footprint**: Every theorem in `Papers/arxiv-2410.01126/` and `PaperLib/NumberTheory/Height/MahlerSeparation.lean` is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.
- **Lehmer's conjecture**: Lehmer's Mahler measure conjecture (`Polynomial.LehmerMahlerConjecture`, Section 1, Conjecture 1.4) is formalized as a `Prop` predicate and proved equivalent to the separation-window formulation (`lehmerMahlerConjecture_iff_sep_window`, Section 1, lines 125–127).
- **Formalization notes**: Two mathematical discrepancies in the compiled preprint (`arXiv:2410.01126v2`)—the unconditional claim $\operatorname{abs\,sep}(f) \leq \sep(f)$ at Section 1, line 117, and the unoriented inequality `eq:mOfGLowerBound` at Section 3, line 269—are formalized with concrete counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes).

---

## Module Map

- [`Papers/arxiv-2410.01126.lean`](Papers/arxiv_2410_01126/) — Root umbrella module exporting all paper declarations.
- [`PaperLib/NumberTheory/Height/MahlerSeparation.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumberTheory/Height/MahlerSeparation.lean) — Reusable paper-independent library module defining `Polynomial.rootSeparation`, `Polynomial.absRootSeparation`, Mahler's 1964 lower bounds, the discriminant upper bound, and `Polynomial.LehmerMahlerConjecture`.
- [`Papers/arxiv-2410.01126/Defs.lean`](Papers/arxiv_2410_01126/Defs.lean) — Paper abbreviations (`sep`, `mahlerMeasure`, `absSep`), Mahler lower/upper bounds, real root signatures `HasSignature`, and the Section 1 line 117 absolute-separation counterexamples and repair.
- [`Papers/arxiv-2410.01126/OptimalExponent.lean`](Papers/arxiv_2410_01126/OptimalExponent.lean) — Proof of Theorem 1.2 (`thm:optimalExponent`) in both the complex and real minimum-modulus nonreal root cases, plus the Lehmer separation-window reduction.
- [`Papers/arxiv-2410.01126/ExponentOptimality.lean`](Papers/arxiv_2410_01126/ExponentOptimality.lean) — Gauss circle lattice-point bounds and Gaussian-integer polynomial families `f_t` and `g_t` demonstrating optimality of the $n^{-1/2}$ degree dependence in Theorem 1.2.
- [`Papers/arxiv-2410.01126/TotallyReal.lean`](Papers/arxiv_2410_01126/TotallyReal.lean) — Proof of Lemma 3.4 (`lem:binom`), Wendel's Gamma inequality, Proposition 3.1 (`totallyRealSeparationProp` and `eq:asymp`) with the $6.33 / n$ and $(2e + o(1)) / n$ bounds, asymptotic sharpness family `totallyRealSharpPoly`, and the Section 3 line 269 counterexample and repair.
- [`Papers/arxiv-2410.01126/CubicSeparation.lean`](Papers/arxiv_2410_01126/CubicSeparation.lean) — Proof of Proposition 3.2 (`cubicSeparationProp`) for cubic polynomials with one real root (`sep(f) ≤ √(3 * M(f))`) and its sharp witness $X^3 - 1$.
- [`Papers/arxiv-2410.01126/QuarticAndMain.lean`](Papers/arxiv_2410_01126/QuarticAndMain.lean) — Proof of Proposition 3.3 (`quarticSig02Prop`) for quartic polynomials with no real roots (`sep(f) ≤ √2 * M(f)^(1/4)`) and its sharp family $X^4 + 4t^4$, Theorem 1.3 (`thm:improvedConstant`), and joint intended-domain non-vacuity checks.

---

## Result Correspondence (`arXiv:2410.01126v2`)

| Source Location (`upper_bounds_on_polynomial_root_separation.tex`) | Lean Declaration(s) |
| :--- | :--- |
| Definition 1 (`def:separation`, line 64) | `Papers.arxiv_2410_01126.sep`, `sep_def`, `Polynomial.rootSeparation` |
| Definition 2 (`def:mahlerMeasure`, line 70) | `Papers.arxiv_2410_01126.mahlerMeasure`, `mahlerMeasure_def`, `Polynomial.mahlerMeasure` |
| Theorem 1.1 (`thm:mahlerLowerBound`, line 80) | `mahlerLowerBound`, `mahlerLowerBound_int` |
| Section 1 trivial & discriminant upper bounds (lines 95–98) | `trivialUpperBound_two_mul_mahler`, `discrUpperBound_mahler` |
| Theorem 1.2 (`thm:optimalExponent`, line 101) | `optimalExponent_complex`, `optimalExponent_real_nonreal_min`, `optimalExponent_real_no_real_roots` |
| Section 1, footnote 2 (real signature `(t, s)`, line 105) | `HasSignature`, `hasSignature_iff`, `HasSignature.natDegree_eq` |
| Theorem 1.3 (`thm:improvedConstant`, line 107) | `improvedConstant`, `tendsto_mul_improvedConstant_zero`, `improvedConstant_bound`, `improvedConstant_uniform_totallyReal` |
| Section 1, line 117 (`abs\,sep`, note & repair) | `absSep`, `absSep_counterexample_cubic`, `absSep_counterexample_totallyReal`, `absSep_counterexample_quartic`, `absSep_le_sep_of_injOn_norm` |
| Conjecture 1.4 (Lehmer's Conjecture, line 121) | `Polynomial.LehmerMahlerConjecture`, `Polynomial.lehmerMahlerConjecture_iff_monic` |
| Section 1 separation-window reduction (lines 125–127) | `mahlerMeasure_gt_of_mahlerLowerBound_int`, `mahlerMeasure_ge_of_optimalExponent`, `sep_mem_window_of_mahlerMeasure_lt`, `lehmerMahlerConjecture_iff_sep_window` |
| Section 2, line 158 (`eq:numSmallRoots`) | `ncard_rootSet_norm_lt_lt` |
| Section 2, line 195 (Gauss circle lattice-point bound) | `gaussCircleCount_bounds` |
| Section 2, lines 197–202 (complex optimality family `f_t`) | `exists_optimalExponent_complex_family` |
| Section 2, lines 204–212 (real optimality family `g_t`) | `exists_optimalExponent_real_family` |
| Proposition 3.1 (`totallyRealSeparationProp`, `eq:asymp`, line 224) | `totallyRealSeparation_explicit_asymp`, `totallyRealSeparation_const`, `tendsto_C_real`, `totallyRealSharpPoly`, `totallyRealSeparation_asymp_sharp` |
| Proposition 3.2 (`cubicSeparationProp`, line 233) | `cubicSeparation_of_sig_one_one`, `cubicSeparation_of_one_real_root`, `cubicSeparation_optimal_witness` |
| Proposition 3.3 (`quarticSig02Prop`, line 237) | `quarticSig02Separation_of_sig_zero_two`, `quarticSig02Separation_of_no_real_roots`, `quarticSig02SharpPoly`, `quarticSig02Separation_sharp` |
| Lemma 3.4 (`lem:binom`, line 245) | `binom_middle_le` |
| Section 3, line 269 (`eq:mOfGLowerBound`, note & repair) | `eq_mOfGLowerBound_counterexample`, `opposite_sign_arithPoly_mahler_ge` |
| Section 3, line 275 (Wendel's Gamma inequality) | `wendel_gamma_half` |

---

## Formalization Notes

This section records two mathematical discrepancies identified in the compiled LaTeX source of Greg Knapp and Chi Hoi Yip, *"Upper Bounds on Polynomial Root Separation"* (`arXiv:2410.01126v2`, `upper_bounds_on_polynomial_root_separation.tex`), together with formal counterexamples and sharp repairs proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Section 1, line 117: `abs sep(f) ≤ sep(f)` and transfer of upper bounds to `abs sep(f)`

- **Source location**: `upper_bounds_on_polynomial_root_separation.tex:117` (`arXiv:2410.01126v2`, Section 1).
- **Compiled statement**: Following Definition 1 (`def:separation`) and Theorems 1.2 and 1.3, the source defines the absolute root separation
  $$\operatorname{abs\,sep}(f) = \min_{|\alpha_i| \neq |\alpha_j|} \bigl||\alpha_i| - |\alpha_j|\bigr|$$
  and states that *"each of our main theorems produce the same bounds on absolute separation ... since we have $\operatorname{abs\,sep}(f) \leq \sep(f)$ for all $f$."*
- **Mathematical discrepancy**: The inequality $\operatorname{abs\,sep}(f) \leq \sep(f)$ holds only when distinct roots of $f$ have distinct moduli (`Set.InjOn norm (f.rootSet ℂ)`). Whenever $f$ has at least two distinct complex roots of equal modulus (for instance, a pair of nonreal complex conjugate roots or a pair $\pm r$ of real roots) and a third root of distinct modulus, $\sep(f)$ is bounded above by the distance between the equal-modulus roots while $\operatorname{abs\,sep}(f)$ ignores equal-modulus pairs and can be arbitrarily large, exceeding both $\sep(f)$ and the upper bounds in Theorems 1.2 and 1.3.
- **Formal counterexamples (`Papers/arxiv-2410.01126/Defs.lean`)**:
  1. `Papers.arxiv_2410_01126.absSep_counterexample_cubic` (signature $(1, 1)$): $f(X) = (X^2 + 1)(X - 10) \in \mathbb{R}[X]$ is monic and separable of degree $3$ with signature $(1, 1)$, roots $\{i, -i, 10\}$, Mahler measure $M(f) = 10$, $\sep(f) = |i - (-i)| = 2$, and $\operatorname{abs\,sep}(f) = |10 - 1| = 9$. Thus $\sep(f) < \operatorname{abs\,sep}(f)$, $\sqrt{3 M(f)} = \sqrt{30} < 9$, and $2 M(f)^{1/2} = 2\sqrt{10} < 9$.
  2. `Papers.arxiv_2410_01126.absSep_counterexample_totallyReal` (signature $(4, 0)$): $f(X) = (X^2 - 1)(X - 100)(X - 200) \in \mathbb{R}[X]$ is monic and separable of degree $4$ with signature $(4, 0)$, roots $\{1, -1, 100, 200\}$, Mahler measure $M(f) = 20000$, $\sep(f) = 2$, and $\operatorname{abs\,sep}(f) = 99$, violating $(6.33 / 4) M(f)^{1/3} < \operatorname{abs\,sep}(f)$.
  3. `Papers.arxiv_2410_01126.absSep_counterexample_quartic` (signature $(0, 2)$): $f(X) = (X^2 + 1)(X^2 + 10000) \in \mathbb{R}[X]$ is monic and separable of degree $4$ with signature $(0, 2)$, roots $\{\pm i, \pm 100 i\}$, Mahler measure $M(f) = 10000$, $\sep(f) = 2$, and $\operatorname{abs\,sep}(f) = 99$, violating $\sqrt{2} M(f)^{1/4} = 10\sqrt{2} < 99$.
- **Sharp repair**: Assuming `Set.InjOn norm (f.rootSet ℂ)` (distinct complex roots have distinct moduli), `Papers.arxiv_2410_01126.absSep_le_sep_of_injOn_norm` (backed by `Polynomial.absRootSeparation_le_rootSeparation_of_injOn_norm` in `PaperLib/NumberTheory/Height/MahlerSeparation.lean`) proves $\operatorname{abs\,sep}(f) \leq \sep(f)$, under which every upper bound on $\sep(f)$ transfers directly to $\operatorname{abs\,sep}(f)$.

### 2. Section 3, line 269 (`eq:mOfGLowerBound`): Orientation of $(T, S)$ in the opposite-sign bound

- **Source location**: `upper_bounds_on_polynomial_root_separation.tex:269` (`arXiv:2410.01126v2`, Section 3, proof of Proposition 3.1 `totallyRealSeparationProp`, `eq:mOfGLowerBound`).
- **Compiled statement**: In the case where not all roots of $g(x) = \prod_{i=1}^T (x - \beta - r i) \cdot (x - \beta) \cdot \prod_{j=1}^S (x - \beta + r j)$ have the same sign (so $T, S \geq 1$, $T + S + 1 = n$, and $|\beta| \leq r/2$), the proof reduces by $g(-x)$ to $\beta \leq 0$ and asserts
  $$M(g) \geq \prod_{i=1}^T |\beta + r i| \cdot \prod_{j=1}^S |\beta - r j| \geq \prod_{i=1}^T \left(r i - \frac{r}{2}\right) \cdot \prod_{j=1}^S \left(r j + \frac{r}{2}\right) = r^{n-1} \prod_{i=1}^T \left(i - \frac{1}{2}\right) \cdot \prod_{j=1}^S \left(j + \frac{1}{2}\right).$$
- **Mathematical discrepancy**: When $-r/2 \leq \beta \leq 0$, the first set of factors satisfies $|\beta + r i| = r i + \beta \geq r i - r/2$, whereas for the second set of factors $|\beta - r j| = r j - \beta \leq r j + r/2$ (with strict inequality whenever $\beta > -r/2$). Consequently, the asserted product lower bound can fail whenever $T < S$—both at $\beta = 0$ and for small $\beta < 0$ (e.g. $\beta = -0.01$, $r = 2$, $T = 1$, $S = 4$). The condition $\beta \leq 0$ alone does not ensure $T \geq S$.
- **Formal counterexample (`Papers/arxiv-2410.01126/TotallyReal.lean`)**:
  - `Papers.arxiv_2410_01126.eq_mOfGLowerBound_counterexample`: The degree-$6$ monic separable totally real polynomial $g(x) = (x - 2) x (x + 2)(x + 4)(x + 6)(x + 8)$ has $\sep(g) = r = 2$, closest root $\beta = 0 \leq 0$, $T = 1$ positive root, and $S = 4$ negative roots, yet
    $$M(g) = 2 \cdot 1 \cdot 2 \cdot 4 \cdot 6 \cdot 8 = 768 < 945 = 2^5 \cdot \left(1 - \frac{1}{2}\right) \cdot \prod_{j=1}^4 \left(j + \frac{1}{2}\right).$$
- **Sharp repair**: Replacing $(T, S)$ with $(\max(T, S), \min(T, S))$ repairs the inequality unconditionally for all $r > 0$ and all $-r/2 \leq \beta \leq r/2$: pairing $k \in \{1, \dots, \min(T, S)\}$ gives $(k - |\beta|/r)(k + |\beta|/r) = k^2 - (|\beta|/r)^2 \geq k^2 - 1/4 = (k - 1/2)(k + 1/2)$, and the remaining factors $k \in \{\min(T, S) + 1, \dots, \max(T, S)\}$ satisfy $k \pm |\beta|/r \geq k - 1/2$ (`opposite_sign_arithPoly_mahler_ge` in `Papers/arxiv-2410.01126/TotallyReal.lean`). Since $M(g) = \prod \max(1, |\text{root}|) \geq \prod |\text{root}|$ holds for all $r > 0$ (including $r < 1$, where the middle factor $x - \beta$ also contributes $\max(1, |\beta|) \geq 1$), all downstream factorial, Gamma, and asymptotic estimates in Proposition 3.1 follow unchanged.

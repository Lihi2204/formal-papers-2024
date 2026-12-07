# A Natural Correspondence Between Quasiconcave Functions and Fuzzy Norms

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

- **Authors**: Javier Cabello Sánchez, Daniel Morales González
- **Publication**: *Fuzzy Sets and Systems* **466** (2023), 108413, DOI: `10.1016/j.fss.2022.10.005`
- **arXiv version**: `arXiv:2402.01283v1` (`QCfuzzyv2.tex`)
- **Umbrella module**: `Papers.arxiv_2402_01283` (`Papers/arxiv_2402_01283.lean`)
- **Namespace**: `Papers.arxiv_2402_01283` (all `FuzzyNorm.*` declarations live in `Papers.arxiv_2402_01283.FuzzyNorm`)
- **Axiom footprint**: standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`, zero custom or external axioms, and zero omitted sections.

## Formalization Notes

**Paper**: Javier Cabello Sánchez and Daniel Morales González, *A natural correspondence between
quasiconcave functions and fuzzy norms*, *Fuzzy Sets and Systems* **466** (2023), 108413
(`arXiv:2402.01283v1`, compiled source `QCfuzzyv2.tex`).

Below we record three statement discrepancies encountered while formalizing `arXiv:2402.01283v1`,
each accompanied by a compiling counterexample on genuine vector-space carriers and the
corresponding amended Lean theorem.

---

### 1. Section 2, Definition of $\mathcal{A}$ (line 180) and Theorem 2.1 (lines 187–198): Nonnegativity of $f$

- **Source statement (`QCfuzzyv2.tex`, lines 180–198, `arXiv:2402.01283v1`)**: While the abstract
  (lines 91–93), introduction (line 113), and Section 3 (line 319) write $f \colon X \to [0, 1]$,
  Section 2 (line 180) defines $\mathcal{A}$ as the set of quasiconcave functions
  $f \colon X \to \mathbb{R}$ satisfying `(A1)`, `(A2)`, and `(A3)`, and Theorem 2.1 states that
  $f \mapsto N_f$ (with $N_f(x, t) = f(x / t)$ for $t \neq 0$ and $0$ for $t = 0$) is a bijection
  from $\mathcal{A}$ onto the set $\mathcal{F}$ of fuzzy norms on $X$.
- **Note**: The upper bound $f(x) \le 1$ follows automatically from quasiconcavity,
  $f(0) = 1$, and $f(-x) = f(x)$ (`FuzzyNorm.le_map_zero_of_quasiconcaveOn_of_even`,
  `FuzzyNorm.AdmissibleQuasiconcave.le_one`). However, the lower bound $0 \le f(x)$ does not follow
  from quasiconcavity and `(A1)`–`(A3)`: on any nontrivial normed space $(X, \|\cdot\|)$ over
  $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$, the function $f(x) = 1 - \|x\|$ is concave (hence
  quasiconcave) and satisfies `(A1)`, `(A2)`, and `(A3)`, yet for $\|x\| > 1$ one has
  $N_f(x, 1) = 1 - \|x\| < 0 \notin [0, 1]$, and Condition `(N4)` also fails at $t = 0, s = 1$
  since $N_f(x + 0, 0 + 1) = 1 - \|x\| < 0 = \min\{N_f(x, 0), N_f(0, 1)\}$.
- **Lean counterexample**: `FuzzyNorm.normComplementFun` in
  `Papers/arxiv_2402_01283/Characterization.lean`, with satisfaction of quasiconcavity and
  `(A1)`–`(A3)` proved in `FuzzyNorm.concaveOn_normComplementFun`,
  `FuzzyNorm.quasiconcaveOn_normComplementFun`, `FuzzyNorm.normComplementFun_zero`,
  `FuzzyNorm.eq_zero_of_forall_normComplementFun_smul`,
  `FuzzyNorm.tendsto_normComplementFun_smul_zero`, and
  `FuzzyNorm.normComplementFun_smul_eq_norm_smul`, and failure of both `[0, 1]` range and `(N4)`
  proved in `FuzzyNorm.exists_rawFuzzyNormOfFun_normComplementFun_neg`,
  `FuzzyNorm.exists_rawFuzzyNormOfFun_normComplementFun_not_min_le_add`,
  `FuzzyNorm.not_exists_fuzzyNorm_eq_rawFuzzyNormOfFun_normComplementFun`, and
  `FuzzyNorm.rawFuzzyNormOfFun_normComplementFun_real_two` (on $X = \mathbb{R}$ at $x = 2, t = 1$).
- **Formalized statement**: Including $0 \le f(x)$ (`FuzzyNorm.IsAdmissibleQuasiconcave` and
  `FuzzyNorm.AdmissibleQuasiconcave`, matching $f \colon X \to [0, 1]$ in the abstract and
  Section 3) yields the bijection `FuzzyNorm.admissibleQuasiconcaveEquiv`
  (`FuzzyNorm.bijective_toFuzzyNorm` and `FuzzyNorm.subtypeAdmissibleQuasiconcaveEquiv`). (Note
  also a minor typographical slip on line 236 of the proof of `(A1)` for $f_N$, which writes
  $f_N(x) = N(x, 1) \neq 1$ where `(N2)` yields $t > 0$ with $f_N(x / t) = N(x, t) \neq 1$.)

---

### 2. Section 3.1, Theorem 3.9 (lines 380–386): Boundary Scale $t_0 = 0$

- **Source statement (`QCfuzzyv2.tex`, lines 380–386, `arXiv:2402.01283v1`)**: For a
  finite-dimensional fuzzy normed linear space $(X, N)$ and $t_0 \ge 0$, Theorem 3.9 states that
  fuzzy continuity of $N(\cdot, t_0)$ is equivalent to its continuity, that $N(\cdot, t_0)$ is
  always continuous at $0$, and that if $N(x_0, t_0) < 1$, then $N(\cdot, t_0)$ is continuous at
  $x_0 \neq 0$ if and only if $t \mapsto N(x_0, t)$ (printed $t \mapsto N(t, \cdot)$) is continuous
  at $t_0$.
- **Note**: The first two assertions hold for all $t_0 \ge 0$. For the radial equivalence in
  the final assertion, line 397 of the proof restricts attention to $t_0 \in (0, \infty)$. At the
  boundary $t_0 = 0$, Condition `(N1)` gives $N(x, 0) = 0$ for every $x \in X$, so
  $N(x_0, 0) = 0 < 1$ and $x \mapsto N(x, 0)$ is identically $0$ (hence continuous at every
  $x_0 \neq 0$); however, a general fuzzy norm need not satisfy $\lim_{t \to 0^+} N(x_0, t) = 0$.
  Specifically, on $X = \mathbb{R}$, the fuzzy norm defined by $N(x, 0) = 0$ and
  $N(x, t) = \frac{1}{2} + \frac{1}{2}\frac{t}{t + |x|}$ for $t > 0$ satisfies all fuzzy-norm
  axioms `(N1)`–`(N5)`, and at $x_0 = 1 \neq 0$ and $t_0 = 0$ one has $N(1, 0) = 0 < 1$ and
  continuity of $x \mapsto N(x, 0)$ at $1$, whereas $\lim_{t \to 0^+} N(1, t) = \frac{1}{2} \neq 0$,
  so $t \mapsto N(1, t)$ is discontinuous at $t_0 = 0$.
- **Lean counterexample**: `FuzzyNorm.halfFloorStandard` and
  `FuzzyNorm.halfFloorStandard_real_counterexample_at_zero` (together with
  `FuzzyNorm.continuousAt_halfFloorStandard_eval_zero`,
  `FuzzyNorm.not_continuousAt_halfFloorStandard_one_zero`, and
  `FuzzyNorm.not_continuousAt_extendReal_halfFloorStandard_one_zero`) in
  `Papers/arxiv_2402_01283/FiniteDimensional.lean`.
- **Formalized statement**: The first two parts of Theorem 3.9 are proved for all $t_0 \ge 0$ in
  `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt`,
  `FuzzyNorm.fuzzyContinuous_eval_iff_continuous`, `FuzzyNorm.continuousAt_zero`, and
  `FuzzyNorm.fuzzyContinuousAt_eval_zero`; the radial continuity equivalence is proved for all
  $t_0 > 0$ with $N(x_0, t_0) < 1$ in `FuzzyNorm.continuousAt_eval_iff_continuousAt_scale`,
  `FuzzyNorm.continuousAt_eval_iff_continuousAt_extendReal`, and
  `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt_scale`.

---

### 3. Section 3.2, Theorem 3.11 (lines 431–479) and Remark 3.12: Nonzero Restriction in `(N6')` and Monotonicity Proof Direction

- **Source statement (`QCfuzzyv2.tex`, lines 431–488, `arXiv:2402.01283v1`)**: Theorem 3.11 states
  Condition `(N6')` on line 434 as *"For every $x \in X$, $N(x, t)$ converges to $0$ when
  $t \to 0$"* (and Remark 3.12 on lines 483–484 similarly quantifies eventual vanishing over
  *"every $x$"*), and concludes that $p_\alpha(x) = \inf\{t > 0 : N(x, t) > \alpha\}$ defines an
  ascending family $\mathcal{P} = \{p_\alpha : \alpha \in (0, 1)\}$ of norms on $X$. In lines
  474–478 of the proof, monotonicity is written for $\alpha \ge \beta$ as $p_\alpha(x) \le p_\beta(x)$
  *"because $N(x, t) > \beta$ implies $N(x, t) > \alpha$"*.
- **Note**:
  1. At $x = 0$, Condition `(N2)` requires $N(0, t) = 1$ for every $t > 0$, so
     $\lim_{t \to 0^+} N(0, t) = 1 \neq 0$ in every fuzzy normed linear space; literal
     quantification over $x = 0$ in `(N6')` would therefore leave no fuzzy normed linear space
     satisfying the hypothesis. Line 452 of the proof itself uses the intended nonzero restriction
     (*"for every $x \neq 0$, $\lim_{t \to 0} N(x, t) = 0$ by `(N6')`"*).
  2. In lines 474–478 of the proof, both implications are reversed: for $\beta \le \alpha$, the
     implication is $N(x, t) > \alpha \Rightarrow N(x, t) > \beta$, giving the inclusion
     $\{t > 0 : N(x, t) > \alpha\} \subseteq \{t > 0 : N(x, t) > \beta\}$ and therefore
     $p_\beta(x) \le p_\alpha(x)$, which confirms the theorem's conclusion that
     $\alpha \mapsto p_\alpha$ is ascending (`Monotone`).
- **Lean counterexample**: `FuzzyNorm.not_tendsto_zero_at_zero`,
  `FuzzyNorm.not_tendsto_extendReal_zero_at_zero`, and `FuzzyNorm.not_forall_tendsto_zero` (showing
  no fuzzy norm satisfies $\lim_{t \to 0^+} N(x, t) = 0$ at $x = 0$), together with
  `FuzzyNorm.decompSeminorm_standard_strictMono` (showing $p_\beta(x) < p_\alpha(x)$ for
  $0 \le \beta < \alpha < 1$ and $x \neq 0$ on the standard fuzzy norm, refuting
  $p_\alpha(x) \le p_\beta(x)$ for $\alpha > \beta$) in `Papers/arxiv_2402_01283/Decomposition.lean`.
- **Formalized statement**: Formulating `(N6')` on $x \neq 0$ (`FuzzyNorm.IsN6Prime`, and analogously
  for `(N6)` in `FuzzyNorm.isN6_iff_eventually_zero`) makes `(N6')` both necessary and sufficient
  for every $p_\alpha$ ($\alpha \in (0, 1)$) to separate points (`FuzzyNorm.decompSeminorm_eq_zero_iff`,
  `FuzzyNorm.forall_decompSeminorm_eq_zero_iff_isN6Prime`), equipping $X$ with an ascending family
  of seminorms (`FuzzyNorm.decompSeminorm_mono`, `FuzzyNorm.monotone_decompFamily`) and genuine
  normed-space structures (`FuzzyNorm.DecompSpace`, `FuzzyNorm.normedAddCommGroupOfDecomp`). (In
  addition, lines 502–503 of Section 3.3 informally recall $N_{\mathbb{K}}(x, t)$ with swapped
  branches ($1$ if $|x| \le t$ and $0$ if $|x| > t$), which would violate `(N1)` at $(0, 0)$,
  relative to Definition 3.3, Eq. (1); `FuzzyNorm.scalarField` follows Definition 3.3, Eq. (1).)

## Source & Attribution

- **Title**: *A natural correspondence between quasiconcave functions and fuzzy norms*
- **Author(s)**: Javier Cabello Sánchez, Daniel Morales González
- **Copyright**: Copyright © 2024 Javier Cabello Sánchez, Daniel Morales González (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.01283 (`arXiv:2402.01283`); DOI: https://doi.org/10.1016/j.fss.2022.10.005; Fuzzy Sets and Systems Volume 466, 30 August 2023, 108413
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Overview and Scope

This directory formalizes the entirety of `arXiv:2402.01283v1` over both real and complex scalar
fields (`[RCLike 𝕜]`):

1. **Bag–Samanta fuzzy norms and continuity (`FuzzyNorm.lean`)**: unit-interval fuzzy sets, fuzzy
   norms $N \colon X \times [0, \infty) \to [0, 1]$ (`FuzzyNorm 𝕜 X`), scale monotonicity,
   equivalence with real-line fuzzy norms vanishing on $(-\infty, 0)$
   (`FuzzyNorm.equivRealFuzzyNorm`), the standard fuzzy norm $N_{\|\cdot\|}(x, t) = t / (t + \|x\|)$
   (`FuzzyNorm.standard`), the scalar-field fuzzy norm $N_{\mathbb{K}}$ (`FuzzyNorm.scalarField`),
   Conditions `(N6)`, `(N6')`, and `(N7)`, and the Bag–Samanta equivalence between fuzzy continuity
   and sequential fuzzy continuity (`FuzzyNorm.fuzzyContinuous_iff_seqFuzzyContinuous`).
2. **Bijective correspondence with quasiconcave functions (`Characterization.lean`)**: open-segment
   and superlevel characterizations of quasiconcavity, the class $\mathcal{A}$ of admissible
   quasiconcave functions (`FuzzyNorm.AdmissibleQuasiconcave`, `FuzzyNorm.IsAdmissibleQuasiconcave`),
   automatic derivation of $f(x) \le 1$ from quasiconcavity, $f(0) = 1$, and `(A3)`, and Theorem 2.1
   establishing the bijection $\mathcal{A} \xrightarrow{\sim} \mathcal{F}$ via
   $N_f(x, t) = f(t^{-1} x)$ ($t > 0$), $N_f(x, 0) = 0$ and $f_N(x) = N(x, 1)$
   (`FuzzyNorm.admissibleQuasiconcaveEquiv`, `FuzzyNorm.bijective_toFuzzyNorm`).
3. **Finite-dimensional topological equivalence and regularity (`FiniteDimensional.lean`)**: using
   self-contained proofs of Crouzeix's directional and radial continuity theorems for quasiconcave
   functions (Proposition 3.1 and Theorem 3.2), every finite-dimensional Hausdorff topological
   vector space $(X, N)$ satisfies continuity of $N(\cdot, t_0)$ at $0$
   (`FuzzyNorm.continuousAt_zero`), equivalence of fuzzy sequence convergence with topological
   convergence (`FuzzyNorm.tendstoFuzzy_zero_iff_tendsto`), equivalence of fuzzy continuity with
   usual continuity (`FuzzyNorm.fuzzyContinuousAt_iff_continuousAt`), and for $t_0 > 0$ with
   $N(x_0, t_0) < 1$, equivalence of continuity of $N(\cdot, t_0)$ at $x_0$ with continuity of
   $t \mapsto N(x_0, t)$ at $t_0$ (`FuzzyNorm.continuousAt_eval_iff_continuousAt_scale`).
4. **Generalized Decomposition Theorem (`Decomposition.lean`)**: identification of
   $p_\alpha(x) = \inf\{t > 0 : N(x, t) > \alpha\}$ with the Minkowski functional
   `gauge {z : X | α < f_N z} x` (`FuzzyNorm.decompFun_eq_gauge`), construction of the ascending
   family of seminorms `FuzzyNorm.decompFamily` (`FuzzyNorm.monotone_decompFamily`), necessity and
   sufficiency of `(N6')` on $x \neq 0$ (`FuzzyNorm.IsN6Prime`) for $\{p_\alpha : \alpha \in (0, 1)\}$
   to separate points and induce genuine normed spaces (`FuzzyNorm.decompSeminorm_eq_zero_iff`,
   `FuzzyNorm.forall_decompSeminorm_eq_zero_iff_isN6Prime`, `FuzzyNorm.DecompSpace`), closed-form
   evaluations $p_\alpha(x) = \frac{\alpha}{1 - \alpha}\|x\|$ on `FuzzyNorm.standard` and
   $p_\alpha(x) = \|x\|$ on `FuzzyNorm.scalarField`, and joint intended-domain verification on
   `EuclideanSpace ℂ (Fin 2)` (`FuzzyNorm.standard_euclideanSpace_complex_fin_two_benchmark`).

Statement discrepancies in `arXiv:2402.01283v1` and their compiling counterexamples are documented
in `## Formalization Notes`.

## Source-to-Lean Correspondence

All declarations below reside in `namespace Papers.arxiv_2402_01283`.

| Paper item (`QCfuzzyv2.tex`) | Module | Lean declaration(s) |
|:--- |:--- |:--- |
| Definition 1.1 (fuzzy set) | `FuzzyNorm.lean` | `FuzzyNorm.FuzzySet`, `FuzzyNorm.toUnitInterval` |
| Definition 1.2 (fuzzy norm & FNLS) | `FuzzyNorm.lean` | `FuzzyNorm` |
| Remark 1.3 (equivalence with $X \times \mathbb{R} \to [0, 1]$) | `FuzzyNorm.lean` | `FuzzyNorm.extendReal`, `FuzzyNorm.IsRealFuzzyNorm`, `FuzzyNorm.equivRealFuzzyNorm` |
| Monotonicity of $t \mapsto N(x, t)$ (lines 156–159) | `FuzzyNorm.lean` | `FuzzyNorm.mono` |
| Example 1.4 (standard fuzzy norm $N_{\|\cdot\|}$) | `FuzzyNorm.lean` | `FuzzyNorm.standard` |
| Definition 1.5 (quasiconcave function) | `Characterization.lean` | `FuzzyNorm.quasiconcaveOn_univ_iff_open_segment` |
| Section 2, class $\mathcal{A}$ (`(A1)`–`(A3)`) | `Characterization.lean` | `FuzzyNorm.IsAdmissibleQuasiconcave`, `FuzzyNorm.AdmissibleQuasiconcave`, `FuzzyNorm.AdmissibleQuasiconcave.le_one` |
| Theorem 2.1 (bijection $\mathcal{A} \xrightarrow{\sim} \mathcal{F}$) | `Characterization.lean` | `FuzzyNorm.AdmissibleQuasiconcave.toFuzzyNorm`, `FuzzyNorm.toAdmissibleQuasiconcave`, `FuzzyNorm.admissibleQuasiconcaveEquiv`, `FuzzyNorm.bijective_toFuzzyNorm`, `FuzzyNorm.subtypeAdmissibleQuasiconcaveEquiv` |
| Section 3.1, Conditions `(N6)` & `(N7)` | `FuzzyNorm.lean` | `FuzzyNorm.IsN6`, `FuzzyNorm.IsN7`, `FuzzyNorm.isN7_iff_nnreal` |
| Proposition 3.1 (Crouzeix Prop. 3.8) | `FiniteDimensional.lean` | `FuzzyNorm.quasiconcaveOn_continuousAt_of_lt_of_line`, `FuzzyNorm.quasiconcaveOn_continuousAt_iff_line_of_lt` |
| Theorem 3.2 (Crouzeix Thm. 3.2) | `FiniteDimensional.lean` | `FuzzyNorm.quasiconcaveOn_continuousAt_iff_forall_line`, `FuzzyNorm.quasiconcaveOn_continuousAt_pi_iff_forall_line`, `FuzzyNorm.quasiconcaveOn_continuousAt_euclideanSpace_iff_forall_line` |
| Definition 3.3, Eq. (1) (scalar-field fuzzy norm $N_{\mathbb{K}}$) | `FuzzyNorm.lean` | `FuzzyNorm.scalarField` |
| Definitions 3.4 & 3.5, Eq. (2) (fuzzy & sequential fuzzy continuity) | `FuzzyNorm.lean` | `FuzzyNorm.TendstoFuzzy`, `FuzzyNorm.FuzzyContinuousAt`, `FuzzyNorm.FuzzyContinuous`, `FuzzyNorm.SeqFuzzyContinuousAt`, `FuzzyNorm.SeqFuzzyContinuous` |
| Theorem 3.6 (fuzzy iff sequentially fuzzy continuous) | `FuzzyNorm.lean` | `FuzzyNorm.fuzzyContinuousAt_iff_seqFuzzyContinuousAt`, `FuzzyNorm.fuzzyContinuous_iff_seqFuzzyContinuous` |
| Lemma 3.7 (continuity of $N(\cdot, t_0)$ at $x = 0$) | `FiniteDimensional.lean` | `FuzzyNorm.continuousAt_zero`, `FuzzyNorm.continuousAt_extendReal_zero` |
| Proposition 3.8 (fuzzy vs topological convergence) | `FiniteDimensional.lean` | `FuzzyNorm.tendstoFuzzy_zero_iff_tendsto`, `FuzzyNorm.forall_pos_tendsto_one_iff_tendsto_zero`, `FuzzyNorm.tendstoFuzzy_iff_tendsto`, `FuzzyNorm.fuzzyContinuousAt_iff_continuousAt`, `FuzzyNorm.fuzzyContinuous_iff_continuous` |
| Theorem 3.9 (continuity & radial scale profile) | `FiniteDimensional.lean` | `FuzzyNorm.fuzzyContinuousAt_eval_iff_continuousAt`, `FuzzyNorm.fuzzyContinuous_eval_iff_continuous`, `FuzzyNorm.fuzzyContinuousAt_eval_zero`, `FuzzyNorm.continuousAt_eval_iff_continuousAt_scale`, `FuzzyNorm.continuousAt_eval_iff_continuousAt_extendReal` |
| Remark 3.10 ($N_{\mathbb{R}}$ discontinuities & `(N7)` regularity) | `Characterization.lean`, `FiniteDimensional.lean` | `FuzzyNorm.toAdmissibleQuasiconcave_scalarField_apply`, `FuzzyNorm.not_continuousAt_scalarField_eval_coe`, `FuzzyNorm.not_continuousAt_scalarField_eval_neg_coe`, `FuzzyNorm.IsN7.continuousAt_eval_of_lt_one`, `FuzzyNorm.IsN7.continuousAt_uncurry_of_pos_of_lt_one` |
| Section 3.2, Minkowski gauge superlevel geometry | `Decomposition.lean` | `FuzzyNorm.decompFun_eq_gauge`, `FuzzyNorm.convex_strictSuperlevel`, `FuzzyNorm.balanced_strictSuperlevel`, `FuzzyNorm.absorbent_strictSuperlevel`, `FuzzyNorm.not_forall_pos_smul_mem_strictSuperlevel_of_isN6Prime` |
| Theorem 3.11 (Decomposition Theorem under `(N6')`) | `Decomposition.lean` | `FuzzyNorm.IsN6Prime`, `FuzzyNorm.decompSeminorm`, `FuzzyNorm.decompFamily`, `FuzzyNorm.decompSeminorm_mono`, `FuzzyNorm.monotone_decompFamily`, `FuzzyNorm.decompSeminorm_eq_zero_iff`, `FuzzyNorm.forall_decompSeminorm_eq_zero_iff_isN6Prime`, `FuzzyNorm.DecompSpace`, `FuzzyNorm.normedAddCommGroupOfDecomp` |
| Remark 3.12 & Section 3.3 (`(N6)` vs `(N6')` vs `(N7)`, $N_{\|\cdot\|}$ vs $N_{\mathbb{K}}$) | `FuzzyNorm.lean`, `Decomposition.lean` | `FuzzyNorm.isN6_iff_eventually_zero`, `FuzzyNorm.IsN6.isN6Prime`, `FuzzyNorm.IsN7.isN6Prime`, `FuzzyNorm.isN6_scalarField`, `FuzzyNorm.not_isN7_scalarField`, `FuzzyNorm.isN7_standard`, `FuzzyNorm.not_isN6_standard`, `FuzzyNorm.decompSeminorm_standard_apply`, `FuzzyNorm.decompSeminorm_scalarField_apply`, `FuzzyNorm.standard_euclideanSpace_complex_fin_two_benchmark` |

# Boolean Logic as an Error feedback mechanism (`arXiv:2401.16418`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of Louis Leconte,
*Boolean Logic as an Error feedback mechanism* (`arXiv:2401.16418`), proving all mathematical
definitions, Section 2 algebraic equivalences, Lemmas 3.6 and 3.7, and Theorem 3.1 in full under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with a constructive
non-degenerate `d = 2` joint-hypothesis witness and compiling formalization-note counterexamples.

## Source & Attribution

- **Title**: *Boolean Logic as an Error feedback mechanism*
- **Author(s)**: Louis Leconte
- **Copyright**: Copyright © 2024 Louis Leconte (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.16418 (`arXiv:2401.16418v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations reside in `namespace Papers.arxiv_2401_16418` and are re-exported from
[Papers/arxiv_2401_16418.lean](Papers/arxiv_2401_16418/):

- [Defs.lean](Papers/arxiv_2401_16418/Defs.lean): `relu`, `binarySign`, `boolQuantizerCoord`, `boolQuantizer` (plus
  `Real.sign` companions `boolQuantizerCoordRealSign`, `boolQuantizerRealSign`), `signQuantizer`,
  `IsBooleanVec`, Algorithm 3 sequences (`accumulator`, `quantizedUpdate`, `preQuantWeight`,
  `quantError`, `virtualIterate`), Section 2 flip/reset equivalences, coordinatewise
  quantization-variance bounds, and the virtual-iterate recursion.
- [ErrorBound.lean](Papers/arxiv_2401_16418/ErrorBound.lean): Young's inequality (`norm_add_sq_le_young`), Lemma 3.6
  (`error_second_moment_le`), the conditional-expectation inner-product tower identity
  (`integral_inner_eq_of_condExp_eq`), Lemma 3.7 (`quantError_second_moment_le`), and the
  quantization-variance / error-feedback trade-off (`quantError_add_error_le_dim`).
- [Convergence.lean](Papers/arxiv_2401_16418/Convergence.lean): `L`-smooth descent lemma (`smooth_descent_le`), one-step
  virtual-iterate descent (`virtual_iterate_one_step_descent`), and Theorem 3.1
  (`boolean_logic_convergence`, `boolean_logic_convergence_sharpened`,
  `boolean_logic_convergence_proof_form`).
- [Witnesses.lean](Papers/arxiv_2401_16418/Witnesses.lean): compiling formalization-note disproofs
  (`not_universal_compressor_boolQuantizer`,
  `not_unbiased_boolean_quantizer_outside_unit_interval`,
  `counterexample_abstract_compressor_lemma32_and_thm31`) and the unconditional `d = 2`
  joint-hypothesis non-vacuity witness (`theorem31_nonvacuity_witness`,
  `theorem31_nonvacuity_applied`).

### Upstream Library Reuse

- `CslibFrontier.Foundations.Analysis.Calculus.LipschitzDeriv.image_le_of_lipschitzWith_hasFDerivAt`
  (used directly to derive `smooth_descent_le` in `Convergence.lean`).
- `TauCeti.Probability.iIndepFun_eval_infinitePi` and
  `TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep`
  (used in `Witnesses.lean` to construct genuine infinite-product filtered probability spaces).
- `Mathlib` Bochner integration, conditional expectation (`condExp`), `EuclideanSpace ℝ (Fin d)`,
  `HasGradientAt` / `gradient`, `LipschitzWith`, and `Measure.infinitePi`.

## Formalized Results

Section 1 (`main.tex:110-185`, including Eqs. (1)–(4) and Algorithm 1) reviews the discrete
Boolean neural network setup of Nguyen et al. (2023) without stating new theorems. Every
mathematical definition, equivalence, lemma, and theorem in Sections 2–3 is formalized below:

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2401_16418` |
| :--- | :--- |
| Eq. (5) (L215–216): quantizers $Q_1, Q_0$ | `boolQuantizerCoord`, `boolQuantizer`, `signQuantizer` (`boolQuantizerCoordRealSign`, `boolQuantizerRealSign`) |
| Algorithm 3 (L200–207) & Eq. (6) (L224) | `IsBooleanVec`, `accumulator`, `quantizedUpdate`, `preQuantWeight`, `quantError`, `virtualIterate` |
| §2 flip & reset equivalences (L220) | `boolQuantizerCoord_eq_zero_of_mul_le_one`, `boolQuantizerCoord_eq_self_of_one_lt_mul`, `boolQuantizer_flip_eq`, `boolQuantizer_reset_eq` |
| Virtual-iterate step identity (L367–380) | `virtualIterate_sub_eq` |
| $L$-smooth descent lemma (L376) | `smooth_descent_le` |
| **Lemma 3.6** (L293–326) | `error_second_moment_le` (with `norm_add_sq_le_young`, `integrable_error_norm_sq`, `error_second_moment_step`) |
| **Lemma 3.7** (L331–359) | `quantError_second_moment_le` (with `one_sub_preQuant_sq_le_abs`, `quantError_second_moment_eq`, `integral_inner_eq_of_condExp_eq`) |
| Quantization / error-feedback trade-off | `one_sub_preQuant_sq_add_div_sq_le_one`, `quantError_add_error_le_dim` |
| **Theorem 3.1** (L267–274) | `boolean_logic_convergence` (verbatim $r_d = d\kappa/2$ & $C^*$), `boolean_logic_convergence_sharpened`, `virtual_iterate_one_step_descent` |
| Proof-conclusion form (L404, L409) | `boolean_logic_convergence_proof_form` ($T + 1$ iterates, floor $2 L d \kappa$) |
| Joint non-vacuity & sharpness witnesses | `theorem31_nonvacuity_witness`, `theorem31_nonvacuity_applied`, `not_universal_compressor_boolQuantizer`, `not_unbiased_boolean_quantizer_outside_unit_interval`, `counterexample_abstract_compressor_lemma32_and_thm31` |

## Formalization Notes

1. **Iterate-wise scope of Assumption A.4 (`main.tex:253-256`, `arXiv:2401.16418`).**
   In `main.tex:255`, Assumption A.4 is stated with a universal quantifier over arbitrary vectors
   $v \in \mathbb{R}^d$, requiring $\|Q_1(v, w) - v\|^2 \le \delta \|v\|^2$ for some
   $\delta \in [0, 1)$. For the concrete Boolean Logic quantizer $Q_1$ defined in Eq. (5)
   (`main.tex:215`), any input satisfying $w_i v_i \le 1$ maps to $0$, so no $\delta < 1$ can
   satisfy the universal inequality in dimension $d \ge 1$; this is proved under standard Lean
   axioms in `Papers.arxiv_2401_16418.not_universal_compressor_boolQuantizer`. Consistent with
   Remark 3.4 (`main.tex:284`), `error_second_moment_le` and `boolean_logic_convergence` use the
   strictly weaker iterate-wise contraction hypothesis along the algorithm trajectory $(m_t, w_t)$,
   which is jointly inhabited together with all remaining assumptions in
   `Papers.arxiv_2401_16418.theorem31_nonvacuity_witness` (with $d = 2$, $\delta = 1/5$, and
   nonzero residual errors $e_1, e_2 \neq 0$).

2. **Iterate-wise scope of Assumption A.6 (`main.tex:261-264`, `arXiv:2401.16418`).**
   In `main.tex:263`, Assumption A.6 writes $\mathbb{E}[Q_0(w) \mid w] = w$ for all $w \in \mathbb{R}$,
   while the proof of Lemma 3.7 (`main.tex:337-342`) relies on $Q_0(\cdot) \in \{-1, +1\}^d$.
   As proved in `Papers.arxiv_2401_16418.not_unbiased_boolean_quantizer_outside_unit_interval`,
   no $\{-1, +1\}$-valued random variable can have expectation $u$ when $|u| > 1$. Accordingly,
   `quantError_second_moment_le` and `boolean_logic_convergence` assume conditional unbiasedness
   along the actual pre-quantization iterates $u_t = w_t - Q_1(m_t, w_t)$.

3. **Theorem 3.1 error floor (`main.tex:271-273` vs. `main.tex:404,409`) and role of Eq. (5) (`arXiv:2401.16418`).**
   Theorem 3.1 (`main.tex:271-273`) states the additive quantization error
   floor $L r_d = L (d \kappa / 2)$ with $C^* = 4 L^2 \sigma^2 \delta / (1 - \delta)^2$, whereas
   the closing display of the proof (`main.tex:404`) and the Conclusion (`main.tex:409`) arrive at
   $2 L d \kappa$ with $2 L^2 \sigma^2 \delta(1+\delta)/(1-\delta)^2$ (coming from Young's
   inequality with $\rho = \beta = 1$). Exploiting conditional orthogonality
   $\mathbb{E}[\langle g_t, h_t \rangle] = 0$ from Assumption A.6 and the coordinatewise trade-off
   `quantError_add_error_le_dim` specific to `boolQuantizer`,
   `Papers.arxiv_2401_16418.boolean_logic_convergence` proves the exact stronger $L (d \kappa / 2)$
   bound of Theorem 3.1 verbatim (`boolean_logic_convergence_sharpened` simultaneously attains the
   tighter $\delta(1+\delta)$ coefficient, and `boolean_logic_convergence_proof_form` records the
   $(T+1)$-iterate display from `main.tex:404`). Conversely,
   `Papers.arxiv_2401_16418.counterexample_abstract_compressor_lemma32_and_thm31` proves on a
   1D $1$-smooth Huber objective ($\eta = 1/10$, $\kappa = 1$, $\sigma = 1$, $T = 100$) that for an
   abstract identity compressor $Q_1(v, w) = v$ ($\delta = 0$, satisfying universal A.4), both
   Lemma 3.7 and the $L (d \kappa / 2)$ bound of Theorem 3.1 fail strictly, demonstrating that the
   concrete threshold quantizer Eq. (5) is essential.

4. **Sign convention at the threshold (`main.tex:215-220,349`).**
   `binarySign` maps $x > 0$ to $+1$ and $x \le 0$ to $-1$, matching the binary codebook
   $\{-1, +1\}$ and the reset threshold in `main.tex:215-220,349`. For completeness, `Defs.lean`
   also proves the coordinatewise Lemma 3.7 bound (`one_sub_preQuantRealSign_sq_le_abs`) and
   trade-off (`one_sub_preQuantRealSign_sq_add_div_sq_le_one`) under Mathlib's `Real.sign`
   convention ($\mathrm{sign}(0) = 0$).

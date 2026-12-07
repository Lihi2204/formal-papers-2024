# Fundamental Convergence Analysis of Sharpness-Aware Minimization

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2401.08060` (*Fundamental Convergence Analysis of Sharpness-Aware
Minimization*).

## Formalization Notes

Formalized source: `neurips_2024.tex` (`arXiv:2401.08060`,
*Fundamental Convergence Analysis of Sharpness-Aware Minimization* by Pham Duy Khanh, Hoang-Chau
Luong, Boris S. Mordukhovich, and Dat Ba Tran; Advances in Neural Information Processing Systems
2024).

All items below were verified directly against the compiled TeX up to `\end{document}` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Each mathematical discrepancy is
paired with a compiling counterexample on genuine Euclidean carriers and an amended theorem.

---

### 1. Theorem 4.2 (`neurips_2024.tex:552–554`): `L`-Descent vs. Lipschitz Gradient

- **Compiled statement**: Theorem 4.2 assumes that `f : ℝⁿ → ℝ` is `C¹`-smooth satisfying the
  `L`-descent condition (`SatisfiesDescentCondition L f`) and concludes all convergence properties
  of Theorem 4.1 for both `USAM` and `EG` when `ρ_k ≤ ν / L` (`ν ∈ [0, 1)`).
- **Note**: In Appendix C.4 (`neurips_2024.tex:1048–1055`), the
  verification that `g^k = ∇f(x^k ± ρ_k ∇f(x^k))` satisfies the `IGDr` relative-error bound relies
  on `‖∇f(x^k ± ρ_k ∇f(x^k)) - ∇f(x^k)‖ ≤ L ρ_k ‖∇f(x^k)‖`, which requires global
  `L`-Lipschitz continuity of `∇f` (`IsC1LipschitzGrad L f`) rather than the one-sided `L`-descent
  condition alone.
- **Compiling counterexample**:
  `Papers.arxiv_2401_08060.exists_theorem_4_2_descentCondition_counterexample` in
  [`UnnormalizedSAM.lean`](Papers/arxiv_2401_08060/UnnormalizedSAM.lean) exhibits the smooth globally coercive function
  `f(y) = (1 / 2) ‖y‖² - 15 √(‖y‖² + 1)` on `EuclideanSpace ℝ (Fin 1)` (`SatisfiesDescentCondition
  1 f`, bounded below by `-113`), with `ν = 1 / 4`, `δ = 1 / 2`, `ρ_k = 1 / 4 ≤ ν / L`, and
  constant step size `t_k = 1 / 4 ≤ (2 - 2ν - δ) / (L (1 + ν)²)`. Starting at `x₀ = (4 / 3) e₀`,
  the `USAM` trajectory forms the period-2 cycle `x_k = (-1)^k x₀`: thus `f(x_k) ↛ -∞`, while
  the accumulation point `x₀` is nonstationary (counterexample to Theorem 4.1(i)) and `f` satisfies the KL
  property at `x₀` while `x_k ↛ x₀` (counterexample to Theorem 4.1(iv)).
- **Amended theorems**: `Papers.arxiv_2401_08060.theorem_4_2_usam` and
  `Papers.arxiv_2401_08060.theorem_4_2_eg` in [`UnnormalizedSAM.lean`](Papers/arxiv_2401_08060/UnnormalizedSAM.lean)
  establish all conclusions of Theorem 4.1 under `IsC1LipschitzGrad L f`.

---

### 2. Appendix A.1 (`neurips_2024.tex:638–664`): Condition-Number Bound for Punctured-Ball Invariance

- **Compiled argument**: In proving Example 3.1 (`neurips_2024.tex:390–391`) on
  `f(x) = (1 / 2) ⟪A x, x⟫ - ⟪b, x⟫` (`A` symmetric positive-definite with eigenvalues
  `0 < λ_min ≤ λ_max`), Appendix A.1 selects any stepsize
  `t ∈ (1 / λ_min - 1 / (λ_max + λ_min), 1 / λ_min)` and claims in Eqs. (15)–(16) (lines 655 and
  660) that `‖(I - t A)(x^k - A⁻¹ b)‖ ≤ (1 - t λ_min) ‖x^k - A⁻¹ b‖` and that the punctured ball
  `0 < ‖x^k - A⁻¹ b‖ < t ρ λ_min / (1 - t λ_min)` is forward-invariant.
- **Note**: Because the spectrum of `I - t A` contains `1 - t λ_max`, the operator-norm
  bound `‖I - t A‖ ≤ 1 - t λ_min` holds if and only if `-(1 - t λ_min) ≤ 1 - t λ_max`, i.e.,
  `t ≤ 2 / (λ_max + λ_min)`. When `λ_max ≥ 2 λ_min`, the interval `(1 / λ_min - 1 / (λ_max + λ_min),
  min (2 / (λ_max + λ_min), 1 / λ_min))` is empty, and for `t ∈ (2 / (λ_max + λ_min), 1 / λ_min)`
  iterates along the `λ_max` eigenspace can grow in norm and escape the claimed ball.
- **Compiling counterexample**:
  `Papers.arxiv_2401_08060.exists_appendix_A1_invariant_ball_counterexample` in
  [`ConvexSAM.lean`](Papers/arxiv_2401_08060/ConvexSAM.lean) takes `A = diag(1, 10)` (`λ_min = 1`, `λ_max = 10`), `b = 0`,
  `t = 19 / 20 ∈ (10 / 11, 1)`, `ρ = 1`, and `x₀ = (0, 1)`. Then `‖x₀‖ = 1 < 19 = t ρ λ_min /
  (1 - t λ_min)`, whereas `‖x₂‖ = 325 / 2 > 19`.
- **Amended theorems**:
  - `Papers.arxiv_2401_08060.example_3_1_punctured_ball_of_cond_lt_two` in
    [`ConvexSAM.lean`](Papers/arxiv_2401_08060/ConvexSAM.lean) proves the punctured-ball invariance proof under the sharp
    condition-number assumption `λ_max < 2 λ_min` and `t ∈ (1 / λ_min - 1 / (λ_max + λ_min),
    min (2 / (λ_max + λ_min)) (1 / λ_min))`.
  - `Papers.arxiv_2401_08060.example_3_1_constant_sam_not_convergent` establishes the statement
    of Example 3.1 itself unconditionally for every `n ≥ 1`, every symmetric positive-definite `A`,
    every `b`, and arbitrary `ρ > 0` via an exact period-2 eigenvector orbit.

---

### 3. Remark 3.6 (`neurips_2024.tex:478–480`): Numerical Lower Bound for Almost Constant Perturbation Radii

- **Compiled claim**: With `t_k = 1 / k` and `ρ_k = C / k ^ 0.001` (`k ≥ 1`), Remark 3.6 states
  that after `C` million iterations, `ρ_k` remains greater than `0.99 C`.
- **Note**: Already at `10⁶` (`1` million) iterations, `(10⁶)^(-0.001) = 10^(-0.006) ≈
  0.98628 < 0.99`, so `ρ_k < 0.99 C` holds for every `C > 0` (and decreases further for `C > 1` at
  `C · 10⁶` iterations).
- **Compiling counterexample**:
  `Papers.arxiv_2401_08060.remark_almost_constant_radii_lt_ninety_nine` in
  [`NormalizedRemarks.lean`](Papers/arxiv_2401_08060/NormalizedRemarks.lean) proves for every `C > 0` that both
  `ρ (10^6 - 1) < (99 / 100) * C` (1-based index `10^6`) and `ρ (10^6) < (99 / 100) * C`.
- **Sharp statement**: `Papers.arxiv_2401_08060.remark_almost_constant_radii` proves all
  hypotheses of Corollary 3.5 together with `ρ 0 = C` and `(98 / 100) * C < ρ (10^6)`.

---

### 4. Section 3.2 (Line 449) and Remark G.3 (`neurips_2024.tex:1229–1243`): Exponent Boundary and Integral Comparison Index

- **Compiled claims**: Section 3.2 (line 449) refers to Remark G.3 with `t_k = 1 / k`,
  `ε_k = 1 / k^p`, and `p ≥ 0` (whereas Remark G.3 at line 1231 states `p > 0`), and line 1233
  writes `∑_{i=k}^∞ 1 / i^{1+p} ≤ ∫_k^∞ x^{-(1+p)} dx = 1 / (p k^p)` (while line 1237 writes
  `1 / (p (k+1)^p)` in the intermediate step).
- **Discrepancies**:
  - At `p = 0`, `t_k ε_k = 1 / k`, so `∑ t_k ε_k` diverges (`Papers.arxiv_2401_08060.remark_e_3_p_zero_not_summable`).
  - At `k = 1`, `∑_{i=1}^∞ 1 / i^{1+p} > 1 / (p · 1^p)` for `p = 1` since `∑_{i=1}^∞ 1 / i² ≥ 5 / 4 > 1`
    (`Papers.arxiv_2401_08060.remark_e_3_k1_integral_counterexample`).
- **Formalized statement**: Shifting the integral comparison lower limit to `k - 1` for `k ≥ 2` and
  requiring `p > 0` establishes the full summability conclusion of Remark G.3 in
  `Papers.arxiv_2401_08060.remark_kl_power_desingularizing_sum`.

---

### Editorial Index Clarifications

Two minor typographical notation slips in the LaTeX source do not affect the mathematical
arguments and are corrected in the formal statements:
- Eq. (9) (`neurips_2024.tex:446`) prints `\sum_{i=k}^\infty t_k ε_k`
  instead of `\sum_{i=k}^\infty t_i ε_i` (as used in Appendix C.2 and Remark G.3).
- Appendix C.2 (`neurips_2024.tex:887`) omits the factor `c₂` in writing `u_k - u_{k+1} = t_k ε_k`
  for `u_k := c₂ ∑_{i=k}^∞ t_i ε_i`.

## Source & Attribution

- **Title**: *Fundamental Convergence Analysis of Sharpness-Aware Minimization*
- **Author(s)**: Pham Duy Khanh, Hoang-Chau Luong, Boris S. Mordukhovich, Dat Ba Tran
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.08060 (`arXiv:2401.08060v3`); Advances in Neural Information Processing Systems 2024
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **all mathematical definitions, algorithms, convergence hierarchy
implications, theorems, corollaries, examples, and analytical remarks** in the compiled source
`neurips_2024.tex` up to `\end{document}` **under standard Lean
axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external
axiomatized theorems (`megatheorem`s).

Scope notes and conventions:
- **Empirical sections excluded**: Section 5 and Appendices E–F report deep-learning benchmark
  experiments (CIFAR-10/100 and Tiny ImageNet image classification on ResNet18/ResNet34/WRN28-10 and
  synthetic plots) and contain no mathematical theorems or proofs; those empirical tables and figures
  are not formalized.
- **Background literature in Remark 2.2**: Remark 2.2 proves directly under standard Lean axioms
  that every nonstationary point of a `C¹`-smooth function satisfies the Kurdyka–Łojasiewicz (`KL`)
  property with power desingularizing profile (`hasKLPropertyAt_of_not_isStationaryPoint`); its
  bibliographic discussion citing Łojasiewicz (1965) and o-minimal / semi-algebraic functions is
  background context not used by downstream theorems.
- **Zero-based sequence indexing**: Sequences are indexed over `ℕ = {0, 1, 2, …}` rather than the
  paper's 1-based `{1, 2, …}` convention (so e.g. `1`-based iteration `k` corresponds to `k - 1`
  in `ℕ`).
- **Formalization notes and repairs**: Theorem 4.2, Appendix A.1's invariant
  punctured-ball bound, Remark 3.6's `0.99 C`
  numerical estimate, and Remark G.3's `p = 0` / `k = 1` boundary claims contain discrepancies in
  the source text. Each discrepancy is documented with a compiling counterexample and a repaired
  theorem in `## Formalization Notes`.

## Module Map

Root entry point: [`Papers/arxiv_2401_08060.lean`](Papers/arxiv_2401_08060/)

| Module | Paper Coverage | Main Declarations |
|:--- |:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2401_08060/Defs.lean) | Section 2 (Definition 2.1, Remark 2.2, Assumption 2.3), Remark G.1 | `IsStationaryPoint`, `IsC1LipschitzGrad`, `SatisfiesDescentCondition`, `isC1LipschitzGrad_iff_satisfiesDescentCondition_of_convexOn`, `satisfiesDescentCondition_quad_sub_convex`, `exists_satisfiesDescentCondition_not_isC1LipschitzGrad`, `SatisfiesKLAtWith`, `HasKLPropertyAt`, `hasKLPropertyAt_iff_hasLocalSubdiffKLAt`, `klPowerProfile`, `hasKLPropertyAt_of_not_isStationaryPoint`, `SatisfiesDesingularizingSumBound`, `satisfiesDesingularizingSumBound_klPowerProfile` |
| [`Algorithms.lean`](Papers/arxiv_2401_08060/Algorithms.lean) | Sections 1, 3.2, 4, Appendix D (IGD, General normalized SAM, IGDr, USAM, EG, SAM, RSAM, VaSSO, F-SAM) | `normSAMStep`, `samStep`, `IsSAMSeq`, `generateSAMSeq`, `IsIGDSeq`, `IsGeneralNormSAMSeq`, `IsGeneralNormSAMSeq.isIGDSeq`, `IsRSAMSeq`, `IsVaSSOSeq`, `IsFSAMSeq`, `IsIGDrSeq`, `usamStep`, `IsUSAMSeq`, `IsUSAMSeq.isIGDrSeq`, `egStep`, `IsEGSeq`, `IsEGSeq.isIGDrSeq` |
| [`DescentConvergence.lean`](Papers/arxiv_2401_08060/DescentConvergence.lean) | Section 1.1 (`Table 1`), Appendix B (`Lemma B.1`–`Proposition B.5`) | `HasLiminfZeroGrad`, `HasStationaryClusterPts`, `HasTendstoZeroGrad`, `HasStationaryValueLimit`, `HasStationaryIterateLimit`, `three_sequences_lemma`, `stationary_point_lemma`, `tendsto_of_kl_descent`, `kl_power_convergence_rate_of_step`, `kl_power_convergence_rate`, `convergence_rate_deduce_linear`, `convergence_rate_deduce_sublinear` |
| [`ConvexSAM.lean`](Papers/arxiv_2401_08060/ConvexSAM.lean) | Section 3.1 (`Example 3.1`, `Theorem 3.2`), Appendices A.1, C.1 | `example_3_1_constant_sam_not_convergent`, `exists_appendix_A1_invariant_ball_counterexample`, `example_3_1_punctured_ball_of_cond_lt_two`, `theorem_3_2_part1`, `theorem_3_2_value_converges`, `theorem_3_2_part2`, `theorem_3_2`, `example_3_1_nonvacuity_witness`, `theorem_3_2_nonvacuity_witness` |
| [`NormalizedSAM.lean`](Papers/arxiv_2401_08060/NormalizedSAM.lean) | Section 3.2 (`Theorem 3.3`, `Example 3.4`, `Corollary 3.5`), Appendices A.2, C.2, C.5, D (`Remark D.1`) | `convergence_IGD_part_i`, `convergence_IGD_part_ii`, `convergence_IGD_part_iii`, `convergence_IGD_global_min`, `constErrorIGDSeq1D`, `example_const_error_igd_nonstationary`, `coro_general_part_i`, `coro_general_part_ii`, `coro_general_part_iii`, `coro_general_global_min`, `sam_convergence`, `rsam_convergence`, `vasso_convergence`, `fsam_convergence` |
| [`NormalizedRemarks.lean`](Papers/arxiv_2401_08060/NormalizedRemarks.lean) | Section 3.2 (`Remark 3.6`), Appendix G (`Remarks G.2, G.3`) | `remark_almost_constant_radii`, `remark_almost_constant_radii_lt_ninety_nine`, `remark_radii_not_tendsto_zero`, `remark_kl_power_desingularizing_sum`, `remark_e_3_p_zero_not_summable`, `remark_e_3_k1_integral_counterexample`, `coro_general_nonvacuity_witness` |
| [`UnnormalizedSAM.lean`](Papers/arxiv_2401_08060/UnnormalizedSAM.lean) | Section 4 (`Theorem 4.1`, repaired `Theorem 4.2`), Appendices C.3–C.4, `Remark G.4` | `theorem_4_1`, `theorem_4_2_usam`, `theorem_4_2_eg`, `exists_theorem_4_2_descentCondition_counterexample`, `theorem_4_1_and_4_2_nonvacuity_witness`, `remark_e_4_strict_generality_witness` |

Companion library infrastructure extracted to `PaperLib`:
- [`PaperLib.Analysis.Convex.BoundedSublevel`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Convex/BoundedSublevel.lean) — radial linear growth, boundedness/compactness of sublevel sets, coercivity, and global minimum attainment for lower semicontinuous convex functions on proper real normed spaces (`Convex.isCompact_sublevel_of_continuous`, used in `Theorem 3.2(ii)`).

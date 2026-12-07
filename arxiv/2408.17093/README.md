# Formalization of `arXiv:2408.17093`

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Vladan Jaguzović, *"On Hollenbeck-Verbitsky conjecture for
$4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$"* (`arXiv:2408.17093`).

## Source & Attribution

- **Title**: *On Hollenbeck-Verbitsky conjecture for $4/3 < p < 2$ and reverse Riesz-type inequalities for $2<p<4$*
- **Author(s)**: Vladan Jaguzović
- **Copyright**: Copyright © 2024 Vladan Jaguzović (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.17093 (`arXiv:2408.17093v2`); arXiv math.CV (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All compiled theorems, propositions, lemmas, reductions, analytic circle-Hardy foundations,
plurisubharmonicity bounds, and counterexamples are proved **100% under standard Lean axioms**
(`propext`, `Classical.choice`, `Quot.sound`), with **zero** `sorry`s, **zero** external
axiomatized theorems, and **zero** conjecture hypotheses.

The formalization establishes:
- **Analytic foundations** (`TorusRieszProjection`, `TorusRieszSharpness`, `PowerAngle`): M. Riesz's
  $L^p(\mathbb{T})$ boundedness of the Riesz and co-Riesz projections $P_+, P_-$ for $1 < p < \infty$
  (via trigonometric-polynomial identities for even integers, Riesz–Thorin interpolation, and $L^p$
  duality), failure of boundedness at $p = 1$, subharmonicity and plurisubharmonicity of
  $\pm \operatorname{Re}(zw)^{p/2}$ (`Complex.powerAngleKernel`), circle-average bounds, and
  exponent sharpness counterexamples.
- **Two-variable polar reductions** (`TwoVarBoundary`, `TwoVarReduction`): complete proofs of the
  Melentijević–Marković polar reductions from the two-variable inequality $\pm \Phi(r, t) \ge 0$ on
  $[0, 1] \times [-\pi, \pi]$ to the boundary $t = 0$ inequality $\pm F(r) \ge 0$ on $[0, 1]$, for
  both $4/3 < p < 2$ and $2 < p < 4$.
- **Direct Riesz-type inequality (Theorem 1)** (`LemmaOneAndFirstCase`, `DirectRieszSecondCase`,
  `Main`): Lemma 3, critical-point reduction to $F_1(r) \ge 0$ ($r \le 1/2$) and $F_2(r) \ge 0$
  ($r \ge 1/2$), Lemma 4, and the sharp Hollenbeck–Verbitsky inequality for $4/3 < p < 2$ and
  $0 < s \le p/(p-1)$, plus the $s = 4 = \sec^2(\pi/(2p))$ two-variable counterexample at $p = 3/2$.
- **Reverse Riesz-type inequality (Theorem 2)** (`ReverseRieszFirstCase`, `ReverseRieszSecondCase`,
  `Main`): Lemmas 5–8, $F_1(r) \le 0$ and $F_2(r) \le 0$, and the sharp reverse Riesz inequality for
  $2 < p < 4$ and $s \ge p/(p-1)$.
- **Remark 2 counterexamples & repairs** (`Main`, [Formalization Notes](#formalization-notes)): formal refutations of
  the literal Remark 2 constant ($2\cos(\pi/p)$) and monotonicity direction ("decreasing" in $s$),
  alongside proved sharp repairs (`reverse_riesz_powerMean_form` with $2\cos(\pi/(2p))$ and
  `reverse_riesz_rhs_monotone`).

## Paper-to-Lean Correspondence

| Compiled TeX Item (`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`) | Lean Declaration(s) (`Papers.arxiv_2408_17093.*`) | Notes |
| :--- | :--- | :--- |
| Section 1 (`L123`), $\Phi(1/2, \pi/2) < 0$ at $p = 3/2, s = 4 = \sec^2(\pi/(2p))$ | `hvPhi_counterexample_at_four`, `hvPhi_counterexample_at_four_sec_sq` | Exact Section 1 counterexample |
| Theorem 1 (`L124–130`) | `direct_riesz_type_inequality` | $4/3 < p < 2$, $0 < s \le p/(p-1)$ |
| Eq. (1) (`L152–155`) | `main_inequality_direct`, `pointwise_direct_riesz_ineq` | Pointwise $\mathbb{C}^2$ inequality |
| Eq. (2) (`L164–166`) | `simplified_main_inequality_direct`, `hvPhi_nonneg_of_hvF_nonneg` | Polar $[0,1] \times [-\pi,\pi]$ form |
| Eq. (3) (`L168–171`) & Eq. (4) (`L175–177`) | `hvF_nonneg_of_mem_Ioo`, `hvF_nonneg_of_hvF1_hvF2` | $t=0$ reduction & critical points |
| Theorem 2 (`L143–148`) | `reverse_riesz_type_inequality`, `main_inequality_reverse`, `simplified_main_inequality_reverse`, `reverse_boundary_inequality` | $2 < p < 4$, $s \ge p/(p-1)$ |
| Remark 2 (`L571`, `L573`) | `remark2_const_counterexample`, `remark2_const_refutation`, `reverse_riesz_powerMean_form`, `remark2_monotonicity_counterexample`, `remark2_monotonicity_refutation`, `reverse_riesz_rhs_monotone` | Constant & monotonicity discrepancies refuted and repaired ([Formalization Notes](#formalization-notes)) |
| Lemma 3 (`L195–221`) | `hvF1F2Kernel_nonpos`, `hvF1F2Kernel_nonneg` | Both $(p,s)$ sign regimes |
| Section 2.1 (`L189–341`), $F_1$ decreasing & $\varphi_1 \ge 0$ | `hvF1_antitoneOn`, `hvPhi1_strictConvexOn`, `hvPhi1_nonneg`, `hvF1_nonneg_of_mem_Ioc` | First direct-Riesz subcase |
| Section 2.2 (`L342–535`), $F_2$ increasing & $[5/3,2], [4/3,5/3]$ | `hvF2_monotoneOn`, `two_rpow_rieszConjExp_ratio_convexOn`, `two_rpow_rieszConjExp_ratio_le_secant`, `hvPhi2_nonneg`, `hvF2_nonneg_of_mem_Ico` | Second direct-Riesz subcase |
| Lemma 4 (`L536–564`) | `auxTrigKernel_neg`, `auxTrigKernel_antitoneOn` | Trigonometric second-derivative kernel |
| Section 3.1 (`L587–652`), $F_1$ increasing & $\varphi_1 \le 0$ | `hvF1_monotoneOn_gt_two`, `hvOmega1_log_convexOn`, `hvOmega1_convexOn`, `hvOmega1_antitoneOn`, `hvPhi1_convexOn`, `hvPhi1_nonpos`, `hvF1_nonpos_of_mem_Ioc` | First reverse-Riesz subcase |
| Lemma 5 (`L653–672`) | `hvOmega2_monotoneOn` | $\omega_2$ increasing on $[4/3, 2]$ |
| Lemma 6 (`L673–702`) | `reverseG_monotoneOn`, `reverseG_deriv_nonneg`, `reverseG_deriv_le_one`, `reverseG_five_halves_ge` | Auxiliary $g(t)$ on $[5/2, 4]$ |
| Section 3.2 (`L703–739`), $F_2$ decreasing & $[8/5,2], [4/3,8/5]$ | `hvF2_antitoneOn_gt_two`, `hvPhi2_nonpos`, `hvF2_nonpos_of_mem_Ico`, `hvF_nonpos_of_mem_Ioo` | Second reverse-Riesz subcase |
| Lemma 7 (`L740–757`) | `hvPhi2_trig_concaveOn` | Trigonometric concavity on $[4/3, 2]$ |
| Lemma 8 (`L758–775`) | `hvPhi2_exp_convexOn` | Exponential convexity on $[4/3, 2]$ |

## Module Layout

### Paper Modules (`Papers.arxiv_2408_17093`)
- [`Papers/arxiv_2408_17093.lean`](Papers/arxiv_2408_17093/): Root umbrella module exporting all nine paper submodules.
- [`Defs.lean`](Papers/arxiv_2408_17093/Defs.lean): Conjugate exponent, sharp constants, two-term power mean (`powerMeanTwo`, `powerMeanTwo_mono`), and kernels (`hvPhi`, `hvF`, `hvF1`, `hvF2`, `hvF1F2Kernel`, `hvPhi1`, `hvPhi2`, `hvOmega1`, `hvOmega2`).
- [`TwoVarBoundary.lean`](Papers/arxiv_2408_17093/TwoVarBoundary.lean): Boundary values, symmetries, continuity, and angular/`t = π / p` estimates for `hvPhi`.
- [`TwoVarReduction.lean`](Papers/arxiv_2408_17093/TwoVarReduction.lean): Interior stationary-point reduction of $\pm \mathrm{hvPhi}(r, t) \ge 0$ to $\pm \mathrm{hvF}(r) \ge 0$.
- [`LemmaOneAndFirstCase.lean`](Papers/arxiv_2408_17093/LemmaOneAndFirstCase.lean): Lemma 3, endpoint and critical-point bounds, and Section 2.1 (`0 < r ≤ 1/2`, direct Riesz).
- [`DirectRieszSecondCase.lean`](Papers/arxiv_2408_17093/DirectRieszSecondCase.lean): Lemma 4, Section 2.2 (`1/2 ≤ r < 1`, direct Riesz), and the $s = 4$ two-variable counterexample.
- [`ReverseRieszFirstCase.lean`](Papers/arxiv_2408_17093/ReverseRieszFirstCase.lean): Lemmas 5–6, log-convexity/convexity of `hvOmega1`, and Section 3.1 (`0 < r ≤ 1/2`, reverse Riesz).
- [`ReverseRieszSecondCase.lean`](Papers/arxiv_2408_17093/ReverseRieszSecondCase.lean): Lemmas 7–8, Section 3 boundary reduction, and Section 3.2 (`1/2 ≤ r < 1`, reverse Riesz).
- [`Bridge.lean`](Papers/arxiv_2408_17093/Bridge.lean): Pointwise complex reduction, subharmonic integration on trigonometric polynomials, and dense extension to `L^p(𝕋)`.
- [`Main.lean`](Papers/arxiv_2408_17093/Main.lean): Final Theorems 1 and 2, pointwise inequalities, and Remark 2 counterexamples and sharp repairs.

### Shared Library Additions (`PaperLib/`)
- [`PaperLib/Analysis/Complex/HardySpace/TorusRieszProjection.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/TorusRieszProjection.lean): `AddCircle.hardyLpSubmodule`, `AddCircle.rieszProjection`, `AddCircle.coRieszProjection`, and $L^p(\mathbb{T})$ boundedness for $1 < p < \infty$.
- [`PaperLib/Analysis/Complex/HardySpace/TorusRieszSharpness.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/Complex/HardySpace/TorusRieszSharpness.lean): Non-existence of a bounded Riesz projection on $L^1(\mathbb{T})$.
- [`PaperLib/Analysis/SeveralComplexVariables/Plurisubharmonic/PowerAngle.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/SeveralComplexVariables/Plurisubharmonic/PowerAngle.lean): `Complex.powerAngleKernel`, punctured and holomorphic-pullback subharmonicity/superharmonicity, plurisubharmonicity of $(z, w) \mapsto \pm E_\alpha(zw)$, circle-average bounds, and sharpness counterexamples.

## Build and Verification

```bash
lake build --no-ansi -q \
  PaperLib.Analysis.Complex.HardySpace.TorusRieszProjection \
  PaperLib.Analysis.Complex.HardySpace.TorusRieszSharpness \
  PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.PowerAngle \
  Papers.arxiv_2408_17093

lake exe runLinter --no-build \
  PaperLib.Analysis.Complex.HardySpace.TorusRieszProjection \
  PaperLib.Analysis.Complex.HardySpace.TorusRieszSharpness \
  PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.PowerAngle \
  Papers.arxiv_2408_17093

lake exe axioms --module Papers.arxiv_2408_17093
```

## Formalization Notes

Source checked:
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`
(779 compiled lines; `arXiv:2408.17093v2`). All discrepancies are reported collegially;
Theorems 1 and 2 and Lemmas 3–8 remain completely valid as proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

### 1. Statement Discrepancies Resolved with Formal Counterexamples and Repairs

### 1.1 Remark 2 constant (`Riesz-inequalities-and-reverse-Riesz-inequalities.tex:571`)
- **Compiled TeX statement**: When rewriting Theorem 2 in normalized power-mean form, the remark
  writes
  $$\|f\|_{L^p(\mathbb{T})} \leq 2 \cos \frac{\pi}{p} \left\| \left(\frac{|P_+ f|^s + |P_- f|^s}{2}\right)^{1/s} \right\|_{L^p(\mathbb{T})}.$$
- **Discrepancy**: The constant factor prints $2 \cos(\pi/p)$ instead of $2 \cos(\pi/(2p))$.
  Since Theorem 2 (`L146`) has constant $2^{1 - 1/s} \cos(\pi/(2p))$ for $(|P_+ f|^s + |P_- f|^s)^{1/s}$,
  pulling out $2^{1/s}$ gives $2 \cos(\pi/(2p))$ on $((|P_+ f|^s + |P_- f|^s)/2)^{1/s}$.
  For $p \in (2, 4)$, $\cos(\pi/p) < \cos(\pi/(2p))$, so the printed constant is strictly too small.
  For instance, at $p = 3 \in (2, 4)$, $s = 3/2 = p/(p-1)$, and the constant function $f \equiv 1$
  ($P_+ f = 1$, $P_- f = 0$), the left-hand side is $\|1\|_3 = 1$, whereas
  $2 \cos(\pi/3) \|((1 + 0)/2)^{2/3}\|_3 = 2^{-2/3} < 1$.
- **Formal refutation & repair**:
  - `Papers.arxiv_2408_17093.remark2_const_counterexample` and
    `Papers.arxiv_2408_17093.remark2_const_refutation` establish the counterexample and refute the
    universal literal inequality (`2 * Real.cos (Real.pi / p)`).
  - `Papers.arxiv_2408_17093.reverse_riesz_powerMean_form` proves the repaired sharp inequality
    with constant `2 * Real.cos (Real.pi / (2 * p))` for all $2 < p < 4$, $s \ge p/(p-1)$, and
    $f \in L^p(\mathbb{T})$.

### 1.2 Remark 2 monotonicity in $s$ (`Riesz-inequalities-and-reverse-Riesz-inequalities.tex:573`)
- **Compiled TeX statement**: Immediately following the displayed inequality at `L571`, the remark
  states that *"the RHS is decreasing with respect to $s$, thus it is enough to prove it for
  $s = \frac{p}{p-1}$."*
- **Discrepancy**: By monotonicity of the normalized power mean
  $s \mapsto ((|a|^s + |b|^s)/2)^{1/s}$ on $(0, \infty)$ (for which we prove
  `Papers.arxiv_2408_17093.powerMeanTwo_mono`), the right-hand side is **nondecreasing** (increasing),
  not decreasing, with respect to $s > 0$. This is in fact the monotonicity direction needed for the
  reduction in Theorem 2: if the lower bound holds at $s_0 = p/(p-1)$, then for any $s \ge s_0$ the
  larger right-hand side automatically bounds $\|f\|_{L^p(\mathbb{T})}$ from above. At $p = 3$ and
  $f \equiv 1$, for $s_1 = 3/2 < s_2 = 2$, the right-hand side grows strictly from
  $2 \cos(\pi/(2p)) \cdot 2^{-2/3}$ to $2 \cos(\pi/(2p)) \cdot 2^{-1/2}$ (and similarly with
  $2 \cos(\pi/p)$).
- **Formal refutation & repair**:
  - `Papers.arxiv_2408_17093.remark2_monotonicity_counterexample` and
    `Papers.arxiv_2408_17093.remark2_monotonicity_refutation` exhibit the witness at $p = 3$,
    $s_1 = 3/2 < s_2 = 2$, $f \equiv 1$, and refute the decreasing-in-$s$ statement.
  - `Papers.arxiv_2408_17093.reverse_riesz_rhs_monotone` establishes the repaired nondecreasing
    monotonicity for all $2 < p$ (in particular $2 < p < 4$), $0 < s_1 \le s_2$, and
    $f \in L^p(\mathbb{T})$.

### 2. Minor Print and Proof-Display Typos

The following typographical slips appear in intermediate prose or display formulas in
`Riesz-inequalities-and-reverse-Riesz-inequalities.tex`; each formal lemma uses the mathematically
intended expression matching the rest of the paper's argument:

1. **Remark 1 (`L140`)**: Prints `\csc^2 \frac{\omega}{2p}` instead of `\csc^2 \frac{\pi}{2p}` in
   the upper range of $s$.
2. **Lemma 3 proof (`L220`)**: Writes
   $2 r^2 (2 r^{2s-2} - 2(r^2-1)(s-1)r^{s-2} - 2) = r^2 \varphi(r)$, omitting a factor of $4$ or $2$
   when defining $\varphi(r)$ cleanly in the intermediate display; the stated inequality (`L199`) and
   proof strategy remain valid (`hvF1F2Kernel_nonneg`).
3. **Section 2.2 (`L381`)**: Prints `2^{s(p)-1} / 2^{s(p)-2}` instead of
   `(2^{s(p)} - 1) / (2^{s(p)} - 2)`, whereas `L355`, `L360`, `L368`, and `L383` print the intended
   expression (`two_rpow_rieszConjExp_ratio_convexOn`).
4. **Lemma 4 proof (`L561`)**: Prints `\omega''(t) = -2\pi t - \sin(2\pi t) - \pi \cos(\pi t)` as an
   intermediate expression before `= \pi^2 (\pi - 8 \sin(\pi t)) \cos(\pi t)` (the true second
   derivative of $\omega$ is $-4\pi^2 \sin(2\pi t) + \pi^3 \cos(\pi t)$, which factors into the
   exact right-hand side used in `auxTrigKernel_antitoneOn`).
5. **Section 3.2 (`L719`)**: Prints `+ s \log 2` in $\varphi_2(s)$ instead of `- s \log 2`; only
   with `- s \log 2` does $\varphi_2(2) = 0$ and match both `F_2(1/2) \le 0` (`L712`) and the
   subsequent bounds on `[8/5, 2]` and `[4/3, 8/5]` (`hvPhi2_nonpos`).
6. **Section 3.2 (`L737`)**: Prints `[4/3, 5/8]` in the displayed bound, whereas the context (`L731`,
   `L738`) is `[4/3, 8/5]`.
7. **Lemma 7 proof (`L749`)**: Prints `\varphi''(t)` on the left-hand side of a formula in $s$
   instead of `\varphi''(s)`.
8. **Lemma 8 proof (`L770`)**: Writes *"for concavity of $\varphi$"* where the statement and proof
   establish **convexity** of $\varphi(s) = -2(s-1) \log((2^s - 1)/(2^s - 2))$ on $[4/3, 2]$
   (`hvPhi2_exp_convexOn`).

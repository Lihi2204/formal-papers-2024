# Revisiting Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity, Sufficiency, and Acceleration (`arXiv:2410.16561v1`)

Lean 4 formalization of Tao Sun, Xinwang Liu, and Kun Yuan, *Revisiting Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity, Sufficiency, and Acceleration* (`arXiv:2410.16561v1`), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers. Under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`; zero megatheorems), this formalization proves all standing assumptions, algorithms, technical lemmas (**Lemma 8**, **Lemma 9**, and the conditional `NSGDC`/`NSGDC-VR` bounds in **Lemma 7**), and repaired proofs of **Theorem 2** and **Theorem 4**, **while refuting five compiled results via explicit counterexamples under all standing and local paper hypotheses**: **Theorem 1**, **Theorem 3**, **Theorem 5**, **Proposition 10**, and the `A-NSGDC` / unconditional-variance readings of **Lemma 7** (with zero omitted downstream dependents; see `## Refuted Key Results` and `## Formalization Notes`).

## Source & Attribution

- **Title:** Revisiting Gradient Normalization and Clipping for Nonconvex SGD under Heavy-Tailed Noise: Necessity, Sufficiency, and Acceleration
- **Authors:** Tao Sun, Xinwang Liu, Kun Yuan
- **Source:** [https://arxiv.org/abs/2410.16561](https://arxiv.org/abs/2410.16561) (`arXiv:2410.16561v1`, `heavy-tailednoise2.tex`)
- **License:** Creative Commons Zero v1.0 Universal (`CC0-1.0`, public domain dedication, [https://creativecommons.org/publicdomain/zero/1.0/](https://creativecommons.org/publicdomain/zero/1.0/), legalcode: [https://creativecommons.org/publicdomain/zero/1.0/legalcode](https://creativecommons.org/publicdomain/zero/1.0/legalcode)), provided without warranties.
- **Adaptation notice:** AI-authored Lean 4 formalization under `Apache-2.0`; no endorsement by the original authors is implied.

## Modules

- `Papers/arxiv_2410_16561.lean`: Root export umbrella (`Papers.arxiv_2410_16561`).
- `Papers/arxiv_2410_16561/Defs.lean`: Standing assumptions (Assumption 1, Assumption 2', Assumption 2, Assumption 3), clipping ($\mathrm{Clip}_h$) and general normalization (Definition 6), all seven algorithms (Algorithms 1–7), filtration/measurability infrastructure, and the joint standing-assumptions witness `exists_joint_standing_assumptions_witness`.
- `Papers/arxiv_2410_16561/Lemmas.lean`: Normalized smooth descent (Lemma 9), telescoping descent expectation, second-moment bounds (Lemma 8), conditional clipping variance and bias bounds for `NSGDC` and `NSGDC-VR` (Lemma 7), and counterexamples refuting the `A-NSGDC` and unconditional-variance forms of Lemma 7.
- `Papers/arxiv_2410_16561/NSGDVR.lean`: Full proof of Theorem 2 (`theorem_th2_nsgdvr`) via the Hilbert-space von Bahr–Esseen inequality.
- `Papers/arxiv_2410_16561/NSGDCVR.lean`: Full proof of Theorem 4 (`theorem_th2_c_nsgdcvr`) via the Hilbert-space von Bahr–Esseen inequality and 1-Lipschitzness of closed-ball clipping.
- `Papers/arxiv_2410_16561/RefutedBounds.lean`: Zero-`sorry`, standard-Lean-axioms counterexamples refuting Theorem 1, Theorem 3, Theorem 5, and Proposition 10 under all standing and local paper hypotheses.

### Supporting Reusable `PaperLib` Modules

- `PaperLib/Optimization/FirstOrder/GradientClippingExt.lean`: Normalized step descent (`Optimization.apply_sub_normalized_step_le`), Hilbert bias–variance decomposition, and heavy-tailed radial closed-ball clipping bias/variance bounds.
- `PaperLib/Probability/Martingale/HilbertMomentBound.lean`: Hilbert-space von Bahr–Esseen $L^p$ inequalities ($1 < p \le 2$) for martingale differences, adapted/deterministic weighted noise sums, and independent finite sums.

## Refuted Key Results

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and all standing and local hypotheses of `arXiv:2410.16561v1`, the following compiled claims admit explicit counterexamples:

1. **Theorem 1 (`heavy-tailednoise2.tex:477-490`, `arXiv:2410.16561v1`)** — Refuted by `Papers.arxiv_2410_16561.theorem_th1_counterexample` (`Papers/arxiv_2410_16561/RefutedBounds.lean`): when $L\Delta$ is large compared to $\sigma^{(4p-4)/(3p-2)} T^{p/(3p-2)}$, the prescribed formula forces $1 - \theta = 1$ ($\theta = 0$), reducing `NSGD` to memoryless normalized SGD even when $\sigma$ is large; on a $1$-smooth, $1$-individually-smooth objective on $\mathbb{R}$ with a two-point heavy-tailed noise distribution ($p = 3/2$, $\sigma = 2^{80}$, $T = 2^6$, $\Delta = 2^{144}$), the average expected gradient norm exceeds the claimed upper bound.
2. **Theorem 3 (`heavy-tailednoise2.tex:556-575`, `arXiv:2410.16561v1`)** — Refuted by `Papers.arxiv_2410_16561.theorem_th1_c_counterexample` (`Papers/arxiv_2410_16561/RefutedBounds.lean`): in the large-$\sigma$ regime of `NSGDC` ($L \Delta < 1$, $p = 2$, $\sigma = 2^{30}$, $T = 2^{80}$), the prescribed clipping threshold $h = 2^{51}$ scales linearly in $\sigma$ while the noise scale $M = 2^{52} > h$, creating a persistent clipping bias bounded away from $0$ (`O(1)`) that exceeds the claimed $O(\sigma^{1/2} / T^{1/4})$ rate.
3. **Theorem 5 (`heavy-tailednoise2.tex:655-665`, `arXiv:2410.16561v1`)** — Refuted by `Papers.arxiv_2410_16561.theorem_th3_c_counterexample` (`Papers/arxiv_2410_16561/RefutedBounds.lean`): for `A-NSGDC` on $f(w) = w^2 / 2$ ($L = H = 1$, $p = 5/4$, $\sigma = 2^{196}$, $T = 2^{936}$, $\gamma = 2^{-931}$, $\theta = 1 - 2^{-753}$, $h = 2^{1057}$, $\zeta = \theta / (1 - \theta)$), asymmetric two-point heavy-tailed noise (mass at $-\varepsilon$ with probability $M / (M + \varepsilon)$ balancing tail $M = 2^{948}$, $\varepsilon = 2^7$) keeps $m^t < 0$ with high probability and drives normalized iterates positively to $T\gamma = 32$, so the average expected gradient norm exceeds the claimed upper bound (whose variance exponent in the Appendix F proof contains a sign error giving $\sigma^{4/7}$ instead of $\sigma^{17/14}$).
4. **Proposition 10 (`heavy-tailednoise2.tex:1433-1441`, `arXiv:2410.16561v1`)** — Refuted by `Papers.arxiv_2410_16561.theorem_th3_counterexample` (`Papers/arxiv_2410_16561/RefutedBounds.lean`): for `A-NSGD` on $f(w) = w^2 / 2$ ($p = 2$, $\sigma = 2^{192}$, $T = 2^{280}$), asymmetric heavy-tailed noise with $M = 2^{337}$ induces linear drift away from $0$ at rate $\gamma = 2^{-236}$, exceeding the claimed convergence bound.
5. **Lemma 7 (`heavy-tailednoise2.tex:697-705`, `arXiv:2410.16561v1`, `A-NSGDC` and unconditional-variance readings)** — Refuted by `Papers.arxiv_2410_16561.exists_lemmaC_ansgdc_bias_counterexample` and `Papers.arxiv_2410_16561.exists_lemmaC_unconditional_variance_counterexample` (`Papers/arxiv_2410_16561/Lemmas.lean`): under `A-NSGDC` (Algorithm 6), extrapolation $\mathbf{v}^t = \mathbf{w}^t + \zeta (\mathbf{w}^t - \mathbf{w}^{t-1})$ leaves the ball of radius $h / 2$ even when $h \ge 2(\|\nabla f(\mathbf{w}^0)\| + L\gamma T)$, violating both $\mathbf{w}^t$-centered and $\mathbf{v}^t$-centered bias bounds; for `NSGDC` (Algorithm 2) and `NSGDC-VR` (Algorithm 3), the unconditional variance over all trajectories fails when $\mathbf{w}^t$ varies across sample paths (only the conditional variance given $\mathcal{F}_{t-1}$ holds).

Downstream results not formalized (depend on refuted claims): None (no compiled downstream theorems, propositions, or corollaries in `heavy-tailednoise2.tex` depend on the refuted claims above).

## Formalization Notes

- **Counterexamples to Theorems 1, 3, 5, Proposition 10, and readings of Lemma 7:** As itemized in `## Refuted Key Results`, explicit counterexamples satisfying all standing and local paper hypotheses refute:
  - Theorem 1 (`heavy-tailednoise2.tex:477-490`, `arXiv:2410.16561v1`), disproved by `Papers.arxiv_2410_16561.theorem_th1_counterexample` (`RefutedBounds.lean`): missing $1 - \theta = 1$ regime when $L\Delta$ dominates and implicit $\gamma T \ge 1$ assumption.
  - Theorem 3 (`heavy-tailednoise2.tex:556-575`, `arXiv:2410.16561v1`), disproved by `Papers.arxiv_2410_16561.theorem_th1_c_counterexample` (`RefutedBounds.lean`): exponent mismatch $p^2/(3p-2) \neq p/(3p-2)$ in the Appendix D clipping-bias bound and uncompensated clipping bias when $M > h$.
  - Theorem 5 (`heavy-tailednoise2.tex:655-665`, `arXiv:2410.16561v1`), disproved by `Papers.arxiv_2410_16561.theorem_th3_c_counterexample` (`RefutedBounds.lean`): sign error in the Appendix F variance exponent and invalid extrapolation clipping bound.
  - Proposition 10 (`heavy-tailednoise2.tex:1433-1441`, `arXiv:2410.16561v1`), disproved by `Papers.arxiv_2410_16561.theorem_th3_counterexample` (`RefutedBounds.lean`): variance $\sigma$-exponent mismatch in the Appendix G bound and unbounded asymmetric-noise drift.
  - Lemma 7 (`heavy-tailednoise2.tex:697-705`, `arXiv:2410.16561v1`), disproved in the `A-NSGDC` extrapolation reading by `Papers.arxiv_2410_16561.exists_lemmaC_ansgdc_bias_counterexample` (`Lemmas.lean`) and in the unconditional-variance reading by `Papers.arxiv_2410_16561.exists_lemmaC_unconditional_variance_counterexample` (`Lemmas.lean`) due to trajectory dependence across sample paths.
- **Repaired proof of Theorem 2:** The paper's original proof of Theorem 2 (`heavy-tailednoise2.tex:890-1025`, esp. `L929-970`) applies an $L^2$-orthogonality variance bound to the heavy-tailed difference $\boldsymbol{\delta}^k$ and uses $(B + L\gamma T) \le (B + L)\gamma T$ (`L953`, implicitly assuming $\gamma T \ge 1$) together with $1/T \le \sigma$ (`L970`). The theorem statement itself holds without these extra assumptions and is proved unconditionally in `NSGDVR.lean` (`theorem_th2_nsgdvr`) via the Hilbert-space von Bahr–Esseen $L^p$ inequality (`HilbertMomentBound.lean`) and case analysis on $\sigma T \lessgtr 1$.
- **Repaired proof of Theorem 4:** The paper's original proof of Theorem 4 (`heavy-tailednoise2.tex:1195-1294`) contains neither $B$ nor $1/T \le \sigma$, instead borrowing the unconditional `NSGDC` variance step (`L1214`), omitting $\mathbb{E}$ on the second gradient-difference term (`L1216-1217`), and dropping a factor of $16$ in the Appendix E error bound (`L1273`). The theorem statement itself holds as stated under all standing assumptions and is proved unconditionally in `NSGDCVR.lean` (`theorem_th2_c_nsgdcvr`) via Hilbert-space von Bahr–Esseen and the 1-Lipschitzness of closed-ball clipping `clip h`.
- **Conditional form of Lemma 7:** For `NSGDC` (Algorithm 2) and `NSGDC-VR` (Algorithm 3), the conditional variance and bias bounds given the past filtration $\mathcal{F}_{t-1}$ (equivalently integrating over $\xi^t \sim \mathcal{D}$ at the trajectory point $\mathbf{w}^t$) hold as stated under all standing assumptions and are formalized in `lemmaC_cond_variance_and_bias_nsgdc`, `lemmaC_cond_variance_and_bias_nsgdcvr`, `lemmaC_condExp_bias_nsgdc`, and `lemmaC_condExp_bias_nsgdcvr`.
- **Infimum objective gap:** Where the TeX writes $\min f$, the formalization uses the canonical `sInf (Set.range f)` guaranteed to exist by `bddBelow : BddBelow (Set.range f)` (agreeing with $f(w_{\min})$ whenever a global minimizer exists).

## Statement Coverage

| Compiled TeX Item | Location (`heavy-tailednoise2.tex`) | Lean Formalization | Status |
| :--- | :--- | :--- | :--- |
| Model (Equation 1) | L205–207 | `IsIndivSmoothObjective.expectation_F` | Formalized |
| Assumption 1 | L210–216 | `IsHeavyTailedNoise` | Formalized |
| Clipping operator $\mathrm{Clip}_h$ | L225 | `clip`, `clip_def`, `norm_clip_le` | Formalized |
| Algorithm 1 (SGDC) | L227–238 | `sgdcW` | Formalized |
| Algorithm 2 (NSGDC) | L242–254 | `nsgdcW`, `nsgdcM`, `nsgdcStepM` | Formalized |
| Algorithm 3 (NSGDC-VR) | L256–267 | `nsgdcvrW`, `nsgdcvrM`, `nsgdcvrStepM` | Formalized |
| Assumption 2' (Global smoothness) | L387–397 | `IsGlobalSmoothObjective` | Formalized |
| Assumption 2 (Individual smoothness) | L401–417 | `IsIndivSmoothObjective` | Formalized |
| Algorithm 4 (NSGD) | L449–460 | `nsgdW`, `nsgdM`, `nsgdStepM` | Formalized |
| Algorithm 5 (NSGD-VR) | L462–473 | `nsgdvrW`, `nsgdvrM`, `nsgdvrStepM` | Formalized |
| Theorem 1 | L477–490 | `theorem_th1_counterexample` | Refuted (counterexample) |
| Theorem 2 | L519–531 | `theorem_th2_nsgdvr` | Proved (repaired proof) |
| Theorem 3 | L556–575 | `theorem_th1_c_counterexample` | Refuted (counterexample) |
| Theorem 4 | L613–623 | `theorem_th2_c_nsgdcvr` | Proved (repaired proof) |
| Algorithm 6 (A-NSGDC) | L635–647 | `ansgdcW`, `ansgdcM`, `ansgdcV` | Formalized |
| Assumption 3 (Second-order smoothness) | L649–651 | `IsSecondOrderSmoothObjective` | Formalized |
| Theorem 5 | L655–665 | `theorem_th3_c_counterexample` | Refuted (counterexample) |
| Definition 6 (General normalization) | L683–687 | `IsGeneralNormalization`, `isGeneralNormalization_normalizedDir`, `isGeneralNormalization_sign` | Formalized |
| Lemma 7 | L697–705 | `lemmaC_cond_*`, `exists_lemmaC_ansgdc_bias_counterexample`, `exists_lemmaC_unconditional_variance_counterexample` | Conditional proved / A-NSGDC & unconditional refuted |
| Lemma 8 | L709–712 | `lemma0_cond_second_moment_le`, `lemma0_expectation_second_moment_le`, `lemma0_*_second_moment_le` | Proved |
| Lemma 9 | L715–724 | `lemma1_normalized_descent`, `telescoping_normalized_descent_expectation` | Proved |
| Algorithm 7 (A-NSGD) | L1420–1431 | `ansgdW`, `ansgdM`, `ansgdV` | Formalized |
| Proposition 10 | L1433–1441 | `theorem_th3_counterexample` | Refuted (counterexample) |

# Communication-efficient Vertical Federated Learning via Compressed Error Feedback

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Formalization in Lean 4 of *Communication-efficient Vertical Federated Learning via Compressed Error Feedback* by Pedro Valdeira, João Xavier, Cláudia Soares, and Yuejie Chi (`arXiv:2406.14420v3`), including the complete nonconvex and Polyak-Łojasiewicz convergence analysis of `EF-VFL`, private-label adaptations, mini-batch and contractive compressor instantiations, and a formal counterexample and repair for the Polyak-Łojasiewicz stepsize condition.

## Formalization Notes

The notes below record mathematical discrepancies identified between the compiled LaTeX source of *Communication-efficient Vertical Federated Learning via Compressed Error Feedback* (`arXiv:2406.14420v3`) and the formalized statements, together with formal counterexamples and repairs verified under standard Lean axioms.

### 1. Theorem 2: Client- and Jacobian-Independent Stepsize Condition (`convergence_guarantees.tex:150-158`, `pl_proof.tex:134-166`)

#### Summary of Discrepancy

In `convergence_guarantees.tex:150-158`, Theorem 2 asserts that under Assumptions 1–5 (smoothness through the Polyak-Łojasiewicz inequality) and a contractive compressor (Definition 1) with parameter $\alpha \in (0, 1]$, any stepsize $\eta > 0$ satisfying

$$\eta^2 L^2 \left(1 - \frac{\mu}{L}\right) + \eta \mu \le \alpha^2$$

guarantees the geometric Lyapunov decay $V_T \le (1 - \eta \mu)^T V_0 + \frac{\sigma^2}{2 B \mu}$ for some positive weight $c > 0$.

In `pl_proof.tex:106-115`, the proof correctly derives that nonemptiness of the feasible weight interval $\mathcal{W}'_\varepsilon$ (`pl_proof.tex:59-71`) is equivalent to

$$\eta^2 L^2 \left(\beta_\varepsilon(\alpha) K H^4 - \frac{\mu}{L}\right) + \eta L \left(\theta_\varepsilon(\alpha) + \frac{\mu}{L}\right) \le \theta_\varepsilon(\alpha),$$

where $\theta_\varepsilon(\alpha) = 1 - (1 - \alpha)(1 + \varepsilon)$ and $\beta_\varepsilon(\alpha) = (1 - \alpha)(1 + \varepsilon^{-1})$. However, at `pl_proof.tex:134-140`, the lower bound $\beta_\varepsilon(\alpha) K H^4 \ge 1$ (valid when $\varepsilon \le \min\{(1 - \alpha)/\alpha, \alpha / (1 - \alpha)\}$, $K \ge 1$, and $H \ge 1$) is substituted in the reversed direction on the left-hand side while simultaneously dropping the nonnegative linear term $\eta L \theta_\varepsilon(\alpha)$. Because the true sufficient condition increases with $K$ and $H^4$ (unless $\alpha = 1$), the resulting $K$- and $H$-independent stepsize inequality (`pl_proof.tex:161-166`) is necessary neither for $\mathcal{W}'_\varepsilon \neq \emptyset$ nor for the claimed Lyapunov contraction.

#### Counterexample Witness

Theorem `Papers.arxiv_2406_14420.not_efvfl_pl_unamended` in [`PolyakLojasiewicz.lean`](Papers/arxiv_2406_14420/PolyakLojasiewicz.lean) constructs an explicit deterministic (`σ = 0`, `B = 1`), single-sample (`N = 1`), two-client (`K = 2`) split-network VFL instance satisfying every standing assumption of `arXiv:2406.14420v3`:

- Server representation $h_{0,0}(x_0) = x_0$ with scalar parameters $x_0, x_1, x_2 \in \mathbb{R}$, client embeddings $h_{1,0}(x_1) = (x_1, 20 x_1)$ and $h_{2,0}(x_2) = (x_2, 0)$, so $H_{\mathrm{bound}} = 21$ (since $1^2 + 20^2 = 401 \le 21^2$), and fusion loss
  $$\phi_0(z) = \frac{1}{2}\left(z_{0,0}^2 + z_{1,0}^2 + z_{2,0}^2 + z_{1,1} z_{2,1}\right)$$
  yielding $f(x) = \frac{1}{2}\|x\|^2$ (`L = 2`, `μ = 1`, $f^\star = \min_x f(x) = 0$) and `HasLipschitzGrad 2` for both $f$ and $\Phi$.
- Deterministic $16/25$-contractive compressors at all blocks (`α = 16 / 25`: scaling by $2/5$ at block $0$ and an orthogonal $3/5$-scaled rotation at blocks $1, 2$), initialized at $\bm{x}^0 = (0, 0, 1)$, so $f(\bm{x}^0) = 1/2$ and $D^{(0)} = 9/25$.
- Stepsize $\eta = 1/4 \in (0, 1/L)$, which strictly satisfies the unamended inequality
  $$\eta^2 L^2 \left(1 - \frac{\mu}{L}\right) + \eta \mu = \frac{1}{16} \cdot 4 \cdot \frac{1}{2} + \frac{1}{4} = \frac{3}{8} < \frac{256}{625} = \alpha^2.$$
- One step yields $\bm{x}^1_1 = -6/5$ via the mismatched cross-coordinate distortion $(G^0_2)_{0,1} = 12/25$, giving $f(\bm{x}^1) \ge 18/25$ and $D^{(1)} > 27/100$, so for every $c > 0$:
  $$V_1 = f(\bm{x}^1) + c D^{(1)} > \frac{18}{25} + \frac{27}{100} c = \left(1 - \frac{1}{4}\right)\left(\frac{1}{2} + \frac{9}{25} c\right) + \frac{69}{200} > (1 - \eta \mu) V_0.$$

#### Formal Repair

Retaining the exact direction of `pl_proof.tex:106-115` and the paper's $\varepsilon^\star$ choice (`pl_proof.tex:142-158`) gives two sharp, verified theorems in [`PolyakLojasiewicz.lean`](Papers/arxiv_2406_14420/PolyakLojasiewicz.lean):

- `efvfl_pl_convergence_of_eps`: proves $V_T \le (1 - \eta \mu)^T V_0 + \frac{\sigma^2}{2 B \mu}$ for any $\varepsilon > 0$ satisfying $\eta \mu < \theta_\varepsilon(\alpha)$ and $\eta^2 L^2 (\beta_\varepsilon(\alpha) K H_{\mathrm{bound}}^4 - \mu / L) + \eta L (\theta_\varepsilon(\alpha) + \mu / L) \le \theta_\varepsilon(\alpha)$.
- `efvfl_pl_convergence` (and private-label `efvfl_private_pl_convergence`, replacing $K$ by $K + 1$): closes $\varepsilon = \mathrm{optEpsPL}(\alpha)$ to obtain the closed-form conditions $\eta \mu < \alpha^2$ and
  $$\eta^2 L^2 \left(\beta^\star(\alpha) K H_{\mathrm{bound}}^4 - \frac{\mu}{L}\right) + \eta (\mu + \alpha^2 L) \le \alpha^2,$$
  where $\beta^\star(\alpha) = (1 - \alpha^2)/\alpha$ for $\alpha \in (0, 1/2]$, $2 - \alpha$ for $\alpha \in (1/2, 1)$, and $0$ for $\alpha = 1$. Theorem `efvfl_pl_stepsize_nonempty` proves nonemptiness of this admissible stepsize interval for all problem parameters, and `exists_efvfl_pl_instantiation` in [`Instantiations.lean`](Papers/arxiv_2406_14420/Instantiations.lean) exhibits a joint multi-client stochastic QSGD witness.

## Source & Attribution

- **Title**: *Communication-efficient Vertical Federated Learning via Compressed Error Feedback*
- **Author(s)**: Pedro Valdeira, João Xavier, Cláudia Soares, Yuejie Chi
- **Copyright**: Copyright © 2024 Pedro Valdeira, João Xavier, Cláudia Soares, Yuejie Chi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.14420 (`arXiv:2406.14420v3`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, lemma, theorem, and instantiation in `Papers.arxiv_2406_14420` and in the reusable compressor prerequisite `PaperLib.Optimization.Compression.StochasticQuantization` is proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- All compiled mathematical content of `arXiv:2406.14420v3` (Algorithms 1–2, Assumptions 1–5, Definition 1, Lemmas 1–2, Theorems 1–2 with private-label variants and uncompressed/complexity corollaries, Appendix B downlink broadcast equivalence, and Top-$k$ / QSGD / uniform mini-batch instantiations) is formalized directly on canonical Euclidean, $L^2(\mathbb{P})$, filtration, smoothness, Polyak-Łojasiewicz, and contractive compressor carriers.
- Numerical experiments on benchmark datasets (MNIST, ModelNet10, CIFAR-100, and multi-local-update empirical curves in Section 5) are empirical evaluations outside the formal theorem inventory; the theoretical compressor bounds used in that section (`topK` and `qsgd_s`) are formalized and proved in `PaperLib` and bridged in `MiniBatchBridges.lean` and `Instantiations.lean`.
- Theorem 2 in `arXiv:2406.14420v3` states a client-and-Jacobian-independent stepsize inequality whose derivation reverses a lower bound (`pl_proof.tex:134-166`). We refute the unamended statement on a genuine two-client split-network VFL instance (`not_efvfl_pl_unamended`) and prove the sharp $\varepsilon$-parameterized and closed-form repairs (`efvfl_pl_convergence_of_eps`, `efvfl_pl_convergence`, `efvfl_private_pl_convergence`); see `## Formalization Notes`.

## Module Map

### Supporting `PaperLib` Addition

- `PaperLib/Optimization/Compression/StochasticQuantization.lean`: reusable theory of uniform probability measures on `[0, 1]` and `[0, 1]^ι` (`unitIntervalMeasure`, `unitCubeMeasure`), unscaled and contractive multi-level stochastic quantization (`unscaledQsgdApply`, `qsgdApply`, `qsgdScale`), joint strong measurability, unbiasedness (`isUnbiasedCompressor_unscaledQsgd`), `qsgdScale⁻¹`-contractivity (`isContractiveCompressor_qsgd`), and non-triviality/sharpness witnesses.

### `Papers/arxiv-2406.14420/` Modules

- [`../arxiv-2406.14420.lean`](Papers/arxiv_2406_14420/): root module re-exporting all leaf modules under `namespace Papers.arxiv_2406_14420`.
- [`Defs.lean`](Papers/arxiv_2406_14420/Defs.lean): split-network VFL spaces (`ParamBlock`, `ParamSpace`, `SampleEmbed`, `BlockEmbed`, `JointEmbed`), objectives (`vflObj`, `fusionObj`), third-order Jacobian Frobenius norm (`tensorFrobNorm`, `HasBoundedTensorDeriv`), EF21 operator (`ef21Update`), public/private full-batch and mini-batch surrogate gradients, Appendix B additive downlink equivalence (`clientSum`, `approach3_surrogateGrad_succ`), distortions (`blockDistortion`, `totalDistortion`), and stochastic EF-VFL trajectories (`efvflTraj`, `efvflParam`, `efvflSurrogate`).
- [`Filtration.lean`](Papers/arxiv_2406_14420/Filtration.lean): Lemma 1 (`surrogate_offset_bound`, `private_surrogate_offset_bound`), chain-rule uniqueness (`grad_eq_exactGrad_of_comp`), natural filtrations (`efvflSigma`, `efvflPostStepSigma`), and unbiased bounded-variance conditional moment calculus (`IsUnbiasedUpdate`, `HasBoundedUpdateVar`).
- [`Regularity.lean`](Papers/arxiv_2406_14420/Regularity.lean): Borel strong measurability and inductive $L^2(\mathbb{P})$ regularity of surrogate gradients, objectives, distortions, and EF-VFL trajectories, plus zero initial distortion under `α = 1`.
- [`Lemmas.lean`](Papers/arxiv_2406_14420/Lemmas.lean): Lemma 2 (`recursive_distortion_bound`, `_public`, `_private`), one-step expected smoothness descent (`expected_smoothness_descent_step`, `_public`, `_private`), and the Polyak-Łojasiewicz Lyapunov functional `lyapunovVal`.
- [`Nonconvex.lean`](Papers/arxiv_2406_14420/Nonconvex.lean): Theorem 1 (`efvfl_nonconvex_convergence`, `_max`, `_sInf`), private-label Theorem 1 (`efvfl_private_nonconvex_convergence`), uncompressed and full-batch recoveries (`efvfl_nonconvex_uncompressed_init`, `efvfl_nonconvex_uncompressed`, `efvfl_nonconvex_uncompressed_exists_out`, `efvfl_nonconvex_uncompressed_fullbatch`), output-iterate bound (`efvfl_nonconvex_exists_out`), and mini-batch iteration complexity (`efvfl_nonconvex_iteration_complexity`).
- [`PolyakLojasiewicz.lean`](Papers/arxiv_2406_14420/PolyakLojasiewicz.lean): smoothness-vs-PL comparison (`pl_le_smooth_of_exists_gt`, `pl_le_smooth_of_grad_ne_zero`, `one_sub_mul_mem_Ioo_of_pl`), Lyapunov weight-set analysis (`weightSetPL`, `plLyapunovWeight`, `optEpsPL`, `betaStarPL`), amended Theorem 2 (`efvfl_pl_convergence_of_eps`, `efvfl_pl_convergence`, `efvfl_private_pl_convergence`), admissible stepsize nonemptiness (`efvfl_pl_stepsize_nonempty`), and genuine-carrier disproof of the unamended stepsize condition (`not_efvfl_pl_unamended`).
- [`MiniBatchBridges.lean`](Papers/arxiv_2406_14420/MiniBatchBridges.lean): uniform without-replacement mini-batch unbiasedness and $O(\sigma^2 / B)$ bounded-variance bridges under `Optimization.randKMeasure`, plus Top-$k$ (`isDetContractiveCompressor_topK_blockEmbed`) and QSGD (`isContractiveCompressor_qsgd_blockEmbed`) compressor bridges on `BlockEmbed`.
- [`InfinitePiBridges.lean`](Papers/arxiv_2406_14420/InfinitePiBridges.lean): `Measure.infinitePi` conditional expectation and second-moment lemmas, product-space verification of `EF-VFL` trajectory assumptions (`infinitePiMeasure`, `infinitePi_initComp_contractive`, `infinitePi_miniBatch_unbiased_and_var`, `infinitePi_stepComp_meas_and_contractive`), and constant-Jacobian smoothness bridges.
- [`Instantiations.lean`](Papers/arxiv_2406_14420/Instantiations.lean): concrete two-client, multi-sample `Measure.infinitePi` joint non-vacuity witnesses for Theorem 1 (`exists_efvfl_nonconvex_instantiation` with Top-$k$) and amended Theorem 2 (`exists_efvfl_pl_instantiation` with QSGD).
- `## Formalization Notes`: formalization notes and counterexample record for Theorem 2.

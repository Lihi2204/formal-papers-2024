# Output Range Analysis for Deep Neural Networks (`arXiv:2407.02700v1`)

Lean 4 formalization (under standard Lean axioms) of Helder Rojas, Nilton Rojas, Espinoza J. B., and Luis Huamanchumo, *"A simple algorithm for output range analysis for deep neural networks"* (`arXiv:2407.02700v1`).

## Formalization Notes

### 1. Theorem 9, Part 2 (Eq. (11)): Geometric Cooling for Total-Variation Convergence

- **Source location**: `arXiv:2407.02700v1` (`main__1_.tex`), Section 5 ("Simulated Annealing with Boundary Conditions"), Theorem 9, Eq. (11) (lines 284–289 and proof lines 297–303).
- **Statement in source**: Theorem 9 asserts that for a continuous objective $\mathcal{F}$ on a compact hypercube $E$ and a simulated annealing process $(X_i)_{i \in \mathbb{N}}$ with cyclic-reflection Gaussian transition kernels $(P_i)$, if one sets
  $$T_i = T_0 \delta^i \quad \text{for some } |\delta| < 1 \text{ and arbitrary } T_0,$$
  then the time-$i$ marginal distributions $\mu_i$ converge to the instantaneous Boltzmann equilibrium measures $\pi_i$ in total variation:
  $$\lim_{i \to \infty} \lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} = 0.$$
  The proof cites Theorem 5.1 and Theorem 6.5 of Haario and Saksman (1991), *"Simulated annealing process in general state space"* (`Adv. Appl. Probab.` 23(4), 866–893).
- **Note**:
  1. First, under arbitrary $T_0$ and $|\delta| < 1$ (including $T_0 \le 0$ or $\delta \le 0$), temperatures need not remain positive.
  2. More fundamentally, even under the standard positive geometric schedule $T_0 > 0$ and $0 < \delta < 1$, total variation convergence $\lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} \to 0$ does not hold in general. Under geometric cooling, $\pi_i$ concentrates near the global minimum set at rate $T_i \to 0$ faster than the reflected Gaussian transition kernel (whose step acceptance/density near the minimum has bounded Radon–Nikodym derivative relative to Lebesgue volume) can transport probability mass from non-optimal regions, whereas Theorem 6.5 of Haario–Saksman requires logarithmic-type cooling schedules whose inverse minorization constants diverge.
- **Formal Lean counterexample**: `Papers.arxiv_2407_02700.exists_geomCooling_not_tendsto_tvDist_saMarginal` in [`SimulatedAnnealing.lean`](Papers/arxiv_2407_02700/SimulatedAnnealing.lean) proves the negation directly on the 1-dimensional ReLU ResNet `unitBoxIdentityResNet 1` ($F(x) = x_0$) over the nondegenerate hypercube $E = [0, 1]$ with proposal scale $\sigma = 1$ and Dirac initial distribution $\mu_0 = \delta_1$: for **every** $T_0 > 0$ and $0 < \delta < 1$ with $T_i = T_0 \delta^i$,
  $$\neg\, \mathrm{Tendsto}\bigl(i \mapsto \mathrm{tvDist}(\mu_i, \pi_i),\ \mathrm{atTop},\ \mathcal{N}(0)\bigr).$$
  Specifically, for $A_i = \{x \in [0, 1] : x_0 \le \min(1/2, \sqrt{T_i})\}$, boundedness of `foldedGaussianDensity` implies $\mu_i(A_i) = O(i \delta^{i/2}) \to 0$, whereas $\pi_i(A_i) \to 1$, forcing $\lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} \to 1$.
- **Formalized statement**: `Papers.arxiv_2407_02700.tendsto_tvDist_saMarginal_log` in [`SimulatedAnnealing.lean`](Papers/arxiv_2407_02700/SimulatedAnnealing.lean) proves $\lim_{i \to \infty} \lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} = 0$ for every continuous objective $F$ on a nondegenerate hypercube `BoxState l u`, every proposal scale $\sigma \ne 0$, every initial probability measure $\mu_0$, and every logarithmic cooling schedule $T_i = c / \log(i + 2)$ satisfying $c > \mathcal{F}_{\max} - \mathcal{F}_{\min}$, using a uniform Doeblin minorization bound and Boltzmann temperature-perturbation Lipschitz stability.
- **Effect on Corollary 11 and Algorithm 1**: Corollary 11 (convergence in probability $\mathcal{F}(X_i) \to \mathcal{F}_{\min}$) does **not** require $\lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} \to 0$ and holds unconditionally for **every** positive cooling schedule satisfying $T_i \to 0$—including both geometric cooling (`tendstoInMeasure_saProcessLaw_geom`) and logarithmic cooling (`tendstoInMeasure_saProcessLaw`). Likewise, Algorithm 1's running extrema converge almost surely for every positive schedule $T_i \to 0$ (`ae_tendsto_runningMin`, `ae_tendsto_runningMax`).

## Source & Attribution

- **Title**: *A simple algorithm for output range analysis for deep neural networks*
- **Author(s)**: Helder Rojas, Nilton Rojas, Espinoza J. B., Luis Huamanchumo
- **Copyright**: Copyright © 2026 Helder Rojas, Nilton Rojas, Espinoza J. B., Luis Huamanchumo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.02700 (`arXiv:2407.02700v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Formalization Boundaries

Every mathematical definition, neural network architecture, transition kernel, invariance property, convergence theorem, and analytical benchmark function from `arXiv:2407.02700v1` (`main__1_.tex`) is formalized in Lean 4 using standard axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Formalized in full mathematical generality**:
  - Bounded polytopic and hypercube input domains `polytopeSet`, `boxSet l u`, `BoxState l u`, restricted Lebesgue measure `volumeBox l u`, and the output range estimation problem `rangeEstimationInterval`.
  - Feedforward networks (`FeedforwardLayer`) and Residual Neural Networks (`ResNet`) with arbitrary continuous activations (specialized to `relu`, `Real.sigmoid`, and `Real.tanh`), continuity and global extremum attainment on compact hypercubes (`exists_globalMinOn_resNet_boxSet`, `isRangeEstimate_resNet_boxSet`), plus explicit concrete networks (`unitBoxIdentityResNet`, `doubleWellReLUResNet`).
  - Coordinatewise cyclic reflection (`reflect1D`, `reflectBox`), isotropic Gaussian proposal `gaussianProposalMeasure`, reflected generating kernel `reflectedGaussianMeasure`, and its explicit periodized folded-Gaussian Radon–Nikodym density `foldedGaussianDensity` (with symmetry and uniform positive lower/upper bounds on nondegenerate boxes).
  - Constrained simulated annealing kernel `saKernel`, Algorithm 1 sampling equivalence `map_saAlgoStep_prod_eq_saKernel`, inhomogeneous trajectory law `saProcessLaw`, instantaneous Boltzmann detailed balance and invariance (`invariant_saKernel_boltzmannTarget`), total-variation tracking under logarithmic cooling (`tendsto_tvDist_saMarginal_log`), a counterexample for total-variation tracking under geometric cooling (`exists_geomCooling_not_tendsto_tvDist_saMarginal`), unconditional convergence in probability for every positive schedule $T_i \to 0$ (`tendstoInMeasure_saProcessLaw` and `tendstoInMeasure_saProcessLaw_geom`), and almost-sure convergence of the running minimum and maximum (`ae_tendsto_runningMin`, `ae_tendsto_runningMax`).
  - Exact analytical benchmark test functions (`ackleyFn`, `dropWaveFn`, `multiGlobalMinFn`), proofs of their global minima, and specialized almost-sure convergence corollaries for ResNets, feedforward networks, `doubleWellReLUResNet`, Ackley, Drop-Wave, and the 3D multi-global-minima surface.
- **External empirical artifacts**: Numerical training runs in Section 7 ("Experimental Evaluations") (generating finite noisy datasets and fitting specific 5-block and 7-block ResNet weights via Adam in Python) are computational experiments outside the formal scope; the paper's general ResNet architecture, exact analytical test surfaces, and convergence theorems for arbitrary continuous ResNets and those test surfaces are all formalized.
- **Statement discrepancy note**: In `arXiv:2407.02700v1`, Theorem 9 Part 2 (Eq. (11)) asserts total-variation convergence $\lVert \mu_i - \pi_i \rVert_{\mathrm{TV}} \to 0$ under geometric cooling $T_i = T_0 \delta^i$. That total-variation statement fails even for $T_0 > 0, 0 < \delta < 1$ on `unitBoxIdentityResNet 1` (`exists_geomCooling_not_tendsto_tvDist_saMarginal`), and is amended by logarithmic cooling $T_i = c / \log(i + 2)$ with $c > \mathcal{F}_{\max} - \mathcal{F}_{\min}$ (`tendsto_tvDist_saMarginal_log`). By contrast, Corollary 11 (convergence in probability of $\mathcal{F}(X_i)$ to $\mathcal{F}_{\min}$) and almost-sure convergence of running extrema hold unconditionally for both geometric and logarithmic cooling (`tendstoInMeasure_saProcessLaw_geom`, `ae_tendsto_runningMin`). See `## Formalization Notes`.

## Section-to-Module Mapping

| Source Section (`main__1_.tex`) | Lean Module(s) | Key Formalized Objects & Theorems |
|:--- |:--- |:--- |
| §1–2 Introduction & Related Work | — | Motivation and literature overview (no formal definitions/theorems) |
| §3 Residual Neural Networks | [`NeuralNetRange.lean`](Papers/arxiv_2407_02700/NeuralNetRange.lean) | `relu`, `Real.sigmoid`, `continuous_tanh`, `AffineLayer`, `ResidualBlock`, `ResNet`, `FeedforwardLayer`, `ResNet.continuous_eval` |
| §4 Output Range Analysis Problem | [`BoxDomain.lean`](Papers/arxiv_2407_02700/BoxDomain.lean), [`NeuralNetRange.lean`](Papers/arxiv_2407_02700/NeuralNetRange.lean) | `polytopeSet`, `boxSet`, `boxSet_eq_polytopeSet`, `IsRangeEstimate`, `rangeEstimationInterval`, `isRangeEstimate_resNet_boxSet` |
| §5 Simulated Annealing with Boundary Conditions | [`ReflectedGaussian.lean`](Papers/arxiv_2407_02700/ReflectedGaussian.lean), [`SimulatedAnnealing.lean`](Papers/arxiv_2407_02700/SimulatedAnnealing.lean), [`Convergence.lean`](Papers/arxiv_2407_02700/Convergence.lean) | `reflect1D`, `reflectBox`, `reflectedGaussianMeasure`, `foldedGaussianDensity`, `acceptProb`, `boltzmannTarget`, `saKernel`, `invariant_saKernel_boltzmannTarget`, `tendsto_tvDist_saMarginal_log`, `exists_geomCooling_not_tendsto_tvDist_saMarginal`, `tendstoInMeasure_saProcessLaw` |
| §6 Algorithm Derivation (Algorithm 1) | [`SimulatedAnnealing.lean`](Papers/arxiv_2407_02700/SimulatedAnnealing.lean), [`Convergence.lean`](Papers/arxiv_2407_02700/Convergence.lean) | `saAlgoStep`, `map_saAlgoStep_prod_eq_saKernel`, `runningMin`, `runningMax`, `tendstoInMeasure_runningMin`, `ae_tendsto_runningMin`, `ae_tendsto_runningMax` |
| §7 Experimental Evaluations | [`NeuralNetRange.lean`](Papers/arxiv_2407_02700/NeuralNetRange.lean), [`Convergence.lean`](Papers/arxiv_2407_02700/Convergence.lean) | `doubleWellReLUResNet`, `ackleyFn`, `dropWaveFn`, `multiGlobalMinFn`, `ae_tendsto_runningMin_resNet`, `ae_tendsto_runningMin_ackley`, `ae_tendsto_runningMin_dropWave`, `ae_tendsto_runningMin_multiGlobalMin` |
| Reusable inhomogeneous Markov infrastructure | [`PaperLib.Probability.MarkovChain.Inhomogeneous`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Probability/MarkovChain/Inhomogeneous.lean) | `inhomMarkovChainLaw`, `inhomMarginal`, `tendsto_tvDist_inhomMarginal_of_tendsto_div`, `tvDist_normalizedDensityMeasure_exp_neg_le_of_bounds` |
| Root umbrella module | [`arxiv-2407.02700.lean`](Papers/arxiv_2407_02700/) | Public re-export of all five modules |

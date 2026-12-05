# Hierarchical Over-the-Air Federated Learning with Awareness of Interference and Data Heterogeneity (`arXiv:2401.01442v1`)

## Formalization Notes

The following discrepancies were identified while formalizing `HierOtA_conf7.tex` (`arXiv:2401.01442v1`).

### 1. Redundant $e^{-\mathrm{th}_1}$ Factor in Theorem 1 (Equation (10)) and Appendix A

- **Source location**: `HierOtA_conf7.tex`, Section IV, Theorem 1 (Equation (10), lines 215–222) and Appendix A (lines 413–428).
- **Description**: For a unit-mean exponential fading gain $G = |f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2 \sim \mathrm{Exp}(1)$ and threshold $\mathrm{th}_1 > 0$, the unconditional truncated inverse-gain expectation is
  $$\mathbb{E}\!\left[\mathbf{1}_{\{G > \mathrm{th}_1\}} \frac{1}{G}\right] = \int_{\mathrm{th}_1}^{\infty} \frac{e^{-t}}{t}\,dt = \mathrm{Ei}(\mathrm{th}_1),$$
  which agrees with Section IV (line 199) of the preprint. By contrast, conditioning on $\{G > \mathrm{th}_1\}$ divides by $\mathbb{P}(G > \mathrm{th}_1) = e^{-\mathrm{th}_1}$, giving $\mathbb{E}[G^{-1} \mid G > \mathrm{th}_1] = e^{\mathrm{th}_1}\mathrm{Ei}(\mathrm{th}_1)$. In Appendix A (line 427), $\mathbb{E}\!\left[|f_{\mathbf{y}\mathbf{o}}^{\mathbf{x}}|^2 / |f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2 \;\middle|\; |f_{\mathbf{y}\mathbf{x}}^{\mathbf{x}}|^2 > \mathrm{th}_1\right]$ is evaluated as $\mathrm{Ei}(\mathrm{th}_1)$ (omitting the $e^{\mathrm{th}_1}$ conditioning factor) and then multiplied by $\mathbb{E}[|\mathcal{A}^{\mathbf{x}}|] = M e^{-\mathrm{th}_1}$ (lines 417–419), introducing an extra prefactor $e^{-\mathrm{th}_1}$ in Equation (10). The exact expected inter-cluster uplink interference power is
  $$\Psi_{\mathrm{exact}} = 2 M \rho \lambda_{\mathrm{p}} \frac{\mathrm{Ei}(\mathrm{th}_1)}{R^2 - r_0^2} \int_{2r_0}^{\infty} \int_{0}^{2\pi} \int_{r_0}^{R} y\left(1 + \frac{x^2}{y^2} - 2\frac{x}{y}\cos\theta\right)^{-\frac{\alpha}{2}} x\,dy\,d\theta\,dx = e^{\mathrm{th}_1}\,\Psi_{\mathrm{printed}}.$$
- **Formalization & Counterexample Separation**:
  - `Papers.arxiv_2401_01442.campbell_interClusterInterferencePower` (`InterferencePower.lean`) proves the exact Campbell-theorem and polar-coordinate formula `exactInterClusterInterferencePower`.
  - `Papers.arxiv_2401_01442.paperInterClusterInterferencePower_eq_exp_neg_mul_exact` and `Papers.arxiv_2401_01442.paperInterClusterInterferencePower_ne_exact` (`InterferencePower.lean`) prove that for any $\mathrm{th}_1 > 0$ and positive network parameters ($M \ge 1$, $\rho > 0$, $\lambda_{\mathrm{p}} > 0$, $0 < r_0 < R < 2r_0$, $\alpha > 2$), the printed expression differs strictly from the exact expectation because $e^{-\mathrm{th}_1} < 1$.
  - Because $\Psi$ enters Theorem 2 (Equation (17)), Equation (18), Equation (19), Remarks 1–2, and the inter-cluster distortion results (Equations (25)–(26)) purely as a positive parameter proportional to $\lambda_{\mathrm{p}}$, all subsequent optimality and scaling results hold unchanged.

### 2. Self-Cluster Exclusion in Interfering Sums (Equations (13), (14), (23), and (24))

- **Source location**: `HierOtA_conf7.tex`, Section IV, Equation (13) (intra-cluster uplink error, line 243), Equation (14) (intra-cluster downlink error, line 248), Equation (23) (inter-cluster uplink error, line 316), and Equation (24) (inter-cluster downlink error, line 321).
- **Description**: In Equations (13), (14), (23), and (24), the outer summation over interfering cluster centers is printed as $\sum_{\mathbf{x} \in \Phi_{\mathrm{p}}}$. When substituting Equations (7)–(8) into Equation (11) (yielding Equation (12)) and Equations (7) and (20) into Equation (21) (yielding Equation (22)), the reference-cluster term $\mathbf{x} = \mathbf{o}$ (with $\mathcal{C}_{\mathbf{o}} = \mathcal{C}$ in Equation (24)) separates out to form the desired signal average and the first sum of $\boldsymbol{\epsilon}_{\mathrm{u}}^{\mathbf{o}}$ (respectively $\boldsymbol{\epsilon}_{\mathrm{u}}$), leaving $\sum_{\mathbf{x} \in \Phi_{\mathrm{p}} \setminus \{\mathbf{o}\}}$ in Equations (13), (14), and (24). Likewise, in Equation (23) ($\boldsymbol{\epsilon}_{\mathrm{u}}$), each collaborating server $\mathbf{z} \in \mathcal{C}$ receives uplink interference only from non-self clusters $\mathbf{x} \in \Phi_{\mathrm{p}} \setminus \{\mathbf{z}\}$, directly matching Equation (7) (line 195) and consistent with the $\Phi_{\mathrm{p}} \setminus \{\mathbf{o}\}$ exclusion in Appendix A (line 414).
- **Formalization**: `intraUplinkError`, `intraDownlinkError` (`IntraClusterDistortion.lean`), and `interDownlinkError` (`InterClusterDistortion.lean`) sum over `Φ.erase o` ($\Phi_{\mathrm{p}} \setminus \{\mathbf{o}\}$), and `interUplinkError` (`InterClusterDistortion.lean`) sums over `Φ.erase z` ($\Phi_{\mathrm{p}} \setminus \{\mathbf{z}\}$) for each collaborating server $\mathbf{z} \in \mathcal{C}$, under which the exact signal decompositions `intraClusterGradientEstimate_eq_true_add_errors` (Equation (12)) and `interClusterModelEstimate_eq_true_add_errors` (Equation (22)) hold identically.

## Source & Attribution

- **Title**: *Hierarchical Over-the-Air Federated Learning with Awareness of Interference and Data Heterogeneity*
- **Author(s)**: Seyed Mohammad Azimi-Abarghouyi, Viktoria Fodor
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2401.01442 (`arXiv:2401.01442v1`); arXiv cs.IT (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers the mathematical model, learning algorithm, and analytical results in Sections II–IV and Appendix A of `HierOtA_conf7.tex` (`arXiv:2401.01442v1`). All definitions, theorems, and proofs are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no `sorry` or custom axioms. Section V (*Experimental Results*) reports empirical MNIST convolutional neural network simulation plots and is outside the scope of mathematical proof formalization.

Two minor formula discrepancies in `arXiv:2401.01442v1`—a redundant $e^{-\mathrm{th}_1}$ prefactor in Equation (10) (Theorem 1) and Appendix A, and self-cluster exclusions ($\Phi_{\mathrm{p}} \setminus \{\mathbf{o}\}$ and $\Phi_{\mathrm{p}} \setminus \{\mathbf{z}\}$) in the interfering sums of Equations (13), (14), (23), and (24)—are documented with formal proofs and counterexample separations in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2401_01442.lean`](Papers/arxiv_2401_01442/): Root umbrella importing all five modules below.
- [`Papers/arxiv_2401_01442/SystemModel.lean`](Papers/arxiv_2401_01442/SystemModel.lean): Matérn cluster process with holes (MCP-H) radial density $f_{\|\mathbf{y}\|}(y) = 2y / (R^2 - r_0^2)$, uniform planar annulus offspring probability measure, exponential integral $\mathrm{Ei}(x) = \int_x^\infty e^{-t}/t\,dt$, single-slope path loss, Rayleigh fading exponential distributions, and active device subsets (Section II).
- [`Papers/arxiv_2401_01442/MultiAirFed.lean`](Papers/arxiv_2401_01442/MultiAirFed.lean): Two-level `MultiAirFed` learning updates (Equations (1)–(6)), intra-cluster gradient consensus, and global weighted model parameter aggregation across collaborating clusters (Section III).
- [`Papers/arxiv_2401_01442/InterferencePower.lean`](Papers/arxiv_2401_01442/InterferencePower.lean): Entrywise zero-mean and unit-variance vector normalization, truncated channel-inversion power parameter $\rho$, Campbell's theorem and polar-coordinate derivation of inter-cluster uplink interference power (Theorem 1 / Equation (10) and Appendix A), and comparison with the printed formula (Section IV).
- [`Papers/arxiv_2401_01442/IntraClusterDistortion.lean`](Papers/arxiv_2401_01442/IntraClusterDistortion.lean): Intra-cluster uplink/downlink signal decomposition (Equations (7)–(9) and (11)–(15)), improper radial integral evaluation of $\beta = \frac{2\pi \lambda_{\mathrm{p}} \sigma_{\mathrm{d}}^2}{(\alpha - 2)r_0^{\alpha - 2}}$ (Equation (16)), global quadratic optimality of the intra-cluster normalizing factor $\vartheta_{\mathrm{d}_{\mathbf{y}_0}}^{\mathbf{o}}$ (Theorem 2 / Equation (17) and Equation (18)), cluster-density scaling $\Theta(\lambda_{\mathrm{p}}^{-2})$ vs $\Theta(\lambda_{\mathrm{p}}^2)$ (Remark 1), and i.i.d. active-device scaling $\mathcal{O}(|\mathcal{A}^{\mathbf{o}}|^{-2}) + \mathcal{O}(|\mathcal{A}^{\mathbf{o}}|^{-1})$ (Equation (19) and Remark 2).
- [`Papers/arxiv_2401_01442/InterClusterDistortion.lean`](Papers/arxiv_2401_01442/InterClusterDistortion.lean): Inter-cluster downlink signal decomposition (Equations (20)–(24)), sigma-indexed reduction to intra-cluster distortion (Equation (25)), global optimality of the inter-cluster normalizing factor $\vartheta_{\mathrm{d}_{\mathbf{y}_0}}$ (Equation (26)), minimum inter-cluster distortion, and density/active-device scaling (Section IV).

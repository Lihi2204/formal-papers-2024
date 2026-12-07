# Formalization of *Deformation localisation in stretched liquid crystal elastomers* (`arXiv:2406.05476v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the analytical models, instability criteria, equilibrium branches,
rank-one compatibility, and stripe-width scaling results from Rabin Poudel, Yasemin Şengül, and
L. Angela Mihai, *Deformation localisation in stretched liquid crystal elastomers*
(`arXiv:2406.05476v2`, Mechanics of Soft Materials 2024), proved under standard Lean axioms.

## Scope

- **Formalized results**:
  - **Section 2 & Appendix A**: Two-network
    incompressible uniaxial nematic liquid crystal elastomer (LCE) strain energy $W^{(lce)}$,
    natural shape parameter $a(Q) = (1 + 2Q)/(1 - Q)$, uniaxial natural deformation tensor
    $\mathbf{G}(a, \mathbf{n})$, local elastic deformation tensor $\mathbf{A} = \mathbf{G}^{-1}\mathbf{F}\mathbf{G}_{0}$,
    neo-Hookean ($\mu^{(2)} = 0$) and neoclassical ($\mu^{(1)} = 0$) limits, uniaxial first
    Piola–Kirchhoff stress identities ($w'(\lambda) = P_{1}$, $P_{2} = P_{3} = 0$, $P_{1} > 0$),
    the constant-order non-necking theorem $w''(\lambda) = \widetilde{w}''(\alpha) a(Q)^{-2/3} > 0$
    and its neo-Hookean and Mooney–Rivlin corollaries, the calibrated order parameter $Q(\lambda)$,
    exact first and second derivatives of the nondimensionalised energy $w(\eta, \lambda)$,
    interval-certified sign changes of $w''(3, \lambda)$ yielding critical stretches
    $\lambda_{1} \in (1.27, 1.28)$ and $\lambda_{2} \in (1.36, 1.37)$, verification of the
    $1.28 < \lambda < 0.37$ typographical slip (`## Formalization Notes`), and necking suppression at
    $\lambda = 1.32$ for $\eta \ge 5$.
  - **Section 3 & Section 3.1 (`Optimal stripe width`)**: In-plane director
    rotation $\mathbf{n}(\theta) = (\cos\theta, \sin\theta, 0)^{T}$, perturbed simple-shear
    deformation gradient $\mathbf{F}(\lambda, \varepsilon)$, exact local elastic tensor $\mathbf{A}$
    and reduced energy $w(\lambda, \varepsilon, \theta)$, first and second partial derivatives at
    $(0, 0)$ and $(0, \pi/2)$, quadratic expansion and Schur-complement linear instability criteria
    yielding the combined stretch band $a^{1/3}((\eta+1)/(\eta+a))^{1/3} < \lambda < a^{1/3}((\eta+a)/(\eta+1))^{1/3}$
    and neoclassical limit $(1, a^{2/3})$, exact nontrivial equilibrium branches $(\pm\varepsilon_{0}, \pm\theta_{0})$,
    strict energy minimization relative to both uniform states, rank-one geometric compatibility
    $\mathrm{rank}(\mathbf{F}_{+} - \mathbf{F}_{-}) = 1$, Frank-augmented strain energy $W^{(nlce)}$,
    and optimal stripe width minimization $h_{\mathrm{opt}} = |\gamma|^{-1}(L_{1}\sqrt{k/\mu})^{1/2}$
    together with the $4 L_{1}$, $100 k$, and $1{,}000 k$ scaling laws referenced in Section 4.
- **Non-theorem content**: Section 4 FEBio three-dimensional finite
  element simulation plots and Appendix B (`\label{append:Qdata}`, Table B.1) empirical calibration
  measurements are numerical/experimental illustrations rather than mathematical theorems.
- **Axioms**: Every theorem in this formalization is proved under standard Lean axioms (`propext`,
  `Classical.choice`, `Quot.sound`).

## Module Map

- [`Papers/arxiv_2406_05476.lean`](Papers/arxiv_2406_05476/) — Umbrella module re-exporting all six
  formalization modules.
- [`Papers/arxiv_2406_05476/Model.lean`](Papers/arxiv_2406_05476/Model.lean) — Natural shape parameter `naturalShapeParam`,
  natural deformation tensor `naturalDeformationTensor`, local elastic tensor `localElasticTensor`,
  two-network energy `lceStrainEnergy`, and Frank-augmented energy `frankLceStrainEnergy`.
- [`Papers/arxiv_2406_05476/UniaxialNecking.lean`](Papers/arxiv_2406_05476/UniaxialNecking.lean) — Uniaxial tension
  kinematics, Piola–Kirchhoff stress identities, and Appendix A constant-order non-necking theorem
  with neo-Hookean and Mooney–Rivlin corollaries.
- [`Papers/arxiv_2406_05476/NeckingInstability.lean`](Papers/arxiv_2406_05476/NeckingInstability.lean) — Calibrated order
  parameter `calibratedOrderParam`, nondimensionalised energy `nondimNeckingEnergy` and derivatives,
  sign-change certificates at $\eta = 3$, critical inflection stretches, `0.37` typo verification,
  and $\eta \ge 5$ suppression.
- [`Papers/arxiv_2406_05476/StripeKinematics.lean`](Papers/arxiv_2406_05476/StripeKinematics.lean) — Rotated in-plane
  director `rotDirector`, shear deformation gradient `stripeDeformationGrad`, reduced energy
  `stripeStrainEnergy`, and first and second partial derivatives at $(0, 0)$ and $(0, \pi/2)$.
- [`Papers/arxiv_2406_05476/StripeStability.lean`](Papers/arxiv_2406_05476/StripeStability.lean) — Quadratic energy
  expansion `stripeQuadApprox`, linearized director angle `stripeQuadOptAngle`, Schur-complement
  linear instability equivalences, combined stretch band, and neoclassical limit bounds.
- [`Papers/arxiv_2406_05476/StripeEquilibria.lean`](Papers/arxiv_2406_05476/StripeEquilibria.lean) — Striped equilibrium
  solutions `stripeShearEq` and `stripeAngleEq`, shear stationarity and exact angular residual
  `stripeEnergyDerivTheta_eq_formula`, strict energy drop below uniform branches, rank-one
  compatibility `stripeDeformationGrad_sub_neg_rank`, and Section 3.1 optimal stripe width
  `optimalStripeWidth` and scaling laws.
- `## Formalization Notes` — Verified compiled discrepancies in Section 2
  (`1.28 < λ < 0.37`) and Section 3 (`∂w / ∂θ` residual for equations (19b) and (32)–(33)).

## Formalization Notes

The notes below record compiled mathematical discrepancies identified during the formalization of
Rabin Poudel, Yasemin Şengül, and L. Angela Mihai, *Deformation localisation in stretched liquid
crystal elastomers*, `arXiv:2406.05476v2` (`LCE-localisation-2024.tex`),
verified under standard Lean axioms.

### 1. Typographical upper bound in the necking stretch interval for $\eta = 3$

- **Source location**: `LCE-localisation-2024.tex` (`arXiv:2406.05476v2`),
  Section 2, line 165.
- **Compiled statement**: For $\eta = \mu^{(1)} / \mu^{(2)} = 3$, the text states that $w''(\lambda)$
  changes sign from positive to negative at $\lambda_{*} \approx 1.28$ and from negative to positive
  at $\lambda^{*} \approx 1.37$, and then writes:
  > "In this case, necking occurs for $1.28<\lambda<0.37$."
- **Note**: The upper endpoint $0.37$ is a typographical slip for $\lambda^{*} \approx 1.37$.
  Because $1.28 > 0.37$, the printed open interval $(1.28, 0.37)$ is empty, whereas the nondimensionalised
  strain-energy function $w(3, \lambda)$ actually satisfies $w''(3, \lambda) < 0$ on the nonempty
  interval $(\lambda_{*}, \lambda^{*}) \approx (1.28, 1.37)$ (for example at $\lambda = 33/25 = 1.32$).
- **Counterexample & repair in Lean 4**:
  - `Papers.arxiv_2406_05476.necking_erratum_empty_interval`
    (`Papers/arxiv_2406_05476/NeckingInstability.lean`) proves simultaneously that
    `Set.Ioo (128 / 100 : ℝ) (37 / 100) = ∅`, while `(33 / 25 : ℝ) ∈ Set.Ioo (128 / 100 : ℝ) (137 / 100)`
    satisfies `deriv (deriv (nondimNeckingEnergy 3)) (33 / 25) < 0`.
  - `Papers.arxiv_2406_05476.exists_necking_critical_stretches`
    (`Papers/arxiv_2406_05476/NeckingInstability.lean`) proves the existence of sharp inflection points
    $\lambda_{1} \in (1.27, 1.28)$ and $\lambda_{2} \in (1.36, 1.37)$ where $w''(3, \lambda_{1}) = 0$
    and $w''(3, \lambda_{2}) = 0$.

### 2. Angular stationarity residual for the closed-form striped branch $(\pm\varepsilon_{0}, \pm\theta_{0})$

- **Source location**: `LCE-localisation-2024.tex` (`arXiv:2406.05476v2`),
  Section 3, equations (19b) and (32)–(33) (lines 273–277, 322–326).
- **Compiled statement**: For $a > 1$, $\eta = \mu^{(1)} / \mu^{(2)} \ge 0$, and $\lambda$ in the
  instability interval
  $$a^{1/3}\left(\frac{\eta + 1}{\eta + a}\right)^{1/3} < \lambda < a^{1/3}\left(\frac{\eta + a}{\eta + 1}\right)^{1/3},$$
  the text states that the simultaneous equilibrium system $\partial w / \partial \varepsilon = 0$
  and $\partial w / \partial \theta = 0$ admits the closed-form solution
  $$\varepsilon_{0} = \pm\frac{\sqrt{P Q}}{M}, \qquad \theta_{0} = \pm\arctan\sqrt{\frac{P}{Q}},$$
  where $P = \lambda^{3}(\eta + a) - a(\eta + 1)$, $Q = a(\eta + a) - \lambda^{3}(\eta + 1)$,
  $D = (a - 1)(\lambda^{3} + a)$, and $M = a\lambda^{1/2}(2\eta + a + 1)$.
- **Note**: While the shear stationarity equation $\partial w / \partial \varepsilon(\lambda, \pm\varepsilon_{0}, \pm\theta_{0}) = 0$
  holds identically across the entire instability interval, and $(\pm\varepsilon_{0}, \pm\theta_{0})$
  strictly lowers the strain energy below both uniform states $(0, 0)$ and $(0, \pi / 2)$, the
  angular partial derivative $\partial w / \partial \theta(\lambda, \varepsilon_{0}, \theta_{0})$
  does not vanish identically; instead it equals
  $$\frac{\partial w}{\partial \theta}(\lambda, \varepsilon_{0}, \theta_{0})
  = \mu^{(2)}(a - 1)\frac{\sqrt{P Q}}{D}\left(\lambda^{-1} - a^{-1}\lambda^{2}
  + \frac{\lambda^{-1/2}(P - Q)}{M} - \frac{P Q}{M^{2}}\right).$$
  For instance, at the admissible point $\eta = 0$ ($\mu^{(1)} = 0$), $\mu^{(2)} = 1$, $a = 4$,
  $\lambda = 2 \in (1, 4^{2/3})$, we have $P = 28$, $Q = 8$, $D = 36$, $M = 20\sqrt{2}$, and
  $$\frac{\partial w}{\partial \theta}(2, \varepsilon_{0}, \theta_{0})
  = 3 \cdot \frac{\sqrt{224}}{36} \cdot \left(\frac{1}{2} - 1 + \frac{1}{2} - \frac{224}{800}\right)
  = -\frac{7\sqrt{224}}{300} < 0.$$
- **Counterexample & exact formula in Lean 4**:
  - `Papers.arxiv_2406_05476.stripeEnergyDerivEps_eq_zero` and
    `Papers.arxiv_2406_05476.stripeEnergyDerivEps_neg_eq_zero`
    (`Papers/arxiv_2406_05476/StripeEquilibria.lean`) verify $\partial w / \partial \varepsilon = 0$
    for both $(\varepsilon_{0}, \theta_{0})$ and $(-\varepsilon_{0}, -\theta_{0})$, while
    `Papers.arxiv_2406_05476.stripeStrainEnergy_eq_drop` and
    `Papers.arxiv_2406_05476.stripeStrainEnergy_eq_lt_uniform` prove the exact strict energy
    reduction below $(0, 0)$ and $(0, \pi / 2)$.
  - `Papers.arxiv_2406_05476.stripeEnergyDerivTheta_eq_formula`
    (`Papers/arxiv_2406_05476/StripeEquilibria.lean`) establishes the exact closed-form residual
    of $\partial w / \partial \theta(\lambda, \varepsilon_{0}, \theta_{0})$, and
    `Papers.arxiv_2406_05476.stripeEnergyDerivTheta_eq_counterexample` certifies that it is
    strictly negative at $(\eta, \mu^{(2)}, a, \lambda) = (0, 1, 4, 2)$.

## Source & Attribution

- **Title**: *Deformation localisation in stretched liquid crystal elastomers*
- **Author(s)**: Rabin Poudel, Yasemin Şengül, L. Angela Mihai
- **Copyright**: Copyright © 2024 Rabin Poudel, Yasemin Şengül, L. Angela Mihai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.05476 (`arXiv:2406.05476v2`); DOI: https://doi.org/10.1007/s42558-024-00063-2; Mechanics of Soft Materials 2024
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

# On the GREM Approximation of TAP Free Energies (`arXiv:2401.13507v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Giulia Sebastiani and Marius Alexander Schmidt, *On the GREM approximation of TAP free energies* (`arXiv:2401.13507v1`, `main.tex`), completed **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s.

## Source & Attribution

- **Title**: *On the GREM approximation of TAP free energies*
- **Author(s)**: Giulia Sebastiani, Marius Alexander Schmidt
- **Copyright**: Copyright © 2024 Giulia Sebastiani, Marius Alexander Schmidt (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2401.13507 (`arXiv:2401.13507v1`); arXiv cond-mat.dis-nn (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Probability measures on $\mathbb{R}^n$ are modeled via `MeasureTheory.ProbabilityMeasure (Fin n → ℝ)` endowed with the weak topology, relative entropy via `InformationTheory.klDiv`, empirical measures via `TauCeti.Probability.empiricalMeasureOfFintype`, and Sanov large-deviation bounds via `TauCeti.Probability.{sanovRate, hasLDP_empiricalMeasure_polish, isExponentiallyTight_empiricalMeasure_polish}`.
- **Source discrepancies (Case-1 repairs)**: Three local statement discrepancies in `main.tex` (`main.tex:319, 355`, `main.tex:427`, and `main.tex:453`) have formal counterexamples and repairs documented in [Formalization Notes](#formalization-notes) and proved in `ErrataCounterexamples.lean`, `ParisiMinimizer.lean`, `BoltzmannGibbs.lean`, and `TapSpecialization.lean`. In particular, the SK/TAP specialization (`main.tex:355`, Footnote 2) holds after compact field truncation (`parisiPrinciple_tapTrunc`, `gremFreeEnergy_tapTrunc_tendsto_parisi`) or for compactly supported coordinate disorder (`parisiPrinciple_tapSK_of_compactSupport`, `gremFreeEnergy_tapSK_tendsto_of_compactSupport`), because `tapFSK` is unbounded (`erratum_tapFSK_unbounded`, `erratum_tapFunctionalSK_not_continuous`).
- **Scope note on non-hierarchical Remark 1.1**: Remark 1.1 (`main.tex:258-261`) is purely bibliographic prose citing prior results on TAP equations and Guerra's interpolation and contains no theorem proved in the paper.

## Module Map

| Module | Mathematical Content |
| :--- | :--- |
| `Defs.lean` | Section 1 TAP identity (`coinTossingRate`, `tapFreeEnergy`, `tapFunctionalValue`), Section 2 GREM tree/empirical measures (`prodMeasure`, `prefixMarginal`, `entropicSet`, `GremNode`, `GremIndex`, `gremEmpirical`, `gremFreeEnergy`), Parisi functional (`parisiSimplex`, `parisiAux`, `parisiValue`), SK/TAP maps (`tapPhiSK`, `tapVarphiSK`, `tapFSK`, `tapFunctionalSK`). |
| `KullbackLeiblerTools.lean` | Closedness/compactness/convexity of `entropicSet γ Θ μ` (`K`), convex mixing toward `prodMeasure μ`, prefix KL chain rule, and fiberwise Donsker–Varadhan bound. |
| `BoltzmannGibbsUpper.lean` | Counting variable `gremCount`, branch cardinality asymptotics, marginal product/empirical laws, Sanov/Markov upper bounds, and almost-sure upper bound for Theorem 2.1. |
| `BoltzmannGibbs.lean` | Pairwise second-moment concentration `gremCount_concentration`, almost-sure lower bound, Theorem 2.1 (`boltzmannGibbsPrinciple`), and continuous Gaussian disorder witness (`exists_gremDisorder_witness`). |
| `ParisiMeasure.lean` | Parisi Gibbs tilt factors, Radon–Nikodym density `parisiDensity`, probability measure `parisiMeasure` (`G^{q, m}`), conditional entropies `parisiCondEnt`, and marginal KL chain rule. |
| `ParisiMinimizer.lean` | Lipschitz stability of `parisiAux`, Jensen bound, sharp lower bound `parisiValue_lower_bound`, joint continuity, and global minimizer existence `exists_isMinOn_parisiValue`. |
| `ParisiBlockDeriv.lean` | Constant-block perturbation `blockUpdate` and directional derivative `hasDerivAt_parisiValue_blockUpdate`. |
| `ParisiDerivatives.lean` | Exact `q`-partial derivative, first-order stationarity `∫ φ dG = q̄`, entropic feasibility `G^{q̄, m̄} ∈ entropicSet γ Θ μ`, and block entropy saturation identities/inequalities. |
| `ParisiLemma.lean` | Telescoping divergence gaps `parisiD` and Lemma 4.1 (`le_parisiFunctional_parisiMeasure_of_isMin`). |
| `ParisiPrinciple.lean` | Duality equality at a minimizer, Theorem 2.2 (`parisiPrinciple`, `parisiPrinciple_of_continuous`), combined GREM-TAP Parisi limit (`gremFreeEnergy_tendsto_parisiPrinciple`), Remark 2.3 (`parisiValue_one`, `parisiPrinciple_one`), and non-vacuity witness (`exists_parisiPrinciple_witness`). |
| `ErrataCounterexamples.lean` | Formal counterexamples for unboundedness/discontinuity of `tapFunctionalSK` (`erratum_tapFSK_unbounded`, `erratum_tapFunctionalSK_not_continuous`), non-concavity and non-uniqueness in the Boltzmann–Gibbs objective (`erratum_bg_not_concave`, `erratum_bg_nonunique_maximizer`), and the Section 4 lower-bound sign typo (`erratum_parisiLowerBound_sign_counterexample`). |
| `TapSpecialization.lean` | SK/TAP derivative/continuity properties, `tapFunctionalSK_gremEmpirical_eq`, truncated and compactly supported Parisi principles and GREM-TAP free-energy limits (`parisiPrinciple_tapTrunc`, `parisiPrinciple_tapSK_of_compactSupport`, `gremFreeEnergy_tapTrunc_tendsto_parisi`, `gremFreeEnergy_tapSK_tendsto_of_compactSupport`), and Rademacher disorder witness (`exists_tapSK_compactSupport_witness`). |

## Source Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2401_13507`) |
| :--- | :--- |
| Eq. `\eqref{alternative_coin_tossing}` (`main.tex:247`) | `coinTossingRate_eq_artanh_sub_log_cosh` |
| Eq. `\eqref{TAP_fe_no_cav}`–`\eqref{TAP_SK_function_2}` (`main.tex:243-290`) | `tapFreeEnergy_eq_tapFunctionalValue_of_tapEq` |
| Eq. `\eqref{GREM_TAP_free_energy}`, `\eqref{GREM_vectors}`, `\eqref{set_K}` (`main.tex:305-351`) | `gremVec`, `gremEmpirical`, `gremFreeEnergy`, `entropicSet` |
| Eq. `\eqref{TAP_SK_functional}`, `\eqref{specific_SK}`, `\eqref{grem_fields}` (`main.tex:319-333`) | `tapPhiSK`, `tapVarphiSK`, `tapFSK`, `tapFunctionalSK_gremEmpirical_eq` |
| Theorem 2.1 (`\label{gibbs}`, `main.tex:342-353`, §3 `main.tex:389-440`) | `boltzmannGibbsPrinciple`, `ae_eventually_gremFreeEnergy_le`, `ae_eventually_le_gremFreeEnergy`, `gremCount_concentration` |
| Theorem 2.2 (`\label{parisi_grem_tap_teor}`, `main.tex:368-378`, `665-666`) | `parisiPrinciple`, `parisiPrinciple_of_continuous`, `parisiFunctional_parisiMeasure_eq_parisiValue_of_isMin`, `gremFreeEnergy_tendsto_parisiPrinciple` |
| Footnote 2 SK/TAP specialization (`main.tex:355`) | `parisiPrinciple_tapTrunc`, `parisiPrinciple_tapSK_of_compactSupport`, `gremFreeEnergy_tapTrunc_tendsto_parisi`, `gremFreeEnergy_tapSK_tendsto_of_compactSupport` |
| Remark 2.3 (`\label{remark_remtap_1rsb}`, `main.tex:380-384`) | `parisiValue_one`, `parisiPrinciple_one` |
| Section 4 minimizer existence (`main.tex:444-458`) | `jensen_parisiAux_le`, `parisiValue_lower_bound`, `exists_isMinOn_parisiValue` |
| Lemma 4.1 (`\label{lem_derivatives}`, `main.tex:460-663`) | `parisiMeasure`, `integral_varphi_parisiMeasure_eq_of_isMin`, `parisiMeasure_mem_entropicSet_of_isMin`, `parisiD`, `parisiD_step`, `le_parisiFunctional_parisiMeasure_of_isMin` |
| Case-1 discrepancies (`main.tex:319, 355, 427, 453`) | `erratum_tapFSK_unbounded`, `erratum_tapFunctionalSK_not_continuous`, `erratum_bg_not_concave`, `erratum_bg_nonunique_maximizer`, `erratum_parisiLowerBound_sign_counterexample` |

## Formalization Notes

This document records three mathematical discrepancies identified while formalizing
`main.tex` (`arXiv:2401.13507v1`, Giulia Sebastiani and
Marius Alexander Schmidt, *On the GREM approximation of TAP free energies*). Each item is
local and repairable without affecting the validity of Theorem 2.1, Lemma 4.1, or
Theorem 2.2 under their repaired formulations, and each discrepancy is accompanied by a
formal counterexample and repair verified under standard Lean axioms in
`Papers/arxiv_2401_13507/ErrataCounterexamples.lean` and the companion modules.

### 1. Unboundedness and Lack of Weak Continuity of the SK/TAP Functional (`main.tex:319, 355`)

- **Compiled statement**: `main.tex:319` states that
  $\boldsymbol{\Phi}_{\mathrm{TAP}} : \mathcal{M}_1^+(\mathbb{R}^n) \to \mathbb{R}$ is
  continuous, and Footnote 2 (`main.tex:355`) specializes Theorem 2.2 (`parisi_grem_tap_teor`)
  by taking $f(\mathbf{x}) = f_{\mathrm{SK}}(\sum_{k=1}^n x_k)$ where
  $f_{\mathrm{SK}}(x) = -\frac{\beta}{2} x \tanh(h + \beta x) + \log \cosh(h + \beta x)$,
  whereas Theorem 2.2 assumes $\varphi, f : \mathbb{R}^n \to \mathbb{R}$ are bounded and
  continuous.
- **Discrepancy**: For every $\beta \ne 0$ and $h \in \mathbb{R}$, $f_{\mathrm{SK}}(x)$ grows
  linearly as $\frac{|\beta|}{2}|x|$ when $|x| \to \infty$, so $f_{\mathrm{SK}}$ is unbounded
  on $\mathbb{R}$, $\int f_{\mathrm{SK}}(\sum_{k=1}^n x_k)\,d\nu$ is not everywhere finite on
  $\mathcal{M}_1^+(\mathbb{R}^n)$, and `tapFunctionalSK` fails to be weakly continuous even
  when restricted to finitely supported probability measures.
- **Formal counterexamples**:
  - `Papers.arxiv_2401_13507.erratum_tapFSK_unbounded` proves
    $\forall C \in \mathbb{R},\ \exists x \in \mathbb{R},\ C < |f_{\mathrm{SK}}(x)|$ for all
    $\beta \ne 0$.
  - `Papers.arxiv_2401_13507.erratum_tapFunctionalSK_not_continuous` proves
    $\neg \mathrm{Continuous}(\mathrm{tapFunctionalSK})$ on `ProbabilityMeasure (Fin n → ℝ)`
    for every $n > 0$ and $\beta \ne 0$, witnessed by finitely supported mixtures
    $\nu_k = \frac{1}{k+1}\delta_{x_k} + (1 - \frac{1}{k+1})\delta_0 \to \delta_0$ weakly.
- **Formal repair (`TapSpecialization.lean`)**:
  - `Papers.arxiv_2401_13507.parisiPrinciple_tapTrunc` establishes Theorem 2.2 for the
    compactly truncated field function `tapFSKTrunc β h R y` at every cutoff $R \ge 0$.
  - `Papers.arxiv_2401_13507.parisiPrinciple_tapSK_of_compactSupport` establishes the exact
    untruncated SK/TAP Parisi principle for `tapFunctionalSK` whenever every coordinate law
    $\mu_k$ is supported on a bounded interval $[-r, r]$.

### 2. Non-Concavity and Non-Uniqueness of Maximizers in the Proof of Theorem 2.1 (`main.tex:427`)

- **Compiled statement**: In the proof of the lower bound of Theorem 2.1 (`gibbs`),
  `main.tex:427` states that $\nu \mapsto \boldsymbol{\Phi}[\nu] - H(\nu \mid \mu)$ is
  concave on $\mathcal{K}$ and therefore admits a unique solution on $\mathcal{K}$.
- **Discrepancy**: Under the sole hypothesis of Theorem 2.1 that
  $\boldsymbol{\Phi} : \mathcal{M}_1^+(\mathbb{R}^n) \to \mathbb{R}$ is weakly continuous
  (even for functionals of the form $\Phi(\int \varphi\,d\nu)$ with convex $\Phi$), the map
  $\nu \mapsto \boldsymbol{\Phi}[\nu] - H(\nu \mid \mu)$ need not be concave on $\mathcal{K}$
  and need not have a unique maximizer.
- **Formal counterexamples**: Taking $n = 1$, $\gamma_0 = 1$, $\Theta = 1$, symmetric
  two-point disorder $\mu_0 = \frac{1}{2}(\delta_{-1} + \delta_1)$, and
  $\Phi(\nu) = C (\int \tanh(x_0)\,d\nu)^2$ with $C = 8 \log 2 / \tanh^2(1)$:
  - `Papers.arxiv_2401_13507.erratum_bg_not_concave` shows that the objective at the midpoint
    $\frac{1}{2}(\delta_{-1} + \delta_1) = \mu$ is strictly smaller than the average of its
    values at $\delta_{-1}, \delta_1 \in \mathcal{K}$.
  - `Papers.arxiv_2401_13507.erratum_bg_nonunique_maximizer` exhibits two distinct
    maximizers $\nu_1 \ne \nu_2$ in `entropicSet γ Θ μ` via sign-flip symmetry.
- **Formal repair**: Only the existence of *at least one* maximizer $\nu^* \in \mathcal{K}$
  is needed to construct the perturbed interior measure $\nu_a = a \mu + (1 - a)\nu^*$ in
  the lower bound of Theorem 2.1, and existence holds unconditionally from compactness of
  `entropicSet γ Θ μ` (`isCompact_entropicSet`) and upper semicontinuity of
  $\nu \mapsto \boldsymbol{\Phi}(\nu) - H(\nu \mid \mu)$.

### 3. Sign Typo in the Lower Bound on $P(q, \mathbf{m})$ (`main.tex:453`)

- **Compiled statement**: Section 4 (`main.tex:453`) prints
  $$P(q, \mathbf{m}) \ge \Phi(q) - q \Phi'(q) + \sup_{\mathbf{x} \in \mathbb{R}^n} |\Phi'(q)\varphi(\mathbf{x}) + f(\mathbf{x})| + \sum_{k=1}^n \frac{\gamma_k \Theta \log 2}{m_k} - \Theta \log 2.$$
- **Discrepancy**: Passing from $\int (\Phi'(q)\varphi + f)\,d\mu$ (`main.tex:448`) to a lower
  bound in terms of the uniform norm produces $-\sup |\Phi'(q)\varphi + f|$ (with a minus sign,
  not a plus sign).
- **Formal counterexample**: `Papers.arxiv_2401_13507.erratum_parisiLowerBound_sign_counterexample`
  instantiates all standing Section 4 hypotheses with $n = 1$, $\Phi(x) = -x^2$ ($\Phi''(x) = -2 < 0$),
  $\varphi(x_0) = \sin(x_0)$, $f \equiv -1$, $\gamma_0 = 1$, $\Theta = 1$, $\mu_0 = \delta_0$,
  $q = 0 \in [-1, 1]$, and $m_0 = 1$, where $P(0, 1) = -1 < 1$.
- **Formal repair (`ParisiMinimizer.lean`)**: `Papers.arxiv_2401_13507.parisiValue_lower_bound`
  proves the sharp lower bound with $-\,(|\Phi'(q)| C_\varphi + C_f)$ in place of
  $+\sup |\dots|$, which preserves the coercive blow-up as $m_0 \to 0^+$ and minimizer
  existence (`exists_isMinOn_parisiValue`).

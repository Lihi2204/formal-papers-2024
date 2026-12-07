# Nonexistence Results for a Degenerate Goursat Type Problem (`arXiv:2411.03970v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of:

* **Authors**: Carlos Alberto Reyes Peña, Olimpio Hiroshi Miyagaki, Rodrigo da Silva Rodrigues
  (listed in `.tex` frontmatter as Olimpio Hiroshi Miyagaki, Carlos Alberto Reyes Peña, Rodrigo da
  Silva Rodrigues)
* **Title**: *Nonexistence results for a degenerate Goursat type Problem*
* **Source**: [arXiv:2411.03970v1](https://arxiv.org/abs/2411.03970) (`arXiv:2411.03970`,
  posted `2024-11-06`, `math.AP`)
* **Verification Status**: All formalized definitions, intermediate lemmas, counterexamples, repaired
  claims, and main theorems compile cleanly with zero `sorry`s under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero megatheorems and zero conjecture axioms.

## Scope and Mathematical Notes

Every theorem, proposition, lemma, and construction in the compiled source
(`Nonexistence_results_for_a_degenerate_Goursat_type_Problem..tex`) is formalized in Lean 4 under
`namespace Papers.arxiv_2411_03970`. Where the source text omits standing hypotheses or contains
repairable mathematical or typographical discrepancies, we document the precise assumptions and prove
explicit counterexamples and sharp statements in Lean (detailed in
[Formalization Notes](#formalization-notes)):

* **Proposition 1 (Introduction, `L199–205`) and Proposition 2 (Section 2, `L381–406`)**:
  Formalized over nonempty regular-open `D`-star-shaped domains (Section 2, `L251`, covering all
  four Tricomi domains `Ω₁, Ω₂, Ω₃, Ω₄` where `(0 : ℂ) ∈ ∂Ω` and `(0 : ℂ) ∉ Ω`) in
  `proposition1_repaired` (`0 < p`), `proposition1` (`1 ≤ p`), and `proposition1_jordan` (alongside
  `proposition1_of_zero_mem` for arbitrary open sets containing `0`). Necessity of `0 < m₁ + m₂`
  is witnessed by `proposition1_zero_exponents_degenerate`.
* **Theorem 8 (Section 4, on `Ω₄`, Steps 4–5, `L1095–1102`)**: On `Ω₄`, the outward orientation
  along `BC''` reverses the sign of `∫_{BC''} (ω₁ + ω₂)`, refuted by an explicit `C^∞`
  counterexample in `theorem6_step4_disproof`. The main conclusion (`theorem6`) is proved cleanly
  and unconditionally for every `Odd m₁`, `y₀ < 0`, and `0 < α` via a valid
  `W = y u_y - (1/2) u` Pohožaev multiplier.
* **Boundary labels, parametrizations, and exponent conditions**: Formalized statements in
  `theorem4` (Theorem 6), `theoremB` (Theorem 2), `theorem5` (Theorem 7), and `theorem6`
  (Theorem 8) match the `AC'`/`AC''` boundary arcs, positive-base polynomial parametrizations
  `paramAC1`..`paramBC3`, and positivity `0 < α`.

Note that four external PDF illustrations referenced in the source (`Sorvetinho.pdf`,
`Sorvetinho2.pdf`, `Sorvetinho3.pdf`, `TrianguloCaracteristico.pdf`) are absent from the archived
LaTeX source bundle; all domain constructions (`Ω₁, Ω₂, Ω₃, Ω₄`) are completely specified by the
analytic equations in Section 3 (eqs. (13)–(24)) and Section 4 (`L1053–1063`) and formalized
directly.

## Module Map

* [`Papers/arxiv_2411_03970.lean`](Papers/arxiv_2411_03970/): Root export module re-exporting all nine
  paper modules.
* [`Papers/arxiv_2411_03970/Defs.lean`](Papers/arxiv_2411_03970/Defs.lean): Critical exponents `criticalExponent` and
  `criticalPower`, weighted gradient `weightedGrad`, weighted Sobolev norm `weightedSobolevNorm`,
  `D`-starlike boundary lemma (Lemma 1, `dStarlike_of_dStarShaped`), characteristic curve predicates
  (`IsCharacteristicCurve`, `IsGellerstedtCharacteristic`), vertices (`vertexC1X`..`vertexC3Y`),
  characteristic sets (`arcAC1`..`arcBC3`), and smooth parametrizations (`paramAC1`..`paramBC3`).
* [`Papers/arxiv_2411_03970/Domains.lean`](Papers/arxiv_2411_03970/Domains.lean): Generalized Tricomi domains
  `TricomiDomain1` (`Ω₁`), `TricomiDomain2` (`Ω₂`), `TricomiDomain3` (`Ω₃`), and `tricomiDomain4`
  (`Ω₄`), concrete model witnesses `modelTricomiDomain1`..`modelTricomiDomain3`, piecewise `C¹`
  regularity, boundary injectivity (`boundaryLoop_injOn`), and positive Jordan orientation
  (`jordanSign_boundaryLoop_eq_one`).
* [`Papers/arxiv_2411_03970/DomainStarShaped.lean`](Papers/arxiv_2411_03970/DomainStarShaped.lean): Explicit open-set
  and closure characterizations (`tricomiDomain4_domain_eq`, `mem_tricomiDomain4_domain_iff`,
  `tricomiDomain4_horizontal_mem`) and `D`-star-shapedness (`tricomiDomain4_isDStarShaped`,
  `modelTricomiDomain1_isDStarShaped`..`modelTricomiDomain3_isDStarShaped`).
* [`Papers/arxiv_2411_03970/ScalingSobolev.lean`](Papers/arxiv_2411_03970/ScalingSobolev.lean): Dilation covariance
  (`gellerstedtOp_dilatedSol_eq_zero`), `D`-star-shaped flow invariance
  (`nonhomogeneousFlow_mem_of_isDStarShaped`, `regularOpen_of_isJordanCurve`), norm properties of
  `weightedSobolevNorm`, scaling formulas (`integral_dilatedSol_abs_rpow`,
  `weightedGradL2NormSq_dilatedSol`), and Propositions 1–2 (`proposition1_repaired`, `proposition1`,
  `proposition1_jordan`, `proposition1_of_zero_mem`, `proposition1_zero_exponents_degenerate`,
  `nonvacuity_proposition1`).
* [`Papers/arxiv_2411_03970/Pohozaev.lean`](Papers/arxiv_2411_03970/Pohozaev.lean): Characteristic curve ODE proofs
  (`isGellerstedtCharacteristic_paramAC1`..`paramBC3`), characteristic derivatives `charDerivPlus`
  and `charDerivMinus`, vanishing of characteristic flux, Pohožaev divergence steps, and Theorems
  1 and 3–5 (`theoremA`, `theorem1`, `theorem2`, `theorem3`).
* [`Papers/arxiv_2411_03970/HardyBounds.lean`](Papers/arxiv_2411_03970/HardyBounds.lean): Weighted 1D Hardy–Sobolev
  inequality (`lemma2_hardy_sobolev`, `lemma2_hardy_sobolev_l2`, citing Opic–Kufner Lemma 2),
  integration by parts `ibp_oneSub_pow_mul_deriv`, `hardy_oneSub_ineq`, and boundary integral
  nonnegativity on `σ₁`, `σ₂`, `BC`, and `BC'` (`domain1_sigma1_pohozaev_nonneg`,
  `domain2_sigma2_pohozaev_nonneg`, `domain1_BC_pohozaev_nonneg`, `domain2_BC_pohozaev_nonneg`).
* [`Papers/arxiv_2411_03970/Theorems45.lean`](Papers/arxiv_2411_03970/Theorems45.lean): Power nonlinearity helpers
  (`powNonlin`, `powPrim`) and main supercritical nonexistence theorems `theorem4` (Theorem 6 on
  `Ω₁`), `theoremB` (Theorem 2 on `Ω₁` with `4 ∣ m₂`), and `theorem5` (Theorem 7 on `Ω₂`).
* [`Papers/arxiv_2411_03970/Theorem6Disproof.lean`](Papers/arxiv_2411_03970/Theorem6Disproof.lean): Characteristic vertex
  balance (`domain3_BC_balance`) and explicit smooth counterexample `theorem6_step4_disproof`
  refuting Steps 4–5 of Theorem 8 (`L1095–1102`) on `Ω₄`.
* [`Papers/arxiv_2411_03970/Nonexistence.lean`](Papers/arxiv_2411_03970/Nonexistence.lean): Corrected Theorem 8 (`theorem6`
  on `Ω₄` via a `y u_y - (1/2) u` Pohožaev multiplier) and joint hypothesis non-vacuity witnesses
  (`nonvacuity_theorem4`, `nonvacuity_theorem5`, `nonvacuity_theorem6`), re-exporting
  `Theorems45` and `Theorem6Disproof`.

### Supporting `PaperLib` Modules

* `PaperLib/Analysis/Sobolev/Hardy/WeightedLebesgue.lean`: One-dimensional weighted
  Hardy–Sobolev inequality on `(a, b)` (Opic–Kufner 1990).
* `PaperLib/Analysis/PDE/GellerstedtPohozaev.lean`: Generalized Gellerstedt operator, flux,
  Euler field, nonhomogeneous dilation/flow, `D`-star-shaped/starlike lemmas, and Jordan Pohožaev
  identity.
* `PaperLib/Analysis/Green/FluxDivergence.lean`: Planar Green divergence theorem for
  piecewise absolutely continuous Jordan loops.

## Source & Attribution

* **Title**: *Nonexistence results for a degenerate Goursat type Problem*
* **Authors / Creators**: Carlos Alberto Reyes Peña, Olimpio Hiroshi Miyagaki, Rodrigo da Silva
  Rodrigues (in `.tex` frontmatter: Olimpio Hiroshi Miyagaki, Carlos Alberto Reyes Peña, Rodrigo da
  Silva Rodrigues)
* **Copyright**: Original paper copyright © 2024 the author(s)
* **Source Version & URL**: [https://arxiv.org/abs/2411.03970](https://arxiv.org/abs/2411.03970)
  (`arXiv:2411.03970v1`, `2024-11-06`)
* **License**: Creative Commons Attribution 4.0 International (CC BY 4.0) —
  [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/)
  (legal code:
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Warranty Disclaimer**: This adapted formalization and the underlying work are provided as-is
  without warranties of any kind (see CC BY 4.0 Section 5,
  [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Adaptation & Non-Endorsement**: Adapted (AI-generated Lean 4 formalization and documentation)
  from the `arXiv:2411.03970v1` LaTeX preprint; mathematical definitions, statements, and proofs were
  translated and formalized in Lean 4, including explicit Lean counterexamples and clarified
  hypotheses documented in [Formalization Notes](#formalization-notes). No endorsement by the
  original authors is implied.

## Formalization Notes

All references below cite compiled theorem/equation numbers and source lines in
`Nonexistence_results_for_a_degenerate_Goursat_type_Problem..tex` (`arXiv:2411.03970v1`,
posted `2024-11-06`). Below we record the formalization choices, clarifying hypotheses, and explicit
counterexamples (proved under standard Lean axioms) for minor discrepancies in the source text.

1. **Proposition 1 (Introduction, `L199–205`) and Proposition 2 (Section 2, `L381–406`) —
   `D`-star-shaped domain scope (`L251`), non-degeneracy `0 < m₁ + m₂`, and `1 ≤ p` convention.**
   * *Source note*: Section 2 (`L251`) states the Sobolev–Gagliardo–Nirenberg critical-exponent
     phenomenon *"over $D$-star-shaped domains"*, where `D = -(m₁ + 2) x ∂ₓ - (m₂ + 2) y ∂ᵧ`.
     - On any nonempty regular-open (`interior (closure Ω) = Ω`) `D`-star-shaped domain `Ω` —
       including any `D`-star-shaped Jordan domain `filledHull C \ C`, and in particular all four
       Tricomi domains `Ω₁, Ω₂, Ω₃, Ω₄` where `(0 : ℂ) ∈ ∂Ω` and `(0 : ℂ) ∉ Ω` — the forward
       flow `nonhomogeneousFlow (m₁ + 2) (m₂ + 2) t` preserves `Ω` for all `t ≥ 0`
       (`Papers.arxiv_2411_03970.nonhomogeneousFlow_mem_of_isDStarShaped`), so rescaled test
       functions `u_λ` remain compactly supported in `Ω` for every `λ ∈ (0, 1]` without requiring
       `0 ∈ Ω`.
     - When `m₁ = m₂ = 0`, the denominator `m₁ + m₂ + m₁ m₂` vanishes (`2*(0, 0)` is undefined),
       whereas the `L⁴` and `L²` Sobolev inequalities hold on `B(0, 1)` (proved in
       `Papers.arxiv_2411_03970.proposition1_zero_exponents_degenerate`), so `0 < m₁ + m₂` is
       assumed explicitly.
     - Under the standard functional-analysis convention that the `L^p(Ω)` norm presupposes `1 ≤ p`
       (while the scaling bound `p ≤ criticalExponent m₁ m₂` holds for all `0 < p`), the bound
       gives `1 ≤ p ≤ 2*(m₁, m₂)`.
   * *Formalization*: `Papers.arxiv_2411_03970.proposition1_repaired` assumes `0 < m₁ + m₂`,
     `0 < p`, `IsOpen Ω`, `Ω.Nonempty`, `interior (closure Ω) = Ω`, and
     `IsDStarShaped (m₁ + 2 : ℝ) (m₂ + 2 : ℝ) Ω`, proving `p ≤ criticalExponent m₁ m₂`.
     `Papers.arxiv_2411_03970.proposition1` states the `1 ≤ p` version concluding
     `1 ≤ p ∧ p ≤ criticalExponent m₁ m₂`, `Papers.arxiv_2411_03970.proposition1_jordan`
     specializes to any `D`-star-shaped Jordan domain `filledHull C \ C`,
     `Papers.arxiv_2411_03970.proposition1_of_zero_mem` covers open neighborhoods of `0` without
     `D`-star-shapedness, and `Papers.arxiv_2411_03970.nonvacuity_proposition1` provides a joint
     non-vacuity witness.

2. **Boundary arc typos in eq. (17), eq. (22), Theorem 7, and Theorem 8 (`L518`,
   `L560`, `L1021`, `L1070`, `L1086`).**
   * *Source note*: Problem (17) (`L518`) and Theorem 7 (`L1021`) write
     `u = 0 on AC ∪ σ₂ ⊆ ∂Ω₂` (referencing the `Ω₁` curve `AC` rather than `AC'`), while
     eq. (22) (`L560`) and Theorem 8 (`L1070`) write `u = 0 on AC ∪ σ₃` (rather than `AC''`).
     In addition, Step 2 of Theorem 8 (`L1086`) writes `∫_{BC''} ω_3` for `∫_{BC''} ω_2`.
   * *Formalization*: `theorem2` (Theorem 4) and `theorem5` (Theorem 7) impose Dirichlet vanishing
     on `σ₂ ∪ AC'` (parameter range `Icc 0 1` and `Icc 2 3` on `TricomiDomain2.boundaryLoop`), and
     `theorem3` (Theorem 5) and `theorem6` (Theorem 8) impose vanishing on `σ₃ ∪ AC''` (`Icc 0 1`
     and `Icc 1 2` on `TricomiDomain3.boundaryLoop`), using `pohozaevIntegrand2`.

3. **Characteristic domain sign, negative-base fractional powers, and exterior normal expressions
   (`L451`, `L488–504`, eq. (48) `L939`, eq. (50) `L948–950`, eq. (51) `L971`, eq. (52)
   `L976–977`).**
   * *Source note*:
     - On `{x ≤ 0, y ≤ 0}` (`L451`), `(-y)^{m₁/2} |y'(x)| = x^{m₂/2}` omits the negative sign on
       `x` (for `4 ∣ m₂`, `m₂/2` is even so `x^{m₂/2} = (-x)^{m₂/2}` holds algebraically, but
       eq. (15) at `L499` and eq. (16) at `L503` raise nonpositive bases
       `((m₂ + 2) / (m₁ + 2)) (-y)^{(m₁ + 2)/2} + (2 x₀)^{(m₂ + 2)/2} ≤ 0` (since `2 x₀ < 0`)
       and `-(m₂ + 2) / (m₁ + 2) · (-y)^{(m₁ + 2)/2} ≤ 0` to the real power `-m₂ / (m₂ + 2)`).
     - Similarly, the `BC` parametrization in eq. (48) (`L939`) and derived integrands in
       eq. (50) (`L948–950`) and eq. (52) (`L976–977`) raise the negative real quantity
       `-((m₂+2)/(m₁+2)) (-t)^{(m₁+2)/2}` to fractional powers `2/(m₂+2)` and `m₂/(m₂+2)`, and
       eq. (51) (`L971`) has a spurious minus sign inside its second term.
   * *Formalization*: `Defs.lean`, `HardyBounds.lean`, and `Nonexistence.lean` use strictly
     positive-base real powers for vertices (`vertexC1X`, `vertexC1Y`, `vertexC3X`), characteristic
     equations with integer exponents `m₂ / 2 + 1` in `arcAC1`/`arcBC1`, polynomial parametrizations
     `paramBC1` and `paramBC3` (`(1 - t)^{m₁+2}` and `(1 - t)^{m₂+2}`), and `paramBC2` (`t^{m₁+2}`
     and `t^{m₂+2}`) avoiding fractional roots of negative reals, and positively oriented Jordan Green
     divergence on `D.boundaryLoop`.

4. **Exponent parity and `0 < α` hypotheses in Theorems 1–3 and 6–8 (`L210`, `L231`,
   `L602`, `L838–846`, `L1016–1024`, `L1065–1073`).**
   * *Source note*:
     - Introduction Theorems 1 and 2 (`L210`, `L231`), Theorem 3 (`L602`), and Theorem 6 (`L838`)
       assume `m₁` odd and `m₂ / 2` even (`4 ∣ m₂`), whereas the `Ω₁` Pohožaev identity (`theorem1`)
       and nonexistence proof (`theorem4`) only require `Odd m₁` and `Even m₂` (while `4 ∣ m₂` is
       required for `paramAC1_mem_arcAC1`, captured in `theoremA` for Theorem 1 and `theoremB` for
       Theorem 2).
     - Theorems 2, 6, 7, and 8 (`L238`, `L846`, `L1024`, `L1073`) assume `α > 2*(m₁, m₂) - 1`,
       omitting `0 < α`. Since `criticalExponent m₁ m₂ > 0` for `0 < m₁ + m₂` (`Defs.lean:106`),
       `-1 < criticalPower m₁ m₂` always holds; when `m₁, m₂ ≥ 2` satisfy `m₁ m₂ > m₁ + m₂ + 8`
       (for instance `m₁ = 3, m₂ = 6`, giving `criticalPower 3 6 = -1 / 27`), we have
       `criticalPower m₁ m₂ < 0`, so `α > criticalPower m₁ m₂` alone permits
       `-1 < criticalPower m₁ m₂ < α ≤ 0`, where `|u|^{α + 1} / (α + 1)` is well-defined while
       `r ↦ r |r|^{α - 1}` fails to be continuous (and `r ↦ |r|^{α + 1} / (α + 1)` fails to be
       `C¹`) at `r = 0`.
   * *Formalization*: `theorem4` (Theorem 6), `theoremB` (Theorem 2), `theorem5` (Theorem 7), and
     `theorem6` (Theorem 8) state `(hα_pos : 0 < α)` explicitly, while `theoremB` keeps `4 ∣ m₂`
     matching Theorem 2 (`L231`) and `theorem4`/`theorem5` use `Even m₂`.

5. **Theorem 8 (Section 4, on `Ω₄`) Steps 4–5 boundary integral sign reversal on `BC''`
   (`L1095–1102`).**
   * *Source note*: In Theorem 8 on `Ω₄` (`x ≥ 0, y ≤ 0`; formalized in `theorem6` and
     `theorem6_step4_disproof`, distinct from Theorem 6 on `Ω₁`), Steps 4–5 (`L1095–1102`) assert
     that `I = ∫_{BC''} (ω₁ + ω₂)` equals the same positive expression as in Theorem 7 and hence is
     nonnegative. However, along the positively oriented boundary `∂Ω₄ = σ₃ ∪ AC'' ∪ BC''`, the
     arc `BC''` runs from `C'' = (x_{c''}, y_{c''})` to `B'' = (0, 0)` with `x > 0` decreasing and
     `y < 0` increasing, so its exterior unit normal has both components positive and reverses the
     sign of `∫_{BC''} (ω₁ + ω₂)`. Thus the right-hand side of eq. (43) is in fact nonpositive
     whenever nonzero.
   * *Formalized counterexample and repair*: `Papers.arxiv_2411_03970.theorem6_step4_disproof`
     exhibits for `m₁ = 1, m₂ = 2, y₀ = -1` the smooth function
     `u(x, y) = x ((-y)³ - (2√2 - (3/4) x²)²)` satisfying all standing and local hypotheses of
     Theorem 8 Steps 3–5 (`ContDiff ℝ 2 u`, `criticalPower 1 2 < 2`, `IsDStarShaped 3 4 D.domain`,
     `u = 0` on `σ₃ ∪ AC''`), with
     `∫_{BC''} (ω₁ + ω₂) = -(4 B² / (3 A)) · (64 A² · 36 / 17) < 0` where
     `A = vertexC3X 1 2 (-1)` and `B = vertexC3Y 1 (-1)`.
     `Papers.arxiv_2411_03970.theorem6` rescues Theorem 8 completely and proves `u = 0` on `Ω₄` for
     every `Odd m₁`, `y₀ < 0`, and `0 < α` using the valid `W`-flux multiplier
     `W(x, y) = y u_y - (1 / 2) u` (whose Green divergence is nonpositive on `Ω₄` and whose boundary
     flux vanishes on `σ₃ ∪ AC''` and is nonnegative on `BC''`), without requiring `Even m₂` or
     `criticalPower m₁ m₂ < α`.

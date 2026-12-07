# A Decentralized Market Mechanism for Energy Communities under Operating Envelopes

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of `arXiv:2402.17201v3` (*A Decentralized Market Mechanism for Energy
Communities under Operating Envelopes*, Ahmed S. Alahmed, Guido Cavraro, Andrey Bernstein, and
Lang Tong, 2024), verified completely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`s and zero external megatheorems.

## Formalization Notes

The notes below record four minor statement discrepancies identified while formalizing
`arXiv:2402.17201v3` (*A Decentralized Market Mechanism for Energy Communities under Operating
Envelopes*, Ahmed S. Alahmed, Guido Cavraro, Andrey Bernstein, and Lang Tong, 2024) in Lean 4,
together with the corresponding statement refinements and machine-checked counterexamples in
`Papers/arxiv_2402_17201/ExamplesAndErrata.lean`. Every counterexample is instantiated on genuine
strongly concave, differentiable quadratic device utilities (`\eqref{eq:UtilityForm}`) satisfying
all standing community and operating-envelope assumptions of `ECmodel.tex`.

---

### Note 1 — Domain of the Dynamic Prices in Proposition 1 (`MktMech.tex:65-69`)

- **Compiled source (`arXiv:2402.17201v3`, `MktMech.tex:65-69`, `appendixB_v2/PriceOrderLem.tex:1-8`)**:
  Proposition 1 writes
  $$\chi^+(r_{\mathcal{N}}) \ge \pi^+ \ge \chi^z(r_{\mathcal{N}}) \ge \pi^- \ge \chi^-(r_{\mathcal{N}}) \ge 0$$
  at a single common argument $r_{\mathcal{N}}$, where `MktMech.tex:54-56` defines $\chi^+(r_{\mathcal{N}})$,
  $\chi^z(r_{\mathcal{N}})$, and $\chi^-(r_{\mathcal{N}})$ via
  $$\sum_{i\in\mathcal{N}} \mathbf{1}^\top [\mathbf{f}_i(\mathbf{1}\mu_1)]_{\underline{\mathbf{d}}_i}^{\overline{\mathbf{d}}_i} = r_{\mathcal{N}} + \overline{z}_{\mathcal{N}}, \qquad \sum_{i\in\mathcal{N}} \mathbf{1}^\top [\mathbf{f}_i(\mathbf{1}\mu_2)]_{\underline{\mathbf{d}}_i}^{\overline{\mathbf{d}}_i} = r_{\mathcal{N}}, \qquad \sum_{i\in\mathcal{N}} \mathbf{1}^\top [\mathbf{f}_i(\mathbf{1}\mu_3)]_{\underline{\mathbf{d}}_i}^{\overline{\mathbf{d}}_i} = r_{\mathcal{N}} + \underline{z}_{\mathcal{N}}.$$
- **Observation**: Because aggregate clamped demand $\mu \mapsto D_{\mathcal{N}}(\mu)$ is antitone,
  $\mu_1 \ge \pi^+ \ge \mu_2$ implies $D_{\mathcal{N}}(\mu_1) \le D_{\mathcal{N}}(\mu_2)$, whereas
  $r_{\mathcal{N}} + \overline{z}_{\mathcal{N}} > r_{\mathcal{N}}$ whenever $\overline{z}_{\mathcal{N}} > 0$.
  In the mechanism `\eqref{eq:PricingMechanism}`, $\chi^+$, $\chi^z$, and $\chi^-$ are evaluated only
  on their active renewable-generation regimes $r_{\mathcal{N}} \le \sigma_1$,
  $r_{\mathcal{N}} \in [\sigma_2, \sigma_3]$, and $r_{\mathcal{N}} \ge \sigma_4$, respectively.
- **Formalization & counterexample**:
  - `EnergyCommunity.priceOrder_by_regime` (`PricingPolicy.lean`) proves the exact regime-restricted
    bounds ($\chi^+(r_{\mathcal{N}}) \ge \pi^+$ for $r_{\mathcal{N}} \le \sigma_1$,
    $\chi^z(r_{\mathcal{N}}) \in [\pi^-, \pi^+]$ for $r_{\mathcal{N}} \in [\sigma_2, \sigma_3]$, and
    $\chi^-(r_{\mathcal{N}}) \in [0, \pi^-]$ for $r_{\mathcal{N}} \ge \sigma_4$) together with global
    antitonicity of each branch, and `EnergyCommunity.priceOrder_clamped` proves the global ordering
    across all $r_1, r_2, r_3 \in \mathbb{R}$ for the clamped solver definitions.
  - `erratum1_priceOrder_counterexample` (`ExamplesAndErrata.lean`) verifies on
    `sampleQuadraticCommunity` at the realizable aggregate generation $r_{\mathcal{N}} = 12$
    ($r = (6, 6)$) that no triple $(\mu_1, \mu_2, \mu_3)$ can simultaneously solve the three
    aggregate balance equations while obeying $\mu_1 \ge \pi^+ \ge \mu_2 \ge \pi^- \ge \mu_3 \ge 0$.

---

### Note 2 — Boundary & Plateau Conditions in Corollary 1 (`VoC.tex:8-16`)

- **Compiled source (`arXiv:2402.17201v3`, `VoC.tex:8-16`, `appendixB_v2/VoCPve.tex:1`)**:
  Under $\pi^- < \pi^+$, $\sum_{i\in\mathcal{N}} \overline{z}_i < \overline{z}_{\mathcal{N}}$, and
  $\sum_{i\in\mathcal{N}} \underline{z}_i > \underline{z}_{\mathcal{N}}$, Corollary 1 states that
  $\mathrm{VoC}_i^{\chi^*,\mathrm{NEM}} = 0$ if and only if one of three cases holds:
  (i) $r_{\mathcal{N}} \in [\sigma_1, \sigma_2]$ and $r_i \le \Delta_2^i$,
  (ii) $r_{\mathcal{N}} \in [\sigma_3, \sigma_4]$ and $r_i \ge \Delta_3^i$, or
  (iii) $r_{\mathcal{N}} \in [\sigma_2, \sigma_3]$ and $\mathbf{1}^\top \mathbf{d}_i^{\psi^*}(\mathbf{1}\pi^*) = r_i$.
- **Observation**:
  1. In case (i), when $r_i < \Delta_1^i$ (as depicted in `VoC.tex:20-26`, Fig. 4 `\label{fig:CorolDepiction}`),
     the standalone benchmark prosumer's individual import limit $\overline{z}_i$ binds
     ($\mu^{\mathrm{NEM}}(r_i) = \mu^+(r_i) > \pi^+$), whereas at $\pi^*(r_{\mathcal{N}}) = \pi^+$
     the community member faces zero non-volumetric charge and unconstrained individual import,
     yielding strictly larger surplus ($\mathrm{VoC}_i(r) > 0$). Symmetrically, in case (ii), when
     $r_i > \Delta_4^i$, the standalone benchmark export limit $\underline{z}_i$ binds strictly
     ($\mu^{\mathrm{NEM}}(r_i) = \mu^-(r_i) < \pi^-$) and $\mathrm{VoC}_i(r) > 0$. Thus cases (i)
     and (ii) require $r_i \in [\Delta_1^i, \Delta_2^i]$ and $r_i \in [\Delta_3^i, \Delta_4^i]$,
     matching Fig. 4.
  2. Even under $\pi^- < \pi^+$, if every device box $[\underline{d}_{ik}, \overline{d}_{ik}]$
     saturates at the upper bound on $[\pi^-, \pi^+]$ ($L_{ik}(\overline{d}_{ik}) \ge \pi^+$),
     aggregate community demand is flat on $[\pi^-, \pi^+]$ and $\sigma_2 = \sigma_3$. At the tied
     boundary $r_{\mathcal{N}} = \sigma_2 = \sigma_3 \in [\sigma_1, \sigma_2]$, the community price
     evaluates to $\pi^*(\sigma_3) = \chi^z(\sigma_3) = \pi^- < \pi^+$, so a member with
     $r_i \in [\Delta_1^i, \Delta_2^i)$ achieves strictly positive $\mathrm{VoC}_i(r) > 0$. Under
     strict antitonicity of aggregate community demand on $[\pi^-, \pi^+]$ ($\sigma_2 < \sigma_3$),
     $\pi^*(r_{\mathcal{N}}) = \pi^+$ iff $r_{\mathcal{N}} \in [\sigma_1, \sigma_2]$ and
     $\pi^*(r_{\mathcal{N}}) = \pi^-$ iff $r_{\mathcal{N}} \in [\sigma_3, \sigma_4]$.
- **Formalization & counterexample**:
  - `EnergyCommunity.memberVoC_eq_zero_iff` and `EnergyCommunity.memberVoC_pos_iff`
    (`ValueOfCommunity.lean`) prove the unconditional equivalence across all regimes and plateaus in
    terms of `P.optPrice (rTotal r)`, and `EnergyCommunity.memberVoC_eq_zero_iff_of_strictAntiOn`
    and `EnergyCommunity.memberVoC_pos_iff_of_strictAntiOn` prove the exact threshold-interval
    characterization ($r_{\mathcal{N}} \in [\sigma_1, \sigma_2]$, $[\sigma_3, \sigma_4]$,
    $[\sigma_2, \sigma_3]$) under `StrictAntiOn P.aggDemand (Set.Icc P.sellRate P.buyRate)`.
  - `erratum2_positiveVoC_boundary_counterexamples` (`ExamplesAndErrata.lean`) proves three concrete
    counterexamples under all standing hypotheses of Corollary 1 ($\pi^- < \pi^+$,
    $\sum_j \overline{z}_j < \overline{z}_{\mathcal{N}}$,
    $\underline{z}_{\mathcal{N}} < \sum_j \underline{z}_j$, `CommunityRealizable`): (1)
    $r_{\mathcal{N}} \in [\sigma_1, \sigma_2]$ and $r_0 \le \Delta_2^0$ (with $r_0 < \Delta_1^0$)
    yet $\mathrm{VoC}_0(r) > 0$; (2) $r_{\mathcal{N}} \in [\sigma_3, \sigma_4]$ and
    $r_0 \ge \Delta_3^0$ (with $r_0 > \Delta_4^0$) on `sampleQuadraticCommunity` yet
    $\mathrm{VoC}_0(r) > 0$; and (3) a saturated-demand plateau $\sigma_2 = \sigma_3$ with
    $r_{\mathcal{N}} \in [\sigma_1, \sigma_2]$ and $r_1 \in [\Delta_1^1, \Delta_2^1]$ yet
    $\mathrm{VoC}_1(r) > 0$.

---

### Note 3 — Comparative Statics in Proposition 2 (`VoC.tex:30-61`, `appendixB_v2/CompStatics.tex:4-20`)

- **Compiled source (`arXiv:2402.17201v3`, `VoC.tex:31-61`, `appendixB_v2/CompStatics.tex:4-20`)**:
  1. `VoC.tex:35` states in prose that $\mathrm{VoC}_i^{\chi^*,\mathrm{NEM}}$ monotonically increases
     with $\pi^-$ when $r_{\mathcal{N}} \in (\sigma_3, \sigma_4)$ and $r_i \le \Delta_4^i$, whereas
     Table I (`\label{tab:PropDepiction}`, `VoC.tex:50-54`, column 4, blue symbols) shows `↓` for
     $r_i \le \Delta_3^i$, `0` for $r_i \in (\Delta_3^i, \Delta_4^i)$, and `↑` for $r_i \ge \Delta_4^i$
     (i.e. $r_i \ge \Delta_4^i$ rather than $r_i \le \Delta_4^i$, matching `CompStatics.tex:69-78`).
  2. `VoC.tex:31` states that individual $\mathrm{VoC}_i^{\chi^*,\mathrm{NEM}}$ monotonically
     increases with $\overline{z}_{\mathcal{N}}$ and monotonically decreases with
     $\underline{z}_{\mathcal{N}}$, computing in `CompStatics.tex:6-20` only the direct weight terms
     $(\chi^+(r_{\mathcal{N}}) - \pi^+)/N$ and $(\pi^- - \chi^-(r_{\mathcal{N}}))/N$ while omitting
     the envelope price-derivative terms
     $\frac{\partial \chi^+(r_{\mathcal{N}})}{\partial \overline{z}_{\mathcal{N}}} (\overline{a}_i - z_i^*(r))$
     and $\frac{\partial \chi^-(r_{\mathcal{N}})}{\partial \underline{z}_{\mathcal{N}}} (\underline{a}_i - z_i^*(r))$.
     Summing over $i \in \mathcal{N}$ cancels $\sum_i (\overline{a}_i - z_i^*(r)) = 0$ and
     $\sum_i (\underline{a}_i - z_i^*(r)) = 0$, so aggregate community VoC is unconditionally
     increasing in $\overline{z}_{\mathcal{N}}$ and decreasing in $\underline{z}_{\mathcal{N}}$,
     whereas individual $\mathrm{VoC}_i$ increases in $\overline{z}_{\mathcal{N}}$ when
     $z_i^*(r) \ge \overline{a}_i$ (and decreases in $\underline{z}_{\mathcal{N}}$ when
     $z_i^*(r) \le \underline{a}_i$) and can reverse on asymmetric OEs when those inequalities fail.
- **Formalization & counterexample**:
  - `EnergyCommunity.communityVoC_mono_aggZHi`, `expectedCommunityVoC_mono_aggZHi`,
    `communityVoC_anti_aggZLo`, and `expectedCommunityVoC_anti_aggZLo` (`OEMonotonicity.lean`) prove
    unconditional aggregate VoC monotonicity in $\overline{z}_{\mathcal{N}}$ and
    $\underline{z}_{\mathcal{N}}$; `memberVoC_withAggZHi_eq_of_gt_sigma1` and
    `memberVoC_withAggZLo_eq_of_lt_sigma4` prove unconditional exact `=` invariance across all 40
    non-binding `0` OE entries of Table I; `memberVoC_mono_aggZHi_of_le` and
    `memberVoC_anti_aggZLo_of_le` prove individual monotonicity under $\overline{a}_i \le z_i^*(r)$
    and $z_i^*(r) \le \underline{a}_i$; and `prop2_table1_withBuyRate` (`BuyRateComparativeStatics.lean`)
    and `prop2_table1_withSellRate` (`SellRateComparativeStatics.lean`) prove all 50 $(\pi^+, \pi^-)$
    entries across the `5 × 5 = 25` regime cells of Table I.
  - `erratum3_compStatics_counterexamples` (`ExamplesAndErrata.lean`) proves all three concrete
    reversals: (1) strict decrease of $\mathrm{VoC}_0(r)$ with $\pi^-$ on `sampleQuadraticCommunity`
    when $r_{\mathcal{N}} \in (\sigma_3, \sigma_4)$ and $r_0 < \Delta_3^0 < \Delta_4^0$; (2) strict
    decrease of individual $\mathrm{VoC}_0(r)$ when $\overline{z}_{\mathcal{N}}$ increases from $19$
    to $23$ on an asymmetric-OE community; and (3) strict decrease of individual $\mathrm{VoC}_0(r)$
    when $\underline{z}_{\mathcal{N}}$ decreases from $-19$ to $-23$ on an asymmetric-OE community.

---

### Note 4 — Closed Device Consumption Box in Lemma 3 (`appendixB_v2/WelfareLem_v2.tex:4`)

- **Compiled source (`arXiv:2402.17201v3`, `appendixB_v2/WelfareLem_v2.tex:4,16`)**:
  Display equation (4) writes strict box inequalities $0 < d_i < \overline{d}_i$ in the centralized
  welfare maximization problem, while line 16 defines the optimizer on the closed interval via
  $d_i^x := [f_i(x)]_0^{\overline{d}_i}$ (matching the closed box
  $\mathcal{D}_i = [\underline{\mathbf{d}}_i, \overline{\mathbf{d}}_i]$ in `ECmodel.tex:22`,
  `\eqref{eq:DeviceConstraints}`).
- **Observation**: When marginal utility at the lower endpoint satisfies $L_{ik}(\underline{d}_{ik}) \le \pi^*(r_{\mathcal{N}})$
  (or at the upper endpoint $L_{ik}(\overline{d}_{ik}) \ge \pi^*(r_{\mathcal{N}})$), the unique
  closed-box maximizer $d_{ik}^*(r) = [f_{ik}(\pi^*(r_{\mathcal{N}}))]_{\underline{d}_{ik}}^{\overline{d}_{ik}}$
  lies on the boundary of $[\underline{d}_{ik}, \overline{d}_{ik}]$, so every open-box feasible
  schedule achieves strictly smaller centralized welfare.
- **Formalization & counterexample**:
  - `EnergyCommunity.isMaxOn_centralizedWelfare`, `eq_optMemberCons_of_isMaxOn_centralizedWelfare`,
    `optCentralizedWelfare_pieces`, `optCentralizedWelfare_monotone`, and
    `integral_centralizedWelfare_le_integral_optCentralizedWelfare`
    (`CostCausationAndEquilibrium.lean`) formalize Lemma 3 on the closed multi-device box
    $\mathcal{D}_i = [\underline{\mathbf{d}}_i, \overline{\mathbf{d}}_i]$ of `ECmodel.tex:22`.
  - `erratum4_strictBox_counterexample` (`ExamplesAndErrata.lean`) exhibits a non-degenerate
    quadratic community with strictly positive operating envelopes ($0 < \overline{z}_i$,
    $0 < \overline{z}_{\mathcal{N}}$), strictly positive renewable generation ($0 < r_i$), and
    non-empty open device boxes ($\underline{d}_{ik} < \overline{d}_{ik}$) where every open-box
    aggregate-OE-feasible schedule has `centralizedWelfare` strictly below `optCentralizedWelfare`.

## Source & Attribution

- **Title**: *A Decentralized Market Mechanism for Energy Communities under Operating Envelopes*
- **Author(s)**: Ahmed S. Alahmed, Guido Cavraro, Andrey Bernstein, Lang Tong
- **Copyright**: Copyright © 2024 Ahmed S. Alahmed, Guido Cavraro, Andrey Bernstein, Lang Tong (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2402.17201 (`arXiv:2402.17201v3`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Highlights

Every formalizable definition, pricing axiom, policy construction, proposition, lemma, theorem,
corollary, and comparative-statics table entry of `arXiv:2402.17201v3` is formalized inside
`namespace Papers.arxiv_2402_17201` and exported via `Papers/arxiv_2402_17201.lean` under
standard Lean axioms:

- **Canonical carriers**: finite member and device index types `(ι κ : Type*) [Fintype ι] [Fintype κ]`,
  multi-device consumption bundles `EuclideanSpace ℝ κ`, Mathlib `StrongConcaveOn` and `HasDerivAt`
  for differentiable strongly concave device utilities, `Set.projIcc` clamping, and Bochner
  expectations `∫ ω, ... ∂ℙ` over arbitrary finite measure spaces `(Ω, ℙ)` (`[IsFiniteMeasure ℙ]`).
- **Two-part OEs-aware mechanism & Stackelberg equilibrium**: four-threshold volumetric price
  `optPrice`, proportional OE-allocation weights `aBar`/`aUnder`, two-threshold non-volumetric
  reward `nonVolReward`, operator revenue adequacy (`paymentDifference_eq`,
  `paymentDifference_nonneg`), follower optimality (Lemma 1), cost-causation conformity across all
  25 community/benchmark regime pairs for general `K`-device bundles and closed boxes
  `[d̲_i, d̄_i]` (Lemma 2), pointwise and expected centralized welfare optimality (Lemma 3),
  standalone NEM X benchmark optimality (Lemma 4), and bi-level Stackelberg equilibrium (Theorem 1).
- **Value of Community & comparative statics**: necessary and sufficient conditions for strictly
  positive VoC both on general plateaus and under strict aggregate demand antitonicity
  (Corollary 1), surplus dominance over member-level D-NEM and standalone NEM X (Appendix A &
  Theorem 2), aggregate and individual OE comparative statics, and all `5 × 5 = 25` `(r_𝒩, r_i)`
  regime cells (100 parameter entries across $\pi^+$, $\pi^-$, $\overline{z}_{\mathcal{N}}$, and
  $\underline{z}_{\mathcal{N}}$, including exact `=` invariance on the `0` cells) of Table I
  (Proposition 2).
- **Intended-domain witnesses & statement notes**: concrete two-member, two-device quadratic utility
  communities (`sampleQuadraticCommunity`) inhabiting all five operating regimes with strictly
  positive VoC (`sampleQuadraticCommunity_nonvacuity_all_regimes`), together with four
  machine-checked counterexamples for the statement discrepancies documented in `## Formalization Notes`.

## Module Architecture

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2402_17201.lean` | Top-level umbrella re-exporting all submodules |
| `Papers/arxiv_2402_17201/UtilityCalculus.lean` | Strong concavity calculus and clamped inverse marginal utility `clampedInv` |
| `Papers/arxiv_2402_17201/Model.lean` | `EnergyCommunity`, NEM X tariff, `PricingPolicy`, Axioms 1–4, Definition 1, and Stackelberg equilibrium |
| `Papers/arxiv_2402_17201/CommunityDemand.lean` | Optimal device bundle `memberDemand`, aggregate demand `aggDemand`, and Lipschitz continuity |
| `Papers/arxiv_2402_17201/PricingPolicy.lean` | Thresholds `sigma1`–`sigma4`, dynamic prices `optPrice`, Proposition 1, `nonVolReward`, and revenue adequacy |
| `Papers/arxiv_2402_17201/MemberAndBenchmark.lean` | Lemma 1 (`isMaxOn_optMemberCons`, `optAggNetCons_eq`) and Appendix B / Lemma 4 (`isMaxOn_benchOptCons`, `benchOptSurplus_pieces`) |
| `Papers/arxiv_2402_17201/MemberLevelOEs.lean` | Appendix A member-level D-NEM policy `dnemPolicy`, optimal surplus `dnemOptSurplus`, and Theorem 2 (`surplusOrder_chain`) |
| `Papers/arxiv_2402_17201/CostCausationAndEquilibrium.lean` | Lemma 2 (`oesAwarePolicy_conformsCostCausation`), Appendix C / Lemma 3 (`isMaxOn_centralizedWelfare`, `integral_centralizedWelfare_le_integral_optCentralizedWelfare`), and Theorem 1 (`oesAware_isStackelbergEquilibrium`) |
| `Papers/arxiv_2402_17201/ValueOfCommunity.lean` | Value of Community `memberVoC`/`communityVoC` and Corollary 1 (`memberVoC_pos_iff`, `memberVoC_pos_iff_of_strictAntiOn`) |
| `Papers/arxiv_2402_17201/OEMonotonicity.lean` | Proposition 2 & Table I invariance (`=`) and monotonicity (`≤`) in $\overline{z}_{\mathcal{N}}$ and $\underline{z}_{\mathcal{N}}$ |
| `Papers/arxiv_2402_17201/BuyRateComparativeStatics.lean` | Proposition 2 & Table I comparative statics across all 25 $\pi^+$ cells (`prop2_table1_withBuyRate`) |
| `Papers/arxiv_2402_17201/SellRateComparativeStatics.lean` | Proposition 2 & Table I comparative statics across all 25 $\pi^-$ cells (`prop2_table1_withSellRate`) |
| `Papers/arxiv_2402_17201/ExamplesAndErrata.lean` | Quadratic utility model, 5-regime non-vacuity witnesses, and counterexamples for Notes 1–4 in `## Formalization Notes` |

## Source-to-Lean Fidelity Inventory

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Community DER, OEs & NEM X model (`ECmodel.tex:19-116`, `\eqref{eq:PaymentNEM}`) | `EnergyCommunity`, `totalCons`, `memberBox`, `netCons`, `aggNetCons`, `memberUtility`, `nemPrice`, `nemPayment`, `PricingPolicy`, `EnergyCommunity.memberSurplus`, `EnergyCommunity.benchmarkSurplus` | Finite member/device types `[Fintype ι] [Fintype κ]` with $0 \le \pi^- \le \pi^+$, $0 \le \underline{d}_{ik} \le \overline{d}_{ik}$, $\underline{z}_i \le 0 \le \overline{z}_i$, $\sum_i \overline{z}_i \le \overline{z}_{\mathcal{N}}$, $\underline{z}_{\mathcal{N}} \le \sum_i \underline{z}_i$, and differentiable $m_{ik}$-strongly concave nondecreasing utilities | Exact consumption box $\mathcal{D}_i$, net consumption $z_i = \mathbf{1}^\top \mathbf{d}_i - r_i$, piecewise-linear NEM X payment, and general two-part community surplus | `EuclideanSpace ℝ κ`, `StrongConcaveOn`, `HasDerivAt`, `MonotoneOn` | Canonical `EuclideanSpace ℝ κ` carrier; `@[ext]` on `EnergyCommunity` and `PricingPolicy`; instantiated on `sampleQuadraticCommunity` | `FAITHFUL` |
| Axiom 1 (`ECmodel.tex:121-123`) | `HasUniformVolumetricCharge`, `hasUniformVolumetricCharge_iff` | Polymorphic `{ι : Type*} (χ : PricingPolicy ι) (r : ι → ℝ)` with zero extra typeclasses; bare `#check (HasUniformVolumetricCharge)` infers cleanly | $\forall i\,j,\, \forall z_1\,z_2,\, z_1 = z_2 \to \tilde{P}_i^\chi(\mathbf{r}; z_1) = \tilde{P}_j^\chi(\mathbf{r}; z_2)$ (identical nonlinear volumetric charge across all members) | `PricingPolicy.volumetric` | Stated on general nonlinear volumetric charge functions; verified on `oesAwarePolicy` | `FAITHFUL` |
| Axiom 2 (`ECmodel.tex:126-128`) | `IsMonotoneCostCausing`, `isMonotoneCostCausing_iff` | Polymorphic `{ι : Type*} (χ : PricingPolicy ι) (r : ι → ℝ)` with zero extra typeclasses | $\forall i,\, \mathrm{Monotone}(\tilde{P}_i^\chi(\mathbf{r}; \cdot)) \wedge \tilde{P}_i^\chi(\mathbf{r}; 0) = 0$, charging importers ($z_i \ge 0$) and rewarding exporters ($z_i \le 0$) | `PricingPolicy.volumetric`, `Monotone` | Zero linear narrowing of $\tilde{P}_i^\chi$; verified on `oesAwarePolicy` | `FAITHFUL` |
| Axiom 3 (`ECmodel.tex:133-135`) | `EnergyCommunity.IsIndividuallyRational` | `[Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ) (χ : PricingPolicy ι) (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ)` | $\forall i,\, \mathbf{d}_i \in \mathcal{D}_i \wedge (\forall \mathbf{d}_b,\, \mathrm{IsBenchmarkFeasible}\,i\,r_i\,\mathbf{d}_b \to S_i^{\mathrm{NEM}}(\mathbf{d}_b \mid r_i) \le S_i^\chi(\mathbf{d}_i \mid \mathbf{r}))$ | `EnergyCommunity.memberSurplus`, `EnergyCommunity.benchmarkSurplus`, `EnergyCommunity.IsBenchmarkFeasible` | Quantifies directly over all feasible benchmark bundles without `sSup` junk values | `FAITHFUL` |
| Axiom 4 (`ECmodel.tex:138-141`) | `EnergyCommunity.IsProfitNeutral` | `[Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ) (χ : PricingPolicy ι) (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ)` | Exact budget balance $\sum_{i \in \mathcal{N}} P_i^\chi(\mathbf{r}; z_i) = P^{\mathrm{NEM}}(z_{\mathcal{N}})$ | `PricingPolicy.payment`, `EnergyCommunity.nemPayment`, `aggNetCons` | Exact algebraic identity matching `\label{ax:ProfitNeutrality}` | `FAITHFUL` |
| Definition 1 (`ECmodel.tex:144-146`) | `EnergyCommunity.ConformsCostCausation` | `[Fintype ι] [Fintype κ] (P : EnergyCommunity ι κ) (χ : PricingPolicy ι) (r : ι → ℝ) (d : ι → EuclideanSpace ℝ κ)` | Conjunction of Axioms 1–4 (`HasUniformVolumetricCharge`, `IsMonotoneCostCausing`, `IsIndividuallyRational`, `IsProfitNeutral`) | `HasUniformVolumetricCharge`, `IsMonotoneCostCausing`, `IsIndividuallyRational`, `IsProfitNeutral` | Inhabited by `(oesAwarePolicy, optMemberCons)` via `oesAwarePolicy_conformsCostCausation` | `FAITHFUL` |
| Bi-level game & Stackelberg equilibrium (`ECmodel.tex:151-218`, `\eqref{eq:LowerLevel}`, `\eqref{eq:UpperLevel}`) | `EnergyCommunity.IsFollowerOptimal`, `EnergyCommunity.IsAdmissibleMechanism`, `EnergyCommunity.expectedWelfare`, `EnergyCommunity.IsStackelbergEquilibrium` | `[MeasurableSpace Ω] (ℙ : Measure Ω)` with per-member `Integrable` guard on admissible mechanisms | Follower surplus maximization on $\mathcal{D}_i$, aggregate OE feasibility + cost-causation admissibility, and maximum Bochner expected community welfare $\mathbb{E}[W_{\mathcal{N}}]$ | `IsMaxOn`, `MeasureTheory.Measure`, `Integrable`, Bochner integral | Genuine measure-theoretic expectation over arbitrary measure spaces | `FAITHFUL` |
| OEs-aware pricing policy & revenue adequacy (`MktMech.tex:11-59, 83-102`, `\eqref{eq:PricingMechanism}`, `\eqref{eq:PaymentDifference}`, `\eqref{eq:fixedreward}`) | `EnergyCommunity.sigma1`..`sigma4`, `chiPlus`, `chiZero`, `chiMinus`, `optPrice`, `aBar`, `aUnder`, `nonVolReward`, `oesAwarePolicy`, `paymentDifference_eq`, `paymentDifference_nonneg` | `[Nonempty ι]` for proportional weights dividing by $N = \lvert\mathcal{N}\rvert$, and `CommunityRealizable` for aggregate demand balance | Four-threshold volumetric price $\pi^*(r_{\mathcal{N}})$, two-threshold non-volumetric reward $A_i^*(r_{\mathcal{N}})$, and nonnegative operator merchandising surplus `\eqref{eq:PaymentDifference}` | `clampedInv`, `EnergyCommunity.aggDemand`, `sInf`/`sSup` threshold solvers | Division by $N$ guarded by `[Nonempty ι]`; verified on `sampleQuadraticCommunity` | `FAITHFUL` |
| Proposition 1 (`MktMech.tex:65-69`, `appendixB_v2/PriceOrderLem.tex:1-8`) | `EnergyCommunity.priceOrder_by_regime`, `EnergyCommunity.priceOrder_clamped` | `(P : EnergyCommunity ι κ)`; active-regime hypotheses $r_{\mathcal{N}} \le \sigma_1$, $r_{\mathcal{N}} \in [\sigma_2, \sigma_3]$, $r_{\mathcal{N}} \ge \sigma_4$ in `priceOrder_by_regime` | Exact regime price bounds $\chi^+(r_{\mathcal{N}}) \ge \pi^+$, $\chi^z(r_{\mathcal{N}}) \in [\pi^-, \pi^+]$, $\chi^-(r_{\mathcal{N}}) \in [0, \pi^-]$, global clamped ordering, and global antitonicity in $r_{\mathcal{N}}$ | `chiPlus`, `chiZero`, `chiMinus`, `Antitone` | Active-regime refinement documented in Note 1 of `## Formalization Notes` with `erratum1_priceOrder_counterexample` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Lemma 1 (`MktMech.tex:172-197`, `appendixB_v2/MemberLem_v2.tex:1-14`) | `EnergyCommunity.optMemberCons`, `EnergyCommunity.isMaxOn_optMemberCons`, `EnergyCommunity.eq_optMemberCons_of_isMaxOn`, `EnergyCommunity.optAggNetCons_eq`, `EnergyCommunity.optAggNetCons_mem_Icc` | `(P : EnergyCommunity ι κ)` for unique member maximizer; `P.CommunityRealizable r` for aggregate OE attainment | Unique follower maximizer $\mathbf{d}_i^*(r) = [\mathbf{f}_i(\mathbf{1}\pi^*(r_{\mathcal{N}}))]_{\underline{\mathbf{d}}_i}^{\overline{\mathbf{d}}_i}$, 5-piece aggregate net consumption $z_{\mathcal{N}}^*(r)$, and $z_{\mathcal{N}}^*(r) \in [\underline{z}_{\mathcal{N}}, \overline{z}_{\mathcal{N}}]$ | `memberDemand`, `optPrice`, `IsMaxOn`, `aggNetCons` | Both optimality and strong-concavity uniqueness proved on `EuclideanSpace ℝ κ` | `FAITHFUL` |
| Lemma 2 (`MktMech.tex:209-211`, `appendixB_v2/CostCausation_v2.tex:1-46`, `appendixB/IndRat.tex:1-219`) | `EnergyCommunity.oesAwarePolicy_conformsCostCausation`, `EnergyCommunity.oesAwarePolicy_isIndividuallyRational`, `EnergyCommunity.oesAwarePolicy_isProfitNeutral` | `[Nonempty ι]` and `(P : EnergyCommunity ι κ)` with `P.CommunityRealizable r` (lifts the appendix's $K = 1$, $\underline{d}_i = 0$ simplification to arbitrary finite device sets $\kappa$ and general closed boxes $[\underline{\mathbf{d}}_i, \overline{\mathbf{d}}_i]$) | $(\chi^*, \psi^*)$ satisfies Axioms 1–4 across all 25 community/benchmark regime pairs, with explicit nonnegative slack decomposition | `ConformsCostCausation`, `oesAwarePolicy`, `optMemberCons`, `benchOptSurplus` | Proves all 25 $(r_{\mathcal{N}}, r_i)$ regime combinations for multi-device bundles | `GENERALIZES` |
| Theorem 1 (`MktMech.tex:220-227`, `appendixB_v2/Equilibrium_v2.tex:1-90`) | `EnergyCommunity.oesAware_pointwise_welfare_max`, `EnergyCommunity.oesAware_isStackelbergEquilibrium`, `EnergyCommunity.expectedWelfare_oesAwarePolicy_eq_integral_optCentralizedWelfare`, `EnergyCommunity.integral_centralizedWelfare_le_expectedWelfare_oesAwarePolicy` | `[Nonempty ι]`, finite measure `(ℙ : Measure Ω) [IsFiniteMeasure ℙ]`, and measurable, integrable `R : Ω → ι → ℝ` with `∀ ω, P.CommunityRealizable (R ω)` (welfare integrability under `oesAwarePolicy` proved internally via `integrable_optMemberSurplus`) | $(\chi^*, \psi^*)$ is an admissible Stackelberg equilibrium maximizing pointwise and Bochner expected community welfare over all admissible $(\chi, \psi)$ and attaining the centralized expected social-welfare maximum over all aggregate-OE-feasible random schedules `D` | `IsStackelbergEquilibrium`, `centralizedWelfare`, `optCentralizedWelfare`, `expectedWelfare` | Connects Lemma 1, Lemma 2, and Lemma 3 without oracle integrability callbacks | `GENERALIZES` |
| Corollary 1 (`VoC.tex:8-16`, `appendixB_v2/VoCPve.tex:1`) | `EnergyCommunity.memberVoC_nonneg`, `EnergyCommunity.memberVoC_eq_zero_iff`, `EnergyCommunity.memberVoC_pos_iff`, `EnergyCommunity.memberVoC_eq_zero_iff_of_strictAntiOn`, `EnergyCommunity.memberVoC_pos_iff_of_strictAntiOn`, `EnergyCommunity.memberVoC_pos_of_lt_sigma1`, `EnergyCommunity.memberVoC_pos_of_gt_sigma4` | $\pi^- < \pi^+$, $\sum_j \overline{z}_j < \overline{z}_{\mathcal{N}}$, $\underline{z}_{\mathcal{N}} < \sum_j \underline{z}_j$, and `P.CommunityRealizable r` (plus `StrictAntiOn P.aggDemand (Set.Icc P.sellRate P.buyRate)` for the threshold-interval form) | Exact iff characterization of $\mathrm{VoC}_i(r) = 0$ and $\mathrm{VoC}_i(r) > 0$ via $\pi^*(r_{\mathcal{N}}) \in \{\pi^+, \pi^-\} / (\pi^-, \pi^+)$ on general plateaus and via $r_{\mathcal{N}} \in [\sigma_1, \sigma_2]$ / $[\sigma_3, \sigma_4]$ / $[\sigma_2, \sigma_3]$ under strict demand antitonicity, with $r_i \in [\Delta_1^i, \Delta_2^i]$ and $r_i \in [\Delta_3^i, \Delta_4^i]$ | `memberVoC`, `optPrice`, `delta1`..`delta4`, `sigma1`..`sigma4` | Boundary endpoints $\Delta_1^i, \Delta_4^i$ and saturated-demand plateau $\sigma_2 = \sigma_3$ documented in Note 2 of `## Formalization Notes` with `erratum2_positiveVoC_boundary_counterexamples` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Proposition 2 & Table I (`VoC.tex:30-61`, `appendixB_v2/CompStatics.tex:1-81`) | `EnergyCommunity.memberVoC_withAggZHi_eq_of_gt_sigma1`, `memberVoC_withAggZLo_eq_of_lt_sigma4`, `communityVoC_mono_aggZHi`, `expectedCommunityVoC_mono_aggZHi`, `communityVoC_anti_aggZLo`, `expectedCommunityVoC_anti_aggZLo`, `memberVoC_mono_aggZHi_of_le`, `memberVoC_anti_aggZLo_of_le`, `prop2_table1_withBuyRate`, `prop2_table1_withSellRate` | `[Nonempty ι]` (for aggregate OE sums), `P.CommunityRealizable r`, and parameter shifts $\overline{z}_{\mathcal{N}} \le \overline{z}_{\mathcal{N}}'$, $\underline{z}_{\mathcal{N}}' \le \underline{z}_{\mathcal{N}}$, $\pi^+ \le {\pi^+} '$, $\pi^- \le {\pi^-}' \le \pi^+$ (plus $\overline{a}_i \le z_i^*(r)$ / $z_i^*(r) \le \underline{a}_i$ for binding individual OE monotonicity) | Unconditional aggregate VoC monotonicity in $(\overline{z}_{\mathcal{N}}, \underline{z}_{\mathcal{N}})$, exact `=` invariance on all `0` cells, conditional individual OE monotonicity on binding cells, and all `5 × 5 = 25` regime cells (100 parameter entries) of Table I | `withAggZHi`, `withAggZLo`, `withBuyRate`, `withSellRate`, `memberVoC`, `communityVoC` | Prose typo $r_i \le \Delta_4^i$ vs $r_i \ge \Delta_4^i$ and both import/export envelope terms documented in Note 3 of `## Formalization Notes` with `erratum3_compStatics_counterexamples` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Theorem 2 & Appendix A (`VoC.tex:65-73`, `appendixA/appendixA.tex:1-27`, `appendixB_v2/SurplusLem.tex:1-51`) | `EnergyCommunity.dnemPrice`, `dnemPolicy`, `dnemOptCons`, `dnemOptSurplus`, `isMaxOn_dnemOptCons`, `benchOptSurplus_le_dnemOptSurplus`, `memberSurplus_dnemOpt_le_oesAwarePolicy`, `surplusOrder_chain` | `P.MemberRealizable i (r i)` and co-consuming ($r_{\mathcal{N}} < \sigma_2 \wedge r_{\mathcal{N}} < \Theta_1(r)$) or co-producing ($r_{\mathcal{N}} > \sigma_3 \wedge r_{\mathcal{N}} > \Theta_2(r)$) hypothesis | Complete surplus dominance chain $S_i^{\chi^*}(\psi_i^*(r), r) \ge S_i^{*,\mathrm{DNEM}}(r) \ge S_i^{\mathrm{NEM}^*}(r_i)$ | `dnemMemberCap`, `theta1`, `theta2`, `dnemOptSurplus`, `benchOptSurplus` | Formalizes full Appendix A D-NEM policy and `SurplusLem.tex` case analysis | `GENERALIZES` |
| Appendix B / Lemma 4 (`appendixB_v2/BenchmarkLem_v2.tex:1-40`) | `EnergyCommunity.delta1`..`delta4`, `benchMuPlus`, `benchMuZero`, `benchMuMinus`, `benchPrice`, `benchOptCons`, `benchOptSurplus`, `isMaxOn_benchOptCons`, `eq_benchOptCons_of_isMaxOn`, `benchOptSurplus_pieces` | `(P : EnergyCommunity ι κ)` and `P.MemberRealizable i r_i` (lifts $K = 1$, $\underline{d}_i = 0$ to arbitrary $\kappa$ and $[\underline{\mathbf{d}}_i, \overline{\mathbf{d}}_i]$) | Unique standalone benchmark maximizer, 5-piece optimal consumption, and 5-piece closed-form benchmark surplus `\eqref{eq:OptSStandalone}` | `IsBenchmarkFeasible`, `benchmarkSurplus`, `clampedInv` | Generalizes scalar benchmark proof to multi-device bundles in `EuclideanSpace ℝ κ` | `GENERALIZES` |
| Appendix C / Lemma 3 (`appendixB_v2/WelfareLem_v2.tex:1-40`) | `EnergyCommunity.centralizedWelfare`, `optCentralizedWelfare`, `isMaxOn_centralizedWelfare`, `eq_optMemberCons_of_isMaxOn_centralizedWelfare`, `optCentralizedWelfare_pieces`, `optCentralizedWelfare_monotone`, `integral_centralizedWelfare_le_integral_optCentralizedWelfare`, `sum_memberSurplus_oesAwarePolicy_eq_optCentralizedWelfare` | `(P : EnergyCommunity ι κ)` and `P.CommunityRealizable r` on closed device boxes $\mathcal{D}_i = [\underline{\mathbf{d}}_i, \overline{\mathbf{d}}_i]$ | Unique pointwise and expected centralized welfare maximizer $\mathbf{d}^*(r)$, 5-piece formula `\eqref{eq:MaxCentralW}`, monotonicity in $r_{\mathcal{N}}$, and equality with aggregate decentralized surplus | `IsAggregateOEFeasible`, `nemPayment`, `optMemberCons` | Closed-box repair of $0 < d_i < \overline{d}_i$ documented in Note 4 of `## Formalization Notes` with `erratum4_strictBox_counterexample` | `SOURCE_ERRATA_REPAIRED (with counterexample in `## Formalization Notes`)` |
| Quadratic utility & regime non-vacuity (`num.tex:8-15`, `\eqref{eq:UtilityForm}`) | `quadUtility`, `quadMargUtil`, `hasDerivAt_quadUtility`, `strongConcaveOn_quadUtility`, `clampedInv_quadMargUtil`, `sampleQuadraticCommunity`, `sampleQuadraticCommunity_nonvacuity_all_regimes` | $\beta > 0$ and $u \le \alpha/\beta$ on $[\underline{d}, \overline{d}]$ | Differentiable $\beta$-strongly concave nondecreasing quadratic utility and concrete 2-member, 2-device communities inhabiting all 5 operating regimes with $0 < \mathrm{VoC}_0(r)$ | `quadUtility`, `EnergyCommunity`, `memberVoC` | Jointly inhabits all standing hypotheses and strict gap conditions on intended-domain objects | `FAITHFUL` |

# Infinitely Many New Renormalization Group Flows between Virasoro Minimal Models from Non-Invertible Symmetries (`arXiv:2407.21353v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern minor local statement discrepancies in the compiled source
(`minimalmodelRGflow.tex`, `arXiv:2407.21353v3`) that admit
direct counterexamples on genuine minimal-model primaries and adjusted formulations supporting 100% of
the paper's downstream theorems under standard Lean axioms (`Papers/arxiv_2407_21353/Errata.lean`).

### 1. Missing lower bound in the set $\Lambda$ (`minimalmodelRGflow.tex:292`)

- **Compiled statement**: In Section 3.1, immediately after expanding
  $\phi_{(1, 2k+1)} \times \phi_{(\rho, \sigma)}$ as a sum from
  $l = 1 + |2k + 1 - \sigma|$ (`minimalmodelRGflow.tex:288`), the displayed set definition
  (`minimalmodelRGflow.tex:292`) writes
  $$\Lambda = \{ l \mid 1 \le l \le \min(2k + \sigma,\, 2(kq + I) - 2 - 2k - \sigma),\; l + \sigma \equiv 0 \pmod{2} \},$$
  omitting the lower bound $1 + |2k + 1 - \sigma| \le l$.
- **Counterexample (`Papers.arxiv_2407_21353.erratum_292_lambda_lower_bound`)**: In
  $\mathcal{M}(4, 3)$ ($k = 1$, $q = 3$, $I = 1$, $\gcd(4, 3) = 1$) with $(\rho, \sigma) = (1, 1)$
  and $l = 1$, the index $l = 1$ satisfies $1 \le 1 \le 3$ and $1 + 1 \equiv 0 \pmod{2}$, yet
  $N_{(1, 3)(1, 1)}^{(1, 1)} = 0$ (the unique channel in $\phi_{(1, 3)} \times \phi_{(1, 1)}$ is
  $l = 3$).
- **Adjusted formulation (`Papers.arxiv_2407_21353.erratum_292_sharp_repair`, `lambdaRange`)**:
  Restoring the lower bound $1 + |2k + 1 - \sigma| \le l$ from `minimalmodelRGflow.tex:288`
  characterizes $N_{(1, 2k+1)(\rho, \sigma)}^{(\rho, l)} \neq 0$ exactly.

### 2. Periodicity of $d_{(2, 1)}$ modulo $q$ vs. modulo $2q$ (`minimalmodelRGflow.tex:318`)

- **Compiled statement**: In Section 3.1 (`minimalmodelRGflow.tex:318`), the text states that
  $d_{(2, 1)} = -2\cos(\pi p / q)$ "takes a distinct value for different $p$ ($\mathrm{mod}\ q$),
  given $q$."
- **Counterexample (`Papers.arxiv_2407_21353.erratum_318_qdim_mod_q`)**: For $q = 4$, the
  coprime models $\mathcal{M}(3, 4)$, $\mathcal{M}(5, 4)$, and $\mathcal{M}(7, 4)$ satisfy
  $3 \not\equiv 5 \pmod 4$ yet $d_{(2, 1)}(3, 4) = d_{(2, 1)}(5, 4) = \sqrt{2}$, while
  $3 \equiv 7 \pmod 4$ yet $d_{(2, 1)}(3, 4) = \sqrt{2} \neq -\sqrt{2} = d_{(2, 1)}(7, 4)$
  (matching the values later tabulated in Table 3 at `minimalmodelRGflow.tex:436-437`).
- **Adjusted formulation (`Papers.arxiv_2407_21353.erratum_318_sharp_repair`, `qdim_two_one_eq_iff`,
  `card_qdim_two_one_classes`)**: For $q \ge 3$ and $p_1, p_2 \ge 2$ coprime to $q$,
  $$d_{(2, 1)}(p_1, q) = d_{(2, 1)}(p_2, q) \iff p_1 \equiv \pm p_2 \pmod{2q}.$$
  This exact $\pm p \pmod{2q}$ classification separates the $\varphi(q)$ RG flow families
  indexed by $I \in \{1, \dots, q - 1\}$ coprime to $q$ (with $p \equiv \pm I \pmod{2q}$).

### 3. Kac-flipped channel in $N_{(s, m)(t, n)}^{(r, 1)}$ (`minimalmodelRGflow.tex:323`)

- **Compiled statement**: In Section 3.1 (`minimalmodelRGflow.tex:323`), the text asserts that
  $N_{(s, m)(t, n)}^{(r, 1)} \chi_{(s, m)} \bar{\chi}_{(t, n)}$ is non-zero only when $m = n$ and
  writes $N_{(s, m)(t, n)}^{(r, 1)} = \delta_{mn} N_{(s, 1)(t, 1)}^{(r, 1)}$.
- **Counterexample (`Papers.arxiv_2407_21353.erratum_323_fusion_delta_mn`)**: Under the Kac
  identification $(t, n) \sim (q - t, p - n)$, pairs with $m + n = p$ can also fuse into
  $L_{(r, 1)}$. Explicitly, $N_{(1, 1)(2, 2)}^{(2, 1)} = 1$ in $\mathcal{M}(3, 4)$, and even
  strictly inside the fundamental domain $\Gamma$ of $\mathcal{M}(7, 4)$ the primaries
  $(s, m) = (2, 2)$ and $(t, n) = (1, 5)$ satisfy $m \neq n$ yet $N_{(2, 2)(1, 5)}^{(2, 1)} = 1$
  while $\delta_{mn} N_{(2, 1)(1, 1)}^{(2, 1)} = 0$.
- **Adjusted formulation (`Papers.arxiv_2407_21353.erratum_323_sharp_repair`, `fusionCoeff_mk_firstRow`,
  `erratum_323_flipped_channel_weight`)**: Including the Kac-flipped channel $m + n = p$ gives
  $$N_{(s, m)(t, n)}^{(r, 1)} = \delta_{mn} N_{s, t}^r + \delta_{m+n,\, p} N_{s, t}^{q - r},$$
  where $N_{s, t}^r$ denotes the truncated $\mathrm{SU}(2)_{q-2}$ fusion multiplicity. Since
  $(t, p - m) \sim (q - t, m)$ preserves conformal weights ($h_{t, p - m} = h_{q - t, m}$) and
  satisfies $N_{s, t}^{q - r} = N_{s, q - t}^r$, all downstream spin-content sets are unchanged.

## Source & Attribution

- **Title**: *Infinitely many new renormalization group flows between Virasoro minimal models from non-invertible symmetries*
- **Author(s)**: Takahilo Tanaka, Yu Nakayama
- **Copyright**: Copyright © 2025 Takahilo Tanaka, Yu Nakayama (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.21353 (`arXiv:2407.21353v3`); arXiv hep-th (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory formalizes the compiled mathematical results of Tanaka and Nakayama
(`minimalmodelRGflow.tex`, `arXiv:2407.21353v3`, compiled lines
1–663; post-`\end{document}` draft notes at lines 664–878 are excluded) inside
`namespace Papers.arxiv_2407_21353`.

All definitions and theorems are proved **under standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry` and no external axioms.

- **Scope & physical idealization**: The formalization proves the exact Virasoro minimal model
  structures, Kac table identifications, modular $S$-matrix orthogonality, Verlinde fusion
  formula, invertible $\mathbb{Z}_2$ anomaly classification, defect torus partition-function
  $S$-transformation, commutation with $L_{(r, 1)}$ (integer-$k$) and $L_{(2\ell+1, 1)}$
  (half-integer-$k$) topological defect lines, RG invariance of quantum dimensions and defect
  Hilbert space spin contents, effective central charge and relevant-singlet monotonicity, and
  all tabulated/graphed examples for $q \in \{2, 3, 4, 5\}$ and $kq - I = 2$. Non-perturbative
  dynamical existence of continuous QFT trajectories, Thermodynamic Bethe Ansatz / integral
  equations, and Section 5 open outlook remarks (`Discussions`) lie outside the paper's formal
  mathematical proofs.
- **Source statement discrepancies**: Three minor local statement discrepancies in Section 3.1
  (`minimalmodelRGflow.tex:292`, `:318`, `:323`) are documented with counterexamples on genuine
  minimal-model primaries and adjusted formulations in `## Formalization Notes` and
  `Papers/arxiv_2407_21353/Errata.lean`.

## Module Map

- `Papers/arxiv_2407_21353.lean` — Umbrella re-exporting all modules of the formalization.
- `Papers/arxiv_2407_21353/KacTable.lean` — Kac indices `KacIdx`, quotient `Primary`,
  `centralCharge`, `effCentralCharge`, conformal weights `kacWeight` / `Primary.weight`,
  fundamental domain `FundDomain` (`\Gamma`, Figure 1 cardinality `12` for $\mathcal{M}(9, 4)$),
  and fusion multiplicities bridged to `CategoryTheory.sl2Fusion`.
- `Papers/arxiv_2407_21353/ModularSMatrix.lean` — Modular $S$-matrix `modularS` /
  `Primary.sMatrix`, Kac-reflection invariance, symmetry, vacuum nonvanishing, and
  orthogonality $S^2 = I$.
- `Papers/arxiv_2407_21353/Verlinde.lean` — Identified primary fusion `fusionCoeff`, Verlinde
  character law and Verlinde formula, `verlindeAction`, and quantum dimensions `qdim`,
  including $d_{(r, 1)}$ and $d_{(2, 1)} = -2\cos(\pi p / q)$.
- `Papers/arxiv_2407_21353/Z2AndSpin.lean` — Invertible $\mathbb{Z}_2$ defect line
  `Primary.z2Line` ($L_{(q-1, 1)}$), $\mathbb{Z}_2$ charge `Primary.z2Charge`, fusion
  additivity, anomalous vs. non-anomalous $\mathbb{Z}_2$ quantum dimensions ($\pm 1$),
  defect torus partition function $S$-transformation, and defect spin contents `spinContent` and
  `spinContentHalf` valued in `AddCircle (1 : ℚ)` and `AddCircle (1 / 2 : ℚ)`.
- `Papers/arxiv_2407_21353/RGFlows.lean` — Section 3.1 integer-$k$ flows
  $\mathcal{M}(kq + I, q) \to \mathcal{M}(kq - I, q)$: sharp $\Lambda$ range `lambdaRange`,
  `CommutesWithPrimary`, $L_{(r, 1)}$ preservation and $SU(2)_{q-2}$ subring matching,
  RG invariance of $d_{(r, 1)}$, exact $\pm p \pmod{2q}$ classification into $\varphi(q)$
  classes, $L_{(2, 1)}$ spin-content matching and classification, multi-step RG flow
  completeness, vacuum-only sufficiency for commutation (`isSinglet_iff_commutes_vac`),
  relevant singlet counting (`relevantSingletCount`, $\mathcal{M}(7,4)$ vs. $\mathcal{M}(5,4)$),
  and Section 5 $I$-monotonicity of $h_{1, 2k+1}$ and $\Delta c_{\mathrm{eff}}$.
- `Papers/arxiv_2407_21353/HalfIntegerFlows.lean` — Section 3.2 half-integer-$k$ flows:
  parity and coprimality under $k = K/2$, $I = J/2$, odd-$r$ subring preservation
  $SO(3)_{\lfloor q/2 \rfloor - 1}$ (`CategoryTheory.sl2AdjointSet`), quantum-dimension ratio
  $(-1)^{r+1}$, $\mathcal{H}_{L_{(3, 1)}}$ spin contents, $(p, q)$-swapped $k = 1/2$ weight,
  and anomaly-flipping emergent $\mathbb{Z}_2$ symmetry for odd $q$.
- `Papers/arxiv_2407_21353/ExamplesQ3Q4.lean` — Section 4.1 ($q = 3$: $\varphi(3) = 2$,
  Tables 1–2, $\mathcal{M}(10, 3) \to \mathcal{M}(8, 3) \to \mathcal{M}(4, 3)$,
  $\mathcal{M}(7, 3) \to \mathcal{M}(5, 3)$, and half-integer chain
  $\mathcal{M}(10, 3) \to \mathcal{M}(5, 3) \to \mathcal{M}(4, 3)$) and Section 4.2 ($q = 4$:
  $\mathbb{Z}_2$ Tambara–Yamagami fusion, orbifold self-duality & $A_3 \cong D_3$ Cartan
  equivalence via `TauCeti.DynkinType`, Table 3, Table 4, and all solid/dashed arrows of
  Figure 2).
- `Papers/arxiv_2407_21353/ExamplesQ5Q2.lean` — Section 4.3 ($q = 5$: $\varphi(5) = 4$, Table 5
  and Table 6 via `Real.goldenRatio`, Fibonacci fusion ring isomorphism with
  `CategoryTheory.ModularFusionRing.fibonacci`, $\mathcal{M}(8, 5) \to \mathcal{M}(2, 5)$, and
  half-integer $k = 3/2$ flows $\mathcal{M}(8, 5) \to \mathcal{M}(7, 5)$ and
  $\mathcal{M}(9, 5) \to \mathcal{M}(6, 5)$) and Section 4.4 ($q = 2$ and $kq - I = 2$ limits:
  triviality of $\mathbb{Z}_2$, fundamental-domain vs. odd-index parameterizations of
  $\mathcal{M}(2k + 1, 2)$, and classification of flows landing on $\mathcal{M}(2, q)$).
- `Papers/arxiv_2407_21353/Errata.lean` — Counterexamples on genuine minimal-model primaries
  and adjusted formulations for `minimalmodelRGflow.tex:292`, `:318`, and `:323`.

## Canonical Shared Carriers Reused

- `CategoryTheory.sl2Alcove`, `CategoryTheory.sl2Fusion`
  (`PaperLib.CategoryTheory.ModularTensorExtension.AffineSl2Modularity`)
- `CategoryTheory.sl2AdjointSet`, `CategoryTheory.mem_sl2AdjointSet_iff`
  (`PaperLib.CategoryTheory.ModularTensorExtension.KacPeterson`)
- `CategoryTheory.sl2AdjointSet1EquivBool`, `CategoryTheory.sl2ModularFusionRing_fusion`
  (`PaperLib.CategoryTheory.ModularTensorExtension.FusionSubcategory`)
- `CategoryTheory.ModularFusionRing.fibonacci`
  (`PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory`)
- `AddCircle (1 : ℚ)`, `AddCircle (1 / 2 : ℚ)`, `ZMod.toRatAddCircle`
  (`TauCeti.Algebra.AddCircle`)
- `TauCeti.DynkinType`, `TauCeti.DynkinType.cartanMatrix_A`,
  `TauCeti.DynkinType.cartanMatrix_D` (`TauCeti.LinearAlgebra.RootSystem.DynkinType`)
- `Real.goldenRatio` (`Mathlib.NumberTheory.Real.GoldenRatio`),
  `Nat.totient` (`Mathlib.Data.Nat.Totient`)

# Cesàro Operators on the Space of Analytic Functions with Logarithmic Growth

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of José Bonet's paper *Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371v1` / `arXiv:2409.11371v1`). Every definition, lemma, proposition, theorem, and corollary in the paper is formalized inside `namespace Papers.arxiv_2409_11371` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external megatheorems or conditional hypotheses.

## Formalization Notes

All numbered lemmas, propositions, theorems, and corollaries in José Bonet, *Cesàro operators on the space of analytic functions with logarithmic growth* (`arXiv:2409.11371v1` / `arXiv:2409.11371v1`, `main.tex`), hold as stated under standard Lean axioms. During formalization, two minor proof-step discrepancies were noted in a single paragraph of the proof of Theorem 2.4, at `main.tex`, line 327. Neither affects the statement or validity of Theorem 2.4.

### 1. Resolvent Equation Sign / Placement of $\lambda$ (`main.tex`, line 327)

- **Source location**: `main.tex`, Section 2, proof of Theorem 2.4(ii), line 327:
  > *"If $\mathrm{Re}\,\lambda > 0$ and $\lambda \neq 1/n$ for each $n \in \mathbb{N}$, then ... there is a unique solution $e_\lambda \in H(\mathbb{D})$ of $(\lambda \mathsf{C} - I) e_\lambda = 1$..."*
- **Note**: In Persson's notation ([Pe, Proposition 4], where $\mu = 1/\lambda$), the resolvent equation for $\lambda I - \mathsf{C}$ at the constant function $\mathbf{1}$ is $(\lambda I - \mathsf{C}) e_\lambda = \mathbf{1}$ (equivalently $(\frac{1}{\lambda}\mathsf{C} - I) e_\lambda = -\frac{1}{\lambda}\mathbf{1}$, rather than $(\lambda \mathsf{C} - I) e_\lambda = \mathbf{1}$). At $\lambda = 2$ (which satisfies $\mathrm{Re}\,\lambda = 2 > 0$ and $2 \neq 1/n$ for all $n \in \mathbb{N}$), the equation $(2\mathsf{C} - I) e = \mathbf{1}$ has no solution in $H(\mathbb{D})$: comparing Taylor coefficients at $n = 0$ and $n = 1$ gives $2\widehat{e}(0) - \widehat{e}(0) = \widehat{e}(0) = 1$ and $2\cdot\frac{\widehat{e}(0) + \widehat{e}(1)}{2} - \widehat{e}(1) = \widehat{e}(0) = 0$.
- **Lean counterexample**: `Papers.arxiv_2409_11371.not_exists_two_mul_cesaro_sub_eq_one` and `Papers.arxiv_2409_11371.not_exists_two_mul_cesaroLog_sub_eq_one` in `Papers/arxiv_2409_11371/ErrataCounterexamples.lean`.
- **Resolution in formalization**: `Papers.arxiv_2409_11371.mem_lchsSpectrum_cesaroLogCLM_of_re_pos` in `Papers/arxiv_2409_11371/CesaroSpectrumPoint.lean` solves the intended resolvent equation $(\lambda I - \mathsf{C}) e_\lambda = \mathbf{1}$ in $H(\mathbb{D})$ and proves via Beta-integral radial asymptotics that $e_\lambda \notin A^{-\mu_{\mathrm{re}}/2}$ (hence $e_\lambda \notin VH(\mathbb{D})$).

### 2. Non-Strict Lower Inequality for $\lfloor \mathrm{Re}(1/\lambda) \rfloor$ (`main.tex`, line 327)

- **Source location**: `main.tex`, Section 2, proof of Theorem 2.4(ii), line 327:
  > *"If $\mathrm{Re}\,\lambda > 0$ and $\lambda \neq 1/n$ for each $n \in \mathbb{N}$, then select $\gamma > 0$ such that $\mathrm{Re}(1/\lambda) \geq \gamma > 0$ and $m \in \mathbb{N}_0$ such that $m < \mathrm{Re}(1/\lambda) < m + 1$."*
- **Note**: The hypothesis $\lambda \neq 1/n$ ($n \in \mathbb{N}$) excludes $1/\lambda \in \mathbb{N}$ on the real axis, but when $\mathrm{Im}\,\lambda \neq 0$ one can still have $\mathrm{Re}(1/\lambda) \in \mathbb{N}$. For example, $\lambda = (1 + i)^{-1} = \frac{1 - i}{2}$ satisfies $\mathrm{Re}\,\lambda = 1/2 > 0$ and $\lambda \neq 1/n$ for all $n \in \mathbb{N}$, yet $\mathrm{Re}(1/\lambda) = \mathrm{Re}(1 + i) = 1$, so no $m \in \mathbb{N}_0$ satisfies the strict two-sided inequality $m < \mathrm{Re}(1/\lambda) < m + 1$.
- **Lean counterexample**: `Papers.arxiv_2409_11371.one_plus_I_inv_re_pos`, `Papers.arxiv_2409_11371.one_plus_I_inv_ne_inv_nat_succ`, and `Papers.arxiv_2409_11371.not_exists_nat_lt_re_inv_lt_succ_at_one_plus_I_inv` in `Papers/arxiv_2409_11371/ErrataCounterexamples.lean`.
- **Resolution in formalization**: Setting $m = \lfloor \mathrm{Re}(1/\lambda) \rfloor + 1 \ge 1$ (equivalently $m_0 = \lfloor \mathrm{Re}(1/\lambda) \rfloor \in \mathbb{N}_0$ with the non-strict lower bound $m_0 \le \mathrm{Re}(1/\lambda) < m_0 + 1$) only requires $\mathrm{Re}(1/\lambda) < m_0 + 1$ for convergence of the Beta integral $\mathrm{B}(m_0 + 1 - 1/\lambda, 1/\lambda)$ and nonvanishing of its poles since $1/\lambda \notin \{1, 2, \dots\}$. With this choice, `Papers.arxiv_2409_11371.mem_lchsSpectrum_cesaroLogCLM_of_re_pos` proves $\{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda > 0\} \subseteq \sigma(\mathsf{C}; VH(\mathbb{D}))$ unconditionally for all $\lambda$ with $\mathrm{Re}\,\lambda > 0$.

## Source & Attribution

- **Title**: *Ces\`aro operators on the space of analytic functions with logarithmic growth*
- **Author(s)**: José Bonet
- **Copyright**: Copyright © 2024 José Bonet (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11371 (`arXiv:2409.11371v1`, `arXiv:2409.11371v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Summary

Let $\mathbb{D} = \{z \in \mathbb{C} : |z| < 1\}$ be the open unit disc and $H(\mathbb{D})$ the Fréchet space of holomorphic functions on $\mathbb{D}$ endowed with the compact-open topology. Using the radial logarithmic base weight $v(r) = 1$ for $0 \le r \le 1 - e^{-1}$ and $v(r) = (-\log(1 - r))^{-1}$ for $1 - e^{-1} \le r < 1$, and its powers $v_k(r) = v(r)^k$ ($k \ge 1$), Taskinen and Jasiczak introduced the space

$$VH(\mathbb{D}) = \operatorname{ind}_{k \in \mathbb{N}} H_{v_k}^\infty = \bigcup_{k \in \mathbb{N}} H_{v_k}^0$$

of analytic functions with logarithmic growth on $\mathbb{D}$, a complete countable `(DFS)`- and Montel locally convex space with compact linking maps satisfying

$$H^\infty(\mathbb{D}) \hookrightarrow H_{v_1}^\infty \hookrightarrow VH(\mathbb{D}) \hookrightarrow \bigcap_{\gamma > 0} A^{-\gamma} = \bigcap_{\gamma > 0} A_0^{-\gamma} \hookrightarrow H(\mathbb{D}).$$

Bonet contrasts the operator-theoretic, spectral, and dynamical properties on $VH(\mathbb{D})$ of:

1. **The classical Cesàro operator** $(\mathsf{C} f)(z) = \frac{1}{z}\int_0^z \frac{f(\zeta)}{1 - \zeta}\,d\zeta$: continuous on $VH(\mathbb{D})$ via $H_{v_k}^\infty \to H_{v_{k+1}}^\infty$, not continuous on any step $H_{v_k}^\infty$, with empty point spectrum $\sigma_{\mathrm{pt}}(\mathsf{C}; VH(\mathbb{D})) = \emptyset$ and full spectrum $\sigma(\mathsf{C}; VH(\mathbb{D})) = \{0\} \cup \{\lambda \in \mathbb{C} : \mathrm{Re}\,\lambda > 0\}$, and hence non-compact, non-power-bounded, non-mean-ergodic, and non-supercyclic.
2. **The generalized Cesàro operators** $(C_t f)(z) = \frac{1}{z}\int_0^z \frac{f(\zeta)}{1 - t\zeta}\,d\zeta$ for $t \in [0, 1)$: continuous and compact on $VH(\mathbb{D})$ (mapping every step $H_{v_k}^\infty$ through $A^{-1} = H_{w_1}^\infty$ into $H_{v_1}^\infty$), with $\sigma_{\mathrm{pt}}(C_t; VH(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}_0\}$ and $\sigma(C_t; VH(\mathbb{D})) = \{\frac{1}{m+1} : m \in \mathbb{N}_0\} \cup \{0\}$, power bounded, uniformly mean ergodic, and non-supercyclic.

## Module Map & Correspondence

All modules live under `Papers/arxiv_2409_11371/` in `namespace Papers.arxiv_2409_11371` and are exported by `Papers/arxiv_2409_11371.lean`:

| Module | Source Section | Key Formalized Results |
|:--- |:--- |:--- |
| `DiscHolomorphic.lean` | Section 1 | `unitDisc`, `HolomorphicOnDisc` ($H(\mathbb{D})$), `isFrechetSpace_holomorphicOnDisc`, `taylorCoeff`, `denseRange_ofPolynomial`, `zeroMultiplicityAtOrigin`, `maxModulus` |
| `WeightedSpaces.lean` | Section 1 | `IsDiscWeight`, `WeightedHolomorphicInfty` ($H_v^\infty$), `WeightedHolomorphicZero` ($H_v^0$), Landau $O$/$o$ bounds, `closure_range_ofPolynomialInfty_eq_weightedZero`, compact linking maps `weightedLinkingZeroCLM` and `weightedLinkingCLM` |
| `InductiveLimits.lean` | Sections 1–3 | `lchsResolventSet`, `lchsSpectrum`, `pointSpectrum`, `IsPowerBounded`, `IsMeanErgodic`, `IsUniformlyMeanErgodic`, Yosida's theorem (`IsMeanErgodic.isCompl_ker_closure_range`), Montel power-bounded ergodicity (`IsPowerBounded.isUniformlyMeanErgodic_of_montelSpace`), `IsHypercyclic`, `IsSupercyclic`, `IsLBSystem`, Lemma 2.1 (`IsLBSystem.continuous_linearMap_iff_forall_exists_step`), `(DFS)` Montel & bounded regularity, Lemma 3.3 (`IsLBSystem.isCompactLCHSOp_iff_forall_range_subset`) |
| `LogGrowthSpace.lean` | Section 1 | `korenblumWeight`, `KorenblumInfty`, `KorenblumZero`, `logBaseWeight`, `logAlphaWeight`, `logWeight` ($v_{k+1}$ in 0-indexed Lean), `LogGrowthHolomorphic` ($VH(\mathbb{D})$), `isLBSystem_logGrowth`, `MontelSpace`, embeddings $H^\infty(\mathbb{D}) \hookrightarrow H_{v_1}^\infty \hookrightarrow VH(\mathbb{D}) \hookrightarrow \bigcap_{\gamma > 0} A_0^{-\gamma}$, `LogGrowthHolomorphic.denseRange_toHolomorphicCLM` |
| `CompactSpectralLB.lean` | Sections 1–3 | Monotone-step Lemma 2.1 (`IsLBSystem.continuous_linearMap_iff_forall_exists_step_ge`), `(DFS)` completeness (`IsLBSystem.completeSpace_of_compact`), Edwards Theorems 9.10.1–9.10.2 on complete locally convex Hausdorff spaces, Lemma 3.6 (`IsLBSystem.compact_isPowerBounded_and_isUniformlyMeanErgodic`) |
| `CesaroIntegrals.lean` | Sections 1–3 | `CompleteSpace LogGrowthHolomorphic`, `taylorCoeffCLM`, parametric differentiation and continuity of radial integral operators on $\mathbb{D}$ |
| `CesaroOperator.lean` | Sections 1–2 | `cesaroSymbolOp` ($\mathsf{C}_g$), `cesaroHolomorphicCLM` ($\mathsf{C}$), `taylorCoeff_cesaroHolomorphicCLM`, `cesaroHolomorphicEquiv`, `cesaro_one_notMem_boundedHolomorphic` |
| `CesaroLogContinuity.lean` | Section 2 | Proposition 2.2: `cesaroLogStepCLM`, `cesaroLogCLM`, `not_continuous_cesaro_on_step` |
| `AlemanPerssonResolvent.lean` | Section 2 | Proposition 2.3: `alemanPerssonU`, `cesaroSymbolResolvent`, `cesaroSymbolResolvent_eq`, `toFunC_cesaroSymbolResolvent_slit` |
| `CesaroResolvent.lean` | Section 2 | Persson's formula (2.7): `cesaroResolventFormula`, `cesaroResolventFormula_eq`, `toFunC_cesaroResolventFormula_slit`, `toFunC_cesaroResolventFormula_radial`, `toFunC_cesaroResolventFormula_ofReal` |
| `CesaroSpectrumPoint.lean` | Section 2 | Theorem 2.4(i) (`pointSpectrum_cesaroLogCLM`), $0 \in \sigma(\mathsf{C})$, $\frac{1}{n+1} \in \sigma(\mathsf{C})$, $\{\mathrm{Re}\,\lambda > 0\} \subseteq \sigma(\mathsf{C})$ (`mem_lchsSpectrum_cesaroLogCLM_of_re_pos`) |
| `CesaroSpectrumLeft.lean` | Section 2 | Weighted composition semigroup $S_t$, Persson's Laplace formula (3.16), $\{\mathrm{Re}\,\lambda < 0\} \subseteq \rho(\mathsf{C}; VH(\mathbb{D}))$ (`mem_lchsResolventSet_cesaroLogCLM_of_re_neg`) |
| `CesaroSpectrum.lean` | Section 2 | $\{\mathrm{Re}\,\lambda = 0,\ \lambda \neq 0\} \subseteq \rho(\mathsf{C}; VH(\mathbb{D}))$ (`mem_lchsResolventSet_cesaroLogCLM_of_re_eq_zero`), Theorem 2.4 (`lchsSpectrum_cesaroLogCLM`, `spectrumCesaro`) |
| `CesaroErgodic.lean` | Section 2 | Corollary 2.5 (`not_isCompactLCHSOp_cesaroLogCLM`), Proposition 2.6 (`not_isPowerBounded_cesaroLogCLM`, `not_isMeanErgodic_cesaroLogCLM`, `not_isSupercyclic_cesaroLogCLM`, `meanergodicCesaro`) |
| `ErrataCounterexamples.lean` | Section 2 | Compiling counterexamples for the two proof-step discrepancies at `main.tex` line 327 (see `## Formalization Notes`) |
| `GeneralizedCesaro.lean` | Section 3 | `generalizedCesaroHolomorphicCLM` ($C_t$), `discreteGeneralizedCesaro`, `taylorCoeff_generalizedCesaroHolomorphicCLM`, $C_0$ and $C_1 = \mathsf{C}$, Proposition 3.1(i) (`generalizedCesaroHolomorphicEquiv`) |
| `GeneralizedCesaroCompact.lean` | Section 3 | Proposition 3.1(ii) (`generalizedCesaroWeightedInftyCLM`, `isCompactOperator_generalizedCesaroWeightedInftyCLM`, `generalizedCesaroWeightedZeroCLM`, `isCompactOperator_generalizedCesaroWeightedZeroCLM`), Proposition 3.2 (`generalizedCesaroLogCLM`) |
| `GeneralizedCesaroSpectral.lean` | Section 3 | Proposition 3.4 (`isCompactLCHSOp_generalizedCesaroLogCLM`), Proposition 3.5 (`pointSpectrum_generalizedCesaroLogCLM`, `lchsSpectrum_generalizedCesaroLogCLM`, `spectrumGeneralizedCesaroLogCLM`) |
| `GeneralizedCesaroErgodic.lean` | Section 3 | Proposition 3.7 (`isPowerBounded_generalizedCesaroLogCLM`, `isUniformlyMeanErgodic_generalizedCesaroLogCLM`, `not_isSupercyclic_generalizedCesaroLogCLM`, `meanergodicGeneralizedCesaroLogCLM`) |

## Indexing Convention Note

In `main.tex`, $\mathbb{N} = \{1, 2, \dots\}$ and $\mathbb{N}_0 = \mathbb{N} \cup \{0\}$, so the logarithmic step weights are written $v_k(z) = v(z)^k$ for $k \in \mathbb{N}$ and the eigenvalues of $\mathsf{C}$ on $H(\mathbb{D})$ are written $1/n$ for $n \in \mathbb{N}$. Following standard 0-indexed `ℕ` in Lean 4, `logWeight k` denotes $v_{k+1}(z) = v(z)^{k+1}$ for `k : ℕ` (with `logWeight 0 = logBaseWeight` equal to $v_1$), and the nonzero eigenvalues are indexed as `1 / ((n + 1 : ℕ) : ℂ)` for `n : ℕ`.

## Verification

```bash
lake build
```

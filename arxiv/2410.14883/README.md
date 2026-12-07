# Disease Incidence in a Stochastic SVIRS Model with Waning Immunity

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical model, stationary distribution, outbreak incidence recursive schemes, herd immunity criteria, and benchmark evaluations from:

- **Title**: *Disease Incidence in a Stochastic SVIRS Model with Waning Immunity*
- **Authors**: María Jesús Lopez-Herrero, Diana Taipe
- **Preprint**: [arXiv:2410.14883v3](https://arxiv.org/abs/2410.14883) (`Eurocast24LH_DT.tex`, `v1`, submitted 2024-10-18, updated 2024-12-09)
- **Root Module**: [`Papers/arxiv-2410.14883.lean`](Papers/arxiv_2410_14883/)
- **Formalization notes**: `## Formalization Notes`

## Formalization Notes

The notes below record two typographical discrepancies identified in the compiled source preprint `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`, María Jesús Lopez-Herrero and Diana Taipe, *Disease Incidence in a Stochastic SVIRS Model with Waning Immunity*), together with machine-checked Lean 4 counterexamples and the repaired recursive schemes formalized in [`IncidenceSchemes.lean`](Papers/arxiv_2410_14883/IncidenceSchemes.lean) and [`HerdImmunityAndErrata.lean`](Papers/arxiv_2410_14883/HerdImmunityAndErrata.lean).

---

### Note 1: Forcing Vector $\mathbf{d}_m^k$ in Section 3, Theorem 3.1, eq. (12)

#### Compiled Source Location
- File: `Eurocast24LH_DT.tex`, Section 3 ("Incidence of the disease during an outbreak"), Theorem 3.1, eq. (12) and accompanying definition (`arXiv:2410.14883v3`, lines 244–253).

#### Note
Theorem 3.1 states the recursive scheme
$$\mathbf{x}_i^k = -\mathbf{A}_{i,i}^{-1} \sum_{m=1}^{i} \left(\prod_{j=m}^{i-1} \mathbf{A}_{j+1,j} (-\mathbf{A}_{j,j}^{-1})\right) \mathbf{d}_m^k, \quad 1 \le i \le N,$$
and defines the forcing vector $\mathbf{d}_m^k$ as
$$\mathbf{d}_m^k = -(1 - \delta_{i,N}) \mathbf{A}_{m,m+1}^{-1} \mathbf{x}_{m+1}^{k-1}, \quad 1 \le m \le N.$$
This printed definition has two issues relative to the paper's own first-step system in eq. (15) (lines 274–276):
1. **Non-invertibility of rectangular off-diagonal blocks $\mathbf{A}_{m,m+1}$**: For $1 \le m \le N - 1$, level $\mathcal{S}(m)$ has $c_m = \binom{N - m + 2}{2}$ states while level $\mathcal{S}(m+1)$ has $c_{m+1} = \binom{N - m + 1}{2}$ states, so $c_m - c_{m+1} = N - m + 1 \ge 2 > 0$. Thus $\mathbf{A}_{m,m+1}$ is strictly rectangular (and has an identically zero row at state $(m, 0, 0)$ since no infection transition $a_1$ or $a_2$ is available when $s = v = 0$), so $\mathbf{A}_{m,m+1}^{-1}$ does not exist.
2. **Sign and Kronecker cutoff index**: In the paper's own first-step derivation, eq. (15) reads
   $$-\mathbf{A}_{i,i-1} \mathbf{x}_{i-1}^k - \mathbf{A}_{i,i} \mathbf{x}_i^k = (1 - \delta_{i,N}) \mathbf{A}_{i,i+1} \mathbf{x}_{i+1}^{k-1}, \quad 1 \le i \le N.$$
   Comparing this directly with $-\mathbf{A}_{i,i-1} \mathbf{x}_{i-1}^k - \mathbf{A}_{i,i} \mathbf{x}_i^k = \mathbf{d}_i^k$ in line 279 shows that $\mathbf{A}_{m,m+1}$ is not inverted, the sign is $+1$ rather than $-1$, and the Kronecker delta cutoff uses the summation index $m$ rather than the outer level index $i$:
   $$\mathbf{d}_m^k = (1 - \delta_{m,N}) \mathbf{A}_{m,m+1} \mathbf{x}_{m+1}^{k-1}, \quad 1 \le m \le N.$$
   Even after replacing $\mathbf{A}_{m,m+1}^{-1}$ by $\mathbf{A}_{m,m+1}$, retaining the literal forcing $\mathbf{d}_m^{k,\mathrm{lit}} = -(1 - \delta_{i,N}) \mathbf{A}_{m,m+1} \mathbf{x}_{m+1}^{k-1}$ makes $\mathbf{d}_m^{1,\mathrm{lit}} = \mathbf{0}$ for all $m$ when $i = N$, giving $0$ at $(N = 2, i = 2, k = 1)$ instead of $1/5$, and giving $-2/5$ at $(N = 2, i = 1, k = 1)$ on state $(1, 1, 0)$ instead of $2/5$.

#### Lean Counterexamples and Repaired Formalization
- **Counterexamples (`HerdImmunityAndErrata.lean`)**:
  - `Papers.arxiv_2410_14883.erratum1_levelBlock_upper_not_square`: proves for $N = 2$ and `default : SVIRSRates` ($\beta = \gamma = \varepsilon = \rho = \theta = 1$, $h = 0$) that `levelBlock 2 default 1 2` is $3 \times 1$ and admits no right inverse `R` with `levelBlock 2 default 1 2 * R = 1`.
  - `Papers.arxiv_2410_14883.erratum1_unrepaired_formula_false`: proves for $N = 2$, `default : SVIRSRates`, and any uniformization rate $\Lambda$ dominating all sojourn rates that `unrepairedTailVec 2 default Λ hbound 2 1 ⟨0, 0, _⟩ = 0` whereas `outbreakTailProb 2 default Λ hbound ⟨2, 0, 0, _⟩ 1 = 1 / 5`, and `unrepairedTailVec 2 default Λ hbound 1 1 ⟨1, 0, _⟩ = -2 / 5` whereas `outbreakTailProb 2 default Λ hbound ⟨1, 1, 0, _⟩ 1 = 2 / 5`.
- **Amended declarations (`IncidenceSchemes.lean`)**:
  - `Papers.arxiv_2410_14883.tailForcingVec`: $\mathbf{d}_m^k = (1 - \delta_{m,N}) \mathbf{A}_{m,m+1} \mathbf{x}_{m+1}^{k-1}$.
  - `Papers.arxiv_2410_14883.tailProbScheme`, `Papers.arxiv_2410_14883.outbreakTailLevelVec_eq_tailProbScheme`, and `Papers.arxiv_2410_14883.outbreakTailProb_eq_tailProbScheme`: prove exact agreement between `outbreakTailProb` and the repaired recursive scheme for all $N$, valid rate tuples, $k \ge 0$, and $0 \le i \le N$.

---

### Note 2: Schur-Complement Diagonal Block $\mathbf{B}_{i,i}$ in Section 3, Theorem 3.2

#### Compiled Source Location
- File: `Eurocast24LH_DT.tex`, Section 3 ("Incidence of the disease during an outbreak"), Theorem 3.2, unnumbered display following eq. (19) (`arXiv:2410.14883v3`, lines 300–305).

#### Note
Theorem 3.2 states the backward-substitution equations
$$\mathbf{m}_N^k = -\mathbf{B}_{N,N}^{-1} \mathbf{C}_N^k, \qquad \mathbf{m}_i^k = -\mathbf{B}_{i,i}^{-1} (\mathbf{A}_{i,i+1} \mathbf{m}_{i+1}^k + \mathbf{C}_i^k), \quad 1 \le i \le N - 1,$$
and prints the recurrence for $\mathbf{B}_{i,i}$ and $\mathbf{C}_i^k$ as
$$\mathbf{B}_{i,i} = \delta_{1,i} \mathbf{A}_{1,1} + (1 - \delta_{1,i})(\mathbf{D}_i^k - \mathbf{A}_{i,i-1} \mathbf{B}_{i-1,i-1}^{-1} \mathbf{A}_{i-1,i}),$$
$$\mathbf{C}_i^k = \delta_{1,i} \mathbf{D}_1^k + (1 - \delta_{1,i})(\mathbf{D}_i^k - \mathbf{A}_{i,i-1} \mathbf{B}_{i-1,i-1}^{-1} \mathbf{C}_{i-1}^k),$$
where $\mathbf{D}_i^k = (1 - \delta_{i,N}) k \mathbf{A}_{i,i+1} \mathbf{m}_{i+1}^{k-1}$ for $1 \le i \le N$.
1. **Type/dimension mismatch for $2 \le i \le N - 1$**: $\mathbf{D}_i^k \in \mathbb{R}^{c_i}$ is a $c_i$-dimensional column vector, whereas $\mathbf{A}_{i,i-1} \mathbf{B}_{i-1,i-1}^{-1} \mathbf{A}_{i-1,i} \in \mathbb{R}^{c_i \times c_i}$ is a square matrix of order $c_i = \binom{N - i + 2}{2} > 1$.
2. **Incorrect top-level value at $i = N$**: Even for $i = N$, where $c_N = \binom{2}{2} = 1$ (so vectors and $1 \times 1$ matrices have identical dimensions) and $\mathbf{D}_N^k = 0$, the printed formula sets $\mathbf{B}_{N,N} = -\mathbf{A}_{N,N-1} \mathbf{B}_{N-1,N-1}^{-1} \mathbf{A}_{N-1,N}$, omitting $\mathbf{A}_{N,N}$. Eliminating $\mathbf{m}_{i-1}^k = -\mathbf{B}_{i-1,i-1}^{-1}(\mathbf{A}_{i-1,i} \mathbf{m}_i^k + \mathbf{C}_{i-1}^k)$ from the paper's own first-step matrix eq. (21) (lines 342–347),
   $$-\mathbf{A}_{i,i-1} \mathbf{m}_{i-1}^k - \mathbf{A}_{i,i} \mathbf{m}_i^k - (1 - \delta_{i,N}) \mathbf{A}_{i,i+1} \mathbf{m}_{i+1}^k = \mathbf{D}_i^k,$$
   yields $-\mathbf{B}_{i,i} \mathbf{m}_i^k - (1 - \delta_{i,N}) \mathbf{A}_{i,i+1} \mathbf{m}_{i+1}^k = \mathbf{C}_i^k$ with the $k$-independent Schur complement
   $$\mathbf{B}_{i,i} = \delta_{1,i} \mathbf{A}_{1,1} + (1 - \delta_{1,i})\bigl(\mathbf{A}_{i,i} - \mathbf{A}_{i,i-1} \mathbf{B}_{i-1,i-1}^{-1} \mathbf{A}_{i-1,i}\bigr),$$
   replacing the forcing vector $\mathbf{D}_i^k$ by the diagonal generator block $\mathbf{A}_{i,i}$. At $(N = 2, i = 2, k = 1)$ on `default : SVIRSRates`, using $\mathbf{D}_2^1 = 0$ gives $B_{2,2}^{\mathrm{lit}} = 2/5$ instead of $-8/5$ and top-level moment $-1$ instead of $1/4$.

#### Lean Counterexample and Repaired Formalization
- **Counterexample (`HerdImmunityAndErrata.lean`)**:
  - `Papers.arxiv_2410_14883.erratum2_unrepaired_schur_false`: proves for $N = 2$, `default : SVIRSRates`, $i = 2$, $k = 1$, and any valid uniformization rate $\Lambda$ that at the unique level-$2$ state $y_0 = (2, 0, 0)$, `unrepairedSchurTopBlock default y₀ y₀ = 2 / 5` whereas `schurDiagBlock 2 default 2 y₀ y₀ = -8 / 5`, and substituting `unrepairedSchurTopBlock default` into $-\mathbf{B}_{2,2}^{-1} \mathbf{C}_2^1$ yields `-1` whereas `outbreakFactorialMoment 2 default Λ hbound ⟨2, 0, 0, _⟩ 1 = 1 / 4`.
- **Amended declarations (`GeneratorBlocks.lean`, `IncidenceSchemes.lean`)**:
  - `Papers.arxiv_2410_14883.schurDiagBlock` and `Papers.arxiv_2410_14883.isUnit_schurDiagBlock` (`GeneratorBlocks.lean`).
  - `Papers.arxiv_2410_14883.momentElimVec`, `Papers.arxiv_2410_14883.factorialMomentScheme`, `Papers.arxiv_2410_14883.outbreakMomentLevelVec_forward_elim`, `Papers.arxiv_2410_14883.outbreakMomentLevelVec_eq_factorialMomentScheme`, and `Papers.arxiv_2410_14883.outbreakFactorialMoment_eq_factorialMomentScheme` (`IncidenceSchemes.lean`).

## Source & Attribution

- **Title**: *Disease Incidence in a Stochastic SVIRS Model with Waning Immunity*
- **Author(s)**: María Jesús Lopez-Herrero, Diana Taipe
- **Copyright**: Copyright © 2024 María Jesús Lopez-Herrero, Diana Taipe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14883 (`arXiv:2410.14883v3`); arXiv q-bio.PE (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

All formalizable mathematical definitions, lemmas, and theorems in `Eurocast24LH_DT.tex` (`arXiv:2410.14883v3`, Sections 1–4 and Appendix) are formalized in Lean 4 (`v4.36.0`) and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s, zero custom axioms, and zero imported external pillar axioms.

- **Covered**:
  - **Sections 1–2 (`Model.lean`, `Stationary.lean`)**: Continuous-time Markov chain (CTMC) state space $\mathcal{S} = \{(i, s, v) : i + s + v \le N\}$ of cardinality $\binom{N+3}{3}$, recovered compartment $r = N - (i + s + v)$, six elementary jump events $a_1$–$a_6$, sojourn rates $q_{(i,s,v)}$, conservative infinitesimal generator $\mathbf{Q}$, pathogen-free absorbing set $\mathcal{S}_A = \{(0, s, N - s) : 0 \le s \le N\}$, transient set $\mathcal{S}_T$, stationary binomial law $p_s = \binom{N}{s} \bigl(\frac{\theta}{\theta+\rho}\bigr)^s \bigl(\frac{\rho}{\theta+\rho}\bigr)^{N-s}$, detailed balance, CTMC unichain ergodicity, and continuous-time convergence $\lim_{t \to \infty} \mathbb{P}(I(t)=i, S(t)=s, V(t)=v)$ in total variation and entrywise.
  - **Section 3 & Appendix (`GeneratorBlocks.lean`, `OutbreakProcess.lean`, `IncidenceSchemes.lean`)**: Stratification $\mathcal{S} = \bigcup_{i=0}^N \mathcal{S}(i)$ and sub-level stratification $\mathcal{S}(i) = \bigcup_{s=0}^{N-i} l(i, s)$, block-tridiagonal generator decomposition $\mathbf{A}_{i,j}$ and sub-level blocks $\mathbf{B}_{i,i'}(s,s')$, strict row diagonal dominance and M-matrix inverse nonnegativity of $-\mathbf{A}_{i,i}$ and of the repaired Schur complements $\mathbf{B}_{i,i}$, Taussky invertibility of the coupled infectious-level operator for $|z| \le 1$, uniformized Markov chain path law, almost-sure finiteness and polynomial moment integrability of the outbreak hitting time, auxiliary new-infection counting variables $L_{(i,s,v)}$, probability mass functions $y_{(i,s,v)}^j$, tail probabilities $x_{(i,s,v)}^k$, probability generating functions $\varphi_{(i,s,v)}(z)$, factorial moments $m_{(i,s,v)}^k$, first-step linear systems, analyticity of $\varphi_{(i,s,v)}$ at $z = 1$ with $m_{(i,s,v)}^k = \varphi_{(i,s,v)}^{(k)}(1)$, repaired recursive schemes for tail probabilities (repaired Theorem 3.1) and factorial moments (repaired Theorem 3.2), total outbreak incidence (`totalOutbreakInfections := 1 + outbreakNewInfections`, representing $L = 1 + L_{(1,s_0,v_0)}$ specifically for single-index initial states $(1, s_0, v_0)$ with `(w 0).i = 1`) with $\mathbb{P}(L \ge k) = x_{(1,s_0,v_0)}^{k-1}$, $\mathbb{E}[L] = 1 + m_{(1,s_0,v_0)}^1$, and $\mathrm{Var}[L] = m_{(1,s_0,v_0)}^2 + m_{(1,s_0,v_0)}^1 - (m_{(1,s_0,v_0)}^1)^2$, and invariance of outbreak distributions, PGFs, and moments under the uniformization rate $\Lambda$.
  - **Section 4 & Formalization notes (`HerdImmunityAndErrata.lean`)**: Stationary binomial distribution $\mathrm{Binomial}(N, \rho / (\rho + \theta))$ and stationary expectation $\mathbb{E}[V] = N \frac{\rho / \theta}{1 + \rho / \theta}$ of the vaccinated compartment, deterministic basic reproduction number $R_0 = \beta / (N \gamma)$, control reproduction number $R_c = R_0 (1 - (1 - h) f)$, critical vaccination coverage $f > (R_0 - 1) / (R_0 (1 - h))$, booster vaccination rate criterion $\rho \ge \frac{v_c}{N - v_c} \theta$, exact rational verification of all nine parameter pairs in Table 2 at $N = 100$, exact rational benchmark evaluations at $N = 2$ on `default : SVIRSRates`, and compiling counterexamples to two literal un-repaired recursive formulas in Section 3.
- **Not formalized as numerical floating-point tables**: The floating-point numerical plots and rounded decimal entries of Figure 2 and Table 3 in Section 4 are not re-executed as floating-point runs; instead, the exact recursive schemes (`tailProbScheme`, `factorialMomentScheme`), mean/variance identities (`totalOutbreakMean_eq_one_add`, `totalOutbreakVar_eq`), and exact rational Table 2 thresholds (`section4_table2_thresholds`) are proved in Lean, together with non-vacuity witnesses at $N = 2$ and $N = 100$.

## Module Structure & Source Correspondence

| Module | Lines | Source Section (`Eurocast24LH_DT.tex`) | Key Declarations |
|:--- |:---: |:--- |:--- |
| [`Model.lean`](Papers/arxiv_2410_14883/Model.lean) | 837 | Sections 1–2, Table 1, eq. `(1)`, Appendix | `SVIRSState`, `SVIRSRates`, `SVIRSEvent`, `sojournRate`, `svirsGenerator`, `isMarkovGenerator_svirsGenerator`, `absorbingSet`, `transientSet`, `SVIRSLevel`, `SVIRSSubLevel`, `card_svirsState`, `card_svirsLevel` |
| [`Stationary.lean`](Papers/arxiv_2410_14883/Stationary.lean) | 677 | Section 2.1 ("Long term behavior") | `stationarySusceptibleProb`, `stationaryDist`, `isProbDist_stationaryDist`, `detailedBalance_stationaryDist`, `stationaryDist_vecMul_svirsGenerator`, `isUnichain_uniformizedChain_svirsGenerator`, `existsUnique_stationaryDist_svirsGenerator`, `tendsto_tvDistVec_exp_smul_svirsGenerator`, `tendsto_ctmc_stateProb_svirsGenerator` |
| [`GeneratorBlocks.lean`](Papers/arxiv_2410_14883/GeneratorBlocks.lean) | 1469 | Sections 2–3, eqs. `(2)`, `(15)`, `(20)`–`(21)`, Appendix | `levelToState`, `subLevelToLevel`, `levelBlock`, `subLevelBlockLower`, `subLevelBlockDiagSub`, `subLevelBlockDiag`, `subLevelBlockDiagAdd`, `subLevelBlockUpperSub`, `subLevelBlockUpperSame`, `isStrictlyRowDiagDominant_neg_levelBlock`, `isEntrywiseNonneg_inv_neg_levelBlock`, `schurDiagBlock`, `isUnit_schurDiagBlock`, `infectiousSystemMatrix`, `isUnit_infectiousSystemMatrix` |
| [`OutbreakProcess.lean`](Papers/arxiv_2410_14883/OutbreakProcess.lean) | 1487 | Section 3, eqs. `(3)`–`(9)`, `(13)`–`(14)`, `(20)`–`(21)` | `svirsUnifKernel`, `outbreakHittingTime`, `integrable_pow_outbreakHittingTime`, `outbreakNewInfections`, `outbreakMassProb`, `outbreakTailProb`, `outbreakPGF`, `outbreakFactorialMoment`, `outbreakTailProb_firstStep`, `outbreakPGF_firstStep`, `outbreakFactorialMoment_firstStep`, `analyticAt_outbreakPGF_one`, `outbreakFactorialMoment_eq_iteratedDeriv_outbreakPGF` |
| [`IncidenceSchemes.lean`](Papers/arxiv_2410_14883/IncidenceSchemes.lean) | 1374 | Section 3, eqs. `(3)`–`(21)`, Theorem 3.1 & Theorem 3.2 | `outbreakTailLevelVec`, `outbreakMomentLevelVec`, `tailForcingVec`, `tailProd`, `tailProbScheme`, `outbreakTailLevelVec_eq_tailProbScheme`, `tailProbScheme_nonneg`, `outbreakTailProb_eq_of_lt`, `momentElimVec`, `factorialMomentScheme`, `outbreakMomentLevelVec_forward_elim`, `outbreakMomentLevelVec_eq_factorialMomentScheme`, `outbreakFactorialMoment_eq_of_lt`, `outbreakPGF_eq_of_lt`, `totalOutbreakInfections`, `totalOutbreakTailProb_eq`, `totalOutbreakMassProb_eq`, `totalOutbreakMean_eq_one_add`, `totalOutbreakVar_eq`, `totalOutbreakSD`, `benchmark_incidenceSchemes_witness` |
| [`HerdImmunityAndErrata.lean`](Papers/arxiv_2410_14883/HerdImmunityAndErrata.lean) | 907 | Section 4, Table 2, Section 3 formalization notes | `vaccinatedSuccessProb`, `stationaryMeasure`, `hasLaw_v_stationaryMeasure`, `tendsto_ctmc_vaccinated_marginal`, `stationaryExpectedVaccinated_eq_div`, `deterministicR0`, `controlReproductionNumber`, `herdImmunityCriticalCoverage`, `controlReproductionNumber_lt_one_iff`, `boosterVaccinationCriterion_iff`, `herdImmunity_and_boosterCriterion`, `section4_table2_thresholds`, `outbreakTailProb_fin_two_default`, `outbreakFactorialMoment_fin_two_default`, `schurDiagBlock_fin_two_default`, `erratum1_levelBlock_upper_not_square`, `erratum1_unrepaired_formula_false`, `erratum2_unrepaired_schur_false` |

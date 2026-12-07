# Further Study on MacMahon-Type Sums of Divisors (`arXiv:2409.20400v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`) formalization of Tewodros Amdeberhan, George E. Andrews, and Roberto
Tauraso, *Further study on MacMahon-type sums of divisors*, proving all formalizable definitions,
lemmas, propositions, theorems, corollaries, and examples from `main.tex`
(`arXiv:2409.20400v1`) under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Further study on MacMahon-type sums of divisors*
- **Author(s)**: Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso
- **Copyright**: Copyright © 2024 Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.20400 (`arXiv:2409.20400v1`); DOI: https://doi.org/10.1007/s40993-024-00611-9; Research in Number Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Notes

- **Unconditional scope**: Every declaration in `Papers/arxiv_2409_20400/` and its supporting
  `PaperLib` modules relies strictly on **standard Lean axioms** (`propext`, `Classical.choice`,
  `Quot.sound`). No external axiomatized theorems or open-conjecture hypotheses are used: both
  Jacobi's triple product and the Jordan–Kronecker bilateral Lambert series identity (`Gasper–Rahman
  Eq. (5.2.1)` at $b = c q$), as well as level-one quasimodularity of $U_t(-2, q)$ (Andrews–Rose),
  level-$2$ quasimodularity of $U_t(2, q)$, Eichler–Zagier rational specialization of Jacobi forms,
  and mixed-weight quasimodularity of $U_t(a, q)$ on $\Gamma_1(N_a) \supseteq \Gamma_1(12)
  \supseteq \Gamma_1(24)$ for $a \in \{-1, 0, 1\}$, are proved completely.
- **Discrepancies & repairs**: Nine statements/formulas in `arXiv:2409.20400v1` do not hold verbatim
  (including the Remark 8.1 $\Gamma_0(24)$ parity obstruction). Each has a compiling counterexample
  and a proved sharp repair; see [Formalization Notes](#formalization-notes).
- **Clarifying notes on definitions & appendices**:
  - In Section 8 (Definition 8.1, `main.tex` line 621), the formalization reuses
    `JacobiModular.JacobiForm` (`PaperLib.NumberTheory.ModularMaassL.SiegelJacobiHilbertBianchi.Jacobi`)
    for the general-level cusp expansion with cusp width $h \ge 1$ ($q_h = e^{2\pi i \tau / h}$ and
    $h r^2 \le 4 m n$), specializing via `HasUnitWidthFourierExpansion` and
    `IsJacobiFormUnitWidth` when $h = 1$.
  - In Section 4 (`main.tex` lines 312, 317, 325, 327), minor prose typos write $P_2$ for $P_0$ and
    swap $P_0$/$P_1$ or congruence signs inside proof sentences; the combinatorial bijection,
    exceptional divisor count $\sigma(n/3)$, and Example 4.1 ($n = 9$) are formalized cleanly.
  - In Section 6.2 (`main.tex` line 500), the proof of Corollary 6.1 inadvertently cross-references
    the label of Corollary 6.1 as "Theorem 6.1", referring to the unlabelled Theorem 6.1
    immediately preceding Corollary 6.1.
  - In Appendix 1 (Example 9.2, `main.tex` lines 721–735), the authors omit the explicit symbolic
    rational WZ certificate $R(n, k)$; the exact modulo-$3$ closed form of the binomial sum is
    proved cleanly in `CyclotomicChebyshev.lean` via Riordan power series (Example 10.1).

## Module Map

### Paper Modules (`Papers/arxiv_2409_20400/`, `namespace Papers.arxiv_2409_20400`)

- `Papers/arxiv_2409_20400.lean`: Root umbrella re-exporting all 18 modules.
- `Defs.lean`: Cyclotomic parameter set $\{-2, -1, 0, 1, 2\}$, `StrictPosTuple`, formal MacMahon
  power series $U_t(a, X)$ and coefficients $\mathrm{MO}(a, t; n)$, analytic series and infinite
  products on $\|q\| < 1$, upper half-plane lifts `macMahonUpper`, mixed-weight quasimodular
  submodules `mixedQuasiModularSubmodule`, level-one algebra isomorphism
  $\mathbb{C}[E_2, E_4, E_6] \simeq \widetilde{M}(\mathrm{SL}_2(\mathbb{Z}))$, and $\partial_{E_2}$
  derivation `quasiModularDerivE2`.
- `JacobiForm.lean`: Unit-cusp-width refinement (`HasUnitWidthFourierExpansion`,
  `IsJacobiFormUnitWidth`) of `JacobiModular.JacobiForm`, nonzero level-one $E_8$ theta benchmark
  `e8JacobiForm` / `e8JacobiTheta` ($E_{4,1}$), counterexample to the missing-$2\pi i$
  specialization in Theorem 8.2, and repaired Eichler–Zagier rational specialization Theorem 8.2.
- `ChebyshevIdentities.lean`: Modified Chebyshev polynomials $to_n(x)$, Riordan identity,
  hypergeometric expansions (Equations (4), (6), (7), (9)), $a = \pm 2$ specializations, Moriarty's
  identity, and WZ telescoping proof (Example 9.1).
- `CyclotomicChebyshev.lean`: $a = 0, 1$ Chebyshev specializations, `invCyclotomicCubeCoeff`
  (Example 9.2, Example 10.1), `macMahonChebyshevSeq` ($f_t(n)$), and Proposition 7.1(a) disproof
  and repair.
- `TwoPartPartitions.lean`: Section 4 combinatorial proof of Theorem 1.1 on `Nat.Partition n`
  ($P_0(n)$, $P_1(n)$, bijection, $(2d)^{f_1} d^{f_2}$ complement, Equation (8), and Example 4.1 at
  $n = 9$).
- `PowerSums.lean`: Section 6 power-sum series $H_r(a, q)$, logarithmic generating identity
  $-\log F(-x; a, q) = \sum_{r \ge 1} H_r(a, q) x^r / r$, and Newton–Girard recurrences.
- `QuasiModularNegTwo.lean`: Section 6.1 ($a = -2$) Lambert moments $\mathbf{S}_j$, umbral identity
  (Equation (12)), Andrews–Rose level-one quasimodularity, and Proposition 6.1 disproof and repair.
- `ChebyshevGenerating.lean`: Section 2 Andrews–Rose generating identities (Equation (3), line 136
  disproof/repair) and core bivariate generating identity (Theorem 2.1, Equation (5)).
- `PentagonalDivisibility.lean`: Theorem 2.2, Lemma 3.1, analytic proof of Theorem 1.1, and
  Theorem 3.1.
- `CombinedSetup.lean`: Section 5 closed forms for all $a \in \{-2, -1, 0, 1, 2\}$ (with line 397
  disproof/repair), Example 7.1(2,3), and Proposition 7.1(b) disproof/repair.
- `PosTwoUmbral.lean`: Section 6.2 triangular series $A_t, B, C$, umbral polynomials $T_t$,
  Lemma 6.1, and Lemma 6.2.
- `QuasiModularPosTwo.lean`: Section 6.2 quotient bridge, Theorem 6.1 differential-difference
  equation, Corollary 6.1 on $\Gamma_0(2)$, and level-one non-membership sharpness.
- `ThetaIdentities.lean`: Section 7 $\theta_2, \theta_3$, Jacobi two-squares identity for $U_1(0, q)$,
  mod-$3$ Lambert and pentagonal log-derivative formulas for $U_1(1, q)$, and cubic theta quotient
  for $U_1(-1, q)$.
- `ThetaAltFormulas.lean`: Section 7 odd/even cancellation, line 551 bilateral sum evaluation and
  disproof, $U_1(1, q^4)$ formula, $\Gamma_1(4)$ weight-$1$ modularity of $U_1(0, q)$, $A_2$ parity
  split, and $U_1(-1, q) - U_1(1, q) = 2 U_1(1, q^2)$.
- `ThetaBaseCases.lean`: Hirschhorn's $A_2$ identity (with line 568 disproof/repair), Lemma 7.1(2,3),
  $\Gamma_1(3)$ and $\Gamma_1(6)$ weight-$1$ modularity, and Example 7.1(1).
- `CyclotomicThetaEta.lean`: Section 8 half-index Jacobi theta $\vartheta_{1/2}$, iterated heat
  equation, cyclotomic denominator $\eta$-quotients, and generating quotient for $a \in \{-1, 0, 1\}$.
- `CyclotomicTaylor.lean`: Section 8 half-binomial convolutions, Taylor-jet extraction, and
  pure-weight quasimodularity of normalized theta Taylor ratios at $z_a \in \{1/6, 1/3, 1/4\}$.
- `QuasiModularCyclotomic.lean`: Section 8 Theorem 8.3 on $\Gamma_1(N_a)$, $\Gamma_1(12)$, and
  $\Gamma_1(24)$, Remark 8.1 $\Gamma_0(24)$ parity obstruction, and the unified all-parameter
  quasimodularity theorem for all $a \in \{-2, -1, 0, 1, 2\}$.

### Supporting Reusable `PaperLib` Modules

- `PaperLib/NumberTheory/ModularForms/JacobiTheta/TripleProductExt.lean`: Jacobi's triple product
  identity on $\mathbb{H}$ and $\|q\| < 1$, Euler's pentagonal number theorem, Gauss's triangular
  series identity, and $\theta_3$ product expansion.
- `PaperLib/NumberTheory/ModularForms/JacobiTheta/JordanKronecker.lean`: Jordan–Kronecker
  bilateral Lambert series identity (`Gasper–Rahman Eq. (5.2.1)` at $b = c q$) and bilateral
  difference corollary on the annulus $\|q\| < \|t\| < \|q\|^{-1}$.

## Source-to-Lean Correspondence

| Paper Location (`main.tex`) | Mathematical Result | Lean Declaration(s) |
| :--- | :--- | :--- |
| Sec. 1, Eq. (1) (L105–110) | Definition of $U_t(a,q)$, $\mathrm{MO}(a,t;n)$, roots of unity $a \in \{-2,-1,0,1,2\}$ | `macMahonPowerSeries`, `macMahonCoeff`, `macMahonSeries`, `forall_isRootOfUnity_quad_iff_mem_macMahonParamSet` (`Defs.lean`) |
| Sec. 1, Thm. 1.1 & Eq. (2) (L116–120) | $U_2(1,q) = \sum_{n \ge 1} q^{3n}/(1-q^{3n})^2$ | `macMahonSeries_one_two_analytic` (`PentagonalDivisibility.lean`), `macMahonSeries_one_two`, `macMahonUpper_one_two` (`TwoPartPartitions.lean`) |
| Sec. 2, Eq. (3) (L134–149) | Andrews–Rose Chebyshev identity (line 136 discrepancy repaired) | `andrews_rose_chebyshev_T_eq_tsum_macMahonSeries`, `tsum_modifiedChebyshev_triangular_eq_tsum_macMahonSeries`, `not_forall_andrews_rose_verbatim` (`ChebyshevGenerating.lean`) |
| Sec. 2, Thm. 2.1 & Eq. (5) (L152–168) | Bivariate generating identity for $\sum_{t \ge 0} U_t(a,q) x^t$ | `tsum_macMahonSeries_mul_pow_eq_tsum_modifiedChebyshev`, `macMahonSeries_eq_tprod_inv_mul_tsum_coeff_modifiedChebyshev` (`ChebyshevGenerating.lean`) |
| Sec. 2, Thm. 2.2 (L173–180) | $\mathrm{MO}(1, t; 3n + 2) = 0$ | `macMahonCoeff_one_three_mul_add_two` (`PentagonalDivisibility.lean`) |
| Sec. 3, Lem. 3.1 (L189–206) | Pentagonal numerator identity for $\sum_{n \ge 1} q^{3n}/(1-q^{3n})^2$ | `tsum_pow_three_div_one_sub_sq_eq_inv_tprod_mul_pentagonal` (`PentagonalDivisibility.lean`) |
| Sec. 3, Thm. 3.1 (L245–267) | $\mathrm{MO}(1, 3; 3n + 1) \equiv 0 \pmod{3}$ | `dvd_macMahonCoeff_one_three_three_mul_add_one` (`PentagonalDivisibility.lean`) |
| Sec. 4, Eq. (8) (L275–349) | Combinatorial bijection $P_0(n) - P_1(n) = \sigma(n/3)$ or $0$ | `twoPartModThreeInj`, `twoPartSameModThreeCount_sub_diff`, `macMahonCoeff_one_two_eq_twoPartCount_sub` (`TwoPartPartitions.lean`) |
| Sec. 4, Ex. 4.1 (L351–358) | $n = 9$ partition counts & explicit bijection table | `twoPartDiffModThreeCount_nine`, `twoPartSameModThreeCount_nine`, `twoPartModThreeInj_nine_examples` (`TwoPartPartitions.lean`) |
| Sec. 5, Eqs. (9)–(11) (L362–405) | Combined setup & closed forms for $a \in \{-2, 2, -1, 1, 0\}$ (line 397 discrepancy repaired) | `macMahonSeries_neg_two`, `macMahonSeries_two`, `macMahonSeries_neg_one`, `macMahonSeries_one_eq_inv_tprod_mul_tsum`, `macMahonSeries_zero_param`, `not_forall_macMahonSeries_one_verbatim` (`CombinedSetup.lean`) |
| Sec. 6.1, Eq. (12) & Prop. 6.1 (L418–445) | Umbral expansion $(2r-1)! H_r(-2)$, $a=-2$ quasimodularity, $\partial_{E_2} U_t(-2)$ (Prop. 6.1 discrepancy repaired) | `factorial_mul_macMahonPowerSumUpper_neg_two`, `macMahonUpper_neg_two_mem_mixedQuasiModularSubmodule`, `quasiModularDerivE2_macMahonUpper_neg_two`, `not_forall_quasiModularDerivE2_macMahonUpper_neg_two_verbatim` (`QuasiModularNegTwo.lean`) |
| Sec. 6.2, Lem. 6.1–6.2 (L451–471) | Differential/umbral identities for $A_t, B, C, T_t$ | `iterate_add_eight_smul_deriv_gaussTriangularUpper`, `posTwoFactorialUpper_eq_sum_oddTriangularUpper`, `posTwoFactorialUpper_eq_eight_deriv_sub` (`PosTwoUmbral.lean`) |
| Sec. 6.2, Thm. 6.1 & Cor. 6.1 (L473–501) | $a = 2$ differential-difference equation & $U_t(2, q) \in \widetilde{M}_{\le 2t}(\Gamma_0(2))$ | `macMahonUpper_two_recurrence`, `macMahonUpper_two_mem_mixedQuasiModularSubmodule`, `macMahonUpper_two_one_notMem_range_evalE₂E₄E₆` (`QuasiModularPosTwo.lean`) |
| Sec. 7, $t = 1$ identities (L513–558) | $U_1(0,q)$, $U_1(1,q)$, $U_1(-1,q)$, $U_1(1,q^4)$ (line 551 discrepancy repaired) | `macMahonSeries_zero_one`, `macMahonSeries_one_one_eq_pentagonal_logDeriv`, `macMahonSeries_neg_one_one_eq_cubic_theta` (`ThetaIdentities.lean`); `tsum_int_alt_eq_one_third_cubic_theta`, `macMahonSeries_one_one_pow_four`, `not_forall_line551_bilateral_verbatim` (`ThetaAltFormulas.lean`) |
| Sec. 7, Lem. 7.1 (L560–579) | Theta formulas for $U_1(0,q)$, $U_1(1,q)$, $U_1(-1,q)$ & Hirschhorn's identity (line 568 discrepancy repaired) | `a2ThetaSeries_eq_one_add_six_mul_macMahonSeries`, `not_forall_hirschhorn_verbatim`, `macMahonSeries_one_one_eq_theta`, `macMahonSeries_neg_one_one_eq_theta`, `macMahonUpper_one_one_mem_mixedQuasiModularSubmodule`, `macMahonUpper_neg_one_one_mem_mixedQuasiModularSubmodule` (`ThetaBaseCases.lean`); `macMahonUpper_zero_one_mem_mixedQuasiModularSubmodule` (`ThetaAltFormulas.lean`) |
| Sec. 7, Ex. 7.1 (L581–587) | $\theta_3(q)\theta_3(q^3)$, $U_2(1,q) = (1-E_2(q^3))/24$, bilateral $U_1(0,q)$ | `thetaThreeSeries_mul_cube` (`ThetaBaseCases.lean`); `macMahonUpper_one_two_eq_sub_E2_div`, `macMahonSeries_zero_one_eq_bilateral` (`CombinedSetup.lean`) |
| Sec. 7, Prop. 7.1 (L589–597) | Shifted Chebyshev recurrence and series identity (both parts repaired) | `macMahonChebyshevSeq_recurrence`, `not_forall_macMahonChebyshevSeq_verbatim_recurrence` (`CyclotomicChebyshev.lean`); `inv_tprod_mul_tsum_macMahonChebyshevSeq_pred`, `not_forall_prop71_verbatim` (`CombinedSetup.lean`) |
| Sec. 8, Def. 8.1 & Thm. 8.2 (L606–635) | Jacobi forms & rational elliptic specialization (line 633 discrepancy repaired) | `JacobiModular.JacobiForm`, `HasUnitWidthFourierExpansion`, `IsJacobiFormUnitWidth`, `exists_modularForm_jacobiSpecialization`, `not_forall_jacobi_specialization_missing_two_pi_I` (`JacobiForm.lean`) |
| Sec. 8, Thm. 8.3 (L641–691) | $U_t(a, q) \in \widetilde{M}_{\le t}(\Gamma_1(N_a))$ for $a \in \{-1,0,1\}$ | `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic`, `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve`, `exists_isCongruenceSubgroup_macMahonUpper_mem_mixedQuasiModularSubmodule` (`QuasiModularCyclotomic.lean`) |
| Sec. 8, Rem. 8.1 (L694–695) | Parity obstruction on $\Gamma_0(24)$ and repair to $\Gamma_1(12)/\Gamma_1(24)$ | `macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0`, `not_forall_macMahonUpper_mem_mixedQuasiModularSubmodule_gamma0_twentyFour`, `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour` (`QuasiModularCyclotomic.lean`) |
| Sec. 1–8 Unified | $U_t(a,q)$ quasimodular for every $a \in \{-2,-1,0,1,2\}$ | `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_macMahonParamSet`, `macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve_of_mem_macMahonParamSet` (`QuasiModularCyclotomic.lean`) |
| Sec. 9, Ex. 9.1–9.2 (L705–735) | Moriarty WZ telescoping proof & modulo-$3$ cubic identity | `moriartyWZCert_eq_mul_moriartyWZTerm`, `moriarty_identity` (`ChebyshevIdentities.lean`); `sum_modifiedChebyshev_choose_two_three_pow_*` (`CyclotomicChebyshev.lean`) |
| Sec. 10, Ex. 10.1 (L742–792) | Riordan array formulas for $a \in \{-2, 0, 1, 2\}$ and `OEIS A128504` | `coeff_modifiedChebyshev_shift_eq_riordan`, `coeff_modifiedChebyshev_add_four_div_four` (`ChebyshevIdentities.lean`); `invCyclotomicCubeCoeff_*`, `coeff_two_modifiedChebyshev_add_three_div_four_*` (`CyclotomicChebyshev.lean`) |

## Formalization Notes

The following compiled-source discrepancies in `main.tex`
(`arXiv:2409.20400v1`, Tewodros Amdeberhan, George E. Andrews, and Roberto Tauraso, *Further study
on MacMahon-type sums of divisors*) do not hold verbatim under the paper's standing assumptions. For
each item below, the formalization includes both a compiling counterexample to the printed statement
and a proved sharp repair under standard Lean axioms.

1. **Section 2, Equation (3) (`main.tex` line 136, `arXiv:2409.20400v1`)**:
   - *Printed claim*:
     $$2 \sum_{n \ge 0} T_{2n+1}\!\left(\frac{x}{2}\right) q^{n^2+n}
       = (q^2; q^2)_\infty^3 \sum_{t \ge 0} U_t(-2, q) x^{2t+1}.$$
   - *Discrepancy*: The factor $(q^2; q^2)_\infty^3 \prod_{n \ge 1}(1 + x^2 q^{2n} / (1 - q^{2n})^2)$
     evaluates `U_t(-2, q^2)` with nome $q^2$, whereas the printed series uses $q$. Because
     $U_t(-2, 1/4) \le U_t(-2, 1/2)$ for every $t$ with strict inequality at $t = 1$, the printed
     identity fails at $(q, x) = (1/2, 1)$.
   - *Counterexamples*: `Papers.arxiv_2409_20400.andrews_rose_verbatim_ne_at_one_half` and
     `not_forall_andrews_rose_verbatim` (`Papers/arxiv_2409_20400/ChebyshevGenerating.lean`).
   - *Sharp repair*: `andrews_rose_chebyshev_T_eq_tsum_macMahonSeries` and
     `andrews_rose_chebyshev_T` replace $U_t(-2, q)$ by $U_t(-2, q^2)$.

2. **Section 5, $a = 1$ specialization (`main.tex` line 397, `arXiv:2409.20400v1`)**:
   - *Printed claim*:
     $$U_t(1, q) = \frac{1}{(q^3; q^3)_\infty} \sum_{n \ge 0} \sum_{k=0}^n
       \frac{(-1)^k (2n + 1) \binom{n+k+1}{2k+1}}{n + k + 1} \binom{k}{t} 3^{k-t} q^{\binom{n+1}{2}}.$$
   - *Discrepancy*: By Equation (9) (`main.tex` line 373), the inner alternating sign is
     $(-1)^{n+k}$, not $(-1)^k$. At $t = 1$, the $n = 1$ coefficient equals $1$ whereas the printed
     formula gives $-1$, and the analytic equality fails at $q = 1/2$.
   - *Counterexamples*: `coeff_one_verbatim_macMahon_one_ne`,
     `macMahonSeries_one_one_ne_verbatim_at_one_half`, and
     `not_forall_macMahonSeries_one_verbatim` (`Papers/arxiv_2409_20400/CombinedSetup.lean`).
   - *Sharp repair*: `macMahonSeries_one_eq_inv_tprod_mul_tsum` restores $(-1)^{n+k}$.

3. **Section 6.1, Proposition 6.1 (`main.tex` line 431, `arXiv:2409.20400v1`)**:
   - *Printed claim*:
     $$\partial_{E_2} U_t(-2, q) = -\frac{1}{2} \sum_{j=1}^t \frac{U_{t-j}(-2, q)}{j^2 \binom{2j}{j}}.$$
   - *Discrepancy*: The proposition statement prints prefactor $-1/2$, whereas the proof on line 444
     derives $-1/12$. At $t = 1$, $U_1(-2, q) = \mathbf{S}_1(q) = (1 - E_2)/24$, so
     $\partial_{E_2} U_1(-2, q) = -1/24 \neq -1/4$.
   - *Counterexamples*: `quasiModularDerivE2_macMahonUpper_neg_two_one_ne_verbatim` and
     `not_forall_quasiModularDerivE2_macMahonUpper_neg_two_verbatim`
     (`Papers/arxiv_2409_20400/QuasiModularNegTwo.lean`).
   - *Sharp repair*: `quasiModularDerivE2_macMahonUpper_neg_two` proves the $-1/12$ formula for
     every $t \in \mathbb{N}$.

4. **Section 7, OEIS A113661 bilateral sum (`main.tex` line 551, `arXiv:2409.20400v1`)**:
   - *Printed claim*:
     $$\sum_{n \in \mathbb{Z}} \frac{q^n}{1 + (-q)^n + q^{2n}}
       = \frac{1}{6}\left(\frac{\theta_3(q)^3}{\theta_3(q^3)} - 1\right).$$
   - *Discrepancy*: For $0 < \|q\| < 1$, the bilateral sum over $\mathbb{Z}$ equals
     $\frac{1}{3} \theta_3(q)^3 / \theta_3(q^3)$ (the $n = 0$ term contributes $1/3$, and negative
     indices pair symmetrically with positive indices). The right-hand side equals the unilateral
     sum $\sum_{n \ge 1}$ (as used on lines 544 and 554–558). At $q = 1/2$, the printed bilateral
     equality fails.
   - *Counterexample*: `not_forall_line551_bilateral_verbatim`
     (`Papers/arxiv_2409_20400/ThetaAltFormulas.lean`).
   - *Sharp repairs*: `tsum_int_alt_eq_one_third_cubic_theta` (bilateral sum) and
     `tsum_nat_alt_eq_one_sixth_sub_one` (unilateral sum), yielding line 558
     (`macMahonSeries_one_one_pow_four`) as stated.

5. **Section 7, Proof of Lemma 7.1, Hirschhorn's identity (`main.tex` line 568, `arXiv:2409.20400v1`)**:
   - *Printed claim*:
     $$\sum_{a, b \in \mathbb{Z}} q^{a^2 + ab + b^2}
       = 1 + 6\left(\sum_{n \ge 1} \frac{q^{3n-2}}{1 - q^{3n-2}}
       - \sum_{n \ge 1} \frac{q^{3n-1}}{1 - q^{3n-2}}\right).$$
   - *Discrepancy*: The second denominator prints $1 - q^{3n-2}$ instead of $1 - q^{3n-1}$ (cf.
     line 525 and Hirschhorn [9]). At $q = 1/2$, replacing $1 - q^{3n-1}$ by $1 - q^{3n-2}$ makes
     every subtracted term strictly larger, so the equality fails.
   - *Counterexamples*: `a2ThetaSeries_ne_hirschhorn_verbatim_at_one_half` and
     `not_forall_hirschhorn_verbatim` (`Papers/arxiv_2409_20400/ThetaBaseCases.lean`).
   - *Sharp repair*: `a2ThetaSeries_eq_one_add_six_mul_macMahonSeries` together with
     `macMahonSeries_one_one_eq_lambert_mod_three` (`Papers/arxiv_2409_20400/ThetaIdentities.lean`).

6. **Section 7, Proposition 7.1(a) (`main.tex` line 592, `arXiv:2409.20400v1`)**:
   - *Printed claim*: $f_t(n + 2) - f_t(n + 1) + f_t(n) = f_{t-1}(n)$ for $t \ge 1$, $n \ge 0$.
   - *Discrepancy*: Extracting $[x^t]$ from
     $to_{n+2}\bigl(\frac{x+3}{4}\bigr) - to_{n+1}\bigl(\frac{x+3}{4}\bigr) + to_n\bigl(\frac{x+3}{4}\bigr) = x\,to_{n+1}\bigl(\frac{x+3}{4}\bigr)$
     produces $f_{t-1}(n + 1)$ on the right-hand side rather than $f_{t-1}(n)$. At $(t, n) = (1, 0)$
     the printed equation gives $0 = 1$, and at $(t, n) = (2, 0)$ it gives $1 = 0$.
   - *Counterexamples*: `macMahonChebyshevSeq_one_two_sub_ne`,
     `macMahonChebyshevSeq_two_two_sub_ne`, and
     `not_forall_macMahonChebyshevSeq_verbatim_recurrence`
     (`Papers/arxiv_2409_20400/CyclotomicChebyshev.lean`).
   - *Sharp repair*: `macMahonChebyshevSeq_recurrence` proves
     $f_t(n + 2) - f_t(n + 1) + f_t(n) = f_{t-1}(n + 1)$.

7. **Section 7, Proposition 7.1(b) (`main.tex` lines 594–596, `arXiv:2409.20400v1`)**:
   - *Printed claim*:
     $$U_{t-1}(1, q) = U_t(1, q) + \frac{1}{(q^3; q^3)_\infty}
       \left(\sum_{n \ge 0} f_t(n + 2) q^{\binom{n+1}{2}}
       - \sum_{n \ge 0} f_t(n + 1) q^{\binom{n+1}{2}}\right).$$
   - *Discrepancy*: Propagating the index shift in Proposition 7.1(a), the right-hand side equals
     $(q^3; q^3)_\infty^{-1} \sum_{n \ge 0} f_{t-1}(n + 1) q^{\binom{n+1}{2}}$, which differs from
     $U_{t-1}(1, q) = (q^3; q^3)_\infty^{-1} \sum_{n \ge 0} f_{t-1}(n) q^{\binom{n+1}{2}}$.
     The printed identity fails at $(t, q) = (1, 0)$, $(2, 0)$, and $(2, 1/2)$.
   - *Counterexamples*: `macMahonSeries_one_zero_ne_prop71_verbatim_zero`,
     `macMahonSeries_one_one_ne_prop71_verbatim_zero`,
     `macMahonSeries_one_one_ne_prop71_verbatim_one_half`, and `not_forall_prop71_verbatim`
     (`Papers/arxiv_2409_20400/CombinedSetup.lean`).
   - *Sharp repair*: `inv_tprod_mul_tsum_macMahonChebyshevSeq_pred`.

8. **Section 8, Theorem 8.2 (`main.tex` line 633, `arXiv:2409.20400v1`)**:
   - *Printed claim*: For a Jacobi form $\phi$ of weight $k$ and index $m$ on $\Gamma$ and
     $\lambda, \mu \in \mathbb{Q}$, $f(\tau) = e^{m \lambda^2 \tau} \phi(\tau, \lambda \tau + \mu)$
     is a modular form of weight $k$ on a finite-index subgroup of $\Gamma$.
   - *Discrepancy*: The factor $2\pi i$ is omitted in the exponential prefactor (cf. Eichler–Zagier,
     *The Theory of Jacobi Forms*, Theorem 1.3). Taking the level-one weight-$4$, index-$1$ Jacobi
     theta series $E_{4,1}$ (`e8JacobiTheta`) at $\lambda = 1/2$, $\mu = 0$, the function
     $e^{\tau / 4} E_{4,1}(\tau, \tau/2)$ is not invariant under $\tau \mapsto \tau + 2N$ for any
     integer $N \ge 1$, hence cannot define a modular form on any finite-index subgroup of
     $\mathrm{SL}_2(\mathbb{Z})$.
   - *Counterexamples*: `not_exists_modularForm_e8JacobiTheta_missing_two_pi_I` and
     `not_forall_jacobi_specialization_missing_two_pi_I` (`Papers/arxiv_2409_20400/JacobiForm.lean`).
   - *Sharp repair*: `jacobiSpecializationModularForm` and `exists_modularForm_jacobiSpecialization`
     use $e^{2\pi i m \lambda^2 \tau} \phi(\tau, \lambda \tau + \mu)$ and construct a weight-$k$
     modular form on $\Gamma \cap \Gamma(\mathrm{lcm}(\mathrm{den}\,\lambda, \mathrm{den}\,\mu)^2)$.

9. **Section 8, Remark 8.1 (`main.tex` line 694, `arXiv:2409.20400v1`)**:
   - *Printed remark*: Conjectures that $U_t(a, q) \in \widetilde{M}_{\le t}(\Gamma_0(24))$ for
     $a \in \{-1, 0, 1\}$.
   - *Discrepancy*: Because $-I \in \Gamma_0(N)$ for every $N \ge 1$, every odd-weight quasimodular
     space $\widetilde{M}_k^{\le p}(\Gamma_0(N))$ vanishes
     (`quasiModularSubmodule_eq_bot_of_neg_one_mem_of_odd`). Meanwhile, for each $a \in \{-1, 0, 1\}$,
     $U_1(a, q(\tau)) + \frac{1}{2(a+2)}$ is a nonzero weight-$1$ modular form on $\Gamma_1(N_a)$
     ($N_1 = 3, N_0 = 4, N_{-1} = 6$). Consequently $U_1(a, q(\tau)) \notin \widetilde{M}_{\le W}(\Gamma_0(N))$
     for every $N \ge 1$, $W \in \mathbb{N}$, and $a \in \{-1, 0, 1\}$.
   - *Counterexamples*: `macMahonUpper_one_notMem_mixedQuasiModularSubmodule_gamma0` and
     `not_forall_macMahonUpper_mem_mixedQuasiModularSubmodule_gamma0_twentyFour`
     (`Papers/arxiv_2409_20400/QuasiModularCyclotomic.lean`).
   - *Sharp repair*: `macMahonUpper_mem_mixedQuasiModularSubmodule_of_mem_cyclotomic` establishes
     $U_t(a, q(\tau)) \in \widetilde{M}_{\le t}(\Gamma_1(N_a))$, yielding uniform containment in
     $\widetilde{M}_{\le t}(\Gamma_1(12))$
     (`macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twelve`) and
     $\widetilde{M}_{\le t}(\Gamma_1(24))$
     (`macMahonUpper_mem_mixedQuasiModularSubmodule_gamma1_twentyFour`).

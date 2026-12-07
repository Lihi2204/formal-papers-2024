# Formalization of `arXiv:2406.17505v3`: Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular graphs

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yulin Gong, Wenbo Li, and Shiping Liu, *Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular graphs* (`main.tex`, compiled lines 1–1372; `arXiv:2406.17505v3`, 2026-01-28).

## Source & Attribution

- **Title**: *Discrete trace formulas and holomorphic functional calculus for the adjacency matrix of regular graphs*
- **Author(s)**: Yulin Gong, Wenbo Li, Shiping Liu
- **Copyright**: Copyright © 2026 Yulin Gong, Wenbo Li, Shiping Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.17505 (`arXiv:2406.17505v3`); arXiv math.CO (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every compiled mathematical definition, lemma, proposition, theorem, and corollary in `main.tex` (lines 1–1372; lines 1373–1563 lie after `\end{document}` and are not part of the compiled article) is formalized inside `namespace Papers.arxiv_2406_17505` on canonical `TauCeti.SerreGraph`, `TauCeti.GTree`, `Mathlib.Analysis.InnerProductSpace.l2Space`, `Mathlib.Combinatorics.SimpleGraph.Prod`, `PaperLib.Analysis.LocallyCompactQuantumGroups.HilbertTensor.Basic`, `PaperLib.Analysis.SeipSamplingInterpolation.TensorFrame`, `PaperLib.Combinatorics.Graph.EdgeZeta`, `MeasureTheory`, and `Polynomial` carriers.
- All declarations compile with zero `sorry`s.
- Remark 5.1 (`main.tex:733-740`) is an expository comparison quoting Selberg's trace formula for compact hyperbolic surfaces as background context and is not a claim proved for regular graphs. In Proposition 6.4 (`main.tex:1107`), the printed product $\prod_{k=1}^d$ uses lowercase `d` for lattice dimension $D$; the formalization types this faithfully over `Fin D`.
- Seventeen local typographical/sign/prefactor discrepancies identified in the compiled `v3` manuscript during formalization are documented with Lean counterexample proofs and repaired theorems in `## Formalization Notes` below.

## Shared Paper-Independent Module (`PaperLib`)

- `PaperLib.Combinatorics.NonBacktracking.ChebyshevPoly` — Vieta–Fibonacci (`Polynomial.vietaFibonacci`, $X_r$), Vieta–Lucas (`Polynomial.vietaLucas`, $Y_r$), and Serre–Chebyshev (`Polynomial.serreChebyshev`, $X_{r,q}$) polynomials, three-term recurrences, explicit/inversion/derivative identities, and generating functions (`q : ℕ∞`).

## Module Map (`Papers/arxiv_2406_17505/`)

Exported together via `Papers/arxiv_2406_17505.lean`:

1. [`NonBacktrackingWalks.lean`](Papers/arxiv_2406_17505/NonBacktrackingWalks.lean) (Section 2.1): `outDarts`, `inDarts`, `IsLocallyFinite`, `IsRegular`, `SimpleGraph.isRegular_toSerreGraph`, `Nbw`, `NbwFrom`, `nbwCount` recurrences, and unique paths / sphere sizes on Serre trees.
2. [`Circuits.lean`](Papers/arxiv_2406_17505/Circuits.lean) (Section 2.1, Def. 2.1, Lemma 2.1, Rmk. 2.1): `ClosedNbw`, `Circuit`, `girth`, `closedNbwVertexCount` ($f_r(v;G)$), `closedNbwCount` ($f_r(G)$), `circuitCount` ($c_r(G)$), tail-peeling relation (`closedNbwCount_eq_circuitCount_add`), and combinatorial bounds.
3. [`PrimeCircuits.lean`](Papers/arxiv_2406_17505/PrimeCircuits.lean) (Section 2.1, Defs. 2.1–2.2, Lemma 2.2, Eq. (7)): `circuitPow`, `IsPrimeCircuit`, `rotateCircuit`, unique prime-power factorization (`existsUnique_primeCircuit_pow`), cyclic equivalence `PrimeCircuitClass` ($\mathcal{P}(G)$), `classLength`, divisor sum formula (`circuitCount_eq_sum_primeCircuitClass`), `primeCircuitClassCount` ($\pi_G(r)$), `circuitCount_eq_sum_divisors_mul_primeCircuitClassCount`, corrected Möbius inversion (`mul_primeCircuitClassCount_eq_sum_moebius_mul_circuitCount`, `primeCircuitClassCount_eq_inv_mul_sum_moebius_mul_circuitCount`), and the $K_4$ counterexample `primeandcr_printed_c_r_false`.
4. [`NonBacktrackingOp.lean`](Papers/arxiv_2406_17505/NonBacktrackingOp.lean) (Sections 2.1, 2.3, Def. 2.3, Lemmas 2.3, 2.7): `nbwMatrix`, `adjMatrix`, bounded $\ell^2$ operators `nbwOp` / `adjOp`, resolvent generating function (`smul_ringInverse_nbwOp_quadratic` on $\|t\| < q^{-1}$ + `not_summable_nbwOp_half_complete6`), and the Serre–Chebyshev identity (`nbwOp_eq_serreChebyshev`, Lemma 2.7).
5. [`KestenMcKaySpectral.lean`](Papers/arxiv_2406_17505/KestenMcKaySpectral.lean) (Sections 2.2–2.3, Defs. 2.5–2.6, Lemmas 2.4, 2.8–2.10, **Thm. 2.1**): `kestenMcKayMeasure` ($\mu_q$), arcsine specialization (`q = 1`), semicircle limit (`kestenMcKaySemicircleMeasure`, $\mu_\infty$), empirical `graphSpectralMeasure` ($\mu_G$), orthogonality and $L^2(\mathbb{R}, \mu_q)$ completeness (Lemma 2.8), Vieta–Fibonacci moments (`integral_vietaFibonacci_kestenMcKayMeasure`, Lemma 2.9), geometric Chebyshev moments (Lemma 2.10), and the prime theorem on regular graphs (`integral_vietaLucas_graphSpectralMeasure`, Theorem 2.1).
6. [`SpectralMeasures.lean`](Papers/arxiv_2406_17505/SpectralMeasures.lean) (Sections 2.2–2.3, Defs. 2.4–2.6, Lemmas 2.4, 2.8): general Hilbert-space `spectralMeasureAt` via continuous functional calculus and Riesz–Markov–Kakutani, `vertexSpectralMeasure` ($\mu_G^v$), automorphism invariance, vertex-average identity for $\mu_G$, tree measure coincidence with $\mu_q$, weak convergence $\mu_q \to \mu_\infty$, and $q = \infty$ / unified `q : ℕ∞` ($q \ne 0$) orthogonality and $L^2(\mathbb{R}, \mu_q)$ completeness (`serreChebyshev_orthogonal_and_dense_kestenMcKayLp`).
7. [`Joukowsky.lean`](Papers/arxiv_2406_17505/Joukowsky.lean) (Sections 2.4, 4, 7; Def. 2.8, Lemma 2.11, Thm. 4.1, Prop. 4.1): `joukowsky`, `joukowskyEllipse` ($\Omega(\rho)$), annulus Cauchy-integral radius independence and Laurent expansion, `chebyshevContourCoeff` ($a_{r,q}(h)$), compact uniform Cauchy–Chebyshev convergence (Theorem 4.1), and coefficient conversion formulas (Proposition 4.1).
8. [`StieltjesTransforms.lean`](Papers/arxiv_2406_17505/StieltjesTransforms.lean) (Section 3, Def. 3.1, Rmk. 3.1, Prop. 3.1, Cor. 3.1, Props. 3.2–3.3): `stieltjesTransform`, `modifiedStieltjesTransform`, sign-corrected identity (`modifiedStieltjesTransform_eq_neg_mul_stieltjesTransform`), explicit transforms of $\mu_q$, and finite regular graph series (Propositions 3.2–3.3).
9. [`FunctionalCalculus.lean`](Papers/arxiv_2406_17505/FunctionalCalculus.lean) (Section 4, **Theorem A / Theorem 4.2**): `spectralChebyshevOp`, equivalence `cfc_eq_spectralChebyshevOp` with Mathlib's C*-algebra continuous functional calculus `cfc`, operator-norm series convergence, Kesten–McKay coefficient integral formulas with $(1 + q^{-1})^{-1}$ prefactor, and `cfc_eq_integral_add_tsum` / `spectralChebyshevOp_eq_integral_add_tsum`.
10. [`DiscreteTraceFormulas.lean`](Papers/arxiv_2406_17505/DiscreteTraceFormulas.lean) (Section 2.2 Lemma 2.5; Sections 5.1–5.2, **Theorem B / Theorem 5.1**, **Theorem C / Theorem 5.2**, **Theorem 5.3**): empirical eigenvalue measure formulas (`graphSpectralMeasure_eq_empirical_adjMatrix_eigenvalues`, `graphSpectralMeasure_eq_empiricalMeasureOfFintype_adjMatrix`, `graphSpectralMeasure_eq_sum_dirac_adjMatrix_eigenvalues`), pre-trace formula (`integral_vertexSpectralMeasure_eq_kestenMcKay_add_tsum`), circuit trace formula (`sum_eigenvalues_eq_card_mul_integral_add_tsum_circuit`), cosine Chebyshev coefficient formula, and prime-circuit trace formula (`sum_eigenvalues_eq_card_mul_integral_add_tsum_primeCircuitClass`).
11. [`ConverseTraceFormula.lean`](Papers/arxiv_2406_17505/ConverseTraceFormula.lean) (Section 5.2, Eq. (27)): uniform Vieta–Lucas convergence on $\overline{\Omega(q^{1/2})}$ under $\sum |a_n| q^{n/2} < \infty$ and converse prime-circuit trace formula.
12. [`TreeHarmonicAnalysis.lean`](Papers/arxiv_2406_17505/TreeHarmonicAnalysis.lean) (Section 5.3, **Theorems 5.5–5.6**): `SimpleGraph.IsTree` to `SerreGraph.IsTree` bridge, radial $\ell^2_S(\Gamma,o)$ (`l2Radial`), `horocycleTransform` and inversion, `sphericalTransform`, Theorem 5.5 (`chebyshevContourCoeff_eq_sphericalTransform`), and Theorem 5.6 unitary equivalence `l2RadialToKestenMcKayLpEquiv` (with corrected unit prefactor on $r \ge 1$).
13. [`TreeQuotients.lean`](Papers/arxiv_2406_17505/TreeQuotients.lean) (Section 5.3): free `TauCeti.GTree` orbit quotient `gTreeQuotient` ($G \backslash T$), `IsFreeVertexAction`, local dart bijection `outDartsEquivOfFree`, regularity descent `isRegular_gTreeQuotient`, and unique path lifting (`existsUnique_lift_path_darts`).
14. [`PrimeHyperbolicBijection.lean`](Papers/arxiv_2406_17505/PrimeHyperbolicBijection.lean) (Section 5.3): `IsPrimitiveHyperbolic`, conjugacy classes `PrimeHyperbolicClass` ($\mathcal{P}_G$), translation shift `hyperbolicClassLength` ($v(\rho)$), and canonical length-preserving bijection `primeHyperbolicClassEquivPrimeCircuitClass : PrimeHyperbolicClass G T ≃ PrimeCircuitClass (gTreeQuotient T)`.
15. [`TerrasWallaceTraceFormula.lean`](Papers/arxiv_2406_17505/TerrasWallaceTraceFormula.lean) (Section 5.3, **Theorem 5.4**): `sum_sphericalTransform_eq_terrasWallace`, `sum_sphericalTransform_cpow_eq_terrasWallace`, `sum_sphericalTransform_radial_eq_terrasWallace`, Theorem 5.4 ↔ Theorem 5.3 consistency (`terrasWallace_consistent_with_theorem53`), spectral-parameter existence, and finite quotient check on $C_3 = 3\mathbb{Z} \backslash \mathbb{Z}$.
16. [`SpecialFunctionExpansions.lean`](Papers/arxiv_2406_17505/SpecialFunctionExpansions.lean) (Section 6.1, Lemmas 6.1–6.4, Rmk. 6.1, Cor. 6.1): Taylor-to-Chebyshev coefficient bridge, monomial, logarithmic, modified Bessel (`besselI`), and Bessel (`besselJ`) Chebyshev expansions plus Remark 6.1 Bessel recurrence identities.
17. [`WalkCounting.lean`](Papers/arxiv_2406_17505/WalkCounting.lean) (Section 6.2, Prop. 6.1, Cor. 6.2): combinatorial walk counts $W_n(a,b;G)$ via non-backtracking walk counts $f_{n-2k}(a,b;G)$ and closed-form formula on regular trees.
18. [`BanachExponentialExpansion.lean`](Papers/arxiv_2406_17505/BanachExponentialExpansion.lean) (Sections 6.2–6.3, Prop. 6.1 operator form): `adjOp_pow_eq_sum_nbwOp`, inner-product matrix-entry bridges, and Banach-algebra Serre–Chebyshev expansion of $\exp(z S)$.
19. [`HeatAndLattice.lean`](Papers/arxiv_2406_17505/HeatAndLattice.lean) (Sections 6.3–6.4, Prop. 6.3, Rmks. 6.2–6.3, Lemma 6.5 finite-matrix Kronecker forms, Props. 6.4–6.5, Cor. 6.4): `heatKernelCoeff` ($h_{r,q}$), `schrodingerKernelCoeff` ($w_{r,q}$), Proposition 6.3 upper/lower bounds with repaired $q^{-(r+1)/2}$ factor and $r = 0$ upper-bound sharpness counterexample, Remark 6.3 alternating series, finite-matrix Kronecker-sum semigroup factorization, and lattice walk counts / generating functions.
20. [`HeatSemigroups.lean`](Papers/arxiv_2406_17505/HeatSemigroups.lean) (Sections 6.3–6.4, Prop. 6.2, Cor. 6.3, Props. 6.4–6.5): Laplacian `laplacianOp`, heat and Schrödinger Cauchy-problem derivatives, non-backtracking expansions of $e^{-t\Delta}$ and $e^{-it\Delta}$, tree fundamental solutions, and $\ell^2(L^D)$ operator bridge.
21. [`GraphCartesianProduct.lean`](Papers/arxiv_2406_17505/GraphCartesianProduct.lean) (Section 6.4, **Lemma 6.5**, Props. 6.4–6.5): graph Cartesian product `serreBoxProd`, `SimpleGraph.boxProd` bridge (`simpleGraph_boxProd_toSerreGraph_iso`), regularity descent, adjacency/Laplacian tensor-sum decompositions (`adjOp_serreBoxProd`, `laplacianOp_serreBoxProd`), bounded $\ell^2$ tensor exponential factorization `exp_smul_adjOp_serreBoxProd` / `exp_smul_laplacianOp_serreBoxProd` / `exp_smul_adjOp_simpleGraph_boxProd` via `HilbertTensor`, $L^{D+1} \cong L^1 \mathbin{\square} L^D$ heat-kernel factorization (`inner_single_exp_neg_smul_laplacianOp_latticeGraph_succ_eq_mul`), and infinite-graph non-vacuity witness `exists_infinite_serreBoxProd_exp_factorization`.
22. [`IharaBass.lean`](Papers/arxiv_2406_17505/IharaBass.lean) (Section 6.5, **Theorem 6.1**): `iharaZeta` ($\zeta_G$, reusing canonical `TauCeti.SerreGraph.iharaZeta` from `PaperLib.Combinatorics.Graph.EdgeZeta`), length-preserving bijection `primeCircuitClassEquivPrimeCycle` (`PrimeCircuitClass Γ ≃ Γ.PrimeCycle`), Euler-product convergence on $\|t\| < q^{-1}$, exponential log-trace expansion, and the Ihara–Bass determinant theorem (`inv_iharaZeta_eq`).
23. [`FourierLaplaceAndHeatTrace.lean`](Papers/arxiv_2406_17505/FourierLaplaceAndHeatTrace.lean) (Section 6.5, **Theorem 6.2**, Cors. 6.5–6.6): `fourierLaplaceTransform`, compact uniform Bessel series for $\hat{\mu}_G$, finite girth `exists_girth_eq_natCast_of_isRegular` and girth as the exact vanishing order of $\hat{\mu}_G - \hat{\mu}_q$ at $0$ (with finite-girth non-vacuity witness), and the normalized discrete heat trace formula (`heatTrace_graphSpectralMeasure`).

## Formalization Notes

All line references below refer to the compiled LaTeX source `main.tex` (lines 1–1372; `arXiv:2406.17505v3`, 2026-01-28) under the paper's standing assumptions. Each local discrepancy below is accompanied in Lean by both a formal counterexample theorem on a genuine domain witness and a proved repaired theorem under standard Lean axioms.

1. **Section 2.1 (Eq. (7), `main.tex:197-204`) — Printed `c_r(G)` inside the Möbius inversion sum.**
   - *Printed*: $\pi_G(r) = \frac{1}{r} \sum_{d \mid r} \mu(r/d) c_r(G)$.
   - *Repair*: $\pi_G(r) = \frac{1}{r} \sum_{d \mid r} \mu(r/d) c_d(G)$, obtained by Möbius inversion of $c_r(G) = \sum_{d \mid r} d\,\pi_G(d)$. Pulling the constant factor $c_r(G)$ out of the divisor sum gives $c_r(G) \sum_{d \mid r} \mu(r/d) = 0$ for every $r \ge 2$.
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.primeandcr_printed_c_r_false` on $K_4$ ($q = 2$) at $r = 3$ ($\pi_{K_4}(3) > 0$, RHS $= 0$); repaired formulas `Papers.arxiv_2406_17505.mul_primeCircuitClassCount_eq_sum_moebius_mul_circuitCount` and `Papers.arxiv_2406_17505.primeCircuitClassCount_eq_inv_mul_sum_moebius_mul_circuitCount`.

2. **Lemma 2.3 (`main.tex:214-220`) — Radius of convergence of the non-backtracking resolvent series.**
   - *Printed*: $|t| < q^{-1/2}$ for $\sum_{r=0}^{\infty} A_r(G) t^r$.
   - *Repair*: $|t| < q^{-1}$. For any finite $(q+1)$-regular graph ($q \ge 2$), the Perron–Frobenius vector of all ones satisfies $A_r \mathbf{1} = (q+1)q^{r-1}\mathbf{1}$, so $\|t^r A_r\| = |t|^r (q+1) q^{r-1}$, which diverges whenever $|t| \ge q^{-1}$.
   - *Lean verification*: counterexamples `Papers.arxiv_2406_17505.not_summable_nbwOp_mul_pow_of_finite` and `Papers.arxiv_2406_17505.not_summable_nbwOp_half_complete6` on $K_6$ ($q = 4$, $t = 1/2$ and $t = 3/8$); repaired theorems `Papers.arxiv_2406_17505.smul_ringInverse_nbwOp_quadratic` and `Papers.arxiv_2406_17505.ringInverse_nbwOp_quadratic`.

3. **Remark 3.1 (`main.tex:475-481`) — Missing minus sign relating $S_\mu$ and $\widetilde{S}_{\mu,q}$.**
   - *Printed*: $\widetilde{S}_{\mu,q}(t) = (t^{-1} - q^{-1} t) S_\mu(t + t^{-1})$.
   - *Repair*: $\widetilde{S}_{\mu,q}(t) = -(t^{-1} - q^{-1} t) S_\mu(t + t^{-1})$, since $\frac{1 - q^{-1}t^2}{1 - xt + t^2} = -\frac{t^{-1} - q^{-1}t}{x - (t + t^{-1})}$.
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.modifiedStieltjesTransform_unnegated_counterexample` at $q = 1$, $\mu = \mu_1$, $t = 1/2$ (LHS $= 1 \neq -1$); repaired identity `Papers.arxiv_2406_17505.modifiedStieltjesTransform_eq_neg_mul_stieltjesTransform`.

4. **Theorem 5.6 (Section 5.3, `main.tex:806-809`) — Spurious $(1 + q^{-1})^{-1}$ factor in the radial $\ell^2_S(\mathbb{T}_q, o) \to L^2(\mathbb{R}, \mu_q)$ isometry.**
   - *Printed*: $\Phi(f) = f(0) + (1 + q^{-1})^{-1} \sum_{r=1}^{\infty} f(r) q^{r/2} X_{r,q}$.
   - *Repair*: $\Phi(f) = f(0) + \sum_{r=1}^{\infty} f(r) q^{r/2} X_{r,q}$ (unit prefactor $1$ on $r \ge 1$, matching $\|q^{r/2} X_{r,q}\|_{L^2(\mu_q)}^2 = q^r(1 + q^{-1}) = (q+1)q^{r-1} = |S_r(o)|$).
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.theorem56_printed_prefactor_false` on the cubic tree ($q = 2$, $f = \mathbf{1}_{S_1(o)}$, $\|f\|^2 = 3 \neq 4/3$); repaired unitary equivalence `Papers.arxiv_2406_17505.l2RadialToKestenMcKayLpEquiv`.

5. **Lemma 6.3 (`main.tex:854-871`) — Missing overall minus sign in the logarithmic Chebyshev expansion.**
   - *Printed*: $\log(1 - x t + t^2) = \sum_{r=1}^{\infty} \frac{Y_r(x)}{r} t^r$.
   - *Repair*: $\log(1 - x t + t^2) = -\sum_{r=1}^{\infty} \frac{Y_r(x)}{r} t^r$ (the proof's identity $\frac{d}{dt}\log(1-xt+t^2) = -\sum_{r=1}^{\infty} Y_r(x) t^{r-1}$ also drops the minus sign at `main.tex:864, 869`).
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.logarithm_printed_positive_sign_false` at $x = 0$, $t = 1/3$; repaired formula `Papers.arxiv_2406_17505.hasSum_neg_eval_vietaLucas_div_mul_pow_log`.

6. **Remark 6.1 (Eq. (47), `main.tex:913`) — Argument `2` instead of `z` in $I_{n+2}$.**
   - *Printed*: $I_n(z) - I_{n+2}(2) = \frac{2(n+1) I_{n+1}(z)}{z}$.
   - *Repair*: $I_n(z) - I_{n+2}(z) = \frac{2(n+1) I_{n+1}(z)}{z}$.
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.besselI_sub_printed_two_false` at $n = 0$, $z = 1$; repaired identity `Papers.arxiv_2406_17505.besselI_sub_besselI_add_two`.

7. **Remark 6.1 (`main.tex:916`) — Missing factor of `2` in argument of $I_n$ in the odd-order Bessel sum.**
   - *Printed*: $z I_n(z) = \sum_{k=0}^{\infty} (n + 2k + 1) I_{n+2k+1}(2z)$.
   - *Repair*: $z I_n(2z) = \sum_{k=0}^{\infty} (n + 2k + 1) I_{n+2k+1}(2z)$.
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.odd_mul_besselI_printed_unscaled_false` at $n = 0$, $z = 1$; repaired identity `Papers.arxiv_2406_17505.hasSum_odd_mul_besselI_eq_mul_besselI`.

8. **Corollary 6.1 (Eq. (49), `main.tex:927`) — Extra factor of `i` (`i^{n+1}` for `i^n`) in the Vieta–Fibonacci oscillatory wave expansion.**
   - *Printed*: $e^{izx} = \frac{1}{z} \sum_{n=0}^{\infty} (n + 1) i^{n+1} J_{n+1}(2z) X_n(x)$.
   - *Repair*: $e^{izx} = \frac{1}{z} \sum_{n=0}^{\infty} (n + 1) i^{n} J_{n+1}(2z) X_n(x)$.
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.exp_I_mul_vietaFibonacci_printed_false` at $z = 1$, $x = 0$; repaired expansion `Papers.arxiv_2406_17505.hasSum_exp_I_mul_eq_besselJ_vietaFibonacci`.

9. **Corollary 6.1 (Eq. (50), `main.tex:931`) — Wrong phase `(-i)^{n+2k+1}` for `i^{n+2k}` in the Serre–Chebyshev wave expansion.**
   - *Printed*: $e^{izx} = \frac{1}{z} \sum_{n=0}^{\infty} \bigl(\sum_{k=0}^{\infty} (-i)^{n+2k+1} q^{-k}(n+2k+1) J_{n+2k+1}(2z)\bigr) X_{n,q}(x)$.
   - *Repair*: replace $(-i)^{n+2k+1}$ with $i^{n+2k}$.
   - *Lean verification*: counterexample `Papers.arxiv_2406_17505.exp_I_mul_serreChebyshev_printed_false` at $q = 1$, $z = 1$, $x = 0$; repaired expansion `Papers.arxiv_2406_17505.hasSum_exp_I_mul_eq_besselJ_serreChebyshev`.

10. **Corollary 6.1 proof (`main.tex:937`) — Sign error in Bessel continuation $I_n(iz)$.**
    - *Printed*: $I_n(iz) = (-i)^n J_n(z)$.
    - *Repair*: $I_n(iz) = i^n J_n(z)$.
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.besselI_I_mul_printed_neg_false` at $n = 1$, $z = 1$; repaired identity `Papers.arxiv_2406_17505.besselI_I_mul_natCast`.

11. **Proposition 6.2 (Eq. (55), `main.tex:1010-1013`) — Erroneous outer minus sign and phase `(-i)^{r+2k}` in $w_{r,q}(t)$.**
    - *Printed*: $w_{r,q}(t) = -\frac{e^{-i(q+1)t}}{t} \sum_{k=0}^{\infty} q^{-(r+2k+1)/2} (-i)^{r+2k} (r+1+2k) J_{r+1+2k}(2q^{1/2}t)$.
    - *Repair*: $w_{r,q}(t) = \frac{e^{-i(q+1)t}}{t} \sum_{k=0}^{\infty} q^{-(r+2k+1)/2} i^{r+2k} (r+1+2k) J_{r+1+2k}(2q^{1/2}t)$.
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.schrodingerKernelCoeff_printed_false` at $q = 1$, $r = 0$, $t = 1/2$; repaired kernel `Papers.arxiv_2406_17505.schrodingerKernelCoeff` and semigroup expansion `Papers.arxiv_2406_17505.hasSum_exp_neg_I_smul_laplacianOp_schrodinger`.

12. **Remark 6.2 (`main.tex:1019`) — Wrong exponent `n`, wrong phase `(-i)^n`, and positive sign in `e^{2it}` for $w_{r,1}(t)$.**
    - *Printed*: $w_{r,1}(t) = (-i)^n e^{2it} J_r(2t)$.
    - *Repair*: $w_{r,1}(t) = i^r e^{-2it} J_r(2t)$ (consistent with $e^{-it\Delta}$ for $\Delta = 2I - A$ and $I_r(iz) = i^r J_r(z)$).
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.schrodingerKernelCoeff_one_printed_false` at $r = 0$, $n = 0$, $t = 1/2$; repaired specialization `Papers.arxiv_2406_17505.schrodingerKernelCoeff_one`.

13. **Corollary 6.3 (`main.tex:1043, 1049`) — Sign error `e^{it\Delta}` instead of `e^{-it\Delta}` on regular trees.**
    - *Printed*: $(e^{it\Delta})_{u,v} = w_{d(u,v),q}(t)$.
    - *Repair*: $(e^{-it\Delta})_{u,v} = w_{d(u,v),q}(t)$.
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.inner_single_exp_I_smul_laplacianOp_of_isTree_printed_false` on `TauCeti.GTree.line` ($q = 1$, $u = v = 0$, $t = 1/2$); repaired formula `Papers.arxiv_2406_17505.inner_single_exp_neg_I_smul_laplacianOp_of_isTree`.

14. **Proposition 6.3 (`main.tex:1056-1059`) — Omitted $q^{-(r+1)/2}$ factor in heat-kernel coefficient bounds and $r = 0$ upper-bound constant.**
    - *Printed*: $(r + 1) \frac{I_{r+1}(2 q^{1/2} t)}{t e^{(q+1)t}} \le h_{r,q}(t) \le (1 - q^{-1})^{-2}(r + 1) \frac{I_{r+1}(2 q^{1/2} t)}{t e^{(q+1)t}}$ for all $r \ge 0$.
    - *Repair*: multiply both bounds by $q^{-(r+1)/2}$. With this scaling restored, the upper bound with constant $(1 - q^{-1})^{-2}$ holds sharply for all $r \ge 1$ (`Papers.arxiv_2406_17505.heatKernelCoeff_re_le`), whereas at $r = 0$ the sharp constant is $\sum_{k=0}^\infty (2k+1) q^{-k} = (1 + q^{-1})(1 - q^{-1})^{-2} > (1 - q^{-1})^{-2}$ (`Papers.arxiv_2406_17505.heatKernelCoeff_re_le_of_nat` for all $r \in \mathbb{N}$).
    - *Lean verification*: unscaled lower-bound counterexample `Papers.arxiv_2406_17505.heatKernelCoeff_re_lt_unscaled_counterexample` at $q = 4$, $r = 1$, $t = 1/4$; scaled $r = 0$ upper-bound counterexample `Papers.arxiv_2406_17505.heatKernelCoeff_zero_re_gt_scaled_upper_counterexample` at $q = 49$, $t = 1$; repaired bounds `Papers.arxiv_2406_17505.heatKernelCoeff_re_ge` (all $r \in \mathbb{N}$), `Papers.arxiv_2406_17505.heatKernelCoeff_re_le` ($r \ge 1$), and `Papers.arxiv_2406_17505.heatKernelCoeff_re_le_of_nat` (all $r \in \mathbb{N}$).

15. **Theorem 6.1 (Ihara–Bass theorem, `main.tex:1160-1164`) — Missing `q` coefficient in `q t^2 I`.**
    - *Printed*: $\zeta_G(t)^{-1} = (1 - t^2)^{\frac{1}{2}(q-1)|V|} \det(I - t A + t^2 I)$.
    - *Repair*: $\zeta_G(t)^{-1} = (1 - t^2)^{\frac{1}{2}(q-1)|V|} \det(I - t A + q t^2 I)$.
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.iharaBass_printed_missing_q_false` on $K_4$ ($q = 2$, $t = 1/4$); repaired theorem `Papers.arxiv_2406_17505.inv_iharaZeta_eq`.

16. **Corollary 6.6 (Heat trace formula, `main.tex:1233-1239`) — Missing $|V|^{-1}$ normalization factor (and index typo `I_n` for `I_r`).**
    - *Printed*: $\sum_{k=1}^{|V|} e^{-\lambda_k t} = \int_{\mathbb{R}} \cdots d\mu_q(x) + \sum_{r=1}^{\infty} q^{-r/2} \frac{c_r(G)}{|V|} e^{-(q+1)t} I_n(2q^{1/2}t)$.
    - *Repair*: divide the spectral trace LHS by $|V|$ (i.e., $|V|^{-1} \sum_{k=1}^{|V|} e^{-\lambda_k t}$) and index the Bessel factor as $I_r$.
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.heatTrace_printed_no_inv_card_false` on $K_4$ ($q = 2$, $t = 0$: LHS $= 4 \neq 1$).

17. **Corollary 6.6 (Heat trace formula, `main.tex:1236`) — Incorrect Kesten–McKay integrand exponent `-t(q^{1/2}-1)^2 x`.**
    - *Printed*: $\int_{\mathbb{R}} e^{-t(q^{1/2}-1)^2 x}\,d\mu_q(x)$.
    - *Repair*: $\int_{\mathbb{R}} e^{-((q + 1) - q^{1/2} x) t}\,d\mu_q(x)$, matching $\lambda_k(\Delta) = q + 1 - \lambda_k(A) = (q + 1) - q^{1/2}(q^{-1/2}\lambda_k(A))$.
    - *Lean verification*: counterexample `Papers.arxiv_2406_17505.heatTrace_printed_integrand_false` on $K_4$ ($q = 2$, $t = 1$, even with $|V|^{-1}$ and $I_r$ restored); repaired formula `Papers.arxiv_2406_17505.heatTrace_graphSpectralMeasure`.

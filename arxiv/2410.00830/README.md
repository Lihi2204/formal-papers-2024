# The Riemann-Liouville Fractional Integral in Bochner-Lebesgue Spaces IV

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of **Paulo M. Carvalho Neto** and **Renato Fehlberg Júnior**,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`).

## Source & Attribution

- **Title**: *The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV*
- **Author(s)**: Paulo M. Carvalho Neto, Renato Fehlberg Júnior
- **Copyright**: Copyright © 2024 Paulo M. Carvalho Neto, Renato Fehlberg Júnior (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00830 (`arXiv:2410.00830v1`); arXiv math.FA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every definition, remark, lemma, theorem, and corollary in `arXiv:2410.00830v1` is formalized and
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2410_00830` on universe-polymorphic Banach-space-valued functions
$f : \mathbb{R} \to X$ (`[NormedAddCommGroup X] [NormedSpace ℝ X]`, with `[CompleteSpace X]` where
Bochner integration or weak-derivative completeness is required). No external megatheorems or
conjectural hypotheses are used; cited background results from the earlier parts of the series
(`CarFe0`, `CarFe1`, `CarFe2`, `CarFe3`) used in the paper's proofs are proved from scratch under
standard Lean axioms. One minor typographical discrepancy in the displayed norm inequality of
Theorem 5 (`main.tex:459, 471`, printing $J_{t_0, t}^{1/p} f$ in place of $J_{t_0, t}^\alpha f$
for $\alpha = n + 1/p$) is documented with a counterexample and repaired statement in
[Formalization Notes](#formalization-notes).

## Section-to-Module Mapping

| Paper Section | Lean 4 Module | Contents |
| :--- | :--- | :--- |
| Section 1 (Definitions 1–4) & Sections 2–3 Function Spaces (Definitions 5–10) | [`Papers/arxiv_2410_00830/Defs.lean`](Papers/arxiv_2410_00830/Defs.lean) | Hölder conjugate $p' = p/(p-1)$ (`holderConjugate`), Bochner-Lebesgue spaces $L^p(t_0, t_1; X)$ (`BochnerLpSpace`, `MemBochnerLp`, `bochnerLpNorm`), Bochner-Sobolev spaces $W^{n, p}(t_0, t_1; X)$ (`HasWeakDerivOnInterval`, `HasWeakIteratedDeriv`, `weakIteratedDeriv`, `MemBochnerSobolev`, `bochnerSobolevNorm`), Riemann-Liouville fractional integral $J_{t_0, t}^\alpha f$ (`rlFractionalIntegral`, abbreviating `MeasureTheory.riemannLiouvilleIntegral`), least integer $[\alpha] > \alpha$ (`leastIntGt`), Riemann-Liouville fractional derivative $D_{t_0, t}^\alpha f$ (`rlFractionalDeriv`, `HasRLFractionalDeriv`), Hölder spaces $H^{n, \gamma}([t_0, t_1]; X)$ (`cZeroNorm`, `cnNorm`, `holderSeminorm`, `holderNorm`, `MemHolderSpace`), $BMO(t_0, t_1; X)$ (`intervalAvg`, `intervalMeanOsc`, `bmoIntervalSeminorm`, `MemL1LocInterval`, `MemBMOInterval`), Karapetyants-Rubin space $K_\gamma(t_0, t_1; X)$ (`krNorm`, `MemKarapetyantsRubin`, `bmoKrNorm`, `MemBMOKR`), critical space $BK_\gamma^{n, p}(t_0, t_1; X)$ (`MemBochnerBK`, `bochnerBKNorm`), weak $L^p$ space $L_w^p(t_0, t_1; X)$ (`distFunc`, `weakLpQuasiNorm`, `MemWeakBochnerLp` via `MeasureTheory.MemLorentz` / `MeasureTheory.eLorentzNorm`), and RL fractional Bochner-Sobolev space $W_{RL}^{\alpha, 1}(t_0, t_1; X)$ (`MemRLFractionalSobolev`, `rlFractionalSobolevNorm`). |
| Section 1 (Remark 1 & Foundational RL Calculus) | [`Papers/arxiv_2410_00830/FractionalCalculus.lean`](Papers/arxiv_2410_00830/FractionalCalculus.lean) | Euler Beta-Gamma convolution (`integral_Ioo_rpow_sub_mul_sub_rpow`), power profiles (`powerProfile`, `rlFractionalIntegral_powerProfile`, `rlFractionalIntegral_const`), $L^p$ boundedness of $J_{t_0, t}^\alpha$ (`memBochnerLp_one_rlFractionalIntegral`, `bochnerLpNorm_one_rlFractionalIntegral_le`, `memBochnerLp_rlFractionalIntegral_ofReal`, `bochnerLpNorm_rlFractionalIntegral_ofReal_le`, `memBochnerLp_rlFractionalIntegral_top`, `bochnerLpNorm_rlFractionalIntegral_top_le`), semigroup law $J_{t_0, t}^\alpha J_{t_0, \cdot}^\beta = J_{t_0, t}^{\alpha + \beta}$ (`rlFractionalIntegral_comp_apply`, `rlFractionalIntegral_comp_ae`), weak derivative chain (`hasWeakIteratedDeriv_rlFractionalIntegral`), and Remark 1 (`\label{auxlatul1}`, `remark1_i_ae_eq`, `remark1_i_ae_eq_of_continuousOn`, `remark1_i_pointwise_and_vanish`, `remark1_ii_hasWeakDerivOnInterval`, `remark1_ii_ae_eq`). |
| Section 2, Part 1 (Lemma 1 & Theorem 2) | [`Papers/arxiv_2410_00830/SupercriticalContinuity.lean`](Papers/arxiv_2410_00830/SupercriticalContinuity.lean) | Lemma 1 (`\label{theoBL}`, Brezis-Lieb lemma `theoBL`, `theoBL_bochner`, `theoBL_filter`), auxiliary kernel $\phi_t$ (`rlKernelPhi`), pointwise Hölder estimate `\eqref{new01}` (`norm_rlFractionalIntegral_le_new01`), right- and left-continuity limits `\eqref{cont00}`–`\eqref{cont04}`, and Theorem 2 (`\label{continitial01}`, `continuousOn_rlFractionalIntegral`, `cZeroNorm_rlFractionalIntegral_le`, `continitial01_explicit`, `continitial01`). |
| Section 2, Part 2 (Theorem 3, Corollary 4 & Remark 2) | [`Papers/arxiv_2410_00830/SupercriticalHolder.lean`](Papers/arxiv_2410_00830/SupercriticalHolder.lean) | Kernel increment $L^{p'}$ bounds `\eqref{novaeq01211}`–`\eqref{novaeq03}`, Theorem 3 (`\label{lebsguecontinuity2}`, `lebsguecontinuity2`, `lebsguecontinuity2_subexponent`), classical iterated differentiability of $J_{t_0, t}^\alpha f$ (`contDiffOn_rlFractionalIntegral`, `iteratedDerivWithin_rlFractionalIntegral_eq`), Corollary 4 (`\label{lebsguecontinuity3}`, `lebsguecontinuity3`, `lebsguecontinuity3_subexponent`), and Remark 2 (`\label{lebsguecontinuity4}`, `lebsguecontinuity4`, `lebsguecontinuity4_zero`). |
| Section 2, Part 3 (Remark 3: BMO & KR Bounds) | [`Papers/arxiv_2410_00830/CriticalBMOKR.lean`](Papers/arxiv_2410_00830/CriticalBMOKR.lean) | Karapetyants-Rubin and BMO bounds of $J_{t_0, t}^{1/p}$ (`memKarapetyantsRubin_rlFractionalIntegral_critical`, `krNorm_rlFractionalIntegral_critical_le`, `memBMOInterval_rlFractionalIntegral_critical`, `bmoIntervalSeminorm_rlFractionalIntegral_critical_le`, Remark 3 `remark3_bmoKr_bounded`). |
| Section 2, Part 3 (Theorem 5 & Erratum Counterexample) | [`Papers/arxiv_2410_00830/CriticalBK.lean`](Papers/arxiv_2410_00830/CriticalBK.lean) | Theorem 5 (`\label{lebsguecontinuity5}`, `memBochnerBK_rlFractionalIntegral`, `bochnerBKNorm_rlFractionalIntegral_le_explicit`, `bochnerBKNorm_rlFractionalIntegral_le_proof_display`, `lebsguecontinuity5`) and counterexample to the literal $J_{t_0, t}^{1/p}$ display on `main.tex:459, 471` (`lebsguecontinuity5_literal_one_div_p_counterexample`, `not_lebsguecontinuity5_literal_one_div_p`). |
| Section 3, Subsection 3.1 (Theorems 6 & 7) | [`Papers/arxiv_2410_00830/WeakLpSpaces.lean`](Papers/arxiv_2410_00830/WeakLpSpaces.lean) | Theorem 6(i) (`\label{inclusoeslp}`, Markov-Chebyshev embedding and proper subspace witness `inclusoeslp_i`), Theorem 6(ii) (`\label{inclusoeslp}`, layer-cake embedding $L_w^q \subset L^p$ `inclusoeslp_ii`), Section 1 (i)(a1)–(a2) endpoint weak-$L^{1/(1-\alpha)}$ and $L^q$ bounds (`MemBochnerLp.memWeakBochnerLp_rlFractionalIntegral_one`, `weakLpQuasiNorm_rlFractionalIntegral_le_bochnerLpNorm_one`, `MemBochnerLp.memBochnerLp_rlFractionalIntegral_one`, `bochnerLpNorm_rlFractionalIntegral_le_bochnerLpNorm_one`), and Theorem 7 (`\label{comp01}`, `comp01`, `comp01_top`, `comp01_ennreal`). |
| Section 3, Subsections 3.2 & 3.3 (Theorems 8, 9 & 10) | [`Papers/arxiv_2410_00830/ComplementaryResults.lean`](Papers/arxiv_2410_00830/ComplementaryResults.lean) | Theorem 8 (`\label{consobfrac}`, $J_{t_0, t}^\alpha : L^1 \to W_{RL}^{\gamma, 1}$ boundedness `consobfrac`, `consobfrac_integer_sobolev_bound`), Theorem 9 (`\label{infcase1}`, $J_{t_0, t}^\alpha : L^\infty \to H^{0, \alpha}$ boundedness and non-inclusion `infcase1`, `infcase1_not_subset`), and Theorem 10 (`\label{infcase2}`, general $\alpha \ge 1$ on $L^\infty$ `infcase2_i`, `infcase2_ii`). |

## Formalization Notes

1. **Theorem 5 (`\label{lebsguecontinuity5}`, `main.tex:459, 471`, `arXiv:2410.00830v1`)**:
   In Theorem 5 (with $p \in (1, \infty)$, $n \in \mathbb{N}^\ast$, $\alpha = n + 1/p$, and
   $\gamma \ge 1/p'$), the text states $J_{t_0, t}^\alpha f \in BK_\gamma^{n, p}(t_0, t_1; X)$,
   while the displayed norm inequality on line 459 (and again in its proof on line 471) prints
   $J_{t_0, t}^{1/p} f$ instead of $J_{t_0, t}^\alpha f$:
   $$\|J_{t_0, t}^{1/p} f\|_{BK_\gamma^{n, p}(t_0, t_1; X)} \le M \|f\|_{L^p(t_0, t_1; X)}.$$
   Taken literally with order $1/p$ rather than $\alpha = n + 1/p$, this claim does not hold for
   any $n \ge 1$, $p > 1$, $t_0 < t_1$, and nontrivial Banach space $X$: for
   $\beta = (1 - 3/p)/2 \in (-1/p, 1 - 2/p)$ and $v \ne 0$, the power profile
   $f(s) = (s - t_0)^\beta v$ lies in $L^p(t_0, t_1; X)$, whereas the first weak derivative of
   $J_{t_0, \cdot}^{1/p} f$ is proportional to $(s - t_0)^{-(p + 1)/(2p)} v \notin L^p(t_0, t_1; X)$,
   so $J_{t_0, \cdot}^{1/p} f \notin BK_\gamma^{n, p}(t_0, t_1; X)$.
   - **Counterexample**: `Papers.arxiv_2410_00830.lebsguecontinuity5_literal_one_div_p_counterexample`
     and `Papers.arxiv_2410_00830.not_lebsguecontinuity5_literal_one_div_p`
     (`Papers/arxiv_2410_00830/CriticalBK.lean`, proved under standard Lean axioms).
   - **Repair**: Replacing $J_{t_0, t}^{1/p} f$ by the intended operator $J_{t_0, t}^\alpha f$
     ($\alpha = n + 1/p$, matching the theorem's own membership claim on line 457 and the
     derivative identity on line 467) restores the theorem and its displayed proof bound,
     formalized in `Papers.arxiv_2410_00830.lebsguecontinuity5`,
     `Papers.arxiv_2410_00830.bochnerBKNorm_rlFractionalIntegral_le_explicit`, and
     `Papers.arxiv_2410_00830.bochnerBKNorm_rlFractionalIntegral_le_proof_display`.

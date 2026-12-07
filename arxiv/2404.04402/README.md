# Formalization of `arxiv-2404.04402`

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Heinz H. Bauschke and Yuan Gao, *On a result by Baillon, Bruck, and Reich*, `arXiv:2404.04402v1` (dated April 5, 2024; staged from `short.tex`).

This formalization is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with no extra axioms or unproven assumptions. General Hilbert-space fixed-point and metric-projection results developed alongside this paper (`reich_krasnoselskiiMann_weak`, `baillon_bruck_reich_tendsto`, `convexProjection`, and `convexProjection_vadd`) live in `PaperLib.Analysis.FixedPoint.BaillonBruckReich`.

## Formalization Notes

The notes below record mathematical discrepancies observed while formalizing Heinz H. Bauschke and Yuan Gao, *On a result by Baillon, Bruck, and Reich* (`arXiv:2404.04402v1`, dated April 5, 2024; `short.tex`). All section, theorem, equation, and line citations below refer strictly to the compiled text before `\end{document}`.

---

### 1. Fact 1.1 (Reich's Weak Convergence Theorem): Omitted `[0, 1]` Parameter Bounds

1. **Source location**: `short.tex`, Section 1, equations (4)–(5) (lines 725–733) and Fact 1.1 (lines 738–750).
2. **Mathematical explanation**: Lines 725–728 introduce $(\lambda_n)_{n \in \mathbb{N}}$ only as a sequence in $\mathbb{R}$, and Fact 1.1 (line 740) assumes only $\sum_{n=0}^{\infty} (1 - \lambda_n)\lambda_n = +\infty$ without requiring $\lambda_n \in [0, 1]$ for all $n$. When parameters outside $[0, 1]$ are allowed, a finite prefix of negative terms $(1 - \lambda_n)\lambda_n < 0$ does not prevent the tail series from diverging to $+\infty$, yet a single over-relaxation $\lambda_0 > 1$ breaks Fejér monotonicity (and can prevent convergence, or violate distance non-expansion at the first step). For example, on $X = \mathbb{R}$ with $R(x) = -x$ ($\mathrm{Fix}(R) = \{0\}$), $x_0 = 1$, $\lambda_0 = 2$, and $\lambda_n = \frac{1}{2}$ for $n \ge 1$, we have
   $$\sum_{n=0}^{N-1} (1 - \lambda_n)\lambda_n = -2 + \frac{N - 1}{4} \xrightarrow[N\to\infty]{} +\infty,$$
   while $x_1 = (1 - 2) \cdot 1 + 2 \cdot (-1) = -3$, so $|x_1 - 0| = 3 > 1 = |x_0 - 0|$.
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_04402/Basic.lean`):
   - `Papers.arxiv_2404_04402.not_reich_without_Icc`: constructs $(R, \lambda, x_0)$ on $\mathbb{R}$ satisfying linearity and $1$-Lipschitz continuity of $R$, $(\mathrm{Fix}(R)).\mathrm{Nonempty}$, and $\sum_{n < N} (1 - \lambda_n)\lambda_n \to +\infty$, while $\neg \mathrm{IsFejerMonotone}(\mathrm{Fix}(R), x)$.
4. **Sharp amended statement** (`Papers/arxiv_2404_04402/Basic.lean`):
   - `Papers.arxiv_2404_04402.reich_weak_convergence_repaired`: adds `∀ n, lam n ∈ Set.Icc 0 1` alongside `Tendsto (fun N ↦ ∑ n ∈ Finset.range N, (1 - lam n) * lam n) atTop atTop` (proved equivalent to `¬ Summable (fun n ↦ lam n * (1 - lam n))` in `tendsto_sum_atTop_iff_not_summable_of_Icc`), proving weak convergence to a fixed point, $x_n - R x_n \to 0$, and Fejér monotonicity with respect to $\mathrm{Fix}(R)$.

---

### 2. Subsection 3.1 (Averaged Mappings): Attainment of the Minimum in $\kappa(S)$ and Domain of $1 / (2\kappa(R))$

1. **Source location**: `short.tex`, Subsection 3.1, equations (22)–(24) (lines 1051–1073), relying on Section 2, equation (12) (line 811).
2. **Mathematical explanation**:
   - Equation (22) (line 1054) defines the modulus of averagedness $\kappa(S) := \min\{\kappa \in [0, 1] \mid S\text{ is }\kappa\text{-averaged}\}$. For general nonlinear nonexpansive mappings $S$, this infimum need not be attained as a minimum: if $S(x) = x + c$ on a nontrivial Hilbert space with $c \neq 0$, then for every $\kappa \in (0, 1]$ we have $S = (1 - \kappa)\mathrm{Id} + \kappa N_\kappa$ with the $1$-Lipschitz translation $N_\kappa(x) = x + \kappa^{-1} c$, so $\{\kappa \in [0, 1] \mid S\text{ is }\kappa\text{-averaged}\} = (0, 1]$ has infimum $0$, yet $S \neq \mathrm{Id}$ is not $0$-averaged. When $S = R$ is *linear* nonexpansive (as in the remainder of Subsection 3.1, where $R$ satisfies the paper's standing assumptions from Sections 1–2), the minimum IS attained (`isKappaAveraged_kappaModulus_linear`).
   - Equation (23) (lines 1060–1067, specifically line 1066) writes $\overline{\lambda}_R = \frac{1}{2\kappa(R)}$, which implicitly relies on the Section 2 standing assumption $R \neq \mathrm{Id}$ (equation (12), `short.tex`, line 811) so that $X \smallsetminus \mathrm{Fix}(R) \neq \varnothing$ and $\kappa(R) > 0$ (when $R = \mathrm{Id}$, $\kappa(\mathrm{Id}) = 0$ and the infimum $\overline{\lambda}_R$ in equation (15) is over the empty set).
3. **Compiling Lean counterexample** (`Papers/arxiv_2404_04402/Variants.lean`):
   - `Papers.arxiv_2404_04402.not_isKappaAveraged_kappaModulus_of_add_const`: constructs a `1`-Lipschitz map `S x = x + c` (`c ≠ 0`) on any nontrivial real inner product space satisfying `¬ IsKappaAveraged (kappaModulus S) S`.
4. **Sharp amended theorems** (`Papers/arxiv_2404_04402/Variants.lean`):
   - `Papers.arxiv_2404_04402.isKappaAveraged_kappaModulus_linear`: proves that for every linear `1`-Lipschitz operator `R`, `IsKappaAveraged (kappaModulus R) R` holds (`kappaModulus R` is a minimum).
   - `Papers.arxiv_2404_04402.kappaModulus_pos_of_ne_id` and `Papers.arxiv_2404_04402.criticalParam_eq_inv_two_mul_kappaModulus`: prove `0 < kappaModulus R` and `criticalParam R = 1 / (2 * kappaModulus R)` under the standing assumption `R ≠ id`.

## Source & Attribution

- **Title**: *On a result by Baillon, Bruck, and Reich*
- **Author(s)**: Heinz H. Bauschke and Yuan Gao
- **Source**: https://arxiv.org/abs/2404.04402v1 (`arXiv:2404.04402v1`, dated April 5, 2024; source file `short.tex`)
- **Copyright**: Copyright © 2024 Heinz H. Bauschke and Yuan Gao, retained under the license below.
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — https://creativecommons.org/licenses/by/4.0/ (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The source work and this adapted formalization are provided as-is without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2404_04402.lean`, `Papers/arxiv_2404_04402/*.lean`, `README.md`) is an AI-generated adaptation derived from the source preprint.
- **Non-Endorsement**: No endorsement of this formalization or its maintainers by Heinz H. Bauschke or Yuan Gao is implied.

## Module Map & Section Correspondence

- **Umbrella module**: `Papers/arxiv_2404_04402.lean` (`Papers.arxiv_2404_04402`)
- **`Papers/arxiv_2404_04402/Basic.lean`** — Underrelaxation operators, nonhomogeneous iterations, and Section 1 background facts (`short.tex`, Section 1, lines 697–775):
  - `relaxedOp`, `relaxedOpCLM` (equation (5)): $T_\lambda = (1 - \lambda)\mathrm{Id} + \lambda R$, together with `relaxedSeq` ($x_{n+1} = T_{\lambda_n} x_n$).
  - `clmOfLinearNonexpansive`, `fixProj`, `fixProj_linear_eq_starProjection`: canonical Hilbert fixed-point projection $P_{\mathrm{Fix}\,R}$.
  - `not_reich_without_Icc` and `reich_weak_convergence_repaired` (Fact 1.1): counterexample when $\lambda_n \in [0, 1]$ is omitted and repaired Reich weak convergence theorem with $\lambda_n \in [0, 1]$ and $\sum_n (1 - \lambda_n)\lambda_n = +\infty$.
  - `baillon_bruck_reich_const`, `baillon_bruck_reich_const_linear` (Fact 1.2): Baillon–Bruck–Reich strong convergence for constant $\lambda \in (0, 1)$.
- **`Papers/arxiv_2404_04402/MainTheorem.lean`** — Step-size optimization, operator commutativity, and the main theorem (`short.tex`, Section 1, Theorem 1.3 & Section 2, lines 779–1037):
  - `pointwiseOptimalStep`, `one_half_le_pointwiseOptimalStep`, `proposition_2_1` (Proposition 2.1): $\lambda_x = \frac{\langle x, x - Rx\rangle}{\|x - Rx\|^2} \ge \frac{1}{2}$, $[\varepsilon, 1 - \varepsilon] \subseteq [\varepsilon, 2\lambda_x - \varepsilon]$, and $\|T_{\lambda_x} x\| \le \|T_\lambda x\| \le \|T_\varepsilon x\|$.
  - `criticalParam` (equation (15)), `one_half_le_criticalParam`, `norm_relaxedOp_le_of_mem_Icc`, `corollary_2_2` (Corollary 2.2): $\overline{\lambda}_R \ge \frac{1}{2}$ and $\|T_\lambda x\| \le \|T_\mu x\|$ for $\mu \in (0, \frac{1}{2}]$, $\lambda \in [\mu, 2\overline{\lambda}_R - \mu]$.
  - `relaxedOp_comp_comm` (Lemma 2.3): commutativity $T_\lambda T_\mu = T_\mu T_\lambda$.
  - `relaxedOpComp`, `norm_relaxedOpComp_sub_le` (Proposition 2.4): norm comparison along finite operator compositions.
  - `main_theorem_ne_id` (Theorem 2.5), `main_theorem_linear`, and `main_theorem` (Theorem 1.3): strong convergence $x_n \to P_{\mathrm{Fix}\,R} x_0$ for all linear nonexpansive $R$ (both $R \neq \mathrm{Id}$ and $R = \mathrm{Id}$) whenever $\varepsilon \le \lambda_n \le 1 - \varepsilon$ with $\varepsilon > 0$.
- **`Papers/arxiv_2404_04402/Variants.lean`** — Section 3 variants (`short.tex`, Section 3, lines 1043–1265):
  - Subsection 3.1 (Averaged mappings, Theorem 3.1; lines 1049–1108): `IsKappaAveraged`, `kappaModulus`, `isKappaAveraged_iff_norm_sq`, `isKappaAveraged_iff_two_mul_kappa`, `isKappaAveraged_linear_iff`, `isKappaAveraged_kappaModulus_linear`, `not_isKappaAveraged_kappaModulus_of_add_const`, `kappaModulus_pos_of_ne_id`, `criticalParam_eq_inv_two_mul_kappaModulus` ($\overline{\lambda}_R = \frac{1}{2\kappa(R)}$), `criticalParam_gt_one_half_iff_kappaModulus_lt_one` ($\overline{\lambda}_R > \frac{1}{2} \iff \kappa(R) < 1$), `main_theorem_averaged`, and `main_theorem_averaged_clm`.
  - Subsection 3.2 (Affine mappings; lines 1114–1231): `affine_fixedPoints_shift` (Fact 3.2), `relaxedOp_affine_eq`, `relaxedOpComp_affine_eq` (Corollary 3.3), `main_theorem_affine`, and `main_theorem_affine_clm` (Theorem 3.4, which reduces to `main_theorem_linear` and holds for every linear nonexpansive $R$ including $R = \mathrm{Id}$).
  - Subsection 3.3 (aBBR adaptive algorithm; lines 1235–1265): `abBRParam`, `abBRStep`, `abBRSeq`, `abBR_convergence`, and `abBR_convergence_clm` (Theorem 3.5).
- **`Papers/arxiv_2404_04402/Examples.lean`** — Concrete 2D numerical-experiment operators (`short.tex`, Subsection 3.3, lines 1267–1303):
  - `diag2Op`, `exampleMatA` ($R = \mathrm{diag}(0.7, 0.2)$ with $\overline{\lambda}_R > 1$, matching Figure 1(a) where $\lambda_{\mathrm{opt}} = 1 - \varepsilon$), `exampleMatB` ($R = \mathrm{diag}(-0.9, 0.5)$ with $\overline{\lambda}_R \le \frac{10}{19} < 1$, matching Figure 1(b) where $\lambda_{\mathrm{opt}} < 1 - \varepsilon$), and explicit `EuclideanSpace ℝ (Fin 2)` convergence witnesses (`exampleMatA_bbr_witness`, `exampleMatA_abbr_witness`, `exampleMatB_bbr_witness`, `exampleMatB_abbr_witness`). (The randomized iteration-count plots in Figure 1 of the preprint are not reproduced.)

## Verification Commands

```bash
lake build
lake exe runLinter --no-build
lake exe axioms --module Papers.arxiv_2404_04402
```

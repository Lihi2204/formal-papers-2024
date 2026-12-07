# Boundedness of Fractional Integrals and Fractional Derivatives on Laguerre Lipschitz Spaces

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of He Wang, Jizheng Huang, and Yu Liu, *Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz spaces* (`arXiv:2408.09165v1`, 2024-08-17).

## Source & Attribution

- **Title**: *Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz spaces*
- **Author(s)**: He Wang, Jizheng Huang, Yu Liu
- **Copyright**: Dedicated to the public domain under CC0 1.0 Universal (CC0 1.0) Public Domain Dedication.
- **Source**: https://arxiv.org/abs/2408.09165v1 (`arXiv:2408.09165v1`, 2024-08-17); arXiv math.AP (2024)
- **Source Paper License**: CC0 1.0 Universal (CC0 1.0) Public Domain Dedication (https://creativecommons.org/publicdomain/zero/1.0/, legal code: https://creativecommons.org/publicdomain/zero/1.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 4(b) of CC0 1.0; see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, intermediate lemmas, propositions, and main theorems of `arXiv:2408.09165v1` (`main.tex`, compiled analytical results; the paper contains no numerical or empirical sections) are formalized strictly inside `namespace Papers.arxiv_2408_09165` and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms and zero `sorry`s.

Four statement/proof discrepancies found in `main.tex` are both refuted (where false as literally written) and sharply repaired under standard Lean axioms (detailed in [Formalization Notes](#formalization-notes)):

- **Proposition 3.3 (eq. (27), `main.tex:639-651`)**: the literal inequality `‖P_t^α f - f‖_∞ ≤ A_β(f) t^β` omits `1 / β`. It is refuted by `Papers.arxiv_2408_09165.proposition_3_3_counterexample` and repaired as `‖P_t^α f - f‖_{L^∞(μ_α)} ≤ (A_β(f) / β) t^β` in `Papers.arxiv_2408_09165.eLpNorm_top_poissonLaguerreSemigroup_sub_le`.
- **Proposition 4.6(ii) (eq. (42), `main.tex:1034-1038`)**: the literal inequality `‖(P_t^α - I)^n f‖_∞ ≤ A_β(f) t^β` (`β > 1`) omits `n / β`. It is refuted by `Papers.arxiv_2408_09165.proposition_eq29_counterexample` and repaired as `(n / β) A_β(f) t^β` in `Papers.arxiv_2408_09165.eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_lip_le`.
- **Bessel–Laguerre potential eigenfunction formula (`main.tex:656-661`)**: the integral definition (eq. (28)) satisfies `J_λ^α L_k^α = (1 + √|k|)^{-λ} L_k^α` (`besselLaguerrePotential_laguerrePolyMulti`) rather than the formal `(1 + |k|)^{-λ/2} L_k^α`, which is refuted under all standing hypotheses by `Papers.arxiv_2408_09165.not_eq_besselLaguerrePotential_rpow_half`. Theorem 4.1 depends only on eq. (28) and holds verbatim.
- **Intermediate proof-step signs for `c_λ` and `c_λ^k` (`main.tex:789-799, 1068, 1144`)**: intermediate upper bounds use `|c_λ^k|⁻¹` since `(-1)^k c_λ^k > 0` (`fracDerivConst_sign_pos`), while operator definitions retain the exact signed `(c_λ^k)⁻¹`.

Where the analytical arguments hold without `α_i > -1/2` (Lemma 2.1, Remark 3.1, Proposition 3.1, Proposition 3.2, and Theorems 4.1–4.4), the main theorems are proved for the full parameter range `∀ i, -1 < α i` (with restricted-hypothesis signatures also exposed where the source specifies `α_i > -1/2` or `β < 1`). The formalization builds directly on canonical `Mathlib` probability/Gamma/measure/Lp APIs, `TauCeti` modified Bessel functions and one-sided 1/2-stable Lévy distributions, and `PaperLib.Analysis.OrthogonalPolynomials.LaguerreBounds.{Defs,HilleHardy}` multivariate Laguerre ODE and Hille–Hardy machinery.

## Module Structure

- `Papers/arxiv_2408_09165.lean`: top-level barrel re-exporting all submodules.
- `Papers/arxiv_2408_09165/Basic.lean`: `posOrthant`, `laguerreMeasureMulti`, mutual absolute continuity with Lebesgue volume on `(0, ∞)^d`, `laguerrePolyMulti`, `orthoLaguerrePolyMulti`, `laguerreOp` (eq. (1)), `orthoLaguerreHilbertBasisMulti`, and the 1/2-stable `subordinatorDensity` / `subordinatorMeasure` (Laplace transform, convolution semigroup, `∂_t^k g` scaling and `L^1` bounds, `∂_t^2 g = ∂_s g`).
- `Papers/arxiv_2408_09165/ForwardDiff.lean`: `forwardDiff` (eq. (37)), composition and differentiation identities (Lemma 4.1, eq. (38)), nested integral `iteratedIntervalIntegral`, and Proposition 4.5 (eqs. (39)–(40)).
- `Papers/arxiv_2408_09165/HeatSemigroup.lean`: `laguerreHeatKernel` (eq. (3)), `laguerreLebesgueHeatKernel` (eq. (8)), `laguerreHeatSemigroup` (eq. (2)), normalization `T_t^α 1 = 1`, `L^∞`/`L^2` contraction, spatial continuity, eigenfunctions `T_t^α L_k^α = e^{-t|k|} L_k^α`, and semigroup law `T_s^α (T_t^α f) = T_{s+t}^α f`.
- `Papers/arxiv_2408_09165/PoissonSemigroup.lean`: `poissonLaguerreKernel` (eq. (9)), `poissonLaguerreSemigroup` (eqs. (6)–(7)), `P_t^α 1 = 1`, eigenfunctions, semigroup law, `L^2` convergence `P_t^α f → f`, smooth `∂_t^k P_t^α f`, Lemma 2.1 (eqs. (10)–(11)), and Remark 3.1 `L^∞` decay (eq. (22)).
- `Papers/arxiv_2408_09165/Lipschitz.lean`: `laguerreLipOrder`, `HasLaguerreDerivBound`, `IsLaguerreLipschitz`, `laguerreLipschitzConst`, `laguerreLipschitzNorm`, `laguerreLipschitzSubspace` (Definition 3.1, eq. (21)), Remark 3.1 (eq. (22)), Proposition 3.1 (eqs. (23)–(26)), Proposition 3.2, repaired Proposition 3.3 (eq. (27)), and Proposition 4.6 difference bounds (eq. (41), repaired eq. (42)).
- `Papers/arxiv_2408_09165/BesselPotential.lean`: `besselLaguerrePotential` (eq. (28)), exact eigenfunction `(1 + √|k|)^{-λ}` and disproof of `(1 + |k|)^{-λ/2}`, Theorem 4.1 (eqs. (29)–(30)), `laguerreAvgZeroProj`, and `laguerreFractionalIntegral` (eq. (31)).
- `Papers/arxiv_2408_09165/FractionalDeriv.lean`: `fracDerivConst` (`c_λ^k`), `fracDerivOrder`, `laguerreFracDeriv` (eqs. (32), (34)), `besselLaguerreFracDeriv` (Section 4 unnumbered `0 < λ < 1` representation, eq. (35), and the damped forward-difference identity in the proof of Theorem 4.4(ii)), eigenfunction identities, and Theorems 4.2, 4.3, and 4.4.
- `Papers/arxiv_2408_09165/LipschitzErrataBase.lean` & `Papers/arxiv_2408_09165/LipschitzErrata.lean`: explicit 1D exponential counterexamples refuting literal eq. (27) (Proposition 3.3) and eq. (42) (Proposition 4.6(ii)).

## Paper-to-Lean Correspondence

| Paper Item | Source Location | Lean Declaration (`Papers.arxiv_2408_09165.*`) |
| :--- | :--- | :--- |
| `(0, ∞)^d`, `μ_α`, `L_k^α`, `ℒ^α` (eq. (1)) | `main.tex:104-142` | `posOrthant`, `laguerreMeasureMulti`, `laguerrePolyMulti`, `orthoLaguerrePolyMulti`, `laguerreOp`, `laguerreOp_laguerrePolyMulti`, `orthoLaguerreHilbertBasisMulti` |
| Heat kernel `G_t^α`, `T_t^α` (eqs. (2)–(3), (8)) | `main.tex:144-160, 218-245` | `laguerreHeatKernel`, `laguerreLebesgueHeatKernel`, `laguerreHeatSemigroup`, `integral_laguerreHeatKernel_eq_one`, `laguerreHeatSemigroup_eq_setIntegral_posOrthant` |
| Heat eigenfunctions & semigroup | `main.tex:265-288` | `laguerreHeatSemigroup_laguerrePolyMulti`, `eLpNorm_two_laguerreHeatSemigroup_le`, `laguerreHeatSemigroup_add` |
| Poisson semigroup `P_t^α`, `g(t,s)`, `p_t^α` (eqs. (6)–(7), (9)) | `main.tex:219-260` | `subordinatorDensity`, `subordinatorMeasure`, `poissonLaguerreKernel`, `poissonLaguerreSemigroup`, `poissonLaguerreSemigroup_eq_change_var`, `poissonLaguerreSemigroup_eq_setIntegral_kernel` |
| Poisson eigenfunctions & `L^2` limit | `main.tex:262-288` | `poissonLaguerreSemigroup_one`, `poissonLaguerreSemigroup_laguerrePolyMulti`, `poissonLaguerreSemigroup_add`, `tendsto_eLpNorm_two_poissonLaguerreSemigroup_sub` |
| Lemma 2.1 (eqs. (10)–(11)) | `main.tex:292-512` | `integral_abs_deriv_poissonLaguerreKernel_le_of_le_one`, `integral_abs_deriv_poissonLaguerreKernel_le_of_one_lt`, `integral_abs_deriv_poissonLaguerreKernel_le_of_mixed`, `integral_abs_deriv_poissonLaguerreKernel_le`, `integral_abs_iteratedDeriv_poissonLaguerreKernel_le` |
| Definition 3.1 (eq. (21)) | `main.tex:520-533` | `laguerreLipOrder`, `HasLaguerreDerivBound`, `IsLaguerreLipschitz`, `laguerreLipschitzConst`, `laguerreLipschitzNorm`, `laguerreLipschitzSubspace` |
| Remark 3.1 (eq. (22)) | `main.tex:534-547` | `eLpNorm_top_iteratedDeriv_poissonLaguerreSemigroup_le`, `exists_const_hasLaguerreDerivBound_of_nhdsGT`, `hasLaguerreDerivBound_of_nhdsGT` |
| Proposition 3.1 & Remark 3.2 (eqs. (23)–(26)) | `main.tex:549-606` | `hasLaguerreDerivBound_succ_of`, `hasLaguerreDerivBound_of_succ`, `exists_const_hasLaguerreDerivBound_le`, `exists_hasLaguerreDerivBound_iff`, `isLaguerreLipschitz_of_hasLaguerreDerivBound` |
| Proposition 3.2 | `main.tex:609-612` | `exists_laguerreLipschitzNorm_le_of_lt`, `isLaguerreLipschitz_mono` |
| Proposition 3.3 (eq. (27)) | `main.tex:639-651` | Repaired: `ae_abs_poissonLaguerreSemigroup_sub_le`, `eLpNorm_top_poissonLaguerreSemigroup_sub_le`; Literal refuted: `proposition_3_3_counterexample` |
| Bessel potential `J_λ^α` (eq. (28)) & eigenfunction | `main.tex:653-672` | `besselLaguerrePotential`, `besselLaguerrePotential_laguerrePolyMulti`; Literal `(1 + \|k\|)^{-λ/2}` refuted: `besselLaguerrePotential_witness_one`, `not_eq_besselLaguerrePotential_rpow_half` |
| Theorem 4.1 (eqs. (29)–(30)) | `main.tex:676-734` | `poissonLaguerreSemigroup_besselLaguerrePotential`, `eLpNorm_top_poissonLaguerreSemigroup_besselLaguerrePotential_le`, `besselLaguerrePotential_bounded_lipschitz` |
| Fractional integral `I_λ^α` (eq. (31)) | `main.tex:736-758` | `laguerreAvgZeroProj`, `laguerreFractionalIntegral`, `integral_laguerrePolyMulti_eq_zero`, `laguerreFractionalIntegral_laguerrePolyMulti` |
| Laguerre fractional derivative `D_λ^α` (eqs. (32), (34)) | `main.tex:763-777, 956-970` | `fracDerivConst`, `fracDerivOrder`, `laguerreFracDeriv`, `laguerreFracDeriv_eq_of_lt_one`, `laguerreFracDeriv_laguerrePolyMulti` |
| Theorem 4.2 | `main.tex:780-848` | `laguerreFracDeriv_bounded_lipschitz_of_lt_one`, `laguerreFracDeriv_bounded_lipschitz_of_pos` |
| Bessel fractional derivative `𝒟_λ^α` (Section 4 unnumbered `0 < λ < 1` formula, eq. (35), and Theorem 4.4(ii) damped forward-difference identity) | `main.tex:850-864, 960-970, 1173-1176` | `besselLaguerreFracDeriv`, `besselLaguerreFracDeriv_eq_of_lt_one`, `besselLaguerreFracDeriv_laguerrePolyMulti`, `forwardDiff_exp_neg_mul_poissonLaguerreSemigroup` |
| Theorem 4.3 | `main.tex:866-954` | `besselLaguerreFracDeriv_bounded_lipschitz_of_lt_one`, `besselLaguerreFracDeriv_bounded_lipschitz_of_pos` |
| Theorem 4.4 | `main.tex:973-1259` | `laguerreFracDeriv_bounded_lipschitz`, `besselLaguerreFracDeriv_bounded_lipschitz`, `laguerreFracDeriv_bounded_lipschitz_of_pos`, `besselLaguerreFracDeriv_bounded_lipschitz_of_pos` |
| Lemma 4.1 (eqs. (37)–(38)) | `main.tex:989-1012` | `forwardDiff`, `forwardDiff_eq_comp_left`, `forwardDiff_eq_comp_right`, `iteratedIntervalIntegral`, `forwardDiff_eq_iteratedIntervalIntegral`, `hasDerivAt_forwardDiff_step`, `iteratedDeriv_forwardDiff` |
| Proposition 4.5 (eqs. (39)–(40)) | `main.tex:1015-1024` | `abs_forwardDiff_le_of_iteratedDeriv_le` |
| Proposition 4.6 (eqs. (41)–(42)) | `main.tex:1028-1038` | `eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_le` (eq. (41)); Repaired eq. (42): `eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_lip_le`; Literal eq. (42) refuted: `proposition_eq29_counterexample` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2408_09165
lake exe axioms --module Papers.arxiv_2408_09165
```

## Formalization Notes

### Statement Discrepancies and Proof-Sign Notes (`arXiv:2408.09165v1`)

This note records factual statement discrepancies and proof-sign corrections identified while formalizing He Wang, Jizheng Huang, and Yu Liu, *Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz spaces* (`arXiv:2408.09165v1`, `main.tex`, 2024-08-17). All refutations and sharp repairs below are formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Missing factor `1 / β` in Proposition 3.3 (eq. (27))

- **Source location**: `main.tex:639-651` (`arXiv:2408.09165v1`).
- **Literal compiled claim**: For $f \in Lip_\beta(\mu_\alpha)$ and $0 < \beta < 1$,
  $$\|P_t^\alpha f - f\|_\infty \le A_\beta(f)\, t^\beta,$$
  evaluated in the proof via $A_\beta(f) \int_0^t s^{-1 + \beta}\, ds = A_\beta(f) t^\beta$.
- **Mathematical discrepancy**: The integral satisfies $\int_0^t s^{-1 + \beta}\, ds = t^\beta / \beta$, so the factor $1 / \beta$ was omitted. As $\beta \to 0^+$, $(A_\beta(f) / \beta)\, t^\beta$ cannot be absorbed into $A_\beta(f)\, t^\beta$.
- **Lean counterexample**: `Papers.arxiv_2408_09165.proposition_3_3_counterexample` (`Papers/arxiv_2408_09165/LipschitzErrata.lean`), paired with `Papers.arxiv_2408_09165.hasLaguerreDerivBound_exp_neg_one` (`Papers/arxiv_2408_09165/LipschitzErrataBase.lean`). Taking $d = 1$, $\alpha = 0$, $\beta = 1/400$, $t = 16$, and $f(y) = e^{-y_0}$, we have $f \in Lip_{1/400}(\mu_0)$ with $A_{1/400}(f) \le 487/1000$ and $A_{1/400}(f)\, 16^{1/400} < 499/1000$, while on $(0, 1/10000)$ we have $f(x) \ge 9999/10000$ and $P_{16}^0 f(x) \le 10001/20000$, yielding $\|P_{16}^0 f - f\|_{L^\infty(\mu_0)} \ge 499/1000 > A_{1/400}(f)\, 16^{1/400}$.
- **Sharp repair**: `Papers.arxiv_2408_09165.ae_abs_poissonLaguerreSemigroup_sub_le` and `Papers.arxiv_2408_09165.eLpNorm_top_poissonLaguerreSemigroup_sub_le` (`Papers/arxiv_2408_09165/Lipschitz.lean`) prove
  $$\|P_t^\alpha f - f\|_{L^\infty(\mu_\alpha)} \le \frac{A_\beta(f)}{\beta}\, t^\beta$$
  for all $\alpha \in (-1, \infty)^d$, $0 < \beta < 1$, and $t > 0$. Downstream applications (such as Theorem 4.2) use this sharp bound without obstruction.

---

### 2. Missing factor `n / β` in Proposition 4.6(ii) (eq. (42))

- **Source location**: `main.tex:1034-1038` (`arXiv:2408.09165v1`).
- **Literal compiled claim**: For $f \in Lip_\beta(\mu_\alpha)$ with $\beta > 1$ and $n$ the smallest integer strictly greater than $\beta$,
  $$\|(P_t^\alpha - I)^n f\|_\infty \le A_\beta(f)\, t^\beta.$$
- **Mathematical discrepancy**: Differentiating $\Delta_r^n(u(x, \cdot), 0)$ in $r$ produces $n\,\Delta_r^{n-1}(u'(x, \cdot), r)$, and integrating $n A_\beta(f) r^{\beta - 1}$ over $(0, t)$ yields $(n / \beta)\, A_\beta(f)\, t^\beta$. Because $n / \beta > 1$ whenever $\beta > 1$ (reaching nearly $2$ as $\beta \to 1^+$), the literal constant $A_\beta(f)$ is too small.
- **Lean counterexample**: `Papers.arxiv_2408_09165.proposition_eq29_counterexample` (`Papers/arxiv_2408_09165/LipschitzErrata.lean`), supported by `Papers/arxiv_2408_09165/LipschitzErrataBase.lean`. Taking $d = 1$, $\alpha = 0$, $\beta = 201/200$ ($n = 2$), $t = 1/2$, and $f(y) = e^{-4 y_0}$, verified interval estimates give $f \in Lip_{201/200}(\mu_0)$ with $A_{201/200}(f) \le 621072/1000000$, so $A_{201/200}(f)\,(1/2)^{201/200} < 312740/1000000$, while on $(0, 1/100000)$ we have $(P_{1/2}^0 - I)^2 f(x) > 312740/1000000$, so $\|(P_{1/2}^0 - I)^2 f\|_{L^\infty(\mu_0)} > A_{201/200}(f)\,(1/2)^{201/200}$.
- **Sharp repair**: `Papers.arxiv_2408_09165.ae_abs_forwardDiff_poissonLaguerreSemigroup_lip_le` and `Papers.arxiv_2408_09165.eLpNorm_top_forwardDiff_poissonLaguerreSemigroup_lip_le` (`Papers/arxiv_2408_09165/Lipschitz.lean`) prove
  $$\|(P_t^\alpha - I)^n f\|_{L^\infty(\mu_\alpha)} \le \frac{n}{\beta}\, A_\beta(f)\, t^\beta$$
  for all $\alpha \in (-1, \infty)^d$, $\beta > 1$, and $t > 0$. Downstream applications in Theorem 4.4 go through intact with this sharp bound.

---

### 3. Eigenvalue of the Bessel–Laguerre potential `𝒥_λ^α` (`main.tex:656-661`) vs. integral definition (eq. (28))

- **Source location**: `main.tex:656-661` and eq. (28) at `main.tex:668-672` (`arXiv:2408.09165v1`).
- **Literal compiled claim**: The text writes formally $\mathcal{J}_\lambda^\alpha = (I + \mathcal{L}^\alpha)^{-\lambda/2}$ and states
  $$\mathcal{J}_\lambda^\alpha L_k^\alpha(x) = \frac{1}{(1 + |k|)^{\lambda/2}}\, L_k^\alpha(x)$$
  for all Laguerre polynomials $L_k^\alpha$, followed by the subordinated integral formula (eq. (28)):
  $$\mathcal{J}_\lambda^\alpha f(x) = \frac{1}{\Gamma(\lambda)} \int_0^\infty s^{\lambda - 1} e^{-s} P_s^\alpha f(x)\, ds.$$
- **Mathematical discrepancy**: Because $P_s^\alpha L_k^\alpha = e^{-s \sqrt{|k|}} L_k^\alpha$, the Laplace integral (eq. (28)) evaluates on $L_k^\alpha$ to
  $$\frac{1}{(1 + \sqrt{|k|})^\lambda}\, L_k^\alpha(x),$$
  corresponding to $(I + \sqrt{\mathcal{L}^\alpha})^{-\lambda}$ rather than $(I + \mathcal{L}^\alpha)^{-\lambda/2}$. These two multipliers differ whenever $|k| > 0$ (even for $|k| = 1$, where $2^{-\lambda} \ne 2^{-\lambda/2}$).
- **Lean counterexample**: `Papers.arxiv_2408_09165.besselLaguerrePotential_witness_one` and `Papers.arxiv_2408_09165.not_eq_besselLaguerrePotential_rpow_half` (`Papers/arxiv_2408_09165/BesselPotential.lean`) refute the literal $(1 + |k|)^{-\lambda/2}$ identity under all standing hypotheses ($d \ge 1$, $\alpha_i > -1/2$, $\lambda > 0$, $x \in (0, \infty)^d$) using $d = 1$, $\alpha = 0$, $\lambda = 1$, $k = 1$, $x = 2 \in (0, \infty)^1$ (where $\mathcal{J}_1^0 L_1^0(2) = -1/2 \ne -1/\sqrt{2}$).
- **Resolution**: `Papers.arxiv_2408_09165.besselLaguerrePotential_laguerrePolyMulti` (`Papers/arxiv_2408_09165/BesselPotential.lean`) proves the exact eigenfunction identity $\mathcal{J}_\lambda^\alpha L_k^\alpha(x) = (1 + \sqrt{|k|})^{-\lambda} L_k^\alpha(x)$ for eq. (28). The proof of Theorem 4.1 (`main.tex:676-734`) uses only eq. (28) and holds verbatim (`besselLaguerrePotential_bounded_lipschitz`).

---

### 4. Formalization notes on proof-step signs (`c_λ` and `c_λ^k`)

- **Source locations**: `main.tex:777, 789-799, 863, 965-966, 1068-1086, 1144-1184, 1213-1250` (`arXiv:2408.09165v1`).
- **Details**: The normalization constant $c_\lambda^k = \int_0^\infty u^{-\lambda - 1} (e^{-u} - 1)^k\, du$ (with $c_\lambda = c_\lambda^1$) satisfies $(-1)^k c_\lambda^k > 0$ (`Papers.arxiv_2408_09165.fracDerivConst_sign_pos` and `fracDerivConst_one_neg` in `Papers/arxiv_2408_09165/FractionalDeriv.lean`), so $c_\lambda < 0$ for $0 < \lambda < 1$ and $c_\lambda^k < 0$ for odd $k$. In intermediate upper bounds of the proofs of Theorems 4.2 and 4.4 (`main.tex:789-799, 1068, 1144`), the paper pulls out $1 / c_\lambda$ and $1 / c_\lambda^k$ without absolute values. In the formalization, the operator definitions `laguerreFracDeriv` and `besselLaguerreFracDeriv` keep the exact signed $(c_\lambda^k)^{-1}$ so that the eigenfunction identities $D_\lambda^\alpha L_k^\alpha = |k|^{\lambda/2} L_k^\alpha$ and $\mathcal{D}_\lambda^\alpha L_k^\alpha = (1 + \sqrt{|k|})^\lambda L_k^\alpha$ hold with positive sign, while intermediate norm bounds in `FractionalDeriv.lean` use $|c_\lambda^k|^{-1} = ((-1)^k c_\lambda^k)^{-1}$.

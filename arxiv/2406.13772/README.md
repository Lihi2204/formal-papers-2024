# `arxiv-2406.13772` — A New Look at Subrepresentation Formulas

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Complete, `sorry`-free Lean 4 formalization of:

> Cong Hoang, Kabe Moen, and Carlos Pérez, *"A new look at subrepresentation formulas"*,
> `arXiv:2406.13772v1` (`main.tex`), verified under standard Lean
> axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Mathematical Overview

On $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`), this work establishes global and local pointwise
subrepresentation formulas and weighted $L^p(w) \to L^q(w)$ Sobolev estimates:

1. **Muckenhoupt $A_1$-weighted potential subrepresentation** (Theorem 2.1):
   for $w \in A_1$ and compactly supported Lipschitz $f$,
   $|f(x)| \le c_n [w]_{A_1} T_w(|\nabla f|)(x)$, where
   $T_w g(x) = \int_{\mathbb{R}^n} \frac{|x - y|}{w(B(x, |x - y|))} g(y) w(y)\,dy$.
2. **Rough singular integral maximal truncations** (Theorem 2.3; Theorem 2.5; Theorem 2.10):
   for homogeneous degree-zero mean-zero kernels $\Omega \in L^{n, \infty}(\mathbb{S}^{n-1})$
   (respectively $L^{n/\alpha, \infty}(\mathbb{S}^{n-1})$),
   $T_\Omega^\star f(x) \le c_n \|\Omega\|_{L^{n, \infty}(\mathbb{S}^{n-1})} [w]_{A_1} T_w(|\nabla f|)(x)$
   and
   $T_\Omega^\star f(x) \le c_n (1 - \alpha) \|\Omega\|_{L^{n/\alpha, \infty}(\mathbb{S}^{n-1})} [w]_{A_1} T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$.
3. **Fractional nonlinear derivative domination and $A_1$ fractional subrepresentation**
   (Lemma 2.6; Remark 2.7; Theorem 2.8):
   $(1 - \alpha) I_\alpha(\mathcal{D}^\alpha f)(x) \le c_{\alpha, n} I_1(|\nabla f|)(x)$ with
   $\lim_{\alpha \to 1^-} c_{\alpha, n} = \sigma(\mathbb{S}^{n-1})$, and
   $|f(x)| \le c_n (1 - \alpha) [w]_{A_1} T_{w, \alpha}(\mathcal{D}^\alpha f)(x)$ via the
   Bourgain–Brezis–Mironescu fractional Poincaré–Sobolev inequalities
   (equations (11), (12), and (10)).
4. **Weighted $L^p(w) \to L^q(w)$ potential and Sobolev inequalities** (Theorem 4.1; Remark 4.2;
   Corollaries 4.3 and 4.4): for doubling weights $w$ satisfying the
   lower Ahlfors condition $w(B(x, r)) \ge c \, r^d$ ($1 < p < d$, $1/p - 1/q = 1/d$),
   $\|T_w f\|_{L^q(w)} \le C_{w, p, d} \|f\|_{L^p(w)}$ via Hedberg's pointwise interpolation and
   the weighted Hardy–Littlewood maximal inequality, yielding $\|f\|_{L^{p^*}(w)} \le C \|\nabla f\|_{L^p(w)}$
   when $w \in A_1$ and $w(x) \ge c > 0$ a.e.

## Module Structure

- `Papers/arxiv_2406_13772.lean`: Top-level umbrella re-exporting all nine modules below.
- `Papers/arxiv_2406_13772/Operators.lean`: Muckenhoupt $A_1$ characteristic equivalence
  (`muckenhouptOneConst_eq_muckenhouptA1Char`), ball-dilation bounds
  (`withDensity_ball_mul_le_of_isMuckenhouptOne`), weighted potential operators `ePotentialOp`,
  `potentialOp`, `eFracPotentialOp`, `fracPotentialOp`, nonlinear fractional derivatives
  `eNonlinearFracDeriv`, `nonlinearFracDeriv`, and integrability/decay APIs.
- `Papers/arxiv_2406_13772/BetaDomination.lean`: Euclidean Beta / Riesz convolution identity
  (`integral_rieszKernel_mul`), explicit constant `fracRieszDominationConst`, Gamma identity
  (`one_sub_mul_Gamma_half`), Remark 2.7 limit $\alpha \to 1^-$ equal to $\sigma(\mathbb{S}^{n-1})$
  (`tendsto_fracRieszDominationConst_toSphere_real_univ`), and segment-Riesz bound.
- `Papers/arxiv_2406_13772/FractionalPoincare.lean`: Normalized Lorentz average
  `normalizedELorentzNorm`, $(1, 1)$ Bourgain–Brezis–Mironescu fractional Poincaré inequality
  (11) on balls and cubes (`exists_setLAverage_ball_sub_setAverage_le_bbm`,
  `exists_setLAverage_openCube_sub_setAverage_le_bbm`), and gradient domination of the BBM seminorm
  (`exists_bbm_seminorm_ball_le_setLAverage_gradient`).
- `Papers/arxiv_2406_13772/FractionalRelativeIsoperimetric.lean`: Fractional relative isoperimetric
  inequality on balls and cubes via symmetrization and polar tail estimates.
- `Papers/arxiv_2406_13772/FractionalPoincareLorentz.lean`: Lorentz $L^{(n/\alpha)', 1}$
  (12) and strong $L^{(n/\alpha)'}$ (10) fractional
  Poincaré–Sobolev inequalities on balls and cubes via the coarea formula and Marcinkiewicz
  rearrangement.
- `Papers/arxiv_2406_13772/RoughOperators.lean`: Homogeneous degree-zero rough kernels
  `IsHomogeneousDegZero`, truncated and maximal rough singular integrals `roughSingularTrunc`,
  `maximalRoughSingular`, `eMaximalRoughSingular`, polar weak-$L^p$ scaling, dyadic cancellation
  and telescoping "holes" lemmas, and $A_1$ annulus-to-potential bounds.
- `Papers/arxiv_2406_13772/Subrepresentation.lean`: Theorem 2.1, Theorem 2.3,
  Lemma 2.6, and Theorem 2.8 in both extended-nonnegative and real-valued Bochner forms.
- `Papers/arxiv_2406_13772/RoughFractional.lean`: Theorem 2.5, Theorem 2.10,
  and planar non-vacuity witness
  (`exists_planar_rough_fractional_subrepresentation_witness`).
- `Papers/arxiv_2406_13772/WeightedBounds.lean`: Hedberg interpolation, Theorem 4.1,
  Remark 4.2 sharpness witness $|x|^{-1/2}$ on $\mathbb{R}$ (`not_lowerAhlfors_halfInvAbsWeight`),
  Lebesgue differentiation equivalence (`lowerAhlfors_ball_of_ae_le`, `ae_le_of_lowerAhlfors_ball`),
  Corollary 4.3 (`eLpNorm_potentialOp_le_of_ae_lower_bound`), $\lambda \ge 1$ $A_1$ ball-scaling
  repair (`withDensity_ball_mul_le_of_isMuckenhouptOne_ge_one`) with $0 < \lambda < 1$
  counterexample on $\mathbb{R}^2$ (`exists_counterexample_muckenhouptOne_ball_scaling_lt_one`),
  Corollary 4.4 (`eLpNorm_le_eLpNorm_gradient_of_isMuckenhouptOne`), and joint non-vacuity witness
  on $\mathbb{R}^3$ (`exists_spatial_weighted_sobolev_witness`).

## Upstream Infrastructure Reuse

Built directly on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers and theorems:
- `EuclideanSpace ℝ (Fin n)`, `MeasureTheory.volume`, `MeasureTheory.Measure.withDensity`,
  `MeasureTheory.eLpNorm`, `MeasureTheory.MemLorentz`, `MeasureTheory.eLorentzNorm`,
  `Besicovitch.vitaliFamily`, and `VitaliFamily.ae_tendsto_lintegral_div`.
- `TauCeti.Analysis.Calculus.Gradient`, `TauCeti.Analysis.Sobolev.Poincare.Wirtinger.W1p`,
  `TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz`, `TauCeti.MeasureTheory.Integral.Average`, and
  `TauCeti.MeasureTheory.Integral.UncenteredMaximalFunction`.
- `PaperLib.Analysis.Harmonic.Muckenhoupt.Defs`,
  `PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.Basic`,
  `PaperLib.Analysis.HarmonicAnalysis.MuckenhouptWeight.WeightedMaximal`,
  `PaperLib.Analysis.MetricMeasure.DoublingMeasure`,
  `PaperLib.Analysis.MetricMeasure.MaximalFunction`,
  `PaperLib.Analysis.Sobolev.WeightedPoincareSobolev.Truncation`, and
  `PaperLib.MeasureTheory.Function.CalderonNormability`.

## Formalization Notes

Source: `main.tex` (`arXiv:2406.13772v1`,
*"A new look at the subrepresentation formulas"*, Cong Hoang, Kabe Moen, and Carlos Pérez).

### 1. Domain Restriction $\lambda \ge 1$ in the Muckenhoupt $A_1$ Ball-Scaling Bound (Section 4, Lines 1004–1005)

1. **Exact source location**: `main.tex`, Section 4 (*Consequences of
   our main results*), lines 1003–1005:
   > From [G] (Proposition 9.1.5), if $w\in A_1$, then $w$ is doubling; more precisely, we have
   > $$w(B(x,\lambda r))\leq \lambda^n[w]_{A_1}w(B(x,r))$$
   > for all $x\in\mathbb{R}^n$, all $r>0$ and all $\lambda>0$.

2. **Explanation of the counterexample**: When $\lambda \ge 1$, the monotonicity
   $\operatorname*{ess\,inf}_{B(x, \lambda r)} w \le \operatorname*{ess\,inf}_{B(x, r)} w$ combined
   with $|B(x, \lambda r)| = \lambda^n |B(x, r)|$ yields
   $$w(B(x, \lambda r)) \le |B(x, \lambda r)| \, [w]_{A_1} \, \operatorname*{ess\,inf}_{y \in B(x, \lambda r)} w(y) \le \lambda^n [w]_{A_1} \, w(B(x, r)).$$
   When $0 < \lambda < 1$, however, $B(x, \lambda r) \subsetneq B(x, r)$ and the right-hand side
   shrinks as $\lambda^n$, whereas $w(B(x, \lambda r))$ can decay at a slower rate $\lambda^{n - \gamma}$
   near a singularity of $w$. Concretely, on $\mathbb{R}^2$ ($n = 2$), the radial weight
   $w(y) = |y|^{-1}$ belongs to $A_1$ with $1 \le [w]_{A_1} < \infty$, while
   $w(B(0, \lambda r)) = \lambda \, w(B(0, r))$. Choosing $x = 0$, $r = 1$, and
   $0 < \lambda < \min(1, [w]_{A_1}^{-1})$ gives
   $$w(B(0, \lambda)) = \lambda \, w(B(0, 1)) > \lambda^2 [w]_{A_1} \, w(B(0, 1)).$$

3. **Compiling Lean counterexample**:
   `Papers.arxiv_2406_13772.exists_counterexample_muckenhouptOne_ball_scaling_lt_one` in
   `Papers/arxiv_2406_13772/WeightedBounds.lean` constructs the weight $w(y) = \|y\|^{-1}$ on
   `EuclideanSpace ℝ (Fin 2)` (`n = 2`), proves `MeasureTheory.IsMuckenhouptOne volume w`, and
   exhibits $x = 0$, $r > 0$, and $\lambda \in (0, 1)$ for which
   $\lambda^2 [w]_{A_1} w(B(x, r)) < w(B(x, \lambda r))$.

4. **Sharp amended theorem and unaffected downstream results**:
   - `Papers.arxiv_2406_13772.withDensity_ball_mul_le_of_isMuckenhouptOne_ge_one` (wrapping
     `Papers.arxiv_2406_13772.withDensity_ball_mul_le_of_isMuckenhouptOne` in `Operators.lean`)
     proves $w(B(x, \lambda r)) \le \lambda^n [w]_{A_1} w(B(x, r))$ for all $n \ge 1$, all
     $x \in \mathbb{R}^n$, all $r > 0$, and all $\lambda \ge 1$.
   - Corollary 4.4 (`main.tex`, lines 1007–1017) only invokes this bound at $\lambda = 2 \ge 1$ to
     deduce that $w$ is doubling (`withDensity_ball_two_mul_le_of_isMuckenhouptOne`), so Corollary 4.4
     (`Papers.arxiv_2406_13772.eLpNorm_le_eLpNorm_gradient_of_isMuckenhouptOne`) holds
     unconditionally with no extra hypotheses.

### 2. Non-Blocking Exposition Remarks (No Extra Hypotheses Added)

- **Dimensional unit-ball volume factor $\omega_n = |B(0, 1)|$ in the $d = n$ Lebesgue
  differentiation equivalence** (`main.tex`, Section 4, line 997): the text writes that for $d = n$,
  $w(B(x, r)) \ge c \, r^n$ for all $x \in \mathbb{R}^n, r > 0$ is equivalent to $w(x) \ge c$ a.e.
  Because $|B(x, r)| = \omega_n r^n$, $w(x) \ge c$ a.e. implies $w(B(x, r)) \ge (c \, \omega_n) r^n$
  (`Papers.arxiv_2406_13772.lowerAhlfors_ball_of_ae_le`), and conversely $w(B(x, r)) \ge c \, r^n$
  for all $x, r > 0$ implies $w(x) \ge c / \omega_n$ a.e.
  (`Papers.arxiv_2406_13772.ae_le_of_lowerAhlfors_ball`). Since $\omega_n > 0$ is a positive
  dimensional constant, Corollary 4.3
  (`Papers.arxiv_2406_13772.eLpNorm_potentialOp_le_of_ae_lower_bound`) holds verbatim as stated.
- **Exponent typo in the proof of Theorem 4.1** (`main.tex`, Section 4, line 1101): writes
  $T_w^2 f(x) \le C_{w,p,d} R^{1 - \frac{d}{p'}} \|f\|_{L^p(w)}$ instead of
  $R^{1 - \frac{d}{p}} \|f\|_{L^p(w)}$ (since $1 - \frac{(p'-1)d}{p'} = 1 - \frac{d}{p}$); line 1098
  and line 1103 already carry the exact exponent $1 - \frac{d}{p}$, formalized in
  `Papers.arxiv_2406_13772.ePotentialOp_le_rpow_eLpNorm_mul_rpow_maximalFunction`.

## Source & Attribution

- **Title**: *A new look at subrepresentation formulas*
- **Author(s)**: Cong Hoang, Kabe Moen, Carlos Pérez
- **Copyright**: Copyright © 2024 Cong Hoang, Kabe Moen, Carlos Pérez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.13772 (`arXiv:2406.13772v1`); arXiv math.CA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` form an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

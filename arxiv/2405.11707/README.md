# Formalization of Shao–Huang–O'Regan (`arXiv:2405.11707`)

A complete, `sorry`-free Lean 4 formalization under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) of:

> Xiang-kun Shao, Nan-jing Huang, and Donal O'Regan,
> *"Blowup time and blowup rate for a pseudo-parabolic equation with singular potential"*,
> `arXiv:2405.11707` (submitted 2024-05-19).

## Formalization Notes

The notes below record statement discrepancies and modeling boundaries identified while formalizing
Xiang-kun Shao, Nan-jing Huang, and Donal O'Regan, *"Blowup time and blowup rate for a
pseudo-parabolic equation with singular potential"* (`arXiv:2405.11707`, v1, submitted 2024-05-19,
`main.tex`).

### 1. Leading Factor of $1/2$ in the Blowup Rate Upper Bound (Equation `(3.3)`)

- **Location**: `main.tex`, Theorem 3.1(i), equation `(3.3)` (lines 204–207), compared with the
  unnumbered display following equation `(3.15)` (lines 320–324) in its proof.
- **Note**: Equation `(3.3)` states the upper bound for
  $2\mathcal{H}(t) = \int_\Omega \frac{u^2}{|x|^s}\,dx + \|\nabla u\|_2^2$ as
  $$\int_\Omega \frac{u^2}{|x|^s}\,dx + \|\nabla u\|_2^2 \le
  \frac{1}{2}\left[\frac{C_1(C_1 - 2)\mathcal{G}(0)}{\left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
  \|\nabla u_0\|_2^2\right)^{\frac{C_1}{2}}}\right]^{\frac{2}{2 - C_1}} (T - t)^{-\frac{2}{C_1 - 2}}.$$
  In the proof (lines 320–324), integrating `(3.14)` from $t$ to $T$ yields the unnumbered display
  $$\mathcal{H}(t) \le \left[\frac{C_1\mathcal{G}(0)(C_1 - 2)}{2(\mathcal{H}(0))^{\frac{C_1}{2}}}\right]^{\frac{2}{2 - C_1}} (T - t)^{-\frac{2}{C_1 - 2}}.$$
  Substituting $\mathcal{H}(0) = \frac{1}{2}\left(\int_\Omega |x|^{-s}u_0^2\,dx + \|\nabla u_0\|_2^2\right)$
  absorbs the factor $2$ inside the bracket into the right-hand side of `(3.3)` *without* the
  leading factor $\frac{1}{2}$. Multiplying $\mathcal{H}(t)$ by $2$ to recover
  $\int_\Omega |x|^{-s} u^2\,dx + \|\nabla u\|_2^2 = 2\mathcal{H}(t)$ therefore gives the right-hand
  side of `(3.3)` without the leading factor $\frac{1}{2}$.
- **Formalization**: `Papers.arxiv_2405_11707.blowupRateUpperBound`
  (`Papers/arxiv_2405_11707/BlowupConstants.lean`) omits the leading factor $\frac{1}{2}$, and
  `Papers.arxiv_2405_11707.blowup_upper_bounds_and_growth`
  (`Papers/arxiv_2405_11707/Blowup.lean`) proves the corrected bound for all $t \in [0, T)$.
- **Verification**: Whenever $C_1 > 2$, $\mathcal{G}(0) > 0$, and
  $E_0 := \int_\Omega |x|^{-s} u_0^2\,dx + \|\nabla u_0\|_2^2 > 0$, evaluating the printed right-hand
  side of `(3.3)` at $t = 0$ and $T = T_{\mathrm{ub}} := \frac{E_0}{C_1(C_1 - 2)\mathcal{G}(0)}$
  yields $\frac{1}{2} E_0 < E_0$:

```lean
import Papers.arxiv_2405_11707

open TopologicalSpace Papers.arxiv_2405_11707

theorem erratum_uprate_factor_two
    {n : ℕ} {Ω : Opens (Space n)} {s p : ℝ} {u₀ : H10 Ω}
    (hC1_gt2 : 2 < blowupExponentC1 p u₀)
    (hG0_pos : 0 < initialEnergyGap p u₀)
    (hE0_pos : 0 < weightedL2Integral s u₀ + gradNorm u₀ ^ 2) :
    let T := blowupTimeUpperBound s p u₀
    (1 / 2 : ℝ) * blowupRateUpperBound s p T 0 u₀ <
      weightedL2Integral s u₀ + gradNorm u₀ ^ 2 := by
  intro T
  set C₁ : ℝ := blowupExponentC1 p u₀
  set G₀ : ℝ := initialEnergyGap p u₀
  set E₀ : ℝ := weightedL2Integral s u₀ + gradNorm u₀ ^ 2
  have hC1_pos : 0 < C₁ := by linarith
  have hC1_sub2 : 0 < C₁ - 2 := by linarith
  have h2_sub_C1 : 2 - C₁ < 0 := by linarith
  have hrate_eq : blowupRateUpperBound s p T 0 u₀ = E₀ := by
    dsimp [blowupRateUpperBound]
    rw [sub_zero]
    let A : ℝ := C₁ * (C₁ - 2) * G₀
    have hA_pos : 0 < A := by dsimp [A]; positivity
    have hT_eq : T = E₀ / A := rfl
    have hpow1 : (A / E₀ ^ (C₁ / 2)) ^ (2 / (2 - C₁)) =
        A ^ (2 / (2 - C₁)) / (E₀ ^ (C₁ / 2)) ^ (2 / (2 - C₁)) :=
      Real.div_rpow hA_pos.le (Real.rpow_nonneg hE0_pos.le _) _
    have hT_rpow : T ^ (-(2 / (C₁ - 2))) = (E₀ / A) ^ (2 / (2 - C₁)) := by
      rw [hT_eq]
      congr 1
      rw [show C₁ - 2 = -(2 - C₁) by ring]
      field_simp [h2_sub_C1.ne']
    rw [hpow1, hT_rpow, Real.div_rpow hE0_pos.le hA_pos.le _]
    have hA_ne : A ^ (2 / (2 - C₁)) ≠ 0 := (Real.rpow_pos_of_pos hA_pos _).ne'
    rw [div_mul_div_comm, mul_comm (A ^ (2 / (2 - C₁))) _,
      mul_div_mul_right _ _ hA_ne, ← Real.rpow_mul hE0_pos.le, ← Real.rpow_sub hE0_pos]
    have hexp : 2 / (2 - C₁) - C₁ / 2 * (2 / (2 - C₁)) = 1 := by
      calc 2 / (2 - C₁) - C₁ / 2 * (2 / (2 - C₁))
          = (2 - C₁) * (2 - C₁)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ h2_sub_C1.ne
    rw [hexp, Real.rpow_one]
  rw [hrate_eq]
  linarith
```

### 2. Subcritical Domain Hypothesis in Remark 3.1(ii)

- **Location**: `main.tex`, Remark 3.1(ii) (line 348).
- **Note**: Remark 3.1(ii) compares the blowup time upper bound of Theorem 3.1 with the
  concavity-method upper bound of Lian, Wang, and Xu (*J. Differential Equations* 269 (2020),
  Theorem 4.13),
  $$T_{\mathrm{LWX}} = \frac{4(p - 1)\left(\int_\Omega \frac{u_0^2}{|x|^s}\,dx +
  \|\nabla u_0\|_2^2\right)}{(p - 2)^2\left(p\left(1 - \sqrt{\frac{J(u_0)}{d}}\right) - 2\right)(d - J(u_0))},$$
  which is formulated under the standing positivity condition
  $p\left(1 - \sqrt{J(u_0)/d}\right) - 2 > 0$ (equivalently $0 < J(u_0) < (1 - 2/p)^2 d$).
  For larger initial energies $(1 - 2/p)^2 d \le J(u_0) < d$, the comparison inequality on
  $\varepsilon \in [J(u_0)/d, 1)$ can still hold while $p\left(1 - \sqrt{J(u_0)/d}\right) - 2 \le 0$
  (for example, $p = 4$ and $J(u_0)/d = 1/2$). Accordingly,
  `Papers.arxiv_2405_11707.blowupTimeUpperBound_lt_lian`
  (`Papers/arxiv_2405_11707/BlowupConstants.lean`) includes the explicit positivity hypothesis
  `0 < p * (1 - Real.sqrt (energyJ p u₀ / mountainPassLevel Ω p)) - 2` from Lian–Wang–Xu's
  Theorem 4.13.

### 3. Weak Solution Formulation and Maximal Existence Scope Boundary

- **Local-in-time Bochner-primitive weak solutions (`IsWeakSolution`)**: Definition 2.1 in
  `main.tex` states $u \in L^\infty(0, T; H_0^1(\Omega))$ with $u_t \in L^2(0, T; H_0^1(\Omega))$.
  In `Papers/arxiv_2405_11707/WeakSolution.lean`, `Papers.arxiv_2405_11707.IsWeakSolution` is
  formulated locally in time on $[0, T)$ via $u_t \in L^2_{\mathrm{loc}}([0, T); H_0^1(\Omega))$
  (`MemLp u_t 2 (volume.restrict (Ioo 0 b))` for every $b \in (0, T)$) together with the Bochner
  primitive identity $u(t) = u_0 + \int_0^t u_t(\tau)\,d\tau$ in $H_0^1(\Omega)$ for all
  $t \in [0, T)$. This implies $u \in C([0, b]; H_0^1(\Omega))$ for every $b \in (0, T)$ and
  avoids requiring global-on-$(0, T)$ $L^2$ or $L^\infty$ integrability up to a blowup time $T$.
- **Blowup-alternative encoding in `IsMaximalWeakSolution`**: Local well-posedness and continuation
  of weak solutions are out of scope for this formalization. Accordingly,
  `Papers.arxiv_2405_11707.IsMaximalWeakSolution` encodes maximality on $[0, T)$ directly via the
  blowup alternative
  $$\neg\,\mathrm{BddAbove}\left(\left\{\int_\Omega |x|^{-s} u(t)^2\,dx + \|\nabla u(t)\|_2^2 \;\middle|\; t \in [0, T)\right\}\right)$$
  rather than deriving it from a local existence and continuation theorem. Note that
  `Papers.arxiv_2405_11707.time_le_blowupTimeUpperBound_of_isWeakSolution` bounds $T$ for *any*
  weak solution without assuming maximality, whereas
  `Papers.arxiv_2405_11707.blowup_upper_bounds_and_growth` uses `IsMaximalWeakSolution` to deduce
  the blowup limit and blowup rate upper bound.

## Source & Attribution

- **Title**: *Blowup time and blowup rate for a pseudo-parabolic equation with singular potential*
- **Author(s)**: Xiang-kun Shao, Nan-jing Huang, Donal O'Regan
- **Copyright**: Copyright © 2024 Xiang-kun Shao, Nan-jing Huang, Donal O'Regan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.11707 (`arXiv:2405.11707`); arXiv math.AP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Setting

All declarations reside in `namespace Papers.arxiv_2405_11707` and are proved under standard
Lean axioms without additional axioms. The formalization treats the initial-boundary value problem
$$|x|^{-s} u_t - \Delta u - \Delta u_t = |u|^{p-2} u \quad \text{in } \Omega \times (0, T), \qquad u|_{\partial\Omega} = 0, \qquad u(\cdot, 0) = u_0 \in H_0^1(\Omega),$$
on an arbitrary nonempty bounded open domain $\Omega \subset \mathbb{R}^n$ ($n > 2$) using the
canonical Sobolev space $H_0^1(\Omega) = \mathrm{TauCeti.W1p0}\ \mathrm{volume}\ \Omega\ 2$,
singular weight exponent $s \in [0, 2]$, and Sobolev-subcritical exponent $p \in (2, 2n/(n-2))$.
The staged LaTeX source (`main.tex`) corresponds to the initial
preprint snapshot (`arXiv:2405.11707`, submitted 2024-05-19).

## Module Overview

- `Papers/arxiv_2405_11707.lean`: root module re-exporting all ten formalization modules.
- `Papers/arxiv_2405_11707/Functionals.lean`: energy functional $J$, Nehari functional $I$, Nehari
  manifold $\mathcal{N}$, best Sobolev constant $C_* > 0$, and mountain pass level
  $d = \frac{p-2}{2p} C_*^{-2p/(p-2)}$.
- `Papers/arxiv_2405_11707/HardySobolev.lean`: Hardy–Sobolev singular-weight inequality
  $\int_\Omega |x|^{-s}\varphi^2\,dx \le C_{**}\|\nabla\varphi\|_2^2$ on $H_0^1(\Omega)$ for
  $s \in [0, 2]$ and $n > 2$.
- `Papers/arxiv_2405_11707/WeakSolution.lean`: weak solution predicate (`IsWeakSolution`), maximal
  existence characterization (`IsMaximalWeakSolution`), and Banach-space Bochner chain rule.
- `Papers/arxiv_2405_11707/BilinearFDeriv.lean`: second-order Taylor chain rule along Bochner
  primitives for the gradient energy and singular-weight $L^2$ functional.
- `Papers/arxiv_2405_11707/NonlinearFDeriv.lean`: $H_0^1(\Omega)$ Taylor remainder bounds and
  primitive integration for the semilinear potential $\frac{1}{p}\|\varphi\|_p^p$.
- `Papers/arxiv_2405_11707/EnergyIdentities.lean`: energy dissipation identity and differential
  virial identity $\frac{d}{dt}\mathcal{H}(t) = -I(u(t))$ (Lemma 2.1).
- `Papers/arxiv_2405_11707/InvariantRegion.lean`: potential-well invariant region bounds
  $\|u(t)\|_p \ge \theta_2$, $\|\nabla u(t)\|_2 \ge \theta_2 / C_*$, and
  $\theta_2 / \theta_1 \ge \theta_0 > 1$ for $0 \le J(u_0) < d$, $I(u_0) < 0$ (Lemma 2.2).
- `Papers/arxiv_2405_11707/BlowupConstants.lean`: blowup exponents $C_1, C_2$, explicit time and
  rate bounds, Remark 3.1 comparison results, and power-law ODE comparison lemmas.
- `Papers/arxiv_2405_11707/Blowup.lean`: finite-time blowup, blowup time upper bound, blowup rate
  upper bound, and exponential growth estimate for $J(u_0) < d$, $I(u_0) < 0$ (Theorem 3.1).
- `Papers/arxiv_2405_11707/BlowupLower.lean`: blowup time lower bound and blowup rate lower bound
  for any finite-time blowup weak solution (Theorem 3.2).

## Source-to-Lean Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2, equations (2.1)–(2.3) | `energyJ`, `nehariI`, `nehariManifold`, `sobolevConst`, `mountainPassLevel`, `mountainPassLevel_eq` |
| Section 2, equation (2.4) | `exists_hardySobolevConst`, `integrableOn_weightedL2` |
| Definition 2.1 | `IsWeakSolution`, `IsMaximalWeakSolution` |
| Lemma 2.1 | `IsWeakSolution.energy_identity`, `IsWeakSolution.hasDerivAt_halfEnergyNorm` |
| Lemma 2.2, equations (2.5)–(2.6) | `thetaOne`, `thetaZero`, `exists_thetaTwo_invariant_bounds` |
| Theorem 3.1, equations (3.1)–(3.5) | `blowupTimeUpperBound`, `blowupRateUpperBound`, `blowupExponentC1`, `blowupGrowthC2`, `blowup_upper_bounds_and_growth` |
| Remark 3.1(i)–(ii) | `blowupTimeUpperBound_of_energyJ_neg`, `blowupTimeUpperBound_lt_lian` |
| Theorem 3.2, equation (3.16) | `blowupTimeLowerBound`, `blowupRateLowerBound`, `blowup_lower_bounds` |

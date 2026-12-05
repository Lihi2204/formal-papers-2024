module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tianchi Yu, Jingwei Qiu, Jiang Yang, Ivan Oseledets, "Sinc Kolmogorov-Arnold network and its
application for solving PDEs with singularities", arXiv:2410.04096 (v1),
https://arxiv.org/abs/2410.04096, DOI: https://doi.org/10.1016/j.neunet.2026.109033. Original
paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2410_04096/README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Basic
public import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Convergence
public import PaperLib.NumericalAnalysis.Approximation.SincInterpolation.Discretization

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Sinc Numerical Methods and Stenger Convergence Theorems (`arXiv:2410.04096v1`, Section 2.2)

This module formalizes the Sinc numerical analysis foundations in Section 2.2 of Tianchi Yu,
Jingwei Qiu, Jiang Yang, and Ivan Oseledets, *Sinc Kolmogorov-Arnold network and its application
for solving PDEs with singularities* (`arXiv:2410.04096v1`):

1. **Unnormalized and cardinal Sinc series**: $\mathrm{Sinc}(x) = \sin(x) / x$ (`sinc`), the
cardinal Sinc basis $S(j, h)(x)$ (`sincSeries`), the truncated Sinc series (`sincApprox`), its
degree $2N + 1$ and nodal interpolation properties, and
   Stenger's optimal step size $h = (\pi d / (\beta N))^{1/2}$ (`optimalStepSize`).
2. **Stenger's real-line convergence theorem**:
   `stenger_convergence` (on the strip Hardy space $H^1(\mathcal{D}_d)$) and
   `stenger_convergence_real` (for real-valued functions admitting a strip extension).
3. **Coordinate-transformed Sinc convergence**: `transformedSincApprox`, the canonical log-ratio
   transformation `logRatioTransform` / `logRatioInv`, the faithful open-interval theorem
   `transformed_convergence` on $(a, b)$, the endpoint-zero-extended closed-interval repair
   `transformed_convergence_closed` on $[a, b]$, the counterexample
   `transformed_convergence_closed_interval_counterexample` showing why the closed-interval bound
   $\sup_{a \le x \le b}$ in `\label{Theorem: transformation}` fails without endpoint
   zero-extension of the transformed basis, and a concrete endpoint-singular witness
   `sqrtProdFun` ($f(x) = \sqrt{x(1 - x)}$ on $[0, 1]$).

## Main declarations

* `Papers.arxiv_2410_04096.sinc`, `sinc_def`, `sinc_zero`, `sinc_of_ne_zero`,
  `abs_sinc_le_one`: unnormalized Sinc function $\sin(x) / x$.
* `Papers.arxiv_2410_04096.sincSeries`, `sincSeries_def`, `sincSeries_self`,
  `sincSeries_intCast_mul`, `abs_sincSeries_le_one`: cardinal Sinc series $S(j, h)(x)$.
* `Papers.arxiv_2410_04096.sincApprox`, `sincApproxC`, `optimalStepSize`,
  `sincApprox_grid`, `card_sincIndexSet`: truncated Sinc approximant of degree $2N + 1$,
  cardinal interpolation at $k h$, and optimal step size.
* `Papers.arxiv_2410_04096.stenger_convergence`, `stenger_convergence_real`: Stenger's
  convergence theorem on $\mathbb{R}$.
* `Papers.arxiv_2410_04096.transformedSincApprox`, `closedTransformedSincApprox`,
  `logRatioTransform`, `logRatioInv`, `transformed_convergence`,
  `transformed_convergence_closed`: coordinate-transformed Sinc approximation and convergence
  theorems on $(a, b)$ and $[a, b]$.
* `Papers.arxiv_2410_04096.transformed_convergence_closed_interval_counterexample`,
  `transformed_convergence_logRatio_at_zero`: explicit smooth counterexamples to the unextended
  closed-interval supremum bound on $[0, 1]$.
* `Papers.arxiv_2410_04096.sqrtProdFun`, `not_differentiableAt_sqrtProdFun_zero`,
  `sqrtProdFun_transformed_convergence`: endpoint-singular intended-domain witness on $[0, 1]$.

## Source correspondence

`main/sinckan.tex`:
* `\label{eq:sinc}`: `sinc`.
* `\label{candidate function}`: `sincSeries`.
* `\label{eq: sinc_approx}`: `sincApprox`, `sincApprox_grid`.
* `\label{optimal_h}`: `optimalStepSize`.
* `\label{Theorem: Stenger}`: `stenger_convergence`, `stenger_convergence_real`.
* `\label{eq: sinc_approx_trans}`: `transformedSincApprox`.
* `\label{Theorem: transformation}`: `transformed_convergence`,
  `transformed_convergence_closed`, and
  `transformed_convergence_closed_interval_counterexample`.

## Formalization Notes

See `README.md#formalization-notes` Item 1: `\label{Theorem: transformation}` writes
$\sup_{a \le x \le b}$ even though $\psi : \mathbb{R} \to (a, b)$ maps onto $(a, b)$ and
$\psi^{-1}$ is singular at the endpoints $a, b$; for any finite real assignment to
$\psi^{-1}(0)$, evaluating at $x = 0$ on $f(x) = x(1 - x) / ((1/2)^2 + (x - 1/2)^2)$ refutes the
$[0, 1]$ supremum bound, while zero-extending the transformed basis at $x = a$ and $x = b$ yields
`transformed_convergence_closed`.
-/

@[expose] public section

open Complex MeasureTheory Filter Set
open scoped Topology

namespace Papers.arxiv_2410_04096

/-! ### 1. Sinc Function, Cardinal Series, and Truncated Approximant -/

/-- Unnormalized Sinc function $\mathrm{Sinc}(x) = \sin(x) / x$ extended by $1$ at $x = 0$. -/
noncomputable def sinc (x : ℝ) : ℝ := Real.sinc x

/-- Defining formula for `sinc`. -/
theorem sinc_def (x : ℝ) : sinc x = Real.sinc x := rfl

/-- Value of `sinc` at `0`. -/
@[simp, grind =]
theorem sinc_zero : sinc 0 = 1 := Real.sinc_zero

/-- Evaluation of `sinc` away from `0`. -/
theorem sinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) : sinc x = Real.sin x / x :=
  Real.sinc_of_ne_zero hx

/-- Uniform bound `|sinc x| ≤ 1` for all `x : ℝ`. -/
theorem abs_sinc_le_one (x : ℝ) : |sinc x| ≤ 1 := Real.abs_sinc_le_one x

/-- Cardinal Sinc series $S(j, h)(x) = \frac{\sin[(\pi / h)(x - j h)]}{(\pi / h)(x - j h)}$. -/
noncomputable def sincSeries (j : ℤ) (h x : ℝ) : ℝ := Approximation.sincSeries j h x

/-- Defining formula for `sincSeries`. -/
theorem sincSeries_def (j : ℤ) (h x : ℝ) :
    sincSeries j h x = Approximation.sincSeries j h x := rfl

/-- Expression of `sincSeries` directly in terms of `sinc`. -/
theorem sincSeries_eq_sinc (j : ℤ) (h x : ℝ) :
    sincSeries j h x = sinc ((Real.pi / h) * (x - j * h)) :=
  Approximation.sincSeries_eq_sinc j h x

/-- Evaluation of `sincSeries` away from its center node `j * h`. -/
theorem sincSeries_of_ne {j : ℤ} {h x : ℝ} (hh : h ≠ 0) (hx : x ≠ j * h) :
    sincSeries j h x =
      Real.sin ((Real.pi / h) * (x - j * h)) / ((Real.pi / h) * (x - j * h)) :=
  Approximation.sincSeries_of_ne hh hx

/-- Value of `sincSeries` at its own center node `j * h`. -/
@[simp, grind =]
theorem sincSeries_self (j : ℤ) (h : ℝ) : sincSeries j h (j * h) = 1 :=
  Approximation.sincSeries_self j h

/-- Cardinal interpolation property of `sincSeries` on uniform grid nodes `k * h`. -/
theorem sincSeries_intCast_mul (j k : ℤ) {h : ℝ} (hh : h ≠ 0) :
    sincSeries j h (k * h) = if k = j then 1 else 0 :=
  Approximation.sincSeries_intCast_mul j k hh

/-- Uniform bound `|sincSeries j h x| ≤ 1`. -/
theorem abs_sincSeries_le_one (j : ℤ) (h x : ℝ) : |sincSeries j h x| ≤ 1 :=
  Approximation.abs_sincSeries_le_one j h x

/-- Continuity of `sincSeries j h`. -/
@[fun_prop]
theorem continuous_sincSeries (j : ℤ) (h : ℝ) : Continuous (sincSeries j h) :=
  Approximation.continuous_sincSeries j h

/-- Truncated Sinc series approximation $\sum_{j=-N}^N f(j h) S(j, h)(x)$ of degree `2N + 1`
on `ℝ`. -/
noncomputable def sincApprox (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  Approximation.sincApprox f h N x

/-- Defining formula for `sincApprox`. -/
theorem sincApprox_def (f : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    sincApprox f h N x =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (j * h) * sincSeries j h x := rfl

/-- Complex-valued truncated Sinc series approximation on `ℝ`. -/
noncomputable def sincApproxC (f : ℂ → ℂ) (h : ℝ) (N : ℕ) (x : ℝ) : ℂ :=
  Approximation.sincApproxC f h N x

/-- Defining formula for `sincApproxC`. -/
theorem sincApproxC_def (f : ℂ → ℂ) (h : ℝ) (N : ℕ) (x : ℝ) :
    sincApproxC f h N x =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f ((j * h : ℝ) : ℂ) * (sincSeries j h x : ℂ) := rfl

/-- The symmetric Sinc index window `{-N, ..., N}` has cardinality `2 * N + 1` (the degree of the
Sinc series). -/
theorem card_sincIndexSet (N : ℕ) : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
  rw [Int.card_Icc]
  omega

/-- Exact cardinal interpolation of `sincApprox` on the grid nodes `k * h` for
`-N ≤ k ≤ N`. -/
theorem sincApprox_grid (f : ℝ → ℝ) {h : ℝ} (hh : h ≠ 0) {N : ℕ} {k : ℤ}
    (hk : k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ)) :
    sincApprox f h N (k * h) = f (k * h) :=
  Approximation.sincApprox_grid f hh hk

/-- Stenger's optimal step size $h = (\pi d / (\beta N))^{1/2}$. -/
noncomputable def optimalStepSize (d β : ℝ) (N : ℕ) : ℝ :=
  Approximation.stengerOptimalStep d β N

/-- Defining formula for `optimalStepSize`. -/
theorem optimalStepSize_def (d β : ℝ) (N : ℕ) :
    optimalStepSize d β N = Real.sqrt (Real.pi * d / (β * N)) := rfl

/-- Positivity of `optimalStepSize` when `d, β > 0` and `0 < N`. -/
theorem optimalStepSize_pos {d β : ℝ} {N : ℕ} (hd : 0 < d) (hβ : 0 < β) (hN : 0 < N) :
    0 < optimalStepSize d β N :=
  Approximation.stengerOptimalStep_pos hd hβ hN

/-- Squared formula `optimalStepSize d β N ^ 2 = π d / (β N)` for `0 ≤ d, β`. -/
theorem optimalStepSize_sq {d β : ℝ} (hd : 0 ≤ d) (hβ : 0 ≤ β) (N : ℕ) :
    optimalStepSize d β N ^ 2 = Real.pi * d / (β * N) :=
  Approximation.stengerOptimalStep_sq hd hβ N

/-! ### 2. Stenger's Real-Line Sinc Convergence Theorem -/

/-- **Stenger's Sinc Convergence Theorem**: if $\alpha, \beta, d > 0$, $f \in H^1(\mathcal{D}_d)$
where $\mathcal{D}_d = \{z \in \mathbb{C} \mid |\Im z| < d\}$, and
$|f(x)| \le \alpha \exp(-\beta |x|)$ for all $x \in \mathbb{R}$, then there exists a constant
$C \ge 0$ such that for every $N \ge 1$ with step size $h = (\pi d / (\beta N))^{1/2}$,
$$\sup_{-\infty < x < \infty} \left|f(x) - \sum_{j=-N}^N f(j h)\,S(j, h)(x)\right|
\le C N^{1/2} \exp\left[-(\pi d \beta N)^{1/2}\right].$$ -/
theorem stenger_convergence {f : ℂ → ℂ} {α β d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hfH1 : Approximation.IsStripHardyOne f d)
    (hfexp : ∀ x : ℝ, ‖f (x : ℂ)‖ ≤ α * Real.exp (-β * |x|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := optimalStepSize d β N
      (∀ x : ℝ, ‖f (x : ℂ) - sincApproxC f h N x‖ ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : ℝ, ‖f (x : ℂ) - sincApproxC f h N x‖) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ))) :=
  PaperLib.Approximation.stenger_sinc_convergence hα hβ hd hfH1 hfexp

/-- Real-valued specialization of `stenger_convergence` for $f : \mathbb{R} \to
\mathbb{R}$ admitting a holomorphic strip extension $F \in H^1(\mathcal{D}_d)$ with real-line
exponential decay. -/
theorem stenger_convergence_real {f : ℝ → ℝ} {F : ℂ → ℂ} {α β d : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hd : 0 < d)
    (hfF : ∀ x : ℝ, F (x : ℂ) = (f x : ℂ))
    (hFH1 : Approximation.IsStripHardyOne F d)
    (hFexp : ∀ x : ℝ, ‖F (x : ℂ)‖ ≤ α * Real.exp (-β * |x|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := optimalStepSize d β N
      (∀ x : ℝ, |f x - sincApprox f h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : ℝ, |f x - sincApprox f h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d * β * N) ^ (1 / 2 : ℝ))) :=
  PaperLib.Approximation.stenger_sinc_convergence_real hα hβ hd hfF hFH1 hFexp

/-! ### 3. Coordinate-Transformed Sinc Approximation and Convergence -/

/-- Coordinate-transformed truncated Sinc approximant
$\sum_{j=-N}^N f(\psi(j h))\,S(j, h)(\psi^{-1}(x))$. -/
noncomputable def transformedSincApprox (f ψ ψInv : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  PaperLib.Approximation.transformedSincApprox f ψ ψInv h N x

/-- Defining formula for `transformedSincApprox`. -/
theorem transformedSincApprox_def (f ψ ψInv : ℝ → ℝ) (h : ℝ) (N : ℕ) (x : ℝ) :
    transformedSincApprox f ψ ψInv h N x =
      ∑ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), f (ψ (j * h)) * sincSeries j h (ψInv x) := rfl

/-- Endpoint-zero-extended closed-interval variant of `transformedSincApprox` on `[a, b]`:
equals `transformedSincApprox f ψ ψInv h N x` on `(a, b)` and `0` at the endpoints `x = a` and
`x = b`. -/
noncomputable def closedTransformedSincApprox (f ψ ψInv : ℝ → ℝ) (a b h : ℝ) (N : ℕ) (x : ℝ) :
    ℝ :=
  PaperLib.Approximation.closedTransformedSincApprox f ψ ψInv a b h N x

/-- Defining formula for `closedTransformedSincApprox`. -/
theorem closedTransformedSincApprox_def (f ψ ψInv : ℝ → ℝ) (a b h : ℝ) (N : ℕ) (x : ℝ) :
    closedTransformedSincApprox f ψ ψInv a b h N x =
      if x ∈ Set.Ioo a b then transformedSincApprox f ψ ψInv h N x else 0 := rfl

/-- Canonical Sinc log-ratio coordinate transformation $\psi(\xi) = \frac{a + b \mathrm{e}^\xi}{1 +
\mathrm{e}^\xi}$ mapping $\mathbb{R}$ bijectively onto $(a, b)$. -/
noncomputable def logRatioTransform (a b ξ : ℝ) : ℝ :=
  PaperLib.Approximation.logRatioTransform a b ξ

/-- Defining formula for `logRatioTransform`. -/
theorem logRatioTransform_def (a b ξ : ℝ) :
    logRatioTransform a b ξ = (a + b * Real.exp ξ) / (1 + Real.exp ξ) := rfl

/-- Canonical inverse log-ratio transformation $\psi^{-1}(x) = \log\!\left(\frac{x - a}{b -
x}\right)$ mapping $(a, b)$ bijectively onto $\mathbb{R}$. -/
noncomputable def logRatioInv (a b x : ℝ) : ℝ :=
  PaperLib.Approximation.logRatioInv a b x

/-- Defining formula for `logRatioInv`. -/
theorem logRatioInv_def (a b x : ℝ) :
    logRatioInv a b x = Real.log ((x - a) / (b - x)) := rfl

/-- `logRatioTransform` maps $\mathbb{R}$ into `(a, b)` whenever `a < b`. -/
theorem logRatioTransform_mem_Ioo {a b : ℝ} (hab : a < b) (ξ : ℝ) :
    logRatioTransform a b ξ ∈ Set.Ioo a b :=
  PaperLib.Approximation.logRatioTransform_mem_Ioo hab ξ

/-- Left-inverse identity `logRatioInv a b (logRatioTransform a b ξ) = ξ` for `a < b`. -/
theorem logRatioInv_left_inv {a b : ℝ} (hab : a < b) (ξ : ℝ) :
    logRatioInv a b (logRatioTransform a b ξ) = ξ :=
  PaperLib.Approximation.logRatioInv_left_inv hab ξ

/-- Right-inverse identity `logRatioTransform a b (logRatioInv a b x) = x` on `(a, b)`. -/
theorem logRatioTransform_right_inv {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    logRatioTransform a b (logRatioInv a b x) = x :=
  PaperLib.Approximation.logRatioTransform_right_inv hx

/-- **Coordinate-Transformed Sinc Convergence Theorem on `(a, b)`**: if $\psi : \mathbb{R} \to
(a, b)$ has right inverse $\psi^{-1}$ on $(a, b)$ and $f \circ \psi$ extends holomorphically to
$F \in H^1(\mathcal{D}_{d'})$ with $|F(\xi)| \le \alpha' \exp(-\beta' |\xi|)$ on $\mathbb{R}$
($\alpha', \beta', d' > 0$), then for $h = (\pi d' / (\beta' N))^{1/2}$ ($N \ge 1$),
$$\sup_{a < x < b} \left|f(x) - \sum_{j=-N}^N f(\psi(j h))\,S(j, h)(\psi^{-1}(x))\right|
\le C N^{1/2} \exp\left[-(\pi d' \beta' N)^{1/2}\right].$$ -/
theorem transformed_convergence {f ψ ψInv : ℝ → ℝ} {F : ℂ → ℂ} {a b α' β' d' : ℝ}
    (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d')
    (hψ_mem : ∀ ξ : ℝ, ψ ξ ∈ Set.Ioo a b)
    (hψ_right : ∀ x ∈ Set.Ioo a b, ψ (ψInv x) = x)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = (f (ψ ξ) : ℂ))
    (hFH1 : Approximation.IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := optimalStepSize d' β' N
      (∀ x ∈ Set.Ioo a b, |f x - transformedSincApprox f ψ ψInv h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : Set.Ioo a b, |f x - transformedSincApprox f ψ ψInv h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) :=
  PaperLib.Approximation.transformed_sinc_convergence hα' hβ' hd' hψ_mem hψ_right hF_eq hFH1 hFexp

/-- **Repaired Closed-Interval Sinc Convergence Theorem on `[a, b]`**: under the hypotheses of
`transformed_convergence` together with endpoint vanishing `f a = 0` and `f b = 0`,
extending the transformed Sinc basis by `0` at the endpoints `x = a` and `x = b` restores uniform
convergence over the full closed interval `[a, b]`. -/
theorem transformed_convergence_closed {f ψ ψInv : ℝ → ℝ} {F : ℂ → ℂ} {a b α' β' d' : ℝ}
    (hα' : 0 < α') (hβ' : 0 < β') (hd' : 0 < d')
    (hψ_mem : ∀ ξ : ℝ, ψ ξ ∈ Set.Ioo a b)
    (hψ_right : ∀ x ∈ Set.Ioo a b, ψ (ψInv x) = x)
    (hfa : f a = 0) (hfb : f b = 0)
    (hF_eq : ∀ ξ : ℝ, F (ξ : ℂ) = (f (ψ ξ) : ℂ))
    (hFH1 : Approximation.IsStripHardyOne F d')
    (hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ α' * Real.exp (-β' * |ξ|)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := optimalStepSize d' β' N
      (∀ x ∈ Set.Icc a b, |f x - closedTransformedSincApprox f ψ ψInv a b h N x| ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ)))) ∧
      (⨆ x : Set.Icc a b, |f x - closedTransformedSincApprox f ψ ψInv a b h N x|) ≤
        C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) :=
  PaperLib.Approximation.transformed_sinc_convergence_closed hα' hβ' hd' hψ_mem hψ_right hfa hfb
    hF_eq hFH1 hFexp

/-! ### 4. Closed-Interval Counterexamples for `\label{Theorem: transformation}` -/

/-- Smooth test function $f(x) = \frac{x(1 - x)}{(1/2)^2 + (x - 1/2)^2}$ used in the closed-interval
counterexamples for `\label{Theorem: transformation}`; satisfies $f(0) = f(1) = 0$ and
$f(\psi(\xi)) = \mathrm{sech}(\xi)$ under $\psi(\xi) = \frac{\mathrm{e}^\xi}{1 + \mathrm{e}^\xi}$.
-/
noncomputable def counterexampleFun (x : ℝ) : ℝ :=
  x * (1 - x) / ((1 / 2 : ℝ) ^ 2 + (x - 1 / 2) ^ 2)

/-- Defining formula for `counterexampleFun`. -/
theorem counterexampleFun_def (x : ℝ) :
    counterexampleFun x = x * (1 - x) / ((1 / 2 : ℝ) ^ 2 + (x - 1 / 2) ^ 2) := rfl

private lemma counterexampleFun_comp_logRatio (ξ : ℝ) :
    (Complex.cosh (ξ : ℂ))⁻¹ = (counterexampleFun (logRatioTransform 0 1 ξ) : ℂ) := by
  have hexp_pos : 0 < Real.exp ξ := Real.exp_pos ξ
  have h1exp : 1 + Real.exp ξ ≠ 0 := by positivity
  have hcosh_eq : Complex.cosh (ξ : ℂ) = (((Real.exp ξ + Real.exp (-ξ)) / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_cosh, Real.cosh_eq]
  have hreal : ((Real.exp ξ + Real.exp (-ξ)) / 2)⁻¹ =
      counterexampleFun (logRatioTransform 0 1 ξ) := by
    rw [logRatioTransform_def, counterexampleFun_def, Real.exp_neg]
    field_simp [h1exp, hexp_pos.ne']
    ring
  rw [hcosh_eq, ← Complex.ofReal_inv, hreal]

private lemma inv_cosh_strip_hardy :
    Approximation.IsStripHardyOne (fun z : ℂ ↦ (Complex.cosh z)⁻¹) (Real.pi / 4) := by
  have hcos_lb : ∀ y : ℝ, |y| < Real.pi / 4 → (1 / 2 : ℝ) ≤ Real.cos y := by
    intro y hy
    have hy_le : |y| ≤ Real.pi / 3 := abs_lt.mp hy |> fun ⟨h1, h2⟩ ↦
      abs_le.mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_ge : Real.cos (Real.pi / 3) ≤ Real.cos |y| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith [Real.pi_pos]) hy_le
    rw [Real.cos_abs, Real.cos_pi_div_three] at hcos_ge
    exact hcos_ge
  have hcosh_lb : ∀ t y : ℝ, |y| < Real.pi / 4 →
      (1 / 4 : ℝ) * Real.exp |t| ≤ ‖Complex.cosh ((t : ℂ) + (y : ℂ) * I)‖ := by
    intro t y hy
    have hsq : ‖Complex.cosh ((t : ℂ) + (y : ℂ) * I)‖ ^ 2 =
        Real.cosh t ^ 2 * Real.cos y ^ 2 + Real.sinh t ^ 2 * Real.sin y ^ 2 := by
      rw [Complex.cosh_add, Complex.cosh_mul_I, Complex.sinh_mul_I, ← Complex.ofReal_cosh,
        ← Complex.ofReal_cos, ← Complex.ofReal_sinh, ← Complex.ofReal_sin,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, I_re, zero_mul, I_im,
        mul_one, add_im, mul_im, zero_add]
      ring
    have hcosh_t : (1 / 2 : ℝ) * Real.exp |t| ≤ Real.cosh t := by
      rw [Real.cosh_eq]
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]
        linarith [Real.exp_pos (-t)]
      · rw [abs_of_nonpos ht]
        linarith [Real.exp_pos t]
    have hcos_sq : (1 / 4 : ℝ) ≤ Real.cos y ^ 2 := by
      have hc := hcos_lb y hy
      nlinarith
    have hprod_sq : ((1 / 4 : ℝ) * Real.exp |t|) ^ 2 ≤
        ‖Complex.cosh ((t : ℂ) + (y : ℂ) * I)‖ ^ 2 := by
      rw [hsq]
      have h1 : ((1 / 2 : ℝ) * Real.exp |t|) ^ 2 ≤ Real.cosh t ^ 2 :=
        (sq_le_sq₀ (by positivity) (Real.cosh_pos t).le).mpr hcosh_t
      have h2 : (1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp |t|) ^ 2 ≤
          Real.cosh t ^ 2 * Real.cos y ^ 2 := by
        nlinarith [sq_nonneg (Real.cosh t), sq_nonneg (Real.cos y)]
      have h3 : ((1 / 4 : ℝ) * Real.exp |t|) ^ 2 ≤
          (1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp |t|) ^ 2 := by
        have he : ((1 / 4 : ℝ) * Real.exp |t|) ^ 2 =
            (1 / 4 : ℝ) * ((1 / 2 : ℝ) * Real.exp |t|) ^ 2 := by ring
        exact he.le
      linarith [sq_nonneg (Real.sinh t * Real.sin y)]
    exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hprod_sq
  have hne : ∀ z : ℂ, |z.im| < Real.pi / 4 → Complex.cosh z ≠ 0 := by
    intro z hz h0
    have hlb := hcosh_lb z.re z.im hz
    rw [Complex.re_add_im z, h0, norm_zero] at hlb
    linarith [Real.exp_pos |z.re|]
  have hdom_pt : ∀ t : ℝ, 4 * Real.exp (-|t|) ≤ 8 * (1 + t ^ 2)⁻¹ := by
    intro t
    have htaylor := Real.sum_le_exp_of_nonneg (abs_nonneg t) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat, sq_abs] at htaylor
    have hexp_ge : (1 + t ^ 2) / 2 ≤ Real.exp |t| := by linarith [abs_nonneg t]
    have hinv_le : Real.exp (-|t|) ≤ 2 * (1 + t ^ 2)⁻¹ := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by positivity) hexp_ge
      rwa [inv_div, div_eq_mul_inv] at h1
    linarith
  have hinv_cosh_pt : ∀ t y : ℝ, |y| < Real.pi / 4 →
      ‖(Complex.cosh ((t : ℂ) + (y : ℂ) * I))⁻¹‖ ≤ 8 * (1 + t ^ 2)⁻¹ := by
    intro t y hy
    rw [norm_inv]
    have hlb := hcosh_lb t y hy
    have hinv : ‖Complex.cosh ((t : ℂ) + (y : ℂ) * I)‖⁻¹ ≤ 4 * Real.exp (-|t|) := by
      have h1 := inv_anti₀ (by positivity) hlb
      rw [show ((1 / 4 : ℝ) * Real.exp |t|)⁻¹ = 4 * Real.exp (-|t|) by
        rw [Real.exp_neg]; ring] at h1
      exact h1
    exact hinv.trans (hdom_pt t)
  refine ⟨DifferentiableOn.inv Complex.differentiable_cosh.differentiableOn hne, ?_, 8 * Real.pi,
    ?_⟩
  · intro y hy
    have hdom : Integrable (fun t : ℝ ↦ 8 * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 8
    have hcont : Continuous (fun t : ℝ ↦ (Complex.cosh ((t : ℂ) + (y : ℂ) * I))⁻¹) :=
      Continuous.inv₀ (by fun_prop) fun t ↦ hne _ (by simpa using abs_lt.mpr hy)
    exact hdom.mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun t ↦ hinv_cosh_pt t y (abs_lt.mpr hy))
  · intro y hy
    have hdom : Integrable (fun t : ℝ ↦ 8 * (1 + t ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.const_mul 8
    have hcont : Continuous (fun t : ℝ ↦ ‖(Complex.cosh ((t : ℂ) + (y : ℂ) * I))⁻¹‖) :=
      Continuous.norm (Continuous.inv₀ (by fun_prop) fun t ↦
        hne _ (by simpa using abs_lt.mpr hy))
    have hint_f : Integrable (fun t : ℝ ↦ ‖(Complex.cosh ((t : ℂ) + (y : ℂ) * I))⁻¹‖) :=
      hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun t ↦
        (Real.norm_of_nonneg (norm_nonneg _)).le.trans (hinv_cosh_pt t y (abs_lt.mpr hy)))
    have hmono := integral_mono hint_f hdom (fun t ↦ hinv_cosh_pt t y (abs_lt.mpr hy))
    rw [integral_const_mul, integral_univ_inv_one_add_sq] at hmono
    exact hmono

private lemma inv_cosh_real_decay (ξ : ℝ) :
    ‖(Complex.cosh (ξ : ℂ))⁻¹‖ ≤ 2 * Real.exp (-1 * |ξ|) := by
  rw [norm_inv, ← Complex.ofReal_cosh, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.cosh_pos ξ), Real.cosh_eq]
  have hcosh_lb : Real.exp |ξ| / 2 ≤ (Real.exp ξ + Real.exp (-ξ)) / 2 := by
    rcases le_total 0 ξ with hξ | hξ
    · rw [abs_of_nonneg hξ]
      linarith [Real.exp_pos (-ξ)]
    · rw [abs_of_nonpos hξ]
      linarith [Real.exp_pos ξ]
  have h1 := inv_anti₀ (by positivity) hcosh_lb
  rw [show (Real.exp |ξ| / 2)⁻¹ = 2 * Real.exp (-1 * |ξ|) by
    rw [neg_one_mul, Real.exp_neg]; ring] at h1
  exact h1

/-- **Explicit log-ratio endpoint counterexample at `x = 0`**: on the $C^\infty$ function
$f(x) = \frac{x(1 - x)}{(1/2)^2 + (x - 1/2)^2}$ (which vanishes at both endpoints $x = 0$ and
$x = 1$ and satisfies all open-interval assumptions of `\label{Theorem: transformation}` with
$\psi(\xi) = \frac{\mathrm{e}^\xi}{1 + \mathrm{e}^\xi}$), evaluating the unextended formula with
$\psi^{-1}(x) = \log\!\left(\frac{x - 0}{1 - x}\right)$ at $x = 0$ gives constant error `1` for
every nonzero step size `h ≠ 0` and every degree parameter `N : ℕ`. -/
theorem transformed_convergence_logRatio_at_zero {h : ℝ} (hh : h ≠ 0) (N : ℕ) :
    let ψ : ℝ → ℝ := logRatioTransform 0 1
    let ψInv : ℝ → ℝ := logRatioInv 0 1
    |counterexampleFun 0 - transformedSincApprox counterexampleFun ψ ψInv h N 0| = 1 := by
  dsimp only
  have hf0 : counterexampleFun 0 = 0 := by
    rw [counterexampleFun_def]
    norm_num
  have hinv0 : logRatioInv 0 1 0 = 0 := by
    rw [logRatioInv_def]
    norm_num
  rw [transformedSincApprox_def, hf0, zero_sub, abs_neg, hinv0]
  have hterm : ∀ j ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      counterexampleFun (logRatioTransform 0 1 (j * h)) * sincSeries j h 0 =
        if j = 0 then 1 else 0 := by
    intro j _
    have hsinc : sincSeries j h 0 = if (0 : ℤ) = j then 1 else 0 := by
      have h0 : (0 : ℝ) = ((0 : ℤ) : ℝ) * h := by simp
      conv_lhs => rw [h0]
      exact sincSeries_intCast_mul j 0 hh
    rw [hsinc]
    by_cases hj : j = 0
    · subst hj
      simp only [Int.cast_zero, zero_mul, ↓reduceIte, mul_one]
      rw [counterexampleFun_def, logRatioTransform_def]
      norm_num
    · have h0j : (0 : ℤ) ≠ j := fun h ↦ hj h.symm
      simp [hj, h0j]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- **Closed-interval counterexample to `\label{Theorem: transformation}` (for arbitrary finite
endpoint conventions)**: on the smooth function
$f(x) = \frac{x(1 - x)}{(1/2)^2 + (x - 1/2)^2}$ on $[0, 1]$ with canonical coordinate map
$\psi(\xi) = \frac{\mathrm{e}^\xi}{1 + \mathrm{e}^\xi}$ ($\alpha' = 2$, $\beta' = 1$,
$d' = \pi / 4$), **no** real-valued extension $\psi^{-1} : \mathbb{R} \to \mathbb{R}$ of the
inverse coordinate map can satisfy the closed-interval bound
$$\sup_{0 \le x \le 1} \left|f(x) - \sum_{j=-N}^N f(\psi(j h))\,S(j, h)(\psi^{-1}(x))\right|
\le C N^{1/2} \exp\left[-(\pi d' \beta' N)^{1/2}\right]$$
for all $N \ge 1$. -/
theorem transformed_convergence_closed_interval_counterexample (ψInv : ℝ → ℝ) :
    let f : ℝ → ℝ := counterexampleFun
    let ψ : ℝ → ℝ := logRatioTransform 0 1
    let d' : ℝ := Real.pi / 4
    let β' : ℝ := 1
    ¬ ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := optimalStepSize d' β' N
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |f x - transformedSincApprox f ψ ψInv h N x| ≤
          C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
  dsimp only
  rintro ⟨C, hC0, hbound⟩
  have hpi4 : 0 < Real.pi / 4 := by positivity
  obtain ⟨C₁, hC₁0, hstenger⟩ := stenger_convergence_real (by norm_num : (0 : ℝ) < 2)
    (by norm_num : (0 : ℝ) < 1) hpi4 counterexampleFun_comp_logRatio inv_cosh_strip_hardy
    inv_cosh_real_decay
  set ξ₀ : ℝ := ψInv 0
  set L : ℝ := (Real.cosh ξ₀)⁻¹
  have hL_pos : 0 < L := inv_pos.mpr (Real.cosh_pos ξ₀)
  have hf_xi0 : counterexampleFun (logRatioTransform 0 1 ξ₀) = L := by
    rw [← Complex.ofReal_inj, ← counterexampleFun_comp_logRatio, ← Complex.ofReal_cosh,
      Complex.ofReal_inv]
  have hf0 : counterexampleFun 0 = 0 := by
    rw [counterexampleFun_def]
    norm_num
  set c : ℝ := Real.pi * (Real.pi / 4) * 1
  have hc_pos : 0 < c := by positivity
  have hdecay : ∀ N : ℕ, 0 < N →
      (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((c * N) ^ (1 / 2 : ℝ))) ≤
        (2 / c) / (N : ℝ) ^ (1 / 2 : ℝ) := by
    intro N hN
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    set u : ℝ := (c * N) ^ (1 / 2 : ℝ)
    have hu_pos : 0 < u := Real.rpow_pos_of_pos (by positivity) _
    have htaylor := Real.sum_le_exp_of_nonneg hu_pos.le 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at htaylor
    have hu2_exp : u ^ 2 / 2 ≤ Real.exp u := by linarith
    have hexp_neg : Real.exp (-u) ≤ 2 / u ^ 2 := by
      rw [Real.exp_neg]
      have h1 := inv_anti₀ (by positivity) hu2_exp
      rwa [inv_div] at h1
    have hu_sq : u ^ 2 = c * N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hN_sq : ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = N := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
    calc (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-u)
        ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (2 / u ^ 2) := by gcongr
      _ = (2 / c) / (N : ℝ) ^ (1 / 2 : ℝ) := by
          rw [hu_sq]
          have hNhalf : (N : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hN_pos _).ne'
          field_simp [hc_pos.ne', hN_pos.ne', hNhalf]
          rw [hN_sq]
  have htend : Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((c * N) ^ (1 / 2 : ℝ))))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop))
      (Filter.eventually_atTop.mpr ⟨1, fun N _ ↦ by positivity⟩)
      (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ hdecay N hN⟩)
  have hlim_zero : Tendsto (fun N : ℕ ↦
      (C + C₁) * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((c * N) ^ (1 / 2 : ℝ)))))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C + C₁)).mul htend
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim_zero) L hL_pos
  set N : ℕ := max N₀ 1
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N₀ 1)
  set h := optimalStepSize (Real.pi / 4) 1 N
  have h1 := hbound N hN 0 ⟨le_rfl, zero_le_one⟩
  have h2 := (hstenger N hN).1 ξ₀
  change |counterexampleFun 0 - sincApprox (counterexampleFun ∘ logRatioTransform 0 1) h N ξ₀| ≤
    C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((c * N) ^ (1 / 2 : ℝ))) at h1
  change |counterexampleFun (logRatioTransform 0 1 ξ₀) -
    sincApprox (counterexampleFun ∘ logRatioTransform 0 1) h N ξ₀| ≤
    C₁ * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((c * N) ^ (1 / 2 : ℝ))) at h2
  rw [hf0, zero_sub, abs_neg] at h1
  rw [hf_xi0] at h2
  have htri : L ≤ |sincApprox (counterexampleFun ∘ logRatioTransform 0 1) h N ξ₀| +
      |L - sincApprox (counterexampleFun ∘ logRatioTransform 0 1) h N ξ₀| := by
    have hsum := abs_add_le
      (sincApprox (counterexampleFun ∘ logRatioTransform 0 1) h N ξ₀)
      (L - sincApprox (counterexampleFun ∘ logRatioTransform 0 1) h N ξ₀)
    rw [add_sub_cancel] at hsum
    exact (le_abs_self L).trans hsum
  have hle_sum : L ≤ (C + C₁) * ((N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((c * N) ^ (1 / 2 : ℝ)))) := by
    linarith
  have hdist := hN₀ N (le_max_left N₀ 1)
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity)] at hdist
  linarith

/-! ### 5. Endpoint-Singular Intended-Domain Witness on `[0, 1]` -/

/-- Endpoint-singular test function $f(x) = \sqrt{x(1 - x)}$ on $[0, 1]$: vanishes at both
endpoints, fails to be differentiable at $x = 0$ and $x = 1$, and transforms under
$\psi(\xi) = \mathrm{e}^\xi / (1 + \mathrm{e}^\xi)$ to $(2 \cosh(\xi / 2))^{-1} \in
H^1(\mathscr{D}_{\pi/2})$. -/
noncomputable def sqrtProdFun (x : ℝ) : ℝ :=
  Real.sqrt (x * (1 - x))

/-- Defining formula for `sqrtProdFun`. -/
theorem sqrtProdFun_def (x : ℝ) : sqrtProdFun x = Real.sqrt (x * (1 - x)) := rfl

/-- Boundary vanishing `sqrtProdFun 0 = 0` and `sqrtProdFun 1 = 0`. -/
theorem sqrtProdFun_boundary : sqrtProdFun 0 = 0 ∧ sqrtProdFun 1 = 0 := by
  constructor <;> simp [sqrtProdFun_def]

private lemma sqrtProdFun_comp_logRatio (ξ : ℝ) :
    (2 * Complex.cosh ((ξ : ℂ) / 2))⁻¹ = (sqrtProdFun (logRatioTransform 0 1 ξ) : ℂ) := by
  have hexp_pos : 0 < Real.exp ξ := Real.exp_pos ξ
  have h1exp : 1 + Real.exp ξ ≠ 0 := by positivity
  have hcosh_pos : 0 < Real.cosh (ξ / 2) := Real.cosh_pos (ξ / 2)
  have hsq : ((2 * Real.cosh (ξ / 2))⁻¹) ^ 2 =
      logRatioTransform 0 1 ξ * (1 - logRatioTransform 0 1 ξ) := by
    rw [logRatioTransform_def, Real.cosh_eq]
    have hexp_half : Real.exp (ξ / 2) * Real.exp (ξ / 2) = Real.exp ξ := by
      rw [← Real.exp_add]; congr 1; ring
    have hexp_neg_half : Real.exp (-(ξ / 2)) = (Real.exp (ξ / 2))⁻¹ := Real.exp_neg (ξ / 2)
    have hhalf_ne : Real.exp (ξ / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [hexp_neg_half]
    field_simp [h1exp, hhalf_ne]
    calc Real.exp (ξ / 2) ^ 2 * (1 + Real.exp ξ) ^ 2
        = Real.exp (ξ / 2) ^ 2 + 2 * Real.exp (ξ / 2) ^ 2 * Real.exp ξ +
            Real.exp (ξ / 2) ^ 2 * Real.exp ξ ^ 2 := by ring
      _ = Real.exp (ξ / 2) ^ 2 +
            2 * Real.exp (ξ / 2) ^ 2 * (Real.exp (ξ / 2) * Real.exp (ξ / 2)) +
            Real.exp (ξ / 2) ^ 2 * (Real.exp (ξ / 2) * Real.exp (ξ / 2)) ^ 2 := by
          rw [hexp_half]
      _ = (Real.exp (ξ / 2) ^ 2 + 1) ^ 2 * (0 + Real.exp ξ) *
            (1 + Real.exp ξ - (0 + Real.exp ξ)) := by
          rw [← hexp_half]; ring
  have hreal : (2 * Real.cosh (ξ / 2))⁻¹ = sqrtProdFun (logRatioTransform 0 1 ξ) := by
    rw [sqrtProdFun_def, ← hsq, Real.sqrt_sq (by positivity)]
  have hc : (((2 * Real.cosh (ξ / 2))⁻¹ : ℝ) : ℂ) =
      (sqrtProdFun (logRatioTransform 0 1 ξ) : ℂ) :=
    congrArg Complex.ofReal hreal
  have hcast : (2 * Complex.cosh ((ξ : ℂ) / 2))⁻¹ =
      (((2 * Real.cosh (ξ / 2))⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cosh,
      Complex.ofReal_div, Complex.ofReal_ofNat]
  exact hcast.trans hc

/-- **Endpoint-singular Sinc convergence witness**: on $f(x) = \sqrt{x(1 - x)}$ on $[0, 1]$ with
canonical log-ratio map $\psi(\xi) = \mathrm{e}^\xi / (1 + \mathrm{e}^\xi)$, the
endpoint-zero-extended Sinc approximant with $d' = \pi / 2$ and $\beta' = 1 / 2$ converges
uniformly on $[0, 1]$ at rate
$O(N^{1/2} \exp[-(\pi (\pi/2) (1/2) N)^{1/2}])$. -/
theorem sqrtProdFun_transformed_convergence :
    let ψ : ℝ → ℝ := logRatioTransform 0 1
    let ψInv : ℝ → ℝ := logRatioInv 0 1
    let d' : ℝ := Real.pi / 2
    let β' : ℝ := 1 / 2
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      let h := optimalStepSize d' β' N
      ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |sqrtProdFun x - closedTransformedSincApprox sqrtProdFun ψ ψInv 0 1 h N x| ≤
          C * (N : ℝ) ^ (1 / 2 : ℝ) * Real.exp (-((Real.pi * d' * β' * N) ^ (1 / 2 : ℝ))) := by
  dsimp only
  let F : ℂ → ℂ := fun z ↦ (2 * Complex.cosh (z / 2))⁻¹
  have hFH1 : Approximation.IsStripHardyOne F (Real.pi / 2) := by
    have hbase := inv_cosh_strip_hardy
    rw [Approximation.isStripHardyOne_iff] at hbase ⊢
    obtain ⟨hdiff, hint, M, hM⟩ := hbase
    have hdiff_comp : DifferentiableOn ℂ (fun z : ℂ ↦ (Complex.cosh (z / 2))⁻¹)
        {z : ℂ | |z.im| < Real.pi / 2} :=
      hdiff.comp (differentiableOn_id.div_const 2) fun z hz ↦ by
        change |(z / 2).im| < Real.pi / 4
        have him : (z / 2).im = z.im / 2 := by simp
        have hzim : |z.im| < Real.pi / 2 := hz
        rw [him, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
    have hdiff' : DifferentiableOn ℂ F {z : ℂ | |z.im| < Real.pi / 2} :=
      (hdiff_comp.const_mul (2 : ℂ)⁻¹).congr fun z _ ↦ by
        dsimp [F]; rw [mul_inv, mul_comm]
    refine ⟨hdiff', ?_, 2 * M, ?_⟩
    · intro y hy
      have hy2 : y / 2 ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have hint1 := hint (y / 2) hy2
      have hint2 : Integrable
          (fun t : ℝ ↦ (Complex.cosh (((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹) := by
        have hcomp := hint1.comp_mul_left' (by norm_num : (1 / 2 : ℝ) ≠ 0)
        refine hcomp.congr (ae_of_all _ fun t ↦ ?_)
        change (Complex.cosh ((((1 / 2 : ℝ) * t : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹ =
          (Complex.cosh (((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹
        have harg : ((((1 / 2 : ℝ) * t : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I) =
            ((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg]
      have heq : (fun t : ℝ ↦ F ((t : ℂ) + (y : ℂ) * I)) =
          fun t : ℝ ↦ (2 : ℂ)⁻¹ *
            (Complex.cosh (((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹ := by
        ext t
        dsimp [F]
        have harg : ((t : ℂ) + (y : ℂ) * I) / 2 =
            ((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, mul_inv]
      rw [heq]
      exact hint2.const_mul _
    · intro y hy
      have hy2 : y / 2 ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
        ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have heq : (fun t : ℝ ↦ ‖F ((t : ℂ) + (y : ℂ) * I)‖) =
          fun t : ℝ ↦ (2 : ℝ)⁻¹ *
            ‖(Complex.cosh (((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹‖ := by
        ext t
        dsimp [F]
        have harg : ((t : ℂ) + (y : ℂ) * I) / 2 =
            ((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [harg, mul_inv, norm_mul, norm_inv]
        norm_num
      rw [heq, integral_const_mul,
        show (fun t : ℝ ↦ ‖(Complex.cosh (((t / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹‖) =
          fun t : ℝ ↦ ‖(Complex.cosh (((2⁻¹ * t : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹‖ by
            ext t; ring_nf,
        Measure.integral_comp_mul_left
          (fun t : ℝ ↦ ‖(Complex.cosh ((t : ℂ) + ((y / 2 : ℝ) : ℂ) * I))⁻¹‖) (2⁻¹ : ℝ)]
      have hM2 := hM (y / 2) hy2
      have hM_nn : 0 ≤ M :=
        (integral_nonneg fun _ ↦ norm_nonneg _).trans hM2
      have hcoef : (2 : ℝ)⁻¹ * |(2⁻¹ : ℝ)|⁻¹ = 1 := by
        norm_num
      rw [smul_eq_mul, abs_inv, ← mul_assoc, hcoef, one_mul]
      linarith
  have hFexp : ∀ ξ : ℝ, ‖F (ξ : ℂ)‖ ≤ 1 * Real.exp (-(1 / 2 : ℝ) * |ξ|) := by
    intro ξ
    have heq : F (ξ : ℂ) = (2 : ℂ)⁻¹ * (Complex.cosh (((ξ / 2 : ℝ) : ℂ)))⁻¹ := by
      dsimp [F]
      have harg : (ξ : ℂ) / 2 = ((ξ / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [harg, mul_inv]
    rw [heq, norm_mul, norm_inv, Complex.norm_ofNat]
    have hdec := inv_cosh_real_decay (ξ / 2)
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdec
    have hmul : (2 : ℝ)⁻¹ * ‖(Complex.cosh (((ξ / 2 : ℝ) : ℂ)))⁻¹‖ ≤
        1 * Real.exp (-(1 / 2 : ℝ) * |ξ|) := by
      calc (2 : ℝ)⁻¹ * ‖(Complex.cosh (((ξ / 2 : ℝ) : ℂ)))⁻¹‖
          ≤ (2 : ℝ)⁻¹ * (2 * Real.exp (-1 * (|ξ| / 2))) := by gcongr
        _ = 1 * Real.exp (-(1 / 2 : ℝ) * |ξ|) := by
            rw [show -1 * (|ξ| / 2) = -(1 / 2 : ℝ) * |ξ| by ring]
            ring
    exact hmul
  obtain ⟨C, hC0, hconv⟩ := transformed_convergence_closed (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < Real.pi / 2)
    (logRatioTransform_mem_Ioo zero_lt_one)
    (fun x hx ↦ logRatioTransform_right_inv hx)
    sqrtProdFun_boundary.1 sqrtProdFun_boundary.2
    sqrtProdFun_comp_logRatio hFH1 hFexp
  exact ⟨C, hC0, fun N hN ↦ (hconv N hN).1⟩

end Papers.arxiv_2410_04096

end

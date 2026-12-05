module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michiel Lassuyt, Emma Vancayseele, Wouter
   Deleersnyder, David Dudal, Sebbe Stouten, Koen Van Den Abeele, "A Novel Interpolation-Based
   Method for Solving the One-Dimensional Wave Equation on a Domain with a Moving Boundary",
   arXiv:2408.16483, https://arxiv.org/abs/2408.16483, DOI:
   https://doi.org/10.1007/s00033-025-02499-6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_16483.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Numerical Reconstruction Methods, Benchmark Initial Conditions, and Sharp Amplitude Error Bounds

This module formalizes Section 4, Section 5, and Appendix A of `arXiv:2408.16483`
(*A Novel Interpolation-Based Method for Solving the One-Dimensional Wave Equation on a Domain
with a Moving Boundary* by Michiel Lassuyt, Emma Vancayseele, Wouter Deleersnyder, David Dudal,
Sebbe Stouten, and Koen Van Den Abeele):

1. **Section 4 (`\label{sec:numerical_methods}`, `main.tex:274-323`)**:
   - Subluminal characteristic monotonicity: when $|\dot{L}(t)| < 1$, both $t \mapsto t - L(t)$ and
     $t \mapsto t + L(t)$ are strictly increasing, so $t - L(t) \ge -L(0)$ and
     $t + L(t) \ge L(0)$ for all $t \ge 0$.
   - The quadratic initial-interval seed polynomial
     $R(\xi) = \frac{1 + \dot{L}(0)}{L(0)}(\xi + L(0))
     - \frac{\dot{L}(0)}{2 L(0)^2}(\xi + L(0))^2$ and its $C^1$ boundary-gluing identities at
     $\xi = \pm L(0)$.
   - The iterative backtracing formula:
     $R(t_0 + L(t_0)) = R(t_m - L(t_m)) + 2(m + 1)$ along a backtracing chain
     $t_j - L(t_j) = t_{j+1} + L(t_{j+1})$.
   - The Interpolation-Based Method for $R$ (IMR): the no-extrapolation
     criterion $t_i - L(t_i) < t_{i-1} + L(t_{i-1}) \iff t_i - t_{i-1} < L(t_i) + L(t_{i-1})$,
     the adaptive time-point density $\rho / L(t)$, and the region-boundary reflection sequence
     $\hat{t}_0 = 0$, $\hat{t}_{i+1} - L(\hat{t}_{i+1}) = \hat{t}_i + L(\hat{t}_i)$ with
     $\hat{\xi}_i = \hat{t}_i + L(\hat{t}_i)$ and $R(\hat{\xi}_i) = 2(i + 1)$.
   - The Interpolation-Based Method of Characteristics (IMC): reduction of $u(x, t) = v(t + x) +
     w(t - x)$ via
     $u(0, t) = 0$ to $u(x, t) = w(t - x) - w(t + x)$, construction of the initial characteristic
     profile $w(\xi) = \frac{-f(\xi) - \int_0^\xi g(x')\,dx'}{2}$ on $[-L(0), L(0)]$, verification
     of $u(x, 0) = f(x)$, $\partial_t u(x, 0) = g(x)$, the moving-boundary reflection condition
     $u(L(t), t) = 0 \iff w(t + L(t)) = w(t - L(t))$, and assembly into
     `IsMovingBoundaryWaveSolution`.
2. **Section 5 (`\label{sec:results}`, `main.tex:325-452`)**:
   - The sine-wave and Gaussian-pulse benchmark initial conditions and verification that the
     sine initial data satisfies
     `InitialBoundaryCompatible` with
     $g(x) = \left.\partial_t \left[2 \sin\left(4\pi \frac{x}{L(t)}\right)\right]\right|_{t=0}$.
   - The boundary-condition and spatial root-mean-square error indicators
     $\varepsilon_{\text{BC}, R}$, $\varepsilon_{\text{BC}, w}$, and $\varepsilon_{\text{RMS}}(t)$.
3. **Section 5.1 & Appendix A (`\label{sec:results_initial}`,
   `main.tex:372-382`, `main.tex:495-521`)**:
   - The repaired eigenmode characteristic profile
     $w_{\text{approx}}(\xi) = \sum_{n \ne 0} C_n e^{-i \pi n R(\xi)}$ and error profile
     $\tilde{w}(\xi) = w_{\text{exact}}(\xi) - w_{\text{approx}}(\xi)$, together with
     machine-checked counterexamples for the literal sign discrepancy in `main.tex:380, 502`.
   - The wave-error decomposition
     $\varepsilon(x, t) = u_{\text{exact}}(x, t) - u_{\text{approx}}(x, t)
     = \tilde{w}(t - x) - \tilde{w}(t + x)$.
   - Image invariance of $\tilde{w}$ across all reflection intervals
     $[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$.
   - The global amplitude error upper bound
     $|u_{\text{exact}}(x, t) - u_{\text{approx}}(x, t)| \le M = \varepsilon_{\text{IC}}$ and its
     sharpness/attainability in $[-L(0), L(0)]$ and in every reflection interval
     $[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$, wired directly to the truncated
     eigenmode series `truncatedEigenmodeWave`.

## Main declarations

- `Papers.arxiv_2408_16483.strictMono_sub_length`,
  `Papers.arxiv_2408_16483.strictMono_add_length`: subluminal characteristic monotonicity.
- `Papers.arxiv_2408_16483.quadraticSeedR`,
  `Papers.arxiv_2408_16483.quadraticSeedR_c1_gluing`: quadratic initial seed and $C^1$ gluing.
- `Papers.arxiv_2408_16483.backtracing_R_eq`: iterative backtracing identity.
- `Papers.arxiv_2408_16483.IsRegionBoundarySeq`,
  `Papers.arxiv_2408_16483.regionBoundaryXi`,
  `Papers.arxiv_2408_16483.R_regionBoundaryXi`: IMR reflection boundaries.
- `Papers.arxiv_2408_16483.characteristicWave`,
  `Papers.arxiv_2408_16483.imcInitialW`,
  `Papers.arxiv_2408_16483.isMovingBoundaryWaveSolution_characteristicWave`: IMC wave
  representation, initial characteristic profile, and Eq. (1) solution verification.
- `Papers.arxiv_2408_16483.sineInitialPos`, `Papers.arxiv_2408_16483.sineInitialVel`,
  `Papers.arxiv_2408_16483.sineInitial_compatible`: benchmark initial conditions and
  initial-boundary compatibility.
- `Papers.arxiv_2408_16483.errorBCR`, `Papers.arxiv_2408_16483.errorBCW`,
  `Papers.arxiv_2408_16483.errorRMS`: error indicators.
- `Papers.arxiv_2408_16483.wApproxEigenmode`, `Papers.arxiv_2408_16483.wTildeInitial`,
  `Papers.arxiv_2408_16483.amplitudeErrorBound`,
  `Papers.arxiv_2408_16483.amplitude_error_le_bound`,
  `Papers.arxiv_2408_16483.amplitude_error_bound_attained_in_reflection_interval`,
  `Papers.arxiv_2408_16483.eigenmode_amplitude_error_le_bound`,
  `Papers.arxiv_2408_16483.eigenmode_amplitude_error_bound_attained_in_reflection_interval`:
  Appendix A sharp amplitude error bound and eigenmode wiring.
- `Papers.arxiv_2408_16483.wApproxEigenmodePaper_counterexample`,
  `Papers.arxiv_2408_16483.wTildeInitialPaper_upper_bound_counterexample`: machine-checked
  counterexamples for the sign discrepancy in `main.tex:380, 502`.

## Source correspondence

- `\label{sec:numerical_methods}` (`main.tex:274-323`)
- `\label{sec:backtracing}`, `\label{eq:backtrace_procedure}` (`main.tex:281-287`)
- `\label{sec:interpol}` (`main.tex:289-314`)
- `\label{sec:method_characteristics}` (`main.tex:315-323`)
- `\label{sec:results}`, `\label{tab:errors}` (`main.tex:325-370`)
- `\label{sec:results_initial}` (`main.tex:372-395`)
- `\label{sec:results_boundary}` (`main.tex:396-418`)
- `\label{sec:RMSE}`, `\label{eq:rmse}` (`main.tex:420-452`)
- `\label{appendix:error_bound}`, `\label{eq:appendix}` (`main.tex:495-521`)

## Formalization Notes

See `README.md#formalization-notes` Section 2 for the sign discrepancy in `main.tex:380, 502`
regarding $w_{\text{approx}}(\xi)$ and $\tilde{w}(\xi)$, refuted by
`wApproxEigenmodePaper_counterexample` and `wTildeInitialPaper_upper_bound_counterexample` and
repaired by `wApproxEigenmode` and `wTildeInitial`.
-/

public section

namespace Papers.arxiv_2408_16483

open Real Complex MeasureTheory Set

/-! ### 1. Section 4: Subluminal Characteristics, Initial Seed, Backtracing, and IMR -/

/-- When the moving boundary is subluminal ($|\dot{L}(t)| < 1$ for all $t$), the outgoing
characteristic map $t \mapsto t - L(t)$ is strictly increasing (`main.tex:275`). -/
theorem strictMono_sub_length {L : ℝ → ℝ} (hL : Differentiable ℝ L)
    (hsub : ∀ t : ℝ, |deriv L t| < 1) :
    StrictMono (fun t ↦ t - L t) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hderiv : HasDerivAt (fun s ↦ s - L s) (1 - deriv L t) t :=
    (hasDerivAt_id' t).sub (hL t).hasDerivAt
  rw [hderiv.deriv]
  have hlt : deriv L t < 1 := (abs_lt.mp (hsub t)).2
  linarith

/-- When the moving boundary is subluminal ($|\dot{L}(t)| < 1$ for all $t$), the incoming
characteristic map $t \mapsto t + L(t)$ is strictly increasing (`main.tex:275`). -/
theorem strictMono_add_length {L : ℝ → ℝ} (hL : Differentiable ℝ L)
    (hsub : ∀ t : ℝ, |deriv L t| < 1) :
    StrictMono (fun t ↦ t + L t) := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  have hderiv : HasDerivAt (fun s ↦ s + L s) (1 + deriv L t) t :=
    (hasDerivAt_id' t).add (hL t).hasDerivAt
  rw [hderiv.deriv]
  have hgt : -1 < deriv L t := (abs_lt.mp (hsub t)).1
  linarith

/-- For a subluminal boundary ($|\dot{L}(t)| < 1$) and any $t \ge 0$, we have
$t - L(t) \ge -L(0)$ (`main.tex:275`). -/
theorem sub_length_ge_neg_init {L : ℝ → ℝ} (hL : Differentiable ℝ L)
    (hsub : ∀ t : ℝ, |deriv L t| < 1) {t : ℝ} (ht : 0 ≤ t) :
    -L 0 ≤ t - L t := by
  have h0 : (0 : ℝ) - L 0 ≤ t - L t := (strictMono_sub_length hL hsub).monotone ht
  linarith

/-- For a subluminal boundary ($|\dot{L}(t)| < 1$) and any $t \ge 0$, we have
$t + L(t) \ge L(0)$ (`main.tex:275`). -/
theorem add_length_ge_init {L : ℝ → ℝ} (hL : Differentiable ℝ L)
    (hsub : ∀ t : ℝ, |deriv L t| < 1) {t : ℝ} (ht : 0 ≤ t) :
    L 0 ≤ t + L t := by
  have h0 : (0 : ℝ) + L 0 ≤ t + L t := (strictMono_add_length hL hsub).monotone ht
  linarith

/-- The quadratic seed polynomial on the initial interval $[-L_0, L_0]$ (`main.tex:277`):
$$R(\xi) = \frac{1 + v_0}{L_0}(\xi + L_0) - \frac{v_0}{2 L_0^2}(\xi + L_0)^2,$$
where $L_0 = L(0)$ and $v_0 = \dot{L}(0)$. -/
noncomputable def quadraticSeedR (L₀ v₀ ξ : ℝ) : ℝ :=
  ((1 + v₀) / L₀) * (ξ + L₀) - (v₀ / (2 * L₀ ^ 2)) * (ξ + L₀) ^ 2

lemma quadraticSeedR_def (L₀ v₀ ξ : ℝ) :
    quadraticSeedR L₀ v₀ ξ =
      ((1 + v₀) / L₀) * (ξ + L₀) - (v₀ / (2 * L₀ ^ 2)) * (ξ + L₀) ^ 2 := by
  rfl

/-- The quadratic seed polynomial vanishes at the left endpoint $\xi = -L_0$ (`main.tex:277`). -/
@[simp]
theorem quadraticSeedR_neg_init (L₀ v₀ : ℝ) :
    quadraticSeedR L₀ v₀ (-L₀) = 0 := by
  simp [quadraticSeedR_def]

/-- When $L_0 \ne 0$, the quadratic seed polynomial equals $2$ at the right endpoint $\xi = L_0$
(`main.tex:277`). -/
theorem quadraticSeedR_pos_init {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (v₀ : ℝ) :
    quadraticSeedR L₀ v₀ L₀ = 2 := by
  rw [quadraticSeedR_def]
  field_simp
  ring

/-- When $L_0 \ne 0$, the quadratic seed satisfies $R(L_0) - R(-L_0) = 2$, ensuring continuity of
$R$ at $\xi = L(0)$ under the difference equation $R(t + L(t)) = 2 + R(t - L(t))$
(`main.tex:277`). -/
theorem quadraticSeedR_boundary_diff {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (v₀ : ℝ) :
    quadraticSeedR L₀ v₀ L₀ - quadraticSeedR L₀ v₀ (-L₀) = 2 := by
  rw [quadraticSeedR_pos_init hL₀, quadraticSeedR_neg_init, sub_zero]

/-- Explicit derivative of the quadratic seed polynomial `quadraticSeedR` at any
$\xi \in \mathbb{R}$. -/
theorem hasDerivAt_quadraticSeedR (L₀ v₀ ξ : ℝ) :
    HasDerivAt (quadraticSeedR L₀ v₀)
      ((1 + v₀) / L₀ - (v₀ / L₀ ^ 2) * (ξ + L₀)) ξ := by
  unfold quadraticSeedR
  have h1 : HasDerivAt (fun x ↦ x + L₀) 1 ξ := (hasDerivAt_id' ξ).add_const L₀
  have h2 : HasDerivAt (fun x ↦ ((1 + v₀) / L₀) * (x + L₀)) (((1 + v₀) / L₀) * 1) ξ :=
    h1.const_mul ((1 + v₀) / L₀)
  have h3 : HasDerivAt (fun x ↦ (x + L₀) ^ 2) (2 * (ξ + L₀) ^ (2 - 1) * 1) ξ :=
    h1.pow 2
  have h4 : HasDerivAt (fun x ↦ (v₀ / (2 * L₀ ^ 2)) * (x + L₀) ^ 2)
      ((v₀ / (2 * L₀ ^ 2)) * (2 * (ξ + L₀) ^ (2 - 1) * 1)) ξ :=
    h3.const_mul (v₀ / (2 * L₀ ^ 2))
  have h5 : HasDerivAt
      (fun x ↦ ((1 + v₀) / L₀) * (x + L₀) - (v₀ / (2 * L₀ ^ 2)) * (x + L₀) ^ 2)
      (((1 + v₀) / L₀) * 1 - (v₀ / (2 * L₀ ^ 2)) * (2 * (ξ + L₀) ^ (2 - 1) * 1)) ξ :=
    h2.sub h4
  convert h5 using 1
  ring

theorem deriv_quadraticSeedR (L₀ v₀ ξ : ℝ) :
    deriv (quadraticSeedR L₀ v₀) ξ =
      (1 + v₀) / L₀ - (v₀ / L₀ ^ 2) * (ξ + L₀) :=
  (hasDerivAt_quadraticSeedR L₀ v₀ ξ).deriv

/-- Derivative of the quadratic seed polynomial at $\xi = -L_0$ (`main.tex:277`). -/
theorem deriv_quadraticSeedR_neg_init (L₀ v₀ : ℝ) :
    deriv (quadraticSeedR L₀ v₀) (-L₀) = (1 + v₀) / L₀ := by
  rw [deriv_quadraticSeedR]
  ring

/-- Derivative of the quadratic seed polynomial at $\xi = L_0$ (`main.tex:277`). -/
theorem deriv_quadraticSeedR_pos_init {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (v₀ : ℝ) :
    deriv (quadraticSeedR L₀ v₀) L₀ = (1 - v₀) / L₀ := by
  rw [deriv_quadraticSeedR]
  field_simp
  ring

/-- The quadratic seed polynomial satisfies the $C^1$ boundary-gluing condition
$(1 + v_0) R'(L_0) = (1 - v_0) R'(-L_0)$, so differentiating $R(t + L(t)) = 2 + R(t - L(t))$ at
$t = 0$ yields a continuous first derivative at $\xi = L(0)$ (`main.tex:277`). -/
theorem quadraticSeedR_c1_gluing {L₀ : ℝ} (hL₀ : L₀ ≠ 0) (v₀ : ℝ) :
    (1 + v₀) * deriv (quadraticSeedR L₀ v₀) L₀ =
      (1 - v₀) * deriv (quadraticSeedR L₀ v₀) (-L₀) := by
  rw [deriv_quadraticSeedR_pos_init hL₀, deriv_quadraticSeedR_neg_init]
  ring

/-- The iterative backtracing relation (`\label{eq:backtrace_procedure}`, `main.tex:283-286`):
along any chain $t_0, t_1, \dots, t_m$ satisfying $t_j - L(t_j) = t_{j+1} + L(t_{j+1})$ for
$0 \le j < m$, a solution $R$ of $R(t + L(t)) - R(t - L(t)) = 2$ satisfies
$$R(t_0 + L(t_0)) = R(t_m - L(t_m)) + 2(m + 1).$$ -/
theorem backtracing_R_eq {R L : ℝ → ℝ} (hR : SatisfiesRCondition R L)
    (tSeq : ℕ → ℝ) (m : ℕ)
    (hStep : ∀ j < m, tSeq j - L (tSeq j) = tSeq (j + 1) + L (tSeq (j + 1))) :
    R (tSeq 0 + L (tSeq 0)) = R (tSeq m - L (tSeq m)) + 2 * ((m : ℝ) + 1) := by
  rw [satisfiesRCondition_iff] at hR
  induction m with
  | zero =>
    have h0 := hR (tSeq 0)
    push_cast
    linarith
  | succ m ih =>
    have hih : R (tSeq 0 + L (tSeq 0)) = R (tSeq m - L (tSeq m)) + 2 * ((m : ℝ) + 1) :=
      ih (fun j hj ↦ hStep j (Nat.lt_succ_of_lt hj))
    have hlink : tSeq m - L (tSeq m) = tSeq (m + 1) + L (tSeq (m + 1)) :=
      hStep m (Nat.lt_succ_self m)
    have hnext : R (tSeq (m + 1) + L (tSeq (m + 1))) - R (tSeq (m + 1) - L (tSeq (m + 1))) = 2 :=
      hR (tSeq (m + 1))
    rw [hih, hlink]
    push_cast
    linarith

/-- Equivalence of the two forms of the IMR no-extrapolation condition (`main.tex:299`):
$t_i - L(t_i) < t_{i-1} + L(t_{i-1}) \iff t_i - t_{i-1} < L(t_i) + L(t_{i-1})$. -/
theorem imrNoExtrapolation_iff (L : ℝ → ℝ) (tPrev tCurr : ℝ) :
    tCurr - L tCurr < tPrev + L tPrev ↔ tCurr - tPrev < L tCurr + L tPrev := by
  constructor <;> intro h <;> linarith

/-- The adaptive time-grid density $\rho \frac{1}{L(t)}$ with resolution parameter $\rho$ used in
the Interpolation-Based Method (IMR) (`main.tex:299`). -/
noncomputable def imrTimeDensity (ρ : ℝ) (L : ℝ → ℝ) (t : ℝ) : ℝ :=
  ρ / L t

lemma imrTimeDensity_def (ρ : ℝ) (L : ℝ → ℝ) (t : ℝ) :
    imrTimeDensity ρ L t = ρ / L t := by
  rfl

/-- A sequence of reflection times $\hat{t}_0, \hat{t}_1, \dots$ defining the boundaries between
consecutive characteristic regions (`main.tex:303-312`):
$\hat{t}_0 = 0$ and $\hat{t}_{i+1} - L(\hat{t}_{i+1}) = \hat{t}_i + L(\hat{t}_i)$ for all
$i \in \mathbb{N}$. -/
def IsRegionBoundarySeq (L : ℝ → ℝ) (tHat : ℕ → ℝ) : Prop :=
  tHat 0 = 0 ∧ ∀ i : ℕ, tHat (i + 1) - L (tHat (i + 1)) = tHat i + L (tHat i)

lemma isRegionBoundarySeq_def (L : ℝ → ℝ) (tHat : ℕ → ℝ) :
    IsRegionBoundarySeq L tHat ↔
      tHat 0 = 0 ∧ ∀ i : ℕ, tHat (i + 1) - L (tHat (i + 1)) = tHat i + L (tHat i) := by
  rfl

@[simp]
lemma isRegionBoundarySeq_iff (L : ℝ → ℝ) (tHat : ℕ → ℝ) :
    IsRegionBoundarySeq L tHat ↔
      tHat 0 = 0 ∧ ∀ i : ℕ, tHat (i + 1) - L (tHat (i + 1)) = tHat i + L (tHat i) := by
  rfl

/-- The region-boundary points $\hat{\xi}_i = \hat{t}_i + L(\hat{t}_i)$ separating consecutive
piecewise-spline interpolation intervals $[\hat{\xi}_i, \hat{\xi}_{i+1}]$ (`main.tex:312-313`). -/
noncomputable def regionBoundaryXi (L : ℝ → ℝ) (tHat : ℕ → ℝ) (i : ℕ) : ℝ :=
  tHat i + L (tHat i)

lemma regionBoundaryXi_def (L : ℝ → ℝ) (tHat : ℕ → ℝ) (i : ℕ) :
    regionBoundaryXi L tHat i = tHat i + L (tHat i) := by
  rfl

/-- At $i = 0$, the initial region-boundary point is $\hat{\xi}_0 = L(0)$ (`main.tex:307`). -/
theorem regionBoundaryXi_zero {L : ℝ → ℝ} {tHat : ℕ → ℝ} (hSeq : IsRegionBoundarySeq L tHat) :
    regionBoundaryXi L tHat 0 = L 0 := by
  rw [regionBoundaryXi_def, hSeq.1, zero_add]

/-- When $L(t) > 0$ and $t \mapsto t - L(t)$ is strictly increasing, the reflection times
$\hat{t}_i$ form a strictly increasing sequence (`main.tex:303-313`). -/
theorem strictMono_tHat {L : ℝ → ℝ} {tHat : ℕ → ℝ} (hSeq : IsRegionBoundarySeq L tHat)
    (hLpos : ∀ t : ℝ, 0 < L t) (hSubMono : StrictMono (fun t ↦ t - L t)) :
    StrictMono tHat := by
  refine strictMono_nat_of_lt_succ (fun i ↦ ?_)
  have hlt : (fun t ↦ t - L t) (tHat i) < (fun t ↦ t - L t) (tHat (i + 1)) := by
    dsimp
    rw [hSeq.2 i]
    have hpos := hLpos (tHat i)
    linarith
  exact hSubMono.lt_iff_lt.mp hlt

/-- Every reflection time $\hat{t}_i$ with $i \ge 1$ is strictly positive. -/
theorem tHat_pos_of_one_le {L : ℝ → ℝ} {tHat : ℕ → ℝ} (hSeq : IsRegionBoundarySeq L tHat)
    (hLpos : ∀ t : ℝ, 0 < L t) (hSubMono : StrictMono (fun t ↦ t - L t))
    {i : ℕ} (hi : 1 ≤ i) :
    0 < tHat i := by
  have h0 : tHat 0 < tHat i := (strictMono_tHat hSeq hLpos hSubMono) hi
  rwa [hSeq.1] at h0

/-- When $L(t) > 0$ and both $t \mapsto t - L(t)$ and $t \mapsto t + L(t)$ are strictly increasing,
the region-boundary points $\hat{\xi}_i = \hat{t}_i + L(\hat{t}_i)$ are strictly increasing
(`main.tex:312-313`). -/
theorem strictMono_regionBoundaryXi {L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hSeq : IsRegionBoundarySeq L tHat) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t)) :
    StrictMono (regionBoundaryXi L tHat) :=
  hAddMono.comp (strictMono_tHat hSeq hLpos hSubMono)

/-- For every reflection index $i \ge 1$, the left endpoint $\hat{t}_i - L(\hat{t}_i)$ of the
$i$-th reflection interval satisfies $L(0) \le \hat{t}_i - L(\hat{t}_i)$ (`main.tex:307-310`). -/
theorem sub_length_tHat_ge_init {L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hSeq : IsRegionBoundarySeq L tHat) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) {i : ℕ} (hi : 1 ≤ i) :
    L 0 ≤ tHat i - L (tHat i) := by
  have h1 : tHat 1 - L (tHat 1) = L 0 := by
    rw [hSeq.2 0, hSeq.1, zero_add]
  have hle : tHat 1 - L (tHat 1) ≤ tHat i - L (tHat i) :=
    hSubMono.monotone ((strictMono_tHat hSeq hLpos hSubMono).monotone hi)
  linarith

/-- At the $i$-th region boundary $\hat{\xi}_i = \hat{t}_i + L(\hat{t}_i)$, any solution $R$ of
$R(t + L(t)) - R(t - L(t)) = 2$ with $R(-L(0)) = 0$ takes the value $R(\hat{\xi}_i) = 2(i + 1)$
(`main.tex:301-312`). -/
theorem R_regionBoundaryXi {R L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hR : SatisfiesRCondition R L) (hR0 : R (-L 0) = 0)
    (hSeq : IsRegionBoundarySeq L tHat) (i : ℕ) :
    R (regionBoundaryXi L tHat i) = 2 * ((i : ℝ) + 1) := by
  rw [satisfiesRCondition_iff] at hR
  induction i with
  | zero =>
    rw [regionBoundaryXi_zero hSeq]
    have hat0 := hR 0
    simp only [zero_add, zero_sub] at hat0
    push_cast
    linarith
  | succ i ih =>
    rw [regionBoundaryXi_def] at ih ⊢
    have hstep := hR (tHat (i + 1))
    rw [hSeq.2 i] at hstep
    push_cast
    linarith

/-! ### 2. Subsection 4.2.2: The Method of Characteristics (IMC) -/

/-- A d'Alembert superposition $u(x, t) = v(t + x) + w(t - x)$ satisfies the fixed left boundary
condition $u(0, t) = 0$ for all $t$ if and only if $v(t) = -w(t)$ for all $t$
(`main.tex:317-318`). -/
theorem dAlembertWave_zero_left_iff (v w : ℝ → ℝ) :
    (∀ t : ℝ, dAlembertWave v w 0 t = 0) ↔ ∀ t : ℝ, v t = -w t := by
  constructor <;> intro h t
  · have ht := h t
    simp only [dAlembertWave_def, add_zero, sub_zero] at ht
    linarith
  · simp [dAlembertWave_def, h t]

/-- When $u(x, t) = v(t + x) + w(t - x)$ satisfies $u(0, t) = 0$ for all $t$, it reduces to the
single-profile characteristic form $u(x, t) = w(t - x) - w(t + x)$ (`main.tex:318-320`). -/
theorem dAlembertWave_eq_sub_of_zero_left {v w : ℝ → ℝ}
    (h0 : ∀ t : ℝ, dAlembertWave v w 0 t = 0) (x t : ℝ) :
    dAlembertWave v w x t = w (t - x) - w (t + x) := by
  have hv := (dAlembertWave_zero_left_iff v w).mp h0
  rw [dAlembertWave_def, hv (t + x)]
  ring

/-- The single-profile characteristic wave solution $u(x, t) = w(t - x) - w(t + x)$ used in the
Method of Characteristics (IMC) and Appendix A (`main.tex:319`, `main.tex:496`). -/
noncomputable def characteristicWave (w : ℝ → ℝ) (x t : ℝ) : ℝ :=
  w (t - x) - w (t + x)

lemma characteristicWave_def (w : ℝ → ℝ) (x t : ℝ) :
    characteristicWave w x t = w (t - x) - w (t + x) := by
  rfl

/-- `characteristicWave w` is the d'Alembert wave `dAlembertWave (-w) w`. -/
theorem characteristicWave_eq_dAlembertWave (w : ℝ → ℝ) (x t : ℝ) :
    characteristicWave w x t = dAlembertWave (fun ξ ↦ -w ξ) w x t := by
  rw [characteristicWave_def, dAlembertWave_def]
  ring

/-- Every `characteristicWave w` automatically satisfies the fixed left Dirichlet boundary
condition $u(0, t) = 0$. -/
@[simp]
theorem characteristicWave_zero_left (w : ℝ → ℝ) (t : ℝ) :
    characteristicWave w 0 t = 0 := by
  simp [characteristicWave_def]

/-- Every twice-differentiable profile $w$ generates a `characteristicWave w` satisfying the
one-dimensional wave equation $\partial_{xx} u = \partial_{tt} u$. -/
theorem partialXX_eq_partialTT_characteristicWave {w : ℝ → ℝ}
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w)) (x t : ℝ) :
    partialXX (characteristicWave w) x t = partialTT (characteristicWave w) x t := by
  have hEq : characteristicWave w = dAlembertWave (fun ξ ↦ -w ξ) w := by
    ext x' t'
    exact characteristicWave_eq_dAlembertWave w x' t'
  have hneg : Differentiable ℝ (fun ξ ↦ -w ξ) := hw.neg
  have hneg' : Differentiable ℝ (deriv (fun ξ ↦ -w ξ)) := by
    have hderiv : deriv (fun ξ ↦ -w ξ) = fun ξ ↦ -deriv w ξ := by
      ext ξ
      exact deriv.neg
    rw [hderiv]
    exact hw'.neg
  rw [hEq]
  exact partialXX_eq_partialTT_dAlembertWave hneg hw hneg' hw' x t

/-- Algebraic solution of the initial characteristic system $w(-x) - w(x) = f(x)$ and
$w(-x) + w(x) = -G(x)$ (`main.tex:321`):
$w(x) = \frac{-f(x) - G(x)}{2}$ and $w(-x) = \frac{f(x) - G(x)}{2}$. -/
theorem imc_initial_system_solution {w f G : ℝ → ℝ} {x : ℝ}
    (hpos : w (-x) - w x = f x) (hvel : w (-x) + w x = -G x) :
    w x = (-f x - G x) / 2 ∧ w (-x) = (f x - G x) / 2 := by
  constructor <;> linarith

/-- The initial characteristic profile $w(\xi) = \frac{-f(\xi) - \int_0^\xi g(x')\,dx'}{2}$ on
$[-L(0), L(0)]$ constructed from the initial displacement $f$ and initial velocity $g$
(`main.tex:321`, `main.tex:506`). -/
noncomputable def imcInitialW (f g : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (-f ξ - ∫ x in (0 : ℝ)..ξ, g x) / 2

lemma imcInitialW_def (f g : ℝ → ℝ) (ξ : ℝ) :
    imcInitialW f g ξ = (-f ξ - ∫ x in (0 : ℝ)..ξ, g x) / 2 := by
  rfl

/-- For an odd function $g$ ($g(-x) = -g(x)$), its antiderivative
$G(x) = \int_0^x g(t)\,dt$ is even: $\int_0^{-x} g(t)\,dt = \int_0^x g(t)\,dt$. -/
theorem integral_zero_to_neg_of_odd {g : ℝ → ℝ}
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (x : ℝ) :
    (∫ t in (0 : ℝ)..(-x), g t) = ∫ t in (0 : ℝ)..x, g t := by
  have hcomp : (∫ t in (0 : ℝ)..x, g (-t)) = ∫ t in (-x)..(0 : ℝ), g t := by
    simp
  have hodd_int : (∫ t in (0 : ℝ)..x, g (-t)) = -(∫ t in (0 : ℝ)..x, g t) := by
    have hfun : (fun t ↦ g (-t)) = (fun t ↦ -g t) := by
      ext t
      exact hg_odd t
    rw [hfun, intervalIntegral.integral_neg]
  have hsymm : (∫ t in (-x)..(0 : ℝ), g t) = -(∫ t in (0 : ℝ)..(-x), g t) :=
    intervalIntegral.integral_symm 0 (-x)
  linarith

/-- For odd extensions of $f$ and $g$, evaluating `imcInitialW f g` at $-x$ yields
$w(-x) = \frac{f(x) - \int_0^x g(t)\,dt}{2}$ (`main.tex:321`). -/
theorem imcInitialW_neg {f g : ℝ → ℝ} (hf_odd : ∀ x : ℝ, f (-x) = -f x)
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (x : ℝ) :
    imcInitialW f g (-x) = (f x - ∫ t in (0 : ℝ)..x, g t) / 2 := by
  rw [imcInitialW_def, hf_odd x, integral_zero_to_neg_of_odd hg_odd x]
  ring

/-- When $f$ and $g$ are odd, the characteristic wave generated by
`imcInitialW f g` reproduces the initial displacement $u(x, 0) = f(x)$ (`main.tex:321`). -/
theorem characteristicWave_imcInitialW_zero {f g : ℝ → ℝ}
    (hf_odd : ∀ x : ℝ, f (-x) = -f x)
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) (x : ℝ) :
    characteristicWave (imcInitialW f g) x 0 = f x := by
  rw [characteristicWave_def, zero_sub, zero_add, imcInitialW_neg hf_odd hg_odd x,
    imcInitialW_def]
  ring

/-- Derivative of the initial characteristic profile `imcInitialW f g`:
$w'(\xi) = \frac{-f'(\xi) - g(\xi)}{2}$. -/
theorem hasDerivAt_imcInitialW {f g : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hg_cont : Continuous g) (ξ : ℝ) :
    HasDerivAt (imcInitialW f g) ((-deriv f ξ - g ξ) / 2) ξ := by
  have hint : HasDerivAt (fun y ↦ ∫ x in (0 : ℝ)..y, g x) (g ξ) ξ :=
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 ξ)
      (hg_cont.stronglyMeasurableAtFilter volume (nhds ξ))
      hg_cont.continuousAt
  have hsub : HasDerivAt (fun y ↦ -f y - ∫ x in (0 : ℝ)..y, g x) (-deriv f ξ - g ξ) ξ :=
    (hf ξ).hasDerivAt.neg.sub hint
  exact hsub.div_const 2

private lemma deriv_even_of_odd {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hf_odd : ∀ x : ℝ, f (-x) = -f x) (x : ℝ) :
    deriv f (-x) = deriv f x := by
  have h1 : HasDerivAt (fun y ↦ f (-y)) (deriv f (-x) * (-1)) x :=
    (hf (-x)).hasDerivAt.comp x (hasDerivAt_id' x).neg
  have h2 : HasDerivAt (fun y ↦ -f y) (-deriv f x) x :=
    (hf x).hasDerivAt.neg
  have hfun : (fun y ↦ f (-y)) = (fun y ↦ -f y) := by
    ext y
    exact hf_odd y
  rw [hfun] at h1
  have heq := h1.unique h2
  linarith

/-- When $f$ is differentiable and odd and $g$ is continuous and odd, the characteristic wave
generated by `imcInitialW f g` reproduces the initial velocity
$\frac{\partial u}{\partial t}(x, 0) = g(x)$ (`main.tex:321`). -/
theorem partialT_characteristicWave_imcInitialW_zero {f g : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hf_odd : ∀ x : ℝ, f (-x) = -f x)
    (hg_cont : Continuous g) (hg_odd : ∀ x : ℝ, g (-x) = -g x) (x : ℝ) :
    partialT (characteristicWave (imcInitialW f g)) x 0 = g x := by
  have h1 : HasDerivAt (fun t ↦ imcInitialW f g (t - x))
      (((-deriv f ((0 : ℝ) - x) - g ((0 : ℝ) - x)) / 2) * 1) (0 : ℝ) :=
    HasDerivAt.comp (0 : ℝ) (h₂ := imcInitialW f g) (h := fun t : ℝ ↦ t - x)
      (hasDerivAt_imcInitialW hf hg_cont ((0 : ℝ) - x))
      ((hasDerivAt_id' (0 : ℝ)).sub_const x)
  have h2 : HasDerivAt (fun t ↦ imcInitialW f g (t + x))
      (((-deriv f ((0 : ℝ) + x) - g ((0 : ℝ) + x)) / 2) * 1) (0 : ℝ) :=
    HasDerivAt.comp (0 : ℝ) (h₂ := imcInitialW f g) (h := fun t : ℝ ↦ t + x)
      (hasDerivAt_imcInitialW hf hg_cont ((0 : ℝ) + x))
      ((hasDerivAt_id' (0 : ℝ)).add_const x)
  have h12 : HasDerivAt (fun t ↦ characteristicWave (imcInitialW f g) x t)
      (((-deriv f ((0 : ℝ) - x) - g ((0 : ℝ) - x)) / 2) * 1 -
        ((-deriv f ((0 : ℝ) + x) - g ((0 : ℝ) + x)) / 2) * 1) 0 :=
    h1.sub h2
  rw [partialT_def, h12.deriv, zero_sub, zero_add, deriv_even_of_odd hf hf_odd x, hg_odd x]
  ring

/-- The moving right Dirichlet boundary condition $u(L(t), t) = 0$ for
$u(x, t) = w(t - x) - w(t + x)$ is equivalent to the reflection invariance condition
$w(t + L(t)) = w(t - L(t))$ (`main.tex:321`). -/
theorem characteristicWave_right_boundary_iff (w L : ℝ → ℝ) (t : ℝ) :
    characteristicWave w (L t) t = 0 ↔ w (t + L t) = w (t - L t) := by
  rw [characteristicWave_def]
  constructor <;> intro h <;> linarith

/-- Assembly of the Method of Characteristics (IMC) into Eq. (1)
(`\label{eq:wave-equation_system}`, `main.tex:61-69`, `315-323`):
any twice-differentiable profile $w$ matching the initial profile `imcInitialW f g` and its
derivative $(-f' - g) / 2$ on $[-L(0), L(0)]$ (for odd differentiable $f$ and odd continuous $g$)
and satisfying the reflection condition $w(t + L(t)) = w(t - L(t))$ on $[0, t_{\max}]$ generates a
solution `characteristicWave w` of `IsMovingBoundaryWaveSolution`. -/
theorem isMovingBoundaryWaveSolution_characteristicWave {w L f g : ℝ → ℝ} {tMax : ℝ}
    (hw : Differentiable ℝ w) (hw' : Differentiable ℝ (deriv w))
    (hf : Differentiable ℝ f) (hf_odd : ∀ x : ℝ, f (-x) = -f x)
    (hg_odd : ∀ x : ℝ, g (-x) = -g x)
    (hInit : ∀ ξ ∈ Icc (-L 0) (L 0), w ξ = imcInitialW f g ξ)
    (hInitDeriv : ∀ ξ ∈ Icc (-L 0) (L 0), deriv w ξ = (-deriv f ξ - g ξ) / 2)
    (hRefl : ∀ t ∈ Icc 0 tMax, w (t + L t) = w (t - L t)) :
    IsMovingBoundaryWaveSolution (characteristicWave w) L f g tMax := by
  rw [isMovingBoundaryWaveSolution_iff]
  refine ⟨fun t _ x _ ↦ partialXX_eq_partialTT_characteristicWave hw hw' x t,
    fun t _ ↦ characteristicWave_zero_left w t,
    fun t ht ↦ (characteristicWave_right_boundary_iff w L t).mpr (hRefl t ht),
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hx_mem : x ∈ Icc (-L 0) (L 0) := ⟨by linarith [hx.1, hx.2], hx.2⟩
    have hneg_mem : -x ∈ Icc (-L 0) (L 0) := ⟨by linarith [hx.2], by linarith [hx.1, hx.2]⟩
    have h0 := characteristicWave_imcInitialW_zero hf_odd hg_odd x
    rw [characteristicWave_def, zero_sub, zero_add] at h0
    rw [characteristicWave_def, zero_sub, zero_add, hInit (-x) hneg_mem, hInit x hx_mem, h0]
  · have hx_mem : x ∈ Icc (-L 0) (L 0) := ⟨by linarith [hx.1, hx.2], hx.2⟩
    have hneg_mem : -x ∈ Icc (-L 0) (L 0) := ⟨by linarith [hx.2], by linarith [hx.1, hx.2]⟩
    have h1 : HasDerivAt (fun t ↦ w (t - x)) (deriv w (0 - x) * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := w) (h := fun t : ℝ ↦ t - x)
        (hw ((0 : ℝ) - x)).hasDerivAt ((hasDerivAt_id' (0 : ℝ)).sub_const x)
    have h2 : HasDerivAt (fun t ↦ w (t + x)) (deriv w (0 + x) * 1) 0 :=
      HasDerivAt.comp (0 : ℝ) (h₂ := w) (h := fun t : ℝ ↦ t + x)
        (hw ((0 : ℝ) + x)).hasDerivAt ((hasDerivAt_id' (0 : ℝ)).add_const x)
    have h12 : HasDerivAt (fun t ↦ characteristicWave w x t)
        (deriv w (0 - x) * 1 - deriv w (0 + x) * 1) 0 := h1.sub h2
    rw [partialT_def, h12.deriv, zero_sub, zero_add,
      hInitDeriv (-x) hneg_mem, hInitDeriv x hx_mem, deriv_even_of_odd hf hf_odd x, hg_odd x]
    ring

/-! ### 3. Section 5: Selected Benchmark Initial Conditions and Error Indicators -/

/-- The standing sine-wave initial displacement $f(x) = 2 \sin\left(4 \pi \frac{x}{L_0}\right)$
from Table 2 (`\label{tab:initial_conditions}`, `main.tex:350`). -/
noncomputable def sineInitialPos (L₀ x : ℝ) : ℝ :=
  2 * Real.sin (4 * Real.pi * (x / L₀))

lemma sineInitialPos_def (L₀ x : ℝ) :
    sineInitialPos L₀ x = 2 * Real.sin (4 * Real.pi * (x / L₀)) := by
  rfl

/-- The sine-wave initial velocity $g(x) = -\frac{x}{L(0)} \dot{L}(0) f'(x)$ from Table 2
(`\label{tab:initial_conditions}`, `main.tex:350`). -/
noncomputable def sineInitialVel (L : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(x / L 0) * deriv L 0 * deriv (sineInitialPos (L 0)) x

lemma sineInitialVel_def (L : ℝ → ℝ) (x : ℝ) :
    sineInitialVel L x = -(x / L 0) * deriv L 0 * deriv (sineInitialPos (L 0)) x := by
  rfl

/-- The Gaussian-pulse initial displacement
$f(x) = 2 \exp\left(-\frac{1}{2}\left[\frac{x - L_0 / 2}{L_0 / 16}\right]^2\right)$ from Table 2
(`\label{tab:initial_conditions}`, `main.tex:351`). -/
noncomputable def gaussianInitialPos (L₀ x : ℝ) : ℝ :=
  2 * Real.exp (-(1 / 2 : ℝ) * ((x - L₀ / 2) / (L₀ / 16)) ^ 2)

lemma gaussianInitialPos_def (L₀ x : ℝ) :
    gaussianInitialPos L₀ x =
      2 * Real.exp (-(1 / 2 : ℝ) * ((x - L₀ / 2) / (L₀ / 16)) ^ 2) := by
  rfl

/-- The Gaussian-pulse initial velocity $g(x) = 0$ from Table 2
(`\label{tab:initial_conditions}`, `main.tex:351`). -/
noncomputable def gaussianInitialVel (_x : ℝ) : ℝ :=
  0

lemma gaussianInitialVel_def (x : ℝ) :
    gaussianInitialVel x = 0 := by
  rfl

/-- Explicit spatial derivative of `sineInitialPos L₀`:
$f'(x) = \frac{8 \pi}{L_0} \cos\left(4 \pi \frac{x}{L_0}\right)$. -/
theorem hasDerivAt_sineInitialPos (L₀ x : ℝ) :
    HasDerivAt (sineInitialPos L₀)
      ((8 * Real.pi / L₀) * Real.cos (4 * Real.pi * (x / L₀))) x := by
  unfold sineInitialPos
  have h1 : HasDerivAt (fun y ↦ 4 * Real.pi * (y / L₀)) (4 * Real.pi * (1 / L₀)) x :=
    ((hasDerivAt_id' x).div_const L₀).const_mul (4 * Real.pi)
  have h2 : HasDerivAt (fun y ↦ 2 * Real.sin (4 * Real.pi * (y / L₀)))
      (2 * (Real.cos (4 * Real.pi * (x / L₀)) * (4 * Real.pi * (1 / L₀)))) x :=
    (h1.sin).const_mul 2
  convert h2 using 1
  ring

theorem deriv_sineInitialPos (L₀ x : ℝ) :
    deriv (sineInitialPos L₀) x =
      (8 * Real.pi / L₀) * Real.cos (4 * Real.pi * (x / L₀)) :=
  (hasDerivAt_sineInitialPos L₀ x).deriv

/-- When $L(0) \ne 0$, the sine-wave initial data (`sineInitialPos (L 0)`, `sineInitialVel L`)
satisfies all four initial-boundary compatibility conditions of Eq. (7)
(`\label{eq:initial_cond_pos_velo}`, `main.tex:337`, `main.tex:350`). -/
theorem sineInitial_compatible {L : ℝ → ℝ} (hL0 : L 0 ≠ 0) :
    InitialBoundaryCompatible L (sineInitialPos (L 0)) (sineInitialVel L) := by
  rw [initialBoundaryCompatible_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [sineInitialPos_def]
  · simp [sineInitialVel_def]
  · rw [sineInitialPos_def, div_self hL0, mul_one]
    have h4pi : (4 : ℝ) * Real.pi = ((4 : ℤ) : ℝ) * Real.pi := by norm_num
    rw [h4pi, Real.sin_int_mul_pi, mul_zero]
  · rw [sineInitialVel_def, div_self hL0]
    ring

/-- The sine-wave initial velocity in Table 2 equals the time derivative of the standing wave
$2 \sin\left(4 \pi \frac{x}{L(t)}\right)$ evaluated at $t = 0$ (`main.tex:337`). -/
theorem sineInitialVel_eq_time_deriv {L : ℝ → ℝ} (hL : DifferentiableAt ℝ L 0)
    (hL0 : L 0 ≠ 0) (x : ℝ) :
    deriv (fun t ↦ 2 * Real.sin (4 * Real.pi * (x / L t))) 0 = sineInitialVel L x := by
  have hdiv : HasDerivAt (fun t ↦ x / L t) ((0 * L 0 - x * deriv L 0) / (L 0) ^ 2) 0 :=
    (hasDerivAt_const (0 : ℝ) x).div hL.hasDerivAt hL0
  have harg : HasDerivAt (fun t ↦ 4 * Real.pi * (x / L t))
      (4 * Real.pi * ((0 * L 0 - x * deriv L 0) / (L 0) ^ 2)) 0 :=
    hdiv.const_mul (4 * Real.pi)
  have hsin : HasDerivAt (fun t ↦ 2 * Real.sin (4 * Real.pi * (x / L t)))
      (2 * (Real.cos (4 * Real.pi * (x / L 0)) *
        (4 * Real.pi * ((0 * L 0 - x * deriv L 0) / (L 0) ^ 2)))) 0 :=
    (harg.sin).const_mul 2
  rw [hsin.deriv, sineInitialVel_def, deriv_sineInitialPos]
  ring

/-- The transformation-function boundary error indicator
$\varepsilon_{\text{BC}, R}(t) = |R(t + L(t)) - R(t - L(t)) - 2|$
(`\label{sec:results_boundary}`, `main.tex:398`). -/
noncomputable def errorBCR (R L : ℝ → ℝ) (t : ℝ) : ℝ :=
  |R (t + L t) - R (t - L t) - 2|

lemma errorBCR_def (R L : ℝ → ℝ) (t : ℝ) :
    errorBCR R L t = |R (t + L t) - R (t - L t) - 2| := by
  rfl

/-- The characteristic-profile boundary error indicator
$\varepsilon_{\text{BC}, w}(t) = |w(t + L(t)) - w(t - L(t))|$
(`\label{sec:results_boundary}`, `main.tex:398`). -/
noncomputable def errorBCW (w L : ℝ → ℝ) (t : ℝ) : ℝ :=
  |w (t + L t) - w (t - L t)|

lemma errorBCW_def (w L : ℝ → ℝ) (t : ℝ) :
    errorBCW w L t = |w (t + L t) - w (t - L t)| := by
  rfl

/-- The spatial root-mean-square error indicator (`\label{eq:rmse}`, `main.tex:424`):
$$\varepsilon_{\text{RMS}}(t)
  = \sqrt{\frac{1}{N_x} \sum_{i \in s} |u(x_i, t) - u_{\text{ref}}(x_i, t)|^2}.$$ -/
noncomputable def errorRMS {ι : Type*} (s : Finset ι) (xGrid : ι → ℝ)
    (u uRef : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.sqrt ((1 / (s.card : ℝ)) * ∑ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ^ 2)

lemma errorRMS_def {ι : Type*} (s : Finset ι) (xGrid : ι → ℝ)
    (u uRef : ℝ → ℝ → ℝ) (t : ℝ) :
    errorRMS s xGrid u uRef t =
      Real.sqrt ((1 / (s.card : ℝ)) * ∑ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ^ 2) := by
  rfl

/-- The boundary error $\varepsilon_{\text{BC}, R}(t)$ vanishes if and only if the conformal
boundary condition $R(t + L(t)) - R(t - L(t)) = 2$ holds at time $t$ (`main.tex:398`). -/
theorem errorBCR_eq_zero_iff (R L : ℝ → ℝ) (t : ℝ) :
    errorBCR R L t = 0 ↔ R (t + L t) - R (t - L t) = 2 := by
  rw [errorBCR_def, abs_eq_zero, sub_eq_zero]

/-- The boundary error $\varepsilon_{\text{BC}, w}(t)$ vanishes if and only if the characteristic
reflection condition $w(t + L(t)) = w(t - L(t))$ holds at time $t$ (`main.tex:398`). -/
theorem errorBCW_eq_zero_iff (w L : ℝ → ℝ) (t : ℝ) :
    errorBCW w L t = 0 ↔ w (t + L t) = w (t - L t) := by
  rw [errorBCW_def, abs_eq_zero, sub_eq_zero]

/-- If the pointwise amplitude error $|u(x_i, t) - u_{\text{ref}}(x_i, t)|$ is bounded by $M \ge 0$
at every spatial grid point $x_i$ ($i \in s$, $s$ nonempty), then the spatial RMS error
$\varepsilon_{\text{RMS}}(t)$ is also bounded by $M$ (`\label{eq:rmse}`, `main.tex:424-426`). -/
theorem errorRMS_le_of_pointwise_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    (xGrid : ι → ℝ) (u uRef : ℝ → ℝ → ℝ) (t M : ℝ) (hM : 0 ≤ M)
    (hpt : ∀ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ≤ M) :
    errorRMS s xGrid u uRef t ≤ M := by
  rw [errorRMS_def]
  have hcard_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hs.card_pos
  have hsum : ∑ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ^ 2 ≤ (s.card : ℝ) * M ^ 2 := by
    calc
      ∑ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ^ 2
          ≤ ∑ _i ∈ s, M ^ 2 := by
            refine Finset.sum_le_sum (fun i hi ↦ ?_)
            exact pow_le_pow_left₀ (abs_nonneg _) (hpt i hi) 2
      _ = (s.card : ℝ) * M ^ 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
  have havg : (1 / (s.card : ℝ)) * ∑ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ^ 2 ≤ M ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (s.card : ℝ))
    rwa [← mul_assoc, one_div_mul_cancel hcard_pos.ne', one_mul] at hmul
  calc
    Real.sqrt ((1 / (s.card : ℝ)) * ∑ i ∈ s, |u (xGrid i) t - uRef (xGrid i) t| ^ 2)
        ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt havg
    _ = M := Real.sqrt_sq hM

/-! ### 4. Section 5.1 & Appendix A: Sharp Amplitude Error Bound -/

/-- The repaired truncated eigenmode characteristic profile matching Eq. (4) (`main.tex:99`) and
$u_{\text{approx}}(x, t) = w_{\text{approx}}(t - x) - w_{\text{approx}}(t + x)$ (`main.tex:496`):
$$w_{\text{approx}}(\xi)
  = \sum_{\substack{n = -n_{\max} \\ n \ne 0}}^{n_{\max}} C_n e^{-i \pi n R(\xi)}.$$
Note: compiled `main.tex:502` prints $-C_n$; see `wApproxEigenmodePaper_counterexample` and
`README.md#formalization-notes` Section 2. -/
noncomputable def wApproxEigenmode (R : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc (-(nMax : ℤ)) (nMax : ℤ)).erase 0,
    C n * Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R ξ : ℂ))

lemma wApproxEigenmode_def (R : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) :
    wApproxEigenmode R C nMax ξ =
      ∑ n ∈ (Finset.Icc (-(nMax : ℤ)) (nMax : ℤ)).erase 0,
        C n * Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R ξ : ℂ)) := by
  rfl

/-- The difference $w_{\text{approx}}(t - x) - w_{\text{approx}}(t + x)$ reproduces the truncated
eigenmode wave solution `truncatedEigenmodeWave R C nMax x t` (`main.tex:99, 496`). -/
theorem wApproxEigenmode_sub_eq_truncatedEigenmodeWave (R : ℝ → ℝ) (C : ℤ → ℂ)
    (nMax : ℕ) (x t : ℝ) :
    wApproxEigenmode R C nMax (t - x) - wApproxEigenmode R C nMax (t + x) =
      truncatedEigenmodeWave R C nMax x t := by
  rw [wApproxEigenmode_def, wApproxEigenmode_def, truncatedEigenmodeWave_def,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun n _ ↦ ?_)
  rw [eigenmodeXT_def]
  ring

/-- The real part of `truncatedEigenmodeWave R C nMax x t` equals the characteristic wave generated
by `fun ξ ↦ (wApproxEigenmode R C nMax ξ).re`. -/
theorem truncatedEigenmodeWave_re_eq_characteristicWave (R : ℝ → ℝ) (C : ℤ → ℂ)
    (nMax : ℕ) (x t : ℝ) :
    (truncatedEigenmodeWave R C nMax x t).re =
      characteristicWave (fun ξ ↦ (wApproxEigenmode R C nMax ξ).re) x t := by
  rw [← wApproxEigenmode_sub_eq_truncatedEigenmodeWave, Complex.sub_re, characteristicWave_def]

/-- When the Fourier coefficients satisfy conjugate symmetry $C_{-n} = \overline{C_n}$, the
repaired eigenmode characteristic profile `wApproxEigenmode` is purely real. -/
theorem wApproxEigenmode_im_eq_zero {R : ℝ → ℝ} {C : ℤ → ℂ}
    (hConj : ∀ n : ℤ, C (-n) = starRingEnd ℂ (C n)) (nMax : ℕ) (ξ : ℝ) :
    (wApproxEigenmode R C nMax ξ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, wApproxEigenmode_def, map_sum]
  refine Finset.sum_equiv (Equiv.neg ℤ) ?_ ?_
  · intro n
    simp only [Finset.mem_erase, Finset.mem_Icc, Equiv.neg_apply]
    omega
  · intro n _
    simp only [Equiv.neg_apply, map_mul, ← hConj n, ← Complex.exp_conj]
    congr 2
    simp only [map_neg, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg, map_intCast]
    ring

/-- If $R(t + L(t)) - R(t - L(t)) = 2$, then `wApproxEigenmode` satisfies the moving-boundary
reflection condition $w_{\text{approx}}(t + L(t)) = w_{\text{approx}}(t - L(t))$
(`main.tex:512`). -/
theorem wApproxEigenmode_reflection_invariant {R L : ℝ → ℝ} (C : ℤ → ℂ) (nMax : ℕ) (t : ℝ)
    (hBC : R (t + L t) - R (t - L t) = 2) :
    wApproxEigenmode R C nMax (t + L t) = wApproxEigenmode R C nMax (t - L t) := by
  have hdiff := wApproxEigenmode_sub_eq_truncatedEigenmodeWave R C nMax (L t) t
  have hzero := (truncatedEigenmodeWave_boundary C nMax t hBC).2
  rw [hzero] at hdiff
  exact (sub_eq_zero.mp hdiff).symm

/-- The repaired complex initial-condition characteristic error profile $\tilde{w}(\xi)$ matching
$w_{\text{exact}}(\xi) - w_{\text{approx}}(\xi)$ (`main.tex:380, 502-510`):
$$\tilde{w}(\xi)
  = -\frac{1}{2}\left(f(\xi) + \int_0^\xi g(x)\,dx\right)
    - \sum_{\substack{n = -n_{\max} \\ n \ne 0}}^{n_{\max}} C_n e^{-i \pi n R(\xi)}.$$
Note: compiled `main.tex:380` prints $+\sum C_n e^{-i \pi n R(\xi)} - \frac{1}{2}(f(\xi) + \int g)$;
see `wApproxEigenmodePaper_counterexample`, `wTildeInitialPaper_upper_bound_counterexample`, and
`README.md#formalization-notes` Section 2. -/
noncomputable def wTildeInitial (R f g : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) : ℂ :=
  ((imcInitialW f g ξ : ℝ) : ℂ) - wApproxEigenmode R C nMax ξ

lemma wTildeInitial_def (R f g : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) :
    wTildeInitial R f g C nMax ξ =
      ((imcInitialW f g ξ : ℝ) : ℂ) - wApproxEigenmode R C nMax ξ := by
  rfl

/-- `wTildeInitial` equals the difference $w_{\text{exact}}(\xi) - w_{\text{approx}}(\xi)$ between
`imcInitialW f g ξ` and `wApproxEigenmode R C nMax ξ` (`main.tex:380`, `main.tex:502-510`). -/
theorem wTildeInitial_eq_imcInitialW_sub_wApproxEigenmode (R f g : ℝ → ℝ) (C : ℤ → ℂ)
    (nMax : ℕ) (ξ : ℝ) :
    wTildeInitial R f g C nMax ξ =
      ((imcInitialW f g ξ : ℝ) : ℂ) - wApproxEigenmode R C nMax ξ := by
  rfl

/-- Appendix A wave-error decomposition (`\label{eq:appendix}`, `main.tex:498`):
for $u_{\text{exact}}(x, t) = w_{\text{exact}}(t - x) - w_{\text{exact}}(t + x)$ and
$u_{\text{approx}}(x, t) = w_{\text{approx}}(t - x) - w_{\text{approx}}(t + x)$, their difference
$\varepsilon(x, t) = u_{\text{exact}}(x, t) - u_{\text{approx}}(x, t)$ satisfies
$$\varepsilon(x, t)
  = w_{\text{exact}}(t - x) - w_{\text{exact}}(t + x)
    - w_{\text{approx}}(t - x) + w_{\text{approx}}(t + x)
  = \tilde{w}(t - x) - \tilde{w}(t + x),$$
where $\tilde{w}(\xi) = w_{\text{exact}}(\xi) - w_{\text{approx}}(\xi)$. -/
theorem wave_error_eq_characteristicWave (wExact wApprox : ℝ → ℝ) (x t : ℝ) :
    characteristicWave wExact x t - characteristicWave wApprox x t =
      wExact (t - x) - wExact (t + x) - wApprox (t - x) + wApprox (t + x) ∧
    characteristicWave wExact x t - characteristicWave wApprox x t =
      characteristicWave (fun ξ ↦ wExact ξ - wApprox ξ) x t := by
  refine ⟨?_, ?_⟩
  · simp only [characteristicWave_def]
    ring
  · simp only [characteristicWave_def]
    ring

/-- If both $w_{\text{exact}}$ and $w_{\text{approx}}$ satisfy the moving-boundary reflection
relation $w(t + L(t)) = w(t - L(t))$, then so does their difference
$\tilde{w} = w_{\text{exact}} - w_{\text{approx}}$ (`main.tex:512`). -/
theorem wTilde_reflection_invariant {wExact wApprox L : ℝ → ℝ}
    (hExact : ∀ t : ℝ, wExact (t + L t) = wExact (t - L t))
    (hApprox : ∀ t : ℝ, wApprox (t + L t) = wApprox (t - L t)) (t : ℝ) :
    (fun ξ ↦ wExact ξ - wApprox ξ) (t + L t) =
      (fun ξ ↦ wExact ξ - wApprox ξ) (t - L t) := by
  dsimp
  rw [hExact t, hApprox t]

/-- Across consecutive reflection intervals, a reflection-invariant profile
$w(t + L(t)) = w(t - L(t))$ takes the exact same set of values on
$[\hat{t}_{i+1} - L(\hat{t}_{i+1}), \hat{t}_{i+1} + L(\hat{t}_{i+1})]$ as on
$[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$ (`main.tex:520`). -/
theorem wTilde_image_succ_reflection_interval {wTilde L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hL_cont : Continuous L) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (hSeq : IsRegionBoundarySeq L tHat)
    (hRefl : ∀ t : ℝ, wTilde (t + L t) = wTilde (t - L t)) (i : ℕ) :
    wTilde '' Icc (tHat (i + 1) - L (tHat (i + 1))) (tHat (i + 1) + L (tHat (i + 1))) =
      wTilde '' Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)) := by
  have hle : tHat i ≤ tHat (i + 1) :=
    (strictMono_tHat hSeq hLpos hSubMono).monotone (Nat.le_succ i)
  have hSubCont : Continuous (fun t ↦ t - L t) := continuous_id.sub hL_cont
  have hAddCont : Continuous (fun t ↦ t + L t) := continuous_id.add hL_cont
  have himg_sub :
      (fun t ↦ t - L t) '' Icc (tHat i) (tHat (i + 1)) =
        Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)) := by
    rw [hSubCont.continuousOn.image_Icc_of_monotoneOn hle (hSubMono.monotone.monotoneOn _),
      hSeq.2 i]
  have himg_add :
      (fun t ↦ t + L t) '' Icc (tHat i) (tHat (i + 1)) =
        Icc (tHat (i + 1) - L (tHat (i + 1))) (tHat (i + 1) + L (tHat (i + 1))) := by
    rw [hAddCont.continuousOn.image_Icc_of_monotoneOn hle (hAddMono.monotone.monotoneOn _),
      ← hSeq.2 i]
  rw [← himg_add, ← himg_sub, ← Set.image_comp, ← Set.image_comp]
  have hcomp : (wTilde ∘ fun t ↦ t + L t) = (wTilde ∘ fun t ↦ t - L t) := by
    ext t
    exact hRefl t
  rw [hcomp]

/-- By induction over the reflection times $\hat{t}_i$, a reflection-invariant profile
$\tilde{w}(t + L(t)) = \tilde{w}(t - L(t))$ takes the exact same set of values on every reflection
interval $[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$ as on the initial interval
$[-L(0), L(0)]$ (`main.tex:520`). -/
theorem wTilde_image_reflection_interval {wTilde L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hL_cont : Continuous L) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (hSeq : IsRegionBoundarySeq L tHat)
    (hRefl : ∀ t : ℝ, wTilde (t + L t) = wTilde (t - L t)) (i : ℕ) :
    wTilde '' Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)) =
      wTilde '' Icc (-L 0) (L 0) := by
  induction i with
  | zero =>
    rw [hSeq.1, zero_sub, zero_add]
  | succ i ih =>
    rw [wTilde_image_succ_reflection_interval hL_cont hLpos hSubMono hAddMono hSeq hRefl i, ih]

/-- The amplitude error bound $M = \varepsilon_{\text{IC}}$ defined as
$\sup_{\xi \in [-L_0, L_0]} \tilde{w}(\xi) - \inf_{\xi \in [-L_0, L_0]} \tilde{w}(\xi)$
(`main.tex:376`, `main.tex:510`). -/
noncomputable def amplitudeErrorBound (wTilde : ℝ → ℝ) (L₀ : ℝ) : ℝ :=
  sSup (wTilde '' Icc (-L₀) L₀) - sInf (wTilde '' Icc (-L₀) L₀)

lemma amplitudeErrorBound_def (wTilde : ℝ → ℝ) (L₀ : ℝ) :
    amplitudeErrorBound wTilde L₀ =
      sSup (wTilde '' Icc (-L₀) L₀) - sInf (wTilde '' Icc (-L₀) L₀) := by
  rfl

/-- Whenever the characteristic values $\tilde{w}(t - x)$ and $\tilde{w}(t + x)$ belong to the
image $\tilde{w}([-L_0, L_0])$, the wave error $|\tilde{w}(t - x) - \tilde{w}(t + x)|$ is bounded
above by `amplitudeErrorBound wTilde L₀` (`main.tex:510-512`). -/
theorem amplitude_error_le_bound_of_mem_image {wTilde : ℝ → ℝ} {L₀ : ℝ}
    (hw : ContinuousOn wTilde (Icc (-L₀) L₀)) {x t : ℝ}
    (hminus : wTilde (t - x) ∈ wTilde '' Icc (-L₀) L₀)
    (hplus : wTilde (t + x) ∈ wTilde '' Icc (-L₀) L₀) :
    |characteristicWave wTilde x t| ≤ amplitudeErrorBound wTilde L₀ := by
  rw [characteristicWave_def, amplitudeErrorBound_def]
  have hcomp : IsCompact (wTilde '' Icc (-L₀) L₀) := isCompact_Icc.image_of_continuousOn hw
  have hbddA : BddAbove (wTilde '' Icc (-L₀) L₀) := hcomp.bddAbove
  have hbddB : BddBelow (wTilde '' Icc (-L₀) L₀) := hcomp.bddBelow
  have h1_le : wTilde (t - x) ≤ sSup (wTilde '' Icc (-L₀) L₀) := le_csSup hbddA hminus
  have h1_ge : sInf (wTilde '' Icc (-L₀) L₀) ≤ wTilde (t - x) := csInf_le hbddB hminus
  have h2_le : wTilde (t + x) ≤ sSup (wTilde '' Icc (-L₀) L₀) := le_csSup hbddA hplus
  have h2_ge : sInf (wTilde '' Icc (-L₀) L₀) ≤ wTilde (t + x) := csInf_le hbddB hplus
  rw [abs_le]
  constructor <;> linarith

/-- Appendix A amplitude error upper bound (`main.tex:510-512`, `main.tex:520`):
if $t - x$ belongs to some reflection interval
$[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$ and $t + x$ belongs to some reflection
interval $[\hat{t}_j - L(\hat{t}_j), \hat{t}_j + L(\hat{t}_j)]$, then
$$|u_{\text{exact}}(x, t) - u_{\text{approx}}(x, t)|
  = |\tilde{w}(t - x) - \tilde{w}(t + x)| \le M = \varepsilon_{\text{IC}}.$$ -/
theorem amplitude_error_le_bound {wTilde L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hL_cont : Continuous L) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (hSeq : IsRegionBoundarySeq L tHat)
    (hRefl : ∀ t : ℝ, wTilde (t + L t) = wTilde (t - L t))
    (hw : ContinuousOn wTilde (Icc (-L 0) (L 0)))
    {x t : ℝ} {i j : ℕ}
    (hminus : t - x ∈ Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)))
    (hplus : t + x ∈ Icc (tHat j - L (tHat j)) (tHat j + L (tHat j))) :
    |characteristicWave wTilde x t| ≤ amplitudeErrorBound wTilde (L 0) := by
  have himg_i := wTilde_image_reflection_interval hL_cont hLpos hSubMono hAddMono hSeq hRefl i
  have himg_j := wTilde_image_reflection_interval hL_cont hLpos hSubMono hAddMono hSeq hRefl j
  have hm : wTilde (t - x) ∈ wTilde '' Icc (-L 0) (L 0) := by
    rw [← himg_i]
    exact Set.mem_image_of_mem wTilde hminus
  have hp : wTilde (t + x) ∈ wTilde '' Icc (-L 0) (L 0) := by
    rw [← himg_j]
    exact Set.mem_image_of_mem wTilde hplus
  exact amplitude_error_le_bound_of_mem_image hw hm hp

/-- Characteristic midpoint-and-half-distance reconstruction (`main.tex:514-518`):
for any $\xi_1, \xi_2 \in [t_0 - L(t_0), t_0 + L(t_0)]$, the point
$t' = \frac{\xi_1 + \xi_2}{2}$, $x' = \left|\frac{\xi_1 - \xi_2}{2}\right|$ satisfies
$t' \in [t_0 - L(t_0), t_0 + L(t_0)]$, $0 \le x' \le L(t')$ (holding both when $t' \ge t_0$ via
$t' + x' \le t_0 + L(t_0) \le t' + L(t')$ and when $t' < t_0$ via
$t' - L(t') < t_0 - L(t_0) \le t' - x'$), and
$|\tilde{w}(t' - x') - \tilde{w}(t' + x')| = |\tilde{w}(\xi_1) - \tilde{w}(\xi_2)|$. -/
theorem characteristic_midpoint_in_domain_and_eval (wTilde : ℝ → ℝ) {L : ℝ → ℝ}
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (t₀ : ℝ) {ξ₁ ξ₂ : ℝ}
    (hξ₁ : ξ₁ ∈ Icc (t₀ - L t₀) (t₀ + L t₀))
    (hξ₂ : ξ₂ ∈ Icc (t₀ - L t₀) (t₀ + L t₀)) :
    let t' := (ξ₁ + ξ₂) / 2
    let x' := |(ξ₁ - ξ₂) / 2|
    t' ∈ Icc (t₀ - L t₀) (t₀ + L t₀) ∧
      0 ≤ x' ∧
      x' ≤ L t' ∧
      |characteristicWave wTilde x' t'| = |wTilde ξ₁ - wTilde ξ₂| := by
  dsimp only
  have ht' : (ξ₁ + ξ₂) / 2 ∈ Icc (t₀ - L t₀) (t₀ + L t₀) := by
    refine ⟨by linarith [hξ₁.1, hξ₂.1], by linarith [hξ₁.2, hξ₂.2]⟩
  have hx'_nonneg : 0 ≤ |(ξ₁ - ξ₂) / 2| := abs_nonneg _
  have hsum_le : (ξ₁ + ξ₂) / 2 + |(ξ₁ - ξ₂) / 2| ≤ t₀ + L t₀ := by
    rcases le_total 0 ((ξ₁ - ξ₂) / 2) with hge | hle
    · rw [abs_of_nonneg hge]
      linarith [hξ₁.2]
    · rw [abs_of_nonpos hle]
      linarith [hξ₂.2]
  have hdiff_ge : t₀ - L t₀ ≤ (ξ₁ + ξ₂) / 2 - |(ξ₁ - ξ₂) / 2| := by
    rcases le_total 0 ((ξ₁ - ξ₂) / 2) with hge | hle
    · rw [abs_of_nonneg hge]
      linarith [hξ₂.1]
    · rw [abs_of_nonpos hle]
      linarith [hξ₁.1]
  have hx'_le : |(ξ₁ - ξ₂) / 2| ≤ L ((ξ₁ + ξ₂) / 2) := by
    rcases le_or_gt t₀ ((ξ₁ + ξ₂) / 2) with hge | hlt
    · have hmono : t₀ + L t₀ ≤ (ξ₁ + ξ₂) / 2 + L ((ξ₁ + ξ₂) / 2) :=
        hAddMono.monotone hge
      linarith
    · have hmono : (ξ₁ + ξ₂) / 2 - L ((ξ₁ + ξ₂) / 2) < t₀ - L t₀ :=
        hSubMono hlt
      linarith
  have heval :
      |characteristicWave wTilde |(ξ₁ - ξ₂) / 2| ((ξ₁ + ξ₂) / 2)| =
        |wTilde ξ₁ - wTilde ξ₂| := by
    rw [characteristicWave_def]
    rcases le_total 0 ((ξ₁ - ξ₂) / 2) with hge | hle
    · rw [abs_of_nonneg hge]
      have h1 : (ξ₁ + ξ₂) / 2 - (ξ₁ - ξ₂) / 2 = ξ₂ := by ring
      have h2 : (ξ₁ + ξ₂) / 2 + (ξ₁ - ξ₂) / 2 = ξ₁ := by ring
      rw [h1, h2, abs_sub_comm]
    · rw [abs_of_nonpos hle]
      have h1 : (ξ₁ + ξ₂) / 2 - -((ξ₁ - ξ₂) / 2) = ξ₁ := by ring
      have h2 : (ξ₁ + ξ₂) / 2 + -((ξ₁ - ξ₂) / 2) = ξ₂ := by ring
      rw [h1, h2]
  exact ⟨ht', hx'_nonneg, hx'_le, heval⟩

/-- Appendix A sharpness theorem on the initial characteristic domain $[-L(0), L(0)]$
(`main.tex:514-518`):
when $L(0) \ge 0$ and $\tilde{w}$ is continuous on $[-L(0), L(0)]$, there exist
$\xi_1, \xi_2 \in [-L(0), L(0)]$ attaining the maximum and minimum of $\tilde{w}$ such that at
$t' = \frac{\xi_1 + \xi_2}{2} \in [-L(0), L(0)]$ and $x' = \left|\frac{\xi_1 - \xi_2}{2}\right|$,
we have $0 \le x' \le L(t')$ and
$$|u_{\text{exact}}(x', t') - u_{\text{approx}}(x', t')|
  = |\tilde{w}(t' - x') - \tilde{w}(t' + x')| = M = \varepsilon_{\text{IC}}.$$ -/
theorem amplitude_error_bound_attained {wTilde L : ℝ → ℝ}
    (hL0 : 0 ≤ L 0) (hw : ContinuousOn wTilde (Icc (-L 0) (L 0)))
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t)) :
    ∃ ξ₁ ∈ Icc (-L 0) (L 0), ∃ ξ₂ ∈ Icc (-L 0) (L 0),
      let t' := (ξ₁ + ξ₂) / 2
      let x' := |(ξ₁ - ξ₂) / 2|
      0 ≤ x' ∧ x' ≤ L t' ∧
        |characteristicWave wTilde x' t'| = amplitudeErrorBound wTilde (L 0) := by
  have hne : (Icc (-L 0) (L 0)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hcomp : IsCompact (wTilde '' Icc (-L 0) (L 0)) := isCompact_Icc.image_of_continuousOn hw
  have himg_ne : (wTilde '' Icc (-L 0) (L 0)).Nonempty := hne.image wTilde
  obtain ⟨ξ₁, hξ₁, hmax⟩ := hcomp.sSup_mem himg_ne
  obtain ⟨ξ₂, hξ₂, hmin⟩ := hcomp.sInf_mem himg_ne
  refine ⟨ξ₁, hξ₁, ξ₂, hξ₂, ?_⟩
  have hξ₁' : ξ₁ ∈ Icc (0 - L 0) (0 + L 0) := by simpa using hξ₁
  have hξ₂' : ξ₂ ∈ Icc (0 - L 0) (0 + L 0) := by simpa using hξ₂
  obtain ⟨_, hx'_nonneg, hx'_le, heval⟩ :=
    characteristic_midpoint_in_domain_and_eval wTilde hSubMono hAddMono 0 hξ₁' hξ₂'
  refine ⟨hx'_nonneg, hx'_le, ?_⟩
  rw [heval, hmax, hmin, amplitudeErrorBound_def, abs_of_nonneg]
  have hle : sInf (wTilde '' Icc (-L 0) (L 0)) ≤ sSup (wTilde '' Icc (-L 0) (L 0)) :=
    csInf_le hcomp.bddBelow (hcomp.sSup_mem himg_ne)
  linarith

/-- Appendix A multi-reflection attainability theorem (`main.tex:520`):
in every reflection interval $[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$
($i \in \mathbb{N}$), there exist
$t' \in [\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$ and
$x' \in [0, L(t')]$ (with $t' \ge L(0) > 0$ for all $i \ge 1$) such that
$$|u_{\text{exact}}(x', t') - u_{\text{approx}}(x', t')|
  = |\tilde{w}(t' - x') - \tilde{w}(t' + x')| = M = \varepsilon_{\text{IC}}.$$ -/
theorem amplitude_error_bound_attained_in_reflection_interval {wTilde L : ℝ → ℝ} {tHat : ℕ → ℝ}
    (hL_cont : Continuous L) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (hSeq : IsRegionBoundarySeq L tHat)
    (hRefl : ∀ t : ℝ, wTilde (t + L t) = wTilde (t - L t))
    (hw : ContinuousOn wTilde (Icc (-L 0) (L 0))) (i : ℕ) :
    ∃ t' ∈ Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)),
      ∃ x' ∈ Icc 0 (L t'),
        |characteristicWave wTilde x' t'| = amplitudeErrorBound wTilde (L 0) := by
  have h0 : 0 ≤ L 0 := le_of_lt (hLpos 0)
  have hne : (Icc (-L 0) (L 0)).Nonempty := nonempty_Icc.mpr (by linarith)
  have hcomp : IsCompact (wTilde '' Icc (-L 0) (L 0)) := isCompact_Icc.image_of_continuousOn hw
  have himg_ne : (wTilde '' Icc (-L 0) (L 0)).Nonempty := hne.image wTilde
  have himg := wTilde_image_reflection_interval hL_cont hLpos hSubMono hAddMono hSeq hRefl i
  have hmax_mem : sSup (wTilde '' Icc (-L 0) (L 0)) ∈
      wTilde '' Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)) := by
    rw [himg]
    exact hcomp.sSup_mem himg_ne
  have hmin_mem : sInf (wTilde '' Icc (-L 0) (L 0)) ∈
      wTilde '' Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)) := by
    rw [himg]
    exact hcomp.sInf_mem himg_ne
  obtain ⟨ξ₁, hξ₁, hmax⟩ := hmax_mem
  obtain ⟨ξ₂, hξ₂, hmin⟩ := hmin_mem
  obtain ⟨ht', hx'_nonneg, hx'_le, heval⟩ :=
    characteristic_midpoint_in_domain_and_eval wTilde hSubMono hAddMono (tHat i) hξ₁ hξ₂
  refine ⟨(ξ₁ + ξ₂) / 2, ht', |(ξ₁ - ξ₂) / 2|, ⟨hx'_nonneg, hx'_le⟩, ?_⟩
  rw [heval, hmax, hmin, amplitudeErrorBound_def, abs_of_nonneg]
  have hle : sInf (wTilde '' Icc (-L 0) (L 0)) ≤ sSup (wTilde '' Icc (-L 0) (L 0)) :=
    csInf_le hcomp.bddBelow (hcomp.sSup_mem himg_ne)
  linarith

/-- Direct wiring of Appendix A's global error upper bound (`main.tex:510-512, 520`) to the
truncated eigenmode expansion `truncatedEigenmodeWave` using the repaired error profile
`wTildeInitial`: whenever $w_{\text{exact}}$ matches `imcInitialW f g` on $[-L(0), L(0)]$,
satisfies $w_{\text{exact}}(t + L(t)) = w_{\text{exact}}(t - L(t))$, and $R$ satisfies
`SatisfiesRCondition R L`, the real amplitude error is bounded by
`amplitudeErrorBound (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (L 0)`. -/
theorem eigenmode_amplitude_error_le_bound {wExact R L f g : ℝ → ℝ} {C : ℤ → ℂ} {nMax : ℕ}
    {tHat : ℕ → ℝ}
    (hL_cont : Continuous L) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (hSeq : IsRegionBoundarySeq L tHat)
    (hExactRefl : ∀ t : ℝ, wExact (t + L t) = wExact (t - L t))
    (hR : SatisfiesRCondition R L)
    (hInit : ∀ ξ ∈ Icc (-L 0) (L 0), wExact ξ = imcInitialW f g ξ)
    (hwCont : ContinuousOn (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (Icc (-L 0) (L 0)))
    {x t : ℝ} {i j : ℕ}
    (hminus : t - x ∈ Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)))
    (hplus : t + x ∈ Icc (tHat j - L (tHat j)) (tHat j + L (tHat j))) :
    |characteristicWave wExact x t - (truncatedEigenmodeWave R C nMax x t).re| ≤
      amplitudeErrorBound (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (L 0) := by
  set wTilde : ℝ → ℝ := fun ξ ↦ wExact ξ - (wApproxEigenmode R C nMax ξ).re
  have heq_on : Set.EqOn wTilde (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (Icc (-L 0) (L 0)) :=
    fun ξ hξ ↦ by
      simp only [wTilde, wTildeInitial_def, Complex.sub_re, Complex.ofReal_re, hInit ξ hξ]
  have hRefl : ∀ s : ℝ, wTilde (s + L s) = wTilde (s - L s) := fun s ↦ by
    dsimp only [wTilde]
    rw [hExactRefl s, wApproxEigenmode_reflection_invariant C nMax s
      ((satisfiesRCondition_iff R L).mp hR s)]
  have hbound := amplitude_error_le_bound hL_cont hLpos hSubMono hAddMono hSeq hRefl
    (hwCont.congr heq_on) hminus hplus
  rw [truncatedEigenmodeWave_re_eq_characteristicWave,
    (wave_error_eq_characteristicWave wExact _ x t).2]
  simpa only [amplitudeErrorBound_def, heq_on.image_eq] using hbound

/-- Direct wiring of Appendix A's repeated sharpness/attainability theorem (`main.tex:515-520`)
to `truncatedEigenmodeWave` using the repaired error profile `wTildeInitial`: in every reflection
interval $[\hat{t}_i - L(\hat{t}_i), \hat{t}_i + L(\hat{t}_i)]$, there exist $t'$ and
$x' \in [0, L(t')]$ attaining the exact amplitude error bound. -/
theorem eigenmode_amplitude_error_bound_attained_in_reflection_interval
    {wExact R L f g : ℝ → ℝ} {C : ℤ → ℂ} {nMax : ℕ} {tHat : ℕ → ℝ}
    (hL_cont : Continuous L) (hLpos : ∀ t : ℝ, 0 < L t)
    (hSubMono : StrictMono (fun t ↦ t - L t)) (hAddMono : StrictMono (fun t ↦ t + L t))
    (hSeq : IsRegionBoundarySeq L tHat)
    (hExactRefl : ∀ t : ℝ, wExact (t + L t) = wExact (t - L t))
    (hR : SatisfiesRCondition R L)
    (hInit : ∀ ξ ∈ Icc (-L 0) (L 0), wExact ξ = imcInitialW f g ξ)
    (hwCont : ContinuousOn (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (Icc (-L 0) (L 0)))
    (i : ℕ) :
    ∃ t' ∈ Icc (tHat i - L (tHat i)) (tHat i + L (tHat i)),
      ∃ x' ∈ Icc 0 (L t'),
        |characteristicWave wExact x' t' - (truncatedEigenmodeWave R C nMax x' t').re| =
          amplitudeErrorBound (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (L 0) := by
  set wTilde : ℝ → ℝ := fun ξ ↦ wExact ξ - (wApproxEigenmode R C nMax ξ).re
  have heq_on : Set.EqOn wTilde (fun ξ ↦ (wTildeInitial R f g C nMax ξ).re) (Icc (-L 0) (L 0)) :=
    fun ξ hξ ↦ by
      simp only [wTilde, wTildeInitial_def, Complex.sub_re, Complex.ofReal_re, hInit ξ hξ]
  have hRefl : ∀ s : ℝ, wTilde (s + L s) = wTilde (s - L s) := fun s ↦ by
    dsimp only [wTilde]
    rw [hExactRefl s, wApproxEigenmode_reflection_invariant C nMax s
      ((satisfiesRCondition_iff R L).mp hR s)]
  obtain ⟨t', ht', x', hx', hatt⟩ :=
    amplitude_error_bound_attained_in_reflection_interval hL_cont hLpos hSubMono hAddMono
      hSeq hRefl (hwCont.congr heq_on) i
  refine ⟨t', ht', x', hx', ?_⟩
  rw [truncatedEigenmodeWave_re_eq_characteristicWave,
    (wave_error_eq_characteristicWave wExact _ x' t').2]
  simpa only [amplitudeErrorBound_def, heq_on.image_eq] using hatt

/-! ### 5. Source Erratum Counterexamples for `main.tex:380, 502` (`README.md#formalization-notes`
Section 2) -/

/-- Literal printed formula in `main.tex:502` with the erroneous minus sign on $C_n$:
$w_{\text{approx}}^{\text{paper}}(\xi) = \sum_{n \ne 0} (-C_n) e^{-i \pi n R(\xi)}$. -/
noncomputable def wApproxEigenmodePaper (R : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) : ℂ :=
  ∑ n ∈ (Finset.Icc (-(nMax : ℤ)) (nMax : ℤ)).erase 0,
    -C n * Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R ξ : ℂ))

lemma wApproxEigenmodePaper_def (R : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) :
    wApproxEigenmodePaper R C nMax ξ =
      ∑ n ∈ (Finset.Icc (-(nMax : ℤ)) (nMax : ℤ)).erase 0,
        -C n * Complex.exp (-Complex.I * (n : ℂ) * (Real.pi : ℂ) * (R ξ : ℂ)) := by
  rfl

/-- Literal printed formula in `main.tex:380` with $+\sum C_n e^{-i \pi n R(\xi)}$ instead of
$-\sum C_n e^{-i \pi n R(\xi)}$:
$\tilde{w}^{\text{paper}}(\xi)
  = \sum_{n \ne 0} C_n e^{-i \pi n R(\xi)} - \frac{1}{2}\left(f(\xi) + \int_0^\xi g(x)\,dx\right)$.
-/
noncomputable def wTildeInitialPaper (R f g : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) : ℂ :=
  wApproxEigenmode R C nMax ξ + ((imcInitialW f g ξ : ℝ) : ℂ)

lemma wTildeInitialPaper_def (R f g : ℝ → ℝ) (C : ℤ → ℂ) (nMax : ℕ) (ξ : ℝ) :
    wTildeInitialPaper R f g C nMax ξ =
      wApproxEigenmode R C nMax ξ + ((imcInitialW f g ξ : ℝ) : ℂ) := by
  rfl

/-- Exact evaluation of the generalized Fourier coefficients `fourierCoeffC`
on the fundamental standing-wave mode $L(t) \equiv 1$, $R(\xi) = \xi$, $f(x) = \sin(\pi x)$,
$g(x) = 0$: $C_1 = -i/4$ and $C_{-1} = i/4$. -/
theorem fourierCoeffC_sin_mode :
    fourierCoeffC id (fun x ↦ Real.sin (Real.pi * x)) (fun _ ↦ 0) 1 1 = -Complex.I / 4 ∧
      fourierCoeffC id (fun x ↦ Real.sin (Real.pi * x)) (fun _ ↦ 0) 1 (-1) = Complex.I / 4 := by
  have hderiv_sin : ∀ x : ℝ,
      deriv (fun t ↦ Real.sin (Real.pi * t)) x = Real.pi * Real.cos (Real.pi * x) := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
      convert (hasDerivAt_id' x).const_mul Real.pi using 1; ring
    have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
        (Real.cos (Real.pi * x) * Real.pi) x := (Real.hasDerivAt_sin (Real.pi * x)).comp x hlin
    rw [hsin.deriv]; ring
  have hint_pos :
      (∫ x in (-1 : ℝ)..(1 : ℝ),
        ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) = (Real.pi : ℂ) := by
    set G : ℝ → ℂ := fun x ↦ ((Real.pi : ℂ) / 2) * (x : ℂ) +
      (1 / (4 * Complex.I)) * Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (x : ℂ))
    have hG_deriv : ∀ x ∈ Set.uIcc (-1 : ℝ) 1,
        HasDerivAt G (((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) x := by
      intro x _
      have hofReal : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 x :=
        Complex.ofRealCLM.hasDerivAt (x := x)
      have h1 : HasDerivAt (fun t : ℝ ↦ ((Real.pi : ℂ) / 2) * (t : ℂ)) ((Real.pi : ℂ) / 2) x := by
        convert hofReal.const_mul ((Real.pi : ℂ) / 2) using 1
        ring
      have hexp_arg : HasDerivAt (fun t : ℝ ↦ 2 * Complex.I * (Real.pi : ℂ) * (t : ℂ))
          (2 * Complex.I * (Real.pi : ℂ)) x := by
        convert hofReal.const_mul (2 * Complex.I * (Real.pi : ℂ)) using 1
        ring
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 / (4 * Complex.I)) *
            Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (t : ℂ)))
          (((Real.pi : ℂ) / 2) * Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (x : ℂ))) x := by
        convert (hexp_arg.cexp).const_mul (1 / (4 * Complex.I)) using 1
        field_simp [Complex.I_ne_zero]; ring
      convert h1.add h2 using 1
      rw [Complex.ofReal_mul, Complex.ofReal_cos, Complex.cos, Complex.ofReal_mul]
      have he1 : Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) =
          Complex.exp (2 * Complex.I * (Real.pi : ℂ) * (x : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have he2 : Complex.exp (-((Real.pi : ℂ) * (x : ℂ)) * Complex.I) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) = 1 := by
        rw [← Complex.exp_add]
        have : -((Real.pi : ℂ) * (x : ℂ)) * Complex.I +
            Complex.I * (Real.pi : ℂ) * (x : ℂ) = 0 := by ring
        rw [this, Complex.exp_zero]
      have hdist : (Real.pi : ℂ) *
          ((Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I) +
            Complex.exp (-((Real.pi : ℂ) * (x : ℂ)) * Complex.I)) / 2) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) =
          (Real.pi : ℂ) / 2 * (Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) +
          (Real.pi : ℂ) / 2 * (Complex.exp (-((Real.pi : ℂ) * (x : ℂ)) * Complex.I) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) := by ring
      rw [hdist, he1, he2]; ring
    have hcont : Continuous (fun x : ℝ ↦ ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG_deriv (hcont.intervalIntegrable (-1) 1)]
    simp only [G, Complex.ofReal_one, Complex.ofReal_neg]
    have hp : Complex.exp (2 * Complex.I * (Real.pi : ℂ) * 1) = 1 := by
      have : 2 * Complex.I * (Real.pi : ℂ) * 1 = 2 * (Real.pi : ℂ) * Complex.I := by ring
      rw [this, Complex.exp_two_pi_mul_I]
    have hm : Complex.exp (2 * Complex.I * (Real.pi : ℂ) * -1) = 1 := by
      have harg : 2 * Complex.I * (Real.pi : ℂ) * -1 =
          ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hp, hm]; ring
  have hint_neg :
      (∫ x in (-1 : ℝ)..(1 : ℝ),
        ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * ((-1 : ℤ) : ℂ) * (x : ℂ))) = (Real.pi : ℂ) := by
    have hcont : Continuous (fun x : ℝ ↦ ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) := by fun_prop
    have hconj_int :
        (∫ x in (-1 : ℝ)..(1 : ℝ),
          ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * ((-1 : ℤ) : ℂ) * (x : ℂ))) =
        starRingEnd ℂ (∫ x in (-1 : ℝ)..(1 : ℝ),
          ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) := by
      have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm
        (hcont.intervalIntegrable (μ := volume) (-1) 1)
      rw [show starRingEnd ℂ (∫ x in (-1 : ℝ)..(1 : ℝ),
            ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) =
          Complex.conjCLE.toContinuousLinearMap (∫ x in (-1 : ℝ)..(1 : ℝ),
            ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ))) from rfl, ← hcomm]
      refine intervalIntegral.integral_congr (fun x _ ↦ ?_)
      simp only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_mul,
        Complex.conj_ofReal, ← Complex.exp_conj, Complex.conj_I, Int.cast_neg, Int.cast_one]
      congr 2; ring
    rw [hconj_int, hint_pos, Complex.conj_ofReal]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rw [fourierCoeffC_def]
    have hfun : (fun x : ℝ ↦
        ((deriv (fun t ↦ Real.sin (Real.pi * t)) x + (0 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * ((1 : ℤ) : ℂ) * ((id x : ℝ) : ℂ))) =
        fun x : ℝ ↦ ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * (x : ℂ)) := by
      ext x; simp [hderiv_sin x]
    rw [hfun, hint_pos]; push_cast; field_simp [hpi_ne]
  · rw [fourierCoeffC_def]
    have hfun : (fun x : ℝ ↦
        ((deriv (fun t ↦ Real.sin (Real.pi * t)) x + (0 : ℝ) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * ((-1 : ℤ) : ℂ) * ((id x : ℝ) : ℂ))) =
        fun x : ℝ ↦ ((Real.pi * Real.cos (Real.pi * x) : ℝ) : ℂ) *
          Complex.exp (Complex.I * (Real.pi : ℂ) * ((-1 : ℤ) : ℂ) * (x : ℂ)) := by
      ext x; simp [hderiv_sin x]
    rw [hfun, hint_neg]; push_cast; field_simp [hpi_ne]

/-- Machine-checked counterexample to the literal sign conventions in `main.tex:380, 502`
(`README.md#formalization-notes` Section 2) under standard Lean axioms. On $L(t) \equiv 1$,
$R(\xi) = \xi$,
$f(x) = \sin(\pi x)$, $g(x) = 0$ with exact Eq. (5) coefficients $C_n$ and $n_{\max} = 1$:
1. The exact and truncated eigenmode waves coincide (`wTildeInitial id f g C 1 ξ = 0` for all
   $\xi$),
2. Yet `wApproxEigenmodePaper` (`main.tex:502`) violates
   $w_{\text{approx}}(t - x) - w_{\text{approx}}(t + x) = u_{\text{approx}}(x, t)$ at
   $(x, t) = (1/2, 0)$ ($-1 \ne 1$), and
3. `wTildeInitialPaper` (`main.tex:380`) evaluates to $-1 \ne 0$ at $\xi = 1/2$, refuting
   Appendix A sharpness (`main.tex:515`). -/
theorem wApproxEigenmodePaper_counterexample :
    let f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    let g : ℝ → ℝ := fun _ ↦ 0
    let C : ℤ → ℂ := fourierCoeffC id f g 1
    SatisfiesRCondition id (fun _ ↦ 1) ∧
    (∀ ξ : ℝ, wTildeInitial id f g C 1 ξ = 0) ∧
    wApproxEigenmodePaper id C 1 (0 - 1 / 2) - wApproxEigenmodePaper id C 1 (0 + 1 / 2) ≠
      truncatedEigenmodeWave id C 1 (1 / 2) 0 ∧
    wTildeInitialPaper id f g C 1 (1 / 2) = (-1 : ℂ) := by
  dsimp only
  set f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  set g : ℝ → ℝ := fun _ ↦ 0
  set C : ℤ → ℂ := fourierCoeffC id f g 1
  have hfin : (Finset.Icc (-(1 : ℕ) : ℤ) (1 : ℕ)).erase 0 = ({-1, 1} : Finset ℤ) := by decide
  have hwApprox_eval : ∀ ξ : ℝ,
      wApproxEigenmode id C 1 ξ = ((-(Real.sin (Real.pi * ξ) / 2) : ℝ) : ℂ) := by
    intro ξ
    rw [wApproxEigenmode_def, hfin, Finset.sum_pair (by decide : (-1 : ℤ) ≠ 1)]
    dsimp only [C, f, g]
    rw [fourierCoeffC_sin_mode.2, fourierCoeffC_sin_mode.1]
    simp only [id_eq, Int.cast_neg, Int.cast_one, Complex.ofReal_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, Complex.ofReal_sin, Complex.sin, Complex.ofReal_mul]
    have he1 : -Complex.I * (-1 : ℂ) * (Real.pi : ℂ) * (ξ : ℂ) =
        (Real.pi : ℂ) * (ξ : ℂ) * Complex.I := by ring
    have he2 : -Complex.I * (1 : ℂ) * (Real.pi : ℂ) * (ξ : ℂ) =
        -((Real.pi : ℂ) * (ξ : ℂ) * Complex.I) := by ring
    rw [he1, he2]; field_simp [Complex.I_ne_zero]; ring
  have himc_eval : ∀ ξ : ℝ, imcInitialW f g ξ = -(Real.sin (Real.pi * ξ) / 2) := fun ξ ↦ by
    rw [imcInitialW_def]; simp only [f, g, intervalIntegral.integral_zero]; ring
  have hR : SatisfiesRCondition id (fun _ ↦ 1) := by
    rw [satisfiesRCondition_iff]; intro t; simp only [id_eq]; ring
  have htilde_zero : ∀ ξ : ℝ, wTildeInitial id f g C 1 ξ = 0 := fun ξ ↦ by
    rw [wTildeInitial_def, himc_eval, hwApprox_eval, sub_self]
  have hwPaper_neg : ∀ ξ : ℝ, wApproxEigenmodePaper id C 1 ξ = -wApproxEigenmode id C 1 ξ := by
    intro ξ
    rw [wApproxEigenmodePaper_def, wApproxEigenmode_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ ↦ by ring)
  have hsin_half : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
    rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
  have hsin_neg_half : Real.sin (Real.pi * (-(1 / 2 : ℝ))) = -1 := by
    rw [show Real.pi * (-(1 / 2 : ℝ)) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
  refine ⟨hR, htilde_zero, ?_, ?_⟩
  · rw [← wApproxEigenmode_sub_eq_truncatedEigenmodeWave, hwPaper_neg, hwPaper_neg,
      hwApprox_eval, hwApprox_eval, zero_sub, zero_add, hsin_neg_half, hsin_half]
    norm_num
  · rw [wTildeInitialPaper_def, hwApprox_eval, himc_eval, hsin_half]
    norm_num

/-- Machine-checked counterexample refuting the Appendix A upper bound (`main.tex:512`) under the
literal `main.tex:380` formula `wTildeInitialPaper` (`README.md#formalization-notes` Section 2).
With
$L(t) \equiv 1$, $R(\xi) = \xi$, $f(x) = \sin(\pi x)$, $g(x) = 0$, and $C'_n = -C_n$:
`wTildeInitialPaper id f g C' 1 ξ = 0` identically (giving literal bound $0$), yet at
$(x, t) = (1/2, 0)$ the true error is $|u_{\text{exact}}(1/2, 0) - u_{\text{approx}}(1/2, 0)| = 2$.
-/
theorem wTildeInitialPaper_upper_bound_counterexample :
    let f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
    let g : ℝ → ℝ := fun _ ↦ 0
    let C' : ℤ → ℂ := fun n ↦ -fourierCoeffC id f g 1 n
    (∀ ξ : ℝ, wTildeInitialPaper id f g C' 1 ξ = 0) ∧
    amplitudeErrorBound (fun ξ ↦ (wTildeInitialPaper id f g C' 1 ξ).re) 1 = 0 ∧
    |characteristicWave (imcInitialW f g) (1 / 2) 0 -
      (truncatedEigenmodeWave id C' 1 (1 / 2) 0).re| = 2 := by
  dsimp only
  set f : ℝ → ℝ := fun x ↦ Real.sin (Real.pi * x)
  set g : ℝ → ℝ := fun _ ↦ 0
  set C : ℤ → ℂ := fourierCoeffC id f g 1
  set C' : ℤ → ℂ := fun n ↦ -C n
  have hw_neg : ∀ ξ : ℝ, wApproxEigenmode id C' 1 ξ = -wApproxEigenmode id C 1 ξ := fun ξ ↦ by
    rw [wApproxEigenmode_def, wApproxEigenmode_def, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun n _ ↦ by simp only [C']; ring)
  have hpaper_zero : ∀ ξ : ℝ, wTildeInitialPaper id f g C' 1 ξ = 0 := fun ξ ↦ by
    have h0 := wApproxEigenmodePaper_counterexample.2.1 ξ
    rw [wTildeInitial_def] at h0
    rw [wTildeInitialPaper_def, hw_neg]; linear_combination h0
  have hbound_zero :
      amplitudeErrorBound (fun ξ ↦ (wTildeInitialPaper id f g C' 1 ξ).re) 1 = 0 := by
    rw [amplitudeErrorBound_def]
    have himg : (fun ξ ↦ (wTildeInitialPaper id f g C' 1 ξ).re) '' Icc (-(1 : ℝ)) 1 = {0} := by
      ext y; simp only [Set.mem_image, Set.mem_Icc, Set.mem_singleton_iff]
      exact ⟨fun ⟨ξ, _, hy⟩ ↦ by rw [← hy, hpaper_zero ξ, Complex.zero_re],
        fun hy ↦ ⟨0, ⟨by norm_num, by norm_num⟩, by rw [hy, hpaper_zero 0, Complex.zero_re]⟩⟩
    rw [himg, csSup_singleton, csInf_singleton, sub_self]
  have herr_two :
      |characteristicWave (imcInitialW f g) (1 / 2) 0 -
        (truncatedEigenmodeWave id C' 1 (1 / 2) 0).re| = 2 := by
    have heq : ∀ ξ : ℝ, (wApproxEigenmode id C' 1 ξ).re = -imcInitialW f g ξ := fun ξ ↦ by
      have hre := congrArg Complex.re (hpaper_zero ξ)
      simp only [wTildeInitialPaper_def, Complex.add_re, Complex.ofReal_re, Complex.zero_re] at hre
      linarith
    have himc_eval : ∀ ξ : ℝ, imcInitialW f g ξ = -(Real.sin (Real.pi * ξ) / 2) := fun ξ ↦ by
      rw [imcInitialW_def]; simp only [f, g, intervalIntegral.integral_zero]; ring
    have hsin_half : Real.sin (Real.pi * (1 / 2 : ℝ)) = 1 := by
      rw [show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hsin_neg_half : Real.sin (Real.pi * (-(1 / 2 : ℝ))) = -1 := by
      rw [show Real.pi * (-(1 / 2 : ℝ)) = -(Real.pi / 2) by ring, Real.sin_neg, Real.sin_pi_div_two]
    rw [truncatedEigenmodeWave_re_eq_characteristicWave, characteristicWave_def,
      characteristicWave_def, heq, heq, zero_sub, zero_add, himc_eval, himc_eval,
      hsin_neg_half, hsin_half]
    norm_num
  exact ⟨hpaper_zero, hbound_zero, herr_two⟩

end Papers.arxiv_2408_16483

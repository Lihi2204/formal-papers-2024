module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Balázs Hetényi, "Scaling of the bulk
   polarization in extended and localized phases of a quasiperiodic model", arXiv:2408.16876
   (v1), https://arxiv.org/abs/2408.16876v1, DOI: https://doi.org/10.1103/PhysRevB.110.125124.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import PaperLib.Probability.Moments.Cumulant

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Cumulants, Kurtosis, Binder Cumulant, and Periodic Characteristic Functions

Formalization of Sections II.B and II.C of Balázs Hetényi, *Scaling of the bulk polarization in
extended and localized phases of a quasiperiodic model* (`arXiv:2408.16876v1`).

## Main declarations

- `charFunOfDensity`: characteristic function $f(k) = \int_{-\infty}^{\infty} e^{i k x} P_0(x)\,dx$
  of a probability density $P_0 : \mathbb{R} \to \mathbb{R}$, bridged to `MeasureTheory.charFun`.
- `momentFromCharFun`, `cumulantFromCharFun`: $n$-th moment $M_n = i^{-n} f^{(n)}(0)$ and $n$-th
  cumulant $C_n = i^{-n} (\log f)^{(n)}(0)$ extracted from a characteristic function.
- `cumulantOne`, `cumulantTwo`, `cumulantThree`, `cumulantFour`: exact algebraic moment-cumulant
  relations and centered specializations ($M_1 = 0$), bridged to `ProbabilityTheory.cumulant`.
- `excessKurtosis`, `binderCumulant`: excess kurtosis $K_E = C_4 / C_2^2$ and fourth-order Binder
  cumulant $U_4 = 1 - M_4 / (3 M_2^2) = -\frac{1}{3} K_E$, plus Gaussian vanishing.
- `periodizedDensity`, `discreteCharFun`: periodic sum $P(x) = \sum_{w \in \mathbb{Z}} P_0(x + wL)$
  and discrete characteristic function $Z_q = \int P_0(x) e^{i (2\pi / L) q x}\,dx$, with $Z_0 = 1$,
  $Z_{-q} = \overline{Z_q}$, $\|Z_q\| \le 1$, and the Resta–Sorella variance identity.

## Source correspondence

- `artcl1_rxv.tex` Section II.B (`Cumulants in statistics`, Eqs. 5–10): `charFunOfDensity`,
  `momentFromCharFun`, `cumulantFromCharFun`,
  `cumulantThree_def`, `cumulantFour_def`, `excessKurtosis`, `binderCumulant`.
- `artcl1_rxv.tex` Section II.C (`The case of periodic probability distribution functions`,
  Eqs. 11–14): `periodizedDensity`,
  `discreteCharFun`, `restaSorellaVarianceOrder2_eq`.

## Formalization Notes

- In `artcl1_rxv.tex` Eq. (`\label{eqn:C_M}`, line 105), the third cumulant is printed as
  $C_3 = M_3 - 3 M_2 M_1^2 + 2 M_1^3$; the linear factor of $M_1$ is squared by a typographical
  error. The exact relation $C_3 = M_3 - 3 M_2 M_1 + 2 M_1^3$ is proved in `cumulantThree_def` and
  `ProbabilityTheory.cumulant_three_eq_moment`.
-/

public section

namespace Papers.arxiv_2408_16876

open Complex MeasureTheory ProbabilityTheory
open scoped Real Topology NNReal

/-! ### Characteristic Functions, Moments, and Cumulants (Section II.B) -/

/-- Characteristic function $f(k) = \int_{-\infty}^{\infty} e^{i k x} P_0(x)\,dx$ associated with a
real probability density $P_0 : \mathbb{R} \to \mathbb{R}$ (Eq. 5 of `arXiv:2408.16876v1`). -/
noncomputable def charFunOfDensity (P₀ : ℝ → ℝ) (k : ℝ) : ℂ :=
  ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (P₀ x : ℂ)

lemma charFunOfDensity_def (P₀ : ℝ → ℝ) (k : ℝ) :
    charFunOfDensity P₀ k =
      ∫ x : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) * (P₀ x : ℂ) := by
  unfold charFunOfDensity; rfl

/-- For a measurable nonnegative density $P_0$, `charFunOfDensity P₀ k` agrees with
`MeasureTheory.charFun` of the weighted Lebesgue measure `volume.withDensity`. -/
theorem charFunOfDensity_eq_charFun {P₀ : ℝ → ℝ} (hmeas : Measurable P₀)
    (hnonneg : ∀ x, 0 ≤ P₀ x) (k : ℝ) :
    charFunOfDensity P₀ k =
      MeasureTheory.charFun (volume.withDensity fun x ↦ ENNReal.ofReal (P₀ x)) k := by
  rw [charFunOfDensity_def, MeasureTheory.charFun_apply_real,
    integral_withDensity_eq_integral_toReal_smul hmeas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hnonneg x), Complex.real_smul, mul_comm (P₀ x : ℂ)]
  congr 2
  ring

/-- $n$-th moment $M_n = i^{-n} f^{(n)}(0)$ extracted from a characteristic function $f : \mathbb{R}
\to \mathbb{C}$ (Eq. 6 of `arXiv:2408.16876v1`). -/
noncomputable def momentFromCharFun (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  (Complex.I ^ n)⁻¹ * iteratedDeriv n f 0

lemma momentFromCharFun_def (f : ℝ → ℂ) (n : ℕ) :
    momentFromCharFun f n = (Complex.I ^ n)⁻¹ * iteratedDeriv n f 0 := by
  unfold momentFromCharFun; rfl

/-- $n$-th cumulant $C_n = i^{-n} (\log f)^{(n)}(0)$ extracted from the principal logarithm of
a characteristic function $f : \mathbb{R} \to \mathbb{C}$ (Eq. 6 of `arXiv:2408.16876v1`). -/
noncomputable def cumulantFromCharFun (f : ℝ → ℂ) (n : ℕ) : ℂ :=
  (Complex.I ^ n)⁻¹ * iteratedDeriv n (fun k ↦ Complex.log (f k)) 0

lemma cumulantFromCharFun_def (f : ℝ → ℂ) (n : ℕ) :
    cumulantFromCharFun f n =
      (Complex.I ^ n)⁻¹ * iteratedDeriv n (fun k ↦ Complex.log (f k)) 0 := by
  unfold cumulantFromCharFun; rfl

/-- Algebraic first cumulant in terms of raw moments: $C_1 = M_1$. -/
def cumulantOne {R : Type*} (M₁ : R) : R := M₁

lemma cumulantOne_def {R : Type*} (M₁ : R) : cumulantOne M₁ = M₁ := by
  unfold cumulantOne; rfl

/-- Algebraic second cumulant in terms of raw moments: $C_2 = M_2 - M_1^2$. -/
def cumulantTwo {R : Type*} [Ring R] (M₁ M₂ : R) : R := M₂ - M₁ ^ 2

lemma cumulantTwo_def {R : Type*} [Ring R] (M₁ M₂ : R) :
    cumulantTwo M₁ M₂ = M₂ - M₁ ^ 2 := by
  unfold cumulantTwo; rfl

/-- Algebraic third cumulant in terms of raw moments: $C_3 = M_3 - 3 M_2 M_1 + 2 M_1^3$
(correcting the typographical exponent $M_1^2$ in Eq. of
`arXiv:2408.16876v1`). -/
def cumulantThree {R : Type*} [Ring R] (M₁ M₂ M₃ : R) : R :=
  M₃ - 3 * M₂ * M₁ + 2 * M₁ ^ 3

lemma cumulantThree_def {R : Type*} [Ring R] (M₁ M₂ M₃ : R) :
    cumulantThree M₁ M₂ M₃ = M₃ - 3 * M₂ * M₁ + 2 * M₁ ^ 3 := by
  unfold cumulantThree; rfl

/-- Algebraic fourth cumulant in terms of raw moments:
$C_4 = M_4 - 4 M_3 M_1 - 3 M_2^2 + 12 M_2 M_1^2 - 6 M_1^4$. -/
def cumulantFour {R : Type*} [Ring R] (M₁ M₂ M₃ M₄ : R) : R :=
  M₄ - 4 * M₃ * M₁ - 3 * M₂ ^ 2 + 12 * M₂ * M₁ ^ 2 - 6 * M₁ ^ 4

lemma cumulantFour_def {R : Type*} [Ring R] (M₁ M₂ M₃ M₄ : R) :
    cumulantFour M₁ M₂ M₃ M₄ = M₄ - 4 * M₃ * M₁ - 3 * M₂ ^ 2 + 12 * M₂ * M₁ ^ 2 - 6 * M₁ ^ 4 := by
  unfold cumulantFour; rfl

/-- Centered specialization of the first four cumulants when the mean vanishes ($M_1 = 0$; Eq. 8 of
`arXiv:2408.16876v1`). -/
theorem cumulant_centered_eq {R : Type*} [Ring R] (M₂ M₃ M₄ : R) :
    cumulantOne (0 : R) = 0 ∧
      cumulantTwo (0 : R) M₂ = M₂ ∧
      cumulantThree (0 : R) M₂ M₃ = M₃ ∧
      cumulantFour (0 : R) M₂ M₃ M₄ = M₄ - 3 * M₂ ^ 2 := by
  simp [cumulantOne_def, cumulantTwo_def, cumulantThree_def, cumulantFour_def]

private lemma iteratedDeriv_one_eq {f : ℝ → ℂ} :
    iteratedDeriv 1 f = deriv f := by
  ext x; simp [iteratedDeriv_one]

private lemma iteratedDeriv_two_eq {f : ℝ → ℂ} :
    iteratedDeriv 2 f = deriv (deriv f) := by
  ext x; simp [iteratedDeriv_succ]

private lemma iteratedDeriv_three_eq {f : ℝ → ℂ} :
    iteratedDeriv 3 f = deriv (deriv (deriv f)) := by
  ext x; simp [iteratedDeriv_succ]

private lemma iteratedDeriv_four_eq {f : ℝ → ℂ} :
    iteratedDeriv 4 f = deriv (deriv (deriv (deriv f))) := by
  ext x; simp [iteratedDeriv_succ]

private lemma hasDerivAt_log_comp {f : ℝ → ℂ} {k : ℝ}
    (hf : HasDerivAt f (deriv f k) k) (hslit : f k ∈ Complex.slitPlane) :
    HasDerivAt (fun t ↦ Complex.log (f t)) (deriv f k / f k) k := by
  have hlog : HasDerivAt Complex.log (f k)⁻¹ (f k) := Complex.hasDerivAt_log hslit
  have hcomp : HasDerivAt (fun t ↦ Complex.log (f t)) ((f k)⁻¹ * deriv f k) k := hlog.comp k hf
  convert hcomp using 1
  ring

private lemma hasDerivAt_div_pow {g f : ℝ → ℂ} {g' f' : ℂ} {k : ℝ} {m : ℕ}
    (hg : HasDerivAt g g' k) (hf : HasDerivAt f f' k) (hfk : f k ≠ 0) :
    HasDerivAt (fun t ↦ g t / (f t) ^ (m + 1))
      ((g' * f k - ((m + 1 : ℕ) : ℂ) * g k * f') / (f k) ^ (m + 2)) k := by
  have hfp : HasDerivAt (fun t ↦ (f t) ^ (m + 1)) (((m + 1 : ℕ) : ℂ) * (f k) ^ m * f') k :=
    hf.pow (m + 1)
  have hq := hg.div hfp (pow_ne_zero (m + 1) hfk)
  convert hq using 1
  field_simp [hfk]
  ring

private lemma log_deriv_formulas {f : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hf0 : f 0 = 1) :
    deriv (fun k ↦ Complex.log (f k)) 0 = deriv f 0 ∧
      deriv (deriv (fun k ↦ Complex.log (f k))) 0 =
        iteratedDeriv 2 f 0 - (deriv f 0) ^ 2 ∧
      deriv (deriv (deriv (fun k ↦ Complex.log (f k)))) 0 =
        iteratedDeriv 3 f 0 - 3 * iteratedDeriv 2 f 0 * deriv f 0 + 2 * (deriv f 0) ^ 3 ∧
      deriv (deriv (deriv (deriv (fun k ↦ Complex.log (f k))))) 0 =
        iteratedDeriv 4 f 0 - 4 * iteratedDeriv 3 f 0 * deriv f 0 -
          3 * (iteratedDeriv 2 f 0) ^ 2 + 12 * iteratedDeriv 2 f 0 * (deriv f 0) ^ 2 -
          6 * (deriv f 0) ^ 4 := by
  have hd0 : ∀ k, DifferentiableAt ℝ f k := fun k ↦ hf.differentiable (by decide) k
  have hf1 : ContDiff ℝ 3 (deriv f) := ContDiff.deriv' hf
  have hd1 : ∀ k, DifferentiableAt ℝ (deriv f) k := fun k ↦ hf1.differentiable (by decide) k
  have hf2 : ContDiff ℝ 2 (deriv (deriv f)) := ContDiff.deriv' hf1
  have hd2 : ∀ k, DifferentiableAt ℝ (deriv (deriv f)) k := fun k ↦ hf2.differentiable (by decide) k
  have hf3 : ContDiff ℝ 1 (deriv (deriv (deriv f))) := ContDiff.deriv' hf2
  have hd3 : ∀ k, DifferentiableAt ℝ (deriv (deriv (deriv f))) k := fun k ↦
    hf3.differentiable (by decide) k
  have hslit0 : f 0 ∈ Complex.slitPlane := by rw [hf0]; exact Complex.one_mem_slitPlane
  have hslit_nhds : ∀ᶠ k in 𝓝 (0 : ℝ), f k ∈ Complex.slitPlane :=
    hf.continuous.continuousAt.eventually_mem (Complex.isOpen_slitPlane.mem_nhds hslit0)
  have hL1_ev : ∀ᶠ k in 𝓝 (0 : ℝ),
      deriv (fun t ↦ Complex.log (f t)) k = deriv f k / (f k) ^ 1 := by
    filter_upwards [hslit_nhds] with k hk
    simpa using (hasDerivAt_log_comp (hd0 k).hasDerivAt hk).deriv
  have hL2_ev : ∀ᶠ k in 𝓝 (0 : ℝ),
      deriv (deriv (fun t ↦ Complex.log (f t))) k =
        (deriv (deriv f) k * f k - (deriv f k) ^ 2) / (f k) ^ 2 := by
    filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hL1_ev, hslit_nhds] with k hk_eq hk_slit
    have hfk : f k ≠ 0 := Complex.slitPlane_ne_zero hk_slit
    rw [Filter.EventuallyEq.deriv_eq hk_eq,
      (hasDerivAt_div_pow (m := 0) (hd1 k).hasDerivAt (hd0 k).hasDerivAt hfk).deriv]
    ring
  have hnum2_at : ∀ k,
      HasDerivAt (fun t ↦ deriv (deriv f) t * f t - (deriv f t) ^ 2)
        (deriv (deriv (deriv f)) k * f k - deriv (deriv f) k * deriv f k) k := by
    intro k
    have h1 := (hd2 k).hasDerivAt.mul (hd0 k).hasDerivAt
    have h2 : HasDerivAt (fun t ↦ (deriv f t) ^ 2) (2 * deriv f k * deriv (deriv f) k) k := by
      convert (hd1 k).hasDerivAt.pow 2 using 1
      ring
    convert h1.sub h2 using 1
    ring
  have hL3_ev : ∀ᶠ k in 𝓝 (0 : ℝ),
      deriv (deriv (deriv (fun t ↦ Complex.log (f t)))) k =
        (deriv (deriv (deriv f)) k * (f k) ^ 2 -
          3 * deriv (deriv f) k * deriv f k * f k + 2 * (deriv f k) ^ 3) / (f k) ^ 3 := by
    filter_upwards [Filter.EventuallyEq.eventuallyEq_nhds hL2_ev, hslit_nhds] with k hk_eq hk_slit
    have hfk : f k ≠ 0 := Complex.slitPlane_ne_zero hk_slit
    rw [Filter.EventuallyEq.deriv_eq hk_eq,
      (hasDerivAt_div_pow (m := 1) (hnum2_at k) (hd0 k).hasDerivAt hfk).deriv]
    ring
  have hnum3_at : ∀ k,
      HasDerivAt (fun t ↦ deriv (deriv (deriv f)) t * (f t) ^ 2 -
          3 * deriv (deriv f) t * deriv f t * f t + 2 * (deriv f t) ^ 3)
        (deriv (deriv (deriv (deriv f))) k * (f k) ^ 2 -
          deriv (deriv (deriv f)) k * deriv f k * f k -
          3 * (deriv (deriv f) k) ^ 2 * f k +
          3 * deriv (deriv f) k * (deriv f k) ^ 2) k := by
    intro k
    have hfp2 : HasDerivAt (fun t ↦ (f t) ^ 2) (2 * f k * deriv f k) k := by
      convert (hd0 k).hasDerivAt.pow 2 using 1
      ring
    have h1 := (hd3 k).hasDerivAt.mul hfp2
    have h2a := (hd2 k).hasDerivAt.const_mul (3 : ℂ)
    have h2b := h2a.mul (hd1 k).hasDerivAt
    have h2 := h2b.mul (hd0 k).hasDerivAt
    have h3p : HasDerivAt (fun t ↦ (deriv f t) ^ 3)
        (3 * (deriv f k) ^ 2 * deriv (deriv f) k) k := by
      convert (hd1 k).hasDerivAt.pow 3 using 1
    have h3 := h3p.const_mul (2 : ℂ)
    convert (h1.sub h2).add h3 using 1
    dsimp only [Pi.mul_apply]
    ring
  have hL4_at :
      deriv (deriv (deriv (deriv (fun t ↦ Complex.log (f t))))) 0 =
        ((deriv (deriv (deriv (deriv f))) 0 * (f 0) ^ 2 -
          deriv (deriv (deriv f)) 0 * deriv f 0 * f 0 -
          3 * (deriv (deriv f) 0) ^ 2 * f 0 +
          3 * deriv (deriv f) 0 * (deriv f 0) ^ 2) * f 0 -
          ((3 : ℕ) : ℂ) * (deriv (deriv (deriv f)) 0 * (f 0) ^ 2 -
            3 * deriv (deriv f) 0 * deriv f 0 * f 0 + 2 * (deriv f 0) ^ 3) * deriv f 0) /
          (f 0) ^ 4 := by
    have hfk : f 0 ≠ 0 := by rw [hf0]; exact one_ne_zero
    rw [Filter.EventuallyEq.deriv_eq hL3_ev,
      (hasDerivAt_div_pow (m := 2) (hnum3_at 0) (hd0 0).hasDerivAt hfk).deriv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hL1_ev.self_of_nhds, hf0]; simp
  · rw [hL2_ev.self_of_nhds, hf0, iteratedDeriv_two_eq]; simp
  · rw [hL3_ev.self_of_nhds, hf0, iteratedDeriv_three_eq, iteratedDeriv_two_eq]; simp
  · rw [hL4_at, hf0, iteratedDeriv_four_eq, iteratedDeriv_three_eq, iteratedDeriv_two_eq]
    norm_num
    ring

/-- Analytic moment-cumulant relations (Eqs. 6–7 of `arXiv:2408.16876v1`): for a $C^4$
characteristic function $f : \mathbb{R} \to \mathbb{C}$ with $f(0) = 1$, the first four cumulants
extracted from $\log f$ equal `cumulantOne`–`cumulantFour` applied to the raw moments. -/
theorem cumulantFromCharFun_eq_polynomials {f : ℝ → ℂ} (hf : ContDiff ℝ 4 f) (hf0 : f 0 = 1) :
    cumulantFromCharFun f 1 = cumulantOne (momentFromCharFun f 1) ∧
      cumulantFromCharFun f 2 =
        cumulantTwo (momentFromCharFun f 1) (momentFromCharFun f 2) ∧
      cumulantFromCharFun f 3 =
        cumulantThree (momentFromCharFun f 1) (momentFromCharFun f 2) (momentFromCharFun f 3) ∧
      cumulantFromCharFun f 4 =
        cumulantFour (momentFromCharFun f 1) (momentFromCharFun f 2)
          (momentFromCharFun f 3) (momentFromCharFun f 4) := by
  obtain ⟨h1, h2, h3, h4⟩ := log_deriv_formulas hf hf0
  have hd1 : iteratedDeriv 1 f 0 = deriv f 0 := congrFun iteratedDeriv_one_eq 0
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [cumulantFromCharFun_def, cumulantOne_def, momentFromCharFun_def, h1]
  · simp only [cumulantFromCharFun_def, cumulantTwo_def, momentFromCharFun_def,
      iteratedDeriv_two_eq, hd1, h2]
    field_simp [hI]
  · simp only [cumulantFromCharFun_def, cumulantThree_def, momentFromCharFun_def,
      iteratedDeriv_three_eq, hd1, h3]
    field_simp [hI]
  · simp only [cumulantFromCharFun_def, cumulantFour_def, momentFromCharFun_def,
      iteratedDeriv_four_eq, hd1, h4]
    field_simp [hI]

/-- Connection to `ProbabilityTheory.cumulant` (`PaperLib.Probability.Moments.Cumulant`): for a
real random variable $X$ whose moment generating function is finite on a neighborhood of $0$, the
probabilistic cumulants $C_1, C_2, C_3, C_4$ satisfy the exact moment-cumulant identities and are
invariant under constant shifts $X \mapsto X + c$ for orders $2, 3, 4$ (cf. footnote 42 of
`arXiv:2408.16876v1`). -/
theorem probability_cumulant_relations {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (hX : 0 ∈ interior (integrableExpSet X μ)) (c : ℝ) :
    ProbabilityTheory.cumulant X 1 μ = cumulantOne (moment X 1 μ) ∧
      ProbabilityTheory.cumulant X 2 μ = cumulantTwo (moment X 1 μ) (moment X 2 μ) ∧
      ProbabilityTheory.cumulant X 3 μ =
        cumulantThree (moment X 1 μ) (moment X 2 μ) (moment X 3 μ) ∧
      ProbabilityTheory.cumulant (fun ω ↦ X ω + c) 2 μ = ProbabilityTheory.cumulant X 2 μ ∧
      ProbabilityTheory.cumulant (fun ω ↦ X ω + c) 3 μ = ProbabilityTheory.cumulant X 3 μ ∧
      ProbabilityTheory.cumulant (fun ω ↦ X ω + c) 4 μ = ProbabilityTheory.cumulant X 4 μ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ProbabilityTheory.cumulant_one_eq_moment hX, cumulantOne_def]
  · rw [ProbabilityTheory.cumulant_two_eq_moment hX, cumulantTwo_def]
  · rw [ProbabilityTheory.cumulant_three_eq_moment hX, cumulantThree_def]
  · exact ProbabilityTheory.cumulant_add_const_of_two_le hX c (by decide)
  · exact ProbabilityTheory.cumulant_add_const_of_two_le hX c (by decide)
  · exact ProbabilityTheory.cumulant_add_const_of_two_le hX c (by decide)

/-! ### Excess Kurtosis and Fourth-Order Binder Cumulant (Section II.B, Eqs. 9–10) -/

/-- Excess kurtosis $K_E = C_4 / C_2^2$ (Eq. 9 of `arXiv:2408.16876v1`). -/
def excessKurtosis {K : Type*} [Field K] (C₂ C₄ : K) : K :=
  C₄ / C₂ ^ 2

lemma excessKurtosis_def {K : Type*} [Field K] (C₂ C₄ : K) :
    excessKurtosis C₂ C₄ = C₄ / C₂ ^ 2 := by
  unfold excessKurtosis; rfl

/-- Fourth-order Binder cumulant $U_4 = 1 - \frac{M_4}{3 M_2^2}$ (Eq. 10 of
`arXiv:2408.16876v1`). -/
def binderCumulant {K : Type*} [Field K] (M₂ M₄ : K) : K :=
  1 - M₄ / (3 * M₂ ^ 2)

lemma binderCumulant_def {K : Type*} [Field K] (M₂ M₄ : K) :
    binderCumulant M₂ M₄ = 1 - M₄ / (3 * M₂ ^ 2) := by
  unfold binderCumulant; rfl

/-- Equivalence $U_4 = -\frac{1}{3} K_E$ between the fourth-order Binder cumulant and excess
kurtosis for centered distributions ($M_1 = 0$, $C_2 = M_2 \neq 0$, $C_4 = M_4 - 3 M_2^2$; Eq. 10 of
`arXiv:2408.16876v1`). -/
theorem binderCumulant_eq_neg_third_excessKurtosis {K : Type*} [Field K] [CharZero K]
    {M₂ M₄ : K} (hM₂ : M₂ ≠ 0) :
    binderCumulant M₂ M₄ = -(1 / 3 : K) * excessKurtosis (cumulantTwo 0 M₂)
      (cumulantFour 0 M₂ 0 M₄) := by
  have h3 : (3 : K) ≠ 0 := by norm_num
  simp only [binderCumulant_def, excessKurtosis_def, cumulantTwo_def, cumulantFour_def]
  field_simp [h3, hM₂]
  ring

/-- For a centered Gaussian distribution (`gaussianReal 0 v`), the fourth cumulant, excess kurtosis,
and fourth-order Binder cumulant all vanish (Section II, line 44 of `arXiv:2408.16876v1`). -/
theorem gaussian_excessKurtosis_and_binderCumulant_eq_zero (v : ℝ≥0) :
    excessKurtosis (ProbabilityTheory.cumulant id 2 (gaussianReal 0 v))
        (ProbabilityTheory.cumulant id 4 (gaussianReal 0 v)) = 0 ∧
      (-(1 / 3 : ℝ) * excessKurtosis (ProbabilityTheory.cumulant id 2 (gaussianReal 0 v))
        (ProbabilityTheory.cumulant id 4 (gaussianReal 0 v))) = 0 := by
  have h4 : ProbabilityTheory.cumulant id 4 (gaussianReal 0 v) = 0 :=
    ProbabilityTheory.cumulant_id_gaussianReal_of_three_le 0 v (by decide)
  simp [excessKurtosis_def, h4]

/-! ### Periodic Distributions and Discrete Characteristic Functions (Section II.C) -/

/-- Periodized probability distribution $P(x) = \sum'_{w \in \mathbb{Z}} P_0(x + w L)$ with
period $L$ (Eq. 11 of `arXiv:2408.16876v1`). -/
noncomputable def periodizedDensity (P₀ : ℝ → ℝ) (L x : ℝ) : ℝ :=
  ∑' w : ℤ, P₀ (x + (w : ℝ) * L)

lemma periodizedDensity_def (P₀ : ℝ → ℝ) (L x : ℝ) :
    periodizedDensity P₀ L x = ∑' w : ℤ, P₀ (x + (w : ℝ) * L) := by
  unfold periodizedDensity; rfl

/-- Periodicity $P(x + L) = P(x)$ of the periodized distribution `periodizedDensity`. -/
theorem periodizedDensity_add_period (P₀ : ℝ → ℝ) (L x : ℝ) :
    periodizedDensity P₀ L (x + L) = periodizedDensity P₀ L x := by
  calc periodizedDensity P₀ L (x + L)
      = ∑' w : ℤ, P₀ (x + ((w + 1 : ℤ) : ℝ) * L) := by
          rw [periodizedDensity_def]
          refine tsum_congr fun w ↦ ?_
          simp only [Int.cast_add, Int.cast_one]
          ring_nf
    _ = ∑' w : ℤ, P₀ (x + (w : ℝ) * L) :=
          (Equiv.addRight (1 : ℤ)).tsum_eq (fun w ↦ P₀ (x + (w : ℝ) * L))
    _ = periodizedDensity P₀ L x := (periodizedDensity_def P₀ L x).symm

/-- Discrete wavevector grid $k_q = \frac{2\pi}{L} q$ (Eq. 12 of `arXiv:2408.16876v1`). -/
noncomputable def discreteWavevector (L : ℝ) (q : ℤ) : ℝ :=
  2 * Real.pi / L * (q : ℝ)

lemma discreteWavevector_def (L : ℝ) (q : ℤ) :
    discreteWavevector L q = 2 * Real.pi / L * (q : ℝ) := by
  unfold discreteWavevector; rfl

/-- Discrete characteristic function $Z_q = \int_{-\infty}^{\infty} P_0(x)
\exp(i \frac{2\pi}{L} q x)\,dx$ evaluated at $k_q = \frac{2\pi}{L} q$
(Eq. of `arXiv:2408.16876v1`). -/
noncomputable def discreteCharFun (P₀ : ℝ → ℝ) (L : ℝ) (q : ℤ) : ℂ :=
  charFunOfDensity P₀ (discreteWavevector L q)

lemma discreteCharFun_def (P₀ : ℝ → ℝ) (L : ℝ) (q : ℤ) :
    discreteCharFun P₀ L q = charFunOfDensity P₀ (discreteWavevector L q) := by
  unfold discreteCharFun; rfl

/-- Normalization $Z_0 = 1$ when $\int_{-\infty}^{\infty} P_0(x)\,dx = 1$ (line 146 of
`arXiv:2408.16876v1`). -/
theorem discreteCharFun_zero {P₀ : ℝ → ℝ} (hnorm : ∫ x : ℝ, P₀ x = 1) (L : ℝ) :
    discreteCharFun P₀ L 0 = 1 := by
  simp [discreteCharFun_def, charFunOfDensity_def, discreteWavevector_def,
    integral_complex_ofReal, hnorm]

/-- Hermitian symmetry $Z_{-q} = \overline{Z_q}$ of the discrete characteristic function for any
real density $P_0$ (line 146 of `arXiv:2408.16876v1`). -/
theorem discreteCharFun_neg (P₀ : ℝ → ℝ) (L : ℝ) (q : ℤ) :
    discreteCharFun P₀ L (-q) = starRingEnd ℂ (discreteCharFun P₀ L q) := by
  simp only [discreteCharFun_def, charFunOfDensity_def, discreteWavevector_def]
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, Complex.conj_ofReal]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
  congr 1
  push_cast
  ring

/-- Modulus bound $\|Z_q\| \le 1$ for a normalized nonnegative density $P_0$. -/
theorem norm_discreteCharFun_le_one {P₀ : ℝ → ℝ} (hnonneg : ∀ x, 0 ≤ P₀ x)
    (hnorm : ∫ x : ℝ, P₀ x = 1) (L : ℝ) (q : ℤ) :
    ‖discreteCharFun P₀ L q‖ ≤ 1 := by
  simp only [discreteCharFun_def, charFunOfDensity_def, discreteWavevector_def]
  calc ‖∫ x : ℝ, Complex.exp (Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
        (P₀ x : ℂ)‖
      ≤ ∫ x : ℝ, ‖Complex.exp (Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
        (P₀ x : ℂ)‖ := norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, P₀ x := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (hnonneg x)]
        have harg : Complex.I * ((2 * Real.pi / L * (q : ℝ) : ℝ) : ℂ) * (x : ℂ) =
            ((2 * Real.pi / L * (q : ℝ) * x : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ = 1 := hnorm

/-- Resta–Sorella $\mathcal{O}(L^{-2})$ variance identity (Eq. of
`arXiv:2408.16876v1`): when $Z_0 = 1$, $Z_{-1} = \overline{Z_1}$, and $Z_1$ lies in the slit
plane $\mathbb{C} \setminus (-\infty, 0]$,
$\left(\frac{L}{2\pi i}\right)^2 (\log Z_1 + \log Z_{-1} - 2 \log Z_0) =
-\frac{L^2}{2\pi^2} \log \|Z_1\|$. -/
theorem restaSorellaVarianceOrder2_eq {L : ℝ} {Z₀ Z₁ Zm₁ : ℂ}
    (hZ₀ : Z₀ = 1) (hZm₁ : Zm₁ = starRingEnd ℂ Z₁) (hslit : Z₁ ∈ Complex.slitPlane) :
    ((L : ℂ) / (2 * (Real.pi : ℂ) * Complex.I)) ^ 2 *
        (Complex.log Z₁ + Complex.log Zm₁ - 2 * Complex.log Z₀) =
      -((L : ℂ) ^ 2 / (2 * (Real.pi : ℂ) ^ 2) * (Real.log ‖Z₁‖ : ℂ)) := by
  have harg : Z₁.arg ≠ Real.pi := by
    intro hpi
    obtain ⟨hre, him⟩ := Complex.arg_eq_pi_iff.mp hpi
    rw [Complex.mem_slitPlane_iff] at hslit
    rcases hslit with hpos | hne
    · linarith
    · exact hne him
  have hconj_log : Complex.log (starRingEnd ℂ Z₁) = starRingEnd ℂ (Complex.log Z₁) :=
    Complex.log_conj Z₁ harg
  rw [hZ₀, hZm₁, Complex.log_one, hconj_log]
  have hsum : Complex.log Z₁ + starRingEnd ℂ (Complex.log Z₁) =
      2 * ((Complex.log Z₁).re : ℂ) := by
    rw [Complex.add_conj]
    push_cast
    ring
  rw [hsum, Complex.log_re]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi, Complex.I_ne_zero]
  linear_combination (L : ℂ) ^ 2 * (Real.log ‖Z₁‖ : ℂ) * hI2

end Papers.arxiv_2408_16876

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Probabilistic
   bivariate Bell polynomials", arXiv:2403.16670, https://arxiv.org/abs/2403.16670. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2403_16670.ProbabilisticStirling

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Probability.Moments.MGFAnalytic
import Papers.arxiv_2403_16670.AnalyticCalculus

/-!
# Probabilistic Bivariate Bell Polynomials

This module formalizes the Section 2 theory of probabilistic bivariate Bell polynomials from
Kim and Kim's paper *Probabilistic bivariate Bell polynomials* (`arXiv:2403.16670`):

- The generating-function definition `probBivarBell` (Eq. (16)) and its convergent Taylor
  expansion `hasSum_probBivarBell_div_factorial`.
- Local analyticity and the shifted iterated-derivative formula
  `iteratedDeriv_one_add_mul_mgf_sub_one_rpow_eq_sum`.
- Explicit expansion in terms of probabilistic Stirling numbers and falling factorials
  (`probBivarBell_eq_sum`), together with the `Y = 1` specialization `probBivarBell_const_one` and
  the `y → 0` limit `tendsto_probBivarBell_div_zero`.
- Spivey-type bivariate addition recurrence `probBivarBell_add` and its `Y = 1` specialization
  `bivarBell_add` (Eq. (9)).

## Main declarations

- `Papers.arxiv_2403_16670.probBivarBell`,
  `Papers.arxiv_2403_16670.hasSum_probBivarBell_div_factorial`:
  definition and exponential generating series (Eq. (16)).
- `Papers.arxiv_2403_16670.probBivarBell_eq_sum`: closed-form sum formula (Theorem 2.1,
  Eq. (17)).
- `Papers.arxiv_2403_16670.probBivarBell_const_one`,
  `Papers.arxiv_2403_16670.tendsto_probBivarBell_div_zero`: classical specialization and
  univariate limit.
- `Papers.arxiv_2403_16670.probBivarBell_add`: bivariate Spivey recurrence (Theorem 2.2,
  Eq. (18)–Eq. (19)).
- `Papers.arxiv_2403_16670.bivarBell_add`: classical `Y = 1` recurrence (Eq. (9)).

## Source correspondence

- Eq. (16)–Eq. (19), Theorem 2.1, Theorem 2.2, and Eq. (9) in
  `main.tex` (`arXiv:2403.16670`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped Nat Topology

namespace Papers.arxiv_2403_16670

section GeneratingFunction

/-- The probabilistic bivariate Bell polynomial associated with `Y` at order `n`, defined as the
`n`-th coefficient of `(1 + y * (mgf Y μ t - 1)) ^ x` in `t ^ n / n!` at `t = 0`. -/
noncomputable def probBivarBell {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x y : ℝ) : ℝ :=
  iteratedDeriv n (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x) 0

/-- Definitional unfolding of `probBivarBell`. -/
theorem probBivarBell_def {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x y : ℝ) :
    probBivarBell Y μ n x y =
      iteratedDeriv n (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x) 0 := by
  unfold probBivarBell
  rfl

/-- Base evaluation `probBivarBell Y μ 0 x y = 1` for any probability measure `μ`. -/
@[simp]
theorem probBivarBell_zero {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (x y : ℝ) :
    probBivarBell Y μ 0 x y = 1 := by
  simp [probBivarBell_def]

/-- Evaluation at `y = 0`: `probBivarBell Y μ n x 0` equals `1` for `n = 0` and `0` for `n > 0`. -/
@[simp]
theorem probBivarBell_zero_right {Ω : Type*} [MeasurableSpace Ω] (Y : Ω → ℝ) (μ : Measure Ω)
    (n : ℕ) (x : ℝ) :
    probBivarBell Y μ n x 0 = if n = 0 then 1 else 0 := by
  rw [probBivarBell_def]
  simp only [zero_mul, add_zero, Real.one_rpow]
  cases n with
  | zero => simp
  | succ n => simp [iteratedDeriv_const]

/-- Any constant random variable under a probability measure has `0` in the interior of its
`integrableExpSet`. -/
theorem zero_mem_interior_integrableExpSet_const {Ω : Type*} [MeasurableSpace Ω]
    (c : ℝ) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    0 ∈ interior (integrableExpSet (fun _ : Ω ↦ c) μ) := by
  have huniv : integrableExpSet (fun _ : Ω ↦ c) μ = Set.univ := by
    ext t
    simp [integrableExpSet]
  simp [huniv]

/-- Local analyticity of `z ↦ (1 + y * (mgf Y μ z - 1)) ^ x` at any point `t` in the interior
of `integrableExpSet Y μ` where `1 + y * (mgf Y μ t - 1) > 0`. -/
theorem analyticAt_one_add_mul_mgf_sub_one_rpow_of_pos {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet Y μ))
    {x y : ℝ} (hpos : 0 < 1 + y * (mgf Y μ t - 1)) :
    AnalyticAt ℝ (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t := by
  let A : ℝ := 1 + y * (mgf Y μ t - 1)
  let v : ℝ → ℝ := fun z ↦ y * (mgf Y μ z - mgf Y μ t) * A⁻¹
  have hv0 : v t = 0 := by simp [v]
  have hv : AnalyticAt ℝ v t :=
    (analyticAt_const.mul ((analyticAt_mgf ht).sub analyticAt_const)).mul analyticAt_const
  have hpos_v : ∀ᶠ z in 𝓝 t, 0 < 1 + v z := by
    have htend : Tendsto (fun z ↦ 1 + v z) (𝓝 t) (𝓝 (1 + v t)) :=
      (continuousAt_const.add hv.continuousAt).tendsto
    have h1 : (0 : ℝ) < 1 + v t := by simp [hv0]
    exact htend.eventually (isOpen_Ioi.mem_nhds h1)
  have hev : (fun z ↦ A ^ x * (1 + v z) ^ x) =ᶠ[𝓝 t]
      fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x := by
    filter_upwards [hpos_v] with z hz
    have hmul : A * (1 + v z) = 1 + y * (mgf Y μ z - 1) := by
      simp only [A, v]
      field_simp [show A ≠ 0 from hpos.ne']
      ring
    rw [← Real.mul_rpow hpos.le hz.le, hmul]
  have hcomp : AnalyticAt ℝ (fun z ↦ (1 + v z) ^ x) t := by
    have hg : AnalyticAt ℝ (fun w : ℝ ↦ (1 + w) ^ x) (v t) := by
      simpa [hv0] using (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := x)).analyticAt
    exact hg.comp hv
  exact (analyticAt_const.mul hcomp).congr hev

/-- Analyticity of `t ↦ (1 + y * (mgf Y μ t - 1)) ^ x` at `0` under a probability measure `μ`
with `0 ∈ interior (integrableExpSet Y μ)`. -/
theorem analyticAt_one_add_mul_mgf_sub_one_rpow {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (x y : ℝ) :
    AnalyticAt ℝ (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x) 0 :=
  analyticAt_one_add_mul_mgf_sub_one_rpow_of_pos hY (by simp)

/-- Positivity and MGF analyticity near `0`: `t ∈ interior (integrableExpSet Y μ)` and
`0 < 1 + y * (mgf Y μ t - 1)` eventually hold in `𝓝 0`. -/
theorem eventually_mem_interior_and_one_add_mul_mgf_pos {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (y : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      t ∈ interior (integrableExpSet Y μ) ∧ 0 < 1 + y * (mgf Y μ t - 1) := by
  have hm : ∀ᶠ t in 𝓝 (0 : ℝ), t ∈ interior (integrableExpSet Y μ) :=
    isOpen_interior.eventually_mem hY
  have hc : ContinuousAt (fun t ↦ 1 + y * (mgf Y μ t - 1)) 0 :=
    (continuousAt_const.add
      (continuousAt_const.mul ((analyticAt_mgf hY).continuousAt.sub continuousAt_const)))
  have hpos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < 1 + y * (mgf Y μ t - 1) :=
    hc.tendsto.eventually (isOpen_Ioi.mem_nhds (by simp : (0 : ℝ) < 1 + y * (mgf Y μ 0 - 1)))
  exact hm.and hpos

/-- Generating series identity for `probBivarBell`: for `t` sufficiently close to `0`,
$\sum_{n=0}^{\infty} \phi_n^Y(x, y) \frac{t^n}{n!} = (1 + y (E[e^{Yt}] - 1))^x$. -/
theorem hasSum_probBivarBell_div_factorial {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (x y : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ),
      HasSum (fun n ↦ probBivarBell Y μ n x y * (t ^ n / (n ! : ℝ)))
        ((1 + y * (mgf Y μ t - 1)) ^ x) := by
  have hfps := (analyticAt_one_add_mul_mgf_sub_one_rpow hY x y).hasFPowerSeriesAt
  filter_upwards [hasFPowerSeriesAt_iff.mp hfps] with t ht
  simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul, zero_add] at ht
  convert ht using 2 with n
  rw [probBivarBell_def]
  ring

/-- Shifted iterated-derivative identity at any `t ∈ interior (integrableExpSet Y μ)` with
`1 + y * (mgf Y μ t - 1) > 0`:
`iteratedDeriv n (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t` expands over positive-part
compositions of `n` into `k ≤ n` parts. -/
theorem iteratedDeriv_one_add_mul_mgf_sub_one_rpow_eq_sum {Ω : Type*} [MeasurableSpace Ω]
    {Y : Ω → ℝ} {μ : Measure Ω} {t : ℝ} {x y : ℝ}
    (ht : t ∈ interior (integrableExpSet Y μ))
    (hpos : 0 < 1 + y * (mgf Y μ t - 1)) (n : ℕ) :
    iteratedDeriv n (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t =
      ∑ k ∈ Finset.range (n + 1),
        ((descPochhammer ℝ k).eval x * y ^ k / (k ! : ℝ)) *
          (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
            ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
                (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
              (Nat.multinomial Finset.univ l : ℝ) *
                ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t := by
  let A : ℝ := 1 + y * (mgf Y μ t - 1)
  let u : ℝ → ℝ := fun s ↦ y * (mgf Y μ (t + s) - mgf Y μ t) * A⁻¹
  have hu0 : u 0 = 0 := by simp [u]
  have hshift : AnalyticAt ℝ (fun s : ℝ ↦ mgf Y μ (t + s)) 0 := by
    have hadd : AnalyticAt ℝ (fun s : ℝ ↦ t + s) 0 := analyticAt_const.add analyticAt_id
    exact (analyticAt_mgf (by simpa using ht)).comp hadd
  have hu : AnalyticAt ℝ u 0 :=
    (analyticAt_const.mul (hshift.sub analyticAt_const)).mul analyticAt_const
  have hpos_u : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < 1 + u s := by
    have htend : Tendsto (fun s ↦ 1 + u s) (𝓝 0) (𝓝 (1 + u 0)) :=
      (continuousAt_const.add hu.continuousAt).tendsto
    have h1 : (0 : ℝ) < 1 + u 0 := by simp [hu0]
    exact htend.eventually (isOpen_Ioi.mem_nhds h1)
  have hev : (fun s ↦ (1 + y * (mgf Y μ (t + s) - 1)) ^ x) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ A ^ x * (1 + u s) ^ x := by
    filter_upwards [hpos_u] with s hs
    have hmul : A * (1 + u s) = 1 + y * (mgf Y μ (t + s) - 1) := by
      simp only [A, u]
      field_simp [show A ≠ 0 from hpos.ne']
      ring
    rw [← hmul, Real.mul_rpow hpos.le hs.le]
  have htrans : iteratedDeriv n (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t =
      iteratedDeriv n (fun s ↦ (1 + y * (mgf Y μ (t + s) - 1)) ^ x) 0 := by
    have hc := congrFun (iteratedDeriv_comp_const_add n
      (fun z ↦ (1 + y * (mgf Y μ z - 1)) ^ x) t) 0
    simpa using hc.symm
  rw [htrans, hev.iteratedDeriv_eq n, iteratedDeriv_const_mul_field]
  have hg : AnalyticAt ℝ (fun w : ℝ ↦ (1 + w) ^ x) 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := x)).analyticAt
  rw [show (fun s ↦ (1 + u s) ^ x) = (fun w : ℝ ↦ (1 + w) ^ x) ∘ u from rfl]
  rw [iteratedDeriv_comp_eq_sum hg hu hu0 n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_one_add_rpow_zero]
  have hupow : (fun s ↦ u s ^ k) =
      fun s ↦ (y * A⁻¹) ^ k * (mgf Y μ (t + s) - mgf Y μ t) ^ k := by
    ext s
    simp only [u]
    rw [← mul_pow]
    congr 1
    ring
  rw [hupow, iteratedDeriv_const_mul_field]
  have huc : ContDiffAt ℝ n (fun s ↦ mgf Y μ (t + s) - mgf Y μ t) 0 :=
    (hshift.sub analyticAt_const).contDiffAt
  rw [iteratedDeriv_pow_eq_sum_piAntidiag_pos (by simp) huc]
  have hterm : ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
      (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
      (Nat.multinomial Finset.univ l : ℝ) *
          ∏ i : Fin k, iteratedDeriv (l i) (fun s ↦ mgf Y μ (t + s) - mgf Y μ t) 0 =
        (Nat.multinomial Finset.univ l : ℝ) *
          ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t := by
    intro l hl
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hli : 0 < l i := (Finset.mem_filter.mp hl).2 i
    have hsub : (fun s ↦ mgf Y μ (t + s) - mgf Y μ t) =
        fun s ↦ (-mgf Y μ t) + mgf Y μ (t + s) := by
      ext s; ring
    rw [hsub, iteratedDeriv_const_add hli]
    have hc := congrFun (iteratedDeriv_comp_const_add (l i) (mgf Y μ) t) 0
    simpa using hc
  rw [Finset.sum_congr rfl hterm]
  have hrpow : A ^ x * (y * A⁻¹) ^ k = y ^ k * A ^ (x - (k : ℝ)) := by
    rw [mul_pow, inv_pow, ← Real.rpow_natCast A k, ← Real.rpow_neg hpos.le,
      sub_eq_add_neg x (k : ℝ), Real.rpow_add hpos]
    ring
  set S : ℝ :=
    ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
        (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
      (Nat.multinomial Finset.univ l : ℝ) * ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t
  calc
    A ^ x * (((descPochhammer ℝ k).eval x / (k ! : ℝ)) * ((y * A⁻¹) ^ k * S))
      = ((descPochhammer ℝ k).eval x / (k ! : ℝ)) * (A ^ x * (y * A⁻¹) ^ k) * S := by ring
    _ = ((descPochhammer ℝ k).eval x / (k ! : ℝ)) * (y ^ k * A ^ (x - (k : ℝ))) * S := by
      rw [hrpow]
    _ = ((descPochhammer ℝ k).eval x * y ^ k / (k ! : ℝ)) * A ^ (x - (k : ℝ)) * S := by ring

end GeneratingFunction

section BivariateBellTheorems

/-- Closed-form polynomial expansion of `probBivarBell`:
$\phi_n^Y(x, y) = \sum_{k=0}^n {n \brace k}_Y (x)_k y^k$. -/
theorem probBivarBell_eq_sum {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (hY : 0 ∈ interior (integrableExpSet Y μ))
    (n : ℕ) (x y : ℝ) :
    probBivarBell Y μ n x y =
      ∑ k ∈ Finset.range (n + 1),
        probStirlingSecond Y μ n k * (descPochhammer ℝ k).eval x * y ^ k := by
  rw [probBivarBell_def]
  let g : ℝ → ℝ := fun w ↦ (1 + w) ^ x
  let u : ℝ → ℝ := fun t ↦ y * (mgf Y μ t - 1)
  have hg : AnalyticAt ℝ g 0 :=
    (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := x)).analyticAt
  have hu : AnalyticAt ℝ u 0 :=
    analyticAt_const.mul ((analyticAt_mgf hY).sub analyticAt_const)
  have hu0 : u 0 = 0 := by simp [u]
  rw [show (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x) = g ∘ u from rfl]
  rw [iteratedDeriv_comp_eq_sum hg hu hu0 n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_one_add_rpow_zero]
  have hupow : (fun t ↦ u t ^ k) = fun t ↦ y ^ k * (mgf Y μ t - 1) ^ k := by
    ext t
    simp [u, mul_pow]
  rw [hupow, iteratedDeriv_const_mul_field, iteratedDeriv_mgf_sub_one_pow_zero hY n k]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkf]

/-- Specialization `Y = 1`: `probBivarBell (fun _ ↦ 1) μ n x y = bivarBell n x y`. -/
theorem probBivarBell_const_one {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (n : ℕ) (x y : ℝ) :
    probBivarBell (fun _ : Ω ↦ (1 : ℝ)) μ n x y = bivarBell n x y := by
  rw [probBivarBell_eq_sum (zero_mem_interior_integrableExpSet_const 1 μ), bivarBell_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [probStirlingSecond_const_one]

/-- Limit `lim_{y → 0} probBivarBell Y μ n (x / y) y = probBell Y μ n x`. -/
theorem tendsto_probBivarBell_div_zero {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → ℝ}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ)) (n : ℕ) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ probBivarBell Y μ n (x / y) y) (𝓝[≠] 0)
      (𝓝 (probBell Y μ n x)) := by
  have heq : (fun y : ℝ ↦ probBivarBell Y μ n (x / y) y) =
      fun y ↦ ∑ k ∈ Finset.range (n + 1),
        probStirlingSecond Y μ n k * ((descPochhammer ℝ k).eval (x / y) * y ^ k) := by
    ext y
    rw [probBivarBell_eq_sum hY]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [heq, probBell_def]
  refine tendsto_finsetSum _ fun k _ ↦ ?_
  exact (tendsto_descPochhammer_div_mul_pow k x).const_mul _

/-- Spivey-type bivariate addition recurrence for probabilistic bivariate Bell polynomials:
for any sequence `(Yseq j)` of mutually independent copies of `Y`,
$$\phi_{m+n}^Y(x, y) = \sum_{k=0}^n \sum_{j=0}^m \binom{m}{j} \phi_j^Y(x - k, y) (x)_k y^k
\frac{1}{k!} \sum_{l_1+\cdots+l_k=n} \binom{n}{l_1,\dots,l_k}
E\Big[S_k^{m-j} \prod_{i=1}^k Y_i^{l_i}\Big],$$
summed over positive integer compositions `l : Fin k → ℕ` (`∀ i, 1 ≤ l i`) of `n`. -/
theorem probBivarBell_add {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {Y : Ω → ℝ} {μ : Measure Ω} {Yseq : ℕ → Ω' → ℝ} {ν : Measure Ω'}
    [IsProbabilityMeasure μ]
    (hY : 0 ∈ interior (integrableExpSet Y μ))
    (hInd : iIndepFun Yseq ν) (hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) Y ν μ)
    (m n : ℕ) (x y : ℝ) :
    probBivarBell Y μ (m + n) x y =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * probBivarBell Y μ j (x - (k : ℝ)) y *
          (descPochhammer ℝ k).eval x * y ^ k * (k ! : ℝ)⁻¹ *
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
              (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
            (Nat.multinomial Finset.univ l : ℝ) *
              ∫ ω', (∑ i ∈ Finset.range k, Yseq i ω') ^ (m - j) *
                ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν := by
  let F : ℝ → ℝ := fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ x
  have hadd : probBivarBell Y μ (m + n) x y = iteratedDeriv m (iteratedDeriv n F) 0 := by
    rw [probBivarBell_def, iteratedDeriv_add_nat]
  rw [hadd]
  have hev : iteratedDeriv n F =ᶠ[𝓝 (0 : ℝ)]
      fun t ↦ ∑ k ∈ Finset.range (n + 1),
        ((descPochhammer ℝ k).eval x * y ^ k / (k ! : ℝ)) *
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
              (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
            (Nat.multinomial Finset.univ l : ℝ) *
              ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
                ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) := by
    filter_upwards [eventually_mem_interior_and_one_add_mul_mgf_pos hY y] with t ⟨ht, hpos⟩
    rw [iteratedDeriv_one_add_mul_mgf_sub_one_rpow_eq_sum ht hpos n]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hev.iteratedDeriv_eq m]
  have hcont_k : ∀ k ∈ Finset.range (n + 1),
      ContDiffAt ℝ m (fun t ↦
        ((descPochhammer ℝ k).eval x * y ^ k / (k ! : ℝ)) *
          ∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
              (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
            (Nat.multinomial Finset.univ l : ℝ) *
              ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
                ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t)) 0 := by
    intro k _
    refine ContDiffAt.mul contDiffAt_const (ContDiffAt.sum fun l _ ↦ ?_)
    refine ContDiffAt.mul contDiffAt_const (ContDiffAt.mul ?_ ?_)
    · exact (analyticAt_one_add_mul_mgf_sub_one_rpow hY (x - (k : ℝ)) y).contDiffAt
    · exact contDiffAt_prod fun i _ ↦ (analyticAt_iteratedDeriv_mgf hY (l i)).contDiffAt
  rw [iteratedDeriv_fun_sum hcont_k]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [iteratedDeriv_const_mul_field]
  have hcont_l : ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
      (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
      ContDiffAt ℝ m (fun t ↦
        (Nat.multinomial Finset.univ l : ℝ) *
          ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
            ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t)) 0 := by
    intro l _
    refine ContDiffAt.mul contDiffAt_const (ContDiffAt.mul ?_ ?_)
    · exact (analyticAt_one_add_mul_mgf_sub_one_rpow hY (x - (k : ℝ)) y).contDiffAt
    · exact contDiffAt_prod fun i _ ↦ (analyticAt_iteratedDeriv_mgf hY (l i)).contDiffAt
  rw [iteratedDeriv_fun_sum hcont_l]
  have hterm_l : ∀ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
      (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
      iteratedDeriv m (fun t ↦
        (Nat.multinomial Finset.univ l : ℝ) *
          ((1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
            ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t)) 0 =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * probBivarBell Y μ j (x - (k : ℝ)) y *
          ((Nat.multinomial Finset.univ l : ℝ) *
            ∫ ω', (∑ i ∈ Finset.range k, Yseq i ω') ^ (m - j) *
              ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν) := by
    intro l _
    rw [iteratedDeriv_const_mul_field]
    have hc1 : ContDiffAt ℝ m (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ))) 0 :=
      (analyticAt_one_add_mul_mgf_sub_one_rpow hY (x - (k : ℝ)) y).contDiffAt
    have hc2 : ContDiffAt ℝ m (fun t ↦ ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) 0 :=
      contDiffAt_prod fun i _ ↦ (analyticAt_iteratedDeriv_mgf hY (l i)).contDiffAt
    rw [show (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ)) *
          ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) =
        (fun t ↦ (1 + y * (mgf Y μ t - 1)) ^ (x - (k : ℝ))) *
          (fun t ↦ ∏ i : Fin k, iteratedDeriv (l i) (mgf Y μ) t) from rfl]
    rw [iteratedDeriv_mul hc1 hc2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← probBivarBell_def, iteratedDeriv_fin_prod_mgf_zero hY hInd hIdent (m - j) l]
    ring
  rw [Finset.sum_congr rfl hterm_l, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  ring

/-- Classical bivariate Bell addition recurrence (the `Y = 1` specialization):
$\phi_{m+n}(x, y) = \sum_{k=0}^n \sum_{j=0}^m \binom{m}{j} \phi_j(x - k, y) (x)_k y^k
\genfrac{\{}{\}}{0pt}{}{n}{k} k^{m-j}$. -/
theorem bivarBell_add (m n : ℕ) (x y : ℝ) :
    bivarBell (m + n) x y =
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ℝ) * bivarBell j (x - (k : ℝ)) y *
          (descPochhammer ℝ k).eval x * y ^ k * (n.stirlingSecond k : ℝ) * (k : ℝ) ^ (m - j) := by
  let μ : Measure Unit := Measure.dirac ()
  let Yseq : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  let ν : Measure (ℕ → ℝ) := copyMeasure (fun _ : Unit ↦ (1 : ℝ)) μ
  have hY : 0 ∈ interior (integrableExpSet (fun _ : Unit ↦ (1 : ℝ)) μ) :=
    zero_mem_interior_integrableExpSet_const 1 μ
  have hInd : iIndepFun Yseq ν :=
    iIndepFun_eval_copyMeasure (Y := fun _ : Unit ↦ (1 : ℝ)) (μ := μ)
  have hIdent : ∀ j : ℕ, IdentDistrib (Yseq j) (fun _ : Unit ↦ (1 : ℝ)) ν μ := fun j ↦
    identDistrib_eval_copyMeasure (aemeasurable_const) j
  have hmain := probBivarBell_add hY hInd hIdent m n x y
  simp_rw [probBivarBell_const_one] at hmain
  rw [hmain]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hint : ∀ l : Fin k → ℕ,
      ∫ ω', (∑ i ∈ Finset.range k, Yseq i ω') ^ (m - j) * ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν =
        (k : ℝ) ^ (m - j) := by
    intro l
    have hν : ν = Measure.dirac (fun _ : ℕ ↦ (1 : ℝ)) := copyMeasure_const 1 μ
    rw [hν, integral_dirac]
    simp [Yseq]
  have hsum_l :
      (∑ l ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin k)) n).filter
          (fun l ↦ ∀ i : Fin k, 1 ≤ l i),
        (Nat.multinomial Finset.univ l : ℝ) *
          ∫ ω', (∑ i ∈ Finset.range k, Yseq i ω') ^ (m - j) *
            ∏ i : Fin k, Yseq i.1 ω' ^ l i ∂ν) =
      (k ! : ℝ) * (n.stirlingSecond k : ℝ) * (k : ℝ) ^ (m - j) := by
    simp_rw [hint, ← Finset.sum_mul, sum_piAntidiag_pos_multinomial_eq n k]
  rw [hsum_l]
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hkf]

/-- Index-swapped Zheng–Li recurrence for classical bivariate Bell polynomials:
$\phi_{m+n}(x, y) = \sum_{k=0}^m \sum_{i=0}^n k^{n-i} \binom{n}{i}
\genfrac{\{}{\}}{0pt}{}{m}{k} \phi_i(x - k, y) (x)_k y^k$. -/
theorem bivarBell_add_eq_zheng_li (m n : ℕ) (x y : ℝ) :
    bivarBell (m + n) x y =
      ∑ k ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (n + 1),
        (k : ℝ) ^ (n - i) * (n.choose i : ℝ) * (m.stirlingSecond k : ℝ) *
          bivarBell i (x - (k : ℝ)) y * (descPochhammer ℝ k).eval x * y ^ k := by
  rw [add_comm m n, bivarBell_add n m x y]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end BivariateBellTheorems

end Papers.arxiv_2403_16670

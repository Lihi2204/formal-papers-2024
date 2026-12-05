module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gourab Ghatak, Sanjoy Kumar Jhawar, Martin
   Haenggi, "Line-constrained nearest-neighbor distance distributions and two-turn bounds for
   Poisson line Cox processes", arXiv:2411.16441 (v3), https://arxiv.org/abs/2411.16441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Basic
public import PaperLib.Probability.StochasticGeometry.PoissonLineProcess.Cox
public import PaperLib.Probability.RandomMeasure.CoxRandomTest
public import Papers.arxiv_2411_16441.LineCoxProcess
public import TauCeti.Probability.PointProcess.Poisson.Laplace

/-!
# Typical-Point One-Turn Nearest-Neighbor Distribution (Section 3)

This module formalizes Section 3 (`sections/03_typical_point_distribution.tex`) of
`arXiv:2411.16441v3` on the spatial reduced-Palm PLCP `IsTypicalPointPLCP` on
`EuclideanSpace ℝ (Fin 2)`:

1. **Theorem 3.1 (`thm:typical-point-law`, eqs. `eq:SP`–`eq:FP`)**:
   - Exact survival function `typicalPointSurvival lam mu t` equal to
     $\exp(-2\mu t - 4\lambda t + (2\lambda / \mu)(1 - e^{-2\mu t}))$ (with `1` at $\mu = 0$)
     and distribution function `typicalPointCDF lam mu t = 1 - typicalPointSurvival lam mu t`.
   - Spatial 1-turn reachable set `singleTurnBranchReachableSet` on `EuclideanSpace ℝ (Fin 2)`.
   - Exact spatial proofs `theorem3_1_typicalPoint_survival` and `theorem3_1_typicalPoint_CDF`
     directly from `IsTypicalPointPLCP` via
     `ProbabilityTheory.IsDirectedPoisson.voidProb_randomSet_eq`,
     `TauCeti.Probability.IsPoissonRandomMeasure.laplaceFunctional_eq_expNeg`, and
     `isPoissonRandomMeasure_xAxisIntersectionCoord`.
2. **Corollary 3.2 (`cor:hazard`, eqs. `eq:hazard`–`eq:hazard-limits`)**:
   - Hazard function `typicalPointHazard lam mu t = 2 * mu + 4 * lam * (1 - exp (-2 * mu * t))`
     and density `typicalPointDensity lam mu t` equal to
     `typicalPointHazard lam mu t * typicalPointSurvival lam mu t`.
   - Exact derivative `hasDerivAt_typicalPointCDF`, initial hazard
     `typicalPointHazard_zero` ($h_P(0) = 2\mu$), and asymptotic limit
     `tendsto_typicalPointHazard_atTop` ($\lim_{t \to \infty} h_P(t) = 2\mu + 4\lambda$).
-/

public section

namespace Papers.arxiv_2411_16441

open MeasureTheory ProbabilityTheory PaperLib PaperLib.ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology Papers.arxiv_2411_16441

/-! ## Section 3: Closed-Form Survival Function, CDF, Density, and Hazard -/

/-- The conditional void probability given $k$ residual lines intersecting $L_0$ at distances
$s_1, \dots, s_k$ within $[-t, t]$ (Section 3, proof of Theorem 3.1). -/
noncomputable def singleTurnPointCondVoidProb (mu t : ℝ) (k : ℕ) (s : Fin k → ℝ) : ℝ :=
  exp (-(2 * mu * t)) * ∏ i : Fin k, exp (-(2 * mu * (t - s i)))

theorem singleTurnPointCondVoidProb_def (mu t : ℝ) (k : ℕ) (s : Fin k → ℝ) :
    singleTurnPointCondVoidProb mu t k s =
      exp (-(2 * mu * t)) * ∏ i : Fin k, exp (-(2 * mu * (t - s i))) := by
  unfold singleTurnPointCondVoidProb; rfl

/-- The conditional void probability equals the product of the symmetric 1D line PPP void
probabilities on $L_0$ (radius $t$) and on each intersecting line $L_i$ (radius $t - s_i$). -/
theorem singleTurnPointCondVoidProb_eq_prod_lineVoidProb {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {Φ_x : Ω → Measure ℝ} {k : ℕ} {Φ : Fin k → Ω → Measure ℝ}
    {mu t : ℝ} {s : Fin k → ℝ}
    (hx : IsLinePointProcess P Φ_x mu) (hi : ∀ i, IsLinePointProcess P (Φ i) mu)
    (ht : 0 ≤ t) (hs : ∀ i, s i ≤ t) :
    P.real {ω | Φ_x ω (Icc (-t) t) = 0} *
      (∏ i : Fin k, P.real {ω | Φ i ω (Icc (-(t - s i)) (t - s i)) = 0}) =
      singleTurnPointCondVoidProb mu t k s := by
  rw [hx.void_prob_symmetric ht]
  have hprod :
      (∏ i : Fin k, P.real {ω | Φ i ω (Icc (-(t - s i)) (t - s i)) = 0}) =
        ∏ i : Fin k, exp (-(2 * mu * (t - s i))) := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact (hi i).void_prob_symmetric (sub_nonneg.mpr (hs i))
  rw [hprod, singleTurnPointCondVoidProb_def]

/-- Evaluating the integral $\int_0^t \exp(-2\mu(t - s))\,\mathrm{d}s =
\frac{1 - \exp(-2\mu t)}{2\mu}$ for $\mu \neq 0$. -/
theorem integral_exp_neg_two_mu_sub {mu t : ℝ} (hmu : mu ≠ 0) :
    (∫ s in (0 : ℝ)..t, exp (-(2 * mu * (t - s)))) = (1 - exp (-(2 * mu * t))) / (2 * mu) := by
  have h2mu : 2 * mu ≠ 0 := mul_ne_zero two_ne_zero hmu
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ exp (-(2 * mu * (t - x))) / (2 * mu))
        (exp (-(2 * mu * (t - s)))) s := by
    intro s _
    have hinner : HasDerivAt (fun x : ℝ ↦ -(2 * mu * (t - x))) (2 * mu) s := by
      have h1 : HasDerivAt (fun x : ℝ ↦ t - x) (-1) s :=
        (hasDerivAt_id s).const_sub t
      have h2 := (h1.const_mul (2 * mu)).neg
      convert h2 using 1
      ring
    have hexp := hinner.exp.div_const (2 * mu)
    convert hexp using 1
    field_simp [h2mu]
  have hint : IntervalIntegrable (fun s ↦ exp (-(2 * mu * (t - s)))) volume 0 t :=
    Continuous.intervalIntegrable (by fun_prop) 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simp only [sub_self, mul_zero, neg_zero, exp_zero, sub_zero] at hftc
  rw [hftc, sub_div]

/-- The typical-point one-turn survival function $S_{\mathrm{P}}(t)$ from **Theorem 3.1**
(`arXiv:2411.16441v3`, eq. `eq:SP`):
$S_{\mathrm{P}}(t) = \exp\left(-2\mu t - 4\lambda t + \frac{2\lambda}{\mu}(1 - e^{-2\mu t})\right)$
for $\mu \neq 0$, and continuously extended to $1$ at $\mu = 0$. -/
noncomputable def typicalPointSurvival (lam mu t : ℝ) : ℝ :=
  if mu = 0 then 1
  else exp (-2 * mu * t - 4 * lam * t + (2 * lam / mu) * (1 - exp (-2 * mu * t)))

theorem typicalPointSurvival_of_ne_zero {lam mu t : ℝ} (hmu : mu ≠ 0) :
    typicalPointSurvival lam mu t =
      exp (-2 * mu * t - 4 * lam * t + (2 * lam / mu) * (1 - exp (-2 * mu * t))) := by
  simp [typicalPointSurvival, hmu]

@[simp]
theorem typicalPointSurvival_mu_zero (lam t : ℝ) :
    typicalPointSurvival lam 0 t = 1 := by
  simp [typicalPointSurvival]

@[simp]
theorem typicalPointSurvival_zero (lam mu : ℝ) :
    typicalPointSurvival lam mu 0 = 1 := by
  by_cases hmu : mu = 0 <;> simp [typicalPointSurvival, hmu]

theorem continuous_typicalPointSurvival (lam mu : ℝ) :
    Continuous (typicalPointSurvival lam mu) := by
  by_cases hmu : mu = 0
  · subst hmu
    have heq : typicalPointSurvival lam 0 = fun _ ↦ (1 : ℝ) := funext fun _ ↦ by simp
    rw [heq]
    exact continuous_const
  · have heq : typicalPointSurvival lam mu =
        fun t ↦ exp (-2 * mu * t - 4 * lam * t + (2 * lam / mu) * (1 - exp (-2 * mu * t))) :=
      funext fun t ↦ typicalPointSurvival_of_ne_zero hmu
    rw [heq]
    fun_prop

theorem typicalPointSurvival_pos (lam mu t : ℝ) :
    0 < typicalPointSurvival lam mu t := by
  by_cases hmu : mu = 0
  · simp [typicalPointSurvival, hmu]
  · simp [typicalPointSurvival, hmu, exp_pos]

/-- The typical-point one-turn distribution function $F_{\mathrm{P}}(t) = 1 - S_{\mathrm{P}}(t)$
from **Theorem 3.1** (`arXiv:2411.16441v3`, eq. `eq:FP`). -/
noncomputable def typicalPointCDF (lam mu t : ℝ) : ℝ :=
  1 - typicalPointSurvival lam mu t

theorem typicalPointCDF_eq_one_sub (lam mu t : ℝ) :
    typicalPointCDF lam mu t = 1 - typicalPointSurvival lam mu t := by
  unfold typicalPointCDF; rfl

@[simp]
theorem typicalPointCDF_zero (lam mu : ℝ) :
    typicalPointCDF lam mu 0 = 0 := by
  simp [typicalPointCDF]

@[simp]
theorem typicalPointCDF_mu_zero (lam t : ℝ) :
    typicalPointCDF lam 0 t = 0 := by
  simp [typicalPointCDF]

theorem typicalPointCDF_lt_one (lam mu t : ℝ) :
    typicalPointCDF lam mu t < 1 := by
  rw [typicalPointCDF_eq_one_sub]
  linarith [typicalPointSurvival_pos lam mu t]

/-- The typical-point survival function factors into the direct-line survival $\exp(-2\mu t)$,
the intersection-void factor $\exp(-4\lambda t)$, and the residual-line weighting factor
$\exp\left(\frac{2\lambda}{\mu}(1 - e^{-2\mu t})\right)$. -/
theorem typicalPointSurvival_factorization (lam : ℝ) {mu t : ℝ} (hmu : mu ≠ 0) :
    typicalPointSurvival lam mu t =
      exp (-2 * mu * t) * exp (-4 * lam * t) *
        exp ((2 * lam / mu) * (1 - exp (-2 * mu * t))) := by
  rw [typicalPointSurvival_of_ne_zero hmu, ← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

/-- For $\lambda \ge 0$ and $\mu \ge 0$, `typicalPointSurvival lam mu t` is bounded above by the
zero-turn survival probability $\exp(-2\mu t)$. -/
theorem typicalPointSurvival_le_exp_neg_two_mu {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    typicalPointSurvival lam mu t ≤ exp (-2 * mu * t) := by
  rcases eq_or_lt_of_le hmu with rfl | hmu_pos
  · simp
  · rw [typicalPointSurvival_of_ne_zero hmu_pos.ne']
    apply exp_le_exp.mpr
    have h1 : 1 - 2 * mu * t ≤ exp (-2 * mu * t) := by
      have h := add_one_le_exp (-2 * mu * t)
      linarith
    have h2 : 1 - exp (-2 * mu * t) ≤ 2 * mu * t := by linarith
    have h3 : (2 * lam / mu) * (1 - exp (-2 * mu * t)) ≤ (2 * lam / mu) * (2 * mu * t) :=
      mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith) hmu_pos.le)
    have h4 : (2 * lam / mu) * (2 * mu * t) = 4 * lam * t := by
      field_simp [hmu_pos.ne']
      ring
    linarith

/-- For $\lambda > 0$, $\mu > 0$, and $t > 0$, allowing a single turn strictly reduces the survival
probability below $\exp(-2\mu t)$. -/
theorem typicalPointSurvival_lt_exp_neg_two_mu {lam mu t : ℝ}
    (hlam : 0 < lam) (hmu : 0 < mu) (ht : 0 < t) :
    typicalPointSurvival lam mu t < exp (-2 * mu * t) := by
  rw [typicalPointSurvival_of_ne_zero hmu.ne']
  apply exp_lt_exp.mpr
  have hne : -2 * mu * t ≠ 0 := by
    have : 0 < 2 * mu * t := by positivity
    linarith
  have h1 : 1 - 2 * mu * t < exp (-2 * mu * t) := by
    have h := add_one_lt_exp hne
    linarith
  have h2 : 1 - exp (-2 * mu * t) < 2 * mu * t := by linarith
  have h3 : (2 * lam / mu) * (1 - exp (-2 * mu * t)) < (2 * lam / mu) * (2 * mu * t) :=
    mul_lt_mul_of_pos_left h2 (div_pos (by linarith) hmu)
  have h4 : (2 * lam / mu) * (2 * mu * t) = 4 * lam * t := by
    field_simp [hmu.ne']
    ring
  linarith

theorem typicalPointSurvival_le_one {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    typicalPointSurvival lam mu t ≤ 1 := by
  calc
    typicalPointSurvival lam mu t ≤ exp (-2 * mu * t) :=
      typicalPointSurvival_le_exp_neg_two_mu hlam hmu
    _ ≤ 1 := exp_le_one_iff.mpr (by nlinarith)

theorem typicalPointCDF_nonneg {lam mu t : ℝ}
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t) :
    0 ≤ typicalPointCDF lam mu t := by
  rw [typicalPointCDF_eq_one_sub]
  linarith [typicalPointSurvival_le_one hlam hmu ht]

/-- **Corollary 3.2 (Hazard function)** (`arXiv:2411.16441v3`, eq. `eq:hazard`):
$h_{\mathrm{P}}(t) = 2\mu + 4\lambda(1 - \exp(-2\mu t))$. -/
noncomputable def typicalPointHazard (lam mu t : ℝ) : ℝ :=
  2 * mu + 4 * lam * (1 - exp (-2 * mu * t))

theorem typicalPointHazard_eq (lam mu t : ℝ) :
    typicalPointHazard lam mu t = 2 * mu + 4 * lam * (1 - exp (-2 * mu * t)) := by
  unfold typicalPointHazard; rfl

/-- **Corollary 3.2 (Density)** (`arXiv:2411.16441v3`, `cor:hazard`):
$f_{\mathrm{P}}(t) = h_{\mathrm{P}}(t) S_{\mathrm{P}}(t)$. -/
noncomputable def typicalPointDensity (lam mu t : ℝ) : ℝ :=
  typicalPointHazard lam mu t * typicalPointSurvival lam mu t

theorem typicalPointDensity_eq (lam mu t : ℝ) :
    typicalPointDensity lam mu t =
      typicalPointHazard lam mu t * typicalPointSurvival lam mu t := by
  unfold typicalPointDensity; rfl

/-- **Corollary 3.2 (Derivative / Density identity)** (`arXiv:2411.16441v3`, `cor:hazard`):
$F'_{\mathrm{P}}(t) = f_{\mathrm{P}}(t) = h_{\mathrm{P}}(t) S_{\mathrm{P}}(t)$ for all
$\lambda, t \in \mathbb{R}$ and $\mu \ge 0$ (in fact all $\mu \in \mathbb{R}$). -/
theorem hasDerivAt_typicalPointCDF (lam mu t : ℝ) :
    HasDerivAt (typicalPointCDF lam mu) (typicalPointDensity lam mu t) t := by
  by_cases hmu : mu = 0
  · subst hmu
    have hfun : typicalPointCDF lam 0 = fun _ ↦ (0 : ℝ) := funext fun _ ↦ by simp
    have hval : typicalPointDensity lam 0 t = 0 := by
      simp [typicalPointDensity, typicalPointHazard]
    rw [hfun, hval]
    exact hasDerivAt_const t (0 : ℝ)
  · have hfun : typicalPointCDF lam mu =
        fun τ ↦ 1 - exp (-2 * mu * τ - 4 * lam * τ + (2 * lam / mu) * (1 - exp (-2 * mu * τ))) :=
      funext fun τ ↦ by simp [typicalPointCDF, typicalPointSurvival, hmu]
    rw [hfun]
    have hinner1 : HasDerivAt (fun τ : ℝ ↦ -2 * mu * τ - 4 * lam * τ) (-2 * mu - 4 * lam) t := by
      have ha : HasDerivAt (fun τ : ℝ ↦ -2 * mu * τ) (-2 * mu) t := by
        simpa using (hasDerivAt_id t).const_mul (-2 * mu)
      have hb : HasDerivAt (fun τ : ℝ ↦ 4 * lam * τ) (4 * lam) t := by
        simpa using (hasDerivAt_id t).const_mul (4 * lam)
      exact ha.sub hb
    have hinner2 : HasDerivAt (fun τ : ℝ ↦ (2 * lam / mu) * (1 - exp (-2 * mu * τ)))
        (4 * lam * exp (-2 * mu * t)) t := by
      have hc : HasDerivAt (fun τ : ℝ ↦ exp (-2 * mu * τ)) (-2 * mu * exp (-2 * mu * t)) t := by
        simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2 * mu)).exp
      have hd := ((hasDerivAt_const t (1 : ℝ)).sub hc).const_mul (2 * lam / mu)
      convert hd using 1
      field_simp [hmu]
      ring
    have hsum : HasDerivAt
        (fun τ ↦ -2 * mu * τ - 4 * lam * τ + (2 * lam / mu) * (1 - exp (-2 * mu * τ)))
        (-2 * mu - 4 * lam + 4 * lam * exp (-2 * mu * t)) t := hinner1.add hinner2
    have hcdf := (hasDerivAt_const t (1 : ℝ)).sub hsum.exp
    rw [typicalPointDensity, typicalPointHazard, typicalPointSurvival_of_ne_zero hmu]
    convert hcdf using 1
    ring

/-- **Corollary 3.2 (Initial hazard)** (`arXiv:2411.16441v3`, eq. `eq:hazard-limits`):
$h_{\mathrm{P}}(0) = 2\mu$. -/
@[simp]
theorem typicalPointHazard_zero (lam mu : ℝ) :
    typicalPointHazard lam mu 0 = 2 * mu := by
  simp [typicalPointHazard]

/-- **Corollary 3.2 (Asymptotic hazard limit)** (`arXiv:2411.16441v3`, eq. `eq:hazard-limits`):
For $\mu > 0$, $\lim_{t \to \infty} h_{\mathrm{P}}(t) = 2\mu + 4\lambda$. -/
theorem tendsto_typicalPointHazard_atTop (lam : ℝ) {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (typicalPointHazard lam mu) atTop (𝓝 (2 * mu + 4 * lam)) := by
  have hexp : Tendsto (fun t : ℝ ↦ exp (-2 * mu * t)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun t : ℝ ↦ -2 * mu * t) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact tendsto_exp_atBot.comp hmul
  have hsub : Tendsto (fun t : ℝ ↦ 1 - exp (-2 * mu * t)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have hfull : Tendsto (fun t : ℝ ↦ 2 * mu + 4 * lam * (1 - exp (-2 * mu * t)))
      atTop (𝓝 (2 * mu + 4 * lam * (1 - 0))) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hsub)
  have hlim : 2 * mu + 4 * lam * (1 - (0 : ℝ)) = 2 * mu + 4 * lam := by ring
  rw [hlim] at hfull
  exact hfull

/-! ## Measurability Infrastructure and Spatial Proof of Theorem 3.1 -/

/-- General measurability of restricted finite random-set evaluation for jointly measurable sets
`E ⊆ Ω₀ × X`. -/
theorem measurable_finEval_set {Ω₀ X : Type*} [MeasurableSpace Ω₀] [MeasurableSpace X]
    (E : Set (Ω₀ × X)) (hE : MeasurableSet E) :
    Measurable fun p : Ω₀ × Measure X ↦
      if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ E} else 0 := by
  let C : ∀ s : Set (Ω₀ × X), MeasurableSet s → Prop := fun s _ ↦
    Measurable fun p : Ω₀ × Measure X ↦ if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ s} else 0
  have hfin_set : MeasurableSet {η : Measure X | η univ < ∞} :=
    measurableSet_lt (Measure.measurable_coe .univ) measurable_const
  refine MeasurableSpace.induction_on_inter
      (m := Prod.instMeasurableSpace) (C := C)
      generateFrom_prod.symm isPiSystem_prod ?_ ?_ ?_ ?_ E hE
  · dsimp [C]; simp [measurable_const]
  · rintro _ ⟨A, hA, D, hD, rfl⟩
    dsimp [C]
    have hfun : (fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ A ×ˢ D} else 0) =
        fun p ↦ if p.2 univ < ∞ then A.indicator 1 p.1 * p.2 D else 0 := by
      ext ⟨ω₀, η⟩
      by_cases hη : η univ < ∞ <;> by_cases hω : ω₀ ∈ A <;> simp [hη, hω]
    rw [hfun]
    exact Measurable.ite (hfin_set.preimage measurable_snd)
      (((measurable_one.indicator hA).comp measurable_fst).mul
        ((Measure.measurable_coe hD).comp measurable_snd))
      measurable_const
  · intro s hs hC
    dsimp [C] at hC ⊢
    have hfun : (fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ sᶜ} else 0) =
        fun p ↦ (if p.2 univ < ∞ then p.2 univ else 0) -
          (if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ s} else 0) := by
      ext ⟨ω₀, η⟩
      by_cases hη : η univ < ∞
      · simp only [hη, ↓reduceIte, mem_compl_iff]
        have hsx : MeasurableSet {x | (ω₀, x) ∈ s} := measurable_prodMk_left hs
        have hlt : η {x | (ω₀, x) ∈ s} < ∞ := lt_of_le_of_lt (measure_mono (subset_univ _)) hη
        rw [show {x | (ω₀, x) ∉ s} = {x | (ω₀, x) ∈ s}ᶜ from rfl,
          measure_compl hsx hlt.ne]
      · simp [hη]
    rw [hfun]
    have huniv : Measurable fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 univ else 0 :=
      Measurable.ite (hfin_set.preimage measurable_snd)
        ((Measure.measurable_coe .univ).comp measurable_snd) measurable_const
    exact huniv.sub hC
  · intro f hdisj hf hC
    dsimp [C] at hC ⊢
    have hfun : (fun p : Ω₀ × Measure X ↦
        if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ ⋃ i, f i} else 0) =
        fun p ↦ ∑' i, (if p.2 univ < ∞ then p.2 {x | (p.1, x) ∈ f i} else 0) := by
      ext ⟨ω₀, η⟩
      by_cases hη : η univ < ∞
      · simp only [hη, ↓reduceIte]
        have heq : {x | (ω₀, x) ∈ ⋃ i, f i} = ⋃ i, {x | (ω₀, x) ∈ f i} := by
          ext x; simp
        have hdisj_x : Pairwise (Function.onFun Disjoint fun i ↦ {x | (ω₀, x) ∈ f i}) :=
          fun i j hij ↦ Set.disjoint_left.mpr fun x hxi hxj ↦
            Set.disjoint_left.mp (hdisj hij) hxi hxj
        rw [heq, measure_iUnion hdisj_x fun i ↦ measurable_prodMk_left (hf i)]
      · simp [hη]
    rw [hfun]
    exact Measurable.tsum hC

/-- Factoring the void probability of a point process on `L_x` and an independent Cox random set
`E ⊆ univ ×ˢ B` via `IndepFun`. -/
theorem indepFun_void_randomSet_xAxis {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {mu : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (hDP : IsDirectedPoisson P Φ_branches Φ_L (plcpDirectedMeasure mu))
    (hind : IndepFun Φ_x (fun ω ↦ (Φ_L ω, Φ_branches ω)) P)
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hB : MeasurableSet B)
    (hfin : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) B < ∞)
    {E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2))} (hE : MeasurableSet E)
    (hEB : E ⊆ univ ×ˢ B) (a b : ℝ) :
    P.real ({ω | Φ_x ω (Icc a b) = 0} ∩ {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0}) =
      P.real {ω | Φ_x ω (Icc a b) = 0} *
        P.real {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} := by
  let S_x : Set (Measure ℝ) := {η | η (Icc a b) = 0}
  have hSx_meas : MeasurableSet S_x := (Measure.measurable_coe measurableSet_Icc)
    (measurableSet_singleton 0)
  let evalB (p : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
    if p.2.restrict B univ < ∞ then (p.2.restrict B) {z | (p.1, z) ∈ E} else 0
  have hm_eval : Measurable evalB :=
    (measurable_finEval_set E hE).comp
      (measurable_fst.prodMk ((Measure.measurable_restrict_const hB).comp measurable_snd))
  let S_b : Set (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) := {p | evalB p = 0}
  have hSb_meas : MeasurableSet S_b := hm_eval (measurableSet_singleton 0)
  have hNB_lt : ∀ᵐ ω ∂P, Φ_branches ω B < ∞ := by
    have hlt := (hDP.isCoxProcess.restrict hB).ae_lt_top .univ (by
      filter_upwards [hfin] with ω hω
      simpa [Measure.restrict_apply_univ] using hω)
    filter_upwards [hlt] with ω hω
    simpa [Measure.restrict_apply_univ] using hω
  have hEx (μ_L : Measure (ℝ × ℝ)) : {z | (μ_L, z) ∈ E} ⊆ B := fun z hz ↦ (hEB hz).2
  have hEx_meas (μ_L : Measure (ℝ × ℝ)) : MeasurableSet {z | (μ_L, z) ∈ E} :=
    measurable_prodMk_left hE
  have hae_b :
      ({ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} : Set Ω) =ᵐ[P]
        ((fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b) := by
    filter_upwards [hNB_lt] with ω hω
    have hω' : (Φ_branches ω).restrict B univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hω
    change Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0 ↔ evalB (Φ_L ω, Φ_branches ω) = 0
    simp only [evalB, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (Φ_L ω)),
      inter_eq_left.mpr (hEx (Φ_L ω))]
  have hae_inter :
      ({ω | Φ_x ω (Icc a b) = 0} ∩ {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} : Set Ω) =ᵐ[P]
        (Φ_x ⁻¹' S_x ∩ (fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b) := by
    filter_upwards [hae_b] with ω hω
    exact and_congr Iff.rfl hω
  rw [measureReal_congr hae_inter, measureReal_congr hae_b]
  have hind_eq := (indepFun_iff_measure_inter_preimage_eq_mul.mp hind) S_x S_b hSx_meas hSb_meas
  change P.real (Φ_x ⁻¹' S_x ∩ (fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b) =
    P.real (Φ_x ⁻¹' S_x) * P.real ((fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b)
  simp only [Measure.real, hind_eq, ENNReal.toReal_mul]

/-- Compact parameter box `[0, π] × [-t, t]` for lines intersecting $L_{\mathrm{x}}$ within
distance `t`. -/
noncomputable def singleTurnBox (t : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 π ×ˢ Icc (-t) t

theorem singleTurnBox_def (t : ℝ) :
    singleTurnBox t = Icc 0 π ×ˢ Icc (-t) t := by
  unfold singleTurnBox; rfl

@[simp]
theorem mem_singleTurnBox_iff {t : ℝ} {q : ℝ × ℝ} :
    q ∈ singleTurnBox t ↔ q.1 ∈ Icc 0 π ∧ q.2 ∈ Icc (-t) t := by
  rw [singleTurnBox_def, mem_prod]

theorem isCompact_singleTurnBox (t : ℝ) : IsCompact (singleTurnBox t) :=
  isCompact_Icc.prod isCompact_Icc

/-- Closed geometric relation on `(ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)` characterizing when `z` lies
on `Geometry.planarLineCarrier θ r` at 1-turn $L_{\mathrm{x}}$-path length
`|r / cos θ| + dist(xAxisEmbed (r / cos θ), z) ≤ t` (written division-free as
`|r| + |z 1| ≤ t * |cos θ|` with `z ∈ closedBall 0 t`). -/
def singleTurnBranchRel (t : ℝ) : Set ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) :=
  {p | p.2 0 * cos p.1.1 + p.2 1 * sin p.1.1 = p.1.2 ∧
    |p.1.2| + |p.2 1| ≤ t * |cos p.1.1| ∧
    p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t}

theorem singleTurnBranchRel_def (t : ℝ) :
    singleTurnBranchRel t =
      {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
        p.2 0 * cos p.1.1 + p.2 1 * sin p.1.1 = p.1.2 ∧
        |p.1.2| + |p.2 1| ≤ t * |cos p.1.1| ∧
        p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t} := by
  unfold singleTurnBranchRel; rfl

theorem isClosed_singleTurnBranchRel (t : ℝ) : IsClosed (singleTurnBranchRel t) := by
  have h1 : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      p.2 0 * cos p.1.1 + p.2 1 * sin p.1.1 = p.1.2} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      |p.1.2| + |p.2 1| ≤ t * |cos p.1.1|} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t} :=
    Metric.isClosed_closedBall.preimage continuous_snd
  exact h1.inter (h2.inter h3)

/-- The genuine spatial 1-turn reachable set along branch lines of `μ_L` from the origin
within budget `t ≥ 0` on `EuclideanSpace ℝ (Fin 2)`. -/
def singleTurnBranchReachableSet (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {z | ∃ q ∈ singleTurnBox t, 1 ≤ μ_L {q} ∧ (q, z) ∈ singleTurnBranchRel t}

theorem singleTurnBranchReachableSet_def (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    singleTurnBranchReachableSet t μ_L =
      {z | ∃ q ∈ singleTurnBox t, 1 ≤ μ_L {q} ∧ (q, z) ∈ singleTurnBranchRel t} := by
  unfold singleTurnBranchReachableSet; rfl

theorem singleTurnBranchReachableSet_subset_closedBall (t : ℝ) (μ_L : Measure (ℝ × ℝ)) :
    singleTurnBranchReachableSet t μ_L ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  rintro z ⟨q, _, _, hrel⟩
  exact hrel.2.2

private theorem sin_sub_ne_zero_of_mem_Ico {θ₁ θ₂ : ℝ}
    (h1 : θ₁ ∈ Ico 0 π) (h2 : θ₂ ∈ Ico 0 π) (hne : θ₁ ≠ θ₂) :
    sin (θ₂ - θ₁) ≠ 0 := by
  intro hsin
  rw [sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hlt1 : -π < θ₂ - θ₁ := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hlt2 : θ₂ - θ₁ < π := by linarith [h1.1, h1.2, h2.1, h2.2]
  have hkl : (-1 : ℝ) < k := by nlinarith [pi_pos]
  have hku : (k : ℝ) < 1 := by nlinarith [pi_pos]
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hkl
    have : k < (1 : ℤ) := by exact_mod_cast hku
    omega
  rw [hk0, Int.cast_zero, zero_mul] at hk
  exact hne (by linarith)

private theorem norm_planarLineParam_le_of_rel {t θ r v : ℝ} (ht : 0 ≤ t)
    (hcos : cos θ ≠ 0) (hrel : |r| + |(Geometry.planarLineParam θ r v) 1| ≤ t * |cos θ|) :
    Geometry.planarLineParam θ r v ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t := by
  rw [Metric.mem_closedBall, dist_zero_right]
  let z := Geometry.planarLineParam θ r v
  have hz_mem : z ∈ Geometry.planarLineCarrier θ r :=
    (Geometry.planarLineCarrier_eq_range θ r).symm ▸ ⟨v, rfl⟩
  have hlin : z 0 * cos θ + z 1 * sin θ = r := Geometry.mem_planarLineCarrier_iff.mp hz_mem
  have hsq : ‖z‖ ^ 2 * cos θ ^ 2 = r ^ 2 + z 1 ^ 2 - 2 * r * z 1 * sin θ := by
    have hnorm : ‖z‖ ^ 2 = z 0 ^ 2 + z 1 ^ 2 := by
      have h0 : ‖z‖ = √(z 0 ^ 2 + z 1 ^ 2) := by
        rw [EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      rw [h0, Real.sq_sqrt (by positivity)]
    have hz0c : z 0 * cos θ = r - z 1 * sin θ := by linarith
    have hsc : cos θ ^ 2 + sin θ ^ 2 = 1 := cos_sq_add_sin_sq θ
    calc
      ‖z‖ ^ 2 * cos θ ^ 2 = (z 0 * cos θ) ^ 2 + z 1 ^ 2 * cos θ ^ 2 := by
        rw [hnorm]; ring
      _ = (r - z 1 * sin θ) ^ 2 + z 1 ^ 2 * (1 - sin θ ^ 2) := by
        rw [hz0c, show cos θ ^ 2 = 1 - sin θ ^ 2 by linarith]
      _ = r ^ 2 + z 1 ^ 2 - 2 * r * z 1 * sin θ := by ring
  have hle_rhs : r ^ 2 + z 1 ^ 2 - 2 * r * z 1 * sin θ ≤ (|r| + |z 1|) ^ 2 := by
    have h1 : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
    have h2 : z 1 ^ 2 = |z 1| ^ 2 := (sq_abs (z 1)).symm
    have hab : |r * z 1 * sin θ| ≤ |r| * |z 1| := by
      calc
        |r * z 1 * sin θ| = |r| * |z 1| * |sin θ| := by simp [abs_mul]
        _ ≤ |r| * |z 1| * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one θ) (by positivity)
        _ = |r| * |z 1| := mul_one _
    have hneg : -(|r| * |z 1|) ≤ r * z 1 * sin θ := (abs_le.mp hab).1
    nlinarith [h1, h2, hneg]
  have hsq_le : (|r| + |z 1|) ^ 2 ≤ (t * |cos θ|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hrel 2
  have hmul_le : ‖z‖ ^ 2 * cos θ ^ 2 ≤ t ^ 2 * cos θ ^ 2 := by
    calc
      ‖z‖ ^ 2 * cos θ ^ 2 = r ^ 2 + z 1 ^ 2 - 2 * r * z 1 * sin θ := hsq
      _ ≤ (|r| + |z 1|) ^ 2 := hle_rhs
      _ ≤ (t * |cos θ|) ^ 2 := hsq_le
      _ = t ^ 2 * cos θ ^ 2 := by rw [mul_pow, sq_abs]
  have hcos2 : 0 < cos θ ^ 2 := sq_pos_of_ne_zero hcos
  have hnorm2 : ‖z‖ ^ 2 ≤ t ^ 2 := le_of_mul_le_mul_right hmul_le hcos2
  simpa [sq_le_sq, abs_of_nonneg (norm_nonneg z), abs_of_nonneg ht] using hnorm2

/-- Exact 1D chord length of `singleTurnBranchReachableSet t μ_L` along every non-horizontal atom
`q = (θ, r)` of `μ_L`. -/
theorem planarChordLengthENN_singleTurnBranchReachableSet {t : ℝ} (ht : 0 ≤ t)
    {μ_L : Measure (ℝ × ℝ)} (hint : μ_L.IsIntegerValued)
    (hsupp : μ_L ((Ico 0 π)ᶜ ×ˢ univ) = 0) (hfin : μ_L (singleTurnBox t) < ∞)
    {q : ℝ × ℝ} (hq_mem : q ∈ μ_L.positiveSingletons)
    (hq_angle : q.1 ∈ Ico 0 π) (hq_cos : cos q.1 ≠ 0) :
    Geometry.planarChordLengthENN (singleTurnBranchReachableSet t μ_L) q.1 q.2 =
      ENNReal.ofReal (2 * max 0 (t - |xAxisIntersectionCoord q.1 q.2|)) := by
  rw [Geometry.planarChordLengthENN_def]
  let B := singleTurnBranchReachableSet t μ_L
  let S_self : Set ℝ :=
    {v : ℝ | q ∈ singleTurnBox t ∧ 1 ≤ μ_L {q} ∧
      (q, Geometry.planarLineParam q.1 q.2 v) ∈ singleTurnBranchRel t}
  let S_other : Set ℝ :=
    {v : ℝ | ∃ q' ∈ μ_L.positiveSingletons ∩ singleTurnBox t,
      q' ≠ q ∧ (q', Geometry.planarLineParam q.1 q.2 v) ∈ singleTurnBranchRel t}
  have hsub1 : S_self ⊆ (Geometry.planarLineParam q.1 q.2) ⁻¹' B := by
    rintro v ⟨hqK, hq1, hrel⟩
    exact ⟨q, hqK, hq1, hrel⟩
  have hsub2 : (Geometry.planarLineParam q.1 q.2) ⁻¹' B ⊆ S_self ∪ S_other := by
    rintro v ⟨q', hq'K, hq'1, hrel⟩
    by_cases hqq' : q' = q
    · left
      subst hqq'
      exact ⟨hq'K, hq'1, hrel⟩
    · right
      have hpos : q' ∈ μ_L.positiveSingletons := by
        rw [Measure.mem_positiveSingletons_iff]
        intro h0
        rw [h0] at hq'1
        exact absurd hq'1 (by norm_num)
      exact ⟨q', ⟨hpos, hq'K⟩, hqq', hrel⟩
  have hother_null : volume S_other = 0 := by
    have hF := positiveSingletons_inter_finite_of_lt_top hint hfin
    let F_fin := hF.toFinset
    have hcov : S_other ⊆ ⋃ q' ∈ (F_fin : Set (ℝ × ℝ)),
        {v : ℝ | q' ≠ q ∧ (q', Geometry.planarLineParam q.1 q.2 v) ∈ singleTurnBranchRel t} := by
      rintro v ⟨q', hq'mem, hne, hrel⟩
      refine mem_iUnion₂.mpr ⟨q', hF.mem_toFinset.mpr hq'mem, hne, hrel⟩
    refine measure_mono_null hcov ?_
    rw [measure_biUnion_null_iff F_fin.countable_toSet]
    intro q' hq'F
    have hq'mem : q' ∈ μ_L.positiveSingletons ∩ singleTurnBox t := hF.mem_toFinset.mp hq'F
    have hq'_ang : q'.1 ∈ Ico 0 π := by
      by_contra hnot
      have h1 : 1 ≤ μ_L {q'} :=
        hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq'mem.1)
      have hsub : ({q'} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
        singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
      have hle := h1.trans ((measure_mono hsub).trans hsupp.le)
      exact absurd hle (by norm_num)
    have hsubsing :
        {v : ℝ | q' ≠ q ∧
          (q', Geometry.planarLineParam q.1 q.2 v) ∈ singleTurnBranchRel t}.Subsingleton := by
      intro v₁ hv₁ v₂ hv₂
      have hne : q' ≠ q := hv₁.1
      have hang_ne : q'.1 ≠ q.1 := by
        intro heq
        have hz1 : Geometry.planarLineParam q.1 q.2 v₁ ∈ Geometry.planarLineCarrier q.1 q.2 :=
          (Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v₁, rfl⟩
        have hlin1 := Geometry.mem_planarLineCarrier_iff.mp hz1
        have hlin1' := hv₁.2.1
        rw [heq] at hlin1'
        exact hne (Prod.ext heq (by linarith))
      have hsin : sin (q'.1 - q.1) ≠ 0 := sin_sub_ne_zero_of_mem_Ico hq_angle hq'_ang hang_ne.symm
      have hz1 : Geometry.planarLineParam q.1 q.2 v₁ ∈
          Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q'.1 q'.2 :=
        ⟨(Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v₁, rfl⟩,
         Geometry.mem_planarLineCarrier_iff.mpr hv₁.2.1⟩
      have hz2 : Geometry.planarLineParam q.1 q.2 v₂ ∈
          Geometry.planarLineCarrier q.1 q.2 ∩ Geometry.planarLineCarrier q'.1 q'.2 :=
        ⟨(Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v₂, rfl⟩,
         Geometry.mem_planarLineCarrier_iff.mpr hv₂.2.1⟩
      rw [planarLineCarrier_inter_eq_singleton hsin, mem_singleton_iff] at hz1 hz2
      exact (Geometry.isometry_planarLineParam q.1 q.2).injective (hz1.trans hz2.symm)
    exact hsubsing.measure_zero volume
  have hvol_eq : volume ((Geometry.planarLineParam q.1 q.2) ⁻¹' B) = volume S_self := by
    refine le_antisymm ?_ (measure_mono hsub1)
    calc
      volume ((Geometry.planarLineParam q.1 q.2) ⁻¹' B) ≤ volume (S_self ∪ S_other) :=
        measure_mono hsub2
      _ ≤ volume S_self + volume S_other := measure_union_le _ _
      _ = volume S_self := by rw [hother_null, add_zero]
  rw [hvol_eq]
  have hq1 : 1 ≤ μ_L {q} := hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp hq_mem)
  by_cases hst : |xAxisIntersectionCoord q.1 q.2| ≤ t
  · have hqK : q ∈ singleTurnBox t := by
      refine ⟨⟨hq_angle.1, le_of_lt hq_angle.2⟩, abs_le.mp ?_⟩
      have hst' : |q.2 / cos q.1| ≤ t := by rwa [← xAxisIntersectionCoord_def]
      calc
        |q.2| = |cos q.1| * |q.2 / cos q.1| := by
          rw [← abs_mul, mul_div_cancel₀ _ hq_cos]
        _ ≤ 1 * t := mul_le_mul (abs_cos_le_one q.1) hst' (abs_nonneg _) zero_le_one
        _ = t := one_mul t
    let c : ℝ := -q.2 * tan q.1
    let R : ℝ := t - |xAxisIntersectionCoord q.1 q.2|
    have hR : 0 ≤ R := sub_nonneg.mpr hst
    have hc_def : c = -q.2 * (sin q.1 / cos q.1) := by dsimp [c]; rw [tan_eq_sin_div_cos]
    have hR_def : R = t - |q.2| / |cos q.1| := by
      dsimp [R]; rw [xAxisIntersectionCoord_def, abs_div]
    have hset : S_self = Icc (c - R) (c + R) := by
      ext v
      simp only [S_self, mem_ofPred_eq, mem_Icc, hqK, hq1, true_and]
      constructor
      · intro hrel
        have hy : (Geometry.planarLineParam q.1 q.2 v) 1 = cos q.1 * (v - c) := by
          rw [Geometry.planarLineParam_apply_one, hc_def]
          field_simp [hq_cos]
          ring
        have habs_le : |q.2| + |cos q.1| * |v - c| ≤ t * |cos q.1| := by
          have := hrel.2.1
          rwa [hy, abs_mul] at this
        have hvc : |v - c| ≤ R := by
          have hcos_pos : 0 < |cos q.1| := abs_pos.mpr hq_cos
          rw [hR_def, le_sub_iff_add_le']
          calc
            |q.2| / |cos q.1| + |v - c| = (|q.2| + |cos q.1| * |v - c|) / |cos q.1| := by
              field_simp [ne_of_gt hcos_pos]
            _ ≤ (t * |cos q.1|) / |cos q.1| := div_le_div_of_nonneg_right habs_le hcos_pos.le
            _ = t := mul_div_cancel_right₀ t (ne_of_gt hcos_pos)
        exact ⟨by linarith [(abs_le.mp hvc).1], by linarith [(abs_le.mp hvc).2]⟩
      · intro hv
        have hy : (Geometry.planarLineParam q.1 q.2 v) 1 = cos q.1 * (v - c) := by
          rw [Geometry.planarLineParam_apply_one, hc_def]
          field_simp [hq_cos]
          ring
        have hvc : |v - c| ≤ R := abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
        have hcos_pos : 0 < |cos q.1| := abs_pos.mpr hq_cos
        have hrel_abs : |q.2| + |(Geometry.planarLineParam q.1 q.2 v) 1| ≤ t * |cos q.1| := by
          rw [hy, abs_mul]
          have hdiv : |q.2| / |cos q.1| + |v - c| ≤ t := by
            rw [hR_def] at hvc
            linarith
          calc
            |q.2| + |cos q.1| * |v - c| = |cos q.1| * (|q.2| / |cos q.1| + |v - c|) := by
              field_simp [ne_of_gt hcos_pos]
            _ ≤ |cos q.1| * t := mul_le_mul_of_nonneg_left hdiv hcos_pos.le
            _ = t * |cos q.1| := mul_comm _ _
        have hlin : (Geometry.planarLineParam q.1 q.2 v) 0 * cos q.1 +
            (Geometry.planarLineParam q.1 q.2 v) 1 * sin q.1 = q.2 :=
          Geometry.mem_planarLineCarrier_iff.mp
            ((Geometry.planarLineCarrier_eq_range q.1 q.2).symm ▸ ⟨v, rfl⟩)
        exact ⟨hlin, hrel_abs, norm_planarLineParam_le_of_rel ht hq_cos hrel_abs⟩
    rw [hset, Real.volume_Icc, max_eq_right hR]
    congr 1
    ring
  · have hlt : t < |xAxisIntersectionCoord q.1 q.2| := lt_of_not_ge hst
    have hempty : S_self = ∅ := by
      ext v
      simp only [S_self, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨_, _, hrel⟩
      have hcos_pos : 0 < |cos q.1| := abs_pos.mpr hq_cos
      have h1 : |q.2| ≤ t * |cos q.1| := by
        linarith [hrel.2.1, abs_nonneg ((Geometry.planarLineParam q.1 q.2 v) 1)]
      have h2 : |xAxisIntersectionCoord q.1 q.2| ≤ t := by
        rw [xAxisIntersectionCoord_def, abs_div, div_le_iff₀ hcos_pos]
        exact h1
      linarith
    rw [hempty, measure_empty, max_eq_left (sub_nonpos.mpr hlt.le), mul_zero, ENNReal.ofReal_zero]

private theorem exists_singleTurnBranchWitness {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam : ℝ} {Φ_L : Ω → Measure (ℝ × ℝ)}
    (hPLP : IsPlanarPoissonLineProcess P Φ_L lam) (mu t : ℝ) :
    ∃ E : Set (Measure (ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)),
      MeasurableSet E ∧
      E ⊆ univ ×ˢ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t ∧
      (∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω)
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t) < ∞) ∧
      (∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞) ∧
      (∀ᵐ ω ∂P, singleTurnBranchReachableSet t (Φ_L ω) = {z | (Φ_L ω, z) ∈ E}) := by
  obtain ⟨E_raw, hE_raw, hE_iff⟩ :=
    exists_measurableSet_compactClosedWitness (isCompact_singleTurnBox t)
      (isClosed_singleTurnBranchRel t)
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  let E := E_raw ∩ (univ ×ˢ B)
  have hE : MeasurableSet E := hE_raw.inter (MeasurableSet.univ.prod hB)
  have hEB : E ⊆ univ ×ˢ B := inter_subset_right
  have hfin_B : ∀ᵐ ω ∂P, plcpDirectedMeasure mu (Φ_L ω) B < ∞ :=
    plcpDirectedMeasure_closedBall_lt_top mu hPLP t
  have hfin_box : ∀ᵐ ω ∂P, Φ_L ω (singleTurnBox t) < ∞ := by
    obtain ⟨n, hn⟩ := exists_nat_ge t
    filter_upwards [hPLP.ae_isSimple_full] with ω hω
    have hsub : singleTurnBox t ⊆ Icc 0 π ×ˢ Icc (-(n : ℝ)) n :=
      prod_mono le_rfl (Icc_subset_Icc (by linarith) hn)
    exact (measure_mono hsub).trans_lt (hω.2.2.2.2.2 n)
  have hae_set : ∀ᵐ ω ∂P,
      singleTurnBranchReachableSet t (Φ_L ω) = {z | (Φ_L ω, z) ∈ E} := by
    filter_upwards [hfin_box] with ω hω
    ext z
    constructor
    · intro hz
      refine ⟨(hE_iff (Φ_L ω) z hω).mpr hz, ?_⟩
      exact ⟨mem_univ _, singleTurnBranchReachableSet_subset_closedBall t (Φ_L ω) hz⟩
    · rintro ⟨hz1, _⟩
      exact (hE_iff (Φ_L ω) z hω).mp hz1
  exact ⟨E, hE, hEB, hfin_B, hfin_box, hae_set⟩

/-- **Theorem 3.1 (Spatial Survival Function, $\mu > 0$)** (`arXiv:2411.16441v3`, Section 3,
`thm:typical-point-law`, eq. `eq:SP`): On any genuine spatial PLCP
`IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x` with $\mu > 0$ and $t \ge 0$, the survival
probability $\mathbb{P}(D_{\mathrm{P}} > t)$ of the 2D 1-turn reachable set equals
`typicalPointSurvival lam mu t`. -/
theorem theorem3_1_typicalPoint_survival {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0}) =
      typicalPointSurvival lam mu t := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  obtain ⟨E, hE, hEB, hfin_B, hfin_box, hae_set⟩ :=
    exists_singleTurnBranchWitness h.isPlanarPoissonLineProcess mu t
  have hae_inter :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0}) := by
    filter_upwards [hae_set] with ω hω
    simp [hω]
  rw [measureReal_congr hae_inter,
    indepFun_void_randomSet_xAxis h.isDirectedPoisson h.indepFun
      hB hfin_B hE hEB (-t) t,
    h.isLinePointProcess.void_prob_symmetric ht]
  have hvoid_E :
      P {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} =
        ∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E}) : ℝ≥0∞)
          ∂P :=
    h.isDirectedPoisson.voidProb_randomSet_eq hB hfin_B hE hEB
  let g : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (2 * mu * max 0 (t - |s|))
  have hg_meas : Measurable g := by fun_prop
  have hcoord_meas : Measurable (fun q : ℝ × ℝ ↦ xAxisIntersectionCoord q.1 q.2) :=
    measurable_xAxisIntersectionCoord
  have hnull_0_pi : ∀ᵐ ω ∂P, Φ_L ω ({(0 : ℝ)} ×ˢ univ) = 0 ∧ Φ_L ω ({π} ×ˢ univ) = 0 := by
    have h0 := h.isPlanarPoissonLineProcess.ae_null_set_zero
      ((measurableSet_singleton 0).prod MeasurableSet.univ) (by
        rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod]; simp)
    have hpi := h.isPlanarPoissonLineProcess.ae_null_set_zero
      ((measurableSet_singleton π).prod MeasurableSet.univ) (by
        rw [def1PlpIntensity_def, smul_apply, smul_eq_mul, Measure.prod_prod]; simp)
    exact h0.and hpi
  have hae_plcp : ∀ᵐ ω ∂P,
      plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E} =
        ∫⁻ s : ℝ, g s ∂((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2)) := by
    filter_upwards [hae_set, hfin_box, h.isPlanarPoissonLineProcess.ae_isSimple_full,
      hnull_0_pi] with ω hω_set hω_box hsimp h0pi
    rcases hsimp with ⟨hint, hsig, hle1, hsupp, hpi2, _⟩
    have hmeas_E : MeasurableSet {z | (Φ_L ω, z) ∈ E} := measurable_prodMk_left hE
    rw [plcpDirectedMeasure_apply mu (Φ_L ω) hmeas_E,
      lintegral_map hg_meas hcoord_meas,
      lintegral_eq_tsum_of_isSimple hint hle1 (Geometry.measurable_planarChordLengthENN hmeas_E),
      show (fun a : ℝ × ℝ ↦ g (xAxisIntersectionCoord a.1 a.2)) =
          g ∘ (fun q : ℝ × ℝ ↦ xAxisIntersectionCoord q.1 q.2) from rfl,
      lintegral_eq_tsum_of_isSimple hint hle1 (hg_meas.comp hcoord_meas),
      ← ENNReal.tsum_mul_left]
    simp_rw [← hω_set]
    refine tsum_congr fun q ↦ ?_
    have h1q : 1 ≤ Φ_L ω {(q : ℝ × ℝ)} :=
      hint.one_le_apply ((Measure.mem_positiveSingletons_iff _ _).mp q.2)
    have hq_ang : (q : ℝ × ℝ).1 ∈ Ico 0 π := by
      by_contra hnot
      have hsub : ({(q : ℝ × ℝ)} : Set (ℝ × ℝ)) ⊆ (Ico 0 π)ᶜ ×ˢ univ :=
        singleton_subset_iff.mpr ⟨hnot, mem_univ _⟩
      exact absurd (h1q.trans ((measure_mono hsub).trans hsupp.le)) (by norm_num)
    have hq_ne : (q : ℝ × ℝ).1 ≠ π / 2 := by
      intro heq
      have hsub : ({(q : ℝ × ℝ)} : Set (ℝ × ℝ)) ⊆ {π / 2} ×ˢ univ :=
        singleton_subset_iff.mpr ⟨heq, mem_univ _⟩
      exact absurd (h1q.trans ((measure_mono hsub).trans hpi2.le)) (by norm_num)
    have hq_cos : cos (q : ℝ × ℝ).1 ≠ 0 := by
      intro hc
      rcases cos_eq_zero_iff.mp hc with ⟨k, hk⟩
      have hlt1 : (-1 : ℝ) < k := by nlinarith [hq_ang.1, pi_pos]
      have hku : (k : ℝ) < 1 := by nlinarith [hq_ang.2, pi_pos]
      have hk0 : k = 0 := by
        have : (-1 : ℤ) < k := by exact_mod_cast hlt1
        have : k < (1 : ℤ) := by exact_mod_cast hku
        omega
      rw [hk0, Int.cast_zero] at hk
      exact hq_ne (by linarith)
    rw [planarChordLengthENN_singleTurnBranchReachableSet ht hint hsupp hω_box q.2 hq_ang hq_cos]
    dsimp only [Function.comp_apply, g]
    rw [← ENNReal.ofReal_mul hmu.le]
    congr 1
    ring
  have hPRM_x := isPoissonRandomMeasure_xAxisIntersectionCoord h.isPlanarPoissonLineProcess
  have hlap := hPRM_x.laplaceFunctional_eq_expNeg hg_meas
  rw [Measure.laplaceFunctional_def] at hlap
  have hcongr_int :
      (∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E}) : ℝ≥0∞)
          ∂P) =
        (ENNReal.expNeg
          (∫⁻ s : ℝ, 1 - (ENNReal.expNeg (g s) : ℝ≥0∞)
            ∂(ENNReal.ofReal (2 * lam) • (volume : Measure ℝ))) : ℝ≥0∞) := by
    calc
      (∫⁻ ω, (ENNReal.expNeg (plcpDirectedMeasure mu (Φ_L ω) {z | (Φ_L ω, z) ∈ E}) : ℝ≥0∞)
            ∂P) =
          ∫⁻ ω, (ENNReal.expNeg
            (∫⁻ s : ℝ, g s ∂((Φ_L ω).map (fun q ↦ xAxisIntersectionCoord q.1 q.2))) : ℝ≥0∞)
              ∂P := by
        refine lintegral_congr_ae (hae_plcp.mono fun ω hω ↦ ?_)
        dsimp only
        rw [hω]
      _ = (ENNReal.expNeg
            (∫⁻ s : ℝ, 1 - (ENNReal.expNeg (g s) : ℝ≥0∞)
              ∂(ENNReal.ofReal (2 * lam) • (volume : Measure ℝ))) : ℝ≥0∞) := hlap
  have h1D_int :
      (∫⁻ s : ℝ, 1 - (ENNReal.expNeg (g s) : ℝ≥0∞)
          ∂(ENNReal.ofReal (2 * lam) • (volume : Measure ℝ))) =
        ENNReal.ofReal (4 * lam * t - (2 * lam / mu) * (1 - exp (-2 * mu * t))) := by
    have hm_int : Measurable fun s : ℝ ↦ 1 - (ENNReal.expNeg (g s) : ℝ≥0∞) := by fun_prop
    rw [lintegral_smul_measure]
    have hsplit_zero :
        (∫⁻ s : ℝ, 1 - (ENNReal.expNeg (g s) : ℝ≥0∞) ∂volume) =
          ∫⁻ s in Icc (-t) t, 1 - (ENNReal.expNeg (g s) : ℝ≥0∞) := by
      rw [← lintegral_indicator measurableSet_Icc]
      refine lintegral_congr fun s ↦ ?_
      by_cases hs : s ∈ Icc (-t) t
      · simp [hs]
      · have hgt : t < |s| := by
          rw [mem_Icc, not_and_or, not_le, not_le] at hs
          rcases hs with h1 | h2
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs s)
          · exact lt_of_lt_of_le h2 (le_abs_self s)
        have hg0 : g s = 0 := by
          dsimp [g]
          rw [max_eq_left (sub_nonpos.mpr hgt.le), mul_zero, ENNReal.ofReal_zero]
        simp [hs, hg0]
    rw [hsplit_zero]
    let φ : ℝ → ℝ := fun s ↦ 1 - exp (-2 * mu * (t - |s|))
    have hφ_eq :
        EqOn (fun s ↦ 1 - (ENNReal.expNeg (g s) : ℝ≥0∞)) (fun s ↦ ENNReal.ofReal (φ s))
          (Icc (-t) t) := by
      intro s hs
      have hst : |s| ≤ t := abs_le.mpr hs
      have hts : 0 ≤ t - |s| := sub_nonneg.mpr hst
      have hg_eq : g s = (((2 * mu * (t - |s|)).toNNReal : ℝ≥0) : ℝ≥0∞) := by
        dsimp [g]
        rw [max_eq_right hts, ENNReal.ofReal]
      dsimp only
      rw [hg_eq, ENNReal.expNeg_coe, Real.coe_toNNReal _ (by positivity)]
      have harg : -(2 * mu * (t - |s|)) = -2 * mu * (t - |s|) := by ring
      rw [harg]
      have h1_sub : (1 : ℝ≥0∞) - ENNReal.ofReal (exp (-2 * mu * (t - |s|))) =
          ENNReal.ofReal (1 - exp (-2 * mu * (t - |s|))) := by
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ (exp_pos _).le]
      simpa [φ, ENNReal.ofReal] using h1_sub
    rw [setLIntegral_congr_fun measurableSet_Icc hφ_eq]
    have hφ_int : IntegrableOn φ (Icc (-t) t) volume :=
      Continuous.integrableOn_Icc (by unfold φ; fun_prop)
    have hφ_nn : ∀ᵐ s ∂volume.restrict (Icc (-t) t), 0 ≤ φ s := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hst : |s| ≤ t := abs_le.mpr hs
      have hexp_le : exp (-2 * mu * (t - |s|)) ≤ 1 :=
        exp_le_one_iff.mpr (by nlinarith [sub_nonneg.mpr hst])
      dsimp [φ]; linarith
    rw [← ofReal_integral_eq_lintegral_ofReal hφ_int hφ_nn,
      Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le (by linarith)]
    have hint1 : IntervalIntegrable φ volume (-t) 0 :=
      Continuous.intervalIntegrable (by unfold φ; fun_prop) (-t) 0
    have hint2 : IntervalIntegrable φ volume 0 t :=
      Continuous.intervalIntegrable (by unfold φ; fun_prop) 0 t
    have hsplit_int :
        (∫ s in (-t)..t, φ s) = (∫ s in (-t)..0, φ s) + ∫ s in (0 : ℝ)..t, φ s :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hneg_side :
        (∫ s in (-t)..0, φ s) = ∫ s in (0 : ℝ)..t, (1 - exp (-2 * mu * (t - s))) := by
      have h1 : (∫ s in (-t)..0, φ s) = ∫ s in (-t)..0, (1 - exp (-2 * mu * (t - (-s)))) := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le (by linarith)] at hs
        dsimp [φ]
        rw [abs_of_nonpos hs.2]
      rw [h1, intervalIntegral.integral_comp_neg (a := -t) (b := 0)
        (fun s ↦ 1 - exp (-2 * mu * (t - s)))]
      simp
    have hpos_side :
        (∫ s in (0 : ℝ)..t, φ s) = ∫ s in (0 : ℝ)..t, (1 - exp (-2 * mu * (t - s))) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le ht] at hs
      dsimp [φ]
      rw [abs_of_nonneg hs.1]
    have hhalf_eval :
        (∫ s in (0 : ℝ)..t, (1 - exp (-2 * mu * (t - s)))) =
          t - (1 - exp (-(2 * mu * t))) / (2 * mu) := by
      have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t := intervalIntegrable_const
      have hi2 : IntervalIntegrable (fun s : ℝ ↦ exp (-2 * mu * (t - s))) volume 0 t :=
        Continuous.intervalIntegrable (by fun_prop) 0 t
      have heq_exp :
          (fun s : ℝ ↦ exp (-2 * mu * (t - s))) = fun s ↦ exp (-(2 * mu * (t - s))) := by
        funext s; ring_nf
      rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const, sub_zero,
        smul_eq_mul, mul_one, heq_exp, integral_exp_neg_two_mu_sub (ne_of_gt hmu)]
    have hfull_eval :
        (∫ s in (-t)..t, φ s) = 2 * (t - (1 - exp (-(2 * mu * t))) / (2 * mu)) := by
      rw [hsplit_int, hneg_side, hpos_side, hhalf_eval]
      ring
    rw [hfull_eval, smul_eq_mul, ← ENNReal.ofReal_mul (by linarith [h.lam_nonneg])]
    congr 1
    have harg : -(2 * mu * t) = -2 * mu * t := by ring
    rw [harg]
    field_simp [ne_of_gt hmu]
    ring
  have hreal_void :
      P.real {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} =
        exp (-4 * lam * t + (2 * lam / mu) * (1 - exp (-2 * mu * t))) := by
    rw [Measure.real, hvoid_E, hcongr_int, h1D_int]
    set X : ℝ := 4 * lam * t - (2 * lam / mu) * (1 - exp (-2 * mu * t))
    have hX_nn : 0 ≤ X := by
      have h1 : 1 - 2 * mu * t ≤ exp (-2 * mu * t) := by
        have := add_one_le_exp (-2 * mu * t); linarith
      have h2 : 1 - exp (-2 * mu * t) ≤ 2 * mu * t := by linarith
      have h3 : (2 * lam / mu) * (1 - exp (-2 * mu * t)) ≤ (2 * lam / mu) * (2 * mu * t) :=
        mul_le_mul_of_nonneg_left h2 (div_nonneg (by linarith [h.lam_nonneg]) hmu.le)
      have h4 : (2 * lam / mu) * (2 * mu * t) = 4 * lam * t := by
        field_simp [ne_of_gt hmu]
        ring
      dsimp [X]; linarith
    have hofReal : ENNReal.ofReal X = ((X.toNNReal : ℝ≥0) : ℝ≥0∞) := rfl
    rw [hofReal, ENNReal.expNeg_coe, ENNReal.coe_toReal, Real.coe_toNNReal _ (exp_pos _).le,
      Real.coe_toNNReal _ hX_nn]
    congr 1
    dsimp [X]; ring
  rw [hreal_void, typicalPointSurvival_of_ne_zero hmu.ne', ← Real.exp_add]
  congr 1
  ring

/-- **Theorem 3.1 ($\mu = 0$ Edge Case)**: When point intensity vanishes ($\mu = 0$), the 1-turn
spatial reachable set is almost surely void (`P.real = 1 = typicalPointSurvival lam 0 t`). -/
theorem theorem3_1_typicalPoint_survival_mu_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam 0 Φ_L Φ_branches Φ_x) (ht : 0 ≤ t) :
    P.real ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
        {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0}) = 1 := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  obtain ⟨E, hE, hEB, hfin_B, _, hae_set⟩ :=
    exists_singleTurnBranchWitness h.isPlanarPoissonLineProcess 0 t
  have hae_inter :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0}) := by
    filter_upwards [hae_set] with ω hω
    simp [hω]
  rw [measureReal_congr hae_inter,
    indepFun_void_randomSet_xAxis h.isDirectedPoisson h.indepFun
      hB hfin_B hE hEB (-t) t,
    h.isLinePointProcess.void_prob_symmetric ht]
  have hvoid_E :
      P {ω | Φ_branches ω {z | (Φ_L ω, z) ∈ E} = 0} = 1 := by
    rw [h.isDirectedPoisson.voidProb_randomSet_eq hB hfin_B hE hEB]
    have h0 : ∀ ω, plcpDirectedMeasure 0 (Φ_L ω) {z | (Φ_L ω, z) ∈ E} = 0 := by
      intro ω
      rw [show {z | (Φ_L ω, z) ∈ E} = Prod.mk (Φ_L ω) ⁻¹' E from rfl,
        plcpDirectedMeasure_apply 0 (Φ_L ω) (measurable_prodMk_left hE),
        ENNReal.ofReal_zero, zero_mul]
    simp_rw [h0, ENNReal.expNeg_zero, ENNReal.coe_one, lintegral_const, measure_univ, mul_one]
  rw [Measure.real, hvoid_E]
  simp

/-- **Theorem 3.1 (Spatial Distribution Function, $\mu > 0$)** (`arXiv:2411.16441v3`, Section 3,
`thm:typical-point-law`, eq. `eq:FP`): On any genuine spatial PLCP
`IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x` with $\mu > 0$ and $t \ge 0$, the CDF
$\mathbb{P}(D_{\mathrm{P}} \le t)$ equals `typicalPointCDF lam mu t`. -/
theorem theorem3_1_typicalPoint_CDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {lam mu t : ℝ}
    {Φ_L : Ω → Measure (ℝ × ℝ)} {Φ_branches : Ω → Measure (EuclideanSpace ℝ (Fin 2))}
    {Φ_x : Ω → Measure ℝ}
    (h : IsTypicalPointPLCP P lam mu Φ_L Φ_branches Φ_x) (hmu : 0 < mu) (ht : 0 ≤ t) :
    P.real {ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) ≠ 0} =
      typicalPointCDF lam mu t := by
  have := h.isProbabilityMeasure
  let B := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) t
  have hB : MeasurableSet B := measurableSet_closedBall
  obtain ⟨E, hE, hEB, hfin_B, _, hae_set⟩ :=
    exists_singleTurnBranchWitness h.isPlanarPoissonLineProcess mu t
  let S_x : Set (Measure ℝ) := {η | η (Icc (-t) t) = 0}
  have hSx_meas : MeasurableSet S_x := (Measure.measurable_coe measurableSet_Icc)
    (measurableSet_singleton 0)
  let evalB (p : Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) : ℝ≥0∞ :=
    if p.2.restrict B univ < ∞ then (p.2.restrict B) {z | (p.1, z) ∈ E} else 0
  have hm_eval : Measurable evalB :=
    (measurable_finEval_set E hE).comp
      (measurable_fst.prodMk ((Measure.measurable_restrict_const hB).comp measurable_snd))
  let S_b : Set (Measure (ℝ × ℝ) × Measure (EuclideanSpace ℝ (Fin 2))) := {p | evalB p = 0}
  have hSb_meas : MeasurableSet S_b := hm_eval (measurableSet_singleton 0)
  let A_void : Set Ω := Φ_x ⁻¹' S_x ∩ (fun ω ↦ (Φ_L ω, Φ_branches ω)) ⁻¹' S_b
  have hA_meas : MeasurableSet A_void :=
    (h.isLinePointProcess.measurable hSx_meas).inter
      ((h.isPlanarPoissonLineProcess.measurable.prodMk h.isDirectedPoisson.measurable_left)
        hSb_meas)
  have hNB_lt : ∀ᵐ ω ∂P, Φ_branches ω B < ∞ := by
    have hlt := (h.isDirectedPoisson.isCoxProcess.restrict hB).ae_lt_top .univ (by
      filter_upwards [hfin_B] with ω hω
      simpa [Measure.restrict_apply_univ] using hω)
    filter_upwards [hlt] with ω hω
    simpa [Measure.restrict_apply_univ] using hω
  have hEx (μ_L : Measure (ℝ × ℝ)) : {z | (μ_L, z) ∈ E} ⊆ B := fun z hz ↦ (hEB hz).2
  have hEx_meas (μ_L : Measure (ℝ × ℝ)) : MeasurableSet {z | (μ_L, z) ∈ E} :=
    measurable_prodMk_left hE
  have hae_A :
      ({ω | Φ_x ω (Icc (-t) t) = 0} ∩
          {ω | Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0} : Set Ω) =ᵐ[P]
        A_void := by
    filter_upwards [hae_set, hNB_lt] with ω hω_set hω_B
    have hω' : (Φ_branches ω).restrict B univ < ∞ := by
      simpa [Measure.restrict_apply_univ] using hω_B
    have hev_b : (Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) = 0) ↔
        (evalB (Φ_L ω, Φ_branches ω) = 0) := by
      rw [hω_set]
      simp only [evalB, hω', ↓reduceIte, Measure.restrict_apply (hEx_meas (Φ_L ω)),
        inter_eq_left.mpr (hEx (Φ_L ω))]
    simp [A_void, S_x, S_b, hev_b]
  have hae_compl :
      ({ω | Φ_x ω (Icc (-t) t) ≠ 0 ∨
          Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) ≠ 0} : Set Ω) =ᵐ[P] A_voidᶜ := by
    filter_upwards [hae_A] with ω hω
    change (Φ_x ω (Icc (-t) t) ≠ 0 ∨
        Φ_branches ω (singleTurnBranchReachableSet t (Φ_L ω)) ≠ 0) ↔ ω ∉ A_void
    rw [← not_and_or]
    exact not_congr hω
  rw [measureReal_congr hae_compl, measureReal_compl hA_meas,
    show P.real univ = 1 by simp [Measure.real],
    ← measureReal_congr hae_A, theorem3_1_typicalPoint_survival h hmu ht,
    typicalPointCDF_eq_one_sub]

end Papers.arxiv_2411_16441


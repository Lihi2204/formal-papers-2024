module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paulo M. Carvalho Neto, Renato Fehlberg
   Júnior, "The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV",
   arXiv:2410.00830, https://arxiv.org/abs/2410.00830v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Integral.Prod
public import Papers.arxiv_2410_00830.Defs

/-!
# Fractional Calculus Identities, $L^p$ Boundedness, Semigroup Law, and Remark 1

Formalizes the foundational properties of the Riemann-Liouville fractional integral
$J_{t_0, t}^\alpha$ and fractional derivative $D_{t_0, t}^\alpha$ from Section 1 (lines 76–140) of
Paulo M. Carvalho Neto and Renato Fehlberg Júnior,
*The Riemann-Liouville fractional integral in Bochner-Lebesgue spaces IV* (`arXiv:2410.00830v1`):

1. **Euler Beta-Gamma Convolution Identity**:
   $$\int_s^t (t - u)^{\alpha - 1} (u - s)^{\beta - 1} \, du
     = \frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha + \beta)} (t - s)^{\alpha + \beta - 1}$$
   for $\alpha > 0$, $\beta > 0$, and $s < t$ (or $s \le t$ with $\alpha + \beta \ne 1$).
2. **Fractional Integral of Power Functions**:
   `powerProfile`, its $L^p(t_0, t_1; X)$ membership characterization, and exact evaluation of
   $J_{t_0, t}^\alpha ((s - t_0)^\gamma \cdot v)$ and $J_{t_0, t}^\alpha (\text{const } v)$.
3. **$L^p(t_0, t_1; X)$ Boundedness of $J_{t_0, t}^\alpha$** (`\cite[Theorem 3.1]{CarFe0}`):
   $\|J_{t_0, \cdot}^\alpha f\|_{L^p(t_0, t_1; X)} \le \frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)}
   \|f\|_{L^p(t_0, t_1; X)}$ for $p \in [1, \infty]$.
4. **Semigroup Property**:
   $J_{t_0, t}^\alpha (J_{t_0, \cdot}^\beta f) = J_{t_0, t}^{\alpha + \beta} f$ a.e. on
   $[t_0, t_1]$ for $f \in L^1(t_0, t_1; X)$ and pointwise whenever
   $(t - s)^{\alpha + \beta - 1} f(s)$ is integrable on $(t_0, t)$ (in particular for all
   $t \in [t_0, t_1]$ when $\alpha + \beta \ge 1$).
5. **Weak Derivatives of $J_{t_0, t}^\alpha f$ and Remark 1** (`\label{auxlatul1}`, lines 112–138).
-/

@[expose] public section

namespace Papers.arxiv_2410_00830

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {X : Type*} [NormedAddCommGroup X]

/-! ## Section 1: Power Integrals and Euler Beta-Gamma Convolution Identity -/

/-- For $-1 < r$ and $a \le b$, $s \mapsto (b - s)^r$ is integrable on $(a, b)$. -/
theorem integrableOn_Ioo_sub_rpow {a b r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s ↦ (b - s) ^ r) (Ioo a b) volume := by
  rcases lt_or_ge a b with hab | hba
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    have h :=
      (intervalIntegral.intervalIntegrable_rpow' (a := b - a) (b := b - b) hr).comp_sub_left b
    simpa using h
  · simp [Ioo_eq_empty_of_le hba]

/-- For $-1 < r$ and $a \le b$, $s \mapsto (s - a)^r$ is integrable on $(a, b)$. -/
theorem integrableOn_Ioo_rpow_sub {a b r : ℝ} (hr : -1 < r) :
    IntegrableOn (fun s ↦ (s - a) ^ r) (Ioo a b) volume := by
  rcases lt_or_ge a b with hab | hba
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
    have h :=
      (intervalIntegral.intervalIntegrable_rpow' (a := a - a) (b := b - a) hr).comp_sub_right a
    simpa using h
  · simp [Ioo_eq_empty_of_le hba]

/-- For $a < b$, $s \mapsto (s - a)^r$ is integrable on $(a, b)$ if and only if $-1 < r$. -/
theorem integrableOn_Ioo_rpow_sub_iff {a b r : ℝ} (hab : a < b) :
    IntegrableOn (fun s ↦ (s - a) ^ r) (Ioo a b) volume ↔ -1 < r := by
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le]
  have hiff := IntervalIntegrable.comp_sub_right_iff (f := fun x : ℝ ↦ x ^ r)
    (a := 0) (b := b - a) (c := a)
  simp only [zero_add, sub_add_cancel] at hiff
  rw [hiff, intervalIntegrable_iff_integrableOn_Ioo_of_le hpos.le]
  exact intervalIntegral.integrableOn_Ioo_rpow_iff hpos

/-- For $-1 < r$ and $a \le b$, $\int_a^b (b - s)^r \, ds = (b - a)^{r + 1} / (r + 1)$. -/
theorem integral_Ioo_sub_rpow {a b r : ℝ} (hab : a ≤ b) (hr : -1 < r) :
    ∫ s in Ioo a b, (b - s) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_left (fun x ↦ x ^ r) b, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow hr1, sub_zero]

/-- For $-1 < r$ and $a \le b$, $\int_a^b (s - a)^r \, ds = (b - a)^{r + 1} / (r + 1)$. -/
theorem integral_Ioo_rpow_sub {a b r : ℝ} (hab : a ≤ b) (hr : -1 < r) :
    ∫ s in Ioo a b, (s - a) ^ r = (b - a) ^ (r + 1) / (r + 1) := by
  have hr1 : r + 1 ≠ 0 := by linarith
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_comp_sub_right (fun x ↦ x ^ r) a, sub_self,
    integral_rpow (Or.inl hr), Real.zero_rpow hr1, sub_zero]

/-- The Euler Beta kernel $u \mapsto (t - u)^{\alpha - 1} (u - s)^{\beta - 1}$ is interval
integrable on $[s, t]$ for $\alpha > 0$, $\beta > 0$, and $s \le t$. -/
theorem intervalIntegrable_rpow_sub_mul_sub_rpow {α β s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hst : s ≤ t) :
    IntervalIntegrable (fun u ↦ (t - u) ^ (α - 1) * (u - s) ^ (β - 1)) volume s t := by
  rcases hst.eq_or_lt with rfl | hlt
  · exact IntervalIntegrable.refl
  · have ha : 0 < t - s := sub_pos.mpr hlt
    have hαc : 0 < ((α : ℂ)).re := by simpa using hα
    have hβc : 0 < ((β : ℂ)).re := by simpa using hβ
    have hconv := Complex.betaIntegral_convergent hβc hαc
    have hscaled : IntervalIntegrable
        (fun x : ℝ ↦ ((x / (t - s) : ℝ) : ℂ) ^ ((β : ℂ) - 1) *
          (1 - ((x / (t - s) : ℝ) : ℂ)) ^ ((α : ℂ) - 1)) volume 0 (t - s) := by
      have hm := hconv.comp_mul_right (c := (t - s)⁻¹)
      simpa [div_eq_mul_inv] using hm
    have hnorm := hscaled.norm.const_mul ((t - s) ^ (α + β - 2))
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le] at hnorm
    have h0 : IntervalIntegrable
        (fun x ↦ (t - s - x) ^ (α - 1) * x ^ (β - 1)) volume 0 (t - s) := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ha.le]
      refine hnorm.congr_fun (fun x hx ↦ ?_) measurableSet_Ioo
      dsimp only
      have hx0 : 0 < x := hx.1
      have hxa : 0 < t - s - x := sub_pos.mpr hx.2
      have hdiv0 : 0 < x / (t - s) := div_pos hx0 ha
      have hdiv1 : 0 < 1 - x / (t - s) := by
        rw [sub_pos, div_lt_one ha]
        exact hx.2
      have h1 : (1 : ℂ) - ((x / (t - s) : ℝ) : ℂ) = ((1 - x / (t - s) : ℝ) : ℂ) := by
        push_cast; ring
      rw [norm_mul, h1,
        Complex.norm_cpow_eq_rpow_re_of_pos hdiv0,
        Complex.norm_cpow_eq_rpow_re_of_pos hdiv1]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      have hsub : 1 - x / (t - s) = (t - s - x) / (t - s) := by
        rw [sub_div, div_self ha.ne']
      rw [hsub, Real.div_rpow hx0.le ha.le, Real.div_rpow hxa.le ha.le]
      have hpow : (t - s) ^ (α + β - 2) = (t - s) ^ (α - 1) * (t - s) ^ (β - 1) := by
        rw [← Real.rpow_add ha]
        congr 1
        ring
      have hne1 : (t - s) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      have hne2 : (t - s) ^ (β - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
      rw [hpow]
      field_simp
    have hshift := h0.comp_sub_right s
    simpa [sub_sub_eq_add_sub, add_sub_cancel_left] using hshift

/-- The Euler Beta kernel $u \mapsto (t - u)^{\alpha - 1} (u - s)^{\beta - 1}$ is integrable on
$(s, t)$ for $\alpha > 0$ and $\beta > 0$. -/
theorem integrableOn_Ioo_rpow_sub_mul_sub_rpow {α β s t : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun u ↦ (t - u) ^ (α - 1) * (u - s) ^ (β - 1)) (Ioo s t) volume := by
  rcases le_or_gt s t with hst | hts
  · rw [← intervalIntegrable_iff_integrableOn_Ioo_of_le hst]
    exact intervalIntegrable_rpow_sub_mul_sub_rpow hα hβ hst
  · simp [Ioo_eq_empty_of_le hts.le]

/-- **Euler Beta-Gamma Convolution Identity** (interval integral form) for $\alpha > 0$,
$\beta > 0$, and $s < t$:
$$\int_s^t (t - u)^{\alpha - 1} (u - s)^{\beta - 1} \, du
  = \frac{\Gamma(\alpha)\Gamma(\beta)}{\Gamma(\alpha + \beta)} (t - s)^{\alpha + \beta - 1}.$$ -/
theorem intervalIntegral_rpow_sub_mul_sub_rpow_of_lt {α β s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hst : s < t) :
    ∫ u in s..t, (t - u) ^ (α - 1) * (u - s) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - s) ^ (α + β - 1) := by
  have ha : 0 < t - s := sub_pos.mpr hst
  have hαc : 0 < ((α : ℂ)).re := by simpa using hα
  have hβc : 0 < ((β : ℂ)).re := by simpa using hβ
  have hscaled := Complex.betaIntegral_scaled (β : ℂ) (α : ℂ) ha
  rw [Complex.betaIntegral_eq_Gamma_mul_div _ _ hβc hαc] at hscaled
  have hshift :
      ∫ u in s..t, (t - u) ^ (α - 1) * (u - s) ^ (β - 1) =
        ∫ x in 0..(t - s), (t - s - x) ^ (α - 1) * x ^ (β - 1) := by
    have h := intervalIntegral.integral_comp_sub_right
      (fun x ↦ (t - s - x) ^ (α - 1) * x ^ (β - 1)) s (a := s) (b := t)
    simpa [sub_self, sub_sub_sub_cancel_right] using h
  rw [hshift]
  have h_ofReal_lhs :
      ((∫ x in 0..(t - s), (t - s - x) ^ (α - 1) * x ^ (β - 1) : ℝ) : ℂ) =
        ∫ x in 0..(t - s), (x : ℂ) ^ ((β : ℂ) - 1) * (((t - s : ℝ) : ℂ) - x) ^ ((α : ℂ) - 1) := by
    rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine (integral_ofReal (f := fun x : ℝ ↦ (t - s - x) ^ (α - 1) * x ^ (β - 1))).symm.trans ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hx0 : 0 ≤ x := hx.1.le
    have hxa : 0 ≤ t - s - x := (sub_pos.mpr hx.2).le
    have h1 : (β : ℂ) - 1 = ((β - 1 : ℝ) : ℂ) := by push_cast; rfl
    have h2 : (α : ℂ) - 1 = ((α - 1 : ℝ) : ℂ) := by push_cast; rfl
    have h3 : ((t - s : ℝ) : ℂ) - (x : ℂ) = ((t - s - x : ℝ) : ℂ) := by push_cast; rfl
    rw [h1, h2, h3, ← Complex.ofReal_cpow hx0, ← Complex.ofReal_cpow hxa, mul_comm,
      ← Complex.ofReal_mul]
    rfl
  have h_ofReal_rhs :
      ((t - s : ℝ) : ℂ) ^ ((β : ℂ) + (α : ℂ) - 1) *
        (Complex.Gamma (β : ℂ) * Complex.Gamma (α : ℂ) / Complex.Gamma ((β : ℂ) + (α : ℂ))) =
      ((Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - s) ^ (α + β - 1) : ℝ) : ℂ) := by
    have hexp : (β : ℂ) + (α : ℂ) - 1 = ((α + β - 1 : ℝ) : ℂ) := by push_cast; ring
    have hsum : (β : ℂ) + (α : ℂ) = ((α + β : ℝ) : ℂ) := by push_cast; ring
    rw [hexp, hsum, ← Complex.ofReal_cpow ha.le, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal]
    push_cast
    ring
  apply Complex.ofReal_injective
  rw [h_ofReal_lhs, hscaled, h_ofReal_rhs]

/-- **Euler Beta-Gamma Convolution Identity** on `Ioo s t` for $\alpha > 0$, $\beta > 0$,
and $s < t$. -/
theorem integral_Ioo_rpow_sub_mul_sub_rpow_of_lt {α β s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hst : s < t) :
    ∫ u in Ioo s t, (t - u) ^ (α - 1) * (u - s) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - s) ^ (α + β - 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hst.le,
    intervalIntegral_rpow_sub_mul_sub_rpow_of_lt hα hβ hst]

/-- **Euler Beta-Gamma Convolution Identity** on `Ioo s t` for $\alpha > 0$, $\beta > 0$,
$s \le t$, and $\alpha + \beta \ne 1$. -/
theorem integral_Ioo_rpow_sub_mul_sub_rpow {α β s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hst : s ≤ t) (hαβ : α + β ≠ 1) :
    ∫ u in Ioo s t, (t - u) ^ (α - 1) * (u - s) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - s) ^ (α + β - 1) := by
  rcases hst.eq_or_lt with rfl | hlt
  · have hne : α + β - 1 ≠ 0 := sub_ne_zero.mpr hαβ
    simp [Real.zero_rpow hne]
  · exact integral_Ioo_rpow_sub_mul_sub_rpow_of_lt hα hβ hlt

/-- **Euler Beta-Gamma Convolution Identity** (interval integral form) for $\alpha > 0$,
$\beta > 0$, $s \le t$, and $\alpha + \beta \ne 1$. -/
theorem intervalIntegral_rpow_sub_mul_sub_rpow {α β s t : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hst : s ≤ t) (hαβ : α + β ≠ 1) :
    ∫ u in s..t, (t - u) ^ (α - 1) * (u - s) ^ (β - 1) =
      Real.Gamma α * Real.Gamma β / Real.Gamma (α + β) * (t - s) ^ (α + β - 1) := by
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo,
    integral_Ioo_rpow_sub_mul_sub_rpow hα hβ hst hαβ]

/-! ## Section 2: Fractional Integral of Power Functions -/

/-- For $0 < p$, an a.e. strongly measurable function $f : \mathbb{R} \to X$ belongs to
$L^p(t_0, t_1; X)$ if and only if $t \mapsto \|f(t)\|_X^p$ is integrable on $(t_0, t_1)$. -/
theorem memBochnerLp_ofReal_iff_integrableOn_rpow {p t₀ t₁ : ℝ} (hp : 0 < p) {f : ℝ → X}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f ↔
      IntegrableOn (fun t ↦ ‖f t‖ ^ p) (Ioo t₀ t₁) volume := by
  rw [IntegrableOn, restrict_Ioo_eq_restrict_Icc, ← memLp_one_iff_integrable,
    memBochnerLp_iff, memLp_iff, memLp_iff, eLpNorm_norm_rpow f hf hp, one_mul,
    ENNReal.rpow_lt_top_iff_of_pos hp]

section PowerProfile

variable [NormedSpace ℝ X]

/-- The power profile $f(t) = (t - t_0)^\gamma \cdot v$ used across Section 1 and Theorem 7. -/
noncomputable def powerProfile (t₀ γ : ℝ) (v : X) (t : ℝ) : X :=
  (t - t₀) ^ γ • v

@[simp]
theorem powerProfile_apply (t₀ γ : ℝ) (v : X) (t : ℝ) :
    powerProfile t₀ γ v t = (t - t₀) ^ γ • v := rfl

theorem aestronglyMeasurable_powerProfile (t₀ γ : ℝ) (v : X) (μ : Measure ℝ) :
    AEStronglyMeasurable (powerProfile t₀ γ v) μ :=
  (((measurable_id.sub_const t₀).pow_const γ).aemeasurable.aestronglyMeasurable).smul_const v

/-- For $0 < p$, $t_0 \le t_1$, and $-1 < p \gamma$, `powerProfile t₀ γ v` belongs to
$L^p(t_0, t_1; X)$. -/
theorem memBochnerLp_powerProfile {p t₀ t₁ γ : ℝ} (hp : 0 < p) (hγ : -1 < p * γ) (v : X) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (powerProfile t₀ γ v) := by
  rw [memBochnerLp_ofReal_iff_integrableOn_rpow hp (aestronglyMeasurable_powerProfile t₀ γ v _)]
  have hint : IntegrableOn (fun t ↦ (t - t₀) ^ (p * γ) * ‖v‖ ^ p) (Ioo t₀ t₁) volume :=
    (integrableOn_Ioo_rpow_sub hγ).mul_const (‖v‖ ^ p)
  refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
  have ht0 : 0 < t - t₀ := sub_pos.mpr ht.1
  dsimp [powerProfile]
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le γ),
    Real.mul_rpow (Real.rpow_nonneg ht0.le γ) (norm_nonneg v),
    ← Real.rpow_mul ht0.le, mul_comm γ p]

/-- For $0 < p$, $t_0 < t_1$, and $v \ne 0$, `powerProfile t₀ γ v` belongs to $L^p(t_0, t_1; X)$
if and only if $-1 < p \gamma$. -/
theorem memBochnerLp_powerProfile_iff {p t₀ t₁ γ : ℝ} (hp : 0 < p) (ht : t₀ < t₁)
    {v : X} (hv : v ≠ 0) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (powerProfile t₀ γ v) ↔ -1 < p * γ := by
  refine ⟨fun h ↦ ?_, fun h ↦ memBochnerLp_powerProfile hp h v⟩
  rw [memBochnerLp_ofReal_iff_integrableOn_rpow hp (aestronglyMeasurable_powerProfile t₀ γ v _)]
    at h
  have hvp : ‖v‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hv) p).ne'
  have hint : IntegrableOn (fun t ↦ (t - t₀) ^ (p * γ)) (Ioo t₀ t₁) volume := by
    have hmul : IntegrableOn (fun t ↦ ‖powerProfile t₀ γ v t‖ ^ p * (‖v‖ ^ p)⁻¹)
        (Ioo t₀ t₁) volume := h.mul_const ((‖v‖ ^ p)⁻¹)
    refine hmul.congr_fun (fun t ht_mem ↦ ?_) measurableSet_Ioo
    have ht0 : 0 < t - t₀ := sub_pos.mpr ht_mem.1
    dsimp [powerProfile]
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht0.le γ),
      Real.mul_rpow (Real.rpow_nonneg ht0.le γ) (norm_nonneg v),
      ← Real.rpow_mul ht0.le, mul_comm γ p, mul_inv_cancel_right₀ hvp]
  rwa [integrableOn_Ioo_rpow_sub_iff ht] at hint

/-- For $\alpha > 0$, $\gamma > -1$, and $t_0 < t$:
$$J_{t_0, t}^\alpha (\mathrm{powerProfile}\ t_0\ \gamma\ v)(t)
  = \frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + \alpha + 1)} (t - t_0)^{\gamma + \alpha} \cdot v.$$ -/
theorem rlFractionalIntegral_powerProfile_of_lt [CompleteSpace X] {α t₀ t γ : ℝ}
    (hα : 0 < α) (hγ : -1 < γ) (ht : t₀ < t) (v : X) :
    rlFractionalIntegral α t₀ (powerProfile t₀ γ v) t =
      (Real.Gamma (γ + 1) / Real.Gamma (γ + α + 1) * (t - t₀) ^ (γ + α)) • v := by
  have hβ : 0 < γ + 1 := by linarith
  have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  rw [rlFractionalIntegral_apply]
  have hcongr :
      (∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • powerProfile t₀ γ v s) =
        (∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * (s - t₀) ^ γ) • v := by
    rw [← integral_smul_const]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    simp [powerProfile, smul_smul]
  rw [hcongr]
  have hbeta := integral_Ioo_rpow_sub_mul_sub_rpow_of_lt hα hβ ht
  have hexp1 : γ + 1 - 1 = γ := by ring
  have hexp2 : α + (γ + 1) - 1 = γ + α := by ring
  have hexp3 : α + (γ + 1) = γ + α + 1 := by ring
  rw [hexp1, hexp2, hexp3] at hbeta
  rw [hbeta, smul_smul]
  congr 1
  field_simp

/-- For $\alpha > 0$, $\gamma > -1$ with $\gamma + \alpha \ne 0$, and $t_0 \le t$:
$$J_{t_0, t}^\alpha (\mathrm{powerProfile}\ t_0\ \gamma\ v)(t)
  = \frac{\Gamma(\gamma + 1)}{\Gamma(\gamma + \alpha + 1)} (t - t_0)^{\gamma + \alpha} \cdot v.$$ -/
theorem rlFractionalIntegral_powerProfile [CompleteSpace X] {α t₀ t γ : ℝ}
    (hα : 0 < α) (hγ : -1 < γ) (hγα : γ + α ≠ 0) (ht : t₀ ≤ t) (v : X) :
    rlFractionalIntegral α t₀ (powerProfile t₀ γ v) t =
      (Real.Gamma (γ + 1) / Real.Gamma (γ + α + 1) * (t - t₀) ^ (γ + α)) • v := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hγα]
  · exact rlFractionalIntegral_powerProfile_of_lt hα hγ hlt v

/-- Fractional integral of a constant function $s \mapsto v$ for $\alpha > 0$ and $t_0 \le t$:
$$J_{t_0, t}^\alpha (\text{const } v)(t) = \frac{(t - t_0)^\alpha}{\Gamma(\alpha + 1)} \cdot v.$$ -/
theorem rlFractionalIntegral_const [CompleteSpace X] {α t₀ t : ℝ} (hα : 0 < α) (ht : t₀ ≤ t)
    (v : X) :
    rlFractionalIntegral α t₀ (fun _ ↦ v) t =
      ((t - t₀) ^ α / Real.Gamma (α + 1)) • v := by
  have h0 : (fun _ : ℝ ↦ v) = powerProfile t₀ 0 v := by
    ext s
    simp [powerProfile]
  rw [h0, rlFractionalIntegral_powerProfile hα neg_one_lt_zero (by linarith) ht v]
  simp [Real.Gamma_one, div_eq_inv_mul, mul_comm]

end PowerProfile

/-! ## Section 3: $L^p(t_0, t_1; X)$ Boundedness of $J_{t_0, t}^\alpha$ -/

section LpBoundedness

variable [NormedSpace ℝ X]

/-- The triangular domain $\{(t, s) \in \mathbb{R}^2 : t_0 < s < t\}$ is measurable. -/
theorem measurableSet_rlTriangle (t₀ : ℝ) :
    MeasurableSet { p : ℝ × ℝ | t₀ < p.2 ∧ p.2 < p.1 } :=
  (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd measurable_fst)

/-- If $f$ is a.e. strongly measurable on $[t_0, t_1]$, then $J_{t_0, \cdot}^\alpha f$ is a.e.
strongly measurable on $[t_0, t_1]$. -/
theorem aestronglyMeasurable_rlFractionalIntegral (α t₀ t₁ : ℝ) {f : ℝ → X}
    (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    AEStronglyMeasurable (rlFractionalIntegral α t₀ f) (volume.restrict (Icc t₀ t₁)) := by
  let μ := volume.restrict (Icc t₀ t₁)
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | t₀ < p.2 ∧ p.2 < p.1 }
  let G : ℝ × ℝ → X := S.indicator fun p ↦ (p.1 - p.2) ^ (α - 1) • f p.2
  have hG_meas : AEStronglyMeasurable G (μ.prod μ) := by
    have hpow : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ (α - 1)) (μ.prod μ) :=
      ((measurable_fst.sub measurable_snd).pow_const (α - 1)).aemeasurable.aestronglyMeasurable
    exact (hpow.smul hf.comp_snd).indicator (measurableSet_rlTriangle t₀)
  have hint_meas : AEStronglyMeasurable (fun t ↦ (Real.Gamma α)⁻¹ • ∫ s, G (t, s) ∂μ) μ :=
    hG_meas.integral_prod_right'.const_smul (Real.Gamma α)⁻¹
  refine hint_meas.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  dsimp only [rlFractionalIntegral_apply]
  congr 1
  have h_ind : (fun s ↦ G (t, s)) = (Ioo t₀ t).indicator fun s ↦ (t - s) ^ (α - 1) • f s := by
    ext s
    rfl
  rw [h_ind, integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict_of_subset (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]

/-- For $\alpha > 0$ and $a \le b$,
$\int_{s \in (a, b)}^- \mathrm{ENNReal.ofReal}((b - s)^{\alpha - 1}) \, ds
  = \mathrm{ENNReal.ofReal}((b - a)^\alpha / \alpha)$. -/
theorem lintegral_Ioo_sub_rpow {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫⁻ s in Ioo a b, ENNReal.ofReal ((b - s) ^ (α - 1)) =
      ENNReal.ofReal ((b - a) ^ α / α) := by
  have hr : -1 < α - 1 := by linarith
  have hint := integrableOn_Ioo_sub_rpow (a := a) (b := b) hr
  have hnn : ∀ᵐ s ∂volume.restrict (Ioo a b), 0 ≤ (b - s) ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    exact Real.rpow_nonneg (sub_pos.mpr hs.2).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioo_sub_rpow hab hr,
    sub_add_cancel]

/-- For $\alpha > 0$ and $a \le b$,
$\int_{t \in (a, b)}^- \mathrm{ENNReal.ofReal}((t - a)^{\alpha - 1}) \, dt
  = \mathrm{ENNReal.ofReal}((b - a)^\alpha / \alpha)$. -/
theorem lintegral_Ioo_rpow_sub {α a b : ℝ} (hα : 0 < α) (hab : a ≤ b) :
    ∫⁻ t in Ioo a b, ENNReal.ofReal ((t - a) ^ (α - 1)) =
      ENNReal.ofReal ((b - a) ^ α / α) := by
  have hr : -1 < α - 1 := by linarith
  have hint := integrableOn_Ioo_rpow_sub (a := a) (b := b) hr
  have hnn : ∀ᵐ t ∂volume.restrict (Ioo a b), 0 ≤ (t - a) ^ (α - 1) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact Real.rpow_nonneg (sub_pos.mpr ht.1).le _
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioo_rpow_sub hab hr,
    sub_add_cancel]

/-- Tonelli's theorem estimate for the Riemann-Liouville fractional kernel on $[t_0, t_1]$:
$$\int_{t \in [t_0, t_1]}^- \int_{s \in (t_0, t)}^- (t - s)^{\alpha - 1} g(s) \, ds \, dt
  \le \frac{(t_1 - t_0)^\alpha}{\alpha} \int_{s \in [t_0, t_1]}^- g(s) \, ds.$$ -/
theorem lintegral_Icc_lintegral_Ioo_rpow_mul_le {α t₀ t₁ : ℝ} (hα : 0 < α)
    {g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Icc t₀ t₁))) :
    (∫⁻ t in Icc t₀ t₁, ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * g s) ≤
      ENNReal.ofReal ((t₁ - t₀) ^ α / α) * ∫⁻ s in Icc t₀ t₁, g s := by
  let μ := volume.restrict (Icc t₀ t₁)
  let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | t₀ < p.2 ∧ p.2 < p.1 }
  let H : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    S.indicator (fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1)) * g p.2) (t, s)
  have hH_meas : AEMeasurable (Function.uncurry H) (μ.prod μ) := by
    have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1))) (μ.prod μ) :=
      (((measurable_fst.sub measurable_snd).pow_const (α - 1)).ennreal_ofReal).aemeasurable
    have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ g p.2) (μ.prod μ) :=
      hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (h1.mul h2).indicator (measurableSet_rlTriangle t₀)
  have h_lhs :
      (∫⁻ t in Icc t₀ t₁, ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * g s) =
        ∫⁻ t, ∫⁻ s, H t s ∂μ ∂μ := by
    refine setLIntegral_congr_fun measurableSet_Icc fun t ht_mem ↦ ?_
    have h_ind : (fun s ↦ H t s) =
        (Ioo t₀ t).indicator fun s ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * g s := by
      ext s
      rfl
    rw [h_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2))]
  rw [h_lhs, lintegral_lintegral_swap hH_meas]
  calc
    (∫⁻ s, ∫⁻ t, H t s ∂μ ∂μ)
      ≤ ∫⁻ s, ENNReal.ofReal ((t₁ - t₀) ^ α / α) * g s ∂μ := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        have h_ae : (fun t ↦ H t s) ≤ᵐ[μ]
            (Ioo s t₁).indicator (fun t ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * g s) := by
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            (Measure.ae_ne volume t₁).filter_mono ae_restrict_le] with t ht_mem htt₁
          by_cases hts : (t, s) ∈ S
          · have h_ind1 : H t s = ENNReal.ofReal ((t - s) ^ (α - 1)) * g s :=
              indicator_of_mem hts _
            have h_mem : t ∈ Ioo s t₁ := ⟨hts.2, lt_of_le_of_ne ht_mem.2 htt₁⟩
            rw [h_ind1, indicator_of_mem h_mem]
          · have h_ind0 : H t s = 0 := indicator_of_notMem hts _
            rw [h_ind0]
            exact zero_le
        have h_meas_ker : Measurable fun t : ℝ ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) :=
          ((measurable_id.sub_const s).pow_const (α - 1)).ennreal_ofReal
        calc
          (∫⁻ t, H t s ∂μ)
            ≤ ∫⁻ t, (Ioo s t₁).indicator (fun t ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * g s) t ∂μ :=
              lintegral_mono_ae h_ae
          _ = ∫⁻ t in Ioo s t₁, ENNReal.ofReal ((t - s) ^ (α - 1)) * g s := by
              rw [lintegral_indicator measurableSet_Ioo,
                Measure.restrict_restrict_of_subset
                  (Ioo_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))]
          _ = (∫⁻ t in Ioo s t₁, ENNReal.ofReal ((t - s) ^ (α - 1))) * g s :=
              lintegral_mul_const (g s) h_meas_ker
          _ ≤ ENNReal.ofReal ((t₁ - t₀) ^ α / α) * g s := by
              rw [lintegral_Ioo_rpow_sub hα hs.2]
              gcongr
              · exact sub_nonneg.mpr hs.2
              · exact hs.1
    _ = ENNReal.ofReal ((t₁ - t₀) ^ α / α) * ∫⁻ s in Icc t₀ t₁, g s := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Pointwise `enorm` bound for the Riemann-Liouville fractional integral when $\alpha > 0$. -/
theorem enorm_rlFractionalIntegral_le_lintegral {α t₀ : ℝ} (hα : 0 < α) (f : ℝ → X) (t : ℝ) :
    ‖rlFractionalIntegral α t₀ f t‖ₑ ≤
      ENNReal.ofReal (Real.Gamma α)⁻¹ *
        ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ := by
  have hΓ : 0 ≤ (Real.Gamma α)⁻¹ := inv_nonneg.mpr (Real.Gamma_pos_of_pos hα).le
  rw [rlFractionalIntegral_apply, eNorm_smul, Real.eNorm_of_nonneg hΓ]
  gcongr
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine lintegral_mono_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]

/-- For $t_0 \le t_1$, $\alpha > 0$, and $f \in L^1(t_0, t_1; X)$, for a.e. $t \in [t_0, t_1]$
the function $s \mapsto (t - s)^{\alpha - 1} \cdot f(s)$ is integrable on $(t_0, t)$. -/
theorem ae_integrableOn_rlKernel_of_memBochnerLp_one {α t₀ t₁ : ℝ} (hα : 0 < α)
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • f s) (Ioo t₀ t) volume := by
  have h_tonelli := lintegral_Icc_lintegral_Ioo_rpow_mul_le hα hf.aestronglyMeasurable.eNorm
  have hf_lt : (∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ) < ∞ := by
    rw [← eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    exact hf.eLpNorm_lt_top
  have h_fin :
      (∫⁻ t in Icc t₀ t₁, ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ) < ∞ :=
    h_tonelli.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf_lt)
  have h_meas : AEMeasurable
      (fun t ↦ ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ)
      (volume.restrict (Icc t₀ t₁)) := by
    let μ := volume.restrict (Icc t₀ t₁)
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | t₀ < p.2 ∧ p.2 < p.1 }
    let H : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
      S.indicator (fun p ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1)) * ‖f p.2‖ₑ) (t, s)
    have hH : AEMeasurable (Function.uncurry H) (μ.prod μ) := by
      have h1 : AEMeasurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal ((p.1 - p.2) ^ (α - 1))) (μ.prod μ) :=
        (((measurable_fst.sub measurable_snd).pow_const (α - 1)).ennreal_ofReal).aemeasurable
      have h2 : AEMeasurable (fun p : ℝ × ℝ ↦ ‖f p.2‖ₑ) (μ.prod μ) :=
        hf.aestronglyMeasurable.eNorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
      exact (h1.mul h2).indicator (measurableSet_rlTriangle t₀)
    refine hH.lintegral_prod_right'.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
    have h_ind : (fun s ↦ Function.uncurry H (t, s)) =
        (Ioo t₀ t).indicator fun s ↦ ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ := by
      ext s
      rfl
    rw [h_ind, lintegral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset
        (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2))]
  filter_upwards [ae_lt_top' h_meas h_fin.ne, ae_restrict_mem measurableSet_Icc] with t ht_lt ht_mem
  have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)
  have hf_sub : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t)) :=
    hf.aestronglyMeasurable.mono_set hsub
  have hpow_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (α - 1))
      (volume.restrict (Ioo t₀ t)) :=
    ((measurable_const.sub measurable_id).pow_const (α - 1)).aemeasurable.aestronglyMeasurable
  have hsm : AEStronglyMeasurable (fun s ↦ (t - s) ^ (α - 1) • f s)
      (volume.restrict (Ioo t₀ t)) :=
    hpow_meas.smul hf_sub
  refine ⟨hsm, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  refine (lintegral_mono_ae ?_).trans_lt ht_lt
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  rw [eNorm_smul, Real.eNorm_of_nonneg (Real.rpow_nonneg (sub_pos.mpr hs.2).le _)]

/-- When $\alpha \ge 1$ and $f \in L^1(t_0, t_1; X)$, $s \mapsto (t - s)^{\alpha - 1} \cdot f(s)$
is integrable on $(t_0, t)$ for every $t \in [t_0, t_1]$. -/
theorem integrableOn_rlKernel_of_one_le {α t₀ t₁ t : ℝ} (hα : 1 ≤ α) (ht : t ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • f s) (Ioo t₀ t) volume := by
  rcases le_or_gt t t₀ with hle | hgt
  · simp [Ioo_eq_empty_of_le hle]
  · have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht)
    have hf_int : IntegrableOn f (Ioo t₀ t) volume := (hf.integrableOn le_rfl).mono_set hsub
    have hpow_meas : AEStronglyMeasurable (fun s ↦ (t - s) ^ (α - 1))
        (volume.restrict (Ioo t₀ t)) :=
      ((measurable_const.sub measurable_id).pow_const (α - 1)).aemeasurable.aestronglyMeasurable
    have hsm : AEStronglyMeasurable (fun s ↦ (t - s) ^ (α - 1) • f s)
        (volume.restrict (Ioo t₀ t)) :=
      hpow_meas.smul hf_int.aestronglyMeasurable
    refine (hf_int.norm.const_mul ((t - t₀) ^ (α - 1))).mono' hsm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _)]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    exact Real.rpow_le_rpow hts (by linarith [hs.1]) (by linarith)

/-- For $\alpha > 0$ and $f \in L^1(t_0, t_1; X)$,
$J_{t_0, \cdot}^\alpha f \in L^1(t_0, t_1; X)$ and
$\|J_{t_0, \cdot}^\alpha f\|_{L^1(t_0, t_1; X)} \le \frac{(t_1 - t_0)^\alpha}{\Gamma(\alpha + 1)}
\|f\|_{L^1(t_0, t_1; X)}$. -/
theorem eLpNorm_one_rlFractionalIntegral_le {α t₀ t₁ : ℝ} (hα : 0 < α)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    eLpNorm (rlFractionalIntegral α t₀ f) 1 (volume.restrict (Icc t₀ t₁)) ≤
      ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
        eLpNorm f 1 (volume.restrict (Icc t₀ t₁)) := by
  have hsm := aestronglyMeasurable_rlFractionalIntegral α t₀ t₁ hf
  rw [eLpNorm_one_eq_lintegral_eNorm hsm, eLpNorm_one_eq_lintegral_eNorm hf]
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hconst :
      ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) =
        ENNReal.ofReal (Real.Gamma α)⁻¹ * ENNReal.ofReal ((t₁ - t₀) ^ α / α) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le), Real.Gamma_add_one hα.ne']
    congr 1
    field_simp
  calc
    (∫⁻ t in Icc t₀ t₁, ‖rlFractionalIntegral α t₀ f t‖ₑ)
      ≤ ∫⁻ t in Icc t₀ t₁, ENNReal.ofReal (Real.Gamma α)⁻¹ *
          ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ :=
        lintegral_mono fun t ↦ enorm_rlFractionalIntegral_le_lintegral hα f t
    _ = ENNReal.ofReal (Real.Gamma α)⁻¹ *
          ∫⁻ t in Icc t₀ t₁, ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.Gamma α)⁻¹ *
          (ENNReal.ofReal ((t₁ - t₀) ^ α / α) * ∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ) := by
        gcongr
        exact lintegral_Icc_lintegral_Ioo_rpow_mul_le hα hf.eNorm
    _ = ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) * ∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ := by
        rw [hconst, mul_assoc]

theorem memBochnerLp_one_rlFractionalIntegral {α t₀ t₁ : ℝ} (hα : 0 < α)
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    MemBochnerLp 1 t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  rw [memBochnerLp_iff, memLp_iff]
  exact (eLpNorm_one_rlFractionalIntegral_le hα hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

theorem bochnerLpNorm_one_rlFractionalIntegral_le {α t₀ t₁ : ℝ} (hα : 0 < α) (ht : t₀ ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    bochnerLpNorm 1 t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (t₁ - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm 1 t₀ t₁ f := by
  have hpos : 0 ≤ (t₁ - t₀) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) α)
      (Real.Gamma_pos_of_pos (by linarith)).le
  rw [bochnerLpNorm_def, bochnerLpNorm_def, ← ENNReal.toReal_ofReal hpos,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_one_rlFractionalIntegral_le hα hf.aestronglyMeasurable)

omit [NormedSpace ℝ X] in
/-- Pointwise Jensen/Hölder inequality on $(t_0, t)$ for $p \ge 1$ and $\alpha > 0$:
$$\left(\int_{s \in (t_0, t)}^- (t - s)^{\alpha - 1} \|f(s)\|_e \, ds\right)^p
  \le \left(\frac{(t - t_0)^\alpha}{\alpha}\right)^{p - 1}
    \int_{s \in (t_0, t)}^- (t - s)^{\alpha - 1} \|f(s)\|_e^p \, ds.$$ -/
theorem lintegral_Ioo_rpow_mul_enorm_rpow_le {α p t₀ t : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (ht : t₀ ≤ t) {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t))) :
    (∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ) ^ p ≤
      ENNReal.ofReal ((t - t₀) ^ α / α) ^ (p - 1) *
        ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ ^ p := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let ν := volume.restrict (Ioo t₀ t)
  let K : ℝ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((t - s) ^ (α - 1))
  have hK_meas : AEMeasurable K ν :=
    (((measurable_const.sub measurable_id).pow_const (α - 1)).ennreal_ofReal).aemeasurable
  have hKf_meas : AEMeasurable (fun s ↦ K s * ‖f s‖ₑ ^ p) ν :=
    hK_meas.mul (hf.eNorm.pow_const p)
  have h_eq :
      (∫⁻ s, K s * ‖f s‖ₑ ∂ν) =
        ∫⁻ s, K s ^ (1 - 1 / p) * (K s * ‖f s‖ₑ ^ p) ^ (1 / p) ∂ν := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hKs_pos : 0 < (t - s) ^ (α - 1) := Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _
    have hKs0 : K s ≠ 0 := (ENNReal.ofReal_pos.mpr hKs_pos).ne'
    have hKstop : K s ≠ ∞ := ENNReal.ofReal_ne_top
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
      mul_one_div_cancel hp0.ne', ENNReal.rpow_one, ← mul_assoc,
      ← ENNReal.rpow_add _ _ hKs0 hKstop, sub_add_cancel, ENNReal.rpow_one]
  have h_holder := ENNReal.lintegral_mul_norm_pow_le hK_meas hKf_meas
    (sub_nonneg.mpr (div_le_one_of_le₀ hp hp0.le)) (by positivity : 0 ≤ 1 / p)
    (sub_add_cancel 1 (1 / p))
  rw [← h_eq] at h_holder
  calc
    (∫⁻ s, K s * ‖f s‖ₑ ∂ν) ^ p
      ≤ ((∫⁻ s, K s ∂ν) ^ (1 - 1 / p) * (∫⁻ s, K s * ‖f s‖ₑ ^ p ∂ν) ^ (1 / p)) ^ p := by
        gcongr
    _ = ENNReal.ofReal ((t - t₀) ^ α / α) ^ (p - 1) * ∫⁻ s, K s * ‖f s‖ₑ ^ p ∂ν := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hp0.ne', ENNReal.rpow_one, lintegral_Ioo_sub_rpow hα ht]
        have hexp : (1 - 1 / p) * p = p - 1 := by
          rw [sub_mul, one_mul, one_div_mul_cancel hp0.ne']
        rw [hexp]

/-- **`eLpNorm` Boundedness of $J_{t_0, t}^\alpha$ on $L^p(t_0, t_1; X)$** for $1 \le p < \infty$
(`\cite[Theorem 3.1]{CarFe0}`). -/
theorem eLpNorm_ofReal_rlFractionalIntegral_le {α p t₀ t₁ : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {f : ℝ → X} (hf : AEStronglyMeasurable f (volume.restrict (Icc t₀ t₁))) :
    eLpNorm (rlFractionalIntegral α t₀ f) (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) ≤
      ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
        eLpNorm f (ENNReal.ofReal p) (volume.restrict (Icc t₀ t₁)) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := by positivity
  have hp_netop : ENNReal.ofReal p ≠ ∞ := ENNReal.ofReal_ne_top
  have hsm := aestronglyMeasurable_rlFractionalIntegral α t₀ t₁ hf
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hsm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp_ne0 hp_netop hf, ENNReal.toReal_ofReal hp0.le]
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have h_pt : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁),
      ‖rlFractionalIntegral α t₀ f t‖ₑ ^ p ≤
        (ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p * ENNReal.ofReal ((t₁ - t₀) ^ α / α) ^ (p - 1)) *
          ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ ^ p := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
    have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)
    have hf_sub : AEStronglyMeasurable f (volume.restrict (Ioo t₀ t)) := hf.mono_set hsub
    calc
      ‖rlFractionalIntegral α t₀ f t‖ₑ ^ p
        ≤ (ENNReal.ofReal (Real.Gamma α)⁻¹ *
            ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ) ^ p := by
          gcongr
          exact enorm_rlFractionalIntegral_le_lintegral hα f t
      _ = ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p *
            (∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ) ^ p :=
          ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p *
            (ENNReal.ofReal ((t - t₀) ^ α / α) ^ (p - 1) *
              ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ ^ p) := by
          gcongr
          exact lintegral_Ioo_rpow_mul_enorm_rpow_le hα hp ht_mem.1 hf_sub
      _ ≤ (ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p * ENNReal.ofReal ((t₁ - t₀) ^ α / α) ^ (p - 1)) *
            ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ ^ p := by
          rw [← mul_assoc]
          gcongr
          · exact sub_nonneg.mpr ht_mem.1
          · exact ht_mem.2
  have h_int :
      (∫⁻ t in Icc t₀ t₁, ‖rlFractionalIntegral α t₀ f t‖ₑ ^ p) ≤
        (ENNReal.ofReal (Real.Gamma α)⁻¹ * ENNReal.ofReal ((t₁ - t₀) ^ α / α)) ^ p *
          ∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ ^ p := by
    calc
      (∫⁻ t in Icc t₀ t₁, ‖rlFractionalIntegral α t₀ f t‖ₑ ^ p)
        ≤ ∫⁻ t in Icc t₀ t₁,
            (ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p * ENNReal.ofReal ((t₁ - t₀) ^ α / α) ^ (p - 1)) *
              ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ ^ p :=
          lintegral_mono_ae h_pt
      _ = (ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p * ENNReal.ofReal ((t₁ - t₀) ^ α / α) ^ (p - 1)) *
            ∫⁻ t in Icc t₀ t₁,
              ∫⁻ s in Ioo t₀ t, ENNReal.ofReal ((t - s) ^ (α - 1)) * ‖f s‖ₑ ^ p := by
          rw [lintegral_const_mul' _ _ (by finiteness)]
      _ ≤ (ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p * ENNReal.ofReal ((t₁ - t₀) ^ α / α) ^ (p - 1)) *
            (ENNReal.ofReal ((t₁ - t₀) ^ α / α) * ∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ ^ p) := by
          gcongr
          exact lintegral_Icc_lintegral_Ioo_rpow_mul_le hα (hf.eNorm.pow_const p)
      _ = (ENNReal.ofReal (Real.Gamma α)⁻¹ * ENNReal.ofReal ((t₁ - t₀) ^ α / α)) ^ p *
            ∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ ^ p := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← mul_assoc,
            mul_assoc (ENNReal.ofReal (Real.Gamma α)⁻¹ ^ p)]
          nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal ((t₁ - t₀) ^ α / α))]
          rw [← ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one, sub_add_cancel]
  have hconst :
      ENNReal.ofReal (Real.Gamma α)⁻¹ * ENNReal.ofReal ((t₁ - t₀) ^ α / α) =
        ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hΓ.le), Real.Gamma_add_one hα.ne']
    congr 1
    field_simp
  rw [hconst] at h_int
  calc
    (∫⁻ t in Icc t₀ t₁, ‖rlFractionalIntegral α t₀ f t‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) ^ p *
          ∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ ^ p) ^ (1 / p) := by
        gcongr
    _ = ENNReal.ofReal ((t₁ - t₀) ^ α / Real.Gamma (α + 1)) *
          (∫⁻ s in Icc t₀ t₁, ‖f s‖ₑ ^ p) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
          mul_one_div_cancel hp0.ne', ENNReal.rpow_one]

/-- **$L^p(t_0, t_1; X)$ Membership of $J_{t_0, t}^\alpha f$** for $p \in [1, \infty)$
(`\cite[Theorem 3.1]{CarFe0}`). -/
theorem memBochnerLp_rlFractionalIntegral_ofReal {α p t₀ t₁ : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    MemBochnerLp (ENNReal.ofReal p) t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  rw [memBochnerLp_iff, memLp_iff]
  exact (eLpNorm_ofReal_rlFractionalIntegral_le hα hp hf.aestronglyMeasurable).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)

/-- **$L^p(t_0, t_1; X)$ Norm Bound for $J_{t_0, t}^\alpha f$** for $p \in [1, \infty)$
(`\cite[Theorem 3.1]{CarFe0}`). -/
theorem bochnerLpNorm_rlFractionalIntegral_ofReal_le {α p t₀ t₁ : ℝ} (hα : 0 < α) (hp : 1 ≤ p)
    (ht : t₀ ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp (ENNReal.ofReal p) t₀ t₁ f) :
    bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (t₁ - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm (ENNReal.ofReal p) t₀ t₁ f := by
  have hpos : 0 ≤ (t₁ - t₀) ^ α / Real.Gamma (α + 1) :=
    div_nonneg (Real.rpow_nonneg (sub_nonneg.mpr ht) α)
      (Real.Gamma_pos_of_pos (by linarith)).le
  rw [bochnerLpNorm_def, bochnerLpNorm_def, ← ENNReal.toReal_ofReal hpos,
    ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf.eLpNorm_ne_top)
    (eLpNorm_ofReal_rlFractionalIntegral_le hα hp hf.aestronglyMeasurable)

/-- Pointwise bound for $J_{t_0, t}^\alpha f(t)$ when $f \in L^\infty(t_0, t_1; X)$:
$$\|J_{t_0, t}^\alpha f(t)\|_X \le \frac{(t - t_0)^\alpha}{\Gamma(\alpha + 1)}
  \|f\|_{L^\infty(t_0, t_1; X)}.$$ -/
theorem norm_rlFractionalIntegral_le_of_memBochnerLp_top {α t₀ t₁ t : ℝ} (hα : 0 < α)
    (ht : t ∈ Icc t₀ t₁) {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    ‖rlFractionalIntegral α t₀ f t‖ ≤
      (t - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  have hΓ : 0 < Real.Gamma α := Real.Gamma_pos_of_pos hα
  have hr : -1 < α - 1 := by linarith
  have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
  have hae : ∀ᵐ s ∂volume.restrict (Ioo t₀ t), ‖f s‖ ≤ bochnerLpNorm ∞ t₀ t₁ f :=
    ae_restrict_of_ae_restrict_of_subset hsub (ae_le_lpNorm_exponent_top hf)
  have hbound : ∀ᵐ s ∂volume.restrict (Ioo t₀ t),
      ‖(t - s) ^ (α - 1) • f s‖ ≤ (t - s) ^ (α - 1) * bochnerLpNorm ∞ t₀ t₁ f := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Ioo] with s hs hs_mem
    have hts : 0 ≤ t - s := (sub_pos.mpr hs_mem.2).le
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _)]
    exact mul_le_mul_of_nonneg_left hs (Real.rpow_nonneg hts _)
  have hint : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) * bochnerLpNorm ∞ t₀ t₁ f)
      (Ioo t₀ t) volume :=
    (integrableOn_Ioo_sub_rpow hr).mul_const (bochnerLpNorm ∞ t₀ t₁ f)
  rw [rlFractionalIntegral_apply, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hΓ.le)]
  calc
    (Real.Gamma α)⁻¹ * ‖∫ s in Ioo t₀ t, (t - s) ^ (α - 1) • f s‖
      ≤ (Real.Gamma α)⁻¹ * ∫ s in Ioo t₀ t, (t - s) ^ (α - 1) * bochnerLpNorm ∞ t₀ t₁ f := by
        gcongr
        exact norm_integral_le_of_norm_le hint hbound
    _ = (Real.Gamma α)⁻¹ * (((t - t₀) ^ α / α) * bochnerLpNorm ∞ t₀ t₁ f) := by
        rw [integral_mul_const, integral_Ioo_sub_rpow ht.1 hr, sub_add_cancel]
    _ = (t - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
        rw [Real.Gamma_add_one hα.ne']
        ring_nf

/-- **$L^\infty(t_0, t_1; X)$ Membership of $J_{t_0, t}^\alpha f$**
(`\cite[Theorem 3.1]{CarFe0}`). -/
theorem memBochnerLp_rlFractionalIntegral_top {α t₀ t₁ : ℝ} (hα : 0 < α)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    MemBochnerLp ∞ t₀ t₁ (rlFractionalIntegral α t₀ f) := by
  refine memLp_top_of_bound
    (aestronglyMeasurable_rlFractionalIntegral α t₀ t₁ hf.aestronglyMeasurable)
    ((t₁ - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  refine (norm_rlFractionalIntegral_le_of_memBochnerLp_top hα ht hf).trans ?_
  have hΓ : 0 ≤ Real.Gamma (α + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
  gcongr
  · exact sub_nonneg.mpr ht.1
  · exact ht.2

/-- **$L^\infty(t_0, t_1; X)$ Norm Bound for $J_{t_0, t}^\alpha f$**
(`\cite[Theorem 3.1]{CarFe0}`). -/
theorem bochnerLpNorm_rlFractionalIntegral_top_le {α t₀ t₁ : ℝ} (hα : 0 < α) (ht : t₀ ≤ t₁)
    {f : ℝ → X} (hf : MemBochnerLp ∞ t₀ t₁ f) :
    bochnerLpNorm ∞ t₀ t₁ (rlFractionalIntegral α t₀ f) ≤
      (t₁ - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
  have hsm := aestronglyMeasurable_rlFractionalIntegral α t₀ t₁ hf.aestronglyMeasurable
  have hC : 0 ≤ (t₁ - t₀) ^ α / Real.Gamma (α + 1) * bochnerLpNorm ∞ t₀ t₁ f := by
    have hΓ : 0 ≤ Real.Gamma (α + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
    have hpow : 0 ≤ (t₁ - t₀) ^ α := Real.rpow_nonneg (sub_nonneg.mpr ht) α
    positivity
  rw [bochnerLpNorm_top_eq hsm, ← ENNReal.toReal_ofReal hC]
  refine ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound ?_)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
  refine (norm_rlFractionalIntegral_le_of_memBochnerLp_top hα ht_mem hf).trans ?_
  have hΓ : 0 ≤ Real.Gamma (α + 1) := (Real.Gamma_pos_of_pos (by linarith)).le
  have hnorm : 0 ≤ bochnerLpNorm ∞ t₀ t₁ f := bochnerLpNorm_nonneg ∞ t₀ t₁ f
  gcongr
  · exact sub_nonneg.mpr ht_mem.1
  · exact ht_mem.2

end LpBoundedness

/-! ## Section 4: Semigroup Property $J_{t_0, t}^\alpha (J_{t_0, \cdot}^\beta f)
  = J_{t_0, t}^{\alpha + \beta} f$ -/

section Semigroup

variable [NormedSpace ℝ X] [CompleteSpace X]

/-- **Pointwise Semigroup Property of $J_{t_0, t}^\alpha$**:
If $\alpha > 0$, $\beta > 0$, $f$ is a.e. strongly measurable on $(t_0, t)$, and
$s \mapsto (t - s)^{\alpha + \beta - 1} \cdot f(s)$ is integrable on $(t_0, t)$, then
$$J_{t_0, t}^\alpha (J_{t_0, \cdot}^\beta f)(t) = J_{t_0, t}^{\alpha + \beta} f(t).$$ -/
theorem rlFractionalIntegral_comp_apply {α β t₀ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → X} (hint : IntegrableOn (fun s ↦ (t - s) ^ (α + β - 1) • f s) (Ioo t₀ t) volume) :
    rlFractionalIntegral α t₀ (rlFractionalIntegral β t₀ f) t =
      rlFractionalIntegral (α + β) t₀ f t := by
  rcases le_or_gt t t₀ with hle | hlt
  · rw [rlFractionalIntegral_of_le _ _ hle, rlFractionalIntegral_of_le _ _ hle]
  · let ν := volume.restrict (Ioo t₀ t)
    let S : Set (ℝ × ℝ) := { p : ℝ × ℝ | t₀ < p.2 ∧ p.2 < p.1 }
    let F : ℝ → ℝ → X := fun u s ↦
      S.indicator (fun p ↦ ((t - p.1) ^ (α - 1) * (p.1 - p.2) ^ (β - 1)) • f p.2) (u, s)
    have hf_meas : AEStronglyMeasurable f ν := by
      have h_eq : f =ᵐ[ν] fun s ↦ ((t - s) ^ (α + β - 1))⁻¹ • ((t - s) ^ (α + β - 1) • f s) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
        have hne : (t - s) ^ (α + β - 1) ≠ 0 := (Real.rpow_pos_of_pos (sub_pos.mpr hs.2) _).ne'
        rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
      have hpow_inv : AEStronglyMeasurable (fun s ↦ ((t - s) ^ (α + β - 1))⁻¹) ν :=
        (((measurable_const.sub measurable_id).pow_const
          (α + β - 1)).inv).aemeasurable.aestronglyMeasurable
      exact (hpow_inv.smul hint.aestronglyMeasurable).congr h_eq.symm
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (ν.prod ν) := by
      have hpow : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (t - p.1) ^ (α - 1) * (p.1 - p.2) ^ (β - 1)) (ν.prod ν) :=
        (((measurable_const.sub measurable_fst).pow_const (α - 1)).mul
          ((measurable_fst.sub measurable_snd).pow_const (β - 1))).aemeasurable.aestronglyMeasurable
      exact (hpow.smul hf_meas.comp_snd).indicator (measurableSet_rlTriangle t₀)
    have hF_slice_eq : ∀ s ∈ Ioo t₀ t,
        (fun u ↦ F u s) =ᵐ[ν]
          (Ioo s t).indicator fun u ↦ ((t - u) ^ (α - 1) * (u - s) ^ (β - 1)) • f s := by
      intro s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      by_cases hsu : s < u
      · have h1 : (u, s) ∈ S := ⟨hs.1, hsu⟩
        have h2 : u ∈ Ioo s t := ⟨hsu, hu.2⟩
        dsimp [F]
        rw [indicator_of_mem h1, indicator_of_mem h2]
      · have h1 : (u, s) ∉ S := fun h ↦ hsu h.2
        have h2 : u ∉ Ioo s t := fun h ↦ hsu h.1
        dsimp [F]
        rw [indicator_of_notMem h1, indicator_of_notMem h2]
    have hF_int_left : ∀ᵐ s ∂ν, Integrable (fun u ↦ F u s) ν := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      refine (Integrable.congr ?_ (hF_slice_eq s hs).symm)
      rw [integrable_indicator_iff measurableSet_Ioo]
      have hsub : Ioo s t ⊆ Ioo t₀ t := Ioo_subset_Ioo_left hs.1.le
      rw [IntegrableOn, Measure.restrict_restrict_of_subset hsub]
      exact (integrableOn_Ioo_rpow_sub_mul_sub_rpow hα hβ).smul_const (f s)
    let C := Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)
    have hF_norm_int : ∀ s ∈ Ioo t₀ t,
        (∫ u, ‖F u s‖ ∂ν) = C * ‖(t - s) ^ (α + β - 1) • f s‖ := by
      intro s hs
      have hnorm_ae : (fun u ↦ ‖F u s‖) =ᵐ[ν]
          (Ioo s t).indicator fun u ↦ ((t - u) ^ (α - 1) * (u - s) ^ (β - 1)) * ‖f s‖ := by
        filter_upwards [hF_slice_eq s hs, ae_restrict_mem measurableSet_Ioo] with u hu hu_mem
        rw [hu]
        by_cases hsu : u ∈ Ioo s t
        · rw [indicator_of_mem hsu, indicator_of_mem hsu, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_pos.mpr hsu.2).le _)
              (Real.rpow_nonneg (sub_pos.mpr hsu.1).le _))]
        · rw [indicator_of_notMem hsu, indicator_of_notMem hsu, norm_zero]
      have hsub : Ioo s t ⊆ Ioo t₀ t := Ioo_subset_Ioo_left hs.1.le
      rw [integral_congr_ae hnorm_ae, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub, integral_mul_const,
        integral_Ioo_rpow_sub_mul_sub_rpow_of_lt hα hβ hs.2]
      have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _), mul_assoc]
    have hF_prod : Integrable (Function.uncurry F) (ν.prod ν) := by
      rw [integrable_prod_iff' hF_meas]
      refine ⟨hF_int_left, ?_⟩
      refine (hint.norm.const_mul C).congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      exact (hF_norm_int s hs).symm
    have h_lhs :
        rlFractionalIntegral α t₀ (rlFractionalIntegral β t₀ f) t =
          (Real.Gamma α)⁻¹ • (Real.Gamma β)⁻¹ • ∫ u, ∫ s, F u s ∂ν ∂ν := by
      rw [rlFractionalIntegral_apply, ← integral_smul (Real.Gamma β)⁻¹]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have h_ind : (fun s ↦ F u s) =
          (Ioo t₀ u).indicator fun s ↦ (t - u) ^ (α - 1) • ((u - s) ^ (β - 1) • f s) := by
        ext s
        dsimp [F]
        by_cases hs : (u, s) ∈ S
        · have hs' : s ∈ Ioo t₀ u := hs
          rw [indicator_of_mem hs, indicator_of_mem hs', smul_smul]
        · have hs' : s ∉ Ioo t₀ u := hs
          rw [indicator_of_notMem hs, indicator_of_notMem hs']
      have hsub : Ioo t₀ u ⊆ Ioo t₀ t := Ioo_subset_Ioo_right hu.2.le
      rw [h_ind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub, integral_smul,
        smul_comm (Real.Gamma β)⁻¹ ((t - u) ^ (α - 1)), ← rlFractionalIntegral_apply]
    have h_rhs :
        (∫ s, ∫ u, F u s ∂ν ∂ν) =
          C • ∫ s in Ioo t₀ t, (t - s) ^ (α + β - 1) • f s := by
      rw [← integral_smul]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      have hsub : Ioo s t ⊆ Ioo t₀ t := Ioo_subset_Ioo_left hs.1.le
      rw [integral_congr_ae (hF_slice_eq s hs), integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict_of_subset hsub, integral_smul_const,
        integral_Ioo_rpow_sub_mul_sub_rpow_of_lt hα hβ hs.2, smul_smul]
    rw [h_lhs, integral_integral_swap hF_prod, h_rhs, rlFractionalIntegral_apply,
      smul_smul, smul_smul]
    congr 1
    dsimp [C]
    have hΓα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
    have hΓβ : Real.Gamma β ≠ 0 := (Real.Gamma_pos_of_pos hβ).ne'
    field_simp

/-- When $\alpha > 0$, $\beta > 0$, $\alpha + \beta \ge 1$, and $f \in L^1(t_0, t_1; X)$,
the semigroup identity
$J_{t_0, t}^\alpha (J_{t_0, \cdot}^\beta f)(t) = J_{t_0, t}^{\alpha + \beta} f(t)$
holds pointwise for every $t \le t_1$ (in particular for all $t \in [t_0, t_1]$). -/
theorem rlFractionalIntegral_comp_apply_of_one_le {α β t₀ t₁ t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : 1 ≤ α + β) (ht : t ≤ t₁) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    rlFractionalIntegral α t₀ (rlFractionalIntegral β t₀ f) t =
      rlFractionalIntegral (α + β) t₀ f t :=
  rlFractionalIntegral_comp_apply hα hβ (integrableOn_rlKernel_of_one_le hαβ ht hf)

/-- **Almost-Everywhere Semigroup Property of $J_{t_0, t}^\alpha$** on $[t_0, t_1]$ for
$f \in L^1(t_0, t_1; X)$. -/
theorem rlFractionalIntegral_comp_ae {α β t₀ t₁ : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    rlFractionalIntegral α t₀ (rlFractionalIntegral β t₀ f)
      =ᵐ[volume.restrict (Icc t₀ t₁)] rlFractionalIntegral (α + β) t₀ f := by
  filter_upwards [ae_integrableOn_rlKernel_of_memBochnerLp_one (add_pos hα hβ) hf] with t hint
  exact rlFractionalIntegral_comp_apply hα hβ hint

end Semigroup

/-! ## Section 5: Weak Derivatives of $J_{t_0, t}^\alpha f$ and Remark 1 -/

section WeakDerivAndRemark1

variable [NormedSpace ℝ X]

/-- At order $\alpha = 1$, $J_{t_0, t}^1 f(t) = \int_{s \in (t_0, t)} f(s) \, ds$. -/
@[simp]
theorem rlFractionalIntegral_one_eq_setIntegral (t₀ : ℝ) (f : ℝ → X) (t : ℝ) :
    rlFractionalIntegral 1 t₀ f t = ∫ s in Ioo t₀ t, f s := by
  simp [rlFractionalIntegral_apply, Real.Gamma_one]

/-- For $t_0 \le t$, $J_{t_0, t}^1 f(t) = \int_{t_0}^t f(s) \, ds$. -/
theorem rlFractionalIntegral_one_eq_intervalIntegral {t₀ t : ℝ} (f : ℝ → X) (ht : t₀ ≤ t) :
    rlFractionalIntegral 1 t₀ f t = ∫ s in t₀..t, f s := by
  simp [rlFractionalIntegral_eq_intervalIntegral 1 f ht, Real.Gamma_one]

/-- For $\alpha \in (0, 1)$, $g$ is the Riemann-Liouville fractional derivative
$D_{t_0, t}^\alpha f$ on $(t_0, t_1)$ if and only if $g$ is the weak first derivative of
$J_{t_0, t}^{1 - \alpha} f$ on $(t_0, t_1)$ (Definition 4, line 107). -/
theorem hasRLFractionalDeriv_iff_of_lt_one {α t₀ t₁ : ℝ} (hα : α < 1) {f g : ℝ → X} :
    HasRLFractionalDeriv α t₀ t₁ f g ↔
      HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral (1 - α) t₀ f) g := by
  constructor
  · rintro ⟨D, ⟨hD0, hD1⟩, hDg⟩
    have h0 := hD1 0 (by rw [leastIntGt_of_lt_one hα]; exact Nat.zero_lt_one)
    simp only [leastIntGt_of_lt_one hα, Nat.cast_one] at hD0 hDg
    simpa [hD0, hDg] using h0
  · intro h
    refine ⟨fun j ↦ if j = 0 then rlFractionalIntegral (1 - α) t₀ f else g, ?_,
      by simp [leastIntGt_of_lt_one hα]⟩
    refine ⟨by simp [leastIntGt_of_lt_one hα], fun j hj ↦ ?_⟩
    rw [leastIntGt_of_lt_one hα] at hj
    have hj0 : j = 0 := Nat.lt_one_iff.mp hj
    subst hj0
    simpa using h

omit [NormedSpace ℝ X] in
/-- Two functions continuous on $[t_0, t_1]$ ($t_0 < t_1$) that agree a.e. on $[t_0, t_1]$
agree at every point of $[t_0, t_1]$. -/
theorem eqOn_Icc_of_continuousOn_of_ae_eq {t₀ t₁ : ℝ} (ht : t₀ < t₁) {u v : ℝ → X}
    (hu : ContinuousOn u (Icc t₀ t₁)) (hv : ContinuousOn v (Icc t₀ t₁))
    (hae : u =ᵐ[volume.restrict (Icc t₀ t₁)] v) :
    EqOn u v (Icc t₀ t₁) := by
  have hae_ioo : u =ᵐ[volume.restrict (Ioo t₀ t₁)] v := by
    rwa [restrict_Ioo_eq_restrict_Icc]
  exact (Measure.eqOn_open_of_ae_eq hae_ioo isOpen_Ioo (hu.mono Ioo_subset_Icc_self)
    (hv.mono Ioo_subset_Icc_self)).of_subset_closure hu hv Ioo_subset_Icc_self
    (closure_Ioo ht.ne).ge

/-- Rescaled unit-interval representation of $J_{t_0, t}^\alpha h(t)$ for $\alpha > 0$ and
$t_0 \le t$:
$$J_{t_0, t}^\alpha h(t) = \frac{(t - t_0)^\alpha}{\Gamma(\alpha)}
  \int_0^1 (1 - v)^{\alpha - 1} h(t_0 + (t - t_0) v) \, dv.$$ -/
theorem rlFractionalIntegral_eq_unitIntervalIntegral {α t₀ t : ℝ} (hα : 0 < α) (ht : t₀ ≤ t)
    (h : ℝ → X) :
    rlFractionalIntegral α t₀ h t =
      ((t - t₀) ^ α / Real.Gamma α) •
        ∫ v in (0 : ℝ)..1, (1 - v) ^ (α - 1) • h (t₀ + (t - t₀) * v) := by
  rcases ht.eq_or_lt with rfl | hlt
  · simp [Real.zero_rpow hα.ne']
  · have hpos : 0 < t - t₀ := sub_pos.mpr hlt
    rw [rlFractionalIntegral_eq_intervalIntegral α h ht]
    have hcomp := intervalIntegral.smul_integral_comp_add_mul
      (fun s ↦ (t - s) ^ (α - 1) • h s) (t - t₀) t₀ (a := 0) (b := 1)
    simp only [mul_zero, add_zero, mul_one, add_sub_cancel] at hcomp
    have hpow : (t - t₀) ^ α / Real.Gamma α =
        (Real.Gamma α)⁻¹ * ((t - t₀) * (t - t₀) ^ (α - 1)) := by
      have h1 : (t - t₀) ^ α = (t - t₀) ^ (1 : ℝ) * (t - t₀) ^ (α - 1) := by
        rw [← Real.rpow_add hpos]
        ring_nf
      rw [h1, Real.rpow_one]
      ring
    rw [← hcomp, hpow, mul_smul, mul_smul, ← intervalIntegral.integral_smul ((t - t₀) ^ (α - 1))]
    congr 2
    refine intervalIntegral.integral_congr_ae (E := X) ?_
    rw [uIoc_of_le zero_le_one]
    filter_upwards [Measure.ae_ne volume 1] with v hv hmem
    have hv1 : 0 < 1 - v := sub_pos.mpr (lt_of_le_of_ne hmem.2 hv)
    have hsub : t - (t₀ + (t - t₀) * v) = (t - t₀) * (1 - v) := by ring
    rw [hsub, Real.mul_rpow hpos.le hv1.le, smul_smul]

/-- If $h$ is continuous on $[t_0, t_1]$ and $\alpha > 0$, then $J_{t_0, \cdot}^\alpha h$ is
continuous on $[t_0, t_1]$ (`\cite[Proposition 4.6]{CarFe3}`, line 124). -/
theorem continuousOn_rlFractionalIntegral_of_continuousOn {α t₀ t₁ : ℝ} (hα : 0 < α)
    {h : ℝ → X} (hh : ContinuousOn h (Icc t₀ t₁)) :
    ContinuousOn (rlFractionalIntegral α t₀ h) (Icc t₀ t₁) := by
  rcases lt_or_ge t₁ t₀ with hlt | hle
  · simp [Icc_eq_empty_of_lt hlt]
  · let F : ℝ → ℝ → X := fun t v ↦ (1 - v) ^ (α - 1) • h (t₀ + (t - t₀) * v)
    have hmap : ∀ t ∈ Icc t₀ t₁, ∀ v ∈ Icc (0 : ℝ) 1, t₀ + (t - t₀) * v ∈ Icc t₀ t₁ := by
      intro t ht v hv
      have h1 : 0 ≤ (t - t₀) * v := mul_nonneg (sub_nonneg.mpr ht.1) hv.1
      have h2 : (t - t₀) * v ≤ t - t₀ := mul_le_of_le_one_right (sub_nonneg.mpr ht.1) hv.2
      exact ⟨by linarith, by linarith [ht.2]⟩
    have hF_cont_int : ContinuousOn (fun t ↦ ∫ v in (0 : ℝ)..1, F t v) (Icc t₀ t₁) := by
      intro t₀' ht₀'
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun v ↦ (1 - v) ^ (α - 1) * cZeroNorm t₀ t₁ h) ?_ ?_ ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [uIoc_of_le zero_le_one]
        have hcont_v : ContinuousOn (F t) (Ioo 0 1) := by
          refine ContinuousOn.smul ?_ ?_
          · exact ((continuousOn_const.sub continuousOn_id).rpow_const fun v hv ↦
              Or.inl (sub_pos.mpr hv.2).ne')
          · refine hh.comp (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) ?_
            intro v hv
            exact hmap t ht v (Ioo_subset_Icc_self hv)
        rw [restrict_Ioc_eq_restrict_Icc, ← restrict_Ioo_eq_restrict_Icc]
        exact hcont_v.aestronglyMeasurable measurableSet_Ioo
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [uIoc_of_le zero_le_one]
        filter_upwards [Measure.ae_ne volume 1] with v hv1 hv
        have hv_ioo : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, lt_of_le_of_ne hv.2 hv1⟩
        have h1v : 0 ≤ 1 - v := (sub_pos.mpr hv_ioo.2).le
        dsimp [F]
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg h1v _)]
        exact mul_le_mul_of_nonneg_left
          (norm_le_cZeroNorm hh (hmap t ht v (Ioo_subset_Icc_self hv_ioo)))
          (Real.rpow_nonneg h1v _)
      · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
        exact (integrableOn_Ioo_sub_rpow (by linarith : -1 < α - 1)).mul_const (cZeroNorm t₀ t₁ h)
      · rw [uIoc_of_le zero_le_one]
        filter_upwards [Measure.ae_ne volume 1] with v hv1 hv
        have hv_icc : v ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hv
        refine continuousWithinAt_const.smul ?_
        have h_aff : ContinuousOn (fun t : ℝ ↦ t₀ + (t - t₀) * v) (Icc t₀ t₁) :=
          continuousOn_const.add ((continuousOn_id.sub continuousOn_const).mul continuousOn_const)
        exact (hh.comp h_aff fun t ht ↦ hmap t ht v hv_icc) t₀' ht₀'
    have hcoeff : ContinuousOn (fun t : ℝ ↦ (t - t₀) ^ α / Real.Gamma α) (Icc t₀ t₁) :=
      (((continuousOn_id.sub continuousOn_const).rpow_const fun _ _ ↦ Or.inr hα.le).div_const _)
    exact (hcoeff.smul hF_cont_int).congr fun t ht ↦
      rlFractionalIntegral_eq_unitIntervalIntegral hα ht.1 h

variable [CompleteSpace X]

/-- For $f \in L^1(t_0, t_1; X)$, $J_{t_0, t}^1 f(t) = \int_{t_0}^t f(s) \, ds$ has weak first
derivative $f$ on $(t_0, t_1)$. -/
theorem hasWeakDerivOnInterval_rlFractionalIntegral_one {t₀ t₁ : ℝ}
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral 1 t₀ f) f := by
  have h0 : HasWeakDerivOnInterval t₀ t₁ (fun t ↦ ∫ s in t₀..t, f s) f :=
    TauCeti.hasWeakLineDerivOn_intervalIntegral_left (hf.integrableOn_Ioo le_rfl)
  refine h0.congr_ae ?_ EventuallyEq.rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact (rlFractionalIntegral_one_eq_intervalIntegral f ht.1).symm

/-- If two $L^1(t_0, t_1; X)$ functions have identical primitives
$J_{t_0, t}^1 u_1 = J_{t_0, t}^1 u_2$ on $[t_0, t_1]$, then $u_1 = u_2$ a.e. on $[t_0, t_1]$. -/
theorem ae_eq_of_rlFractionalIntegral_one_eq {t₀ t₁ : ℝ} {u₁ u₂ : ℝ → X}
    (hu₁ : MemBochnerLp 1 t₀ t₁ u₁) (hu₂ : MemBochnerLp 1 t₀ t₁ u₂)
    (heq : ∀ t ∈ Icc t₀ t₁, rlFractionalIntegral 1 t₀ u₁ t = rlFractionalIntegral 1 t₀ u₂ t) :
    u₁ =ᵐ[volume.restrict (Icc t₀ t₁)] u₂ := by
  have h₁ := hasWeakDerivOnInterval_rlFractionalIntegral_one hu₁
  have h₂ := hasWeakDerivOnInterval_rlFractionalIntegral_one hu₂
  have hae : rlFractionalIntegral 1 t₀ u₁ =ᵐ[volume.restrict (Icc t₀ t₁)]
      rlFractionalIntegral 1 t₀ u₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht using heq t ht
  exact (h₁.congr_ae hae EventuallyEq.rfl).ae_eq h₂

/-- For $\alpha > 1$ and $f \in L^1(t_0, t_1; X)$, $J_{t_0, \cdot}^\alpha f$ has weak first
derivative $J_{t_0, \cdot}^{\alpha - 1} f$ on $(t_0, t_1)$. -/
theorem hasWeakDerivOnInterval_rlFractionalIntegral_of_one_lt {α t₀ t₁ : ℝ}
    (hα : 1 < α) {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral α t₀ f)
      (rlFractionalIntegral (α - 1) t₀ f) := by
  have hα1 : 0 < α - 1 := sub_pos.mpr hα
  have hg : MemBochnerLp 1 t₀ t₁ (rlFractionalIntegral (α - 1) t₀ f) :=
    memBochnerLp_one_rlFractionalIntegral hα1 hf
  have h1 := hasWeakDerivOnInterval_rlFractionalIntegral_one hg
  refine h1.congr_ae ?_ EventuallyEq.rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
  have hcomp := rlFractionalIntegral_comp_apply_of_one_le zero_lt_one hα1
    (by linarith) ht_mem.2 hf
  simpa [add_sub_cancel] using hcomp

/-- Iterated weak derivative chain for $J_{t_0, t}^\alpha f$ up to order $n \le \alpha$:
$D_j = J_{t_0, \cdot}^{\alpha - j} f$ for $j < \alpha$, and $D_j = f$ when $j = \alpha$. -/
noncomputable def rlIteratedChain (α t₀ : ℝ) (f : ℝ → X) (j : ℕ) : ℝ → X :=
  if (j : ℝ) = α then f else rlFractionalIntegral (α - j) t₀ f

omit [CompleteSpace X] in
theorem rlIteratedChain_zero {α : ℝ} (hα : 0 < α) (t₀ : ℝ) (f : ℝ → X) :
    rlIteratedChain α t₀ f 0 = rlFractionalIntegral α t₀ f := by
  simp [rlIteratedChain, hα.ne]

/-- For $n \in \mathbb{N}$, $\alpha > 0$ with $n \le \alpha$, and $f \in L^1(t_0, t_1; X)$,
`rlIteratedChain α t₀ f` is a valid weak derivative chain of order $n$ for $J_{t_0, \cdot}^\alpha f$
on $(t_0, t_1)$. -/
theorem hasWeakIteratedDeriv_rlFractionalIntegral {α t₀ t₁ : ℝ} {n : ℕ}
    (hα : 0 < α) (hn : (n : ℝ) ≤ α)
    {f : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f) :
    HasWeakIteratedDeriv t₀ t₁ n (rlFractionalIntegral α t₀ f) (rlIteratedChain α t₀ f) := by
  refine ⟨rlIteratedChain_zero hα t₀ f, fun j hj ↦ ?_⟩
  have hj_lt : (j : ℝ) < (n : ℝ) := Nat.cast_lt.mpr hj
  have hj_succ_le : (j : ℝ) + 1 ≤ α := by
    have h1 : ((j + 1 : ℕ) : ℝ) ≤ α :=
      le_trans (Nat.cast_le.mpr (Nat.succ_le_of_lt hj)) hn
    simpa [Nat.cast_add, Nat.cast_one] using h1
  have hj_ne : (j : ℝ) ≠ α := (lt_of_lt_of_le hj_lt hn).ne
  have hDj : rlIteratedChain α t₀ f j = rlFractionalIntegral (α - j) t₀ f := by
    simp [rlIteratedChain, hj_ne]
  rw [hDj]
  by_cases hsucc : (j : ℝ) + 1 = α
  · have hDsucc : rlIteratedChain α t₀ f (j + 1) = f := by
      simp [rlIteratedChain, hsucc]
    have hdiff : α - (j : ℝ) = 1 := by linarith
    rw [hDsucc, hdiff]
    exact hasWeakDerivOnInterval_rlFractionalIntegral_one hf
  · have hDsucc : rlIteratedChain α t₀ f (j + 1) =
        rlFractionalIntegral (α - ((j : ℝ) + 1)) t₀ f := by
      simp [rlIteratedChain, hsucc]
    have hlt1 : 1 < α - (j : ℝ) := by
      have hlt' : (j : ℝ) + 1 < α := lt_of_le_of_ne hj_succ_le hsucc
      linarith
    have hsub : α - ((j : ℝ) + 1) = α - (j : ℝ) - 1 := by ring
    rw [hDsucc, hsub]
    exact hasWeakDerivOnInterval_rlFractionalIntegral_of_one_lt hlt1 hf

/-- **Remark 1(i) (`\label{auxlatul1}`, lines 116–120)**:
If $\alpha \in (0, 1)$, $f \in L^1(t_0, t_1; X)$, and $J_{t_0, \cdot}^{1 - \alpha} f$ has weak
derivative $D_{t_0, \cdot}^\alpha f = d \in L^1(t_0, t_1; X)$ and continuous representative $g$
on $[t_0, t_1]$, then for a.e. $t \in [t_0, t_1]$:
$$J_{t_0, t}^\alpha [D_{t_0, \cdot}^\alpha f](t)
  = f(t) - \frac{(t - t_0)^{\alpha - 1}}{\Gamma(\alpha)} g(t_0).$$ -/
theorem remark1_i_ae_eq {α t₀ t₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t₀ ≤ t₁)
    {f d g : ℝ → X} (hf : MemBochnerLp 1 t₀ t₁ f)
    (hd : HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral (1 - α) t₀ f) d)
    (hd_lp : MemBochnerLp 1 t₀ t₁ d)
    (hg_cont : ContinuousOn g (Icc t₀ t₁))
    (hg_ae : rlFractionalIntegral (1 - α) t₀ f =ᵐ[volume.restrict (Icc t₀ t₁)] g) :
    rlFractionalIntegral α t₀ d =ᵐ[volume.restrict (Icc t₀ t₁)]
      fun t ↦ f t - ((t - t₀) ^ (α - 1) / Real.Gamma α) • g t₀ := by
  let pTerm : ℝ → X := powerProfile t₀ (α - 1) ((Real.Gamma α)⁻¹ • g t₀)
  let R : ℝ → X := fun t ↦ rlFractionalIntegral α t₀ d t + pTerm t
  have hJd_lp : MemBochnerLp 1 t₀ t₁ (rlFractionalIntegral α t₀ d) :=
    memBochnerLp_one_rlFractionalIntegral hα0 hd_lp
  have hp_lp : MemBochnerLp 1 t₀ t₁ pTerm := by
    have h1 := memBochnerLp_powerProfile (t₀ := t₀) (t₁ := t₁) (p := 1) (γ := α - 1)
      zero_lt_one (by linarith) ((Real.Gamma α)⁻¹ • g t₀)
    simpa [ENNReal.ofReal_one] using h1
  have hR_lp : MemBochnerLp 1 t₀ t₁ R := hJd_lp.add hp_lp
  have hg_ae_ioo : rlFractionalIntegral (1 - α) t₀ f =ᵐ[volume.restrict (Ioo t₀ t₁)] g := by
    rwa [restrict_Ioo_eq_restrict_Icc]
  have hftc : ∀ s ∈ Icc t₀ t₁, g s = g t₀ + rlFractionalIntegral 1 t₀ d s := by
    intro s hs
    have hsub := TauCeti.HasWeakLineDerivOn.integral_eq_sub hd (hd_lp.integrableOn_Ioo le_rfl)
      hg_cont hg_ae_ioo (left_mem_Icc.mpr ht) hs
    rw [rlFractionalIntegral_one_eq_intervalIntegral d hs.1, hsub, add_sub_cancel]
  have h_prim_eq : ∀ t ∈ Icc t₀ t₁,
      rlFractionalIntegral 1 t₀ R t = rlFractionalIntegral 1 t₀ f t := by
    intro t ht_mem
    have hsub : Ioo t₀ t ⊆ Icc t₀ t₁ := Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht_mem.2)
    have hJd_int : IntegrableOn (rlFractionalIntegral α t₀ d) (Ioo t₀ t) volume :=
      (hJd_lp.integrableOn le_rfl).mono_set hsub
    have hp_int : IntegrableOn pTerm (Ioo t₀ t) volume :=
      (hp_lp.integrableOn le_rfl).mono_set hsub
    have hR1 : rlFractionalIntegral 1 t₀ R t =
        rlFractionalIntegral 1 t₀ (rlFractionalIntegral α t₀ d) t +
          rlFractionalIntegral 1 t₀ pTerm t := by
      simp only [rlFractionalIntegral_one_eq_setIntegral, R]
      exact integral_add hJd_int hp_int
    have h_term1 :
        rlFractionalIntegral 1 t₀ (rlFractionalIntegral α t₀ d) t =
          rlFractionalIntegral α t₀ (rlFractionalIntegral 1 t₀ d) t := by
      rw [rlFractionalIntegral_comp_apply_of_one_le zero_lt_one hα0 (by linarith) ht_mem.2 hd_lp,
        rlFractionalIntegral_comp_apply_of_one_le hα0 zero_lt_one (by linarith) ht_mem.2 hd_lp,
        add_comm]
    have h_term2 :
        rlFractionalIntegral 1 t₀ pTerm t = rlFractionalIntegral α t₀ (fun _ ↦ g t₀) t := by
      have hp_eval := rlFractionalIntegral_powerProfile (X := X) (α := 1) (t₀ := t₀) (t := t)
        (γ := α - 1) zero_lt_one (by linarith) (by linarith) ht_mem.1 ((Real.Gamma α)⁻¹ • g t₀)
      rw [show pTerm = powerProfile t₀ (α - 1) ((Real.Gamma α)⁻¹ • g t₀) from rfl, hp_eval,
        rlFractionalIntegral_const hα0 ht_mem.1 (g t₀), sub_add_cancel, smul_smul]
      congr 1
      have hΓ : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα0).ne'
      field_simp
    have h_sum_g :
        rlFractionalIntegral α t₀ (rlFractionalIntegral 1 t₀ d) t +
          rlFractionalIntegral α t₀ (fun _ ↦ g t₀) t =
            rlFractionalIntegral α t₀ g t := by
      rw [rlFractionalIntegral_apply α, rlFractionalIntegral_apply α,
        rlFractionalIntegral_apply α, ← smul_add]
      congr 1
      have h_int_const : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • g t₀) (Ioo t₀ t) volume :=
        (integrableOn_Ioo_sub_rpow (by linarith : -1 < α - 1)).smul_const (g t₀)
      have h_int_g : IntegrableOn (fun s ↦ (t - s) ^ (α - 1) • g s) (Ioo t₀ t) volume := by
        have hg_bdd : ∀ s ∈ Ioo t₀ t, ‖(t - s) ^ (α - 1) • g s‖ ≤
            (t - s) ^ (α - 1) * cZeroNorm t₀ t₁ g := by
          intro s hs
          have hts : 0 ≤ t - s := (sub_pos.mpr hs.2).le
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hts _)]
          exact mul_le_mul_of_nonneg_left (norm_le_cZeroNorm hg_cont (hsub hs))
            (Real.rpow_nonneg hts _)
        have hpow_m : AEStronglyMeasurable (fun s ↦ (t - s) ^ (α - 1))
            (volume.restrict (Ioo t₀ t)) :=
          ((measurable_const.sub measurable_id).pow_const
            (α - 1)).aemeasurable.aestronglyMeasurable
        refine ((integrableOn_Ioo_sub_rpow (by linarith : -1 < α - 1)).mul_const
          (cZeroNorm t₀ t₁ g)).mono'
          (hpow_m.smul (hg_cont.mono hsub |>.aestronglyMeasurable measurableSet_Ioo)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs using hg_bdd s hs
      have h_int_d : IntegrableOn
          (fun s ↦ (t - s) ^ (α - 1) • rlFractionalIntegral 1 t₀ d s) (Ioo t₀ t) volume := by
        have h_congr :
            (fun s ↦ (t - s) ^ (α - 1) • rlFractionalIntegral 1 t₀ d s)
              =ᵐ[volume.restrict (Ioo t₀ t)]
            fun s ↦ (t - s) ^ (α - 1) • g s - (t - s) ^ (α - 1) • g t₀ := by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
          rw [hftc s (hsub hs), smul_add, add_sub_cancel_left]
        exact (h_int_g.sub h_int_const).congr h_congr.symm
      rw [← integral_add h_int_d h_int_const]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [hftc s (hsub hs), smul_add, add_comm]
    rw [hR1, h_term1, h_term2, h_sum_g, ← rlFractionalIntegral_congr_ae hg_ae ht_mem.2,
      rlFractionalIntegral_comp_apply_of_one_le hα0 (sub_pos.mpr hα1) (by linarith) ht_mem.2 hf,
      add_sub_cancel]
  have hR_ae := ae_eq_of_rlFractionalIntegral_one_eq hR_lp hf h_prim_eq
  filter_upwards [hR_ae] with t ht_eq
  dsimp [R, pTerm, powerProfile] at ht_eq
  rw [← ht_eq, smul_smul, div_eq_mul_inv, add_sub_cancel_right]

/-- **Remark 1(i), continuous case (`\label{auxlatul1}`, lines 120–124)**:
If $\alpha \in (0, 1)$, $t_0 < t_1$, $f \in C([t_0, t_1]; X)$, and $J_{t_0, \cdot}^{1 - \alpha} f$
has weak derivative $D_{t_0, \cdot}^\alpha f = d \in L^1(t_0, t_1; X)$, then
$$J_{t_0, t}^\alpha [D_{t_0, \cdot}^\alpha f](t) = f(t)$$
for a.e. $t \in [t_0, t_1]$. -/
theorem remark1_i_ae_eq_of_continuousOn {α t₀ t₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t₀ < t₁)
    {f d : ℝ → X} (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hd : HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral (1 - α) t₀ f) d)
    (hd_lp : MemBochnerLp 1 t₀ t₁ d) :
    rlFractionalIntegral α t₀ d =ᵐ[volume.restrict (Icc t₀ t₁)] f := by
  have hf_lp : MemBochnerLp 1 t₀ t₁ f :=
    memLp_one_iff_integrable.mpr hf_cont.integrableOn_Icc
  have hg_cont : ContinuousOn (rlFractionalIntegral (1 - α) t₀ f) (Icc t₀ t₁) :=
    continuousOn_rlFractionalIntegral_of_continuousOn (sub_pos.mpr hα1) hf_cont
  have hae := remark1_i_ae_eq hα0 hα1 ht.le hf_lp hd hd_lp hg_cont EventuallyEq.rfl
  filter_upwards [hae] with t ht_eq
  rw [ht_eq, rlFractionalIntegral_self, smul_zero, sub_zero]

/-- **Remark 1(i), full $C([t_0, t_1]; X)$ regularity and vanishing at $t_0$ (lines 124–128)**:
If $\alpha \in (0, 1)$, $t_0 < t_1$, and both $f$ and $D_{t_0, \cdot}^\alpha f = d$ are continuous
on $[t_0, t_1]$, then $J_{t_0, \cdot}^\alpha d$ is continuous on $[t_0, t_1]$,
$J_{t_0, t}^\alpha d(t) = f(t)$ for every $t \in [t_0, t_1]$, $J_{t_0, t_0}^\alpha d(t_0) = 0$,
and $f(t_0) = 0$. -/
theorem remark1_i_pointwise_and_vanish {α t₀ t₁ : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (ht : t₀ < t₁)
    {f d : ℝ → X} (hf_cont : ContinuousOn f (Icc t₀ t₁))
    (hd : HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral (1 - α) t₀ f) d)
    (hd_cont : ContinuousOn d (Icc t₀ t₁)) :
    ContinuousOn (rlFractionalIntegral α t₀ d) (Icc t₀ t₁) ∧
      (∀ t ∈ Icc t₀ t₁, rlFractionalIntegral α t₀ d t = f t) ∧
      rlFractionalIntegral α t₀ d t₀ = 0 ∧
      f t₀ = 0 := by
  have hd_lp : MemBochnerLp 1 t₀ t₁ d :=
    memLp_one_iff_integrable.mpr hd_cont.integrableOn_Icc
  have hJd_cont : ContinuousOn (rlFractionalIntegral α t₀ d) (Icc t₀ t₁) :=
    continuousOn_rlFractionalIntegral_of_continuousOn hα0 hd_cont
  have hae := remark1_i_ae_eq_of_continuousOn hα0 hα1 ht hf_cont hd hd_lp
  have hpt : EqOn (rlFractionalIntegral α t₀ d) f (Icc t₀ t₁) :=
    eqOn_Icc_of_continuousOn_of_ae_eq ht hJd_cont hf_cont hae
  have h0 : rlFractionalIntegral α t₀ d t₀ = 0 := rlFractionalIntegral_self α t₀ d
  have hf0 : f t₀ = 0 := by
    rw [← hpt (left_mem_Icc.mpr ht.le), h0]
  exact ⟨hJd_cont, hpt, h0, hf0⟩

/-- **Remark 1(ii) (lines 130–135)**:
If $\alpha > 0$, $f' \in L^1(t_0, t_1; X)$, and $f(t) = \int_{t_0}^t f'(s) \, ds$ for a.e.
$t \in [t_0, t_1]$ (i.e. $f \in W^{1, 1}(t_0, t_1; X)$ with $f(t_0) = 0$), then
$J_{t_0, \cdot}^\alpha f$ has weak first derivative $J_{t_0, \cdot}^\alpha f'$ on $(t_0, t_1)$. -/
theorem remark1_ii_hasWeakDerivOnInterval {α t₀ t₁ : ℝ} (hα : 0 < α)
    {f f' : ℝ → X} (hf' : MemBochnerLp 1 t₀ t₁ f')
    (hf_ae : f =ᵐ[volume.restrict (Icc t₀ t₁)] rlFractionalIntegral 1 t₀ f') :
    HasWeakDerivOnInterval t₀ t₁ (rlFractionalIntegral α t₀ f)
      (rlFractionalIntegral α t₀ f') := by
  have hJf'_lp : MemBochnerLp 1 t₀ t₁ (rlFractionalIntegral α t₀ f') :=
    memBochnerLp_one_rlFractionalIntegral hα hf'
  have h1 := hasWeakDerivOnInterval_rlFractionalIntegral_one hJf'_lp
  refine h1.congr_ae ?_ EventuallyEq.rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht_mem
  rw [rlFractionalIntegral_congr_ae hf_ae ht_mem.2,
    rlFractionalIntegral_comp_apply_of_one_le zero_lt_one hα (by linarith) ht_mem.2 hf',
    rlFractionalIntegral_comp_apply_of_one_le hα zero_lt_one (by linarith) ht_mem.2 hf',
    add_comm]

/-- **Remark 1(ii), a.e. equality of weak derivative (lines 132–134)**:
Under the hypotheses of Remark 1(ii),
$\frac{d}{dt}[J_{t_0, t}^\alpha f(t)] = J_{t_0, t}^\alpha f'(t)$ for a.e. $t \in [t_0, t_1]$. -/
theorem remark1_ii_ae_eq {α t₀ t₁ : ℝ} (hα : 0 < α)
    {f f' : ℝ → X} (hf' : MemBochnerLp 1 t₀ t₁ f')
    (hf_ae : f =ᵐ[volume.restrict (Icc t₀ t₁)] rlFractionalIntegral 1 t₀ f') :
    weakDerivOnInterval t₀ t₁ (rlFractionalIntegral α t₀ f)
      =ᵐ[volume.restrict (Icc t₀ t₁)] rlFractionalIntegral α t₀ f' :=
  (remark1_ii_hasWeakDerivOnInterval hα hf' hf_ae).weakDerivOnInterval_ae_eq

end WeakDerivAndRemark1

end Papers.arxiv_2410_00830

end

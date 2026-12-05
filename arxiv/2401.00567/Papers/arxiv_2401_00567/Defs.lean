module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: el Houcein el Abdalaoui, Michael Lin, "Mean
   ergodic theorems in $L^r(\mu)$ and $H^r(\mathbb T)$, $0<r<1$", arXiv:2401.00567,
   https://arxiv.org/abs/2401.00567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import PaperLib.Analysis.Complex.UnivalentDistortion.HardySpace

/-!
# Core Definitions for `arXiv:2401.00567`

Defines the $L^r(\mu)$ ($0 < r < 1$) metric/integral structures (`MemLr`, `lrDist`, `TendstoLr`,
`norm_sub_rpow_le`), the Koopman operator $Tf = f \circ \theta$, Cesàro averages
$M_n(T)f = \frac{1}{n}\sum_{k=0}^{n-1} T^k f$, the coboundary range $(I - T)L^r(\mu)$ and its
$L^r$-metric closure, and the circle Hardy spaces $H^r(\mathbb{T})$.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2401_00567

section LrMetric

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- Membership in $L^r(\mu)$ for $0 < r < 1$: strongly measurable and $\int \|f\|^r\,d\mu < \infty$.
-/
@[expose] def MemLr (μ : Measure X) (r : ℝ) (f : X → E) : Prop :=
  AEStronglyMeasurable f μ ∧ Integrable (fun x ↦ ‖f x‖ ^ r) μ

theorem memLr_def (μ : Measure X) (r : ℝ) (f : X → E) :
    MemLr μ r f ↔ AEStronglyMeasurable f μ ∧ Integrable (fun x ↦ ‖f x‖ ^ r) μ := Iff.rfl

@[simp]
theorem memLr_iff {μ : Measure X} {r : ℝ} {f : X → E} :
    MemLr μ r f ↔ AEStronglyMeasurable f μ ∧ Integrable (fun x ↦ ‖f x‖ ^ r) μ := Iff.rfl

/-- The $L^r(\mu)$ invariant distance $d_r(f, g) = \int \|f - g\|^r\,d\mu$ for $0 < r < 1$. -/
@[expose] noncomputable def lrDist (μ : Measure X) (r : ℝ) (f g : X → E) : ℝ :=
  ∫ x, ‖f x - g x‖ ^ r ∂μ

theorem lrDist_def (μ : Measure X) (r : ℝ) (f g : X → E) :
    lrDist μ r f g = ∫ x, ‖f x - g x‖ ^ r ∂μ := rfl

@[simp]
theorem lrDist_apply (μ : Measure X) (r : ℝ) (f g : X → E) :
    lrDist μ r f g = ∫ x, ‖f x - g x‖ ^ r ∂μ := rfl

/-- Convergence $u_n \to f$ in the $L^r(\mu)$ metric: $f \in L^r(\mu)$, eventually
$u_n \in L^r(\mu)$ with $\|u_n - f\|^r$ integrable, and $\int \|u_n - f\|^r\,d\mu \to 0$. -/
@[expose] def TendstoLr (μ : Measure X) (r : ℝ) (u : ℕ → X → E) (f : X → E) : Prop :=
  MemLr μ r f ∧ (∀ᶠ n in atTop, MemLr μ r (u n)) ∧
    (∀ᶠ n in atTop, Integrable (fun x ↦ ‖u n x - f x‖ ^ r) μ) ∧
    Tendsto (fun n ↦ lrDist μ r (u n) f) atTop (nhds 0)

theorem tendstoLr_def (μ : Measure X) (r : ℝ) (u : ℕ → X → E) (f : X → E) :
    TendstoLr μ r u f ↔
      MemLr μ r f ∧ (∀ᶠ n in atTop, MemLr μ r (u n)) ∧
        (∀ᶠ n in atTop, Integrable (fun x ↦ ‖u n x - f x‖ ^ r) μ) ∧
        Tendsto (fun n ↦ lrDist μ r (u n) f) atTop (nhds 0) := Iff.rfl

theorem tendstoLr_iff {μ : Measure X} {r : ℝ} {u : ℕ → X → E} {f : X → E} :
    TendstoLr μ r u f ↔
      MemLr μ r f ∧ (∀ᶠ n in atTop, MemLr μ r (u n)) ∧
        (∀ᶠ n in atTop, Integrable (fun x ↦ ‖u n x - f x‖ ^ r) μ) ∧
        Tendsto (fun n ↦ lrDist μ r (u n) f) atTop (nhds 0) := Iff.rfl

theorem TendstoLr.memLr_limit {μ : Measure X} {r : ℝ} {u : ℕ → X → E} {f : X → E}
    (h : TendstoLr μ r u f) : MemLr μ r f := h.1

theorem TendstoLr.eventually_memLr {μ : Measure X} {r : ℝ} {u : ℕ → X → E} {f : X → E}
    (h : TendstoLr μ r u f) : ∀ᶠ n in atTop, MemLr μ r (u n) := h.2.1

theorem TendstoLr.eventually_integrable {μ : Measure X} {r : ℝ} {u : ℕ → X → E} {f : X → E}
    (h : TendstoLr μ r u f) : ∀ᶠ n in atTop, Integrable (fun x ↦ ‖u n x - f x‖ ^ r) μ :=
  h.2.2.1

theorem TendstoLr.tendsto_lrDist {μ : Measure X} {r : ℝ} {u : ℕ → X → E} {f : X → E}
    (h : TendstoLr μ r u f) : Tendsto (fun n ↦ lrDist μ r (u n) f) atTop (nhds 0) :=
  h.2.2.2

theorem lrDist_nonneg (μ : Measure X) (r : ℝ) (f g : X → E) : 0 ≤ lrDist μ r f g :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) r

theorem lrDist_self (μ : Measure X) {r : ℝ} (hr : 0 < r) (f : X → E) : lrDist μ r f f = 0 := by
  simp [Real.zero_rpow hr.ne']

theorem lrDist_comm (μ : Measure X) (r : ℝ) (f g : X → E) :
    lrDist μ r f g = lrDist μ r g f := by
  simp only [lrDist_apply]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [norm_sub_rev]

theorem lrDist_sub_right (μ : Measure X) (r : ℝ) (f g h : X → E) :
    lrDist μ r (f - h) (g - h) = lrDist μ r f g := by
  simp only [lrDist_apply, Pi.sub_apply, sub_sub_sub_cancel_right]

theorem lrDist_sub_zero (μ : Measure X) (r : ℝ) (f g : X → E) :
    lrDist μ r (f - g) 0 = lrDist μ r f g := by
  simp [lrDist_apply]

theorem lrDist_zero_sub (μ : Measure X) (r : ℝ) (f g : X → E) :
    lrDist μ r 0 (f - g) = lrDist μ r f g := by
  rw [lrDist_comm, lrDist_sub_zero]

theorem lrDist_congr_ae {μ : Measure X} {r : ℝ} {f₁ f₂ g₁ g₂ : X → E}
    (hf : f₁ =ᵐ[μ] f₂) (hg : g₁ =ᵐ[μ] g₂) : lrDist μ r f₁ g₁ = lrDist μ r f₂ g₂ := by
  simp only [lrDist_apply]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with x hfx hgx
  rw [hfx, hgx]

private lemma rpow_add_le_add_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr0 : 0 < r)
    (hr1 : r ≤ 1) : (a + b) ^ r ≤ a ^ r + b ^ r :=
  Real.rpow_add_le_add_rpow ha hb hr0.le hr1

/-- Norm $r$-subadditivity $\|u + v\|^r \le \|u\|^r + \|v\|^r$ for $0 < r \le 1$. -/
theorem norm_add_rpow_le {u v : E} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖u + v‖ ^ r ≤ ‖u‖ ^ r + ‖v‖ ^ r :=
  (Real.rpow_le_rpow (norm_nonneg _) (norm_add_le u v) hr0.le).trans
    (rpow_add_le_add_rpow (norm_nonneg u) (norm_nonneg v) hr0 hr1)

/-- Norm $r$-triangle inequality $\|u - w\|^r \le \|u - v\|^r + \|v - w\|^r$ for $0 < r \le 1$. -/
theorem norm_sub_rpow_le {u v w : E} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    ‖u - w‖ ^ r ≤ ‖u - v‖ ^ r + ‖v - w‖ ^ r := by
  simpa only [sub_add_sub_cancel] using norm_add_rpow_le (u := u - v) (v := v - w) hr0 hr1

theorem lrDist_triangle {μ : Measure X} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    {f g h : X → E} (hfg : Integrable (fun x ↦ ‖f x - g x‖ ^ r) μ)
    (hgh : Integrable (fun x ↦ ‖g x - h x‖ ^ r) μ) :
    lrDist μ r f h ≤ lrDist μ r f g + lrDist μ r g h := by
  simp only [lrDist_apply]
  rw [← integral_add hfg hgh]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (hfg.add hgh) (ae_of_all _ fun x ↦ norm_sub_rpow_le hr0 hr1)

theorem memLr_zero (μ : Measure X) {r : ℝ} (hr : 0 < r) : MemLr μ r (0 : X → E) :=
  ⟨aestronglyMeasurable_zero, by simp [Real.zero_rpow hr.ne']⟩

theorem memLr_const (μ : Measure X) [IsFiniteMeasure μ] (r : ℝ) (c : E) :
    MemLr μ r (fun _ ↦ c) :=
  ⟨aestronglyMeasurable_const, integrable_const _⟩

theorem MemLr.neg {μ : Measure X} {r : ℝ} {f : X → E} (hf : MemLr μ r f) : MemLr μ r (-f) :=
  ⟨hf.1.neg, by simpa using hf.2⟩

theorem MemLr.add {μ : Measure X} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f g : X → E}
    (hf : MemLr μ r f) (hg : MemLr μ r g) : MemLr μ r (f + g) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖(f + g) x‖ ^ r) μ :=
    (Real.continuous_rpow_const hr0.le).comp_aestronglyMeasurable (hf.1.add hg.1).norm
  refine (hf.2.add hg.2).mono' hmeas ?_
  filter_upwards with x
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact norm_add_rpow_le hr0 hr1

theorem MemLr.sub {μ : Measure X} {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f g : X → E}
    (hf : MemLr μ r f) (hg : MemLr μ r g) : MemLr μ r (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hr0 hr1 hg.neg

theorem MemLr.smul [NormedSpace ℝ E] {μ : Measure X} {r : ℝ} {f : X → E} (hf : MemLr μ r f)
    (c : ℝ) : MemLr μ r (c • f) := by
  refine ⟨hf.1.const_smul c, ?_⟩
  have h : (fun x ↦ ‖(c • f) x‖ ^ r) = fun x ↦ |c| ^ r * ‖f x‖ ^ r := by
    ext x
    simp [norm_smul, Real.mul_rpow (abs_nonneg c) (norm_nonneg (f x))]
  rw [h]
  exact hf.2.const_mul _

theorem lrDist_smul [NormedSpace ℝ E] (μ : Measure X) (r : ℝ) (c : ℝ)
    (f g : X → E) : lrDist μ r (c • f) (c • g) = |c| ^ r * lrDist μ r f g := by
  simp only [lrDist_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_eq_abs,
    Real.mul_rpow (abs_nonneg c) (norm_nonneg _), integral_const_mul]

/-- On a probability space, $\|f - g\|_{L^r}^r \le \|f - g\|_{L^1}^r$ for $0 < r < 1$. -/
theorem lrDist_le_integral_rpow {μ : Measure X} [IsProbabilityMeasure μ] {r : ℝ} (hr0 : 0 < r)
    (hr1 : r < 1) {f g : X → E} (hint : Integrable (fun x ↦ ‖f x - g x‖) μ) :
    lrDist μ r f g ≤ (∫ x, ‖f x - g x‖ ∂μ) ^ r := by
  set I := ∫ x, ‖f x - g x‖ ∂μ
  have hI_nonneg : 0 ≤ I := integral_nonneg fun _ ↦ norm_nonneg _
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hIpos
  · rw [← hI0, Real.zero_rpow hr0.ne']
    have hae : (fun x ↦ ‖f x - g x‖) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (f := fun x ↦ ‖f x - g x‖)
        (fun _ ↦ norm_nonneg _) hint).mp hI0.symm
    have hae_r : (fun x ↦ ‖f x - g x‖ ^ r) =ᵐ[μ] 0 := by
      filter_upwards [hae] with x hx
      simp [hx, Real.zero_rpow hr0.ne']
    rw [lrDist_apply, integral_congr_ae hae_r]
    simp only [Pi.zero_apply, integral_zero, le_rfl]
  · have hpoint : ∀ x, ‖f x - g x‖ ^ r ≤ (r * (‖f x - g x‖ / I) + (1 - r)) * I ^ r := by
      intro x
      have hy := Real.geom_mean_le_arith_mean2_weighted hr0.le (sub_nonneg.mpr hr1.le)
        (div_nonneg (norm_nonneg (f x - g x)) hIpos.le) zero_le_one (add_sub_cancel r 1)
      rw [Real.one_rpow, mul_one, mul_one] at hy
      have hmul := mul_le_mul_of_nonneg_right hy (Real.rpow_nonneg hIpos.le r)
      rwa [← Real.mul_rpow (div_nonneg (norm_nonneg (f x - g x)) hIpos.le) hIpos.le,
        div_mul_cancel₀ _ hIpos.ne'] at hmul
    have hdom : Integrable (fun x ↦ (r * (‖f x - g x‖ / I) + (1 - r)) * I ^ r) μ :=
      ((hint.div_const I).const_mul r |>.add (integrable_const (1 - r))).mul_const (I ^ r)
    have hmono := integral_mono_of_nonneg
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hdom (ae_of_all _ hpoint)
    have heval : ∫ x, (r * (‖f x - g x‖ / I) + (1 - r)) * I ^ r ∂μ = I ^ r := by
      rw [integral_mul_const, integral_add ((hint.div_const I).const_mul r) (integrable_const _),
        integral_const_mul, integral_div, integral_const, probReal_univ, one_smul]
      change (r * (I / I) + (1 - r)) * I ^ r = I ^ r
      rw [div_self hIpos.ne', mul_one, add_sub_cancel, one_mul]
    exact hmono.trans_eq heval

end LrMetric

section Koopman

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]

/-- The Koopman operator $Tf(x) = f(\theta x)$ induced by $\theta : X \to X$. -/
@[expose] def koopman (θ : X → X) (f : X → E) : X → E :=
  fun x ↦ f (θ x)

omit [MeasurableSpace X] [NormedAddCommGroup E] in
theorem koopman_def (θ : X → X) (f : X → E) : koopman θ f = fun x ↦ f (θ x) := rfl

omit [MeasurableSpace X] [NormedAddCommGroup E] in
@[simp]
theorem koopman_apply (θ : X → X) (f : X → E) (x : X) : koopman θ f x = f (θ x) := rfl

omit [MeasurableSpace X] [NormedAddCommGroup E] in
theorem koopman_iterate_apply (θ : X → X) (k : ℕ) (f : X → E) (x : X) :
    (koopman θ)^[k] f x = f (θ^[k] x) := by
  induction k generalizing f x with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply', ih]; rfl

theorem memLr_koopman {θ : X → X} {μ : Measure X} (hθ : MeasurePreserving θ μ μ) {r : ℝ}
    {f : X → E} (hf : MemLr μ r f) : MemLr μ r (koopman θ f) :=
  ⟨hf.1.comp_measurePreserving hθ, hθ.integrable_comp_of_integrable hf.2⟩

theorem memLr_koopman_iterate {θ : X → X} {μ : Measure X} (hθ : MeasurePreserving θ μ μ) {r : ℝ}
    {f : X → E} (hf : MemLr μ r f) (k : ℕ) : MemLr μ r ((koopman θ)^[k] f) := by
  induction k with
  | zero => exact hf
  | succ k ih => rw [Function.iterate_succ_apply']; exact memLr_koopman hθ ih

theorem lrDist_koopman {θ : X → X} {μ : Measure X} (hθ : MeasurePreserving θ μ μ) {r : ℝ}
    (hr : 0 ≤ r) {f g : X → E} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) :
    lrDist μ r (koopman θ f) (koopman θ g) = lrDist μ r f g := by
  simp only [lrDist_apply, koopman_apply]
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖f x - g x‖ ^ r) (Measure.map θ μ) :=
    hθ.map_eq.symm ▸ (Real.continuous_rpow_const hr).comp_aestronglyMeasurable (hf.sub hg).norm
  conv_rhs => rw [← hθ.map_eq]
  exact (integral_map hθ.aemeasurable hmeas).symm

/-- The Cesàro ergodic average $M_n(T)f = \frac{1}{n}\sum_{k=0}^{n-1} T^k f$. -/
@[expose] noncomputable def cesaroAvg [NormedSpace ℝ E] (θ : X → X) (n : ℕ) (f : X → E) : X → E :=
  fun x ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (koopman θ)^[k] f x

omit [MeasurableSpace X] in
theorem cesaroAvg_def [NormedSpace ℝ E] (θ : X → X) (n : ℕ) (f : X → E) :
    cesaroAvg θ n f = fun x ↦ ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (koopman θ)^[k] f x := rfl

omit [MeasurableSpace X] in
@[simp]
theorem cesaroAvg_apply [NormedSpace ℝ E] (θ : X → X) (n : ℕ) (f : X → E) (x : X) :
    cesaroAvg θ n f x = ((n : ℝ)⁻¹) • ∑ k ∈ Finset.range n, (koopman θ)^[k] f x := rfl

omit [MeasurableSpace X] in
theorem koopman_cesaroAvg [NormedSpace ℝ E] (θ : X → X) (n : ℕ) (f : X → E) :
    koopman θ (cesaroAvg θ n f) = cesaroAvg θ n (koopman θ f) := by
  ext x
  simp only [koopman_apply, cesaroAvg_apply, ← Function.iterate_succ_apply,
    Function.iterate_succ_apply']

omit [MeasurableSpace X] in
theorem nsmul_cesaroAvg_sub_koopman [NormedSpace ℝ E] (θ : X → X) (n : ℕ) (f : X → E) (x : X) :
    (n : ℝ) • (cesaroAvg θ n f x - koopman θ (cesaroAvg θ n f) x) =
      if n = 0 then 0 else f x - (koopman θ)^[n] f x := by
  split_ifs with hn
  · subst hn; simp
  · have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    simp only [cesaroAvg_apply, koopman_apply, ← smul_sub, smul_smul, mul_inv_cancel₀ hn',
      one_smul, ← Finset.sum_sub_distrib]
    have hstep : ∀ k, (koopman θ)^[k] f x - (koopman θ)^[k] f (θ x) =
        (koopman θ)^[k] f x - (koopman θ)^[k + 1] f x := fun k ↦ by
      rw [koopman_iterate_apply, koopman_iterate_apply, koopman_iterate_apply,
        Function.iterate_succ_apply]
    simp_rw [hstep]
    rw [Finset.sum_range_sub' (fun k ↦ (koopman θ)^[k] f x) n]
    simp

/-- The coboundary range $(I - T)L^r(\mu)$ (up to $\mu$-a.e. equality). -/
@[expose] def coboundarySet (θ : X → X) (μ : Measure X) (r : ℝ) : Set (X → E) :=
  {f : X → E | ∃ g, MemLr μ r g ∧ ∀ᵐ x ∂μ, f x = g x - koopman θ g x}

theorem coboundarySet_def (θ : X → X) (μ : Measure X) (r : ℝ) :
    coboundarySet θ μ r = {f : X → E | ∃ g, MemLr μ r g ∧ ∀ᵐ x ∂μ, f x = g x - koopman θ g x} :=
  rfl

@[simp]
theorem mem_coboundarySet_iff {θ : X → X} {μ : Measure X} {r : ℝ} {f : X → E} :
    f ∈ coboundarySet θ μ r ↔ ∃ g, MemLr μ r g ∧ ∀ᵐ x ∂μ, f x = g x - koopman θ g x := Iff.rfl

/-- Membership in the $L^r(\mu)$-metric closure $\overline{(I - T)L^r(\mu)}$. -/
@[expose] def InCoboundaryClosure (θ : X → X) (μ : Measure X) (r : ℝ) (f : X → E) : Prop :=
  MemLr μ r f ∧ ∀ ε > 0, ∃ h ∈ coboundarySet θ μ r,
    Integrable (fun x ↦ ‖f x - h x‖ ^ r) μ ∧ lrDist μ r f h < ε

theorem inCoboundaryClosure_def (θ : X → X) (μ : Measure X) (r : ℝ) (f : X → E) :
    InCoboundaryClosure θ μ r f ↔
      MemLr μ r f ∧ ∀ ε > 0, ∃ h ∈ coboundarySet θ μ r,
        Integrable (fun x ↦ ‖f x - h x‖ ^ r) μ ∧ lrDist μ r f h < ε := Iff.rfl

theorem inCoboundaryClosure_iff {θ : X → X} {μ : Measure X} {r : ℝ} {f : X → E} :
    InCoboundaryClosure θ μ r f ↔
      MemLr μ r f ∧ ∀ ε > 0, ∃ h ∈ coboundarySet θ μ r,
        Integrable (fun x ↦ ‖f x - h x‖ ^ r) μ ∧ lrDist μ r f h < ε := Iff.rfl

theorem InCoboundaryClosure.memLr {θ : X → X} {μ : Measure X} {r : ℝ} {f : X → E}
    (h : InCoboundaryClosure θ μ r f) : MemLr μ r f := h.1

end Koopman

section HardyCircle

/-- Normalized circle Lebesgue measure $\frac{dt}{2\pi}$ on $(0, 2\pi]$. -/
@[expose] noncomputable def circleMeasure : Measure ℝ :=
  ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi))

theorem circleMeasure_def :
    circleMeasure = ENNReal.ofReal (2 * Real.pi)⁻¹ • volume.restrict (Set.Ioc 0 (2 * Real.pi)) :=
  rfl

scoped instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure := by
  refine ⟨?_⟩
  rw [circleMeasure_def, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc,
    sub_zero, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity),
    inv_mul_cancel₀ Real.two_pi_pos.ne', ENNReal.ofReal_one]

/-- Boundary Hardy space $H^r(\mathbb{T})$ ($0 < r < 1$): functions $f : \mathbb{R} \to \mathbb{C}$
that arise as radial limits of some holomorphic $F \in H^r(\mathbb{D})$ along $R e^{it}$ as
$R \to 1^-$. -/
@[expose] def MemCircleHardy (r : ℝ) (f : ℝ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ Complex.InHardySpace r F ∧
    ∀ᵐ (t : ℝ) ∂circleMeasure,
      Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (f t))

theorem memCircleHardy_def (r : ℝ) (f : ℝ → ℂ) :
    MemCircleHardy r f ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ Complex.InHardySpace r F ∧
        ∀ᵐ (t : ℝ) ∂circleMeasure,
          Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
            (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := Iff.rfl

@[simp]
theorem memCircleHardy_iff {r : ℝ} {f : ℝ → ℂ} :
    MemCircleHardy r f ↔
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (Metric.ball 0 1) ∧ Complex.InHardySpace r F ∧
        ∀ᵐ (t : ℝ) ∂circleMeasure,
          Tendsto (fun R : ℝ ↦ F ((R : ℂ) * Complex.exp ((t : ℂ) * Complex.I)))
            (nhdsWithin 1 (Set.Iio 1)) (nhds (f t)) := Iff.rfl

end HardyCircle

end Papers.arxiv_2401_00567

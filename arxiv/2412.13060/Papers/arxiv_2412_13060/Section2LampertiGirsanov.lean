module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Devika Khurana, Sascha Desmettre, Evelyn Buckwar, "Exact simulation of the first-passage time of
SDEs to time-dependent thresholds", arXiv:2412.13060 (v1), https://arxiv.org/abs/2412.13060.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Diffusion.LampertiTransform
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.StochasticCalculus.Girsanov
public import PaperLib.Probability.StochasticCalculus.ItoFormula.ItoProcess
public import TauCeti.Probability.Process.HittingTime.Countable

/-!
# Section 2 (Part I): Core Potentials, Lamperti Reduction, and Stopping-Time Girsanov

This module formalizes the foundational definitions, Lamperti coordinate reduction, and
stopping-time Girsanov change-of-measure results in Section 2 of Khurana, Desmettre, and Buckwar
(`arXiv:2412.13060v1`).

## Main declarations

* `Papers.«arxiv-2412.13060».gamma1`, `gamma2`, `driftPotential`, `pathExpWeight`,
  `shiftedGamma1`, `shiftedGamma2`, `rejectionDomain`, `acceptedDensity`: Section 2 potentials,
  path weights, shifted nonnegativity transforms, Poisson rejection domain, and accepted density.
* `Papers.«arxiv-2412.13060».isItoProcess_lampertiTransform`, `hittingAfter_orderIso_eq`,
  `hittingAfter_lampertiOrderIso_eq`: pathwise Itô-process Lamperti reduction and first-passage
  invariance under order isomorphisms.
* `Papers.«arxiv-2412.13060».girsanov_stopping_time_finite_horizon`,
  `girsanov_stopping_time_novikov`, `girsanov_unbounded_stopping_time`,
  `girsanov_direction_variance_gt_one`, `exists_wiener_girsanov_direction_counterexample`:
  stopping-time Girsanov theorems and variance-positivity disproof of the uninverted
  $M_{\mathcal{T}}$ direction on Wiener space.

## Source correspondence

* `arXiv:2412.13060v1`, Section 2 (lines 169–211 and 223–282).

## Formalization notes

* In Section 2 (`main.tex` lines 191 and 199), displaying
  $d\mathbb{Q} = M_{\mathcal{T}}\,d\mathbb{P}$ alongside $\mathbb{E}_{\mathbb{P}}[\Psi] =
  \mathbb{E}_{\mathbb{Q}}[\Psi M_{\mathcal{T}}]$ places the same density $M_{\mathcal{T}}$ on
  the right-hand side of both relations; for non-constant $M_{\mathcal{T}} > 0$ with
  $\mathbb{E}_{\mathbb{P}}[M_{\mathcal{T}}] = 1$, strict $L^2$ variance positivity gives
  $\mathbb{E}_{\mathbb{Q}}[M_{\mathcal{T}}] = \mathbb{E}_{\mathbb{P}}[M_{\mathcal{T}}^2] > 1 =
  \mathbb{E}_{\mathbb{P}}[1]$ (whereas $\mathbb{E}_{\mathbb{Q}}[\Psi] =
  \mathbb{E}_{\mathbb{P}}[\Psi M_{\mathcal{T}}]$, $\mathbb{E}_{\mathbb{P}}[\Psi] =
  \mathbb{E}_{\mathbb{Q}}[\Psi M_{\mathcal{T}}^{-1}]$, or $d\mathbb{P} =
  M_{\mathcal{T}}\,d\mathbb{Q}$ is intended, matching lines 241–261).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2412_13060

/-! ### 1. Core Section 2 Definitions, Calculus, and Planar Subgraph Volume -/

section CoreDefs

/-- Boundary-drift auxiliary function $\gamma_1(t) = -\alpha(\beta(t))\,\beta'(t)$. -/
def gamma1 (α β : ℝ → ℝ) (t : ℝ) : ℝ := -(α (β t) * deriv β t)

/-- Function-level unfolding of `gamma1`. -/
theorem gamma1_def (α β : ℝ → ℝ) : gamma1 α β = fun t ↦ -(α (β t) * deriv β t) := rfl

/-- Pointwise evaluation of `gamma1`. -/
@[simp, grind =]
theorem gamma1_apply (α β : ℝ → ℝ) (t : ℝ) : gamma1 α β t = -(α (β t) * deriv β t) := rfl

/-- Spatial-drift auxiliary potential $\gamma_2(x) = (\alpha'(x) + \alpha(x)^2) / 2$. -/
def gamma2 (α : ℝ → ℝ) (x : ℝ) : ℝ := (deriv α x + (α x) ^ 2) / 2

/-- Function-level unfolding of `gamma2`. -/
theorem gamma2_def (α : ℝ → ℝ) : gamma2 α = fun x ↦ (deriv α x + (α x) ^ 2) / 2 := rfl

/-- Pointwise evaluation of `gamma2`. -/
@[simp, grind =]
theorem gamma2_apply (α : ℝ → ℝ) (x : ℝ) : gamma2 α x = (deriv α x + (α x) ^ 2) / 2 := rfl

/-- Drift antiderivative $A(x) = \int_a^x \alpha(u)\,\mathrm{d}u$. -/
def driftPotential (α : ℝ → ℝ) (a x : ℝ) : ℝ := ∫ u in a..x, α u

/-- Function-level unfolding of `driftPotential`. -/
theorem driftPotential_def (α : ℝ → ℝ) (a : ℝ) : driftPotential α a = fun x ↦ ∫ u in a..x, α u :=
  rfl

/-- Pointwise evaluation of `driftPotential`. -/
@[simp, grind =]
theorem driftPotential_apply (α : ℝ → ℝ) (a x : ℝ) : driftPotential α a x = ∫ u in a..x, α u := rfl

/-- At the anchor point $a$, `driftPotential α a a` vanishes. -/
theorem driftPotential_self (α : ℝ → ℝ) (a : ℝ) : driftPotential α a a = 0 := by
  simp [driftPotential_apply]

/-- Pointwise derivative `HasDerivAt` of `driftPotential` for continuous $\alpha$. -/
theorem hasDerivAt_driftPotential {α : ℝ → ℝ} (hα : Continuous α) (a x : ℝ) :
    HasDerivAt (driftPotential α a) (α x) x :=
  (hα.integral_hasStrictDerivAt a x).hasDerivAt

/-- First derivative `deriv (driftPotential α a) x = α x` for continuous $\alpha$. -/
theorem deriv_driftPotential {α : ℝ → ℝ} (hα : Continuous α) (a x : ℝ) :
    deriv (driftPotential α a) x = α x :=
  (hasDerivAt_driftPotential hα a x).deriv

/-- Global $C^2(\mathbb{R})$ smoothness of `driftPotential α a` for $\alpha \in C^1(\mathbb{R})$. -/
theorem contDiff_driftPotential {α : ℝ → ℝ} (hα : ContDiff ℝ 1 α) (a : ℝ) :
    ContDiff ℝ 2 (driftPotential α a) := by
  have hd : deriv (driftPotential α a) = α := funext (deriv_driftPotential hα.continuous a)
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun x ↦ (hasDerivAt_driftPotential hα.continuous a x).differentiableAt, by simp, ?_⟩
  rw [hd]; exact hα

/-- Fundamental theorem of calculus along a $C^1$ boundary $\beta$:
$A(\beta(t)) - A(\beta(0)) = -\int_0^t \gamma_1(s)\,\mathrm{d}s$. -/
theorem driftPotential_sub_eq_neg_integral_gamma1 {α β : ℝ → ℝ}
    (hα : ContDiff ℝ 1 α) (hβ : ContDiff ℝ 1 β) (a t : ℝ) :
    driftPotential α a (β t) - driftPotential α a (β 0) = -(∫ s in (0 : ℝ)..t, gamma1 α β s) := by
  have hcomp : ∀ s : ℝ,
      HasDerivAt (fun u ↦ driftPotential α a (β u)) (α (β s) * deriv β s) s := fun s ↦
    (hasDerivAt_driftPotential hα.continuous a (β s)).comp s
      (hβ.differentiable one_ne_zero s).hasDerivAt
  have hint : IntervalIntegrable (fun s ↦ α (β s) * deriv β s) volume 0 t :=
    ((hα.continuous.comp hβ.continuous).mul (hβ.continuous_deriv le_rfl)).intervalIntegrable 0 t
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hcomp s) hint
  have hneg : (∫ s in (0 : ℝ)..t, gamma1 α β s) = -(∫ s in (0 : ℝ)..t, α (β s) * deriv β s) := by
    simp_rw [gamma1_apply, intervalIntegral.integral_neg]
  linarith

/-- Pathwise exponential acceptance weight
$\exp\bigl(-\int_0^t (\gamma_1(s) + \gamma_2(X_s(\omega)))\,\mathrm{d}s\bigr)$. -/
def pathExpWeight {Ω : Type*} (γ₁ γ₂ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), (γ₁ s + γ₂ (X s.toNNReal ω))))

/-- Function-level unfolding of `pathExpWeight`. -/
theorem pathExpWeight_def {Ω : Type*} (γ₁ γ₂ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) :
    pathExpWeight γ₁ γ₂ X = fun (t : ℝ≥0) (ω : Ω) ↦
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), (γ₁ s + γ₂ (X s.toNNReal ω)))) := rfl

/-- Pointwise evaluation of `pathExpWeight`. -/
@[simp, grind =]
theorem pathExpWeight_apply {Ω : Type*} (γ₁ γ₂ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    pathExpWeight γ₁ γ₂ X t ω =
      Real.exp (-(∫ s in (0 : ℝ)..(t : ℝ), (γ₁ s + γ₂ (X s.toNNReal ω)))) := rfl

/-- Strict positivity of `pathExpWeight` everywhere. -/
theorem pathExpWeight_pos {Ω : Type*} (γ₁ γ₂ : ℝ → ℝ) (X : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    0 < pathExpWeight γ₁ γ₂ X t ω := Real.exp_pos _

/-- Upper bound `pathExpWeight γ₁ γ₂ X t ω ≤ 1` when $\gamma_1(s) + \gamma_2(X_s(\omega)) \ge 0$
across $s \in [0, t]$. -/
theorem pathExpWeight_le_one_of_nonneg {Ω : Type*} {γ₁ γ₂ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω}
    (hnn : ∀ s ∈ Set.Icc (0 : ℝ) (t : ℝ), 0 ≤ γ₁ s + γ₂ (X s.toNNReal ω)) :
    pathExpWeight γ₁ γ₂ X t ω ≤ 1 := by
  rw [pathExpWeight_apply]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (intervalIntegral.integral_nonneg t.coe_nonneg hnn))

/-- Lower-bound-shifted boundary potential $\gamma_1^\star(t) = \gamma_1(t) - k_1$. -/
def shiftedGamma1 (γ₁ : ℝ → ℝ) (k₁ t : ℝ) : ℝ := γ₁ t - k₁

/-- Function-level unfolding of `shiftedGamma1`. -/
theorem shiftedGamma1_def (γ₁ : ℝ → ℝ) (k₁ : ℝ) : shiftedGamma1 γ₁ k₁ = fun t ↦ γ₁ t - k₁ := rfl

/-- Pointwise evaluation of `shiftedGamma1`. -/
@[simp, grind =]
theorem shiftedGamma1_apply (γ₁ : ℝ → ℝ) (k₁ t : ℝ) : shiftedGamma1 γ₁ k₁ t = γ₁ t - k₁ := rfl

/-- Lower-bound-shifted spatial potential $\gamma_2^\star(x) = \gamma_2(x) - k_2$. -/
def shiftedGamma2 (γ₂ : ℝ → ℝ) (k₂ x : ℝ) : ℝ := γ₂ x - k₂

/-- Function-level unfolding of `shiftedGamma2`. -/
theorem shiftedGamma2_def (γ₂ : ℝ → ℝ) (k₂ : ℝ) : shiftedGamma2 γ₂ k₂ = fun x ↦ γ₂ x - k₂ := rfl

/-- Pointwise evaluation of `shiftedGamma2`. -/
@[simp, grind =]
theorem shiftedGamma2_apply (γ₂ : ℝ → ℝ) (k₂ x : ℝ) : shiftedGamma2 γ₂ k₂ x = γ₂ x - k₂ := rfl

/-- Pointwise nonnegativity of `shiftedGamma1 γ₁ k₁ t + shiftedGamma2 γ₂ k₂ x` whenever
$k_1 \le \gamma_1(t)$ and $k_2 \le \gamma_2(x)$. -/
theorem shiftedGamma_add_nonneg {γ₁ γ₂ : ℝ → ℝ} {k₁ k₂ t x : ℝ}
    (hk₁ : k₁ ≤ γ₁ t) (hk₂ : k₂ ≤ γ₂ x) :
    0 ≤ shiftedGamma1 γ₁ k₁ t + shiftedGamma2 γ₂ k₂ x := by
  simp only [shiftedGamma1_apply, shiftedGamma2_apply]; linarith

/-- Exponential factorization of `pathExpWeight` under shifting by $(k_1, k_2)$:
`pathExpWeight γ₁ γ₂ X t ω = exp (-(k₁ + k₂) * t) * pathExpWeight γ₁* γ₂* X t ω`. -/
theorem pathExpWeight_shiftedGamma_eq {Ω : Type*} {γ₁ γ₂ : ℝ → ℝ} {X : ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {ω : Ω} (k₁ k₂ : ℝ)
    (hint : IntervalIntegrable (fun s ↦ γ₁ s + γ₂ (X s.toNNReal ω)) volume 0 (t : ℝ)) :
    pathExpWeight γ₁ γ₂ X t ω = Real.exp (-(k₁ + k₂) * (t : ℝ)) *
      pathExpWeight (shiftedGamma1 γ₁ k₁) (shiftedGamma2 γ₂ k₂) X t ω := by
  rw [pathExpWeight_apply, pathExpWeight_apply, ← Real.exp_add]; congr 1
  have hrew : (fun s : ℝ ↦ shiftedGamma1 γ₁ k₁ s + shiftedGamma2 γ₂ k₂ (X s.toNNReal ω)) =
      fun s ↦ (γ₁ s + γ₂ (X s.toNNReal ω)) - (k₁ + k₂) := by
    ext s; simp only [shiftedGamma1_apply, shiftedGamma2_apply]; ring
  rw [hrew, intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring

/-- Planar Poisson rejection domain
$D = \{(t, u) \in [0, T] \times B_2 \mid 0 \le u \le g(t)\}$. -/
def rejectionDomain (g : ℝ → ℝ) (T : ℝ) (B₂ : Set ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ B₂ ∧ 0 ≤ p.2 ∧ p.2 ≤ g p.1}

/-- Function-level unfolding of `rejectionDomain`. -/
theorem rejectionDomain_def (g : ℝ → ℝ) (T : ℝ) (B₂ : Set ℝ) :
    rejectionDomain g T B₂ = {p | p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ B₂ ∧ 0 ≤ p.2 ∧ p.2 ≤ g p.1} := rfl

/-- Membership characterization for `rejectionDomain`. -/
@[simp, grind =]
theorem mem_rejectionDomain {g : ℝ → ℝ} {T : ℝ} {B₂ : Set ℝ} {p : ℝ × ℝ} :
    p ∈ rejectionDomain g T B₂ ↔ p.1 ∈ Set.Icc 0 T ∧ p.2 ∈ B₂ ∧ 0 ≤ p.2 ∧ p.2 ≤ g p.1 := Iff.rfl

/-- Borel measurability of `rejectionDomain g T B₂` when $g$ is continuous on $[0, T]$ and $B_2$ is
measurable. -/
theorem measurableSet_rejectionDomain {g : ℝ → ℝ} {T : ℝ} {B₂ : Set ℝ}
    (hg : ContinuousOn g (Set.Icc 0 T)) (hB₂ : MeasurableSet B₂) :
    MeasurableSet (rejectionDomain g T B₂) := by
  let S : Set ℝ := Set.Icc 0 T
  have heq : rejectionDomain g T B₂ =
      (Prod.fst ⁻¹' S) ∩ (Prod.snd ⁻¹' B₂) ∩ (Prod.snd ⁻¹' Set.Ici 0) ∩
        {p : ℝ × ℝ | p.2 ≤ S.indicator g p.1} := by
    ext ⟨t, u⟩
    simp only [mem_rejectionDomain, S, mem_inter_iff, mem_preimage, mem_Ici, mem_ofPred_eq]
    exact ⟨fun ⟨ht, huB, hu0, hug⟩ ↦ ⟨⟨⟨ht, huB⟩, hu0⟩, by rwa [indicator_of_mem ht]⟩,
      fun ⟨⟨⟨ht, huB⟩, hu0⟩, hug⟩ ↦ ⟨ht, huB, hu0, by rwa [indicator_of_mem ht] at hug⟩⟩
  rw [heq]
  have h1 : Measurable (S.domRestrict (S.indicator g)) := by
    rw [show S.domRestrict (S.indicator g) = S.domRestrict g from funext fun ⟨x, hx⟩ ↦
      indicator_of_mem hx g]
    exact (continuousOn_iff_continuous_domRestrict.mp hg).measurable
  have h2 : Measurable (Sᶜ.domRestrict (S.indicator g)) := by
    rw [show Sᶜ.domRestrict (S.indicator g) = 0 from funext fun ⟨x, hx⟩ ↦ indicator_of_notMem hx g]
    exact measurable_const
  have hg_meas : Measurable (S.indicator g) :=
    measurable_of_restrict_of_restrict_compl measurableSet_Icc h1 h2
  exact (((measurable_fst measurableSet_Icc).inter (measurable_snd hB₂)).inter
    (measurable_snd measurableSet_Ici)).inter
    (measurableSet_le measurable_snd (hg_meas.comp measurable_fst))

/-- Product Lebesgue measure of `rejectionDomain g T B₂` equals
`ENNReal.ofReal (∫ t in (0 : ℝ)..T, g t)` when $0 \le T$, $g$ is continuous and nonnegative on
$[0, T]$, and $[0, g(t)] \subseteq B_2$ for all $t \in [0, T]$. -/
theorem prod_volume_rejectionDomain_eq {g : ℝ → ℝ} {T : ℝ} {B₂ : Set ℝ}
    (hT : 0 ≤ T) (hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hg_nn : ∀ t ∈ Set.Icc 0 T, 0 ≤ g t) (hB₂ : MeasurableSet B₂)
    (hB₂_sub : ∀ t ∈ Set.Icc 0 T, Set.Icc 0 (g t) ⊆ B₂) :
    (volume.prod (volume : Measure ℝ)) (rejectionDomain g T B₂) =
      ENNReal.ofReal (∫ t in (0 : ℝ)..T, g t) := by
  rw [Measure.prod_apply (measurableSet_rejectionDomain hg_cont hB₂)]
  have hslice : (fun t : ℝ ↦ (volume : Measure ℝ) (Prod.mk t ⁻¹' rejectionDomain g T B₂)) =
      (Set.Icc 0 T).indicator (fun t ↦ ENNReal.ofReal (g t)) := by
    ext t; by_cases ht : t ∈ Set.Icc 0 T
    · rw [indicator_of_mem ht]
      have hset : Prod.mk t ⁻¹' rejectionDomain g T B₂ = Set.Icc 0 (g t) := by
        ext u; simp only [mem_preimage, mem_rejectionDomain, mem_Icc, ht, true_and]
        exact ⟨fun ⟨_, hu0, hug⟩ ↦ ⟨hu0, hug⟩,
          fun ⟨hu0, hug⟩ ↦ ⟨hB₂_sub t ht ⟨hu0, hug⟩, hu0, hug⟩⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [indicator_of_notMem ht]
      have hemp : Prod.mk t ⁻¹' rejectionDomain g T B₂ = ∅ := by ext u; simp [ht]
      rw [hemp, measure_empty]
  rw [hslice, lintegral_indicator measurableSet_Icc,
    ← ofReal_integral_eq_lintegral_ofReal hg_cont.integrableOn_Icc
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hg_nn t ht),
    intervalIntegral.integral_of_le hT, setIntegral_congr_set Ioc_ae_eq_Icc]

/-- Normalized output probability density $f_\tau(t) = N_c^{-1} \eta(t) f_{\tau_\beta^W}(t)$
with $N_c = \int_{(0, \infty)} \eta(s) f_{\tau_\beta^W}(s)\,\mathrm{d}s$. -/
def acceptedDensity (η fW : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in Set.Ioi (0 : ℝ), η s * fW s)⁻¹ * (η t * fW t)

/-- Function-level unfolding of `acceptedDensity`. -/
theorem acceptedDensity_def (η fW : ℝ → ℝ) :
    acceptedDensity η fW = fun t ↦ (∫ s in Set.Ioi (0 : ℝ), η s * fW s)⁻¹ * (η t * fW t) := rfl

/-- Pointwise evaluation of `acceptedDensity`. -/
@[simp, grind =]
theorem acceptedDensity_apply (η fW : ℝ → ℝ) (t : ℝ) :
    acceptedDensity η fW t = (∫ s in Set.Ioi (0 : ℝ), η s * fW s)⁻¹ * (η t * fW t) := rfl

end CoreDefs

/-! ### 2. Lamperti Coordinate Reduction and First-Passage Time Invariance -/

section LampertiReduction

/-- **Pathwise Itô-process Lamperti reduction**: if $Y$ solves the time-homogeneous SDE
$\mathrm{d}Y_t = \mu(Y_t)\,\mathrm{d}t + \sigma(Y_t)\,\mathrm{d}B_t$ with
$\sigma \in C^1(\mathbb{R})$ and $\sigma > 0$ everywhere, then $X_t = \Lambda_{\sigma, y_0}(Y_t)$
satisfies `IsItoProcess` with unit diffusion and drift `lampertiReducedDrift μ σ y₀ (X t ω)`. -/
theorem isItoProcess_lampertiTransform {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω} {Y : ℝ≥0 → Ω → ℝ}
    (μ : ℝ → ℝ) {σ : ℝ → ℝ} (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) (y₀ : ℝ)
    (hY : IsItoProcess ℱ B P Y (fun t ω ↦ μ (Y t ω)) (fun t ω ↦ σ (Y t ω))) :
    IsItoProcess ℱ B P (fun t ω ↦ lampertiTransform σ y₀ (Y t ω))
      (fun t ω ↦ lampertiReducedDrift μ σ y₀ (lampertiTransform σ y₀ (Y t ω))) 1 := by
  have hcomp := hY.comp_contDiff (contDiff_lampertiTransform hσ hσ_pos y₀)
  have hμ_eq : (fun t ω ↦ deriv (lampertiTransform σ y₀) (Y t ω) * μ (Y t ω) +
        (1 / 2) * deriv (deriv (lampertiTransform σ y₀)) (Y t ω) * (σ (Y t ω)) ^ 2) =
      fun t ω ↦ lampertiReducedDrift μ σ y₀ (lampertiTransform σ y₀ (Y t ω)) := by
    ext t ω; have hne : σ (Y t ω) ≠ 0 := (hσ_pos (Y t ω)).ne'
    rw [deriv_lampertiTransform hσ hσ_pos y₀ (Y t ω),
      deriv_deriv_lampertiTransform hσ hσ_pos y₀ (Y t ω),
      lampertiReducedDrift_lampertiTransform μ hσ hσ_pos y₀ (Y t ω)]
    field_simp [hne]; ring
  have hσ_eq : (fun t ω ↦ deriv (lampertiTransform σ y₀) (Y t ω) * σ (Y t ω)) = 1 := by
    ext t ω
    change deriv (lampertiTransform σ y₀) (Y t ω) * σ (Y t ω) = 1
    rw [deriv_lampertiTransform hσ hσ_pos y₀ (Y t ω), one_div,
      inv_mul_cancel₀ (hσ_pos (Y t ω)).ne']
  rwa [hμ_eq, hσ_eq] at hcomp

/-- **First-passage-time invariance under order isomorphisms**: for any order isomorphism
$F : \mathbb{R} \simeq_o \mathbb{R}$, the hitting time of $\{Y_t \ge \beta(t)\}$ coincides
identically with the hitting time of $\{F(Y_t) \ge F(\beta(t))\}$. -/
theorem hittingAfter_orderIso_eq {Ω : Type*} (F : ℝ ≃o ℝ) (Y : ℝ≥0 → Ω → ℝ) (β : ℝ → ℝ) (ω : Ω) :
    hittingAfter (fun t ω' ↦ Y t ω' - β (t : ℝ)) (Set.Ici 0) 0 ω =
      hittingAfter (fun t ω' ↦ F (Y t ω') - F (β (t : ℝ))) (Set.Ici 0) 0 ω := by
  have hiff : ∀ t : ℝ≥0, Y t ω - β (t : ℝ) ∈ Set.Ici (0 : ℝ) ↔
      F (Y t ω) - F (β (t : ℝ)) ∈ Set.Ici (0 : ℝ) := fun t ↦ by
    simp only [mem_Ici, sub_nonneg, OrderIso.le_iff_le]
  classical simp only [hittingAfter_def]; simp_rw [hiff]

/-- **First-passage-time invariance under `lampertiOrderIso`**: transforming both $Y_t$ and the
moving threshold $\beta(t)$ by `lampertiOrderIso` leaves the first-passage time invariant. -/
theorem hittingAfter_lampertiOrderIso_eq {Ω : Type*} {σ : ℝ → ℝ}
    (hσ : ContDiff ℝ 1 σ) (hσ_pos : ∀ x, 0 < σ x) {y₀ : ℝ}
    (htop : Tendsto (lampertiTransform σ y₀) atTop atTop)
    (hbot : Tendsto (lampertiTransform σ y₀) atBot atBot)
    (Y : ℝ≥0 → Ω → ℝ) (β : ℝ → ℝ) (ω : Ω) :
    hittingAfter (fun t ω' ↦ Y t ω' - β (t : ℝ)) (Set.Ici 0) 0 ω =
      hittingAfter (fun t ω' ↦
        lampertiTransform σ y₀ (Y t ω') - lampertiTransform σ y₀ (β (t : ℝ))) (Set.Ici 0) 0 ω := by
  simpa only [lampertiOrderIso_apply] using
    hittingAfter_orderIso_eq (lampertiOrderIso hσ hσ_pos htop hbot) Y β ω

end LampertiReduction

/-! ### 3. Stopping-Time Girsanov Transformation and Direction Counterexample -/

section StoppingTimeGirsanov

/-- **Stopping-time Girsanov theorem on a finite horizon `[0, T]`**: cutting off a locally
Brownian-integrable drift $H$ at an $\mathcal{F}$-stopping time $\tau$ yields a stochastic
exponential indistinguishable from `stoppedProcess (hW.stochasticExp H) τ`, makes
`girsanovDrift W H_τ T` a continuous filtered Brownian motion under
`Q = girsanovMeasure P (hW.stochasticExp H_τ) T`, and gives forward and inverse density
change-of-measure formulas. -/
theorem girsanov_stopping_time_finite_horizon {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0}
    (hZ_mart : Martingale (fun t ↦ hW.stochasticExp
      (fun (s : ℝ≥0) ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0) (min t T)) ℱ P) :
    let Hτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0
    let Q : Measure Ω := girsanovMeasure P (hW.stochasticExp Hτ) T
    (stoppedProcess (hW.stochasticExp H) τ ≡ᵐ[P] hW.stochasticExp Hτ) ∧
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovDrift W Hτ T) Q ∧
      IsBrownianReal (girsanovDrift W Hτ T) Q ∧
      (∀ Ψ : Ω → ℝ, (∫ ω, Ψ ω ∂Q = ∫ ω, Ψ ω * hW.stochasticExp Hτ T ω ∂P) ∧
        (∫ ω, Ψ ω ∂P = ∫ ω, Ψ ω * (hW.stochasticExp Hτ T ω)⁻¹ ∂Q)) := by
  intro Hτ Q
  have : IsProbabilityMeasure P := (hW.hasLaw_eval 0).isProbabilityMeasure
  have hHτ : LocallyBrownianIntegrable ℱ P Hτ := hH.ite_le hτ
  obtain ⟨hQ_prob, hQP, hPQ, hWQ⟩ := hW.isFilteredPreBrownianReal_girsanovDrift hc hHτ hZ_mart
  have hZT_int : Integrable (hW.stochasticExp Hτ T) P := by
    simpa only [min_self] using hZ_mart.integrable T
  have hZT_aem : AEMeasurable (hW.stochasticExp Hτ T) P := hZT_int.aestronglyMeasurable.aemeasurable
  have hZT_nn : ∀ᵐ ω ∂P, 0 ≤ hW.stochasticExp Hτ T ω :=
    .of_forall fun ω ↦ hW.stochasticExp_nonneg Hτ T ω
  refine ⟨hW.stoppedProcess_stochasticExp_indist hc hH hτ, hQ_prob, hQP, hPQ, hWQ,
    hW.isBrownianReal_girsanovDrift hc hHτ hZ_mart, fun Ψ ↦ ⟨?_, ?_⟩⟩
  · have hset := setIntegral_girsanovMeasure_eq (P := P) (Z := hW.stochasticExp Hτ) (T := T)
      hZT_aem hZT_nn MeasurableSet.univ Ψ
    simp only [Measure.restrict_univ, smul_eq_mul] at hset
    rw [hset]; exact integral_congr_ae (.of_forall fun ω ↦ mul_comm _ _)
  · have hset := setIntegral_girsanovMeasure_eq (P := P) (Z := hW.stochasticExp Hτ) (T := T)
      hZT_aem hZT_nn MeasurableSet.univ (fun ω ↦ Ψ ω * (hW.stochasticExp Hτ T ω)⁻¹)
    simp only [Measure.restrict_univ, smul_eq_mul] at hset
    rw [hset]; refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only; rw [mul_comm (hW.stochasticExp Hτ T ω), mul_assoc,
      inv_mul_cancel₀ (hW.stochasticExp_pos Hτ T ω).ne', mul_one]

/-- **Novikov corollary for stopping-time Girsanov on `[0, T]`**: Novikov's exponential
integrability condition for the stopped integrand $H \mathbf{1}_{\llbracket 0, \tau \rrbracket}$
implies the full finite-horizon stopping-time Girsanov conclusion. -/
theorem girsanov_stopping_time_novikov {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {W H : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hW : IsFilteredPreBrownianReal ℱ W P) (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    (hH : LocallyBrownianIntegrable ℱ P H) {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime ℱ τ)
    {T : ℝ≥0} (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar
      (fun (s : ℝ≥0) ω' ↦ if (s : WithTop ℝ≥0) ≤ τ ω' then H s ω' else 0) T ω)) P) :
    let Hτ : ℝ≥0 → Ω → ℝ := fun s ω ↦ if (s : WithTop ℝ≥0) ≤ τ ω then H s ω else 0
    let Q : Measure Ω := girsanovMeasure P (hW.stochasticExp Hτ) T
    (stoppedProcess (hW.stochasticExp H) τ ≡ᵐ[P] hW.stochasticExp Hτ) ∧
      IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      IsFilteredPreBrownianReal ℱ (girsanovDrift W Hτ T) Q ∧
      IsBrownianReal (girsanovDrift W Hτ T) Q ∧
      (∀ Ψ : Ω → ℝ, (∫ ω, Ψ ω ∂Q = ∫ ω, Ψ ω * hW.stochasticExp Hτ T ω ∂P) ∧
        (∫ ω, Ψ ω ∂P = ∫ ω, Ψ ω * (hW.stochasticExp Hτ T ω)⁻¹ ∂Q)) :=
  girsanov_stopping_time_finite_horizon hW hc hH hτ
    (hW.martingale_stochasticExp_min_of_novikov hc (hH.ite_le hτ) hNov)

/-- **Unbounded stopping-time change-of-measure formula**: when $P = Q.\mathrm{withDensity}(Z_\tau)$
for a nonnegative integrable density $Z_\tau$ with $\int Z_\tau\,\mathrm{d}Q = 1$, $P$ is a
probability measure and for every observable $\Psi$,
$\int_{\{\tau < \top\}} \Psi\,\mathrm{d}P = \int_{\{\tau < \top\}} \Psi Z_\tau\,\mathrm{d}Q$. -/
theorem girsanov_unbounded_stopping_time {Ω : Type*} [MeasurableSpace Ω]
    {Q : Measure Ω} {Zτ : Ω → ℝ}
    (hZ_int : Integrable Zτ Q) (hZ_nn : ∀ᵐ ω ∂Q, 0 ≤ Zτ ω) (hZ_one : ∫ ω, Zτ ω ∂Q = 1)
    {τ : Ω → WithTop ℝ≥0} (hτ_meas : Measurable τ) :
    let P : Measure Ω := Q.withDensity (fun ω ↦ ENNReal.ofReal (Zτ ω))
    IsProbabilityMeasure P ∧ P ≪ Q ∧
      ∀ Ψ : Ω → ℝ, ∫ ω in {ω | τ ω < ⊤}, Ψ ω ∂P = ∫ ω in {ω | τ ω < ⊤}, Ψ ω * Zτ ω ∂Q := by
  intro P
  have hE : MeasurableSet {ω | τ ω < ⊤} := hτ_meas measurableSet_Iio
  have hP_prob : IsProbabilityMeasure P := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int hZ_nn, hZ_one, ENNReal.ofReal_one]⟩
  refine ⟨hP_prob, withDensity_absolutelyContinuous _ _, fun Ψ ↦ ?_⟩
  have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (Zτ ω)) (Q.restrict {ω | τ ω < ⊤}) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hZ_int.aestronglyMeasurable.aemeasurable.restrict
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul₀ hof
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top) Ψ hE]
  refine setIntegral_congr_ae hE (hZ_nn.mono fun _ hnn _ ↦ ?_)
  rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, mul_comm]

/-- **Abstract variance-positivity disproof of the uninverted Girsanov direction**: if $P$ is a
probability measure, $M \in L^2(P)$ is nonnegative $P$-a.e. with $\int M\,\mathrm{d}P = 1$ and is
not $P$-a.e. equal to $1$, then under $Q = P.\mathrm{withDensity}(M)$ one has
$\int M\,\mathrm{d}Q = \int M^2\,\mathrm{d}P > 1 = \int 1\,\mathrm{d}P$. -/
theorem girsanov_direction_variance_gt_one {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {M : Ω → ℝ}
    (hM_L2 : MemLp M 2 P) (hM_nn : ∀ᵐ ω ∂P, 0 ≤ M ω) (hM_one : ∫ ω, M ω ∂P = 1)
    (hM_nonconst : ¬ (M =ᵐ[P] 1)) :
    let Q : Measure Ω := P.withDensity (fun x ↦ ENNReal.ofReal (M x))
    IsProbabilityMeasure Q ∧ ∫ ω, M ω ∂Q = ∫ ω, (M ω) ^ 2 ∂P ∧
      (∫ _, (1 : ℝ) ∂P) < ∫ ω, (1 : ℝ) * M ω ∂Q := by
  intro Q
  have hM_int : Integrable M P := hM_L2.integrable one_le_two
  have hQ_prob : IsProbabilityMeasure Q := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hM_int hM_nn, hM_one, ENNReal.ofReal_one]⟩
  have hQM : ∫ ω, M ω ∂Q = ∫ ω, (M ω) ^ 2 ∂P := by
    have hof : AEMeasurable (fun ω ↦ ENNReal.ofReal (M ω)) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable hM_int.aestronglyMeasurable.aemeasurable
    dsimp only [Q]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hof
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (hM_nn.mono fun ω hnn ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal hnn, smul_eq_mul, sq]
  have hdiff_int : Integrable (fun ω ↦ (M ω - 1) ^ 2) P :=
    (hM_L2.sub (memLp_const 1)).integrable_sq
  have hdiff_pos : 0 < ∫ ω, (M ω - 1) ^ 2 ∂P := by
    by_contra hle
    have h0 : ∫ ω, (M ω - 1) ^ 2 ∂P = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg fun _ ↦ sq_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _)
      hdiff_int).mp h0
    exact hM_nonconst (hae0.mono fun ω hω ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hω))
  have hexpand : ∫ ω, (M ω - 1) ^ 2 ∂P = (∫ ω, (M ω) ^ 2 ∂P) - 1 := by
    have hrew : (fun ω ↦ (M ω - 1) ^ 2) =
        fun ω ↦ (M ω) ^ 2 - (2 * M ω - (1 : ℝ)) := by ext ω; ring
    have h2M_sub : Integrable (fun ω ↦ 2 * M ω - (1 : ℝ)) P :=
      (hM_int.const_mul 2).sub (integrable_const 1)
    rw [hrew, integral_sub hM_L2.integrable_sq h2M_sub,
      integral_sub (hM_int.const_mul 2) (integrable_const 1), integral_const_mul, hM_one,
      integral_const, probReal_univ, one_smul]
    ring
  refine ⟨hQ_prob, hQM, ?_⟩
  simp only [one_mul, integral_const, probReal_univ, one_smul]; rw [hQM]; linarith

/-- **Concrete Wiener-space counterexample to the uninverted $M_{\mathcal{T}}$ direction**: on
`(ℕ → C(unitInterval, ℝ), stdWienerInfinitePi)` with unit drift $\alpha \equiv 1$ at deterministic
stopping time $\mathcal{T} = 1$, $M_1 = \mathcal{E}(1 \bullet W)_1$ is a strictly positive
martingale with $\mathbb{E}_{\mathbb{P}}[M_1] = 1$, yet under $d\mathbb{Q} = M_1\,d\mathbb{P}$ one
has $\mathbb{E}_{\mathbb{Q}}[1 \cdot M_1] = e > 1 = \mathbb{E}_{\mathbb{P}}[1]$. -/
theorem exists_wiener_girsanov_direction_counterexample :
    let Ω := ℕ → C(unitInterval, ℝ)
    let P : Measure Ω := stdWienerInfinitePi
    let W : ℝ≥0 → Ω → ℝ := gluedWienerProcess
    let hm : ∀ t, StronglyMeasurable (W t) :=
      fun t ↦ (measurable_gluedWienerProcess t).stronglyMeasurable
    let ℱ : Filtration ℝ≥0 inferInstance := Filtration.natural W hm
    ∃ hW : IsFilteredPreBrownianReal ℱ W P,
      let M := hW.stochasticExp 1
      let Q := girsanovMeasure P M 1
      Martingale M ℱ P ∧ IsProbabilityMeasure Q ∧
        (∫ ω, (1 : ℝ) * M 1 ω ∂Q = Real.exp 1) ∧ (∫ _, (1 : ℝ) ∂P) ≠ ∫ ω, (1 : ℝ) * M 1 ω ∂Q := by
  intro Ω P W hm ℱ
  have hW : IsFilteredPreBrownianReal ℱ W P :=
    isPreBrownianReal_gluedWienerProcess.isFilteredPreBrownianReal_natural hm
  have hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω) :=
    .of_forall continuous_gluedWienerProcess
  have h1_loc : LocallyBrownianIntegrable ℱ P (1 : ℝ≥0 → Ω → ℝ) :=
    ((brownianIntegrable_const_iff (P := P)).mpr
      ⟨stronglyMeasurable_const, memLp_const 1⟩).locallyBrownianIntegrable
  have h1_nov (T : ℝ≥0) : Integrable (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar 1 T ω)) P := by
    have heq : (fun ω ↦ Real.exp ((1 / 2) * itoQuadVar (1 : ℝ≥0 → Ω → ℝ) T ω)) =
        fun _ ↦ Real.exp ((1 / 2) * (T : ℝ)) := by
      ext; rw [itoQuadVar_apply]
      simp only [Pi.one_apply, one_pow, setIntegral_const, smul_eq_mul, mul_one,
        Measure.real_def, nnvolume_Ioc, tsub_zero, ENNReal.coe_toReal]
    rw [heq]; exact integrable_const _
  have hmart : Martingale (hW.stochasticExp 1) ℱ P :=
    hW.martingale_stochasticExp_of_novikov hc h1_loc h1_nov
  obtain ⟨hQ_prob, _, _, _⟩ := hW.isFilteredPreBrownianReal_girsanovDrift_of_novikov
    hc h1_loc (h1_nov 1)
  have hM_int : Integrable (hW.stochasticExp 1 1) P := hmart.integrable 1
  have hQM : ∫ ω, (1 : ℝ) * hW.stochasticExp 1 1 ω ∂(girsanovMeasure P (hW.stochasticExp 1) 1) =
      Real.exp 1 := by
    have hset := setIntegral_girsanovMeasure_eq (P := P) (Z := hW.stochasticExp 1) (T := 1)
      hM_int.aestronglyMeasurable.aemeasurable (.of_forall fun ω ↦ hW.stochasticExp_nonneg 1 1 ω)
      MeasurableSet.univ (fun ω ↦ (1 : ℝ) * hW.stochasticExp 1 1 ω)
    simp only [Measure.restrict_univ, one_mul, smul_eq_mul, ← sq] at hset ⊢
    rw [hset]
    have hsq_ae : (fun ω ↦ (hW.stochasticExp 1 1 ω) ^ 2) =ᵐ[P]
        fun ω ↦ Real.exp 1 * exponentialMartingale 2 W 1 ω := by
      filter_upwards [(hW.stochasticExp_const_indist hc 1).ae_eq_eval 1] with ω hω
      have h1_def : (1 : ℝ≥0 → Ω → ℝ) = fun _ _ ↦ 1 := rfl
      rw [h1_def, hω, ← Real.rpow_natCast _ 2, Nat.cast_ofNat, rpow_exponentialMartingale]
      norm_num
    rw [integral_congr_ae hsq_ae, integral_const_mul,
      hW.toIsPreBrownianReal.integral_exponentialMartingale 2 1, mul_one]
  refine ⟨hW, hmart, hQ_prob, hQM, ?_⟩
  rw [hQM, integral_const, probReal_univ, one_smul]
  exact (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) < Real.exp 1).ne

end StoppingTimeGirsanov

end Papers.arxiv_2412_13060

end

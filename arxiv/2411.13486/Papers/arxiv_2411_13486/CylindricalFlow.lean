module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Valery V. Ryzhikov,
"Around Krygin-Atkinson, Shneiberg theorems, the recurrence with zero integrals",
arXiv:2411.13486 (v2), https://arxiv.org/abs/2411.13486.
Original paper copyright (c) 2024 Valery V. Ryzhikov, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Ergodic.Conservative

import PaperLib.Analysis.LectureErgodicTransformations.FirstReturn
import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import PaperLib.Dynamics.Ergodic.HopfDecomposition
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Cylindrical Flows, Orbital Differentiation, Conservativity, and Shneiberg's Theorem

This module formalizes the continuous-time cylindrical flow $F_t(x, r) = (T_t x, r + \sigma(t, x))$
over a measure-preserving flow $T_t : X \to X$ with orbital integral
$\sigma(t, x) = \int_0^t f(T_s x)\,\mathrm{d}s$, its joint measurability and product-measure
invariance under $\mu \times \mathrm{Leb}$, two-sided orbital local integrability, continuity,
cocycle additivity, almost-everywhere differentiation $\lim_{t \to 0} t^{-1}\sigma(t, x) = f(x)$,
conservativity of real-valued skew products with sublinear Birkhoff sums and of zero-mean ergodic
cylindrical flows, and Shneiberg's theorem on the existence of unbounded sequences $t_k \to +\infty$
of zeros of $\sigma(t_k, x)$ along almost every orbit.

## Main declarations

- `cylindricalFlow`: the cylindrical flow
  $F_t(x, r) = (T_t x, r + \int_0^t f(T_s x)\,\mathrm{d}s)$ on $X \times \mathbb{R}$.
- `measurable_flowOrbitalIntegral_uncurry`,
  `measurable_flowOrbitalIntegral`,
  `measurable_cylindricalFlow_uncurry`,
  `measurable_cylindricalFlow`,
  `measurePreserving_cylindricalFlow`: joint measurability of $\sigma(t,
  x)$ and
  $F_t$, and preservation of the product measure $\mu \times \mathrm{Leb}$.
- `ae_flowOrbitalIntegral_congr`,
  `ae_locallyIntegrable_orbit`,
  `flowOrbitalIntegral_add_all`,
  `cylindricalFlow_add_of_locallyIntegrable`,
  `continuous_flowOrbitalIntegral_of_locallyIntegrable`,
  `ae_continuous_flowOrbitalIntegral`,
  `ae_hasDerivAt_flowOrbitalIntegral_zero`: two-sided orbital local
  integrability,
  cocycle identities, continuity, and almost-everywhere differentiation at $t = 0$.
- `conservative_realSkewProduct_of_sublinear`,
  `conservative_cylindricalFlow_of_pos`,
  `exists_gt_measure_cylindricalFlow_inter_ne_zero`: conservativity of
  real skew
  products under sublinear Birkhoff growth and recurrence of zero-mean ergodic cylindrical flows.
- `ae_exists_strictMono_tendsto_atTop_flowOrbitalIntegral_eq_zero`:
  Shneiberg's
  theorem on unbounded zeros $t_k \to +\infty$ of $\sigma(t_k, x) = 0$ for $\mu$-a.e. $x \in X$.

## Source correspondence

Corresponds to Valery V. Ryzhikov, *Around Krygin-Atkinson, Shneiberg theorems, the recurrence
with zero integrals*, `arXiv:2411.13486v2` (`main.tex`):

- Section 1, lines 48–51 (Russian text lines 251–255): definition of the cylindrical flow $F_t$
  and $\mu \times \mathrm{Leb}$ preservation (`cylindricalFlow`,
  `measurePreserving_cylindricalFlow`).
- Section 1, lines 65–69 (Russian text lines 271–275): Shneiberg's theorem on zeros
  $\sigma(t_k, x) = 0$ with $t_k \to +\infty$
  (`ae_exists_strictMono_tendsto_atTop_flowOrbitalIntegral_eq_zero`).
- Section 2, lines 100–107 (Russian text lines 310–319): Fubini local integrability, continuity of
  $t \mapsto \sigma(t, x)$, and almost-everywhere differentiation at $t = 0$
  (`ae_locallyIntegrable_orbit`,
  `ae_continuous_flowOrbitalIntegral`,
  `ae_hasDerivAt_flowOrbitalIntegral_zero`).
- Section 2, lines 113–114 (Russian text lines 326–327): conservativity and arbitrary-horizon
  positive-measure overlap $\bar\mu(F_t E \cap E) > 0$ for the cylindrical flow
  (`conservative_realSkewProduct_of_sublinear`,
  `conservative_cylindricalFlow_of_pos`,
  `exists_gt_measure_cylindricalFlow_inter_ne_zero`).

-/

public section

open Filter Function Set
open scoped ENNReal Interval Topology

namespace Papers.arxiv_2411_13486

open MeasureTheory

/-! ### 1. Cylindrical Flow & Product-Measure Preservation -/

section CylindricalFlowDefs

variable {X : Type*}

/-- The **cylindrical flow** $F_t(x, r) = (T_t x, r + \int_0^t f(T_s x)\,\mathrm{d}s)$ on
$X \times \mathbb{R}$ associated to a flow $T : \mathbb{R} \to X \to X$ and observable
$f : X \to \mathbb{R}$. -/
noncomputable def cylindricalFlow (T : ℝ → X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) : X × ℝ :=
  (T t p.1, p.2 + flowOrbitalIntegral T f t p.1)

/-- Definitional expansion of `cylindricalFlow`. -/
lemma cylindricalFlow_def (T : ℝ → X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) :
    cylindricalFlow T f t p = (T t p.1, p.2 + flowOrbitalIntegral T f t p.1) := by rfl

/-- Pairwise evaluation of `cylindricalFlow` on `(x, r)`. -/
@[simp, grind =]
lemma cylindricalFlow_apply (T : ℝ → X → X) (f : X → ℝ) (t : ℝ) (x : X) (r : ℝ) :
    cylindricalFlow T f t (x, r) = (T t x, r + flowOrbitalIntegral T f t x) := by rfl

/-- First coordinate of `cylindricalFlow`. -/
@[simp, grind =]
lemma cylindricalFlow_fst (T : ℝ → X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) :
    (cylindricalFlow T f t p).1 = T t p.1 := by rfl

/-- Second coordinate of `cylindricalFlow`. -/
@[simp, grind =]
lemma cylindricalFlow_snd (T : ℝ → X → X) (f : X → ℝ) (t : ℝ) (p : X × ℝ) :
    (cylindricalFlow T f t p).2 = p.2 + flowOrbitalIntegral T f t p.1 := by rfl

/-- At horizon $t = 0$, if $T_0 x = x$, `cylindricalFlow` fixes $(x,
r)$. -/
@[grind =]
lemma cylindricalFlow_zero_of_id {T : ℝ → X → X} (f : X → ℝ) {x : X} (h0 : T 0 x = x) (r : ℝ) :
    cylindricalFlow T f 0 (x, r) = (x, r) := by
  simp [h0]

end CylindricalFlowDefs

section MeasurabilityAndInvariance

/-- Joint measurability of the orbital integral $(t, x) \mapsto \int_0^t f(T_s x)\,\mathrm{d}s$
for a jointly measurable family $T : \mathbb{R} \to X \to X$ and measurable $f : X \to \mathbb{R}$.
-/
theorem measurable_flowOrbitalIntegral_uncurry {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT : Measurable (Function.uncurry T)) {f : X → ℝ} (hf : Measurable f) :
    Measurable (fun p : ℝ × X ↦ flowOrbitalIntegral T f p.1 p.2) := by
  let S₁ : Set ((ℝ × X) × ℝ) := {q | 0 < q.2 ∧ q.2 ≤ q.1.1}
  let S₂ : Set ((ℝ × X) × ℝ) := {q | q.1.1 < q.2 ∧ q.2 ≤ 0}
  let G : (ℝ × X) × ℝ → ℝ := fun q ↦ f (T q.2 q.1.2)
  have hS₁ : MeasurableSet S₁ :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd (measurable_fst.comp measurable_fst))
  have hS₂ : MeasurableSet S₂ :=
    (measurableSet_lt (measurable_fst.comp measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd measurable_const)
  have hG : StronglyMeasurable G :=
    (hf.comp (hT.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
      ).stronglyMeasurable
  have hI₁ : StronglyMeasurable (fun p : ℝ × X ↦ ∫ s : ℝ, S₁.indicator G (p, s)) :=
    (hG.indicator hS₁).integral_prod_right'
  have hI₂ : StronglyMeasurable (fun p : ℝ × X ↦ ∫ s : ℝ, S₂.indicator G (p, s)) :=
    (hG.indicator hS₂).integral_prod_right'
  have heq : (fun p : ℝ × X ↦ flowOrbitalIntegral T f p.1 p.2) =
      fun p : ℝ × X ↦ (∫ s : ℝ, S₁.indicator G (p, s)) - ∫ s : ℝ, S₂.indicator G (p, s) := by
    ext ⟨t, x⟩
    have h₁ : (fun s : ℝ ↦ S₁.indicator G ((t, x), s)) =
        (Ioc 0 t).indicator (fun s ↦ f (T s x)) := by
      ext s; by_cases hs : 0 < s ∧ s ≤ t <;> simp [S₁, G, hs]
    have h₂ : (fun s : ℝ ↦ S₂.indicator G ((t, x), s)) =
        (Ioc t 0).indicator (fun s ↦ f (T s x)) := by
      ext s; by_cases hs : t < s ∧ s ≤ 0 <;> simp [S₂, G, hs]
    simp_rw [h₁, h₂, integral_indicator measurableSet_Ioc, flowOrbitalIntegral_def]
    rcases le_total 0 t with ht | ht
    · rw [intervalIntegral.integral_of_le ht, Ioc_eq_empty (not_lt.mpr ht), Measure.restrict_empty,
        integral_zero_measure, sub_zero]
    · rw [intervalIntegral.integral_of_ge ht, Ioc_eq_empty (not_lt.mpr ht), Measure.restrict_empty,
        integral_zero_measure, zero_sub]
  rw [heq]
  exact (hI₁.sub hI₂).measurable

/-- Measurability of $x \mapsto \int_0^t f(T_s x)\,\mathrm{d}s$ at fixed horizon $t \in \mathbb{R}$
for a jointly measurable family $T$ and measurable $f$. -/
theorem measurable_flowOrbitalIntegral {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT : Measurable (Function.uncurry T)) {f : X → ℝ} (hf : Measurable f)
    (t : ℝ) : Measurable (flowOrbitalIntegral T f t) :=
  (measurable_flowOrbitalIntegral_uncurry hT hf).comp (measurable_const.prodMk measurable_id)

/-- Joint measurability of `cylindricalFlow` in $(t, (x, r)) \in
\mathbb{R} \times
(X \times \mathbb{R})$ for jointly measurable $T$ and measurable $f$. -/
theorem measurable_cylindricalFlow_uncurry {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT : Measurable (Function.uncurry T)) {f : X → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (cylindricalFlow T f)) := by
  have h1 : Measurable (fun q : ℝ × (X × ℝ) ↦ T q.1 q.2.1) :=
    hT.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable (fun q : ℝ × (X × ℝ) ↦ q.2.2 + flowOrbitalIntegral T f q.1 q.2.1) :=
    (measurable_snd.comp measurable_snd).add
      ((measurable_flowOrbitalIntegral_uncurry hT hf).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd)))
  have heq : (fun q : ℝ × (X × ℝ) ↦ (T q.1 q.2.1, q.2.2 + flowOrbitalIntegral T f q.1 q.2.1)) =
      Function.uncurry (cylindricalFlow T f) :=
    funext fun ⟨t, p⟩ ↦ (cylindricalFlow_def T f t p).symm
  exact heq ▸ h1.prodMk h2

/-- Measurability of `cylindricalFlow T f t` at fixed $t \in \mathbb{R}$
for jointly
measurable $T$ and measurable $f$. -/
theorem measurable_cylindricalFlow {X : Type*} [MeasurableSpace X]
    {T : ℝ → X → X} (hT : Measurable (Function.uncurry T)) {f : X → ℝ} (hf : Measurable f)
    (t : ℝ) : Measurable (cylindricalFlow T f t) :=
  (measurable_cylindricalFlow_uncurry hT hf).comp (measurable_const.prodMk measurable_id)

/-- For a jointly measurable family $T : \mathbb{R} \to X \to X$ on a $\sigma$-finite measure space
$(X, \mu)$ and measurable $f : X \to \mathbb{R}$, whenever $T_t$ preserves $\mu$, the cylindrical
map $F_t = \mathrm{cylindricalFlow}\,T\,f\,t$ preserves $\mu \times \mathrm{Leb}$. -/
theorem measurePreserving_cylindricalFlow {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    {f : X → ℝ} (hf : Measurable f) {t : ℝ} (hTt : MeasurePreserving (T t) μ μ) :
    MeasurePreserving (cylindricalFlow T f t) (μ.prod volume) (μ.prod volume) := by
  have hg_meas :
      Measurable (Function.uncurry fun (x : X) (r : ℝ) ↦ r + flowOrbitalIntegral T f t x) :=
    measurable_snd.add ((measurable_flowOrbitalIntegral hT_meas hf t).comp measurable_fst)
  have hsp := hTt.skew_product hg_meas
    (Eventually.of_forall fun x ↦ map_add_right_eq_self volume (flowOrbitalIntegral T f t x))
  have heq : (fun p : X × ℝ ↦ (T t p.1, p.2 + flowOrbitalIntegral T f t p.1)) =
      cylindricalFlow T f t := funext fun p ↦ (cylindricalFlow_def T f t p).symm
  rwa [heq] at hsp

end MeasurabilityAndInvariance

/-! ### 2. Two-Sided Orbital Continuity, Cocycle Law & Differentiation at `t = 0` -/

section OrbitalRegularityAndCocycle

private lemma ae_ae_orbit_notMem_of_measure_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) {Z : Set X} (hZ_meas : MeasurableSet Z)
    (hZ_zero : μ Z = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ s : ℝ ∂volume, T s x ∉ Z := by
  let E : Set (ℝ × X) := Function.uncurry T ⁻¹' Z
  have hE_meas : MeasurableSet E := hT_meas hZ_meas
  have hF_meas : Measurable (fun p : ℝ × X ↦ E.indicator (1 : ℝ × X → ℝ≥0∞) p) :=
    measurable_const.indicator hE_meas
  have hswap : ∫⁻ x : X, (∫⁻ s : ℝ, E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x)) ∂μ =
      ∫⁻ s : ℝ, (∫⁻ x : X, E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x) ∂μ) := by
    simpa only [Function.uncurry] using
      (lintegral_lintegral_swap (f := fun x s ↦ E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x))
        (hF_meas.comp measurable_swap).aemeasurable)
  have hinner_zero : ∀ s : ℝ, ∫⁻ x : X, E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x) ∂μ = 0 := fun s ↦ by
    have hind : (fun x : X ↦ E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x)) =
        (T s ⁻¹' Z).indicator (1 : X → ℝ≥0∞) := by
      ext x; by_cases hx : T s x ∈ Z <;> simp [E, hx]
    rw [hind, lintegral_indicator_one ((hT_mp s).measurable hZ_meas),
      (hT_mp s).measure_preimage hZ_meas.nullMeasurableSet, hZ_zero]
  have houter_zero : ∫⁻ x : X, (∫⁻ s : ℝ, E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x)) ∂μ = 0 := by
    rw [hswap]; simp [hinner_zero]
  have hmeas_x : Measurable (fun x : X ↦ ∫⁻ s : ℝ, E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x)) :=
    (hF_meas.comp measurable_swap).lintegral_prod_right'
  filter_upwards [(lintegral_eq_zero_iff hmeas_x).mp houter_zero] with x hx
  have hind_x : (fun s : ℝ ↦ E.indicator (1 : ℝ × X → ℝ≥0∞) (s, x)) =
      {s : ℝ | T s x ∈ Z}.indicator (1 : ℝ → ℝ≥0∞) := by
    ext s; by_cases hs : T s x ∈ Z <;> simp [E, hs]
  have hmeas_s : MeasurableSet {s : ℝ | T s x ∈ Z} :=
    (hT_meas.comp (measurable_id.prodMk measurable_const)) hZ_meas
  rw [hind_x, lintegral_indicator_one hmeas_s, Pi.zero_apply] at hx
  simpa only [ae_iff, not_not] using hx

/-- If $f_1 = f_2$ $\mu$-almost everywhere for an $s$-finite measure $\mu$ preserved by a jointly
measurable family $T : \mathbb{R} \to X \to X$, then for $\mu$-almost every $x \in X$ the orbital
integrals of $f_1$ and $f_2$ coincide at **all** times $t \in \mathbb{R}$. -/
theorem ae_flowOrbitalIntegral_congr {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) {f₁ f₂ : X → ℝ} (hf : f₁ =ᵐ[μ] f₂) :
    ∀ᵐ x ∂μ, ∀ t : ℝ, flowOrbitalIntegral T f₁ t x = flowOrbitalIntegral T f₂ t x := by
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf)
  filter_upwards [ae_ae_orbit_notMem_of_measure_zero hT_meas hT_mp hZ_meas hZ_zero] with x hx t
  rw [flowOrbitalIntegral_def, flowOrbitalIntegral_def]
  refine intervalIntegral.integral_congr_ae (hx.mono fun s hs _ ↦ ?_)
  by_contra hne
  exact hs (hZ_sub hne)

/-- **Two-sided almost-everywhere orbital local integrability**: for an $s$-finite measure $\mu$
preserved by a jointly measurable family $T : \mathbb{R} \to X \to X$ and $f \in L^1(\mu)$, the
orbit function $s \mapsto f(T_s x)$ is locally integrable on $\mathbb{R}$ for $\mu$-a.e. $x \in X$.
-/
theorem ae_locallyIntegrable_orbit {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) {f : X → ℝ} (hf_int : Integrable f μ) :
    ∀ᵐ x ∂μ, LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume := by
  let f₀ : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hf₀_eq : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf_int.congr hf₀_eq
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hf₀_eq)
  have hcomp_eq : ∀ {t : ℝ}, ∫ x, ‖f₀ (T t x)‖ ∂μ = ∫ y, ‖f₀ y‖ ∂μ := fun {t} ↦ by
    let gN : X → ℝ := fun y ↦ ‖f₀ y‖
    have hmap : Measure.map (T t) μ = μ := (hT_mp t).map_eq
    change ∫ x, gN (T t x) ∂μ = ∫ y, gN y ∂μ
    rw [← integral_map (hT_mp t).measurable.aemeasurable
      (by rw [hmap]; exact hf₀_int.norm.aestronglyMeasurable), hmap]
  have hall_N : ∀ N : ℕ, ∀ᵐ x ∂μ,
      IntegrableOn (fun s : ℝ ↦ f₀ (T s x)) (Icc (-(N : ℝ)) (N : ℝ)) volume := fun N ↦ by
    set ν : Measure ℝ := volume.restrict (Icc (-(N : ℝ)) (N : ℝ))
    let _ : Fact (volume (Icc (-(N : ℝ)) (N : ℝ)) < ∞) := ⟨measure_Icc_lt_top⟩
    have hprod : Integrable (fun p : ℝ × X ↦ f₀ (T p.1 p.2)) (ν.prod μ) := by
      refine (integrable_prod_iff (hf₀_sm.comp_measurable hT_meas).aestronglyMeasurable).mpr
        ⟨Eventually.of_forall fun t ↦ (hT_mp t).integrable_comp_of_integrable hf₀_int, ?_⟩
      exact (integrable_const (∫ y, ‖f₀ y‖ ∂μ)).congr (Eventually.of_forall fun _ ↦ hcomp_eq.symm)
    exact hprod.prod_left_ae
  filter_upwards [ae_all_iff.mpr hall_N,
    ae_ae_orbit_notMem_of_measure_zero hT_meas hT_mp hZ_meas hZ_zero] with x hxN hxZ
  have hloc₀ : LocallyIntegrable (fun s : ℝ ↦ f₀ (T s x)) volume := by
    rw [locallyIntegrable_iff]
    intro K hK
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    obtain ⟨N, hN⟩ := exists_nat_ge (max R 0)
    refine (hxN N).mono_set (hR.trans fun s hs ↦ ?_)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hs
    have hRN : R ≤ (N : ℝ) := (le_max_left R 0).trans hN
    exact ⟨by linarith, by linarith⟩
  refine hloc₀.congr (hxZ.mono fun s hs ↦ ?_)
  by_contra hne
  exact hs (hZ_sub (Ne.symm hne))

/-- **Two-sided orbital cocycle identity**: for a flow $T : \mathbb{R} \to X \to X$ satisfying
$T_{s + t} x = T_t(T_s x)$ for all $s, t \in \mathbb{R}$, whenever $s \mapsto f(T_s x)$ is locally
integrable on $\mathbb{R}$, we have
$\sigma(t_1 + t_2, x) = \sigma(t_1, x) + \sigma(t_2, T_{t_1} x)$ for all $t_1, t_2 \in \mathbb{R}$.
-/
theorem flowOrbitalIntegral_add_all {X : Type*} {T : ℝ → X → X}
    (hadd : ∀ s t : ℝ, ∀ x : X, T (s + t) x = T t (T s x)) (f : X → ℝ) {x : X}
    (hloc : LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume) (t₁ t₂ : ℝ) :
    flowOrbitalIntegral T f (t₁ + t₂) x =
      flowOrbitalIntegral T f t₁ x + flowOrbitalIntegral T f t₂ (T t₁ x) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume a b := fun a b ↦
    intervalIntegrable_iff.mpr
      ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  rw [flowOrbitalIntegral_def, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 t₁)
    (hint t₁ (t₁ + t₂)), ← flowOrbitalIntegral_def]
  congr 1
  have hshift : ∫ u in (0 : ℝ)..t₂, f (T (t₁ + u) x) = ∫ s in t₁..(t₁ + t₂), f (T s x) := by
    simpa only [add_zero] using
      intervalIntegral.integral_comp_add_left (fun s ↦ f (T s x)) t₁ (a := 0) (b := t₂)
  rw [← hshift, flowOrbitalIntegral_def]
  exact intervalIntegral.integral_congr fun u _ ↦ congrArg f (hadd t₁ u x)

/-- **Group law for the cylindrical flow along locally integrable orbits**: if
$T_{s + t} x = T_t(T_s x)$ for all $s, t \in \mathbb{R}$ and $s \mapsto f(T_s x)$ is locally
integrable on $\mathbb{R}$, then $F_{t_1 + t_2}(x, r) = F_{t_2}(F_{t_1}(x, r))$ for all
$t_1, t_2, r \in \mathbb{R}$. -/
theorem cylindricalFlow_add_of_locallyIntegrable {X : Type*} {T : ℝ → X → X}
    (hadd : ∀ s t : ℝ, ∀ x : X, T (s + t) x = T t (T s x)) (f : X → ℝ) {x : X}
    (hloc : LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume) (t₁ t₂ r : ℝ) :
    cylindricalFlow T f (t₁ + t₂) (x, r) =
      cylindricalFlow T f t₂ (cylindricalFlow T f t₁ (x, r)) := by
  rw [cylindricalFlow_apply, cylindricalFlow_apply, cylindricalFlow_apply, hadd t₁ t₂ x,
    flowOrbitalIntegral_add_all hadd f hloc t₁ t₂, add_assoc]

/-- Continuity of $t \mapsto \sigma(t, x)$ on $\mathbb{R}$ along any locally integrable orbit. -/
theorem continuous_flowOrbitalIntegral_of_locallyIntegrable {X : Type*} {T : ℝ → X → X}
    {f : X → ℝ} {x : X} (hloc : LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume) :
    Continuous (fun t : ℝ ↦ flowOrbitalIntegral T f t x) := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ ↦ f (T s x)) volume a b := fun a b ↦
    intervalIntegrable_iff.mpr
      ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  simpa only [flowOrbitalIntegral_def] using intervalIntegral.continuous_primitive hint 0

/-- Almost-everywhere continuity of $t \mapsto \sigma(t, x)$ on $\mathbb{R}$ for $f \in L^1(\mu)$
and a jointly measurable $\mu$-preserving family $T$ on an $s$-finite measure space. -/
theorem ae_continuous_flowOrbitalIntegral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [SFinite μ] {T : ℝ → X → X} (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) {f : X → ℝ} (hf_int : Integrable f μ) :
    ∀ᵐ x ∂μ, Continuous (fun t : ℝ ↦ flowOrbitalIntegral T f t x) := by
  filter_upwards [ae_locallyIntegrable_orbit hT_meas hT_mp hf_int] with x hloc
  exact continuous_flowOrbitalIntegral_of_locallyIntegrable hloc

private lemma mem_rationalDerivSet_iff_hasDerivAt {X : Type*} {T : ℝ → X → X} {f₀ : X → ℝ}
    {y : X} (hloc : LocallyIntegrable (fun s : ℝ ↦ f₀ (T s y)) volume) :
    (∀ k : ℕ, ∃ m : ℕ, ∀ q : ℚ, q ≠ 0 → |(q : ℝ)| < 1 / ((m : ℝ) + 1) →
        |flowOrbitalIntegral T f₀ (q : ℝ) y / (q : ℝ) - f₀ y| ≤ 1 / ((k : ℝ) + 1)) ↔
      HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f₀ t y) (f₀ y) 0 := by
  set g : ℝ → ℝ := fun t ↦ flowOrbitalIntegral T f₀ t y
  have hg_cont : Continuous g := continuous_flowOrbitalIntegral_of_locallyIntegrable hloc
  have hslope : HasDerivAt g (f₀ y) 0 ↔
      Tendsto (fun t : ℝ ↦ g t / t) (𝓝[≠] 0) (𝓝 (f₀ y)) := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    simp [g, div_eq_inv_mul]
  rw [hslope, Metric.tendsto_nhdsWithin_nhds]
  constructor
  · intro hy ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨m, hm⟩ := hy k
    refine ⟨1 / ((m : ℝ) + 1), by positivity, fun t ht_ne ht_dist ↦ ?_⟩
    rw [mem_compl_iff, mem_singleton_iff] at ht_ne
    rw [Real.dist_eq, sub_zero] at ht_dist
    rw [Real.dist_eq]
    suffices hle : |g t / t - f₀ y| ≤ 1 / ((k : ℝ) + 1) from hle.trans_lt hk
    by_contra! hgt
    have hcont_at : ContinuousAt (fun u : ℝ ↦ |g u / u - f₀ y|) t :=
      ((hg_cont.continuousAt.div continuousAt_id ht_ne).sub continuousAt_const).abs
    have hopen_V : IsOpen {u : ℝ | u ≠ 0 ∧ |u| < 1 / ((m : ℝ) + 1)} :=
      isOpen_ne.inter (isOpen_lt continuous_abs continuous_const)
    have hev₁ : ∀ᶠ u : ℝ in 𝓝 t, u ≠ 0 ∧ |u| < 1 / ((m : ℝ) + 1) :=
      hopen_V.mem_nhds ⟨ht_ne, ht_dist⟩
    have hev₂ : ∀ᶠ u : ℝ in 𝓝 t, 1 / ((k : ℝ) + 1) < |g u / u - f₀ y| :=
      (tendsto_order.mp hcont_at.tendsto).1 _ hgt
    obtain ⟨q, ⟨hq_ne, hq_lt⟩, hq_gt⟩ := Rat.denseRange_cast.mem_nhds (hev₁.and hev₂)
    have hq0 : q ≠ 0 := fun h0 ↦ hq_ne (by simp [h0])
    exact (hm q hq0 hq_lt).not_gt hq_gt
  · intro hlim k
    obtain ⟨δ, hδ_pos, hδ⟩ := hlim (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨m, fun q hq0 hq_lt ↦ ?_⟩
    have hq_ne : (q : ℝ) ∈ ({0} : Set ℝ)ᶜ := by
      rw [mem_compl_iff, mem_singleton_iff]
      exact Rat.cast_ne_zero.mpr hq0
    have hq_dist : dist (q : ℝ) 0 < δ := by
      rw [Real.dist_eq, sub_zero]
      exact hq_lt.trans hm
    exact (Real.dist_eq _ _ ▸ hδ hq_ne hq_dist).le

/-- **Almost-everywhere orbital differentiation at $t = 0$**: on a finite measure space $(X, \mu)$
with a jointly measurable $\mu$-preserving flow $T : \mathbb{R} \to X \to X$ and $f \in L^1(\mu)$,
for $\mu$-almost every $x \in X$ the orbital integral $t \mapsto \sigma(t, x)$ has derivative
$f(x)$ at $t = 0$. -/
theorem ae_hasDerivAt_flowOrbitalIntegral_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) {f : X → ℝ} (hf_int : Integrable f μ) :
    ∀ᵐ x ∂μ, HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f t x) (f x) 0 := by
  let f₀ : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_eq : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf_int.congr hf₀_eq
  let G₀ : Set X := {y : X | ∀ k : ℕ, ∃ m : ℕ, ∀ q : ℚ, q ≠ 0 →
      |(q : ℝ)| < 1 / ((m : ℝ) + 1) →
        |flowOrbitalIntegral T f₀ (q : ℝ) y / (q : ℝ) - f₀ y| ≤ 1 / ((k : ℝ) + 1)}
  have hG₀_meas : MeasurableSet G₀ := by
    have heq : G₀ = ⋂ k : ℕ, ⋃ m : ℕ, ⋂ q : ℚ, ⋂ (_ : q ≠ 0),
        ⋂ (_ : |(q : ℝ)| < 1 / ((m : ℝ) + 1)),
          {y : X | |flowOrbitalIntegral T f₀ (q : ℝ) y / (q : ℝ) - f₀ y| ≤
            1 / ((k : ℝ) + 1)} := by
      ext y; simp [G₀]
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun m ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ MeasurableSet.iInter fun _ ↦ ?_
    exact measurableSet_le
      (continuous_abs.measurable.comp
        (((measurable_flowOrbitalIntegral hT_meas hf₀_meas (q : ℝ)).div_const (q : ℝ)).sub
          hf₀_meas)) measurable_const
  have hae_orbit_G₀ : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ ∂volume, T t x ∈ G₀ := by
    filter_upwards [ae_locallyIntegrable_orbit hT_meas hT_mp hf₀_int] with x hloc_x
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hloc_x] with t ht
    have hloc_tx : LocallyIntegrable (fun s : ℝ ↦ f₀ (T s (T t x))) volume := by
      have heq_fn : (fun s : ℝ ↦ f₀ (T s (T t x))) =
          (fun s : ℝ ↦ f₀ (T s x)) ∘ Homeomorph.addLeft t := by
        ext s; exact congrArg f₀ (hadd t s x).symm
      rw [heq_fn, ← locallyIntegrable_map_homeomorph (Homeomorph.addLeft t)]
      simpa only [Homeomorph.coe_addLeft, map_add_left_eq_self] using hloc_x
    refine (mem_rationalDerivSet_iff_hasDerivAt hloc_tx).mpr ?_
    have hht : HasDerivAt (fun s : ℝ ↦ ∫ r in t..s, f₀ (T r x)) (f₀ (T t x)) (t + 0) := by
      simpa only [add_zero] using ht t
    have hcomp : HasDerivAt (fun u : ℝ ↦ ∫ r in t..(t + u), f₀ (T r x)) (f₀ (T t x)) 0 :=
      hht.comp_const_add t 0
    refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ ?_)
    dsimp only
    have hshift : ∫ v in (0 : ℝ)..u, f₀ (T (t + v) x) = ∫ r in t..(t + u), f₀ (T r x) := by
      simpa only [add_zero] using
        intervalIntegral.integral_comp_add_left (fun r ↦ f₀ (T r x)) t (a := 0) (b := u)
    rw [← hshift, flowOrbitalIntegral_def]
    exact intervalIntegral.integral_congr fun v _ ↦ congrArg f₀ (hadd t v x).symm
  let ν₁ : Measure ℝ := volume.restrict (Ioc (0 : ℝ) 1)
  have hF_meas : Measurable (fun p : ℝ × X ↦ (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T p.1 p.2)) :=
    (measurable_const.indicator hG₀_meas.compl).comp hT_meas
  have hswap : ∫⁻ x : X, (∫⁻ t : ℝ, (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x) ∂ν₁) ∂μ =
      ∫⁻ t : ℝ, (∫⁻ x : X, (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x) ∂μ) ∂ν₁ := by
    simpa only [Function.uncurry] using
      (lintegral_lintegral_swap (ν := ν₁)
        (f := fun x t ↦ (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x))
        (hF_meas.comp measurable_swap).aemeasurable)
  have hlhs_zero : ∫⁻ x : X, (∫⁻ t : ℝ, (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x) ∂ν₁) ∂μ = 0 := by
    refine lintegral_eq_zero_iff'
      ((hF_meas.comp measurable_swap).lintegral_prod_right'.aemeasurable) |>.mpr ?_
    filter_upwards [hae_orbit_G₀] with x hx
    have hx₁ : ∀ᵐ t : ℝ ∂ν₁, T t x ∈ G₀ := ae_restrict_of_ae hx
    refine lintegral_eq_zero_iff'
      (hF_meas.comp (measurable_id.prodMk measurable_const)).aemeasurable |>.mpr ?_
    filter_upwards [hx₁] with t ht
    exact indicator_of_notMem (not_not.mpr ht) _
  have hrhs_eq : ∫⁻ t : ℝ, (∫⁻ x : X, (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x) ∂μ) ∂ν₁ = μ G₀ᶜ := by
    have hconst : ∀ t : ℝ, ∫⁻ x : X, (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x) ∂μ = μ G₀ᶜ := fun t ↦ by
      let B : Set X := T t ⁻¹' G₀ᶜ
      have hB_meas : MeasurableSet B := (hT_mp t).measurable hG₀_meas.compl
      have hind : (fun x : X ↦ (G₀ᶜ).indicator (1 : X → ℝ≥0∞) (T t x)) =
          B.indicator (1 : X → ℝ≥0∞) := rfl
      have hpre_inv : T (-t) ⁻¹' B = G₀ᶜ := by
        ext y
        change T t (T (-t) y) ∈ G₀ᶜ ↔ y ∈ G₀ᶜ
        rw [← hadd (-t) t y, neg_add_cancel, h0 y]
      rw [hind, lintegral_indicator_one hB_meas,
        ← (hT_mp (-t)).measure_preimage hB_meas.nullMeasurableSet, hpre_inv]
    simp_rw [hconst, lintegral_const, ν₁, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, mul_one]
  have hG₀c_zero : μ G₀ᶜ = 0 := hrhs_eq.symm.trans (hswap.symm.trans hlhs_zero)
  filter_upwards [mem_ae_iff.mpr hG₀c_zero, ae_locallyIntegrable_orbit hT_meas hT_mp hf₀_int,
    hf₀_eq, ae_flowOrbitalIntegral_congr hT_meas hT_mp hf₀_eq] with x hxG hloc_x hfx hflow_eq
  have hd₀ : HasDerivAt (fun t : ℝ ↦ flowOrbitalIntegral T f₀ t x) (f₀ x) 0 :=
    (mem_rationalDerivSet_iff_hasDerivAt hloc_x).mp hxG
  rw [hfx]
  exact hd₀.congr_of_eventuallyEq (Eventually.of_forall hflow_eq)

end OrbitalRegularityAndCocycle

/-! ### 3. Conservativity of Real Skew Products & Cylindrical Flows -/

section Conservativity

private lemma realSkewProduct_iterate {X : Type*} (S : X → X) (g : X → ℝ) :
    ∀ (n : ℕ) (p : X × ℝ),
      (fun q : X × ℝ ↦ (S q.1, q.2 + g q.1))^[n] p = (S^[n] p.1, p.2 + birkhoffSum S g n p.1)
  | 0, ⟨_, _⟩ => by simp
  | n + 1, ⟨x, r⟩ => by
      rw [Function.iterate_succ_apply', realSkewProduct_iterate S g n (x, r),
        Function.iterate_succ_apply', birkhoffSum_succ_apply, add_assoc]

private lemma measurable_birkhoffSum {X : Type*} [MeasurableSpace X] {S : X → X}
    (hS : Measurable S) {g : X → ℝ} (hg : Measurable g) :
    ∀ n : ℕ, Measurable (birkhoffSum S g n)
  | 0 => by rw [birkhoffSum_zero]; exact measurable_const
  | n + 1 => by
      rw [birkhoffSum_succ]
      exact (measurable_birkhoffSum hS hg n).add (hg.comp (hS.iterate n))

private lemma wandering_box_measure_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {S : X → X} (hS : MeasurePreserving S μ μ)
    {g : X → ℝ} (hg : Measurable g) {W₀ : Set (X × ℝ)} (hW₀_meas : MeasurableSet W₀)
    (hW₀_wand : IsWanderingSet (fun p : X × ℝ ↦ (S p.1, p.2 + g p.1)) W₀)
    {L : ℝ} (hL_pos : 0 < L) (hW₀_sub : W₀ ⊆ univ ×ˢ Icc (-L) L)
    {ε : ℝ} (hε_pos : 0 < ε) (N : ℕ) :
    (N : ℝ) * ((μ.prod volume) W₀).toReal ≤ 2 * (L + ε * (N : ℝ)) +
      2 * L * ∑ n ∈ Finset.range N,
        (μ {x : X | ε * (n : ℝ) < |birkhoffSum S g n x|}).toReal := by
  let F : X × ℝ → X × ℝ := fun p ↦ (S p.1, p.2 + g p.1)
  set ν : Measure (X × ℝ) := μ.prod volume
  have hF_mp : MeasurePreserving F ν ν :=
    hS.skew_product (measurable_snd.add (hg.comp measurable_fst))
      (Eventually.of_forall fun x ↦ map_add_right_eq_self volume (g x))
  have hbox_meas : ∀ R : ℝ, 0 ≤ R → ν (univ ×ˢ Icc (-R) R) = ENNReal.ofReal (2 * R) :=
    fun R _ ↦ by
      rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]
      congr 1; ring
  have hW₀_ne_top : ν W₀ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top
      ((measure_mono hW₀_sub).trans_eq (hbox_meas L hL_pos.le))
  let B : ℕ → Set X := fun n ↦ {x : X | ε * (n : ℝ) < |birkhoffSum S g n x|}
  have hB_meas : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    measurableSet_lt measurable_const
      (continuous_abs.measurable.comp (measurable_birkhoffSum hS.measurable hg n))
  let A : ℕ → Set (X × ℝ) := fun n ↦ F^[n] ⁻¹' W₀
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦ hF_mp.measurable.iterate n hW₀_meas
  have hA_ν : ∀ n : ℕ, ν (A n) = ν W₀ := fun n ↦
    (hF_mp.iterate n).measure_preimage hW₀_meas.nullMeasurableSet
  let D : ℕ → Set (X × ℝ) := fun n ↦ A n \ (B n ×ˢ univ)
  let E : ℕ → Set (X × ℝ) := fun n ↦ A n ∩ (B n ×ˢ univ)
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦
    (hA_meas n).diff ((hB_meas n).prod MeasurableSet.univ)
  have hE_le : ∀ n : ℕ, ν (E n) ≤ ENNReal.ofReal (2 * L) * μ (B n) := fun n ↦ by
    let H : Set (X × ℝ) :=
      {p : X × ℝ | p.1 ∈ B n ∧ p.2 + birkhoffSum S g n p.1 ∈ Icc (-L) L}
    have hH_meas : MeasurableSet H :=
      ((hB_meas n).preimage measurable_fst).inter
        ((measurable_snd.add ((measurable_birkhoffSum hS.measurable hg n).comp measurable_fst))
          measurableSet_Icc)
    have hsub_EH : E n ⊆ H := fun ⟨x, r⟩ ⟨hAn, hxB, _⟩ ↦ by
      have hFp : F^[n] (x, r) ∈ univ ×ˢ Icc (-L) L := hW₀_sub hAn
      rw [realSkewProduct_iterate S g n (x, r)] at hFp
      exact ⟨hxB, hFp.2⟩
    refine (measure_mono hsub_EH).trans ?_
    rw [Measure.prod_apply hH_meas]
    have hslice : (fun x : X ↦ volume (Prod.mk x ⁻¹' H)) =
        (B n).indicator (fun _ ↦ ENNReal.ofReal (2 * L)) := by
      ext x
      by_cases hx : x ∈ B n
      · rw [indicator_of_mem hx]
        have hpre_eq : Prod.mk x ⁻¹' H =
            Icc (-L - birkhoffSum S g n x) (L - birkhoffSum S g n x) := by
          ext r
          simp only [H, mem_preimage, mem_ofPred_eq, hx, true_and, mem_Icc]
          constructor <;> intro h <;> constructor <;> linarith
        rw [hpre_eq, Real.volume_Icc]; congr 1; ring
      · rw [indicator_of_notMem hx]
        have hpre_empty : Prod.mk x ⁻¹' H = ∅ := by ext r; simp [H, hx]
        simp [hpre_empty]
    rw [hslice, lintegral_indicator (hB_meas n), lintegral_const, Measure.restrict_apply_univ]
  have hD_sub : (⋃ n ∈ Finset.range N, D n) ⊆
      univ ×ˢ Icc (-(L + ε * (N : ℝ))) (L + ε * (N : ℝ)) := by
    intro ⟨x, r⟩ hp
    rcases mem_iUnion₂.mp hp with ⟨n, hn_mem, hAn, hnotB⟩
    have hnN : (n : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Finset.mem_range.mp hn_mem).le
    have hFp : F^[n] (x, r) ∈ univ ×ˢ Icc (-L) L := hW₀_sub hAn
    rw [realSkewProduct_iterate S g n (x, r)] at hFp
    have h1 : -L ≤ r + birkhoffSum S g n x ∧ r + birkhoffSum S g n x ≤ L := hFp.2
    have h2 : |birkhoffSum S g n x| ≤ ε * (n : ℝ) := by
      simpa only [B, mem_prod, mem_univ, and_true, mem_ofPred_eq, not_lt] using hnotB
    have h3 := abs_le.mp (h2.trans (mul_le_mul_of_nonneg_left hnN hε_pos.le))
    exact ⟨trivial, by linarith, by linarith⟩
  have hD_disj : Set.PairwiseDisjoint (↑(Finset.range N) : Set ℕ) D := fun i _ j _ hij ↦
    (hW₀_wand (mem_univ i) (mem_univ j) hij).mono sdiff_le sdiff_le
  have hsum_D : ∑ n ∈ Finset.range N, ν (D n) ≤ ENNReal.ofReal (2 * (L + ε * (N : ℝ))) := by
    rw [← measure_biUnion_finset hD_disj (fun n _ ↦ hD_meas n)]
    exact (measure_mono hD_sub).trans_eq (hbox_meas (L + ε * (N : ℝ)) (by positivity))
  have hAn_le : ∀ n : ℕ, ν W₀ ≤ ν (D n) + ENNReal.ofReal (2 * L) * μ (B n) := fun n ↦ by
    have hcov : A n ⊆ D n ∪ E n := fun p hp ↦ by
      by_cases hpB : p ∈ B n ×ˢ univ
      · exact Or.inr ⟨hp, hpB⟩
      · exact Or.inl ⟨hp, hpB⟩
    calc ν W₀ = ν (A n) := (hA_ν n).symm
      _ ≤ ν (D n ∪ E n) := measure_mono hcov
      _ ≤ ν (D n) + ν (E n) := measure_union_le _ _
      _ ≤ ν (D n) + ENNReal.ofReal (2 * L) * μ (B n) := by gcongr; exact hE_le n
  have htot : (N : ℝ≥0∞) * ν W₀ ≤ ENNReal.ofReal (2 * (L + ε * (N : ℝ))) +
      ENNReal.ofReal (2 * L) * ∑ n ∈ Finset.range N, μ (B n) := by
    calc (N : ℝ≥0∞) * ν W₀
        = ∑ _n ∈ Finset.range N, ν W₀ := by simp
      _ ≤ ∑ n ∈ Finset.range N, (ν (D n) + ENNReal.ofReal (2 * L) * μ (B n)) :=
          Finset.sum_le_sum fun n _ ↦ hAn_le n
      _ = (∑ n ∈ Finset.range N, ν (D n)) +
            ENNReal.ofReal (2 * L) * ∑ n ∈ Finset.range N, μ (B n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ ENNReal.ofReal (2 * (L + ε * (N : ℝ))) +
            ENNReal.ofReal (2 * L) * ∑ n ∈ Finset.range N, μ (B n) := by gcongr
  have hrhs_ne_top : ENNReal.ofReal (2 * (L + ε * (N : ℝ))) +
      ENNReal.ofReal (2 * L) * ∑ n ∈ Finset.range N, μ (B n) ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun n _ ↦ measure_ne_top μ _)⟩
  have htr := (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) hW₀_ne_top)
    hrhs_ne_top).mpr htot
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_add ENNReal.ofReal_ne_top
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.sum_ne_top.mpr fun n _ ↦ measure_ne_top μ _)),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_sum (fun n _ ↦ measure_ne_top μ _)] at htr
  exact htr

/-- **Conservativity of real-valued skew products with sublinear Birkhoff sums**: if $S$ is a
measure-preserving measurable equivalence of a probability space $(X, \mu)$ and
$g : X \to \mathbb{R}$ is measurable with $\mu(\{x : |S_n^S g(x)| > \varepsilon n\}) \to 0$ as
$n \to \infty$ for every $\varepsilon > 0$, then the skew product $(x, r) \mapsto (S x, r + g(x))$
is conservative with respect to $\mu \times \mathrm{Leb}$. -/
theorem conservative_realSkewProduct_of_sublinear {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (S : X ≃ᵐ X) (hS : MeasurePreserving S μ μ)
    {g : X → ℝ} (hg : Measurable g)
    (hsub : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n : ℕ ↦ μ {x : X | ε * (n : ℝ) < |birkhoffSum S g n x|}) atTop (𝓝 0)) :
    Conservative (fun p : X × ℝ ↦ (S p.1, p.2 + g p.1)) (μ.prod volume) := by
  let F : X × ℝ → X × ℝ := fun p ↦ (S p.1, p.2 + g p.1)
  set ν : Measure (X × ℝ) := μ.prod volume
  have hF_mp : MeasurePreserving F ν ν :=
    hS.skew_product (measurable_snd.add (hg.comp measurable_fst))
      (Eventually.of_forall fun x ↦ map_add_right_eq_self volume (g x))
  refine hF_mp.quasiMeasurePreserving.conservative_of_forall_isWanderingSet_null
    fun W hW_meas hW_wand ↦ ?_
  by_contra hνW
  have hunion : W = ⋃ M : ℕ, W ∩ (univ ×ˢ Icc (-((M : ℝ) + 1)) ((M : ℝ) + 1)) := by
    ext ⟨x, r⟩
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_univ, mem_Icc, true_and]
    refine ⟨fun hp ↦ ?_, fun ⟨_, hp, _⟩ ↦ hp⟩
    obtain ⟨M, hM⟩ := exists_nat_ge |r|
    have habs := abs_le.mp (hM.trans (by linarith : (M : ℝ) ≤ (M : ℝ) + 1))
    exact ⟨M, hp, habs.1, habs.2⟩
  have hexM : ∃ M : ℕ, ν (W ∩ (univ ×ˢ Icc (-((M : ℝ) + 1)) ((M : ℝ) + 1))) ≠ 0 := by
    by_contra! hall0
    exact hνW (hunion ▸ measure_iUnion_null hall0)
  obtain ⟨M, hW₀_pos⟩ := hexM
  set L : ℝ := (M : ℝ) + 1
  have hL_pos : 0 < L := by positivity
  let W₀ : Set (X × ℝ) := W ∩ (univ ×ˢ Icc (-L) L)
  have hW₀_meas : MeasurableSet W₀ := hW_meas.inter (MeasurableSet.univ.prod measurableSet_Icc)
  have hW₀_wand : IsWanderingSet F W₀ := hW_wand.mono inter_subset_left
  have hW₀_ne_top : ν W₀ ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (measure_mono inter_subset_right)
    rw [Measure.prod_prod, measure_univ, one_mul, Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  set c : ℝ := (ν W₀).toReal
  have hc_pos : 0 < c := ENNReal.toReal_pos hW₀_pos hW₀_ne_top
  set ε : ℝ := c / 8
  have hε_pos : 0 < ε := by positivity
  let B : ℕ → Set X := fun n ↦ {x : X | ε * (n : ℝ) < |birkhoffSum S g n x|}
  set δ : ℝ := c / (16 * L)
  have hδ_pos : 0 < δ := by positivity
  have hev_δ : ∀ᶠ n : ℕ in atTop, μ (B n) < ENNReal.ofReal δ :=
    (tendsto_order.mp (hsub ε hε_pos)).2 (ENNReal.ofReal δ) (ENNReal.ofReal_pos.mpr hδ_pos)
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hev_δ
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((2 * L * ((N₀ : ℝ) + 1) + 1) / (c / 2))
  have hpt_B : ∀ n : ℕ, (μ (B n)).toReal ≤ (if n < N₀ then (1 : ℝ) else 0) + δ := fun n ↦ by
    split_ifs with hn
    · have hle1 : (μ (B n)).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (measure_ne_top μ univ) (measure_mono (subset_univ (B n)))
      linarith
    · rw [zero_add]
      exact ENNReal.toReal_le_of_le_ofReal hδ_pos.le (hN₀ n (not_lt.mp hn)).le
  have hsum_ite : ∑ n ∈ Finset.range N, (if n < N₀ then (1 : ℝ) else 0) ≤ (N₀ : ℝ) := by
    rw [← Finset.sum_filter]
    have hsub_fin : (Finset.range N).filter (· < N₀) ⊆ Finset.range N₀ := fun n hn ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub_fin fun _ _ _ ↦ zero_le_one).trans_eq
      (by simp)
  have hsum_B_le : ∑ n ∈ Finset.range N, (μ (B n)).toReal ≤ (N₀ : ℝ) + (N : ℝ) * δ := by
    calc ∑ n ∈ Finset.range N, (μ (B n)).toReal
        ≤ ∑ n ∈ Finset.range N, ((if n < N₀ then (1 : ℝ) else 0) + δ) :=
          Finset.sum_le_sum fun n _ ↦ hpt_B n
      _ = (∑ n ∈ Finset.range N, if n < N₀ then (1 : ℝ) else 0) + (N : ℝ) * δ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ (N₀ : ℝ) + (N : ℝ) * δ := by linarith
  have hN_mul : 2 * L * ((N₀ : ℝ) + 1) + 1 < (N : ℝ) * (c / 2) :=
    (div_lt_iff₀ (by positivity : 0 < c / 2)).mp hN_gt
  have h2L_δ : 2 * L * ((N : ℝ) * δ) = (c / 8) * (N : ℝ) := by
    dsimp only [δ]; field_simp [hL_pos.ne']; ring
  have h2ε_N : 2 * (L + ε * (N : ℝ)) = 2 * L + (c / 4) * (N : ℝ) := by dsimp only [ε]; ring
  have h1 : (N : ℝ) * c ≤ 2 * (L + ε * (N : ℝ)) +
      2 * L * ∑ n ∈ Finset.range N, (μ (B n)).toReal :=
    wandering_box_measure_bound hS hg hW₀_meas hW₀_wand hL_pos inter_subset_right hε_pos N
  have h2 : 2 * L * ∑ n ∈ Finset.range N, (μ (B n)).toReal ≤
      2 * L * (N₀ : ℝ) + (c / 8) * (N : ℝ) := by
    calc 2 * L * ∑ n ∈ Finset.range N, (μ (B n)).toReal
        ≤ 2 * L * ((N₀ : ℝ) + (N : ℝ) * δ) :=
          mul_le_mul_of_nonneg_left hsum_B_le (by positivity)
      _ = 2 * L * (N₀ : ℝ) + 2 * L * ((N : ℝ) * δ) := by ring
      _ = 2 * L * (N₀ : ℝ) + (c / 8) * (N : ℝ) := by rw [h2L_δ]
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  nlinarith

private lemma flow_iterate_step {X : Type*} {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (d : ℝ) :
    ∀ (n : ℕ) (x : X), (T d)^[n] x = T ((n : ℝ) * d) x
  | 0, x => by simpa only [Function.iterate_zero_apply, Nat.cast_zero, zero_mul] using (h0 x).symm
  | n + 1, x => by
      rw [Function.iterate_succ_apply', flow_iterate_step h0 hadd d n x, Nat.cast_add,
        Nat.cast_one, add_mul, one_mul, hadd ((n : ℝ) * d) d x]

private lemma birkhoffSum_flowOrbitalIntegral_eq {X : Type*} {T : ℝ → X → X}
    (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (f : X → ℝ)
    {x : X} (hloc : LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume) (d : ℝ) :
    ∀ n : ℕ, birkhoffSum (T d) (flowOrbitalIntegral T f d) n x =
      flowOrbitalIntegral T f ((n : ℝ) * d) x
  | 0 => by simp
  | n + 1 => by
      rw [birkhoffSum_succ_apply, birkhoffSum_flowOrbitalIntegral_eq h0 hadd f hloc d n,
        flow_iterate_step h0 hadd d n x, ← flowOrbitalIntegral_add_all hadd f hloc ((n : ℝ) * d) d,
        Nat.cast_add, Nat.cast_one, add_mul, one_mul]

/-- **Conservativity of positive-step slices of an ergodic zero-mean cylindrical flow**: on a
finite measure space $(X, \mu)$ with an ergodic jointly measurable $\mu$-preserving flow $T$,
measurable $f \in L^1(\mu)$ with $\int_X f\,\mathrm{d}\mu = 0$, and $d > 0$, the time-$d$
cylindrical transformation $F_d = \mathrm{cylindricalFlow}\,T\,f\,d$ is conservative with respect to
$\mu \times \mathrm{Leb}$. -/
theorem conservative_cylindricalFlow_of_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) (hT_erg : IsErgodicSemiflow T μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0)
    {d : ℝ} (hd : 0 < d) :
    Conservative (cylindricalFlow T f d) (μ.prod volume) := by
  rcases eq_zero_or_neZero μ with rfl | hμ_ne
  · rw [Measure.zero_prod]
    have hmp0 : MeasurePreserving (cylindricalFlow T f d) 0 0 :=
      ⟨measurable_cylindricalFlow hT_meas hf_meas d, Measure.map_zero _⟩
    exact hmp0.conservative
  · set a : ℝ≥0∞ := (μ univ)⁻¹
    have hμu_ne0 : μ univ ≠ 0 := NeZero.ne (μ univ)
    have hμu_netop : μ univ ≠ ⊤ := measure_ne_top μ univ
    have ha_ne0 : a ≠ 0 := ENNReal.inv_ne_zero.mpr hμu_netop
    set μ' : Measure X := a • μ
    let _ : IsProbabilityMeasure μ' :=
      ⟨by simp [μ', a, ENNReal.inv_mul_cancel hμu_ne0 hμu_netop]⟩
    let S : X ≃ᵐ X :=
      { toFun := T d
        invFun := T (-d)
        left_inv := fun x ↦ by rw [← hadd d (-d) x, add_neg_cancel, h0 x]
        right_inv := fun x ↦ by rw [← hadd (-d) d x, neg_add_cancel, h0 x]
        measurable_toFun := hT_meas.comp (measurable_const.prodMk measurable_id)
        measurable_invFun := hT_meas.comp (measurable_const.prodMk measurable_id) }
    have hS_mp : MeasurePreserving S μ' μ' := (hT_mp d).smul_measure a
    let g : X → ℝ := flowOrbitalIntegral T f d
    have hg_meas : Measurable g := measurable_flowOrbitalIntegral hT_meas hf_meas d
    have havg_zero : ⨍ y, f y ∂μ = 0 := by rw [average_eq, hf_mean, smul_zero]
    have hae_lim : ∀ᵐ x ∂μ',
        Tendsto (fun n : ℕ ↦ |birkhoffSum S g n x| / (n : ℝ)) atTop (𝓝 0) := by
      have hae_μ : ∀ᵐ x ∂μ,
          Tendsto (fun n : ℕ ↦ |birkhoffSum S g n x| / (n : ℝ)) atTop (𝓝 0) := by
        filter_upwards [ae_locallyIntegrable_orbit hT_meas hT_mp hf_int,
          hT_erg.ae_tendsto_flowBirkhoffAverage_average h0
            (fun s t _ _ x ↦ hadd s t x) hT_meas (fun t _ ↦ hT_mp t) hf_int] with x hloc hlim
        rw [havg_zero] at hlim
        have hcomp : Tendsto (fun n : ℕ ↦ d * |flowBirkhoffAverage T f ((n : ℝ) * d) x|)
            atTop (𝓝 0) := by
          simpa only [Function.comp_def, abs_zero, mul_zero] using
            (hlim.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hd)).abs.const_mul d
        refine hcomp.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
        dsimp only
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
        rw [flowBirkhoffAverage_def, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr (mul_pos hn_pos hd)),
          ← birkhoffSum_flowOrbitalIntegral_eq h0 hadd f hloc d n]
        change d * (((n : ℝ) * d)⁻¹ * |birkhoffSum S g n x|) = |birkhoffSum S g n x| / (n : ℝ)
        field_simp [hn_pos.ne', hd.ne']
      rw [ae_iff] at hae_μ ⊢
      simp [μ', hae_μ]
    have hsub : ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n : ℕ ↦ μ' {x : X | ε * (n : ℝ) < |birkhoffSum S g n x|}) atTop (𝓝 0) :=
      fun ε hε ↦ by
        let E : ℕ → Set X := fun n ↦ {x : X | ε * (n : ℝ) < |birkhoffSum S g n x|}
        have hE_meas : ∀ n : ℕ, MeasurableSet (E n) := fun n ↦
          measurableSet_lt measurable_const
            (continuous_abs.measurable.comp (measurable_birkhoffSum S.measurable hg_meas n))
        let C : ℕ → Set X := fun N ↦ ⋃ n ≥ N, E n
        have hC_meas : ∀ N : ℕ, MeasurableSet (C N) := fun N ↦
          MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun _ ↦ hE_meas n
        have hC_anti : Antitone C := fun N₁ N₂ h12 x hx ↦ by
          rcases mem_iUnion₂.mp hx with ⟨n, hn, hxn⟩
          exact mem_iUnion₂.mpr ⟨n, h12.trans hn, hxn⟩
        have hC_inter_zero : μ' (⋂ N : ℕ, C N) = 0 := by
          rw [measure_eq_zero_iff_ae_notMem]
          filter_upwards [hae_lim] with x hx hmem
          have hev : ∀ᶠ n : ℕ in atTop, |birkhoffSum S g n x| / (n : ℝ) < ε :=
            (tendsto_order.mp hx).2 ε hε
          obtain ⟨N, hN⟩ := eventually_atTop.mp hev
          obtain ⟨n, hnN, hxn⟩ := mem_iUnion₂.mp (mem_iInter.mp hmem (max N 1))
          have hn1 : 1 ≤ n := (le_max_right N 1).trans hnN
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
          have hlt := hN n ((le_max_left N 1).trans hnN)
          rw [div_lt_iff₀ hn_pos] at hlt
          exact hlt.not_gt hxn
        have htend_C : Tendsto (fun N : ℕ ↦ μ' (C N)) atTop (𝓝 0) :=
          hC_inter_zero ▸ tendsto_measure_iInter_atTop (fun N ↦ (hC_meas N).nullMeasurableSet)
            hC_anti ⟨0, measure_ne_top μ' _⟩
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_C
          (fun _ ↦ zero_le) (fun N ↦ measure_mono fun _ hx ↦ mem_iUnion₂.mpr ⟨N, le_rfl, hx⟩)
    have hcons' : Conservative (cylindricalFlow T f d) (μ'.prod volume) := by
      have hcs := conservative_realSkewProduct_of_sublinear S hS_mp hg_meas hsub
      have heq_fn : (fun p : X × ℝ ↦ (S p.1, p.2 + g p.1)) = cylindricalFlow T f d :=
        funext fun p ↦ (cylindricalFlow_def T f d p).symm
      rwa [heq_fn] at hcs
    have hprod_smul : μ'.prod (volume : Measure ℝ) = a • (μ.prod (volume : Measure ℝ)) := by
      ext B hB
      rw [Measure.prod_apply hB, smul_apply, Measure.prod_apply hB,
        lintegral_smul_measure, smul_eq_mul]
    have hae_eq : ae (μ'.prod (volume : Measure ℝ)) = ae (μ.prod (volume : Measure ℝ)) := by
      rw [hprod_smul]; ext B; simp [mem_ae_iff, ha_ne0]
    exact hcons'.congr_ae hae_eq

private lemma measurableEmbedding_iterate {Y : Type*} [MeasurableSpace Y] {f : Y → Y}
    (hf : MeasurableEmbedding f) : ∀ n : ℕ, MeasurableEmbedding (f^[n])
  | 0 => MeasurableEmbedding.id
  | n + 1 => by simpa only [Function.iterate_succ] using (measurableEmbedding_iterate hf n).comp hf

/-- **Arbitrary-horizon recurrence of the cylindrical flow**: on a finite measure space $(X, \mu)$
with an ergodic jointly measurable $\mu$-preserving flow $T$ and measurable $f \in L^1(\mu)$ of
zero mean, for every measurable set $E \subseteq X \times \mathbb{R}$ with
$(\mu \times \mathrm{Leb})(E) > 0$ and every $N \in \mathbb{R}$, there exists $t > N$ such that
$(\mu \times \mathrm{Leb})(F_t(E) \cap E) > 0$. -/
theorem exists_gt_measure_cylindricalFlow_inter_ne_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsFiniteMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) (hT_erg : IsErgodicSemiflow T μ)
    {f : X → ℝ} (hf_meas : Measurable f) (hf_int : Integrable f μ) (hf_mean : ∫ x, f x ∂μ = 0)
    {E : Set (X × ℝ)} (hE : MeasurableSet E) (hE_pos : (μ.prod volume) E ≠ 0) (N : ℝ) :
    ∃ t > N, (μ.prod volume) (cylindricalFlow T f t '' E ∩ E) ≠ 0 := by
  set ν : Measure (X × ℝ) := μ.prod volume
  have hcons₁ : Conservative (cylindricalFlow T f 1) ν :=
    conservative_cylindricalFlow_of_pos h0 hadd hT_meas hT_mp hT_erg hf_meas hf_int hf_mean
      zero_lt_one
  set M : ℕ := ⌊max N 0⌋₊ + 1
  obtain ⟨m, hmM, hm_inter⟩ := hcons₁.exists_gt_measure_inter_ne_zero hE.nullMeasurableSet hE_pos M
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_locallyIntegrable_orbit hT_meas hT_mp hf_int))
  have hν_Z : ν (Z ×ˢ univ) = 0 := by rw [Measure.prod_prod, hZ_zero, zero_mul]
  let S₀ : Set (X × ℝ) := (E ∩ (cylindricalFlow T f 1)^[m] ⁻¹' E) \ (Z ×ˢ univ)
  have hS₀_pos : ν S₀ ≠ 0 := by rwa [measure_sdiff_null hν_Z]
  let e₁ : (X × ℝ) ≃ᵐ (X × ℝ) :=
    { toFun := cylindricalFlow T f 1
      invFun := fun q ↦ (T (-1) q.1, q.2 - flowOrbitalIntegral T f 1 (T (-1) q.1))
      left_inv := fun ⟨x, r⟩ ↦ by
        rw [cylindricalFlow_apply]
        have hx : T (-1) (T 1 x) = x := by rw [← hadd 1 (-1) x, add_neg_cancel, h0 x]
        ext <;> dsimp only
        · exact hx
        · rw [hx, add_sub_cancel_right]
      right_inv := fun ⟨y, u⟩ ↦ by
        rw [cylindricalFlow_apply]
        have hy : T 1 (T (-1) y) = y := by rw [← hadd (-1) 1 y, neg_add_cancel, h0 y]
        rw [hy, sub_add_cancel]
      measurable_toFun := measurable_cylindricalFlow hT_meas hf_meas 1
      measurable_invFun :=
        (hT_meas.comp (measurable_const.prodMk measurable_fst)).prodMk
          (measurable_snd.sub ((measurable_flowOrbitalIntegral hT_meas hf_meas 1).comp
            (hT_meas.comp (measurable_const.prodMk measurable_fst)))) }
  have he₁_mp : MeasurePreserving e₁ ν ν :=
    measurePreserving_cylindricalFlow hT_meas hf_meas (hT_mp 1)
  have hemb_m : MeasurableEmbedding ((e₁ : X × ℝ → X × ℝ)^[m]) :=
    measurableEmbedding_iterate e₁.measurableEmbedding m
  have himg_pos : ν (((cylindricalFlow T f 1)^[m]) '' S₀) ≠ 0 := by
    change ν (((e₁ : X × ℝ → X × ℝ)^[m]) '' S₀) ≠ 0
    rw [← (he₁_mp.iterate m).measure_preimage_emb hemb_m,
      preimage_image_eq S₀ (e₁.injective.iterate m)]
    exact hS₀_pos
  have hfn₁ : cylindricalFlow T f 1 =
      fun q : X × ℝ ↦ (T 1 q.1, q.2 + flowOrbitalIntegral T f 1 q.1) :=
    funext fun q ↦ cylindricalFlow_def T f 1 q
  have hiter_eq : ∀ {x : X}, LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume →
      ∀ (k : ℕ) (r : ℝ), (cylindricalFlow T f 1)^[k] (x, r) = cylindricalFlow T f (k : ℝ) (x, r) :=
    fun {x} hloc k r ↦ by
      rw [hfn₁, realSkewProduct_iterate (T 1) (flowOrbitalIntegral T f 1) k (x, r),
        birkhoffSum_flowOrbitalIntegral_eq h0 hadd f hloc 1 k,
        flow_iterate_step h0 hadd 1 k x, mul_one, cylindricalFlow_apply]
  have hsub_img : ((cylindricalFlow T f 1)^[m]) '' S₀ ⊆
      cylindricalFlow T f (m : ℝ) '' E ∩ E := by
    rintro _ ⟨⟨x, r⟩, ⟨⟨hxE, hxmE⟩, hxZ⟩, rfl⟩
    have hloc : LocallyIntegrable (fun s : ℝ ↦ f (T s x)) volume := by
      by_contra hnot; exact hxZ ⟨hZ_sub hnot, trivial⟩
    exact ⟨⟨(x, r), hxE, (hiter_eq hloc m r).symm⟩, hxmE⟩
  have hgt_N : N < (m : ℝ) := by
    have h1 : N ≤ max N 0 := le_max_left N 0
    have h2 : max N 0 < (⌊max N 0⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (max N 0)
    have h3 : (M : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hmM
    have h4 : (M : ℝ) = (⌊max N 0⌋₊ : ℝ) + 1 := by simp [M]
    linarith
  exact ⟨(m : ℝ), hgt_N, fun h0_int ↦ himg_pos (measure_mono_null hsub_img h0_int)⟩

end Conservativity

/-! ### 4. Shneiberg's Theorem -/

section Shneiberg

private lemma birkhoffSum_add_apply {X : Type*} (S : X → X) (g : X → ℝ) (a : ℕ) :
    ∀ (b : ℕ) (x : X), birkhoffSum S g (a + b) x = birkhoffSum S g a x + birkhoffSum S g b (S^[a] x)
  | 0, x => by simp
  | b + 1, x => by
      rw [← add_assoc, birkhoffSum_succ_apply, birkhoffSum_add_apply S g a b x,
        birkhoffSum_succ_apply, ← Function.iterate_add_apply, add_comm b a, add_assoc]

private lemma measure_forall_pos_mul_eq_zero {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x)
    (hadd : ∀ s t x, T (s + t) x = T t (T s x)) (hT_meas : Measurable (Function.uncurry T))
    (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ) (hT_erg : IsErgodicSemiflow T μ)
    {g₀ : X → ℝ} (hg₀_meas : Measurable g₀) (hg₀_int : Integrable g₀ μ)
    (hg₀_mean : ∫ x, g₀ x ∂μ = 0) {d : ℝ} (hd : 0 < d) :
    μ {x : X | ∀ m : ℕ, 1 ≤ m → 0 < flowOrbitalIntegral T g₀ ((m : ℝ) * d) x} = 0 := by
  let C_pos : Set X := {x : X | ∀ m : ℕ, 1 ≤ m → 0 < flowOrbitalIntegral T g₀ ((m : ℝ) * d) x}
  have hC_meas : MeasurableSet C_pos := by
    have heq : C_pos = ⋂ m : ℕ, ⋂ (_ : 1 ≤ m),
        {x : X | 0 < flowOrbitalIntegral T g₀ ((m : ℝ) * d) x} := by
      ext x; simp [C_pos]
    rw [heq]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iInter fun _ ↦
      measurableSet_lt measurable_const (measurable_flowOrbitalIntegral hT_meas hg₀_meas _)
  obtain ⟨Z, hZ_sub, hZ_meas, hZ_zero⟩ := exists_measurable_superset_of_null
    (ae_iff.mp (ae_locallyIntegrable_orbit hT_meas hT_mp hg₀_int))
  let A : Set X := C_pos \ Z
  have hA_meas : MeasurableSet A := hC_meas.diff hZ_meas
  suffices hA0 : μ A = 0 by
    refine measure_mono_null (fun x hx ↦ ?_) (measure_union_null hA0 hZ_zero)
    by_cases hxZ : x ∈ Z
    · exact Or.inr hxZ
    · exact Or.inl ⟨hx, hxZ⟩
  by_contra hμA
  let S : X → X := T d
  let g : X → ℝ := flowOrbitalIntegral T g₀ d
  have hS_mp : MeasurePreserving S μ μ := hT_mp d
  have hg_meas : Measurable g := measurable_flowOrbitalIntegral hT_meas hg₀_meas d
  have hA_birkhoff_pos : ∀ {x : X}, x ∈ A → ∀ {m : ℕ}, 1 ≤ m → 0 < birkhoffSum S g m x :=
    fun {x} ⟨hxC, hxZ⟩ {m} hm1 ↦ by
      have hloc : LocallyIntegrable (fun s : ℝ ↦ g₀ (T s x)) volume := by
        by_contra hnot; exact hxZ (hZ_sub hnot)
      rw [birkhoffSum_flowOrbitalIntegral_eq h0 hadd g₀ hloc d m]
      exact hxC m hm1
  have hret_meas : Measurable (firstReturnTime S A) :=
    measurable_firstReturnTime hS_mp.measurable hA_meas
  let U : ℕ → Set X := fun k ↦ ⋃ r : ℕ,
    (A ∩ firstReturnTime S A ⁻¹' {(r : ℕ∞)} ∩
      {x : X | 1 / ((k : ℝ) + 1) ≤ birkhoffSum S g r x})
  have hU_meas : ∀ k : ℕ, MeasurableSet (U k) := fun k ↦
    MeasurableSet.iUnion fun r ↦
      (hA_meas.inter (hret_meas (measurableSet_singleton (r : ℕ∞)))).inter
        (measurableSet_le measurable_const (measurable_birkhoffSum hS_mp.measurable hg_meas r))
  have hA_diff_zero : μ (A \ ⋃ k : ℕ, U k) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [hS_mp.ae_firstReturnTime_ne_top hA_meas.nullMeasurableSet]
      with x hx ⟨hxA, hnotU⟩
    have hne_top : firstReturnTime S A x ≠ ⊤ := hx hxA
    cases hret : firstReturnTime S A x using ENat.recTopCoe with
    | top => exact hne_top hret
    | coe r =>
      have hr1 : 1 ≤ r := (firstReturnTime_eq_nat_iff.mp hret).1
      have hpos : 0 < birkhoffSum S g r x := hA_birkhoff_pos hxA hr1
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      exact hnotU (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨r, ⟨hxA, hret⟩, hk.le⟩⟩)
  have hex_k : ∃ k : ℕ, μ (U k) ≠ 0 := by
    by_contra! hall0
    have hun0 : μ (⋃ k : ℕ, U k) = 0 := measure_iUnion_null hall0
    exact hμA (measure_mono_null (fun x hxA ↦ by
      by_cases hxU : x ∈ ⋃ k : ℕ, U k
      · exact Or.inr hxU
      · exact Or.inl ⟨hxA, hxU⟩) (measure_union_null hA_diff_zero hun0))
  obtain ⟨k, hUk_pos⟩ := hex_k
  set ε : ℝ := 1 / ((k : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  have hUk_sub : U k ⊆ A := fun x hx ↦ by
    rcases mem_iUnion.mp hx with ⟨r, ⟨hxA, _⟩, _⟩; exact hxA
  have hstep_ge : ∀ {x : X}, x ∈ U k → ∀ {m : ℕ}, m ≠ 0 → S^[m] x ∈ A →
      ε ≤ birkhoffSum S g m x := fun {x} hxU {m} hm0 hmA ↦ by
    rcases mem_iUnion.mp hxU with ⟨m₁, ⟨_, hret⟩, hε_le⟩
    change ε ≤ birkhoffSum S g m₁ x at hε_le
    obtain ⟨hm₁_1, hm₁_A, hm₁_min⟩ := firstReturnTime_eq_nat_iff.mp hret
    have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    have hm₁_le : m₁ ≤ m := by
      by_contra hlt
      exact hm₁_min m hm1 (Nat.lt_of_not_ge hlt) hmA
    have hsplit : m = m₁ + (m - m₁) := (Nat.add_sub_of_le hm₁_le).symm
    rw [hsplit, birkhoffSum_add_apply S g m₁ (m - m₁) x]
    rcases Nat.eq_zero_or_pos (m - m₁) with h0_rem | hpos_rem
    · rw [h0_rem, birkhoffSum_zero, Pi.zero_apply, add_zero]
      exact hε_le
    · have hrem_pos : 0 < birkhoffSum S g (m - m₁) (S^[m₁] x) :=
        hA_birkhoff_pos hm₁_A hpos_rem
      linarith
  let R : Set (X × ℝ) := U k ×ˢ Ioo (0 : ℝ) (ε / 2)
  have hR_meas : MeasurableSet R := (hU_meas k).prod measurableSet_Ioo
  have hR_pos : (μ.prod volume) R ≠ 0 := by
    rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]
    exact mul_ne_zero hUk_pos (ENNReal.ofReal_pos.mpr (half_pos hε_pos)).ne'
  have hcons : Conservative (cylindricalFlow T g₀ d) (μ.prod volume) :=
    conservative_cylindricalFlow_of_pos h0 hadd hT_meas hT_mp hT_erg hg₀_meas hg₀_int hg₀_mean hd
  obtain ⟨⟨x, r⟩, ⟨hxU, hr_pos, hr_lt⟩, m, hm0, hiter_mem⟩ :=
    hcons.exists_mem_iterate_mem hR_meas.nullMeasurableSet hR_pos
  have hfn_d : cylindricalFlow T g₀ d = fun q : X × ℝ ↦ (S q.1, q.2 + g q.1) :=
    funext fun q ↦ cylindricalFlow_def T g₀ d q
  rw [hfn_d, realSkewProduct_iterate S g m (x, r)] at hiter_mem
  have hmA : S^[m] x ∈ A := hUk_sub hiter_mem.1
  have hge_ε : ε ≤ birkhoffSum S g m x := hstep_ge hxU hm0 hmA
  have hlt_half : r + birkhoffSum S g m x < ε / 2 := hiter_mem.2.2
  linarith

private noncomputable def zeroSeqAux {Φ : ℝ → ℝ}
    (hx : ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ Φ t = 0) : ℕ → ℝ
  | 0 => (hx 0).choose
  | k + 1 => (hx (max (k + 1) (⌊zeroSeqAux hx k⌋₊ + 1))).choose

/-- **Shneiberg's theorem**: on a finite measure space $(X, \mu)$ with an ergodic jointly measurable
$\mu$-preserving flow $T : \mathbb{R} \to X \to X$ and $f \in L^1(\mu)$ satisfying
$\int_X f\,\mathrm{d}\mu = 0$, for $\mu$-almost every $x \in X$ there exists a strictly increasing
sequence $t_k \to +\infty$ such that $\int_0^{t_k} f(T_s x)\,\mathrm{d}s = 0$ for all $k \in
\mathbb{N}$. -/
theorem ae_exists_strictMono_tendsto_atTop_flowOrbitalIntegral_eq_zero
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {T : ℝ → X → X} (h0 : ∀ x, T 0 x = x) (hadd : ∀ s t x, T (s + t) x = T t (T s x))
    (hT_meas : Measurable (Function.uncurry T)) (hT_mp : ∀ t : ℝ, MeasurePreserving (T t) μ μ)
    (hT_erg : IsErgodicSemiflow T μ) {f : X → ℝ} (hf_int : Integrable f μ)
    (hf_mean : ∫ x, f x ∂μ = 0) :
    ∀ᵐ x ∂μ, ∃ tk : ℕ → ℝ, StrictMono tk ∧ Tendsto tk atTop atTop ∧
      ∀ k, flowOrbitalIntegral T f (tk k) x = 0 := by
  let f₀ : X → ℝ := hf_int.aestronglyMeasurable.mk f
  have hf₀_meas : Measurable f₀ := hf_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf₀_eq : f =ᵐ[μ] f₀ := hf_int.aestronglyMeasurable.ae_eq_mk
  have hf₀_int : Integrable f₀ μ := hf_int.congr hf₀_eq
  have hf₀_mean : ∫ x, f₀ x ∂μ = 0 := (integral_congr_ae hf₀_eq.symm).trans hf_mean
  have hneg_mean : ∫ x, (-f₀) x ∂μ = 0 := by simp [integral_neg, hf₀_mean]
  have hall_N : ∀ N : ℕ, ∀ᵐ x ∂μ, ∃ t : ℝ, (N : ℝ) < t ∧ flowOrbitalIntegral T f₀ t x = 0 :=
    fun N ↦ by
      set d : ℝ := (N : ℝ) + 1
      have hd_pos : 0 < d := by positivity
      have hC_pos0 :
          μ {x : X | ∀ m : ℕ, 1 ≤ m → 0 < flowOrbitalIntegral T f₀ ((m : ℝ) * d) x} = 0 :=
        measure_forall_pos_mul_eq_zero h0 hadd hT_meas hT_mp hT_erg hf₀_meas hf₀_int hf₀_mean hd_pos
      have hC_neg0 :
          μ {x : X | ∀ m : ℕ, 1 ≤ m → 0 < flowOrbitalIntegral T (-f₀) ((m : ℝ) * d) x} = 0 :=
        measure_forall_pos_mul_eq_zero h0 hadd hT_meas hT_mp hT_erg hf₀_meas.neg hf₀_int.neg
          hneg_mean hd_pos
      filter_upwards [ae_locallyIntegrable_orbit hT_meas hT_mp hf₀_int,
        compl_mem_ae_iff.mpr hC_pos0, compl_mem_ae_iff.mpr hC_neg0]
        with x hloc hnot_pos hnot_neg
      by_contra! hno_zero
      let Φ : ℝ → ℝ := fun t ↦ flowOrbitalIntegral T f₀ t x
      have hΦ_cont : Continuous Φ := continuous_flowOrbitalIntegral_of_locallyIntegrable hloc
      have hd_gt_N : (N : ℝ) < d := by linarith
      have hΦd_ne : Φ d ≠ 0 := hno_zero d hd_gt_N
      rcases lt_or_gt_of_ne hΦd_ne with hΦd_neg | hΦd_pos
      · refine hnot_neg fun m hm1 ↦ ?_
        have hm_ge : d ≤ (m : ℝ) * d := by
          have h1m : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
          nlinarith
        have hΦm_ne : Φ ((m : ℝ) * d) ≠ 0 := hno_zero ((m : ℝ) * d) (hd_gt_N.trans_le hm_ge)
        have hΦm_neg : Φ ((m : ℝ) * d) < 0 := by
          rcases lt_or_gt_of_ne hΦm_ne with hlt | hgt
          · exact hlt
          · have hmem0 : (0 : ℝ) ∈ [[Φ d, Φ ((m : ℝ) * d)]] :=
              uIcc_of_le (hΦd_neg.trans hgt).le ▸ ⟨hΦd_neg.le, hgt.le⟩
            obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_uIcc hΦ_cont.continuousOn hmem0
            rw [uIcc_of_le hm_ge] at ht_mem
            exact (hno_zero t (hd_gt_N.trans_le ht_mem.1) ht0).elim
        have hneg_eq : flowOrbitalIntegral T (-f₀) ((m : ℝ) * d) x = -Φ ((m : ℝ) * d) := by
          simp [Φ, flowOrbitalIntegral_def, intervalIntegral.integral_neg]
        linarith
      · refine hnot_pos fun m hm1 ↦ ?_
        have hm_ge : d ≤ (m : ℝ) * d := by
          have h1m : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm1
          nlinarith
        have hΦm_ne : Φ ((m : ℝ) * d) ≠ 0 := hno_zero ((m : ℝ) * d) (hd_gt_N.trans_le hm_ge)
        rcases lt_or_gt_of_ne hΦm_ne with hlt | hgt
        · have hmem0 : (0 : ℝ) ∈ [[Φ d, Φ ((m : ℝ) * d)]] :=
            uIcc_of_ge (hlt.trans hΦd_pos).le ▸ ⟨hlt.le, hΦd_pos.le⟩
          obtain ⟨t, ht_mem, ht0⟩ := intermediate_value_uIcc hΦ_cont.continuousOn hmem0
          rw [uIcc_of_le hm_ge] at ht_mem
          exact (hno_zero t (hd_gt_N.trans_le ht_mem.1) ht0).elim
        · exact hgt
  filter_upwards [ae_all_iff.mpr hall_N,
    ae_flowOrbitalIntegral_congr hT_meas hT_mp hf₀_eq] with x hx hflow_eq
  let tk : ℕ → ℝ := zeroSeqAux hx
  have htk_zero : ∀ k : ℕ, flowOrbitalIntegral T f₀ (tk k) x = 0 := by
    intro k
    cases k with
    | zero => exact (hx 0).choose_spec.2
    | succ k => exact (hx (max (k + 1) (⌊zeroSeqAux hx k⌋₊ + 1))).choose_spec.2
  have htk_mono : StrictMono tk := strictMono_nat_of_lt_succ fun k ↦ by
    have hlt1 : tk k < ((⌊tk k⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one (tk k)
    have hle2 : ((⌊tk k⌋₊ + 1 : ℕ) : ℝ) ≤ ((max (k + 1) (⌊tk k⌋₊ + 1) : ℕ) : ℝ) :=
      Nat.cast_le.mpr (le_max_right _ _)
    have hlt3 : ((max (k + 1) (⌊tk k⌋₊ + 1) : ℕ) : ℝ) < tk (k + 1) :=
      (hx (max (k + 1) (⌊zeroSeqAux hx k⌋₊ + 1))).choose_spec.1
    exact (hlt1.trans_le hle2).trans hlt3
  have htk_ge : ∀ k : ℕ, (k : ℝ) ≤ tk k := by
    intro k
    cases k with
    | zero => exact (hx 0).choose_spec.1.le
    | succ k =>
      have hle : ((k + 1 : ℕ) : ℝ) ≤ ((max (k + 1) (⌊tk k⌋₊ + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (le_max_left _ _)
      have hlt : ((max (k + 1) (⌊tk k⌋₊ + 1) : ℕ) : ℝ) < tk (k + 1) :=
        (hx (max (k + 1) (⌊zeroSeqAux hx k⌋₊ + 1))).choose_spec.1
      exact hle.trans hlt.le
  refine ⟨tk, htk_mono, tendsto_atTop_mono htk_ge tendsto_natCast_atTop_atTop, fun k ↦ ?_⟩
  rw [hflow_eq (tk k), htk_zero k]

end Shneiberg

end Papers.arxiv_2411_13486

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Aymard, "Oscillating Turing
   patterns, chaos and strange attractors in a reaction-diffusion system augmented with self-
   and cross-diffusion terms", arXiv:2412.17076, https://arxiv.org/abs/2412.17076. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17076.Model
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local and Global Energy Phase-Space Attractors

This module formalizes Section 4 (*Chaos and strange attractors*) of the source paper, defining
both the local spatial-probe phase-space trajectory set $A$ at $x = 0$ and the global energy
phase-space trajectory set $A_E$ in the $(E(t), \frac{d}{dt}E(t))$ plane over a time window
$[\tau, T]$.

## Main declarations

- `localPhaseAttractor`, `mem_localPhaseAttractor_iff`, `localPhaseAttractor_nonempty`,
  `localPhaseAttractor_mono`: local phase-space trajectory set
  $A = \{(u_1(t, 0), u_2(t, 0)) \mid t \in [\tau, T]\}$ (`\label{attractor_local}`).
- `energyPhaseAttractor`, `mem_energyPhaseAttractor_iff`, `energyPhaseAttractor_nonempty`,
  `energyPhaseAttractor_mono`: global energy phase-space trajectory set
  $A_E = \{(E(t), \frac{d}{dt}E(t)) \mid t \in [\tau, T]\}$ (`\label{attractor_global}`).
- `normalizedTime`, `unnormalizedTime`, `mapsTo_normalizedTime_Icc`, `surjOn_normalizedTime_Icc`,
  `normalizedTime_zero_left`: affine time rescaling mapping $[\tau, T]$ onto $[0, 1]$.
- `spatialShift`, `energyFunctional_spatialShift`, `energyPhaseAttractor_spatialShift`,
  `localPhaseAttractor_spatialShift`: spatial translation invariance of $A_E$ on
  $2 L_x$-periodic states contrasted with the spatial dependence of $A$.
- `isCompact_localPhaseAttractor`, `isBounded_localPhaseAttractor`,
  `isCompact_energyPhaseAttractor`, `isBounded_energyPhaseAttractor`: compactness and boundedness
  of continuous phase-space trajectory sets over $[\tau, T]$.
- `localPhaseAttractor_eq_singleton_of_steadyState`,
  `energyPhaseAttractor_eq_singleton_of_steadyState`,
  `localPhaseAttractor_eq_of_timePeriodic`, `energyPhaseAttractor_eq_of_timePeriodic`:
  reduction to a singleton at steady states and saturation after one period $T_0$ along
  $T_0$-periodic orbits.
- `mem_energyPhaseAttractor_energyBalance`, `mem_energyPhaseAttractor_snd_nonpos_of_eta_zero`:
  energy non-negativity and the energy balance identity along periodic classical solutions.

## Source correspondence

- `spectral.tex` (`arXiv:2412.17076`, Section 4, equations
  `\label{attractor_local}` and `\label{attractor_global}`).
-/

public section

namespace Papers.arxiv_2412_17076

open MeasureTheory Set

section PhaseSpaceDefinitions

/-- Local phase-space trajectory set (`\label{attractor_local}`):
$A = \{(u_1(t, 0), u_2(t, 0)) \mid t \in [\tau, T]\}$ recording the two species concentrations at
the spatial midpoint $x = 0$ over the time window $[\tau, T]$. -/
def localPhaseAttractor (u1 u2 : ℝ → ℝ → ℝ) (τ T : ℝ) : Set (ℝ × ℝ) :=
  (fun t ↦ (u1 t 0, u2 t 0)) '' Set.Icc τ T

@[simp]
lemma mem_localPhaseAttractor_iff {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ} {q : ℝ × ℝ} :
    q ∈ localPhaseAttractor u1 u2 τ T ↔ ∃ t ∈ Set.Icc τ T, (u1 t 0, u2 t 0) = q :=
  Set.mem_image _ _ _

/-- Any time $t \in [\tau, T]$ produces a point $(u_1(t, 0), u_2(t, 0))$ in
`localPhaseAttractor`. -/
theorem mem_localPhaseAttractor_of_mem_Icc {u1 u2 : ℝ → ℝ → ℝ} {τ T t : ℝ} (ht : t ∈ Set.Icc τ T) :
    (u1 t 0, u2 t 0) ∈ localPhaseAttractor u1 u2 τ T :=
  Set.mem_image_of_mem _ ht

/-- Non-emptiness of `localPhaseAttractor` whenever $\tau \le T$. -/
theorem localPhaseAttractor_nonempty {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ} (hτT : τ ≤ T) :
    (localPhaseAttractor u1 u2 τ T).Nonempty :=
  (Set.nonempty_Icc.mpr hτT).image _

/-- Monotonicity of `localPhaseAttractor` under enlarging the time window
$[\tau_1, T_1] \subseteq [\tau_2, T_2]$. -/
theorem localPhaseAttractor_mono {u1 u2 : ℝ → ℝ → ℝ} {τ₁ τ₂ T₁ T₂ : ℝ}
    (hτ : τ₂ ≤ τ₁) (hT : T₁ ≤ T₂) :
    localPhaseAttractor u1 u2 τ₁ T₁ ⊆ localPhaseAttractor u1 u2 τ₂ T₂ :=
  Set.image_mono (Set.Icc_subset_Icc hτ hT)

/-- Global energy phase-space trajectory set (`\label{attractor_global}`):
$A_E = \{(E(t), \frac{d}{dt} E(t)) \mid t \in [\tau, T]\}$ tracking the total free energy and its
time derivative over $[\tau, T]$. -/
noncomputable def energyPhaseAttractor (p : ModelParams) (u1 u2 : ℝ → ℝ → ℝ)
    (τ T : ℝ) : Set (ℝ × ℝ) :=
  (fun t ↦ (energyFunctional p (u1 t) (u2 t),
    deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t)) '' Set.Icc τ T

@[simp]
lemma mem_energyPhaseAttractor_iff {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    {q : ℝ × ℝ} :
    q ∈ energyPhaseAttractor p u1 u2 τ T ↔
      ∃ t ∈ Set.Icc τ T,
        (energyFunctional p (u1 t) (u2 t),
          deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t) = q :=
  Set.mem_image _ _ _

/-- Any time $t \in [\tau, T]$ produces a point $(E(t), \frac{d}{dt} E(t))$ in
`energyPhaseAttractor`. -/
theorem mem_energyPhaseAttractor_of_mem_Icc {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ}
    {τ T t : ℝ} (ht : t ∈ Set.Icc τ T) :
    (energyFunctional p (u1 t) (u2 t),
      deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t) ∈
      energyPhaseAttractor p u1 u2 τ T :=
  Set.mem_image_of_mem _ ht

/-- Non-emptiness of `energyPhaseAttractor` whenever $\tau \le T$. -/
theorem energyPhaseAttractor_nonempty {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hτT : τ ≤ T) :
    (energyPhaseAttractor p u1 u2 τ T).Nonempty :=
  (Set.nonempty_Icc.mpr hτT).image _

/-- Monotonicity of `energyPhaseAttractor` under enlarging the time window
$[\tau_1, T_1] \subseteq [\tau_2, T_2]$. -/
theorem energyPhaseAttractor_mono {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ}
    {τ₁ τ₂ T₁ T₂ : ℝ} (hτ : τ₂ ≤ τ₁) (hT : T₁ ≤ T₂) :
    energyPhaseAttractor p u1 u2 τ₁ T₁ ⊆ energyPhaseAttractor p u1 u2 τ₂ T₂ :=
  Set.image_mono (Set.Icc_subset_Icc hτ hT)

end PhaseSpaceDefinitions

section NormalizedTime

/-- Affine normalized time parameter $s(t) = \frac{t - \tau}{T - \tau}$ mapping $[\tau, T]$ onto
$[0, 1]$ for coloring phase-space trajectories from initial time ($s = 0$) to final time
($s = 1$). -/
noncomputable def normalizedTime (τ T t : ℝ) : ℝ :=
  (t - τ) / (T - τ)

/-- Inverse affine time parameterization $t(s) = \tau + s (T - \tau)$ mapping $[0, 1]$ back onto
$[\tau, T]$. -/
noncomputable def unnormalizedTime (τ T s : ℝ) : ℝ :=
  τ + s * (T - τ)

@[simp]
lemma normalizedTime_left (τ T : ℝ) : normalizedTime τ T τ = 0 := by
  simp [normalizedTime]

lemma normalizedTime_right {τ T : ℝ} (h : τ ≠ T) : normalizedTime τ T T = 1 := by
  unfold normalizedTime
  exact div_self (sub_ne_zero.mpr h.symm)

@[simp]
lemma unnormalizedTime_zero (τ T : ℝ) : unnormalizedTime τ T 0 = τ := by
  simp [unnormalizedTime]

@[simp]
lemma unnormalizedTime_one (τ T : ℝ) : unnormalizedTime τ T 1 = T := by
  simp [unnormalizedTime]

/-- `unnormalizedTime` is a left inverse to `normalizedTime` whenever $\tau \ne T$. -/
theorem unnormalizedTime_normalizedTime {τ T t : ℝ} (h : τ ≠ T) :
    unnormalizedTime τ T (normalizedTime τ T t) = t := by
  have hne : T - τ ≠ 0 := sub_ne_zero.mpr h.symm
  unfold unnormalizedTime normalizedTime
  rw [div_mul_cancel₀ _ hne]
  ring

/-- `normalizedTime` is a left inverse to `unnormalizedTime` whenever $\tau \ne T$. -/
theorem normalizedTime_unnormalizedTime {τ T s : ℝ} (h : τ ≠ T) :
    normalizedTime τ T (unnormalizedTime τ T s) = s := by
  have hne : T - τ ≠ 0 := sub_ne_zero.mpr h.symm
  unfold unnormalizedTime normalizedTime
  simp [mul_div_cancel_right₀ _ hne]

/-- For $\tau < T$, `normalizedTime τ T` maps $[\tau, T]$ into $[0, 1]$. -/
theorem mapsTo_normalizedTime_Icc {τ T : ℝ} (hτT : τ < T) :
    Set.MapsTo (normalizedTime τ T) (Set.Icc τ T) (Set.Icc 0 1) := by
  intro t ht
  have hden : 0 < T - τ := sub_pos.mpr hτT
  refine ⟨div_nonneg (sub_nonneg.mpr ht.1) hden.le, ?_⟩
  exact (div_le_one hden).mpr (sub_le_sub_right ht.2 τ)

/-- For $\tau \le T$, `unnormalizedTime τ T` maps $[0, 1]$ into $[\tau, T]$. -/
theorem mapsTo_unnormalizedTime_Icc {τ T : ℝ} (hτT : τ ≤ T) :
    Set.MapsTo (unnormalizedTime τ T) (Set.Icc 0 1) (Set.Icc τ T) := by
  intro s hs
  have hlen : 0 ≤ T - τ := sub_nonneg.mpr hτT
  unfold unnormalizedTime
  refine ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

/-- For $\tau < T$, `normalizedTime τ T` maps $[\tau, T]$ surjectively onto $[0, 1]$. -/
theorem surjOn_normalizedTime_Icc {τ T : ℝ} (hτT : τ < T) :
    Set.SurjOn (normalizedTime τ T) (Set.Icc τ T) (Set.Icc 0 1) := by
  intro s hs
  refine ⟨unnormalizedTime τ T s, mapsTo_unnormalizedTime_Icc hτT.le hs, ?_⟩
  exact normalizedTime_unnormalizedTime hτT.ne

/-- Starting at $\tau = 0$, the normalized time simplifies to $t / T$. -/
@[simp]
lemma normalizedTime_zero_left (T t : ℝ) : normalizedTime 0 T t = t / T := by
  simp [normalizedTime]

end NormalizedTime

section SpatialTranslation

/-- Spatial translation $(x, t) \mapsto u(t, x + x_0)$ by offset $x_0 \in \mathbb{R}$. -/
def spatialShift (x0 : ℝ) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t x ↦ u t (x + x0)

@[simp]
lemma spatialShift_apply (x0 : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) :
    spatialShift x0 u t x = u t (x + x0) := by
  unfold spatialShift
  rfl

@[simp]
lemma spatialShift_zero (u : ℝ → ℝ → ℝ) : spatialShift 0 u = u := by
  ext t x
  simp

/-- Spatial translation invariance of the total free energy $E(u_1, u_2)$ on $2 L_x$-periodic
fields: shifting both species by $x_0$ preserves $E(u_1(t), u_2(t))$ at every time $t$. -/
theorem energyFunctional_spatialShift (p : ModelParams) {u1 u2 : ℝ → ℝ → ℝ}
    (hper1 : ∀ t x, u1 t (x + 2 * p.Lx) = u1 t x)
    (hper2 : ∀ t x, u2 t (x + 2 * p.Lx) = u2 t x)
    (x0 t : ℝ) :
    energyFunctional p (spatialShift x0 u1 t) (spatialShift x0 u2 t) =
      energyFunctional p (u1 t) (u2 t) := by
  let g : ℝ → ℝ := fun x ↦ energyDensity p (u1 t x) (u2 t x)
  have hg_per : Function.Periodic g (2 * p.Lx) := by
    intro x
    simp only [g, hper1 t x, hper2 t x]
  have hshift :
      (∫ x in (-p.Lx)..p.Lx, g (x + x0)) = ∫ x in (-p.Lx + x0)..(p.Lx + x0), g x :=
    intervalIntegral.integral_comp_add_right g x0
  have hper_int := hg_per.intervalIntegral_add_eq (-p.Lx + x0) (-p.Lx)
  have ha : -p.Lx + x0 + 2 * p.Lx = p.Lx + x0 := by ring
  have hb : -p.Lx + 2 * p.Lx = p.Lx := by ring
  rw [ha, hb] at hper_int
  change (∫ x in (-p.Lx)..p.Lx, g (x + x0)) = ∫ x in (-p.Lx)..p.Lx, g x
  rw [hshift, hper_int]

/-- Global spatial translation invariance of `energyPhaseAttractor` (`\label{attractor_global}`):
for $2 L_x$-periodic fields $(u_1, u_2)$, the energy phase-space attractor $A_E$ is independent of
spatial shifts $x_0 \in \mathbb{R}$. -/
theorem energyPhaseAttractor_spatialShift (p : ModelParams) {u1 u2 : ℝ → ℝ → ℝ}
    (hper1 : ∀ t x, u1 t (x + 2 * p.Lx) = u1 t x)
    (hper2 : ∀ t x, u2 t (x + 2 * p.Lx) = u2 t x)
    (x0 τ T : ℝ) :
    energyPhaseAttractor p (spatialShift x0 u1) (spatialShift x0 u2) τ T =
      energyPhaseAttractor p u1 u2 τ T := by
  have hE :
      (fun s ↦ energyFunctional p (spatialShift x0 u1 s) (spatialShift x0 u2 s)) =
        fun s ↦ energyFunctional p (u1 s) (u2 s) :=
    funext fun s ↦ energyFunctional_spatialShift p hper1 hper2 x0 s
  unfold energyPhaseAttractor
  congr 1
  ext t
  · exact congr_fun hE t
  · rw [hE]

/-- Under a spatial shift by $x_0$, the local phase-space trajectory set `localPhaseAttractor`
probes the shifted spatial coordinate $x_0$ rather than $x = 0$, illustrating its local nature
relative to $A_E$. -/
theorem localPhaseAttractor_spatialShift (u1 u2 : ℝ → ℝ → ℝ) (x0 τ T : ℝ) :
    localPhaseAttractor (spatialShift x0 u1) (spatialShift x0 u2) τ T =
      (fun t ↦ (u1 t x0, u2 t x0)) '' Set.Icc τ T := by
  unfold localPhaseAttractor
  congr 1
  ext t <;> simp

end SpatialTranslation

section CompactnessAndBoundedness

/-- Compactness of `localPhaseAttractor` whenever $t \mapsto (u_1(t, 0), u_2(t, 0))$ is
continuous on $[\tau, T]$. -/
theorem isCompact_localPhaseAttractor {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hcont : ContinuousOn (fun t ↦ (u1 t 0, u2 t 0)) (Set.Icc τ T)) :
    IsCompact (localPhaseAttractor u1 u2 τ T) :=
  isCompact_Icc.image_of_continuousOn hcont

/-- Boundedness of `localPhaseAttractor` whenever $t \mapsto (u_1(t, 0), u_2(t, 0))$ is
continuous on $[\tau, T]$. -/
theorem isBounded_localPhaseAttractor {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hcont : ContinuousOn (fun t ↦ (u1 t 0, u2 t 0)) (Set.Icc τ T)) :
    Bornology.IsBounded (localPhaseAttractor u1 u2 τ T) :=
  (isCompact_localPhaseAttractor hcont).isBounded

/-- Compactness of `energyPhaseAttractor` whenever $t \mapsto (E(t), \frac{d}{dt}E(t))$ is
continuous on $[\tau, T]$. -/
theorem isCompact_energyPhaseAttractor {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hcont : ContinuousOn
      (fun t ↦ (energyFunctional p (u1 t) (u2 t),
        deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t))
      (Set.Icc τ T)) :
    IsCompact (energyPhaseAttractor p u1 u2 τ T) :=
  isCompact_Icc.image_of_continuousOn hcont

/-- Boundedness of `energyPhaseAttractor` whenever $t \mapsto (E(t), \frac{d}{dt}E(t))$ is
continuous on $[\tau, T]$. -/
theorem isBounded_energyPhaseAttractor {p : ModelParams} {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hcont : ContinuousOn
      (fun t ↦ (energyFunctional p (u1 t) (u2 t),
        deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t))
      (Set.Icc τ T)) :
    Bornology.IsBounded (energyPhaseAttractor p u1 u2 τ T) :=
  (isCompact_energyPhaseAttractor hcont).isBounded

end CompactnessAndBoundedness

section SteadyStateAndPeriodicOrbits

/-- At a stationary state $u_i(t, x) = \bar{u}_i(x)$, `localPhaseAttractor` reduces to the
single point $\{(\bar{u}_1(0), \bar{u}_2(0))\}$ for any $\tau \le T$. -/
theorem localPhaseAttractor_eq_singleton_of_steadyState {u1 u2 : ℝ → ℝ → ℝ}
    {ubar1 ubar2 : ℝ → ℝ} (hu1 : ∀ t x, u1 t x = ubar1 x) (hu2 : ∀ t x, u2 t x = ubar2 x)
    {τ T : ℝ} (hτT : τ ≤ T) :
    localPhaseAttractor u1 u2 τ T = {(ubar1 0, ubar2 0)} := by
  have hfn : (fun t ↦ (u1 t 0, u2 t 0)) = fun _ ↦ (ubar1 0, ubar2 0) :=
    funext fun t ↦ Prod.ext (hu1 t 0) (hu2 t 0)
  unfold localPhaseAttractor
  rw [hfn]
  exact (Set.nonempty_Icc.mpr hτT).image_const _

/-- At a stationary state $u_i(t, x) = \bar{u}_i(x)$, `energyPhaseAttractor` reduces to the
single equilibrium point $\{(E(\bar{u}_1, \bar{u}_2), 0)\}$ for any $\tau \le T$. -/
theorem energyPhaseAttractor_eq_singleton_of_steadyState (p : ModelParams) {u1 u2 : ℝ → ℝ → ℝ}
    {ubar1 ubar2 : ℝ → ℝ} (hu1 : ∀ t x, u1 t x = ubar1 x) (hu2 : ∀ t x, u2 t x = ubar2 x)
    {τ T : ℝ} (hτT : τ ≤ T) :
    energyPhaseAttractor p u1 u2 τ T = {(energyFunctional p ubar1 ubar2, 0)} := by
  have hu1_eq : ∀ s, u1 s = ubar1 := fun s ↦ funext (hu1 s)
  have hu2_eq : ∀ s, u2 s = ubar2 := fun s ↦ funext (hu2 s)
  have hE :
      (fun s ↦ energyFunctional p (u1 s) (u2 s)) =
        fun _ ↦ energyFunctional p ubar1 ubar2 :=
    funext fun s ↦ by rw [hu1_eq s, hu2_eq s]
  have hfn :
      (fun t ↦ (energyFunctional p (u1 t) (u2 t),
        deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t)) =
        fun _ ↦ (energyFunctional p ubar1 ubar2, 0) := by
    ext t
    · simp [hu1_eq, hu2_eq]
    · simp [hE]
  unfold energyPhaseAttractor
  rw [hfn]
  exact (Set.nonempty_Icc.mpr hτT).image_const _

private lemma periodic_sub_int_mul {f : ℝ → ℝ} {T₀ : ℝ}
    (hper : ∀ t, f (t + T₀) = f t) (t : ℝ) (k : ℤ) :
    f (t - (k : ℝ) * T₀) = f t := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have hstep : t - ((n + 1 : ℤ) : ℝ) * T₀ + T₀ = t - (n : ℝ) * T₀ := by
      push_cast
      ring
    calc
      f (t - ((n + 1 : ℤ) : ℝ) * T₀) = f (t - ((n + 1 : ℤ) : ℝ) * T₀ + T₀) :=
        (hper _).symm
      _ = f (t - (n : ℝ) * T₀) := by rw [hstep]
      _ = f t := ih
  | pred n ih =>
    have hstep :
        t - ((- (n : ℤ) - 1 : ℤ) : ℝ) * T₀ = (t - ((- (n : ℤ) : ℤ) : ℝ) * T₀) + T₀ := by
      push_cast
      ring
    calc
      f (t - ((- (n : ℤ) - 1 : ℤ) : ℝ) * T₀) =
          f ((t - ((- (n : ℤ) : ℤ) : ℝ) * T₀) + T₀) := by rw [hstep]
      _ = f (t - ((- (n : ℤ) : ℤ) : ℝ) * T₀) := hper _
      _ = f t := ih

private lemma exists_shifted_mem_Icc_period {T₀ : ℝ} (hT₀ : 0 < T₀) (τ t : ℝ) :
    ∃ k : ℤ, t - (k : ℝ) * T₀ ∈ Set.Icc τ (τ + T₀) := by
  let k : ℤ := ⌊(t - τ) / T₀⌋
  refine ⟨k, ?_, ?_⟩
  · have hle : (k : ℝ) * T₀ ≤ t - τ :=
      (le_div_iff₀ hT₀).mp (Int.floor_le ((t - τ) / T₀))
    linarith
  · have hlt : t - τ < ((k : ℝ) + 1) * T₀ :=
      (div_lt_iff₀ hT₀).mp (Int.lt_floor_add_one ((t - τ) / T₀))
    linarith

/-- Periodic orbit saturation for `localPhaseAttractor`: if $(u_1, u_2)$ is $T_0$-periodic in
time with $T_0 > 0$, then for every $T \ge \tau + T_0$, the trajectory set over $[\tau, T]$
coincides with the single-period closed curve over $[\tau, \tau + T_0]$. -/
theorem localPhaseAttractor_eq_of_timePeriodic {u1 u2 : ℝ → ℝ → ℝ} {T₀ τ T : ℝ}
    (hT₀ : 0 < T₀) (hper1 : ∀ t x, u1 (t + T₀) x = u1 t x)
    (hper2 : ∀ t x, u2 (t + T₀) x = u2 t x) (hT : τ + T₀ ≤ T) :
    localPhaseAttractor u1 u2 τ T = localPhaseAttractor u1 u2 τ (τ + T₀) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩
    obtain ⟨k, hk⟩ := exists_shifted_mem_Icc_period hT₀ τ t
    refine ⟨t - (k : ℝ) * T₀, hk, Prod.ext ?_ ?_⟩
    · exact periodic_sub_int_mul (f := fun s ↦ u1 s 0) (fun s ↦ hper1 s 0) t k
    · exact periodic_sub_int_mul (f := fun s ↦ u2 s 0) (fun s ↦ hper2 s 0) t k
  · exact localPhaseAttractor_mono le_rfl hT

/-- Periodic orbit saturation for `energyPhaseAttractor`: if $(u_1, u_2)$ is $T_0$-periodic in
time with $T_0 > 0$, then for every $T \ge \tau + T_0$, the energy phase-space trajectory set over
$[\tau, T]$ coincides with the single-period closed curve over $[\tau, \tau + T_0]$. -/
theorem energyPhaseAttractor_eq_of_timePeriodic (p : ModelParams) {u1 u2 : ℝ → ℝ → ℝ}
    {T₀ τ T : ℝ} (hT₀ : 0 < T₀) (hper1 : ∀ t x, u1 (t + T₀) x = u1 t x)
    (hper2 : ∀ t x, u2 (t + T₀) x = u2 t x) (hT : τ + T₀ ≤ T) :
    energyPhaseAttractor p u1 u2 τ T = energyPhaseAttractor p u1 u2 τ (τ + T₀) := by
  let E : ℝ → ℝ := fun s ↦ energyFunctional p (u1 s) (u2 s)
  have hE_per : ∀ s, E (s + T₀) = E s := by
    intro s
    have hu1 : u1 (s + T₀) = u1 s := funext (hper1 s)
    have hu2 : u2 (s + T₀) = u2 s := funext (hper2 s)
    simp only [E, hu1, hu2]
  have hdE_per : ∀ s, deriv E (s + T₀) = deriv E s := by
    intro s
    have hshift : (fun r ↦ E (r + T₀)) = E := funext hE_per
    have hcomp : deriv (fun r ↦ E (r + T₀)) s = deriv E (s + T₀) :=
      deriv_comp_add_const E T₀ s
    rw [hshift] at hcomp
    exact hcomp.symm
  apply Set.Subset.antisymm
  · rintro _ ⟨t, _, rfl⟩
    obtain ⟨k, hk⟩ := exists_shifted_mem_Icc_period hT₀ τ t
    refine ⟨t - (k : ℝ) * T₀, hk, Prod.ext ?_ ?_⟩
    · exact periodic_sub_int_mul hE_per t k
    · exact periodic_sub_int_mul hdE_per t k
  · exact energyPhaseAttractor_mono le_rfl hT

end SteadyStateAndPeriodicOrbits

section EnergyBalanceConstraint

/-- Energy balance constraint on `energyPhaseAttractor`: for any periodic classical solution
$(u_1, u_2)$ on $[\tau, T]$ with non-negative diffusion parameters, every point $(e, \dot{e}) \in
A_E$ satisfies $e \ge 0$ and $\dot{e} = -\sum_{i=1}^2 \|\partial_x \mu_i(t)\|_{L^2(\Omega)}^2
+ \sum_{i=1}^2 \langle R_i(t), \mu_i(t) \rangle_{L^2(\Omega)}$ for some $t \in [\tau, T]$. -/
theorem mem_energyPhaseAttractor_energyBalance {p : ModelParams}
    (hp : HasNonnegDiffusion p) {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hsol : ∀ t ∈ Set.Icc τ T, IsPeriodicClassicalSolution p u1 u2 t)
    {e de : ℝ} (hmem : (e, de) ∈ energyPhaseAttractor p u1 u2 τ T) :
    0 ≤ e ∧ ∃ t ∈ Set.Icc τ T,
      e = energyFunctional p (u1 t) (u2 t) ∧
      de = - (∫ x in (-p.Lx)..p.Lx,
                (deriv (fun y ↦ chemPot1 p (u1 t y) (u2 t y)) x) ^ 2) -
           (∫ x in (-p.Lx)..p.Lx,
                (deriv (fun y ↦ chemPot2 p (u1 t y) (u2 t y)) x) ^ 2) +
           ∫ x in (-p.Lx)..p.Lx,
             (reaction1 p (u1 t x) (u2 t x) * chemPot1 p (u1 t x) (u2 t x) +
              reaction2 p (u1 t x) (u2 t x) * chemPot2 p (u1 t x) (u2 t x)) := by
  obtain ⟨t, ht, hpair⟩ := mem_energyPhaseAttractor_iff.mp hmem
  obtain ⟨he, hde⟩ := Prod.mk.inj hpair
  refine ⟨he ▸ energyFunctional_nonneg hp (u1 t) (u2 t), t, ht, he.symm, ?_⟩
  exact hde.symm.trans (hasDerivAt_energyFunctional (hsol t ht)).deriv

/-- In the pure self- and cross-diffusion regime ($\eta = 0$), every point $(e, \dot{e})$ in the
global energy phase-space attractor $A_E$ along a periodic classical solution satisfies
$\dot{e} \le 0$. -/
theorem mem_energyPhaseAttractor_snd_nonpos_of_eta_zero {p : ModelParams}
    (hη : p.η = 0) {u1 u2 : ℝ → ℝ → ℝ} {τ T : ℝ}
    (hsol : ∀ t ∈ Set.Icc τ T, IsPeriodicClassicalSolution p u1 u2 t)
    {e de : ℝ} (hmem : (e, de) ∈ energyPhaseAttractor p u1 u2 τ T) :
    de ≤ 0 := by
  obtain ⟨t, ht, hpair⟩ := mem_energyPhaseAttractor_iff.mp hmem
  have hde : deriv (fun s ↦ energyFunctional p (u1 s) (u2 s)) t = de := (Prod.mk.inj hpair).2
  rw [← hde]
  exact deriv_energyFunctional_nonpos_of_eta_zero hη (hsol t ht)

/-- Non-vacuity witness: along the trivial homogeneous state $(u_1, u_2) \equiv (0, 0)$, the
energy phase-space attractor reduces to the origin $\{(0, 0)\}$ for every $\tau \le T$. -/
theorem energyPhaseAttractor_zero_solution (p : ModelParams) {τ T : ℝ} (hτT : τ ≤ T) :
    energyPhaseAttractor p (fun _ _ ↦ 0) (fun _ _ ↦ 0) τ T = {(0, 0)} := by
  rw [energyPhaseAttractor_eq_singleton_of_steadyState p
    (ubar1 := fun _ ↦ 0) (ubar2 := fun _ ↦ 0) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hτT]
  have hE0 : energyFunctional p (fun _ ↦ 0) (fun _ ↦ 0) = 0 := by
    change (∫ x in (-p.Lx)..p.Lx, energyDensity p 0 0) = 0
    simp
  rw [hE0]

end EnergyBalanceConstraint

end Papers.arxiv_2412_17076

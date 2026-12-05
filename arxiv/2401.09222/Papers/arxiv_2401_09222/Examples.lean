module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunchen Tsai, Shingyu Leung, "Local
   Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems", arXiv:2401.09222,
   https://arxiv.org/abs/2401.09222. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_09222.NormalizedL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Analytical Flow Models and Section 4 Examples

Formalizes the four analytical velocity fields and exact trajectory properties analyzed in
Section 4 of Tsai and Leung (`arXiv:2401.09222`):

1. **Circular / Annular Ring Flow** (`SubSec:Circular`, `content.tex:326-347`): piecewise rotational
   flow with static exterior where $\mathrm{LTV} = 0$ and $\sigma_0^1 = 0$.
2. **Standing Wave Flow** (`SubSec:StandingWave`, `SubSec:3trajEval`, `content.tex:349-386`):
   explicit oscillatory trajectories $\mathbf{x}(t) = (1 + \varepsilon \sin(\omega t))\mathbf{x}_0$,
   stationary nodal rays $\theta = (2m - 1)\pi / (2k)$, identical unit flow map $f = \mathrm{id}$
   and vanishing FTLE $\sigma_0^1 \equiv 0$ at $T = 1$ ($\omega = 8\pi$), contrasted with strictly
   positive intermediate-time displacement variation (even for $k = 3$ sample points on
   $[0, 0.125]$).
3. **Double Gyre Flow** (`SubSec:DoubleGyre`, `content.tex:388-442`): time-periodic Hamiltonian
   velocity field on $[0, 2] \times [0, 1]$, divergence-free structure, and boundary invariance.
4. **Artificial FTLE Ridge Flow** (`SubSec:ArtificialRidge`, `content.tex:512-533`): divergence-free
   quadratic velocity field $(x - y^2, -y + x^2)$ exhibiting finite-time domain exit on
   $[-6, 6]^2$ over $[0, 5]$.

## Main declarations

- `circularFlowVelocity`, `ringFlowVelocity`, `circularFlow_ringFlow_discrepancy`,
  `circularFlowVelocity_unbounded_support`, `isTrajectory_const_of_vel_eq_zero`,
  `isTrajectory_ringFlow_circle`, `isFlowMap_ringFlow_annulus`, `ltv_eq_zero_on_static_region`,
  `circularFlow_static_ltv_eq_zero`, `ringFlow_static_ltv_eq_zero`: circular/annular flow
  velocity fields, indicator discrepancy, circular orbits, and static `ltv = 0`.
- `standingWaveEpsilon`, `standingWaveVelocity`, `standingWaveTraj`,
  `isTrajectory_standingWaveTraj`, `standingWaveTraj_stationary_nodal`,
  `standingWaveTraj_periodic_one`, `standingWave_ftle_eq_zero`,
  `standingWave_threePoint_midpoint`, `standingWave_threePoint_ltv_pos`,
  `standingWave_paper_params_threePoint`: exact Standing Wave trajectory theorem, global vanishing
  of $\sigma_0^1$, and non-vanishing $3$-trajectory intermediate displacement.
- `doubleGyreA`, `doubleGyreB`, `doubleGyreStream`, `doubleGyreVelocity`,
  `doubleGyreVelocity_div_free`, `doubleGyreVelocity_boundary_invariant`: Double Gyre flow
  properties on $[0, 2] \times [0, 1]$.
- `artificialRidgeVelocity`, `artificialRidgeVelocity_div_free`,
  `artificialRidge_no_global_trajectory_at_boundary`: finite-time exit from $[-6, 6]^2$ over
  $[0, 5]$.

## Source correspondence

- `content.tex`:
  Section `\label{SubSec:Circular}` (`content.tex:326-347`),
  Section `\label{SubSec:StandingWave}` (`content.tex:349-369`),
  Section `\label{SubSec:3trajEval}` (`content.tex:370-386`),
  Section `\label{SubSec:DoubleGyre}` (`content.tex:388-442`),
  Section `\label{SubSec:ArtificialRidge}` (`content.tex:512-533`).
-/

public section

open Set

namespace Papers.arxiv_2401_09222

/-- Helper constructor for a planar vector `(a, b)` in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![a, b]

@[simp, grind =]
theorem vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl

@[simp, grind =]
theorem vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl

theorem vec2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1

@[simp, grind =]
theorem vec2_zero_zero : vec2 0 0 = 0 := by
  refine vec2_ext rfl rfl

/-! ### 1. Circular / Ring Flow (`SubSec:Circular`, `content.tex:326-347`) -/

section CircularFlow

/-- Literal velocity field displayed in `content.tex:340-343`:
`(y, -x)` on `(1 - ε)^2 ≤ (x + y)^2 ≤ (1 + ε)^2`, and `(0, 0)` otherwise. -/
noncomputable def circularFlowVelocity (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if (1 - ε) ^ 2 ≤ (x 0 + x 1) ^ 2 ∧ (x 0 + x 1) ^ 2 ≤ (1 + ε) ^ 2 then
    vec2 (x 1) (-x 0)
  else
    0

/-- Annular ring velocity field described in `content.tex:339-343`:
`(y, -x)` on `(1 - ε)^2 ≤ x^2 + y^2 ≤ (1 + ε)^2`, and `(0, 0)` otherwise. -/
noncomputable def ringFlowVelocity (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  if (1 - ε) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ (1 + ε) ^ 2 then
    vec2 (x 1) (-x 0)
  else
    0

/-- A vector outside the strip `(1 - ε)^2 ≤ (x + y)^2 ≤ (1 + ε)^2` has zero
`circularFlowVelocity`. -/
theorem circularFlowVelocity_eq_zero_of_outside (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hx : ¬ ((1 - ε) ^ 2 ≤ (x 0 + x 1) ^ 2 ∧ (x 0 + x 1) ^ 2 ≤ (1 + ε) ^ 2)) :
    circularFlowVelocity ε x = 0 := by
  simp [circularFlowVelocity, hx]

/-- A vector outside the annulus `(1 - ε)^2 ≤ x^2 + y^2 ≤ (1 + ε)^2` has zero
`ringFlowVelocity`. -/
theorem ringFlowVelocity_eq_zero_of_outside (ε : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (hx : ¬ ((1 - ε) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ (1 + ε) ^ 2)) :
    ringFlowVelocity ε x = 0 := by
  simp [ringFlowVelocity, hx]

/-- **Indicator discrepancy (`content.tex:341`)**: at the paper parameter `ε = 0.1`, the literal
strip condition `(1 - ε)^2 ≤ (x + y)^2 ≤ (1 + ε)^2` (`circularFlowVelocity`) and the intended
origin-centered annulus condition `(1 - ε)^2 ≤ x^2 + y^2 ≤ (1 + ε)^2` (`ringFlowVelocity`)
disagree in both directions: `(2, -1)` lies inside the strip but outside the annulus, while
`(3/4, 3/4)` lies inside the annulus but outside the strip. -/
theorem circularFlow_ringFlow_discrepancy :
    circularFlowVelocity (1 / 10) (vec2 2 (-1)) ≠ 0 ∧
      ringFlowVelocity (1 / 10) (vec2 2 (-1)) = 0 ∧
    ringFlowVelocity (1 / 10) (vec2 (3 / 4) (3 / 4)) ≠ 0 ∧
      circularFlowVelocity (1 / 10) (vec2 (3 / 4) (3 / 4)) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hcond : (1 - (1 / 10 : ℝ)) ^ 2 ≤ (vec2 2 (-1) 0 + vec2 2 (-1) 1) ^ 2 ∧
        (vec2 2 (-1) 0 + vec2 2 (-1) 1) ^ 2 ≤ (1 + (1 / 10 : ℝ)) ^ 2 := by
      simp; norm_num
    simp only [circularFlowVelocity, hcond]
    intro h0
    have hcomp := congrFun (congrArg WithLp.ofLp h0) 0
    simp at hcomp
  · apply ringFlowVelocity_eq_zero_of_outside
    simp
    norm_num
  · have hcond : (1 - (1 / 10 : ℝ)) ^ 2 ≤ vec2 (3 / 4) (3 / 4) 0 ^ 2 + vec2 (3 / 4) (3 / 4) 1 ^ 2 ∧
        vec2 (3 / 4) (3 / 4) 0 ^ 2 + vec2 (3 / 4) (3 / 4) 1 ^ 2 ≤ (1 + (1 / 10 : ℝ)) ^ 2 := by
      simp; norm_num
    simp only [ringFlowVelocity, hcond]
    intro h0
    have hcomp := congrFun (congrArg WithLp.ofLp h0) 0
    simp at hcomp
  · apply circularFlowVelocity_eq_zero_of_outside
    simp
    norm_num

/-- **Unbounded support of the literal strip (`content.tex:341`)**: for every `ε ≥ 0` and every
radius bound `R`, there exists `x` with `R < ‖x‖` where `circularFlowVelocity ε x ≠ 0` while
`ringFlowVelocity ε x = 0`. -/
theorem circularFlowVelocity_unbounded_support {ε : ℝ} (hε : 0 ≤ ε) (R : ℝ) :
    ∃ x : EuclideanSpace ℝ (Fin 2), R < ‖x‖ ∧
      circularFlowVelocity ε x ≠ 0 ∧ ringFlowVelocity ε x = 0 := by
  let t : ℝ := max R (1 + ε) + 1
  let x : EuclideanSpace ℝ (Fin 2) := vec2 (t + (1 + ε)) (-t)
  have ht_gt_R : R < t := lt_of_le_of_lt (le_max_left R (1 + ε)) (lt_add_one _)
  have ht_gt_e : 1 + ε < t := lt_of_le_of_lt (le_max_right R (1 + ε)) (lt_add_one _)
  have ht_pos : 0 < t := lt_of_le_of_lt (by linarith) ht_gt_e
  have hnorm_x : R < ‖x‖ := by
    have hx1 : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
    have habs : |x 1| = t := by
      simp [x, abs_of_pos ht_pos]
    linarith
  have hcond : (1 - ε) ^ 2 ≤ (x 0 + x 1) ^ 2 ∧ (x 0 + x 1) ^ 2 ≤ (1 + ε) ^ 2 := by
    have hsum : x 0 + x 1 = 1 + ε := by simp [x]
    rw [hsum]
    exact ⟨by nlinarith, le_rfl⟩
  have hcirc : circularFlowVelocity ε x ≠ 0 := by
    simp only [circularFlowVelocity, hcond]
    intro h0
    have hcomp := congrFun (congrArg WithLp.ofLp h0) 0
    simp [x] at hcomp
    linarith
  have hring : ringFlowVelocity ε x = 0 := by
    apply ringFlowVelocity_eq_zero_of_outside
    intro ⟨_, hle⟩
    have hx0_nn : 0 ≤ x 0 ^ 2 := sq_nonneg _
    have hx1_gt : (1 + ε) ^ 2 < x 1 ^ 2 := by
      have : x 1 ^ 2 = t ^ 2 := by simp [x]
      rw [this]
      nlinarith
    linarith
  exact ⟨x, hnorm_x, hcirc, hring⟩

/-- Constant trajectory `t ↦ x₀` solves any autonomous ODE at points where `v x₀ = 0`. -/
theorem isTrajectory_const_of_vel_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E → E} {Ω : Set E} {t₀ T : ℝ} {x₀ : E} (hx₀ : x₀ ∈ Ω) (hv : v x₀ = 0) :
    IsTrajectory (fun x _ ↦ v x) Ω t₀ T x₀ (fun _ ↦ x₀) := by
  refine ⟨rfl, fun t _ ↦ ⟨hx₀, ?_⟩⟩
  dsimp only
  rw [hv]
  exact hasDerivAt_const t x₀

/-- Circular orbit `t ↦ (x₀ cos t + y₀ sin t, -x₀ sin t + y₀ cos t)` for the rotational
annular flow `ringFlowVelocity`. -/
noncomputable def ringFlowTraj (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (x₀ 0 * Real.cos t + x₀ 1 * Real.sin t) (-x₀ 0 * Real.sin t + x₀ 1 * Real.cos t)

/-- Inside the annulus `A_ε = {x | (1 - ε)^2 ≤ x₀^2 + x₁^2 ≤ (1 + ε)^2}`, `ringFlowTraj x₀`
solves the `ringFlowVelocity` ODE on `[0, T]` and stays in `A_ε` for all time. -/
theorem isTrajectory_ringFlow_circle {ε T : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    (hx₀ : (1 - ε) ^ 2 ≤ x₀ 0 ^ 2 + x₀ 1 ^ 2 ∧ x₀ 0 ^ 2 + x₀ 1 ^ 2 ≤ (1 + ε) ^ 2) :
    IsTrajectory (fun x _ ↦ ringFlowVelocity ε x)
      {x | (1 - ε) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ (1 + ε) ^ 2}
      0 T x₀ (ringFlowTraj x₀) := by
  have hnorm : ∀ t : ℝ, (ringFlowTraj x₀ t 0) ^ 2 + (ringFlowTraj x₀ t 1) ^ 2 =
      x₀ 0 ^ 2 + x₀ 1 ^ 2 := by
    intro t
    simp only [ringFlowTraj, vec2_zero, vec2_one]
    have hcs := Real.cos_sq_add_sin_sq t
    calc (x₀ 0 * Real.cos t + x₀ 1 * Real.sin t) ^ 2 +
          (-x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) ^ 2
      _ = (x₀ 0 ^ 2 + x₀ 1 ^ 2) * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = x₀ 0 ^ 2 + x₀ 1 ^ 2 := by rw [hcs, mul_one]
  refine ⟨?_, fun t _ ↦ ⟨?_, ?_⟩⟩
  · refine vec2_ext ?_ ?_
    · simp [ringFlowTraj]
    · simp [ringFlowTraj]
  · rw [mem_ofPred_eq, hnorm t]
    exact hx₀
  · have ha : HasDerivAt (fun s ↦ x₀ 0 * Real.cos s + x₀ 1 * Real.sin s)
        (-x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) t := by
      have h1 := (Real.hasDerivAt_cos t).const_mul (x₀ 0)
      have h2 := (Real.hasDerivAt_sin t).const_mul (x₀ 1)
      convert h1.add h2 using 1
      ring
    have hb : HasDerivAt (fun s ↦ -x₀ 0 * Real.sin s + x₀ 1 * Real.cos s)
        (-(x₀ 0 * Real.cos t + x₀ 1 * Real.sin t)) t := by
      have h1 := (Real.hasDerivAt_sin t).const_mul (-x₀ 0)
      have h2 := (Real.hasDerivAt_cos t).const_mul (x₀ 1)
      convert h1.add h2 using 1
      ring
    have heq_vec : ringFlowTraj x₀ =
        fun s : ℝ ↦ (x₀ 0 * Real.cos s + x₀ 1 * Real.sin s) • vec2 1 0 +
          (-x₀ 0 * Real.sin s + x₀ 1 * Real.cos s) • vec2 0 1 := by
      ext s i
      fin_cases i <;> simp [ringFlowTraj]
    have hvel : ringFlowVelocity ε (ringFlowTraj x₀ t) =
        (-x₀ 0 * Real.sin t + x₀ 1 * Real.cos t) • vec2 1 0 +
          (-(x₀ 0 * Real.cos t + x₀ 1 * Real.sin t)) • vec2 0 1 := by
      have hmem : (1 - ε) ^ 2 ≤ ringFlowTraj x₀ t 0 ^ 2 + ringFlowTraj x₀ t 1 ^ 2 ∧
          ringFlowTraj x₀ t 0 ^ 2 + ringFlowTraj x₀ t 1 ^ 2 ≤ (1 + ε) ^ 2 := by
        rw [hnorm t]; exact hx₀
      simp only [ringFlowVelocity, hmem]
      refine vec2_ext ?_ ?_ <;> simp [ringFlowTraj]
    dsimp only
    rw [hvel, heq_vec]
    exact (ha.smul_const (vec2 1 0)).add (hb.smul_const (vec2 0 1))

/-- The rotation map `x₀ ↦ ringFlowTraj x₀ T` is a flow map (`IsFlowMap`) for
`ringFlowVelocity` on the annulus `{(x, y) | (1 - ε)^2 ≤ x^2 + y^2 ≤ (1 + ε)^2}`. -/
theorem isFlowMap_ringFlow_annulus (ε T : ℝ) :
    IsFlowMap (fun x _ ↦ ringFlowVelocity ε x)
      {x | (1 - ε) ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 ∧ x 0 ^ 2 + x 1 ^ 2 ≤ (1 + ε) ^ 2}
      0 T (fun x₀ ↦ ringFlowTraj x₀ T) := fun x₀ hx₀ ↦
  ⟨ringFlowTraj x₀, isTrajectory_ringFlow_circle hx₀, by simp⟩

/-- In any static region where trajectories are constant, `ltv` vanishes (`content.tex:346`). -/
theorem ltv_eq_zero_on_static_region {E Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Φ → Φ → ℝ} (hd : IsTrajectoryMetric d) {Γ : E → Φ} {Ω : Set E} {δ : ℝ} {x : E}
    (hconst : ∀ u ∈ sphereNeighborhood Ω δ x, Γ (x + δ • u) = Γ x)
    (hne : (sphereNeighborhood Ω δ x).Nonempty) :
    ltv d Γ Ω δ x = 0 := by
  rw [ltv_def]
  have himg : ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω δ x) = {0} := by
    ext r
    simp only [mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [hconst u hu]
      exact hd.self _
    · rintro rfl
      obtain ⟨u, hu⟩ := hne
      exact ⟨u, hu, by rw [hconst u hu]; exact hd.self _⟩
  rw [himg, csSup_singleton]

/-- On any neighborhood of `x` disjoint from the support of `circularFlowVelocity ε`, the
displacement trajectories of the stationary ODE solutions vanish identically, so `ltv = 0`
(`content.tex:346`). -/
theorem circularFlow_static_ltv_eq_zero {d : (ℝ → EuclideanSpace ℝ (Fin 2)) →
      (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hd : IsTrajectoryMetric d) {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hstat : ∀ y ∈ Ω, circularFlowVelocity ε y = 0)
    (hne : (sphereNeighborhood Ω δ x).Nonempty) :
    let Γ : EuclideanSpace ℝ (Fin 2) → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
      fun y ↦ displacementTrajectory (fun _ ↦ y) 0
    (∀ y ∈ Ω, IsTrajectory (fun z _ ↦ circularFlowVelocity ε z) Ω 0 1 y (fun _ ↦ y)) ∧
      ltv d Γ Ω δ x = 0 := by
  refine ⟨fun y hy ↦ isTrajectory_const_of_vel_eq_zero hy (hstat y hy), ?_⟩
  exact ltv_eq_zero_on_static_region hd (fun u _ ↦ by
    ext t; simp [displacementTrajectory_apply]) hne

/-- On any neighborhood of `x` disjoint from the annulus of `ringFlowVelocity ε`, the
stationary ODE solutions give zero displacement and `ltv = 0` (`content.tex:346`). -/
theorem ringFlow_static_ltv_eq_zero {d : (ℝ → EuclideanSpace ℝ (Fin 2)) →
      (ℝ → EuclideanSpace ℝ (Fin 2)) → ℝ}
    (hd : IsTrajectoryMetric d) {ε : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} {δ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hstat : ∀ y ∈ Ω, ringFlowVelocity ε y = 0)
    (hne : (sphereNeighborhood Ω δ x).Nonempty) :
    let Γ : EuclideanSpace ℝ (Fin 2) → (ℝ → EuclideanSpace ℝ (Fin 2)) :=
      fun y ↦ displacementTrajectory (fun _ ↦ y) 0
    (∀ y ∈ Ω, IsTrajectory (fun z _ ↦ ringFlowVelocity ε z) Ω 0 1 y (fun _ ↦ y)) ∧
      ltv d Γ Ω δ x = 0 := by
  refine ⟨fun y hy ↦ isTrajectory_const_of_vel_eq_zero hy (hstat y hy), ?_⟩
  exact ltv_eq_zero_on_static_region hd (fun u _ ↦ by
    ext t; simp [displacementTrajectory_apply]) hne

end CircularFlow

/-! ### 2. Standing Wave Flow (`SubSec:StandingWave` & `SubSec:3trajEval`, `content.tex:349-386`) -/

section StandingWave

/-- Angular modulation `ε(θ) = ε_max * cos(k * θ)` (`content.tex:366`). -/
noncomputable def standingWaveEpsilon (εMax : ℝ) (k : ℕ) (θ : ℝ) : ℝ :=
  εMax * Real.cos ((k : ℝ) * θ)

/-- Time-dependent Standing Wave velocity field
`v(x, t) = (ω * ε * cos(ω * t) / (1 + ε * sin(ω * t))) • x` (`content.tex:364`). -/
noncomputable def standingWaveVelocity (ω ε : ℝ) (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  ((ω * ε * Real.cos (ω * t)) / (1 + ε * Real.sin (ω * t))) • x

/-- Exact analytical trajectory `x(t) = (1 + ε * sin(ω * t)) • x₀` (`content.tex:366`). -/
noncomputable def standingWaveTraj (ω ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  (1 + ε * Real.sin (ω * t)) • x₀

/-- For `|ε| < 1`, `1 + ε * sin(ω * t)` is strictly positive for all `t : ℝ`. -/
theorem one_add_mul_sin_pos {ε : ℝ} (hε : |ε| < 1) (ω t : ℝ) :
    0 < 1 + ε * Real.sin (ω * t) := by
  have h1 : |ε * Real.sin (ω * t)| ≤ |ε| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg ε) (Real.abs_sin_le_one _)
  have h2 : -|ε| ≤ ε * Real.sin (ω * t) := (abs_le.mp h1).1
  linarith

/-- Exact ODE verification: `standingWaveTraj ω ε x₀` solves the Standing Wave ODE on `[0, T]`
whenever `|ε| < 1` (`content.tex:364-366`). -/
theorem isTrajectory_standingWaveTraj {ω ε T : ℝ} (hε : |ε| < 1)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsTrajectory (standingWaveVelocity ω ε) univ 0 T x₀ (standingWaveTraj ω ε x₀) := by
  refine ⟨by simp [standingWaveTraj], fun t _ ↦ ⟨mem_univ _, ?_⟩⟩
  have hden : 1 + ε * Real.sin (ω * t) ≠ 0 := (one_add_mul_sin_pos hε ω t).ne'
  have hsin : HasDerivAt (fun s ↦ 1 + ε * Real.sin (ω * s)) (ω * ε * Real.cos (ω * t)) t := by
    have h1 : HasDerivAt (fun s ↦ ω * s) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have h2 : HasDerivAt (fun s ↦ ε * Real.sin (ω * s)) (ε * (Real.cos (ω * t) * ω)) t :=
      (h1.sin).const_mul ε
    convert h2.const_add 1 using 1
    ring
  have htraj : HasDerivAt (standingWaveTraj ω ε x₀) ((ω * ε * Real.cos (ω * t)) • x₀) t :=
    hsin.smul_const x₀
  convert htraj using 1
  simp only [standingWaveVelocity, standingWaveTraj, smul_smul]
  congr 1
  field_simp [hden]

/-- For `|ε| < 1`, `x₀ ↦ standingWaveTraj ω ε x₀ T` is a flow map (`IsFlowMap`) of
`standingWaveVelocity ω ε` on `univ` over `[0, T]`. -/
theorem isFlowMap_standingWave {ω ε T : ℝ} (hε : |ε| < 1) :
    IsFlowMap (standingWaveVelocity ω ε) univ 0 T (fun x₀ ↦ standingWaveTraj ω ε x₀ T) :=
  fun x₀ _ ↦ ⟨standingWaveTraj ω ε x₀, isTrajectory_standingWaveTraj hε x₀, by simp⟩

/-- **Property 1 (`content.tex:368`)**: on nodal rays `θ = (2m - 1)π / (2k)`, `ε = 0` and the
particle trajectory is stationary for all `t : ℝ`. -/
theorem standingWaveTraj_stationary_nodal (εMax ω : ℝ) {k : ℕ} (hk : k ≠ 0) (m : ℤ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    let θ := ((2 * (m : ℝ) - 1) * Real.pi) / (2 * (k : ℝ))
    standingWaveTraj ω (standingWaveEpsilon εMax k θ) x₀ t = x₀ := by
  intro θ
  have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hkθ : (k : ℝ) * θ = (m : ℝ) * Real.pi - Real.pi / 2 := by
    dsimp [θ]
    field_simp [hkR]
  have hcos : Real.cos ((k : ℝ) * θ) = 0 := by
    rw [hkθ, Real.cos_sub_pi_div_two, Real.sin_int_mul_pi]
  simp [standingWaveTraj, standingWaveEpsilon, hcos]

/-- **Property 2 (`content.tex:368`)**: for `ω = 8π`, every particle returns to its initial
position at `t = 1`. -/
theorem standingWaveTraj_periodic_one (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    standingWaveTraj (8 * Real.pi) ε x₀ 1 = x₀ := by
  have hsin : Real.sin (8 * Real.pi * 1) = 0 := by
    have h8 : (8 : ℝ) * Real.pi * 1 = (8 : ℤ) * Real.pi := by norm_num
    rw [h8, Real.sin_int_mul_pi]
  simp only [standingWaveTraj, hsin, mul_zero, add_zero, one_smul]

/-- Because the Standing Wave flow map at `T = 1` (`ω = 8π`) satisfies
$\mathbf{x}(1) = (1 + \varepsilon(\mathbf{x}_0)\sin(8\pi))\mathbf{x}_0 = \mathbf{x}_0$, it equals
the identity map `id` and its classical FTLE vanishes identically across the domain
(`content.tex:368`). -/
theorem standingWave_ftle_eq_zero (ε : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ftle (fun x ↦ standingWaveTraj (8 * Real.pi) (ε x) x 1) 1 x₀ = 0 := by
  have hflow : (fun x : EuclideanSpace ℝ (Fin 2) ↦ standingWaveTraj (8 * Real.pi) (ε x) x 1) = id :=
    funext fun x ↦ standingWaveTraj_periodic_one (ε x) x
  rw [hflow]
  exact ftle_id 1 x₀

/-- **3-Trajectory Intermediate Detection (`SubSec:3trajEval`, `content.tex:383-385`)**:
for `ω = 8π`, `T = 1 / 8`, and `k = 3` sample points (`j = 0, 1, 2`), the midpoint sample
(`j = 1`, `t = 1 / 16`) captures the peak displacement `ε • x₀`. -/
theorem standingWave_threePoint_midpoint (ε : ℝ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    discreteTrajectory 0 (1 / 8 : ℝ) 3
      (displacementTrajectory (standingWaveTraj (8 * Real.pi) ε x₀) 0) ⟨1, by omega⟩ =
    ε • x₀ := by
  have harg : (0 : ℝ) + ((1 : ℕ) : ℝ) * (1 / 8 : ℝ) / ((3 : ℕ) - 1) = 1 / 16 := by norm_num
  have hsin : Real.sin (8 * Real.pi * (1 / 16 : ℝ)) = 1 := by
    have hpi : (8 : ℝ) * Real.pi * (1 / 16 : ℝ) = Real.pi / 2 := by ring
    rw [hpi, Real.sin_pi_div_two]
  simp only [discreteTrajectory_def, displacementTrajectory_apply, standingWaveTraj,
    mul_zero, Real.sin_zero, add_zero, one_smul]
  rw [harg, hsin, mul_one, add_smul, one_smul, add_sub_cancel_left]

/-- **3-Trajectory LTV positivity (`SubSec:3trajEval`, `content.tex:370-386`)**: for any bounded
radial-invariant modulation `ε` on `Ω`, perturbing radially along `x₀ / ‖x₀‖` preserves `ε(x₀)`
and yields strictly positive 3-point `ltv` under `normalizedDiscreteL2Dist`, contrasting with
`standingWave_ftle_eq_zero = 0`. -/
theorem standingWave_threePoint_ltv_pos
    {ε : EuclideanSpace ℝ (Fin 2) → ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hε_bdd : ∃ M : ℝ, ∀ y ∈ Ω, |ε y| ≤ M)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : x₀ ≠ 0) (hε₀ : ε x₀ ≠ 0)
    (hrad : ∀ c : ℝ, 0 < c → ε (c • x₀) = ε x₀)
    {δ : ℝ} (hδ : 0 < δ) (hmem : x₀ + δ • (‖x₀‖⁻¹ • x₀) ∈ Ω) :
    let Γ : EuclideanSpace ℝ (Fin 2) → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun x ↦
      discreteTrajectory 0 (1 / 8 : ℝ) 3
        (displacementTrajectory (standingWaveTraj (8 * Real.pi) (ε x) x) 0)
    (|ε x₀| * δ / Real.sqrt 3 ≤ ltv normalizedDiscreteL2Dist Γ Ω δ x₀) ∧
      0 < ltv normalizedDiscreteL2Dist Γ Ω δ x₀ := by
  intro Γ
  let u₀ : EuclideanSpace ℝ (Fin 2) := ‖x₀‖⁻¹ • x₀
  have hnx : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    simp [u₀, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hnx.le), inv_mul_cancel₀ hnx.ne']
  have hu₀_mem : u₀ ∈ sphereNeighborhood Ω δ x₀ := ⟨hu₀_norm, hmem⟩
  have hrad_val : ε (x₀ + δ • u₀) = ε x₀ := by
    have heq : x₀ + δ • u₀ = (1 + δ * ‖x₀‖⁻¹) • x₀ := by
      simp only [u₀, smul_smul, add_smul, one_smul]
    rw [heq]
    exact hrad (1 + δ * ‖x₀‖⁻¹) (by positivity)
  have hmid_diff : Γ (x₀ + δ • u₀) ⟨1, by omega⟩ - Γ x₀ ⟨1, by omega⟩ =
      (ε x₀ * δ) • u₀ := by
    change discreteTrajectory 0 (1 / 8 : ℝ) 3
        (displacementTrajectory (standingWaveTraj (8 * Real.pi) (ε (x₀ + δ • u₀))
          (x₀ + δ • u₀)) 0) ⟨1, by omega⟩ -
      discreteTrajectory 0 (1 / 8 : ℝ) 3
        (displacementTrajectory (standingWaveTraj (8 * Real.pi) (ε x₀) x₀) 0)
          ⟨1, by omega⟩ = (ε x₀ * δ) • u₀
    rw [standingWave_threePoint_midpoint, standingWave_threePoint_midpoint, hrad_val, smul_add,
      add_sub_cancel_left, smul_smul]
  have hdist_ge : |ε x₀| * δ / Real.sqrt 3 ≤ normalizedDiscreteL2Dist (Γ (x₀ + δ • u₀)) (Γ x₀) := by
    rw [normalizedDiscreteL2Dist_def]
    have hterm1 : (|ε x₀| * δ) ^ 2 ≤ ‖Γ (x₀ + δ • u₀) ⟨1, by omega⟩ - Γ x₀ ⟨1, by omega⟩‖ ^ 2 := by
      rw [hmid_diff, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hδ, hu₀_norm, mul_one]
    have hsum_ge : (|ε x₀| * δ) ^ 2 ≤
        ∑ j : Fin 3, ‖Γ (x₀ + δ • u₀) j - Γ x₀ j‖ ^ 2 := by
      have hsingle := Finset.single_le_sum (f := fun j : Fin 3 ↦ ‖Γ (x₀ + δ • u₀) j - Γ x₀ j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ ⟨1, by omega⟩)
      exact hterm1.trans hsingle
    have hsqrt_le : Real.sqrt ((1 / (3 : ℝ)) * (|ε x₀| * δ) ^ 2) ≤
        Real.sqrt ((1 / (3 : ℝ)) * ∑ j : Fin 3, ‖Γ (x₀ + δ • u₀) j - Γ x₀ j‖ ^ 2) := by
      refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hsum_ge (by positivity))
    have hsimp : Real.sqrt ((1 / (3 : ℝ)) * (|ε x₀| * δ) ^ 2) = |ε x₀| * δ / Real.sqrt 3 := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_div (by positivity), Real.sqrt_one,
        Real.sqrt_sq (by positivity)]
      ring
    calc |ε x₀| * δ / Real.sqrt 3
      _ = Real.sqrt ((1 / (3 : ℝ)) * (|ε x₀| * δ) ^ 2) := hsimp.symm
      _ ≤ Real.sqrt ((1 / (3 : ℝ)) * ∑ j : Fin 3, ‖Γ (x₀ + δ • u₀) j - Γ x₀ j‖ ^ 2) := hsqrt_le
  rcases hε_bdd with ⟨M, hM⟩
  have hbdd : BddAbove ((fun u ↦ normalizedDiscreteL2Dist (Γ (x₀ + δ • u)) (Γ x₀)) ''
      sphereNeighborhood Ω δ x₀) := by
    let B : ℝ := M * (‖x₀‖ + δ) + (‖Γ x₀ 0‖ + ‖Γ x₀ 1‖ + ‖Γ x₀ 2‖)
    have hM0 : 0 ≤ M := le_trans (abs_nonneg (ε (x₀ + δ • u₀))) (hM _ hmem)
    have hB0 : 0 ≤ B := by dsimp [B]; positivity
    refine ⟨Real.sqrt ((1 / (3 : ℝ)) * (3 * B ^ 2)), ?_⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [normalizedDiscreteL2Dist_def]
    refine Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have hterm : ∀ j : Fin 3, ‖Γ (x₀ + δ • u) j - Γ x₀ j‖ ^ 2 ≤ B ^ 2 := by
      intro j
      have hGj_norm : ‖Γ (x₀ + δ • u) j‖ ≤ M * (‖x₀‖ + δ) := by
        simp only [Γ, discreteTrajectory_def, displacementTrajectory_apply, standingWaveTraj,
          mul_zero, Real.sin_zero, add_zero, one_smul]
        rw [add_smul, one_smul, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul]
        have hsin1 : |Real.sin (8 * Real.pi * (0 + (j : ℝ) * (1 / 8) / ((3 : ℝ) - 1)))| ≤ 1 :=
          Real.abs_sin_le_one _
        have hεu : |ε (x₀ + δ • u)| ≤ M := hM _ hu.2
        have hy_le : ‖x₀ + δ • u‖ ≤ ‖x₀‖ + δ := by
          calc ‖x₀ + δ • u‖ ≤ ‖x₀‖ + ‖δ • u‖ := norm_add_le _ _
            _ = ‖x₀‖ + δ := by rw [norm_smul, Real.norm_of_nonneg hδ.le, hu.1, mul_one]
        calc |ε (x₀ + δ • u)| *
              |Real.sin (8 * Real.pi * (0 + (j : ℝ) * (1 / 8) / ((3 : ℝ) - 1)))| * ‖x₀ + δ • u‖
          _ ≤ M * 1 * (‖x₀‖ + δ) :=
              mul_le_mul (mul_le_mul hεu hsin1 (abs_nonneg _) hM0) hy_le (norm_nonneg _)
                (mul_nonneg hM0 zero_le_one)
          _ = M * (‖x₀‖ + δ) := by ring
      have hGx_le : ‖Γ x₀ j‖ ≤ ‖Γ x₀ 0‖ + ‖Γ x₀ 1‖ + ‖Γ x₀ 2‖ := by
        fin_cases j <;> simp <;> linarith [norm_nonneg (Γ x₀ 0), norm_nonneg (Γ x₀ 1),
          norm_nonneg (Γ x₀ 2)]
      have hdiff_le : ‖Γ (x₀ + δ • u) j - Γ x₀ j‖ ≤ B := by
        calc ‖Γ (x₀ + δ • u) j - Γ x₀ j‖
          _ ≤ ‖Γ (x₀ + δ • u) j‖ + ‖Γ x₀ j‖ := norm_sub_le _ _
          _ ≤ M * (‖x₀‖ + δ) + (‖Γ x₀ 0‖ + ‖Γ x₀ 1‖ + ‖Γ x₀ 2‖) := add_le_add hGj_norm hGx_le
      exact pow_le_pow_left₀ (norm_nonneg _) hdiff_le 2
    calc ∑ j : Fin 3, ‖Γ (x₀ + δ • u) j - Γ x₀ j‖ ^ 2
      _ ≤ ∑ _j : Fin 3, B ^ 2 := Finset.sum_le_sum fun j _ ↦ hterm j
      _ = 3 * B ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hle : |ε x₀| * δ / Real.sqrt 3 ≤ ltv normalizedDiscreteL2Dist Γ Ω δ x₀ :=
    hdist_ge.trans (le_csSup hbdd ⟨u₀, hu₀_mem, rfl⟩)
  refine ⟨hle, lt_of_lt_of_le ?_ hle⟩
  exact div_pos (mul_pos (abs_pos.mpr hε₀) hδ) (Real.sqrt_pos.mpr (by norm_num))

/-- Concrete non-vacuity and parameter instantiation for Standing Wave (`content.tex:365-385`)
with $\varepsilon_{\max} = 0.8$, $k = 7$, $\omega = 8\pi$, $\Omega = [-3, 3]^2$, and
$\delta = 6/299$: trajectories exist globally, $\sigma_0^1 \equiv 0$, yet the $3$-point LTV on
$[0, 1/8]$ is strictly positive at $\mathbf{x}_0 = (1, 0)$. -/
theorem standingWave_paper_params_threePoint :
    let ε : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ standingWaveEpsilon (4 / 5) 7 (Real.arctan (x 1 / x 0))
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
      rectangularDomain (fun _ : Fin 2 ↦ (-3 : ℝ)) (fun _ : Fin 2 ↦ (3 : ℝ))
    let Γ : EuclideanSpace ℝ (Fin 2) → Fin 3 → EuclideanSpace ℝ (Fin 2) := fun x ↦
      discreteTrajectory 0 (1 / 8 : ℝ) 3
        (displacementTrajectory (standingWaveTraj (8 * Real.pi) (ε x) x) 0)
    (∀ x, IsTrajectory (standingWaveVelocity (8 * Real.pi) (ε x)) univ 0 1 x
      (standingWaveTraj (8 * Real.pi) (ε x) x)) ∧
    (∀ x, ftle (fun y ↦ standingWaveTraj (8 * Real.pi) (ε y) y 1) 1 x = 0) ∧
    0 < ltv normalizedDiscreteL2Dist Γ Ω (6 / 299) (vec2 1 0) := by
  intro ε Ω Γ
  have hε_lt : ∀ x, |ε x| < 1 := by
    intro x
    have hcos : |Real.cos ((7 : ℝ) * Real.arctan (x 1 / x 0))| ≤ 1 := Real.abs_cos_le_one _
    have h45 : |ε x| ≤ 4 / 5 := by
      simp only [ε, standingWaveEpsilon, abs_mul]
      calc |(4 / 5 : ℝ)| * |Real.cos ((7 : ℝ) * Real.arctan (x 1 / x 0))|
        _ ≤ (4 / 5) * 1 := by
            rw [abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5)]
            exact mul_le_mul_of_nonneg_left hcos (by norm_num)
        _ = 4 / 5 := mul_one _
    linarith
  refine ⟨fun x ↦ isTrajectory_standingWaveTraj (hε_lt x) x,
    fun x ↦ standingWave_ftle_eq_zero ε x, ?_⟩
  have hε_bdd : ∃ M : ℝ, ∀ y ∈ Ω, |ε y| ≤ M := ⟨1, fun y _ ↦ (hε_lt y).le⟩
  have hx0 : vec2 1 0 ≠ 0 := by
    intro h
    have h0 := congrFun (congrArg WithLp.ofLp h) 0
    simp at h0
  have hε0 : ε (vec2 1 0) ≠ 0 := by
    simp [ε, standingWaveEpsilon]
  have hrad : ∀ c : ℝ, 0 < c → ε (c • vec2 1 0) = ε (vec2 1 0) := by
    intro c _
    simp [ε, standingWaveEpsilon]
  have hmem : vec2 1 0 + (6 / 299 : ℝ) • (‖vec2 1 0‖⁻¹ • vec2 1 0) ∈ Ω := by
    have hnorm : ‖vec2 1 0‖ = 1 := by
      have hsq : ‖vec2 1 0‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [Fin.sum_univ_two]
      have hnn : 0 ≤ ‖vec2 1 0‖ := norm_nonneg _
      nlinarith
    rw [mem_rectangularDomain_iff]
    intro j
    fin_cases j <;> simp [hnorm]
    norm_num
  exact (standingWave_threePoint_ltv_pos hε_bdd hx0 hε0 hrad (by norm_num) hmem).2

end StandingWave

/-! ### 3. Double Gyre Flow (`SubSec:DoubleGyre`, `content.tex:388-442`) -/

section DoubleGyre

/-- Time-dependent coefficient `a(t) = 0.1 * sin(π t / 5)` (`content.tex:426`). -/
noncomputable def doubleGyreA (t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sin (Real.pi * t / 5)

/-- Time-dependent coefficient `b(t) = 1 - 2 a(t)` (`content.tex:426`). -/
noncomputable def doubleGyreB (t : ℝ) : ℝ :=
  1 - 2 * doubleGyreA t

/-- Double Gyre streamfunction `ψ(x, y, t) = A sin(π (a(t) x^2 + b(t) x)) sin(π y)`
with `A = 0.1` (`content.tex:421-426`). -/
noncomputable def doubleGyreStream (x y t : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sin (Real.pi * (doubleGyreA t * x ^ 2 + doubleGyreB t * x)) *
    Real.sin (Real.pi * y)

/-- Double Gyre velocity field on `[0, 2] × [0, 1]` (`content.tex:421-425`). -/
noncomputable def doubleGyreVelocity (x : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  let θ := Real.pi * (doubleGyreA t * x 0 ^ 2 + doubleGyreB t * x 0)
  vec2
    (-Real.pi * (1 / 10 : ℝ) * Real.sin θ * Real.cos (Real.pi * x 1))
    (Real.pi * (1 / 10 : ℝ) * (2 * doubleGyreA t * x 0 + doubleGyreB t) *
      Real.cos θ * Real.sin (Real.pi * x 1))

/-- `doubleGyreVelocity` is the Hamiltonian vector field `(-∂ᵧ ψ, ∂ₓ ψ)` generated by
`doubleGyreStream`. -/
theorem doubleGyreVelocity_eq_stream_deriv (x₀ y₀ t : ℝ) :
    HasDerivAt (fun y ↦ -doubleGyreStream x₀ y t)
      (doubleGyreVelocity (vec2 x₀ y₀) t 0) y₀ ∧
    HasDerivAt (fun x ↦ doubleGyreStream x y₀ t)
      (doubleGyreVelocity (vec2 x₀ y₀) t 1) x₀ := by
  let θ₀ := Real.pi * (doubleGyreA t * x₀ ^ 2 + doubleGyreB t * x₀)
  refine ⟨?_, ?_⟩
  · have harg : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul Real.pi
    have hsin : HasDerivAt (fun y ↦ Real.sin (Real.pi * y))
        (Real.cos (Real.pi * y₀) * Real.pi) y₀ := harg.sin
    have hprod := (hsin.const_mul ((1 / 10 : ℝ) * Real.sin θ₀)).neg
    convert hprod using 1
    · ext y; simp only [doubleGyreStream, θ₀, Pi.neg_apply]
    · simp only [doubleGyreVelocity, vec2_zero, vec2_one, θ₀]; ring
  · have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x₀) x₀ := by
      convert (hasDerivAt_id x₀).mul (hasDerivAt_id x₀) using 1
      · ext x; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    have hquad : HasDerivAt (fun x ↦ doubleGyreA t * x ^ 2 + doubleGyreB t * x)
        (doubleGyreA t * (2 * x₀) + doubleGyreB t * 1) x₀ :=
      (hx2.const_mul (doubleGyreA t)).add ((hasDerivAt_id x₀).const_mul (doubleGyreB t))
    have hpoly : HasDerivAt (fun x ↦ Real.pi * (doubleGyreA t * x ^ 2 + doubleGyreB t * x))
        (Real.pi * (2 * doubleGyreA t * x₀ + doubleGyreB t)) x₀ := by
      convert hquad.const_mul Real.pi using 1; ring
    have hsin := hpoly.sin
    convert ((hsin.const_mul (1 / 10 : ℝ)).mul_const (Real.sin (Real.pi * y₀))) using 1
    · ext x; simp only [doubleGyreStream]
    · simp only [doubleGyreVelocity, vec2_zero, vec2_one]; ring

/-- The Double Gyre velocity field is divergence-free (`∂ₓ v₁ + ∂ᵧ v₂ = 0`) everywhere. -/
theorem doubleGyreVelocity_div_free (x₀ y₀ t : ℝ) :
    ∃ dv₁ dv₂ : ℝ,
      HasDerivAt (fun x ↦ doubleGyreVelocity (vec2 x y₀) t 0) dv₁ x₀ ∧
      HasDerivAt (fun y ↦ doubleGyreVelocity (vec2 x₀ y) t 1) dv₂ y₀ ∧
      dv₁ + dv₂ = 0 := by
  let θ₀ := Real.pi * (doubleGyreA t * x₀ ^ 2 + doubleGyreB t * x₀)
  let dv₁ : ℝ := -Real.pi * (1 / 10 : ℝ) *
    (Real.cos θ₀ * (Real.pi * (2 * doubleGyreA t * x₀ + doubleGyreB t))) * Real.cos (Real.pi * y₀)
  let dv₂ : ℝ := Real.pi * (1 / 10 : ℝ) * (2 * doubleGyreA t * x₀ + doubleGyreB t) *
    Real.cos θ₀ * (Real.cos (Real.pi * y₀) * Real.pi)
  refine ⟨dv₁, dv₂, ?_, ?_, by dsimp only [dv₁, dv₂]; ring⟩
  · have hx2 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * x₀) x₀ := by
      convert (hasDerivAt_id x₀).mul (hasDerivAt_id x₀) using 1
      · ext x; simp only [Pi.mul_apply, id_eq]; ring
      · simp only [id_eq]; ring
    have hquad : HasDerivAt (fun x ↦ doubleGyreA t * x ^ 2 + doubleGyreB t * x)
        (doubleGyreA t * (2 * x₀) + doubleGyreB t * 1) x₀ :=
      (hx2.const_mul (doubleGyreA t)).add ((hasDerivAt_id x₀).const_mul (doubleGyreB t))
    have hpoly : HasDerivAt (fun x ↦ Real.pi * (doubleGyreA t * x ^ 2 + doubleGyreB t * x))
        (Real.pi * (2 * doubleGyreA t * x₀ + doubleGyreB t)) x₀ := by
      convert hquad.const_mul Real.pi using 1
      ring
    have hsin : HasDerivAt
        (fun x ↦ Real.sin (Real.pi * (doubleGyreA t * x ^ 2 + doubleGyreB t * x)))
        (Real.cos θ₀ * (Real.pi * (2 * doubleGyreA t * x₀ + doubleGyreB t))) x₀ :=
      hpoly.sin
    convert ((hsin.const_mul (-Real.pi * (1 / 10 : ℝ))).mul_const
      (Real.cos (Real.pi * y₀))) using 1
    ext x
    simp only [doubleGyreVelocity, vec2_zero, vec2_one]
  · have harg : HasDerivAt (fun y : ℝ ↦ Real.pi * y) Real.pi y₀ := by
      simpa using (hasDerivAt_id y₀).const_mul Real.pi
    have hsin : HasDerivAt (fun y ↦ Real.sin (Real.pi * y))
        (Real.cos (Real.pi * y₀) * Real.pi) y₀ :=
      harg.sin
    convert hsin.const_mul
      (Real.pi * (1 / 10 : ℝ) * (2 * doubleGyreA t * x₀ + doubleGyreB t) * Real.cos θ₀) using 1
    ext y
    simp only [doubleGyreVelocity, vec2_zero, vec2_one, θ₀]

/-- Boundary invariance on `[0, 2] × [0, 1]`: horizontal velocity vanishes on `x = 0` and `x = 2`,
and vertical velocity vanishes on `y = 0` and `y = 1`. -/
theorem doubleGyreVelocity_boundary_invariant (x y t : ℝ) :
    doubleGyreVelocity (vec2 0 y) t 0 = 0 ∧
    doubleGyreVelocity (vec2 2 y) t 0 = 0 ∧
    doubleGyreVelocity (vec2 x 0) t 1 = 0 ∧
    doubleGyreVelocity (vec2 x 1) t 1 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [doubleGyreVelocity]
  · simp only [doubleGyreVelocity, vec2_zero, doubleGyreB]
    have harg : Real.pi * (doubleGyreA t * 2 ^ 2 + (1 - 2 * doubleGyreA t) * 2) =
        2 * Real.pi := by ring
    rw [harg, Real.sin_two_pi]
    ring
  · simp [doubleGyreVelocity]
  · simp [doubleGyreVelocity, Real.sin_pi]

end DoubleGyre

/-! ### 4. Field with Artificial FTLE Ridge (`SubSec:ArtificialRidge`, `content.tex:512-533`) -/

section ArtificialRidge

/-- Quadratic velocity field `v(x, y) = (x - y^2, -y + x^2)` from `content.tex:526-529`. -/
noncomputable def artificialRidgeVelocity (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  vec2 (x 0 - x 1 ^ 2) (-x 1 + x 0 ^ 2)

/-- `artificialRidgeVelocity` is divergence-free (`∂ₓ(x - y^2) + ∂ᵧ(-y + x^2) = 1 - 1 = 0`). -/
theorem artificialRidgeVelocity_div_free (x y : ℝ) :
    HasDerivAt (fun s ↦ artificialRidgeVelocity (vec2 s y) 0) 1 x ∧
    HasDerivAt (fun s ↦ artificialRidgeVelocity (vec2 x s) 1) (-1) y := by
  refine ⟨?_, ?_⟩
  · simpa [artificialRidgeVelocity] using (hasDerivAt_id x).sub_const (y ^ 2)
  · simpa [artificialRidgeVelocity] using (hasDerivAt_id y).neg.add_const (x ^ 2)

/-- **Finite-time domain exit (`content.tex:530-532`)**: on `Ω = [-6, 6]^2` over `[0, 5]`, any
trajectory starting at `(6, 0) ∈ [-6, 6]^2` has strictly positive outward horizontal velocity `6`
and therefore exits `[-6, 6]^2` immediately (`∃ t ∈ Icc 0 5, x t ∉ [-6, 6]^2`). -/
theorem artificialRidge_no_global_trajectory_at_boundary :
    let Ω := rectangularDomain (fun _ : Fin 2 ↦ (-6 : ℝ)) (fun _ : Fin 2 ↦ (6 : ℝ))
    vec2 6 0 ∈ Ω ∧ ∀ x : ℝ → EuclideanSpace ℝ (Fin 2),
      ¬ IsTrajectory (fun z _ ↦ artificialRidgeVelocity z) Ω 0 5 (vec2 6 0) x := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · intro i; fin_cases i; all_goals simp [vec2]
  · have hd0 : HasDerivAt x (artificialRidgeVelocity (x 0)) 0 :=
      hx.hasDerivAt ⟨le_rfl, by norm_num⟩
    have hx0 : x 0 = vec2 6 0 := hx.init
    have hcoord : HasDerivAt (fun t ↦ x t 0) 6 0 := by
      have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp_hasDerivAt 0 hd0
      convert hcomp using 1
      · rfl
      · rw [hx0]; simp [artificialRidgeVelocity]
    have hlim : Filter.Tendsto (fun t ↦ (x t 0 - 6) / t) (nhdsWithin 0 (Ioi 0)) (nhds 6) := by
      have hsl := hcoord.tendsto_slope_zero.mono_left
        (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ne_of_gt (mem_Ioi.mp ht))
      have hev : (fun t ↦ t⁻¹ • ((x (0 + t)).ofLp 0 - (x 0).ofLp 0)) =ᶠ[nhdsWithin 0 (Ioi 0)]
          (fun t ↦ (x t 0 - 6) / t) := by
        filter_upwards with t
        rw [zero_add, hx0, vec2_zero, smul_eq_mul, inv_mul_eq_div]
      exact hsl.congr' hev
    have hev_pos : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 < (x t 0 - 6) / t :=
      hlim.eventually (Ioi_mem_nhds (by norm_num))
    have hev_lt : ∀ᶠ t in nhdsWithin (0 : ℝ) (Ioi 0), t < 5 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 5))
    obtain ⟨t, ht_pos, ht_lt, ht0⟩ := (hev_pos.and (hev_lt.and self_mem_nhdsWithin)).exists
    have hxt_gt : 6 < x t 0 := by
      have hmul : 0 < t * ((x t 0 - 6) / t) := mul_pos ht0 ht_pos
      rw [mul_div_cancel₀ _ ht0.ne'] at hmul
      linarith
    have hmemΩ : x t ∈ rectangularDomain (fun _ : Fin 2 ↦ (-6 : ℝ)) (fun _ : Fin 2 ↦ (6 : ℝ)) :=
      hx.mem_domain ⟨ht0.le, by linarith⟩
    linarith [(hmemΩ 0).2]

end ArtificialRidge

end Papers.arxiv_2401_09222

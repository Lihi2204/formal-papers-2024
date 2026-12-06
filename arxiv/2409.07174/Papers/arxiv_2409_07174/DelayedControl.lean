module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sachin Bhalekar, Janardhan Chevala,
   Prashant M. Gade, "Dynamical Analysis Of Fractional Order Generalized Logistic Map",
   arXiv:2409.07174, https://arxiv.org/abs/2409.07174v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.DiscreteFractional.DelayedBoundary
public import PaperLib.Analysis.DiscreteFractional.DelayedStability
public import Papers.arxiv_2409_07174.MapAndEquilibria

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Delayed Feedback Chaos Control for the Fractional Generalized Logistic Map

Formalizes the unit-delay feedback chaos-control system, stability-region boundary
characterizations, parameter-independent stability of the origin, and the two concrete
chaos-control parameter regimes under standard Lean axioms, corresponding to Section 5 of
S. Bhalekar, J. Chevala, and P. M. Gade, *Dynamical Analysis Of Fractional Order Generalized
Logistic Map* (`arXiv:2409.07174v1`, `GLM-Arxiv.tex`,
lines 306–341).

## Main declarations

- `Papers.arxiv_2409_07174.glmDelayedOrbit`, `Papers.arxiv_2409_07174.glmDelayedSol`:
  unit-delay feedback fractional GLM trajectories and solution predicate.
- `Papers.arxiv_2409_07174.isDelayedAsymptoticallyStable_glmEq1`: asymptotic stabilization of
  $x_1^* = 0$ for every $r \in \mathbb{R}$ whenever
  $(b, \mu) \in \mathrm{delayedStabilityRegion}(\alpha)$.
- `Papers.arxiv_2409_07174.isDelayedAsymptoticallyStable_glmEq1_regime1`,
  `Papers.arxiv_2409_07174.isDelayedAsymptoticallyStable_glmEq1_regime2`: verified stabilization
  and gain-interval enclosures for $(\alpha, \mu, r, b) = (1/5, -77/20, 7/2, 33/10)$ and
  $(4/5, -3, 2, 7/5)$.

## Source correspondence

- `GLM-Arxiv.tex:308–316`: controlled unit-delay orbits `glmDelayedOrbit` and solutions
  `glmDelayedSol`, Gamma-kernel equivalence `glmDelayedSol_iff_gamma`, reduction at zero feedback
  gain `glmDelayedSol_zero_right`, equilibrium invariance `glmDelayedOrbit_at_zero`, main
  chaos-control stability theorem `isDelayedAsymptoticallyStable_glmEq1`, and explicit boundary
  characterizations of `DiscreteFractional.delayedStabilityRegion` in terms of $a = 1$,
  $a = 1 - 2^\alpha (1 + b)$, and $(B_\alpha(t), A_\alpha(t))$.
- `GLM-Arxiv.tex:328`: concrete chaos-control Regime 1 ($\alpha = 0.2$, $\mu = -3.85$, $r = 3.5$,
  $b = 3.3$), uncontrolled instability `glm_control_regime1_uncontrolled_instability`, lower
  threshold enclosure $(3.22, 3.23)$ (`glm_control_regime1_lower_threshold_bounds`), upper
  threshold existence, uniqueness, and enclosure $(5.03, 5.04)$
  (`glm_control_regime1_existsUnique_boundary`, `glm_control_regime1_upper_threshold_bounds`),
  and delayed asymptotic stability `isDelayedAsymptoticallyStable_glmEq1_regime1`.
- `GLM-Arxiv.tex:340`: concrete chaos-control Regime 2 ($\alpha = 0.8$, $\mu = -3$, $r = 2$,
  $b = 1.4$), uncontrolled instability `glm_control_regime2_uncontrolled_instability`, lower
  threshold enclosure $(1.29, 1.30)$ (`glm_control_regime2_lower_threshold_bounds`), upper
  threshold existence, uniqueness, and enclosure $(1.48, 1.49)$
  (`glm_control_regime2_existsUnique_boundary`, `glm_control_regime2_upper_threshold_bounds`),
  and delayed asymptotic stability `isDelayedAsymptoticallyStable_glmEq1_regime2`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_07174

open DiscreteFractional Dynamics Filter
open scoped Topology

/-! ### Controlled Fractional GLM with Unit Delayed Feedback -/

section ControlledSystem

/-- Unique trajectory $x : \mathbb{N} \to \mathbb{R}$ of the fractional generalized logistic map
with unit-delay linear feedback ($\tau = 1$) and control gain $b \in \mathbb{R}$ starting at
$x_0$. -/
@[expose] noncomputable def glmDelayedOrbit (α μ r b x₀ : ℝ) : ℕ → ℝ :=
  delayedVolterraOrbit α b (glmMap μ r) x₀

/-- Definitional characterization of `glmDelayedOrbit`. -/
theorem glmDelayedOrbit_def (α μ r b x₀ : ℝ) :
    glmDelayedOrbit α μ r b x₀ = delayedVolterraOrbit α b (glmMap μ r) x₀ :=
  rfl

/-- Pointwise evaluation of `glmDelayedOrbit`. -/
@[simp, grind =]
theorem glmDelayedOrbit_apply (α μ r b x₀ : ℝ) (t : ℕ) :
    glmDelayedOrbit α μ r b x₀ t = delayedVolterraOrbit α b (glmMap μ r) x₀ t :=
  rfl

/-- Initial value of `glmDelayedOrbit` at $t = 0$. -/
theorem glmDelayedOrbit_zero (α μ r b x₀ : ℝ) : glmDelayedOrbit α μ r b x₀ 0 = x₀ := by
  simp

/-- Successor recurrence of `glmDelayedOrbit`. -/
theorem glmDelayedOrbit_succ (α μ r b x₀ : ℝ) (t : ℕ) :
    glmDelayedOrbit α μ r b x₀ (t + 1) =
      x₀ + b * glmDelayedOrbit α μ r b x₀ t +
        ∑ j ∈ Finset.range (t + 1), fracKernel α (t - j) *
          (glmMap μ r (glmDelayedOrbit α μ r b x₀ j) - glmDelayedOrbit α μ r b x₀ j) := by
  simpa only [glmDelayedOrbit_apply] using delayedVolterraOrbit_succ α b (glmMap μ r) x₀ t

/-- At zero feedback gain $b = 0$, `glmDelayedOrbit` reduces to the uncontrolled fractional Volterra
orbit `volterraMapOrbit α (glmMap μ r) x₀`. -/
theorem glmDelayedOrbit_zero_right (α μ r x₀ : ℝ) :
    glmDelayedOrbit α μ r 0 x₀ = volterraMapOrbit α (glmMap μ r) x₀ := by
  rw [glmDelayedOrbit_def, delayedVolterraOrbit_zero_right]

/-- Invariance of the origin $x_1^* = 0$ under `glmDelayedOrbit` for all parameters
$\alpha, \mu, r, b$. -/
theorem glmDelayedOrbit_at_zero (α μ r b : ℝ) (t : ℕ) : glmDelayedOrbit α μ r b 0 t = 0 := by
  rw [glmDelayedOrbit_apply, delayedVolterraOrbit_zero_of_map_zero (glmMap_at_zero μ r)]

/-- Invariance of `glmEq1` under `glmDelayedOrbit` for all parameters $\alpha, \mu, r, b$. -/
theorem glmDelayedOrbit_glmEq1 (α μ r b : ℝ) (t : ℕ) :
    glmDelayedOrbit α μ r b glmEq1 t = glmEq1 := by
  rw [glmEq1_eq_zero, glmDelayedOrbit_at_zero]

/-- Predicate stating that $x : \mathbb{N} \to \mathbb{R}$ solves the unit-delay feedback
controlled fractional generalized logistic map of order $\alpha$ and gain $b$. -/
@[expose] def glmDelayedSol (α μ r b : ℝ) (x : ℕ → ℝ) : Prop :=
  delayedVolterraSol α b (glmMap μ r) x

/-- Definitional unfolding of `glmDelayedSol`. -/
theorem glmDelayedSol_def (α μ r b : ℝ) (x : ℕ → ℝ) :
    glmDelayedSol α μ r b x = delayedVolterraSol α b (glmMap μ r) x :=
  rfl

/-- Uniqueness equivalence: $x$ satisfies `glmDelayedSol α μ r b x` if and only if
$x = \mathrm{glmDelayedOrbit}(\alpha, \mu, r, b, x(0))$. -/
@[simp, grind =]
theorem glmDelayedSol_iff_eq_glmDelayedOrbit {α μ r b : ℝ} {x : ℕ → ℝ} :
    glmDelayedSol α μ r b x ↔ x = glmDelayedOrbit α μ r b (x 0) :=
  delayedVolterraSol_iff_eq_delayedVolterraOrbit

/-- Every `glmDelayedOrbit` satisfies `glmDelayedSol`. -/
theorem glmDelayedSol_glmDelayedOrbit (α μ r b x₀ : ℝ) :
    glmDelayedSol α μ r b (glmDelayedOrbit α μ r b x₀) :=
  glmDelayedSol_iff_eq_glmDelayedOrbit.mpr (by rw [glmDelayedOrbit_zero])

/-- Kernel-summation characterization of `glmDelayedSol`. -/
theorem glmDelayedSol_iff_sum (α μ r b : ℝ) (x : ℕ → ℝ) :
    glmDelayedSol α μ r b x ↔
      ∀ t : ℕ, 1 ≤ t → x t = x 0 + b * x (t - 1) +
        ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (glmMap μ r (x (j - 1)) - x (j - 1)) := by
  rw [glmDelayedSol_def, delayedVolterraSol_def]

/-- Explicit Gamma-function summation form of `glmDelayedSol`:
$$x(t) = x(0) + b x(t - 1) + \frac{1}{\Gamma(\alpha)} \sum_{j=1}^t
  \frac{\Gamma(t - j + \alpha)}{\Gamma(t - j + 1)} (f(x(j - 1)) - x(j - 1))$$
for all $t \ge 1$. -/
theorem glmDelayedSol_iff_gamma (α μ r b : ℝ) (x : ℕ → ℝ) :
    glmDelayedSol α μ r b x ↔
      ∀ t : ℕ, 1 ≤ t → x t = x 0 + b * x (t - 1) +
        (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (glmMap μ r (x (j - 1)) - x (j - 1)) := by
  rw [glmDelayedSol_iff_sum]
  refine forall_congr' fun t ↦ imp_congr_right fun _ ↦ ?_
  have hsum :
      ∑ j ∈ Finset.Icc 1 t, fracKernel α (t - j) * (glmMap μ r (x (j - 1)) - x (j - 1)) =
        (Real.Gamma α)⁻¹ * ∑ j ∈ Finset.Icc 1 t,
          (Real.Gamma ((t - j : ℕ) + α) / Real.Gamma ((t - j : ℕ) + 1)) *
            (glmMap μ r (x (j - 1)) - x (j - 1)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fracKernel_def, add_comm α ((t - j : ℕ) : ℝ)]
    ring
  rw [hsum]

/-- At zero feedback gain $b = 0$, `glmDelayedSol` reduces to `volterraMapSol α (glmMap μ r)`. -/
theorem glmDelayedSol_zero_right (α μ r : ℝ) (x : ℕ → ℝ) :
    glmDelayedSol α μ r 0 x ↔ volterraMapSol α (glmMap μ r) x := by
  rw [glmDelayedSol_def, delayedVolterraSol_zero_right]

end ControlledSystem

/-! ### Chaos-Control Stability Theorem and Boundary Characterizations -/

section ControlAndBoundary

/-- At zero feedback gain $b = 0$, delayed asymptotic stability at an equilibrium $x_*$ coincides
with uncontrolled Volterra asymptotic stability. -/
theorem isDelayedAsymptoticallyStable_zero_right_iff {α : ℝ} {f : ℝ → ℝ} {xStar : ℝ}
    (heq : IsEquilibrium f xStar) :
    IsDelayedAsymptoticallyStable α 0 f xStar ↔ IsAsymptoticallyStable α f xStar := by
  rw [isDelayedAsymptoticallyStable_def, isDelayedStable_def, isAsymptoticallyStable_def,
    isStable_def]
  simp only [delayedVolterraOrbit_zero_right]
  exact ⟨fun ⟨⟨_, hs⟩, ha⟩ ↦ ⟨⟨heq, hs⟩, ha⟩,
    fun ⟨⟨_, hs⟩, ha⟩ ↦ ⟨⟨volterraMapOrbit_of_isEquilibrium heq, hs⟩, ha⟩⟩

/-- **Delayed chaos-control theorem for $x_1^* = 0$**: for $0 < \alpha \le 1$, any
$(b, \mu) \in \mathrm{delayedStabilityRegion}(\alpha)$, and every $r \in \mathbb{R}$, the origin
`glmEq1 = 0` is asymptotically stable for the unit-delay controlled generalized logistic map. In
particular, the controlled stability region of $x_1^*$ in the $(b, \mu)$-plane is independent of
$r$. -/
theorem isDelayedAsymptoticallyStable_glmEq1 {α μ b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, μ) ∈ delayedStabilityRegion α) (r : ℝ) :
    IsDelayedAsymptoticallyStable α b (glmMap μ r) glmEq1 := by
  rw [glmEq1_eq_zero]
  exact isDelayedAsymptoticallyStable_zero_of_mem_delayedStabilityRegion h0 h1 hmem
    (glmMap_at_zero μ r) (by simpa [glmEq1_eq_zero] using hasDerivAt_glmMap_glmEq1 μ r)

/-- Convergence of all sufficiently small controlled trajectories `glmDelayedOrbit α μ r b x₀` to
`glmEq1 = 0` when $0 < \alpha \le 1$ and $(b, \mu) \in \mathrm{delayedStabilityRegion}(\alpha)$. -/
theorem glmDelayedOrbit_tendsto_glmEq1 {α μ b : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, μ) ∈ delayedStabilityRegion α) (r : ℝ) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀ - glmEq1| < δ →
      Tendsto (glmDelayedOrbit α μ r b x₀) atTop (𝓝 glmEq1) := by
  have hstab := isDelayedAsymptoticallyStable_glmEq1 h0 h1 hmem r
  rw [isDelayedAsymptoticallyStable_def] at hstab
  exact hstab.2

/-- Explicit boundary characterization of `DiscreteFractional.delayedStabilityRegion α` for
$b < 1$: membership reduces to lying strictly between $a = 1 - 2^\alpha(1 + b)$ and $a = 1$. -/
theorem mem_delayedStabilityRegion_iff_of_lt_one {α b a : ℝ} (h0 : 0 < α) (hb : b < 1) :
    (b, a) ∈ delayedStabilityRegion α ↔ 1 - (2 : ℝ) ^ α * (1 + b) < a ∧ a < 1 := by
  rw [mem_delayedStabilityRegion_iff]
  refine ⟨fun ⟨hlo, hrest⟩ ↦ ⟨hlo, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ⟨hlo, Or.inl ⟨hb, hhi⟩⟩⟩
  rcases hrest with ⟨_, ha1⟩ | ⟨hα1, ⟨hb1, _⟩ | ⟨t, ht, hBt, _⟩⟩
  · exact ha1
  · linarith
  · linarith [one_lt_delayedBoundaryB h0 hα1 ht]

/-- Explicit boundary characterization along the vertical line $b = 1$ for $0 < \alpha < 1$:
$(1, a)$ lies in the stability region if and only if $1 - 2^{\alpha + 1} < a < 1$. -/
theorem one_left_mem_delayedStabilityRegion_iff {α a : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (1, a) ∈ delayedStabilityRegion α ↔ 1 - (2 : ℝ) ^ (α + 1) < a ∧ a < 1 := by
  rw [mem_delayedStabilityRegion_iff]
  dsimp only
  have hpow : (2 : ℝ) ^ α * (1 + 1) = (2 : ℝ) ^ (α + 1) := by
    rw [Real.rpow_add_one two_ne_zero α]; ring
  rw [hpow]
  refine ⟨fun ⟨hlo, hrest⟩ ↦ ⟨hlo, ?_⟩,
    fun ⟨hlo, hhi⟩ ↦ ⟨hlo, Or.inr ⟨h1, Or.inl ⟨rfl, hhi⟩⟩⟩⟩
  rcases hrest with ⟨h11, _⟩ | ⟨_, ⟨_, ha1⟩ | ⟨t, ht, _, _⟩⟩
  · exact absurd h11 (lt_irrefl 1)
  · exact ha1
  · linarith [one_lt_delayedBoundaryB h0 h1 ht]

/-- At integer order $\alpha = 1$, no point on $b = 1$ lies in `delayedStabilityRegion 1`. -/
theorem not_one_left_mem_delayedStabilityRegion_one (a : ℝ) :
    (1, a) ∉ delayedStabilityRegion 1 := by
  rw [mem_delayedStabilityRegion_one_iff]
  rintro ⟨_, hlt, _⟩
  exact lt_irrefl 1 hlt

/-- Explicit parametric boundary characterization for $1 < b$ when $0 < \alpha < 1$:
$(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$ if and only if $b < 2 / \alpha - 1$ and $a$
lies strictly between $1 - 2^\alpha(1 + b)$ and $A_\alpha(t)$ for the unique $t \in (0, \pi)$
with $B_\alpha(t) = b$. -/
theorem mem_delayedStabilityRegion_iff_of_one_lt {α b a : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (hb : 1 < b) :
    (b, a) ∈ delayedStabilityRegion α ↔
      b < 2 / α - 1 ∧ ∃ t ∈ Set.Ioo 0 Real.pi,
        delayedBoundaryB α t = b ∧ 1 - (2 : ℝ) ^ α * (1 + b) < a ∧ a < delayedBoundaryA α t := by
  rw [mem_delayedStabilityRegion_iff]
  dsimp only
  constructor
  · rintro ⟨hlo, ⟨hb1, _⟩ | ⟨_, ⟨hb1, _⟩ | ⟨t, ht, hBt, haA⟩⟩⟩
    · linarith
    · linarith
    · have hB_mem : b ∈ Set.Ioo 1 (2 / α - 1) := by
        rw [← hBt]; exact (bijOn_delayedBoundaryB h0 h1).mapsTo ht
      exact ⟨hB_mem.2, t, ht, hBt, hlo, haA⟩
  · rintro ⟨_, t, ht, hBt, hlo, haA⟩
    exact ⟨hlo, Or.inr ⟨h1, Or.inr ⟨t, ht, hBt, haA⟩⟩⟩

/-- Vertical-slice boundary characterization along $b = B_\alpha(t)$ for $0 < \alpha < 1$ and
$t \in (0, \pi)$: $(B_\alpha(t), a)$ is stable if and only if
$1 - 2^\alpha(1 + B_\alpha(t)) < a < A_\alpha(t)$. -/
theorem mem_delayedStabilityRegion_of_delayedBoundaryB {α a t : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (ht : t ∈ Set.Ioo 0 Real.pi) :
    (delayedBoundaryB α t, a) ∈ delayedStabilityRegion α ↔
      1 - (2 : ℝ) ^ α * (1 + delayedBoundaryB α t) < a ∧ a < delayedBoundaryA α t := by
  have hb1 : 1 < delayedBoundaryB α t := one_lt_delayedBoundaryB h0 h1 ht
  rw [mem_delayedStabilityRegion_iff_of_one_lt h0 h1 hb1]
  have hmem := (bijOn_delayedBoundaryB h0 h1).mapsTo ht
  constructor
  · rintro ⟨_, t', ht', hBt', hlo, haA⟩
    have hteq : t' = t := (strictMonoOn_delayedBoundaryB h0 h1).injOn ht' ht hBt'
    subst hteq
    exact ⟨hlo, haA⟩
  · rintro ⟨hlo, haA⟩
    exact ⟨hmem.2, t, ht, rfl, hlo, haA⟩

/-- Necessary bounding inequalities for every $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$
when $0 < \alpha \le 1$: $-1 < b < 2 / \alpha - 1$ and $1 - 2^\alpha(1 + b) < a < 1$. -/
theorem delayedStabilityRegion_bounds {α b a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (hmem : (b, a) ∈ delayedStabilityRegion α) :
    -1 < b ∧ b < 2 / α - 1 ∧ 1 - (2 : ℝ) ^ α * (1 + b) < a ∧ a < 1 := by
  have ha_lt_one : a < 1 := by
    rw [mem_delayedStabilityRegion_iff] at hmem
    rcases hmem.2 with ⟨_, ha1⟩ | ⟨hα1, ⟨_, ha1⟩ | ⟨t, ht, _, haA⟩⟩
    · exact ha1
    · exact ha1
    · exact haA.trans (delayedBoundaryA_lt_one h0 h1 ht)
  have hlo : 1 - (2 : ℝ) ^ α * (1 + b) < a := (mem_delayedStabilityRegion_iff.mp hmem).1
  have hb_gt : -1 < b := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
    have hmul : 0 < (2 : ℝ) ^ α * (1 + b) := by linarith
    linarith [pos_of_mul_pos_right hmul h2pos.le]
  have hb_lt : b < 2 / α - 1 := by
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · have hgt1 : 1 < 2 / α - 1 := by rw [lt_sub_iff_add_lt, lt_div_iff₀ h0]; linarith
      rw [mem_delayedStabilityRegion_iff] at hmem
      rcases hmem.2 with ⟨hb1, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨t, ht, rfl, _⟩⟩
      · exact hb1.trans hgt1
      · exact hgt1
      · exact ((bijOn_delayedBoundaryB h0 hlt).mapsTo ht).2
    · norm_num; exact (mem_delayedStabilityRegion_one_iff.mp hmem).2.1
  exact ⟨hb_gt, hb_lt, hlo, ha_lt_one⟩

private lemma continuousOn_delayedBoundaryA_local {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    ContinuousOn (delayedBoundaryA α) (Set.Ioo 0 Real.pi) := by
  have hc0 : Continuous fun t : ℝ ↦ Real.sin (t / 2) := by fun_prop
  have hc1 : Continuous fun t : ℝ ↦ Real.sin (α * (Real.pi - t) / 2) := by fun_prop
  refine ContinuousOn.congr ?_ fun t ht ↦ delayedBoundaryA_eq_one_sub h0 h1 ht
  refine continuousOn_const.sub ((continuousOn_const.mul ?_).mul
    (Real.continuous_sin.continuousOn.div hc1.continuousOn fun t ht ↦ ?_))
  · intro t ht
    have hs : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    exact ((Real.continuousAt_rpow_const _ α (Or.inl hs.ne')).comp_of_eq
      hc0.continuousAt rfl).continuousWithinAt
  · rw [show α * (Real.pi - t) / 2 = α * Real.pi / 2 - t * α / 2 by ring]
    exact (sin_delayedAngle_pos h0 h1 ht).ne'

/-- For $0 < \alpha \le 1$, the image of $(0, \pi)$ under `DiscreteFractional.delayedBoundaryA α`
is $(1 - 2^{\alpha + 1} / \alpha, 1)$. -/
theorem image_delayedBoundaryA_Ioo {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    delayedBoundaryA α '' Set.Ioo 0 Real.pi = Set.Ioo (1 - (2 : ℝ) ^ (α + 1) / α) 1 := by
  have hanti := strictAntiOn_delayedBoundaryA h0 h1
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    refine ⟨?_, delayedBoundaryA_lt_one h0 h1 ht⟩
    set t' : ℝ := (t + Real.pi) / 2
    have ht' : t' ∈ Set.Ioo 0 Real.pi :=
      ⟨by dsimp [t']; linarith [ht.1, Real.pi_pos], by dsimp [t']; linarith [ht.2]⟩
    have hmem : Set.Ioo t' Real.pi ∈ 𝓝[<] Real.pi := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT ht'.2]
      exact self_mem_nhdsWithin
    have hle' : 1 - (2 : ℝ) ^ (α + 1) / α ≤ delayedBoundaryA α t' :=
      le_of_tendsto (tendsto_delayedBoundaryA_nhdsWithin_pi h0 h1)
        (Filter.Eventually.mono hmem fun u hu ↦ (hanti ht' ⟨ht'.1.trans hu.1, hu.2⟩ hu.1).le)
    exact lt_of_le_of_lt hle' (hanti ht ht' (by dsimp [t']; linarith [ht.2]))
  · intro a ha
    have hl₁ : (𝓝[>] (0 : ℝ)) ≤ 𝓟 (Set.Ioo 0 Real.pi) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT Real.pi_pos]
      exact inf_le_right
    have hl₂ : (𝓝[<] Real.pi) ≤ 𝓟 (Set.Ioo 0 Real.pi) := by
      rw [← nhdsWithin_Ioo_eq_nhdsLT Real.pi_pos]
      exact inf_le_right
    have hneg_img := isPreconnected_Ioo.intermediate_value_Ioo hl₁ hl₂
      (continuousOn_delayedBoundaryA_local h0 h1).neg
      (tendsto_delayedBoundaryA_nhdsWithin_zero h0 h1).neg
      (tendsto_delayedBoundaryA_nhdsWithin_pi h0 h1).neg
    have hmem_neg : -a ∈ (-delayedBoundaryA α) '' Set.Ioo 0 Real.pi :=
      hneg_img ⟨by linarith [ha.2], by linarith [ha.1]⟩
    obtain ⟨t, ht, ht_eq⟩ := hmem_neg
    exact ⟨t, ht, by change -delayedBoundaryA α t = -a at ht_eq; linarith⟩

/-- For $0 < \alpha \le 1$, `DiscreteFractional.delayedBoundaryA α` restricts to a bijection from
$(0, \pi)$ onto $(1 - 2^{\alpha + 1} / \alpha, 1)$. -/
theorem bijOn_delayedBoundaryA {α : ℝ} (h0 : 0 < α) (h1 : α ≤ 1) :
    Set.BijOn (delayedBoundaryA α) (Set.Ioo 0 Real.pi)
      (Set.Ioo (1 - (2 : ℝ) ^ (α + 1) / α) 1) :=
  image_delayedBoundaryA_Ioo h0 h1 ▸ (strictAntiOn_delayedBoundaryA h0 h1).injOn.bijOn_image

/-- Existence and uniqueness of the boundary parameter $t \in (0, \pi)$ solving
$A_\alpha(t) = a$ for any $0 < \alpha \le 1$ and $a \in (1 - 2^{\alpha + 1} / \alpha, 1)$. -/
theorem existsUnique_delayedBoundaryA_eq {α a : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (ha : a ∈ Set.Ioo (1 - (2 : ℝ) ^ (α + 1) / α) 1) :
    ∃! t ∈ Set.Ioo 0 Real.pi, delayedBoundaryA α t = a := by
  obtain ⟨t, ht, rfl⟩ := (bijOn_delayedBoundaryA h0 h1).surjOn ha
  exact ⟨t, ⟨ht, rfl⟩, fun t' ⟨ht', heq⟩ ↦ (strictAntiOn_delayedBoundaryA h0 h1).injOn ht' ht heq⟩

/-- Horizontal-slice characterization at height $a = A_\alpha(t_*)$ for $0 < \alpha < 1$ and
$t_* \in (0, \pi)$: $(b, a) \in \mathrm{delayedStabilityRegion}(\alpha)$ if and only if
$(1 - a) / 2^\alpha - 1 < b < B_\alpha(t_*)$. -/
theorem mem_delayedStabilityRegion_iff_of_delayedBoundaryA_eq {α a b tStar : ℝ} (h0 : 0 < α)
    (h1 : α < 1) (ht : tStar ∈ Set.Ioo 0 Real.pi) (hA : delayedBoundaryA α tStar = a) :
    (b, a) ∈ delayedStabilityRegion α ↔
      (1 - a) / (2 : ℝ) ^ α - 1 < b ∧ b < delayedBoundaryB α tStar := by
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have hlo_iff : (1 - a) / (2 : ℝ) ^ α - 1 < b ↔ 1 - (2 : ℝ) ^ α * (1 + b) < a := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pos]
    constructor <;> intro h <;> linarith
  have ha1 : a < 1 := hA ▸ delayedBoundaryA_lt_one h0 h1.le ht
  have hBtStar : 1 < delayedBoundaryB α tStar := one_lt_delayedBoundaryB h0 h1 ht
  rw [hlo_iff]
  constructor
  · intro hmem
    refine ⟨(mem_delayedStabilityRegion_iff.mp hmem).1, ?_⟩
    rcases lt_trichotomy b 1 with hb1 | rfl | hb1
    · exact hb1.trans hBtStar
    · exact hBtStar
    · obtain ⟨_, t, ht_mem, hBt, _, haA⟩ :=
        (mem_delayedStabilityRegion_iff_of_one_lt h0 h1 hb1).mp hmem
      have hlt_t : t < tStar := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · linarith [(strictAntiOn_delayedBoundaryA h0 h1.le) ht ht_mem hgt]
      rw [← hBt]
      exact (strictMonoOn_delayedBoundaryB h0 h1) ht_mem ht hlt_t
  · rintro ⟨hlo, hhi⟩
    rcases lt_trichotomy b 1 with hb1 | rfl | hb1
    · exact (mem_delayedStabilityRegion_iff_of_lt_one h0 hb1).mpr ⟨hlo, ha1⟩
    · have hpow2 : (2 : ℝ) ^ α * (1 + 1) = (2 : ℝ) ^ (α + 1) := by
        rw [Real.rpow_add_one two_ne_zero α]; ring
      exact (one_left_mem_delayedStabilityRegion_iff h0 h1).mpr ⟨by linarith, ha1⟩
    · have hb_mem : b ∈ Set.Ioo 1 (2 / α - 1) :=
        ⟨hb1, hhi.trans ((bijOn_delayedBoundaryB h0 h1).mapsTo ht).2⟩
      obtain ⟨t, ht_mem, hBt⟩ := (bijOn_delayedBoundaryB h0 h1).surjOn hb_mem
      have hlt_t : t < tStar := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · linarith
        · linarith [(strictMonoOn_delayedBoundaryB h0 h1) ht ht_mem hgt]
      have haA : a < delayedBoundaryA α t := by
        rw [← hA]
        exact (strictAntiOn_delayedBoundaryA h0 h1.le) ht_mem ht hlt_t
      exact (mem_delayedStabilityRegion_iff_of_one_lt h0 h1 hb1).mpr
        ⟨hb_mem.2, t, ht_mem, hBt, hlo, haA⟩

/-- Below the lower cusp height $1 - 2^{\alpha + 1} / \alpha$, no feedback gain $b$ places
$(b, a)$ inside `delayedStabilityRegion α` for $0 < \alpha < 1$. -/
theorem not_mem_delayedStabilityRegion_of_le_cusp {α b a : ℝ} (h0 : 0 < α) (h1 : α < 1)
    (ha : a ≤ 1 - (2 : ℝ) ^ (α + 1) / α) : (b, a) ∉ delayedStabilityRegion α := by
  intro hmem
  obtain ⟨_, hb_lt, hlo, _⟩ := delayedStabilityRegion_bounds h0 h1.le hmem
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
  have hmul : (2 : ℝ) ^ α * (2 / α) < (2 : ℝ) ^ α * (1 + b) := by
    calc
      (2 : ℝ) ^ α * (2 / α) = (2 : ℝ) ^ (α + 1) / α := by
        rw [Real.rpow_add_one two_ne_zero α]; ring
      _ ≤ 1 - a := by linarith
      _ < (2 : ℝ) ^ α * (1 + b) := by linarith
  linarith [lt_of_mul_lt_mul_left hmul h2pos.le]

/-- Monotonicity bracketing along the parametric stability boundary curve: if $t_1, t_*, t_2 \in
(0, \pi)$ satisfy $A_\alpha(t_2) < a = A_\alpha(t_*) < A_\alpha(t_1)$, then
$B_\alpha(t_1) < B_\alpha(t_*) < B_\alpha(t_2)$. -/
theorem delayedBoundaryB_bracket_of_delayedBoundaryA {α a t₁ tStar t₂ : ℝ} (h0 : 0 < α)
    (h1 : α < 1) (ht₁ : t₁ ∈ Set.Ioo 0 Real.pi) (htStar : tStar ∈ Set.Ioo 0 Real.pi)
    (ht₂ : t₂ ∈ Set.Ioo 0 Real.pi) (hA : delayedBoundaryA α tStar = a)
    (hA₁ : a < delayedBoundaryA α t₁) (hA₂ : delayedBoundaryA α t₂ < a) :
    delayedBoundaryB α t₁ < delayedBoundaryB α tStar ∧
      delayedBoundaryB α tStar < delayedBoundaryB α t₂ := by
  have hanti := strictAntiOn_delayedBoundaryA h0 h1.le
  have hmono := strictMonoOn_delayedBoundaryB h0 h1
  have ht₁_lt : t₁ < tStar := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · linarith [hanti htStar ht₁ hgt]
  have htStar_lt : tStar < t₂ := by
    by_contra hge
    push Not at hge
    rcases eq_or_lt_of_le hge with rfl | hgt
    · linarith
    · linarith [hanti ht₂ htStar hgt]
  exact ⟨hmono ht₁ htStar ht₁_lt, hmono htStar ht₂ htStar_lt⟩

end ControlAndBoundary

/-! ### Concrete Chaos-Control Parameter Regimes -/

section ConcreteRegimes

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  rcases eq_or_lt_of_le hx with rfl | hpos
  · norm_num
  let f : ℝ → ℝ := fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (Real.sin t - (t - t ^ 3 / 6)) t := fun t ↦ by
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)
    convert h1.sub (Real.hasDerivAt_cos t) using 1
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    linarith [Real.sin_gt_sub_cube ht]
  have h0lt : f 0 < f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hpos
  dsimp [f] at h0lt
  norm_num at h0lt
  linarith

private lemma sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f : ℝ → ℝ := fun t ↦ t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) t := fun t ↦ by
    have h1 := ((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)
    convert h1.sub (Real.hasDerivAt_sin t) using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    linarith [cos_le_taylor4 ht.le]
  have h0le : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0le
  norm_num at h0le
  linarith

private lemma taylor6_le_cos {x : ℝ} (hx : 0 ≤ x) :
    1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720 ≤ Real.cos x := by
  let f : ℝ → ℝ := fun t ↦ Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (t - t ^ 3 / 6 + t ^ 5 / 120 - Real.sin t) t := fun t ↦ by
    have h1 := (((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
      ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 6 t).div_const 720)
    convert (Real.hasDerivAt_cos t).sub h1 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    linarith [sin_le_taylor5 ht.le]
  have h0le : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0le
  norm_num at h0le
  linarith

private lemma taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  let f : ℝ → ℝ := fun t ↦ Real.sin t - (t - t ^ 3 / 6 + t ^ 5 / 120 - t ^ 7 / 5040)
  have hf_deriv : ∀ t : ℝ,
      HasDerivAt f (Real.cos t - (1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720)) t := fun t ↦ by
    have h1 := (((hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)).add
      ((hasDerivAt_pow 5 t).div_const 120)).sub ((hasDerivAt_pow 7 t).div_const 5040)
    convert (Real.hasDerivAt_sin t).sub h1 using 1
    ring
  have hmono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hf_deriv t).deriv]
    linarith [taylor6_le_cos ht.le]
  have h0le : f 0 ≤ f x := hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) hx hx
  dsimp [f] at h0le
  norm_num at h0le
  linarith

private lemma sin_mul_pi_gt {c a : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4)
    (ha :
      let lo := c * (3141592 / 1000000)
      a < lo - lo ^ 3 / 6 + lo ^ 5 / 120 - lo ^ 7 / 5040) :
    a < Real.sin (c * Real.pi) := by
  let lo : ℝ := c * (3141592 / 1000000)
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3141592 / 1000000 : ℝ) = 3.141592 by norm_num] using Real.pi_gt_d6
  have hlo0 : 0 ≤ lo := by dsimp [lo]; positivity
  have hlo_le : lo ≤ c * Real.pi := mul_le_mul_of_nonneg_left hpi_lo.le hc0
  have hcπ : c * Real.pi ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hs1 : Real.sin lo ≤ Real.sin (c * Real.pi) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hcπ hlo_le
  exact lt_of_lt_of_le ha ((taylor7_le_sin hlo0).trans hs1)

private lemma sin_mul_pi_lt {c b : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1 / 4)
    (hb :
      let hi := c * (3141593 / 1000000)
      hi - hi ^ 3 / 6 + hi ^ 5 / 120 < b) :
    Real.sin (c * Real.pi) < b := by
  let hi : ℝ := c * (3141593 / 1000000)
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3141592 / 1000000 : ℝ) = 3.141592 by norm_num] using Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [show (3141593 / 1000000 : ℝ) = 3.141593 by norm_num] using Real.pi_lt_d6
  have hhi_le : c * Real.pi ≤ hi := mul_le_mul_of_nonneg_left hpi_hi.le hc0
  have hhiπ : hi ≤ Real.pi / 2 := by dsimp [hi]; nlinarith [hpi_lo]
  have hcπ_nn : 0 ≤ c * Real.pi := mul_nonneg hc0 Real.pi_pos.le
  have hs2 : Real.sin (c * Real.pi) ≤ Real.sin hi :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hhiπ hhi_le
  exact lt_of_le_of_lt (hs2.trans (sin_le_taylor5 (hcπ_nn.trans hhi_le))) hb

private lemma cos_mul_pi_gt {u a : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (ha :
      let hi := u * (3141593 / 1000000)
      a < 1 - hi ^ 2 / 2 + hi ^ 4 / 24 - hi ^ 6 / 720) :
    a < Real.cos (u * Real.pi) := by
  let hi : ℝ := u * (3141593 / 1000000)
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3141592 / 1000000 : ℝ) = 3.141592 by norm_num] using Real.pi_gt_d6
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    simpa [show (3141593 / 1000000 : ℝ) = 3.141593 by norm_num] using Real.pi_lt_d6
  have hhi_le : u * Real.pi ≤ hi := mul_le_mul_of_nonneg_left hpi_hi.le hu0
  have hhiπ : hi ≤ Real.pi := by dsimp [hi]; nlinarith [hpi_lo]
  have huπ_nn : 0 ≤ u * Real.pi := mul_nonneg hu0 Real.pi_pos.le
  have hc1 : Real.cos hi ≤ Real.cos (u * Real.pi) :=
    Real.cos_le_cos_of_nonneg_of_le_pi huπ_nn hhiπ hhi_le
  exact lt_of_lt_of_le ha ((taylor6_le_cos (huπ_nn.trans hhi_le)).trans hc1)

private lemma cos_mul_pi_lt {u b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4)
    (hb :
      let lo := u * (3141592 / 1000000)
      1 - lo ^ 2 / 2 + lo ^ 4 / 24 < b) :
    Real.cos (u * Real.pi) < b := by
  let lo : ℝ := u * (3141592 / 1000000)
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    simpa [show (3141592 / 1000000 : ℝ) = 3.141592 by norm_num] using Real.pi_gt_d6
  have hlo0 : 0 ≤ lo := by dsimp [lo]; positivity
  have hlo_le : lo ≤ u * Real.pi := mul_le_mul_of_nonneg_left hpi_lo.le hu0
  have huπ : u * Real.pi ≤ Real.pi := by nlinarith [Real.pi_pos]
  have hc2 : Real.cos (u * Real.pi) ≤ Real.cos lo :=
    Real.cos_le_cos_of_nonneg_of_le_pi hlo0 huπ hlo_le
  exact lt_of_le_of_lt (hc2.trans (cos_le_taylor4 hlo0)) hb

private lemma rpow_fifth_gt {x a : ℝ} (ha0 : 0 ≤ a) (hax : a ^ 5 < x) : a < x ^ (1 / 5 : ℝ) := by
  have hx0 : 0 < x := (pow_nonneg ha0 5).trans_lt hax
  have hpow : (x ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  by_contra h
  push Not at h
  have h5 := pow_le_pow_left₀ (Real.rpow_nonneg hx0.le _) h 5
  rw [hpow] at h5
  linarith

private lemma rpow_fifth_lt {x b : ℝ} (hx0 : 0 ≤ x) (hb0 : 0 ≤ b) (hxb : x < b ^ 5) :
    x ^ (1 / 5 : ℝ) < b := by
  have hpow : (x ^ (1 / 5 : ℝ)) ^ (5 : ℕ) = x := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  by_contra h
  push Not at h
  have h5 := pow_le_pow_left₀ hb0 h 5
  rw [hpow] at h5
  linarith

private lemma rpow_four_fifths_gt {x a : ℝ} (hx0 : 0 ≤ x) (hax : a ^ 5 < x ^ 4) :
    a < x ^ (4 / 5 : ℝ) := by
  have hpow : (x ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = x ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  by_contra h
  push Not at h
  have h5 := pow_le_pow_left₀ (Real.rpow_nonneg hx0 _) h 5
  rw [hpow] at h5
  linarith

private lemma rpow_four_fifths_lt {x b : ℝ} (hx0 : 0 ≤ x) (hb0 : 0 ≤ b) (hxb : x ^ 4 < b ^ 5) :
    x ^ (4 / 5 : ℝ) < b := by
  have hpow : (x ^ (4 / 5 : ℝ)) ^ (5 : ℕ) = x ^ 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  by_contra h
  push Not at h
  have h5 := pow_le_pow_left₀ hb0 h 5
  rw [hpow] at h5
  linarith

private lemma delayedBoundary_lower_witness {α c b_lo a_lo sφ_lo sψ_lo sψ_hi st_hi rp_hi : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hc0 : 0 < c) (hc1 : c < 1) (hb0 : 0 ≤ b_lo)
    (hsφ : sφ_lo < Real.sin ((α / 2 + c * (1 - α / 2)) * Real.pi))
    (hsψ_lo : sψ_lo < Real.sin ((α / 2 * (1 - c)) * Real.pi))
    (hsψ_hi : Real.sin ((α / 2 * (1 - c)) * Real.pi) < sψ_hi)
    (hst_pos : 0 < Real.sin (c * Real.pi))
    (hst_hi : Real.sin (c * Real.pi) < st_hi)
    (hrp_hi : (2 * Real.sin ((c / 2) * Real.pi)) ^ α < rp_hi)
    (hsψ0 : 0 < sψ_lo) (hb_chk : b_lo * sψ_hi < sφ_lo)
    (ha_chk : rp_hi * (st_hi / sψ_lo) < 1 - a_lo) :
    b_lo < delayedBoundaryB α (c * Real.pi) ∧ a_lo < delayedBoundaryA α (c * Real.pi) := by
  have ht : c * Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos hc0 Real.pi_pos, by nlinarith [Real.pi_pos]⟩
  have hsin_half : 0 < Real.sin ((c / 2) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [delayedBoundaryB_apply, show α * Real.pi / 2 + c * Real.pi * (1 - α / 2) =
      (α / 2 + c * (1 - α / 2)) * Real.pi by ring,
    show α * Real.pi / 2 - c * Real.pi * α / 2 = (α / 2 * (1 - c)) * Real.pi by ring,
    delayedBoundaryA_eq_one_sub h0 h1 ht, show c * Real.pi / 2 = (c / 2) * Real.pi by ring,
    show α * (Real.pi - c * Real.pi) / 2 = (α / 2 * (1 - c)) * Real.pi by ring]
  rw [Real.mul_rpow zero_le_two hsin_half.le] at hrp_hi
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ (hsψ0.trans hsψ_lo)]
    have hmul := mul_le_mul_of_nonneg_left hsψ_hi.le hb0
    linarith
  · have hdiv_lt : Real.sin (c * Real.pi) / Real.sin ((α / 2 * (1 - c)) * Real.pi) <
        st_hi / sψ_lo := div_lt_div₀ hst_hi hsψ_lo.le (hst_pos.trans hst_hi).le hsψ0
    have hmul_lt := mul_lt_mul'' hrp_hi hdiv_lt
      (mul_nonneg (Real.rpow_nonneg zero_le_two α) (Real.rpow_nonneg hsin_half.le α))
      (div_nonneg hst_pos.le (hsψ0.trans hsψ_lo).le)
    linarith

private lemma delayedBoundary_upper_witness {α c b_hi a_hi sφ_hi sψ_lo sψ_hi st_lo rp_lo : ℝ}
    (h0 : 0 < α) (h1 : α ≤ 1) (hc0 : 0 < c) (hc1 : c < 1) (hb0 : 0 ≤ b_hi)
    (hsφ : Real.sin ((α / 2 + c * (1 - α / 2)) * Real.pi) < sφ_hi)
    (hsψ_lo : sψ_lo < Real.sin ((α / 2 * (1 - c)) * Real.pi))
    (hsψ_hi : Real.sin ((α / 2 * (1 - c)) * Real.pi) < sψ_hi)
    (hst_lo : st_lo < Real.sin (c * Real.pi))
    (hrp_lo : rp_lo < (2 * Real.sin ((c / 2) * Real.pi)) ^ α)
    (hsψ0 : 0 < sψ_lo) (hst0 : 0 ≤ st_lo) (hrp0 : 0 ≤ rp_lo)
    (hb_chk : sφ_hi < b_hi * sψ_lo) (ha_chk : 1 - a_hi < rp_lo * (st_lo / sψ_hi)) :
    delayedBoundaryB α (c * Real.pi) < b_hi ∧ delayedBoundaryA α (c * Real.pi) < a_hi := by
  have ht : c * Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos hc0 Real.pi_pos, by nlinarith [Real.pi_pos]⟩
  have hsin_half : 0 < Real.sin ((c / 2) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  rw [delayedBoundaryB_apply, show α * Real.pi / 2 + c * Real.pi * (1 - α / 2) =
      (α / 2 + c * (1 - α / 2)) * Real.pi by ring,
    show α * Real.pi / 2 - c * Real.pi * α / 2 = (α / 2 * (1 - c)) * Real.pi by ring,
    delayedBoundaryA_eq_one_sub h0 h1 ht, show c * Real.pi / 2 = (c / 2) * Real.pi by ring,
    show α * (Real.pi - c * Real.pi) / 2 = (α / 2 * (1 - c)) * Real.pi by ring]
  rw [Real.mul_rpow zero_le_two hsin_half.le] at hrp_lo
  refine ⟨?_, ?_⟩
  · rw [div_lt_iff₀ (hsψ0.trans hsψ_lo)]
    have hmul := mul_le_mul_of_nonneg_left hsψ_lo.le hb0
    linarith
  · have hdiv_gt : st_lo / sψ_hi <
        Real.sin (c * Real.pi) / Real.sin ((α / 2 * (1 - c)) * Real.pi) :=
      div_lt_div₀ hst_lo hsψ_hi.le (hst0.trans_lt hst_lo).le (hsψ0.trans hsψ_lo)
    have hmul_gt := mul_lt_mul'' hrp_lo hdiv_gt hrp0
      (div_nonneg hst0 ((hsψ0.trans hsψ_lo).trans hsψ_hi).le)
    linarith

private lemma two_rpow_one_fifth_bounds_local :
    1148698 / 1000000 < (2 : ℝ) ^ (1 / 5 : ℝ) ∧ (2 : ℝ) ^ (1 / 5 : ℝ) < 1148699 / 1000000 :=
  ⟨rpow_fifth_gt (by norm_num) (by norm_num),
    rpow_fifth_lt (by norm_num) (by norm_num) (by norm_num)⟩

private lemma two_rpow_four_fifths_bounds_local :
    1741101 / 1000000 < (2 : ℝ) ^ (4 / 5 : ℝ) ∧ (2 : ℝ) ^ (4 / 5 : ℝ) < 1741102 / 1000000 :=
  ⟨rpow_four_fifths_gt (by norm_num) (by norm_num),
    rpow_four_fifths_lt (by norm_num) (by norm_num) (by norm_num)⟩

private lemma regime1_t1_bounds :
    503 / 100 < delayedBoundaryB (1 / 5) ((751 / 2000 : ℝ) * Real.pi) ∧
      (-77 / 20 : ℝ) < delayedBoundaryA (1 / 5) ((751 / 2000 : ℝ) * Real.pi) := by
  have hφ : 98105 / 100000 <
      Real.sin ((1 / 5 / 2 + 751 / 2000 * (1 - 1 / 5 / 2) : ℝ) * Real.pi) := by
    rw [show (1 / 5 / 2 + 751 / 2000 * (1 - 1 / 5 / 2) : ℝ) * Real.pi =
        Real.pi / 2 - (1241 / 20000 : ℝ) * Real.pi by ring, Real.sin_pi_div_two_sub]
    exact cos_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hψ_lo : 19493 / 100000 <
      Real.sin ((1 / 5 / 2 * (1 - 751 / 2000) : ℝ) * Real.pi) := by
    rw [show (1 / 5 / 2 * (1 - 751 / 2000) : ℝ) = 1249 / 20000 by norm_num]
    exact sin_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hψ_hi : Real.sin ((1 / 5 / 2 * (1 - 751 / 2000) : ℝ) * Real.pi) < 19494 / 100000 := by
    rw [show (1 / 5 / 2 * (1 - 751 / 2000) : ℝ) = 1249 / 20000 by norm_num]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have ht_pos : 0 < Real.sin ((751 / 2000 : ℝ) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht_hi : Real.sin ((751 / 2000 : ℝ) * Real.pi) < 92449 / 100000 := by
    rw [show (751 / 2000 : ℝ) * Real.pi = Real.pi / 2 - (249 / 2000 : ℝ) * Real.pi by ring,
      Real.sin_pi_div_two_sub]
    exact cos_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have ht2_pos : 0 < Real.sin ((751 / 2000 / 2 : ℝ) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht2_hi : Real.sin ((751 / 2000 / 2 : ℝ) * Real.pi) < 55623 / 100000 := by
    rw [show (751 / 2000 / 2 : ℝ) = 751 / 4000 by norm_num]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have hrp : (2 * Real.sin ((751 / 2000 / 2 : ℝ) * Real.pi)) ^ (1 / 5 : ℝ) < 10216 / 10000 :=
    rpow_fifth_lt (by linarith) (by norm_num) (by linarith)
  exact delayedBoundary_lower_witness (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hφ hψ_lo hψ_hi ht_pos ht_hi hrp (by norm_num) (by norm_num) (by norm_num)

private lemma regime1_t2_bounds :
    delayedBoundaryB (1 / 5) ((47 / 125 : ℝ) * Real.pi) < 504 / 100 ∧
      delayedBoundaryA (1 / 5) ((47 / 125 : ℝ) * Real.pi) < (-77 / 20 : ℝ) := by
  have hφ : Real.sin ((1 / 5 / 2 + 47 / 125 * (1 - 1 / 5 / 2) : ℝ) * Real.pi) <
      98134 / 100000 := by
    rw [show (1 / 5 / 2 + 47 / 125 * (1 - 1 / 5 / 2) : ℝ) * Real.pi =
        Real.pi / 2 - (77 / 1250 : ℝ) * Real.pi by ring, Real.sin_pi_div_two_sub]
    exact cos_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have hψ_lo : 19478 / 100000 < Real.sin ((1 / 5 / 2 * (1 - 47 / 125) : ℝ) * Real.pi) := by
    rw [show (1 / 5 / 2 * (1 - 47 / 125) : ℝ) = 39 / 625 by norm_num]
    exact sin_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hψ_hi : Real.sin ((1 / 5 / 2 * (1 - 47 / 125) : ℝ) * Real.pi) < 19479 / 100000 := by
    rw [show (1 / 5 / 2 * (1 - 47 / 125) : ℝ) = 39 / 625 by norm_num]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have ht_lo : 92507 / 100000 < Real.sin ((47 / 125 : ℝ) * Real.pi) := by
    rw [show (47 / 125 : ℝ) * Real.pi = Real.pi / 2 - (31 / 250 : ℝ) * Real.pi by ring,
      Real.sin_pi_div_two_sub]
    exact cos_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have ht2_lo : 55687 / 100000 < Real.sin ((47 / 125 / 2 : ℝ) * Real.pi) := by
    rw [show (47 / 125 / 2 : ℝ) = 47 / 250 by norm_num]
    exact sin_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hrp : (10217 / 10000 : ℝ) <
      (2 * Real.sin ((47 / 125 / 2 : ℝ) * Real.pi)) ^ (1 / 5 : ℝ) :=
    rpow_fifth_gt (by norm_num) (by linarith)
  exact delayedBoundary_upper_witness (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hφ hψ_lo hψ_hi ht_lo hrp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

private lemma regime2_t1_bounds :
    148 / 100 < delayedBoundaryB (4 / 5) ((4 / 5 : ℝ) * Real.pi) ∧
      (-3 : ℝ) < delayedBoundaryA (4 / 5) ((4 / 5 : ℝ) * Real.pi) := by
  have hφ : 36812 / 100000 <
      Real.sin ((4 / 5 / 2 + 4 / 5 * (1 - 4 / 5 / 2) : ℝ) * Real.pi) := by
    rw [show (4 / 5 / 2 + 4 / 5 * (1 - 4 / 5 / 2) : ℝ) * Real.pi =
        Real.pi - (3 / 25 : ℝ) * Real.pi by ring, Real.sin_pi_sub]
    exact sin_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hψ_lo : 24868 / 100000 < Real.sin ((4 / 5 / 2 * (1 - 4 / 5) : ℝ) * Real.pi) := by
    rw [show (4 / 5 / 2 * (1 - 4 / 5) : ℝ) = 2 / 25 by norm_num]
    exact sin_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hψ_hi : Real.sin ((4 / 5 / 2 * (1 - 4 / 5) : ℝ) * Real.pi) < 24869 / 100000 := by
    rw [show (4 / 5 / 2 * (1 - 4 / 5) : ℝ) = 2 / 25 by norm_num]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have ht_pos : 0 < Real.sin ((4 / 5 : ℝ) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht_hi : Real.sin ((4 / 5 : ℝ) * Real.pi) < 58780 / 100000 := by
    rw [show (4 / 5 : ℝ) * Real.pi = Real.pi - (1 / 5 : ℝ) * Real.pi by ring, Real.sin_pi_sub]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have ht2_pos : 0 < Real.sin ((4 / 5 / 2 : ℝ) * Real.pi) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have ht2_hi : Real.sin ((4 / 5 / 2 : ℝ) * Real.pi) < 95106 / 100000 := by
    rw [show (4 / 5 / 2 : ℝ) * Real.pi = Real.pi / 2 - (1 / 10 : ℝ) * Real.pi by ring,
      Real.sin_pi_div_two_sub]
    exact cos_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have h4 : (2 * Real.sin ((4 / 5 / 2 : ℝ) * Real.pi)) ^ 4 < (1673 / 1000 : ℝ) ^ 5 := by
    have hle : 2 * Real.sin ((4 / 5 / 2 : ℝ) * Real.pi) < 2 * (95106 / 100000) := by linarith
    exact (pow_lt_pow_left₀ hle (by linarith) (by decide)).trans (by norm_num)
  have hrp : (2 * Real.sin ((4 / 5 / 2 : ℝ) * Real.pi)) ^ (4 / 5 : ℝ) < 1673 / 1000 :=
    rpow_four_fifths_lt (by linarith) (by norm_num) h4
  exact delayedBoundary_lower_witness (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hφ hψ_lo hψ_hi ht_pos ht_hi hrp (by norm_num) (by norm_num) (by norm_num)

private lemma regime2_t2_bounds :
    delayedBoundaryB (4 / 5) ((5 / 6 : ℝ) * Real.pi) < 149 / 100 ∧
      delayedBoundaryA (4 / 5) ((5 / 6 : ℝ) * Real.pi) < (-3 : ℝ) := by
  have hφ : Real.sin ((4 / 5 / 2 + 5 / 6 * (1 - 4 / 5 / 2) : ℝ) * Real.pi) < 30902 / 100000 := by
    rw [show (4 / 5 / 2 + 5 / 6 * (1 - 4 / 5 / 2) : ℝ) * Real.pi =
        Real.pi - (1 / 10 : ℝ) * Real.pi by ring, Real.sin_pi_sub]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have hψ_lo : 20791 / 100000 < Real.sin ((4 / 5 / 2 * (1 - 5 / 6) : ℝ) * Real.pi) := by
    rw [show (4 / 5 / 2 * (1 - 5 / 6) : ℝ) = 1 / 15 by norm_num]
    exact sin_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have hψ_hi : Real.sin ((4 / 5 / 2 * (1 - 5 / 6) : ℝ) * Real.pi) < 20792 / 100000 := by
    rw [show (4 / 5 / 2 * (1 - 5 / 6) : ℝ) = 1 / 15 by norm_num]
    exact sin_mul_pi_lt (by norm_num) (by norm_num) (by norm_num)
  have ht_lo : 499 / 1000 < Real.sin ((5 / 6 : ℝ) * Real.pi) := by
    rw [show (5 / 6 : ℝ) * Real.pi = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_six]
    norm_num
  have ht2_lo : 96592 / 100000 < Real.sin ((5 / 6 / 2 : ℝ) * Real.pi) := by
    rw [show (5 / 6 / 2 : ℝ) * Real.pi = Real.pi / 2 - (1 / 12 : ℝ) * Real.pi by ring,
      Real.sin_pi_div_two_sub]
    exact cos_mul_pi_gt (by norm_num) (by norm_num) (by norm_num)
  have h4 : (1693 / 1000 : ℝ) ^ 5 < (2 * Real.sin ((5 / 6 / 2 : ℝ) * Real.pi)) ^ 4 := by
    have hle : (2 * (96592 / 100000) : ℝ) < 2 * Real.sin ((5 / 6 / 2 : ℝ) * Real.pi) := by
      linarith
    exact lt_trans (by norm_num) (pow_lt_pow_left₀ hle (by norm_num) (by decide))
  have hrp : (1693 / 1000 : ℝ) < (2 * Real.sin ((5 / 6 / 2 : ℝ) * Real.pi)) ^ (4 / 5 : ℝ) :=
    rpow_four_fifths_gt (by linarith) h4
  exact delayedBoundary_upper_witness (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hφ hψ_lo hψ_hi ht_lo hrp (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Uncontrolled linear instability for Regime 1 ($\alpha = 1 / 5$, $\mu = -77 / 20$):
$\mu < 1 - 2^{1 / 5}$ lies strictly outside the uncontrolled stability strip, so $(0, \mu)$ is not
in `delayedStabilityRegion (1 / 5)`. -/
theorem glm_control_regime1_uncontrolled_instability :
    (-77 / 20 : ℝ) < 1 - (2 : ℝ) ^ (1 / 5 : ℝ) ∧
      ((0 : ℝ), (-77 / 20 : ℝ)) ∉ delayedStabilityRegion (1 / 5) := by
  obtain ⟨_, hhi⟩ := two_rpow_one_fifth_bounds_local
  refine ⟨by linarith, fun hmem ↦ ?_⟩
  have hbd := (zero_left_mem_delayedStabilityRegion_iff (α := 1 / 5) (by norm_num)).mp hmem
  linarith

/-- Rigorous rational enclosure of the lower feedback-gain threshold for Regime 1 ($\alpha = 1 / 5$,
$\mu = -77 / 20$): $3.22 < (1 - \mu) / 2^{1 / 5} - 1 < 3.23$. -/
theorem glm_control_regime1_lower_threshold_bounds :
    322 / 100 < (1 - (-77 / 20 : ℝ)) / (2 : ℝ) ^ (1 / 5 : ℝ) - 1 ∧
      (1 - (-77 / 20 : ℝ)) / (2 : ℝ) ^ (1 / 5 : ℝ) - 1 < 323 / 100 := by
  obtain ⟨hlo, hhi⟩ := two_rpow_one_fifth_bounds_local
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2pos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pos]; nlinarith

/-- Existence and uniqueness of the boundary parameter $t_* \in (0, \pi)$ realizing
$A_{1 / 5}(t_*) = -77 / 20$ for Regime 1. -/
theorem glm_control_regime1_existsUnique_boundary :
    ∃! tStar ∈ Set.Ioo 0 Real.pi, delayedBoundaryA (1 / 5) tStar = -77 / 20 := by
  obtain ⟨hlo, _⟩ := two_rpow_one_fifth_bounds_local
  have hcusp : 1 - (2 : ℝ) ^ (1 / 5 + 1 : ℝ) / (1 / 5) < -77 / 20 := by
    rw [Real.rpow_add_one two_ne_zero (1 / 5 : ℝ)]
    linarith
  exact existsUnique_delayedBoundaryA_eq (by norm_num) (by norm_num) ⟨hcusp, by norm_num⟩

/-- Rigorous rational enclosure of the upper feedback-gain threshold $B_{1 / 5}(t_*)$ for
Regime 1 ($\alpha = 1 / 5$, $\mu = -77 / 20$): $5.03 < B_{1 / 5}(t_*) < 5.04$. -/
theorem glm_control_regime1_upper_threshold_bounds {tStar : ℝ} (ht : tStar ∈ Set.Ioo 0 Real.pi)
    (hA : delayedBoundaryA (1 / 5) tStar = -77 / 20) :
    503 / 100 < delayedBoundaryB (1 / 5) tStar ∧ delayedBoundaryB (1 / 5) tStar < 504 / 100 := by
  obtain ⟨ht1B, ht1A⟩ := regime1_t1_bounds
  obtain ⟨ht2B, ht2A⟩ := regime1_t2_bounds
  have ht1 : (751 / 2000 : ℝ) * Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos (by norm_num) Real.pi_pos, by nlinarith [Real.pi_pos]⟩
  have ht2 : (47 / 125 : ℝ) * Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos (by norm_num) Real.pi_pos, by nlinarith [Real.pi_pos]⟩
  obtain ⟨hlo, hhi⟩ := delayedBoundaryB_bracket_of_delayedBoundaryA (by norm_num) (by norm_num)
    ht1 ht ht2 hA ht1A ht2A
  exact ⟨ht1B.trans hlo, hhi.trans ht2B⟩

/-- Stability-region membership for Regime 1 ($\alpha = 1 / 5$, $\mu = -77 / 20$, $b = 33 / 10$):
$(3.3, -3.85) \in \mathrm{delayedStabilityRegion}(1 / 5)$. -/
theorem glm_control_regime1_mem_region :
    ((33 / 10 : ℝ), (-77 / 20 : ℝ)) ∈ delayedStabilityRegion (1 / 5) := by
  obtain ⟨tStar, ⟨htStar, hA⟩, _⟩ := glm_control_regime1_existsUnique_boundary
  obtain ⟨hb_lo, _⟩ := glm_control_regime1_lower_threshold_bounds
  obtain ⟨hb_hi, _⟩ := glm_control_regime1_upper_threshold_bounds htStar hA
  exact (mem_delayedStabilityRegion_iff_of_delayedBoundaryA_eq (by norm_num) (by norm_num)
    htStar hA).mpr ⟨by linarith, by linarith⟩

/-- **Chaos control in Regime 1** ($\alpha = 0.2$, $\mu = -3.85$, $r = 3.5$, $b = 3.3$): the
origin `glmEq1 = 0` is asymptotically stable under unit-delay feedback gain $b = 33 / 10$. -/
theorem isDelayedAsymptoticallyStable_glmEq1_regime1 :
    IsDelayedAsymptoticallyStable (1 / 5) (33 / 10) (glmMap (-77 / 20) (7 / 2)) glmEq1 :=
  isDelayedAsymptoticallyStable_glmEq1 (by norm_num) (by norm_num)
    glm_control_regime1_mem_region (7 / 2)

/-- Uncontrolled linear instability for Regime 2 ($\alpha = 4 / 5$, $\mu = -3$):
$\mu < 1 - 2^{4 / 5}$ lies strictly outside the uncontrolled stability strip, so $(0, -3)$ is not
in `delayedStabilityRegion (4 / 5)`. -/
theorem glm_control_regime2_uncontrolled_instability :
    (-3 : ℝ) < 1 - (2 : ℝ) ^ (4 / 5 : ℝ) ∧
      ((0 : ℝ), (-3 : ℝ)) ∉ delayedStabilityRegion (4 / 5) := by
  obtain ⟨_, hhi⟩ := two_rpow_four_fifths_bounds_local
  refine ⟨by linarith, fun hmem ↦ ?_⟩
  have hbd := (zero_left_mem_delayedStabilityRegion_iff (α := 4 / 5) (by norm_num)).mp hmem
  linarith

/-- Rigorous rational enclosure of the lower feedback-gain threshold for Regime 2 ($\alpha = 4 / 5$,
$\mu = -3$): $1.29 < 4 / 2^{4 / 5} - 1 < 1.30$. -/
theorem glm_control_regime2_lower_threshold_bounds :
    129 / 100 < 4 / (2 : ℝ) ^ (4 / 5 : ℝ) - 1 ∧
      4 / (2 : ℝ) ^ (4 / 5 : ℝ) - 1 < 130 / 100 := by
  obtain ⟨hlo, hhi⟩ := two_rpow_four_fifths_bounds_local
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos zero_lt_two _
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ h2pos]; nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ h2pos]; nlinarith

/-- Existence and uniqueness of the boundary parameter $t_* \in (0, \pi)$ realizing
$A_{4 / 5}(t_*) = -3$ for Regime 2. -/
theorem glm_control_regime2_existsUnique_boundary :
    ∃! tStar ∈ Set.Ioo 0 Real.pi, delayedBoundaryA (4 / 5) tStar = -3 := by
  obtain ⟨hlo, _⟩ := two_rpow_four_fifths_bounds_local
  have hcusp : 1 - (2 : ℝ) ^ (4 / 5 + 1 : ℝ) / (4 / 5) < -3 := by
    rw [Real.rpow_add_one two_ne_zero (4 / 5 : ℝ)]
    linarith
  exact existsUnique_delayedBoundaryA_eq (by norm_num) (by norm_num) ⟨hcusp, by norm_num⟩

/-- Rigorous rational enclosure of the upper feedback-gain threshold $B_{4 / 5}(t_*)$ for
Regime 2 ($\alpha = 4 / 5$, $\mu = -3$): $1.48 < B_{4 / 5}(t_*) < 1.49$. -/
theorem glm_control_regime2_upper_threshold_bounds {tStar : ℝ} (ht : tStar ∈ Set.Ioo 0 Real.pi)
    (hA : delayedBoundaryA (4 / 5) tStar = -3) :
    148 / 100 < delayedBoundaryB (4 / 5) tStar ∧ delayedBoundaryB (4 / 5) tStar < 149 / 100 := by
  obtain ⟨ht1B, ht1A⟩ := regime2_t1_bounds
  obtain ⟨ht2B, ht2A⟩ := regime2_t2_bounds
  have ht1 : (4 / 5 : ℝ) * Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos (by norm_num) Real.pi_pos, by nlinarith [Real.pi_pos]⟩
  have ht2 : (5 / 6 : ℝ) * Real.pi ∈ Set.Ioo 0 Real.pi :=
    ⟨mul_pos (by norm_num) Real.pi_pos, by nlinarith [Real.pi_pos]⟩
  obtain ⟨hlo, hhi⟩ := delayedBoundaryB_bracket_of_delayedBoundaryA (by norm_num) (by norm_num)
    ht1 ht ht2 hA ht1A ht2A
  exact ⟨ht1B.trans hlo, hhi.trans ht2B⟩

/-- Stability-region membership for Regime 2 ($\alpha = 4 / 5$, $\mu = -3$, $b = 7 / 5$):
$(1.4, -3) \in \mathrm{delayedStabilityRegion}(4 / 5)$. -/
theorem glm_control_regime2_mem_region :
    ((7 / 5 : ℝ), (-3 : ℝ)) ∈ delayedStabilityRegion (4 / 5) := by
  obtain ⟨tStar, ⟨htStar, hA⟩, _⟩ := glm_control_regime2_existsUnique_boundary
  obtain ⟨hb_lo, _⟩ := glm_control_regime2_lower_threshold_bounds
  obtain ⟨hb_hi, _⟩ := glm_control_regime2_upper_threshold_bounds htStar hA
  exact (mem_delayedStabilityRegion_iff_of_delayedBoundaryA_eq (by norm_num) (by norm_num)
    htStar hA).mpr ⟨by linarith, by linarith⟩

/-- **Chaos control in Regime 2** ($\alpha = 0.8$, $\mu = -3$, $r = 2$, $b = 1.4$): the origin
`glmEq1 = 0` is asymptotically stable under unit-delay feedback gain $b = 7 / 5$. -/
theorem isDelayedAsymptoticallyStable_glmEq1_regime2 :
    IsDelayedAsymptoticallyStable (4 / 5) (7 / 5) (glmMap (-3) 2) glmEq1 :=
  isDelayedAsymptoticallyStable_glmEq1 (by norm_num) (by norm_num)
    glm_control_regime2_mem_region 2

end ConcreteRegimes

end Papers.arxiv_2409_07174

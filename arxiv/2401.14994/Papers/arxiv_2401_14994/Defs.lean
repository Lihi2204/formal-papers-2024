module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Lady in the Lake: State Space, Relative Polar Dynamics, and Hamiltonians

Foundational state space geometry, admissible control sets, singular surfaces, relative polar and
retrograde differential dynamics, global Cartesian kinematics, and pointwise Hamiltonian
saddle-point characterizations for the Lady in the Lake differential game (`arXiv:2401.14994`).

## Main declarations

- `Papers.arxiv_2401_14994.stateSpace`, `Papers.arxiv_2401_14994.antipodalPoint`,
  `Papers.arxiv_2401_14994.admissibleOmega`, `Papers.arxiv_2401_14994.admissiblePsi`: state
  space
  $\mathcal{R} = [0, 1] \times [0, \pi]$, antipodal target $E = (\mu, \pi)$, and admissible
  controls $[-1, 1]$, $[-\pi, \pi]$.
- `Papers.arxiv_2401_14994.focalLine`, `Papers.arxiv_2401_14994.universalLine`,
  `Papers.arxiv_2401_14994.universalTerminalManifold`, `Papers.arxiv_2401_14994.partitionLine`,
  `Papers.arxiv_2401_14994.flRegion`, `Papers.arxiv_2401_14994.ulRegion`: singular surfaces
  $\mathcal{F}$,
  $\mathcal{U}$, $\mathcal{M}_{\mathrm{UL}}$, partition line $\mathcal{P}$, and the mutually
  disjoint regions partitioning $\{(r, \theta) \in \mathcal{R} \mid 0 < r\}$.
- `Papers.arxiv_2401_14994.rDot`, `Papers.arxiv_2401_14994.thetaDot`,
  `Papers.arxiv_2401_14994.polarVelocity`,
  `Papers.arxiv_2401_14994.IsRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.IsRetrogradeTrajectoryOn`: forward and
  retrograde relative polar kinematics and their time-reversal equivalence on $[0, T]$.
- `Papers.arxiv_2401_14994.cartesianPos`, `Papers.arxiv_2401_14994.hasDerivAt_cartesianPos`,
  `Papers.arxiv_2401_14994.cartesian_velocity_norm_sq`: global Cartesian position and
  constant-speed
  velocity law under relative polar dynamics.
- `Papers.arxiv_2401_14994.linear_trig_le_sqrt`,
  `Papers.arxiv_2401_14994.neg_sqrt_le_linear_trig`,
  `Papers.arxiv_2401_14994.linear_trig_eq_sqrt_iff`,
  `Papers.arxiv_2401_14994.linear_trig_eq_neg_sqrt_iff`,
  `Papers.arxiv_2401_14994.exists_psi_mem_admissiblePsi_of_sq_add_sq_eq_one`: 2D Cauchy–Schwarz
  trigonometric optimization and attainment on $[-\pi, \pi]$.
- `Papers.arxiv_2401_14994.classicalHamiltonian`, `Papers.arxiv_2401_14994.minTimeHamiltonian`:
  classical and
  min-max time Hamiltonians together with pointwise saddle-point theorems
  (`Papers.arxiv_2401_14994.classicalHamiltonian_saddle`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_saddle`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_saddle_one`).

## Source correspondence

- Section `\label{sec:The_Classical_Lady_in_the_Lake_Scenario}`, $\mathcal{R}$ and controls:
  `Papers.arxiv_2401_14994.stateSpace`, `Papers.arxiv_2401_14994.antipodalPoint`,
  `Papers.arxiv_2401_14994.admissibleOmega`, `Papers.arxiv_2401_14994.admissiblePsi`.
- Equations `\label{eq:dr}`–`\label{eq:dθ}` and retrograde dynamics
  `\label{eq:ringr_FL}`, `\label{eq:θ_ring_FL}`: `Papers.arxiv_2401_14994.rDot`,
  `Papers.arxiv_2401_14994.thetaDot`, `Papers.arxiv_2401_14994.polarVelocity`,
  `Papers.arxiv_2401_14994.IsRelativeTrajectoryOn`,
  `Papers.arxiv_2401_14994.IsRetrogradeTrajectoryOn`,
  `Papers.arxiv_2401_14994.IsRetrogradeTrajectoryOn.toForward`,
  `Papers.arxiv_2401_14994.IsRelativeTrajectoryOn.toRetrograde`,
  `Papers.arxiv_2401_14994.cartesianPos`, `Papers.arxiv_2401_14994.hasDerivAt_cartesianPos`,
  `Papers.arxiv_2401_14994.cartesian_velocity_norm_sq`.
- Equations `\label{eq:focal_line}`, `\label{eq:partition}` and Lemma `\label{lem:FL_UL_boundary}`:
  `Papers.arxiv_2401_14994.focalLine`, `Papers.arxiv_2401_14994.universalLine`,
  `Papers.arxiv_2401_14994.universalTerminalManifold`, `Papers.arxiv_2401_14994.partitionLine`,
  `Papers.arxiv_2401_14994.flRegion`, `Papers.arxiv_2401_14994.ulRegion`,
  `Papers.arxiv_2401_14994.disjoint_flRegion_ulRegion`,
  `Papers.arxiv_2401_14994.stateSpace_diff_origin_eq_union`.
- Equations `\label{eq:H_classical}`,
  `\label{eq:ω_general_classical}`: `Papers.arxiv_2401_14994.classicalHamiltonian`,
  `Papers.arxiv_2401_14994.classicalHamiltonian_eq_max_psi_iff`,
  `Papers.arxiv_2401_14994.classicalHamiltonian_one_le_of_mem_admissibleOmega`,
  `Papers.arxiv_2401_14994.classicalHamiltonian_saddle`,
  `Papers.arxiv_2401_14994.exists_classicalHamiltonian_saddle_psi`.
- Equations `\label{eq:H_FL_generic}`,
  `\label{eq:simpler_FL_denom}`: `Papers.arxiv_2401_14994.minTimeHamiltonian`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_eq_min_psi_iff`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_le_at_neg_sign`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_saddle`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_saddle_one`,
  `Papers.arxiv_2401_14994.minTimeHamiltonian_saddle_one_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_14994

/-! ### 1. State Space, Controls, Singular Surfaces, and Regions -/

/-- The reduced relative polar state space $\mathcal{R} = [0, 1] \times [0, \pi]$. -/
def stateSpace : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi}

theorem stateSpace_def :
    stateSpace = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi} := rfl
@[simp, grind =] theorem mem_stateSpace {p : ℝ × ℝ} :
    p ∈ stateSpace ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ Real.pi := Iff.rfl

/-- The antipodal target point $E = (\mu, \pi)$ where $L$ is opposite $M$ at radius $r = \mu$. -/
noncomputable def antipodalPoint (μ : ℝ) : ℝ × ℝ := (μ, Real.pi)

theorem antipodalPoint_def (μ : ℝ) : antipodalPoint μ = (μ, Real.pi) := rfl
@[simp, grind =] theorem antipodalPoint_fst (μ : ℝ) : (antipodalPoint μ).1 = μ := rfl
@[simp, grind =] theorem antipodalPoint_snd (μ : ℝ) : (antipodalPoint μ).2 = Real.pi := rfl

/-- The antipodal point $E = (\mu, \pi)$ belongs to $\mathcal{R}$ whenever $0 \le \mu \le 1$. -/
theorem antipodalPoint_mem_stateSpace {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1) :
    antipodalPoint μ ∈ stateSpace := ⟨hμ₀, hμ₁, Real.pi_nonneg, le_rfl⟩

/-- The admissible angular velocity control interval $[-1, 1]$ for $M$ along the unit perimeter. -/
def admissibleOmega : Set ℝ := Set.Icc (-1 : ℝ) 1

theorem admissibleOmega_def : admissibleOmega = Set.Icc (-1 : ℝ) 1 := rfl
@[simp, grind =] theorem mem_admissibleOmega {ω : ℝ} :
    ω ∈ admissibleOmega ↔ -1 ≤ ω ∧ ω ≤ 1 := Iff.rfl

/-- Membership in `admissibleOmega` is equivalent to $|\omega| \le 1$. -/
theorem abs_le_one_iff_mem_admissibleOmega {ω : ℝ} : |ω| ≤ 1 ↔ ω ∈ admissibleOmega := abs_le

/-- For any real $\nu$, $-\mathrm{sign}(\nu)$ is an admissible control in $[-1, 1]$. -/
theorem neg_sign_mem_admissibleOmega (ν : ℝ) : -Real.sign ν ∈ admissibleOmega := by
  rcases Real.sign_apply_eq ν with h | h | h <;> simp [h]

/-- The admissible relative heading control interval $[-\pi, \pi]$ for $L$. -/
noncomputable def admissiblePsi : Set ℝ := Set.Icc (-Real.pi) Real.pi

theorem admissiblePsi_def : admissiblePsi = Set.Icc (-Real.pi) Real.pi := rfl
@[simp, grind =] theorem mem_admissiblePsi {ψ : ℝ} :
    ψ ∈ admissiblePsi ↔ -Real.pi ≤ ψ ∧ ψ ≤ Real.pi := Iff.rfl

private lemma zero_mem_admissiblePsi : (0 : ℝ) ∈ admissiblePsi :=
  ⟨by linarith [Real.pi_nonneg], Real.pi_nonneg⟩

private lemma neg_mem_admissiblePsi {ψ : ℝ} (hψ : ψ ∈ admissiblePsi) : -ψ ∈ admissiblePsi :=
  ⟨by linarith [hψ.2], by linarith [hψ.1]⟩

private lemma arccos_mem_admissiblePsi (x : ℝ) : Real.arccos x ∈ admissiblePsi :=
  ⟨le_trans (neg_nonpos.mpr Real.pi_nonneg) (Real.arccos_nonneg x), Real.arccos_le_pi x⟩

/-- The Focal Line $\mathcal{F} = \{(r, \theta) \mid 0 < r \le \mu,\, \theta = \pi\}$, which also
serves as the terminal manifold $\mathcal{M}$ for Focal Line tributaries. -/
def focalLine (μ : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ μ ∧ p.2 = Real.pi}

theorem focalLine_def (μ : ℝ) : focalLine μ = {p | 0 < p.1 ∧ p.1 ≤ μ ∧ p.2 = Real.pi} := rfl
@[simp, grind =] theorem mem_focalLine {μ : ℝ} {p : ℝ × ℝ} :
    p ∈ focalLine μ ↔ 0 < p.1 ∧ p.1 ≤ μ ∧ p.2 = Real.pi := Iff.rfl

/-- When $0 < \mu$, the antipodal target $E = (\mu, \pi)$ belongs to the Focal Line. -/
theorem antipodalPoint_mem_focalLine {μ : ℝ} (hμ : 0 < μ) : antipodalPoint μ ∈ focalLine μ :=
  ⟨hμ, le_rfl, rfl⟩

/-- The Focal Line $\mathcal{F}$ is contained in $\mathcal{R}$ whenever $\mu \le 1$. -/
theorem focalLine_subset_stateSpace {μ : ℝ} (hμ : μ ≤ 1) : focalLine μ ⊆ stateSpace :=
  fun _ ⟨hp₀, hpμ, hpθ⟩ ↦ ⟨hp₀.le, hpμ.trans hμ, hpθ ▸ Real.pi_nonneg, hpθ.le⟩

/-- The Universal Line $\mathcal{U} = \{(r, \theta) \mid 0 \le r \le 1,\, \theta = 0\}$. -/
def universalLine : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0}

theorem universalLine_def : universalLine = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0} := rfl
@[simp, grind =] theorem mem_universalLine {p : ℝ × ℝ} :
    p ∈ universalLine ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0 := Iff.rfl

/-- The Universal Line $\mathcal{U}$ is contained in the state space $\mathcal{R}$. -/
theorem universalLine_subset_stateSpace : universalLine ⊆ stateSpace :=
  fun _ ⟨hr₀, hr₁, hθ⟩ ↦ ⟨hr₀, hr₁, hθ.ge, hθ ▸ Real.pi_nonneg⟩

/-- The Universal Line terminal manifold
$\mathcal{M}_{\mathrm{UL}} = \{(r, \theta) \mid 0 < r \le 1,\, \theta = 0\}$. -/
def universalTerminalManifold : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0}

theorem universalTerminalManifold_def :
    universalTerminalManifold = {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0} := rfl
@[simp, grind =] theorem mem_universalTerminalManifold {p : ℝ × ℝ} :
    p ∈ universalTerminalManifold ↔ 0 < p.1 ∧ p.1 ≤ 1 ∧ p.2 = 0 := Iff.rfl

/-- The Universal Line terminal manifold is a subset of the Universal Line. -/
theorem universalTerminalManifold_subset_universalLine :
    universalTerminalManifold ⊆ universalLine := fun _ ⟨hr₀, hr₁, hθ⟩ ↦ ⟨hr₀.le, hr₁, hθ⟩

/-- The Universal Line terminal manifold is contained in the state space $\mathcal{R}$. -/
theorem universalTerminalManifold_subset_stateSpace :
    universalTerminalManifold ⊆ stateSpace :=
  universalTerminalManifold_subset_universalLine.trans universalLine_subset_stateSpace

/-- The partition line segment
$\mathcal{P} = \{(r, \theta) \mid 0 \le r \le 1,\, \theta = r / \mu\}$ separating Focal Line and
Universal Line tributaries. -/
def partitionLine (μ : ℝ) : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = p.1 / μ}

theorem partitionLine_def (μ : ℝ) :
    partitionLine μ = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = p.1 / μ} := rfl
@[simp, grind =] theorem mem_partitionLine {μ : ℝ} {p : ℝ × ℝ} :
    p ∈ partitionLine μ ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ p.2 = p.1 / μ := Iff.rfl

/-- The entire segment $\mathcal{P}$ over $r \in [0, 1]$ lies inside $\mathcal{R}$ when
$1 / \pi \le \mu$ (for $0 < \mu < 1 / \pi$, $\mathcal{P}$ exits $\theta = \pi$ at
$r = \mu \pi < 1$). -/
theorem partitionLine_subset_stateSpace {μ : ℝ} (hμ : 1 / Real.pi ≤ μ) :
    partitionLine μ ⊆ stateSpace := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (one_div_pos.mpr Real.pi_pos) hμ
  rintro p ⟨hr₀, hr₁, hθ⟩
  refine ⟨hr₀, hr₁, hθ ▸ div_nonneg hr₀ hμ_pos.le, ?_⟩
  rw [hθ, div_le_iff₀ hμ_pos]
  linarith [(div_le_iff₀ Real.pi_pos).mp hμ]

/-- For $\mu > 0$, $\mathcal{P} \subseteq \mathcal{R}$ holds if and only if $1 / \pi \le \mu$. -/
theorem partitionLine_subset_stateSpace_iff {μ : ℝ} (hμ : 0 < μ) :
    partitionLine μ ⊆ stateSpace ↔ 1 / Real.pi ≤ μ := by
  refine ⟨fun h ↦ ?_, partitionLine_subset_stateSpace⟩
  have hp : (1, 1 / μ) ∈ stateSpace := h ⟨zero_le_one, le_rfl, rfl⟩
  rw [div_le_iff₀ Real.pi_pos]
  have h1 : 1 / μ ≤ Real.pi := hp.2.2.2
  rwa [div_le_iff₀ hμ, mul_comm] at h1

/-- The Focal Line tributary region strictly above $\mathcal{P}$:
$\{(r, \theta) \mid 0 < r \le 1,\, r / \mu < \theta \le \pi\}$. -/
def flRegion (μ : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.1 / μ < p.2 ∧ p.2 ≤ Real.pi}

theorem flRegion_def (μ : ℝ) :
    flRegion μ = {p | 0 < p.1 ∧ p.1 ≤ 1 ∧ p.1 / μ < p.2 ∧ p.2 ≤ Real.pi} := rfl
@[simp, grind =] theorem mem_flRegion {μ : ℝ} {p : ℝ × ℝ} :
    p ∈ flRegion μ ↔ 0 < p.1 ∧ p.1 ≤ 1 ∧ p.1 / μ < p.2 ∧ p.2 ≤ Real.pi := Iff.rfl

/-- For $\mu > 0$, `flRegion μ` is contained in the state space $\mathcal{R}$. -/
theorem flRegion_subset_stateSpace {μ : ℝ} (hμ : 0 < μ) : flRegion μ ⊆ stateSpace :=
  fun _ ⟨hr₀, hr₁, hlt, hθ⟩ ↦ ⟨hr₀.le, hr₁, (div_pos hr₀ hμ).le.trans hlt.le, hθ⟩

/-- For $0 < \mu \le 1$, the Focal Line $\mathcal{F}$ lies inside `flRegion μ`. -/
theorem focalLine_subset_flRegion {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ ≤ 1) :
    focalLine μ ⊆ flRegion μ := by
  rintro p ⟨hr₀, hrμ, hθ⟩
  refine ⟨hr₀, hrμ.trans hμ₁, ?_, hθ.le⟩
  have hdiv : p.1 / μ ≤ 1 := (div_le_one hμ₀).mpr hrμ
  linarith [Real.two_le_pi]

/-- The Universal Line tributary region on or below $\mathcal{P}$ inside $\mathcal{R}$:
$\{(r, \theta) \mid 0 \le r \le 1,\, 0 \le \theta \le r / \mu,\, \theta \le \pi\}$. -/
def ulRegion (μ : ℝ) : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 / μ ∧ p.2 ≤ Real.pi}

theorem ulRegion_def (μ : ℝ) :
    ulRegion μ = {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 / μ ∧ p.2 ≤ Real.pi} := rfl
@[simp, grind =] theorem mem_ulRegion {μ : ℝ} {p : ℝ × ℝ} :
    p ∈ ulRegion μ ↔ 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ p.1 / μ ∧ p.2 ≤ Real.pi := Iff.rfl

/-- The Universal Line region is contained in the state space $\mathcal{R}$. -/
theorem ulRegion_subset_stateSpace (μ : ℝ) : ulRegion μ ⊆ stateSpace :=
  fun _ ⟨hr₀, hr₁, hθ₀, _, hθπ⟩ ↦ ⟨hr₀, hr₁, hθ₀, hθπ⟩

/-- For $\mu > 0$, the Universal Line $\mathcal{U}$ lies inside `ulRegion μ`. -/
theorem universalLine_subset_ulRegion {μ : ℝ} (hμ : 0 < μ) : universalLine ⊆ ulRegion μ :=
  fun _ ⟨hr₀, hr₁, hθ⟩ ↦ ⟨hr₀, hr₁, hθ.ge, hθ ▸ div_nonneg hr₀ hμ.le, hθ ▸ Real.pi_nonneg⟩

/-- The intersection of $\mathcal{P}$ with $\mathcal{R}$ lies in `ulRegion μ`. -/
theorem partitionLine_inter_stateSpace_subset_ulRegion (μ : ℝ) :
    partitionLine μ ∩ stateSpace ⊆ ulRegion μ :=
  fun _ ⟨⟨hr₀, hr₁, hθ⟩, ⟨_, _, hθ₀, hθπ⟩⟩ ↦ ⟨hr₀, hr₁, hθ₀, hθ.le, hθπ⟩

/-- The Focal Line region and the Universal Line region are disjoint. -/
theorem disjoint_flRegion_ulRegion (μ : ℝ) : Disjoint (flRegion μ) (ulRegion μ) :=
  Set.disjoint_left.mpr fun _ hpFL hpUL ↦ (not_le_of_gt hpFL.2.2.1) hpUL.2.2.2.1

/-- The Focal Line region is disjoint from the partition line $\mathcal{P}$. -/
theorem disjoint_flRegion_partitionLine (μ : ℝ) : Disjoint (flRegion μ) (partitionLine μ) :=
  Set.disjoint_left.mpr fun _ hpFL hpP ↦ hpFL.2.2.1.ne hpP.2.2.symm

/-- For $\mu > 0$, the non-origin state space $\{(r, \theta) \in \mathcal{R} \mid 0 < r\}$ is the
union of `flRegion μ` and the positive-radius part of `ulRegion μ`. -/
theorem stateSpace_diff_origin_eq_union {μ : ℝ} (hμ : 0 < μ) :
    {p ∈ stateSpace | 0 < p.1} = flRegion μ ∪ {p ∈ ulRegion μ | 0 < p.1} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, mem_stateSpace, mem_flRegion, mem_ulRegion]
  constructor
  · rintro ⟨⟨_, hr₁, hθ₀, hθπ⟩, hr₀⟩
    rcases lt_or_ge (p.1 / μ) p.2 with hlt | hle
    · exact Or.inl ⟨hr₀, hr₁, hlt, hθπ⟩
    · exact Or.inr ⟨⟨hr₀.le, hr₁, hθ₀, hle, hθπ⟩, hr₀⟩
  · rintro (⟨hr₀, hr₁, hlt, hθπ⟩ | ⟨⟨hr₀_le, hr₁, hθ₀, _, hθπ⟩, hr₀⟩)
    · exact ⟨⟨hr₀.le, hr₁, (div_pos hr₀ hμ).le.trans hlt.le, hθπ⟩, hr₀⟩
    · exact ⟨⟨hr₀_le, hr₁, hθ₀, hθπ⟩, hr₀⟩

/-! ### 2. Relative Polar Dynamics and Global Cartesian Kinematics -/

/-- Radial velocity $\dot{r} = \mu \cos \psi$ in relative polar coordinates. -/
noncomputable def rDot (μ ψ : ℝ) : ℝ := μ * Real.cos ψ

theorem rDot_def (μ ψ : ℝ) : rDot μ ψ = μ * Real.cos ψ := rfl
@[simp, grind =] theorem rDot_zero_left (ψ : ℝ) : rDot 0 ψ = 0 := by simp [rDot]
@[simp, grind =] theorem rDot_zero_right (μ : ℝ) : rDot μ 0 = μ := by simp [rDot]
@[simp, grind =] theorem rDot_pi (μ : ℝ) : rDot μ Real.pi = -μ := by simp [rDot]
@[simp, grind =] theorem rDot_pi_div_two (μ : ℝ) : rDot μ (Real.pi / 2) = 0 := by simp [rDot]
@[simp, grind =] theorem rDot_neg (μ ψ : ℝ) : rDot μ (-ψ) = rDot μ ψ := by simp [rDot]

/-- For $\mu \ge 0$, the radial speed satisfies $|\dot{r}| \le \mu$. -/
theorem abs_rDot_le {μ : ℝ} (hμ : 0 ≤ μ) (ψ : ℝ) : |rDot μ ψ| ≤ μ := by
  rw [rDot_def, abs_mul, abs_of_nonneg hμ]
  exact mul_le_of_le_one_right hμ (Real.abs_cos_le_one ψ)

/-- Relative angular velocity $\dot{\theta} = \frac{\mu}{r} \sin \psi - \omega$ in relative polar
coordinates. -/
noncomputable def thetaDot (μ r ψ ω : ℝ) : ℝ := (μ / r) * Real.sin ψ - ω

theorem thetaDot_def (μ r ψ ω : ℝ) : thetaDot μ r ψ ω = (μ / r) * Real.sin ψ - ω := rfl
@[simp, grind =] theorem thetaDot_zero_left (r ψ ω : ℝ) : thetaDot 0 r ψ ω = -ω := by
  simp [thetaDot]
@[simp, grind =] theorem thetaDot_zero_psi (μ r ω : ℝ) : thetaDot μ r 0 ω = -ω := by
  simp [thetaDot]
@[simp, grind =] theorem thetaDot_pi (μ r ω : ℝ) : thetaDot μ r Real.pi ω = -ω := by
  simp [thetaDot]

/-- When $\mu \ne 0$, $r \ne 0$, $\sin \psi = r / \mu$, and $\omega = 1$, $\dot{\theta} = 0$. -/
theorem thetaDot_eq_zero_of_sin_eq {μ r ψ : ℝ} (hμ : μ ≠ 0) (hr : r ≠ 0)
    (hsin : Real.sin ψ = r / μ) : thetaDot μ r ψ 1 = 0 := by
  rw [thetaDot_def, hsin]; field_simp; ring

/-- The relative polar velocity vector $(\dot{r}, \dot{\theta})$. -/
noncomputable def polarVelocity (μ r ψ ω : ℝ) : ℝ × ℝ := (rDot μ ψ, thetaDot μ r ψ ω)

theorem polarVelocity_def (μ r ψ ω : ℝ) :
    polarVelocity μ r ψ ω = (rDot μ ψ, thetaDot μ r ψ ω) := rfl
@[simp, grind =] theorem polarVelocity_fst (μ r ψ ω : ℝ) :
    (polarVelocity μ r ψ ω).1 = rDot μ ψ := rfl
@[simp, grind =] theorem polarVelocity_snd (μ r ψ ω : ℝ) :
    (polarVelocity μ r ψ ω).2 = thetaDot μ r ψ ω := rfl

/-- Forward-time relative polar trajectory predicate on `Set.uIcc t₀ t₁`: $r(t) > 0$,
$\dot{r}(t) = \mu \cos \psi(t)$, and $\dot{\theta}(t) = \frac{\mu}{r(t)} \sin \psi(t) - \omega(t)$.
-/
def IsRelativeTrajectoryOn (μ t₀ t₁ : ℝ) (r θ ψ ω : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.uIcc t₀ t₁, 0 < r t) ∧
    (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt r (rDot μ (ψ t)) t) ∧
    (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt θ (thetaDot μ (r t) (ψ t) (ω t)) t)

/-- Retrograde-time relative polar trajectory predicate on `Set.uIcc τ₀ τ₁`: $r(\tau) > 0$,
$\mathring{r}(\tau) = -\mu \cos \psi(\tau)$, and
$\mathring{\theta}(\tau) = -\left(\frac{\mu}{r(\tau)} \sin \psi(\tau) - \omega(\tau)\right)$. -/
def IsRetrogradeTrajectoryOn (μ τ₀ τ₁ : ℝ) (r θ ψ ω : ℝ → ℝ) : Prop :=
  (∀ τ ∈ Set.uIcc τ₀ τ₁, 0 < r τ) ∧
    (∀ τ ∈ Set.uIcc τ₀ τ₁, HasDerivAt r (-rDot μ (ψ τ)) τ) ∧
    (∀ τ ∈ Set.uIcc τ₀ τ₁, HasDerivAt θ (-thetaDot μ (r τ) (ψ τ) (ω τ)) τ)

section Trajectories

variable {μ t₀ t₁ s₀ s₁ T : ℝ} {r θ ψ ω : ℝ → ℝ}

theorem isRelativeTrajectoryOn_def (μ t₀ t₁ : ℝ) (r θ ψ ω : ℝ → ℝ) :
    IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω =
      ((∀ t ∈ Set.uIcc t₀ t₁, 0 < r t) ∧
        (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt r (rDot μ (ψ t)) t) ∧
        (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt θ (thetaDot μ (r t) (ψ t) (ω t)) t)) := rfl

@[simp, grind =] theorem isRelativeTrajectoryOn_iff :
    IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω ↔
      (∀ t ∈ Set.uIcc t₀ t₁, 0 < r t) ∧
        (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt r (rDot μ (ψ t)) t) ∧
        (∀ t ∈ Set.uIcc t₀ t₁, HasDerivAt θ (thetaDot μ (r t) (ψ t) (ω t)) t) := Iff.rfl

/-- Characterization of `IsRelativeTrajectoryOn` on an ordered interval $t_0 \le t_1$. -/
theorem isRelativeTrajectoryOn_iff_Icc (ht : t₀ ≤ t₁) :
    IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω ↔
      (∀ t ∈ Set.Icc t₀ t₁, 0 < r t) ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt r (rDot μ (ψ t)) t) ∧
        (∀ t ∈ Set.Icc t₀ t₁, HasDerivAt θ (thetaDot μ (r t) (ψ t) (ω t)) t) := by
  rw [isRelativeTrajectoryOn_iff, Set.uIcc_of_le ht]

theorem IsRelativeTrajectoryOn.r_pos (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    {t : ℝ} (ht : t ∈ Set.uIcc t₀ t₁) : 0 < r t := h.1 t ht
theorem IsRelativeTrajectoryOn.hasDerivAt_r (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    {t : ℝ} (ht : t ∈ Set.uIcc t₀ t₁) : HasDerivAt r (rDot μ (ψ t)) t := h.2.1 t ht
theorem IsRelativeTrajectoryOn.hasDerivAt_theta (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    {t : ℝ} (ht : t ∈ Set.uIcc t₀ t₁) : HasDerivAt θ (thetaDot μ (r t) (ψ t) (ω t)) t := h.2.2 t ht
theorem IsRelativeTrajectoryOn.continuousOn_r (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω) :
    ContinuousOn r (Set.uIcc t₀ t₁) := fun t ht ↦ (h.2.1 t ht).continuousAt.continuousWithinAt
theorem IsRelativeTrajectoryOn.continuousOn_theta (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω) :
    ContinuousOn θ (Set.uIcc t₀ t₁) := fun t ht ↦ (h.2.2 t ht).continuousAt.continuousWithinAt
theorem IsRelativeTrajectoryOn.mono (h : IsRelativeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    (hsub : Set.uIcc s₀ s₁ ⊆ Set.uIcc t₀ t₁) : IsRelativeTrajectoryOn μ s₀ s₁ r θ ψ ω :=
  ⟨fun t ht ↦ h.1 t (hsub ht), fun t ht ↦ h.2.1 t (hsub ht), fun t ht ↦ h.2.2 t (hsub ht)⟩

theorem isRetrogradeTrajectoryOn_def (μ τ₀ τ₁ : ℝ) (r θ ψ ω : ℝ → ℝ) :
    IsRetrogradeTrajectoryOn μ τ₀ τ₁ r θ ψ ω =
      ((∀ τ ∈ Set.uIcc τ₀ τ₁, 0 < r τ) ∧
        (∀ τ ∈ Set.uIcc τ₀ τ₁, HasDerivAt r (-rDot μ (ψ τ)) τ) ∧
        (∀ τ ∈ Set.uIcc τ₀ τ₁, HasDerivAt θ (-thetaDot μ (r τ) (ψ τ) (ω τ)) τ)) := rfl

@[simp, grind =] theorem isRetrogradeTrajectoryOn_iff :
    IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω ↔
      (∀ τ ∈ Set.uIcc t₀ t₁, 0 < r τ) ∧
        (∀ τ ∈ Set.uIcc t₀ t₁, HasDerivAt r (-rDot μ (ψ τ)) τ) ∧
        (∀ τ ∈ Set.uIcc t₀ t₁, HasDerivAt θ (-thetaDot μ (r τ) (ψ τ) (ω τ)) τ) := Iff.rfl

/-- Characterization of `IsRetrogradeTrajectoryOn` on an ordered interval $\tau_0 \le \tau_1$. -/
theorem isRetrogradeTrajectoryOn_iff_Icc (hτ : t₀ ≤ t₁) :
    IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω ↔
      (∀ τ ∈ Set.Icc t₀ t₁, 0 < r τ) ∧
        (∀ τ ∈ Set.Icc t₀ t₁, HasDerivAt r (-rDot μ (ψ τ)) τ) ∧
        (∀ τ ∈ Set.Icc t₀ t₁, HasDerivAt θ (-thetaDot μ (r τ) (ψ τ) (ω τ)) τ) := by
  rw [isRetrogradeTrajectoryOn_iff, Set.uIcc_of_le hτ]

theorem IsRetrogradeTrajectoryOn.r_pos (h : IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    {τ : ℝ} (hτ : τ ∈ Set.uIcc t₀ t₁) : 0 < r τ := h.1 τ hτ
theorem IsRetrogradeTrajectoryOn.hasDerivAt_r (h : IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    {τ : ℝ} (hτ : τ ∈ Set.uIcc t₀ t₁) : HasDerivAt r (-rDot μ (ψ τ)) τ := h.2.1 τ hτ
theorem IsRetrogradeTrajectoryOn.hasDerivAt_theta (h : IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    {τ : ℝ} (hτ : τ ∈ Set.uIcc t₀ t₁) :
    HasDerivAt θ (-thetaDot μ (r τ) (ψ τ) (ω τ)) τ := h.2.2 τ hτ
theorem IsRetrogradeTrajectoryOn.continuousOn_r (h : IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω) :
    ContinuousOn r (Set.uIcc t₀ t₁) := fun τ hτ ↦ (h.2.1 τ hτ).continuousAt.continuousWithinAt
theorem IsRetrogradeTrajectoryOn.continuousOn_theta (h : IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω) :
    ContinuousOn θ (Set.uIcc t₀ t₁) := fun τ hτ ↦ (h.2.2 τ hτ).continuousAt.continuousWithinAt
theorem IsRetrogradeTrajectoryOn.mono (h : IsRetrogradeTrajectoryOn μ t₀ t₁ r θ ψ ω)
    (hsub : Set.uIcc s₀ s₁ ⊆ Set.uIcc t₀ t₁) : IsRetrogradeTrajectoryOn μ s₀ s₁ r θ ψ ω :=
  ⟨fun τ hτ ↦ h.1 τ (hsub hτ), fun τ hτ ↦ h.2.1 τ (hsub hτ), fun τ hτ ↦ h.2.2 τ (hsub hτ)⟩

private lemma sub_mem_uIcc_zero {t : ℝ} (ht : t ∈ Set.uIcc 0 T) : T - t ∈ Set.uIcc 0 T := by
  rcases le_total 0 T with hT | hT
  · rw [Set.uIcc_of_le hT] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · rw [Set.uIcc_of_ge hT] at ht ⊢; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩

private lemma hasDerivAt_const_sub_id (T t : ℝ) : HasDerivAt (fun s ↦ T - s) (-1) t := by
  convert (hasDerivAt_const t T).fun_sub (hasDerivAt_id' t) using 1
  norm_num

/-- Time-reversal bridge from retrograde to forward dynamics on $[0, T]$. -/
theorem IsRetrogradeTrajectoryOn.toForward (h : IsRetrogradeTrajectoryOn μ 0 T r θ ψ ω) :
    IsRelativeTrajectoryOn μ 0 T
      (fun t ↦ r (T - t)) (fun t ↦ θ (T - t)) (fun t ↦ ψ (T - t)) (fun t ↦ ω (T - t)) := by
  refine ⟨fun t ht ↦ h.r_pos (sub_mem_uIcc_zero ht), fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hc :=
      HasDerivAt.comp t (h.hasDerivAt_r (sub_mem_uIcc_zero ht)) (hasDerivAt_const_sub_id T t)
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hc
  · have hc := HasDerivAt.comp t (h.hasDerivAt_theta (sub_mem_uIcc_zero ht))
      (hasDerivAt_const_sub_id T t)
    simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hc

/-- Time-reversal bridge from forward to retrograde dynamics on $[0, T]$. -/
theorem IsRelativeTrajectoryOn.toRetrograde (h : IsRelativeTrajectoryOn μ 0 T r θ ψ ω) :
    IsRetrogradeTrajectoryOn μ 0 T
      (fun τ ↦ r (T - τ)) (fun τ ↦ θ (T - τ)) (fun τ ↦ ψ (T - τ)) (fun τ ↦ ω (T - τ)) := by
  refine ⟨fun τ hτ ↦ h.r_pos (sub_mem_uIcc_zero hτ), fun τ hτ ↦ ?_, fun τ hτ ↦ ?_⟩
  · have hc :=
      HasDerivAt.comp τ (h.hasDerivAt_r (sub_mem_uIcc_zero hτ)) (hasDerivAt_const_sub_id T τ)
    simpa only [Function.comp_def, mul_neg, mul_one] using hc
  · have hc := HasDerivAt.comp τ (h.hasDerivAt_theta (sub_mem_uIcc_zero hτ))
      (hasDerivAt_const_sub_id T τ)
    simpa only [Function.comp_def, mul_neg, mul_one] using hc

end Trajectories

/-- Global non-rotating Cartesian coordinates $(x, y) = (r \cos(\theta + \varphi_M),
r \sin(\theta + \varphi_M))$ of $L$ when $M$ is at perimeter angle $\varphi_M$. -/
noncomputable def cartesianPos (r θ φM : ℝ) : ℝ × ℝ :=
  (r * Real.cos (θ + φM), r * Real.sin (θ + φM))

theorem cartesianPos_def (r θ φM : ℝ) :
    cartesianPos r θ φM = (r * Real.cos (θ + φM), r * Real.sin (θ + φM)) := rfl
@[simp, grind =] theorem cartesianPos_fst (r θ φM : ℝ) :
    (cartesianPos r θ φM).1 = r * Real.cos (θ + φM) := rfl
@[simp, grind =] theorem cartesianPos_snd (r θ φM : ℝ) :
    (cartesianPos r θ φM).2 = r * Real.sin (θ + φM) := rfl
@[simp, grind =] theorem cartesianPos_zero_left (θ φM : ℝ) :
    cartesianPos 0 θ φM = (0, 0) := by simp [cartesianPos]

/-- The squared Euclidean norm of `cartesianPos r θ φM` is $r^2$. -/
theorem cartesianPos_norm_sq (r θ φM : ℝ) :
    (cartesianPos r θ φM).1 ^ 2 + (cartesianPos r θ φM).2 ^ 2 = r ^ 2 := by
  have h : (r * Real.cos (θ + φM)) ^ 2 + (r * Real.sin (θ + φM)) ^ 2 =
      r ^ 2 * (Real.cos (θ + φM) ^ 2 + Real.sin (θ + φM) ^ 2) := by ring
  rw [cartesianPos_fst, cartesianPos_snd, h, Real.cos_sq_add_sin_sq, mul_one]

/-- Global Cartesian kinematics: if $\dot{r}(t) = \mu \cos \psi$,
$\dot{\theta}(t) = \frac{\mu}{r(t)} \sin \psi - \omega$, $\dot{\varphi}_M(t) = \omega$, and
$r(t) \ne 0$, then the global Cartesian position has velocity
$(\mu \cos(\theta(t) + \varphi_M(t) + \psi), \mu \sin(\theta(t) + \varphi_M(t) + \psi))$. -/
theorem hasDerivAt_cartesianPos {μ ψ ω t : ℝ} {r θ φM : ℝ → ℝ}
    (hr : HasDerivAt r (rDot μ ψ) t) (hθ : HasDerivAt θ (thetaDot μ (r t) ψ ω) t)
    (hφ : HasDerivAt φM ω t) (hrt : r t ≠ 0) :
    HasDerivAt (fun s ↦ cartesianPos (r s) (θ s) (φM s))
      (μ * Real.cos (θ t + φM t + ψ), μ * Real.sin (θ t + φM t + ψ)) t := by
  have hα : HasDerivAt (fun s ↦ θ s + φM s) ((μ / r t) * Real.sin ψ) t := by
    convert hθ.fun_add hφ using 1; rw [thetaDot_def]; ring
  have hx : HasDerivAt (fun s ↦ r s * Real.cos (θ s + φM s))
      (μ * Real.cos (θ t + φM t + ψ)) t := by
    convert hr.fun_mul hα.cos using 1; rw [rDot_def, Real.cos_add]; field_simp; ring
  have hy : HasDerivAt (fun s ↦ r s * Real.sin (θ s + φM s))
      (μ * Real.sin (θ t + φM t + ψ)) t := by
    convert hr.fun_mul hα.sin using 1; rw [rDot_def, Real.sin_add]; field_simp
  exact hx.prodMk hy

/-- The global Cartesian velocity vector has constant squared Euclidean speed $\mu^2$. -/
theorem cartesian_velocity_norm_sq (μ θ φM ψ : ℝ) :
    (μ * Real.cos (θ + φM + ψ)) ^ 2 + (μ * Real.sin (θ + φM + ψ)) ^ 2 = μ ^ 2 := by
  have h : (μ * Real.cos (θ + φM + ψ)) ^ 2 + (μ * Real.sin (θ + φM + ψ)) ^ 2 =
      μ ^ 2 * (Real.cos (θ + φM + ψ) ^ 2 + Real.sin (θ + φM + ψ) ^ 2) := by ring
  rw [h, Real.cos_sq_add_sin_sq, mul_one]

/-! ### 3. Hamiltonians and Pointwise Trigonometric / Saddle-Point Lemmas -/

private lemma two_mul_sqrt_sub_linear_trig (a b ψ : ℝ) :
    2 * Real.sqrt (a ^ 2 + b ^ 2) *
        (Real.sqrt (a ^ 2 + b ^ 2) - (a * Real.cos ψ + b * Real.sin ψ)) =
      (Real.sqrt (a ^ 2 + b ^ 2) * Real.cos ψ - a) ^ 2 +
        (Real.sqrt (a ^ 2 + b ^ 2) * Real.sin ψ - b) ^ 2 := by
  set R := Real.sqrt (a ^ 2 + b ^ 2)
  have hsq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  have htrig : Real.cos ψ ^ 2 + Real.sin ψ ^ 2 = 1 := Real.cos_sq_add_sin_sq ψ
  symm
  calc
    (R * Real.cos ψ - a) ^ 2 + (R * Real.sin ψ - b) ^ 2
        = R ^ 2 * (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) + (a ^ 2 + b ^ 2) -
            2 * R * (a * Real.cos ψ + b * Real.sin ψ) := by ring
    _ = 2 * R * (R - (a * Real.cos ψ + b * Real.sin ψ)) := by rw [htrig, ← hsq]; ring

/-- 2D Cauchy–Schwarz trigonometric upper bound:
$a \cos \psi + b \sin \psi \le \sqrt{a^2 + b^2}$. -/
theorem linear_trig_le_sqrt (a b ψ : ℝ) :
    a * Real.cos ψ + b * Real.sin ψ ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    simp [ha, hb]
  · have hpos : 0 < Real.sqrt (a ^ 2 + b ^ 2) :=
      Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab))
    have hprod : 0 ≤ 2 * Real.sqrt (a ^ 2 + b ^ 2) *
        (Real.sqrt (a ^ 2 + b ^ 2) - (a * Real.cos ψ + b * Real.sin ψ)) := by
      rw [two_mul_sqrt_sub_linear_trig]; positivity
    nlinarith

/-- 2D Cauchy–Schwarz trigonometric lower bound:
$-\sqrt{a^2 + b^2} \le a \cos \psi + b \sin \psi$. -/
theorem neg_sqrt_le_linear_trig (a b ψ : ℝ) :
    -Real.sqrt (a ^ 2 + b ^ 2) ≤ a * Real.cos ψ + b * Real.sin ψ := by
  have h := linear_trig_le_sqrt (-a) (-b) ψ
  rw [show (-a) ^ 2 + (-b) ^ 2 = a ^ 2 + b ^ 2 by ring] at h; linarith

/-- Equality condition for `linear_trig_le_sqrt` when $a^2 + b^2 \ne 0$. -/
theorem linear_trig_eq_sqrt_iff {a b ψ : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    a * Real.cos ψ + b * Real.sin ψ = Real.sqrt (a ^ 2 + b ^ 2) ↔
      Real.cos ψ = a / Real.sqrt (a ^ 2 + b ^ 2) ∧
        Real.sin ψ = b / Real.sqrt (a ^ 2 + b ^ 2) := by
  set R := Real.sqrt (a ^ 2 + b ^ 2)
  have hR_ne : R ≠ 0 := (Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hab))).ne'
  have hR_sq : R ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  constructor
  · intro heq
    have hzero : (R * Real.cos ψ - a) ^ 2 + (R * Real.sin ψ - b) ^ 2 = 0 := by
      rw [← two_mul_sqrt_sub_linear_trig, heq, sub_self, mul_zero]
    have hc : R * Real.cos ψ = a := by
      nlinarith [sq_nonneg (R * Real.cos ψ - a), sq_nonneg (R * Real.sin ψ - b)]
    have hs : R * Real.sin ψ = b := by
      nlinarith [sq_nonneg (R * Real.cos ψ - a), sq_nonneg (R * Real.sin ψ - b)]
    exact ⟨eq_div_of_mul_eq hR_ne (mul_comm R _ ▸ hc), eq_div_of_mul_eq hR_ne (mul_comm R _ ▸ hs)⟩
  · rintro ⟨hc, hs⟩
    rw [hc, hs]
    calc
      a * (a / R) + b * (b / R) = (a ^ 2 + b ^ 2) / R := by ring
      _ = R := by rw [← hR_sq]; field_simp

/-- Equality condition for `neg_sqrt_le_linear_trig` when $a^2 + b^2 \ne 0$. -/
theorem linear_trig_eq_neg_sqrt_iff {a b ψ : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0) :
    a * Real.cos ψ + b * Real.sin ψ = -Real.sqrt (a ^ 2 + b ^ 2) ↔
      Real.cos ψ = -a / Real.sqrt (a ^ 2 + b ^ 2) ∧
        Real.sin ψ = -b / Real.sqrt (a ^ 2 + b ^ 2) := by
  have hab' : (-a) ^ 2 + (-b) ^ 2 ≠ 0 := by convert hab using 1; ring
  have hiff := linear_trig_eq_sqrt_iff (ψ := ψ) hab'
  rw [show (-a) ^ 2 + (-b) ^ 2 = a ^ 2 + b ^ 2 by ring] at hiff
  refine ⟨fun h ↦ hiff.mp (by linarith), fun h ↦ by linarith [hiff.mpr h]⟩

/-- Every unit vector $(c, s)$ with $c^2 + s^2 = 1$ is realized as $(\cos \psi, \sin \psi)$ for
some admissible heading $\psi \in [-\pi, \pi]$. -/
theorem exists_psi_mem_admissiblePsi_of_sq_add_sq_eq_one {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    ∃ ψ ∈ admissiblePsi, Real.cos ψ = c ∧ Real.sin ψ = s := by
  have hc_lo : -1 ≤ c := by nlinarith [sq_nonneg s, sq_nonneg (c + 1)]
  have hc_hi : c ≤ 1 := by nlinarith [sq_nonneg s, sq_nonneg (c - 1)]
  have hsin_arccos : Real.sin (Real.arccos c) = |s| := by
    rw [Real.sin_arccos, show 1 - c ^ 2 = s ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases le_total 0 s with hs | hs
  · refine ⟨Real.arccos c, arccos_mem_admissiblePsi c, Real.cos_arccos hc_lo hc_hi, ?_⟩
    rw [hsin_arccos, abs_of_nonneg hs]
  · refine ⟨-Real.arccos c, neg_mem_admissiblePsi (arccos_mem_admissiblePsi c), ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hc_lo hc_hi]
    · rw [Real.sin_neg, hsin_arccos, abs_of_nonpos hs, neg_neg]

private lemma exists_psi_div_sqrt {a b r : ℝ} (hr : r ≠ 0) (hdenom : a ^ 2 + b ^ 2 / r ^ 2 ≠ 0) :
    ∃ ψ ∈ admissiblePsi,
      Real.cos ψ = a / Real.sqrt (a ^ 2 + b ^ 2 / r ^ 2) ∧
        Real.sin ψ = b / (r * Real.sqrt (a ^ 2 + b ^ 2 / r ^ 2)) := by
  set S := Real.sqrt (a ^ 2 + b ^ 2 / r ^ 2)
  have hpos : 0 < a ^ 2 + b ^ 2 / r ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hdenom)
  have hS_ne : S ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hS_sq : S ^ 2 = a ^ 2 + b ^ 2 / r ^ 2 := Real.sq_sqrt hpos.le
  have hunit : (a / S) ^ 2 + (b / (r * S)) ^ 2 = 1 := by
    calc
      (a / S) ^ 2 + (b / (r * S)) ^ 2 = (a ^ 2 + b ^ 2 / r ^ 2) / S ^ 2 := by field_simp
      _ = 1 := by rw [hS_sq]; exact div_self hdenom
  exact exists_psi_mem_admissiblePsi_of_sq_add_sq_eq_one hunit

/-- Attainment of the maximum $\sqrt{a^2 + b^2}$ of $a \cos \psi + b \sin \psi$ on $[-\pi, \pi]$. -/
theorem exists_max_linear_trig_on_admissiblePsi (a b : ℝ) :
    ∃ ψ ∈ admissiblePsi, a * Real.cos ψ + b * Real.sin ψ = Real.sqrt (a ^ 2 + b ^ 2) := by
  by_cases hab : a ^ 2 + b ^ 2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact ⟨0, zero_mem_admissiblePsi, by simp [ha, hb]⟩
  · have hab' : a ^ 2 + b ^ 2 / (1 : ℝ) ^ 2 ≠ 0 := by simpa using hab
    obtain ⟨ψ, hψ, hc, hs⟩ := exists_psi_div_sqrt one_ne_zero hab'
    simp only [one_pow, div_one, one_mul] at hc hs
    exact ⟨ψ, hψ, (linear_trig_eq_sqrt_iff hab).mpr ⟨hc, hs⟩⟩

/-- Attainment of the minimum $-\sqrt{a^2 + b^2}$ of $a \cos \psi + b \sin \psi$ on
$[-\pi, \pi]$. -/
theorem exists_min_linear_trig_on_admissiblePsi (a b : ℝ) :
    ∃ ψ ∈ admissiblePsi, a * Real.cos ψ + b * Real.sin ψ = -Real.sqrt (a ^ 2 + b ^ 2) := by
  obtain ⟨ψ, hψ, heq⟩ := exists_max_linear_trig_on_admissiblePsi (-a) (-b)
  rw [show (-a) ^ 2 + (-b) ^ 2 = a ^ 2 + b ^ 2 by ring] at heq
  exact ⟨ψ, hψ, by linarith⟩

/-- Hamiltonian for the classical terminal-separation game:
$\mathscr{H} = \lambda_r \mu \cos \psi + \lambda_\theta ((\mu / r) \sin \psi - \omega)$. -/
noncomputable def classicalHamiltonian (μ r lamR lamTheta ψ ω : ℝ) : ℝ :=
  lamR * (μ * Real.cos ψ) + lamTheta * ((μ / r) * Real.sin ψ - ω)

theorem classicalHamiltonian_def (μ r lamR lamTheta ψ ω : ℝ) :
    classicalHamiltonian μ r lamR lamTheta ψ ω =
      lamR * (μ * Real.cos ψ) + lamTheta * ((μ / r) * Real.sin ψ - ω) := rfl

theorem classicalHamiltonian_eq_pairing (μ r lamR lamTheta ψ ω : ℝ) :
    classicalHamiltonian μ r lamR lamTheta ψ ω =
      lamR * rDot μ ψ + lamTheta * thetaDot μ r ψ ω := rfl

theorem classicalHamiltonian_eq_linear_trig (μ r lamR lamTheta ψ ω : ℝ) :
    classicalHamiltonian μ r lamR lamTheta ψ ω =
      μ * (lamR * Real.cos ψ + (lamTheta / r) * Real.sin ψ) - lamTheta * ω := by
  rw [classicalHamiltonian_def]; ring

@[simp, grind =] theorem classicalHamiltonian_zero_lambdaTheta (μ r lamR ψ ω : ℝ) :
    classicalHamiltonian μ r lamR 0 ψ ω = lamR * (μ * Real.cos ψ) := by
  simp [classicalHamiltonian]

/-- Pointwise upper bound on `classicalHamiltonian` over $L$'s heading $\psi$ when $\mu \ge 0$. -/
theorem classicalHamiltonian_le {μ : ℝ} (hμ : 0 ≤ μ) (r lamR lamTheta ψ ω : ℝ) :
    classicalHamiltonian μ r lamR lamTheta ψ ω ≤
      μ * Real.sqrt (lamR ^ 2 + lamTheta ^ 2 / r ^ 2) - lamTheta * ω := by
  rw [classicalHamiltonian_eq_linear_trig]
  have htrig := linear_trig_le_sqrt lamR (lamTheta / r) ψ
  rw [div_pow] at htrig
  linarith [mul_le_mul_of_nonneg_left htrig hμ]

/-- Characterization of $L$'s maximizing heading $\psi^*$ for `classicalHamiltonian` at
$\lambda_\theta = 1$ when $\mu > 0$ and $r \ne 0$. -/
theorem classicalHamiltonian_eq_max_psi_iff {μ r : ℝ} (hμ : 0 < μ) (hr : r ≠ 0)
    (lamR ψ ω : ℝ) :
    classicalHamiltonian μ r lamR 1 ψ ω = μ * Real.sqrt (lamR ^ 2 + 1 / r ^ 2) - ω ↔
      Real.cos ψ = lamR / Real.sqrt (lamR ^ 2 + 1 / r ^ 2) ∧
        Real.sin ψ = 1 / (r * Real.sqrt (lamR ^ 2 + 1 / r ^ 2)) := by
  have hdenom : lamR ^ 2 + (1 / r) ^ 2 ≠ 0 := by positivity
  rw [classicalHamiltonian_eq_linear_trig, one_mul]
  have hiff := linear_trig_eq_sqrt_iff (ψ := ψ) hdenom
  rw [one_div_pow, div_div] at hiff
  exact ⟨fun h ↦ hiff.mp (by nlinarith), fun h ↦ by rw [hiff.mpr h]⟩

/-- Pointwise lower bound on `classicalHamiltonian` over $\omega \in [-1, 1]$ when
$\lambda_\theta \ge 0$: the minimum is achieved at $\omega^* = 1$. -/
theorem classicalHamiltonian_one_le_of_mem_admissibleOmega {lamTheta ω : ℝ}
    (hlamTheta : 0 ≤ lamTheta) (hω : ω ∈ admissibleOmega) (μ r lamR ψ : ℝ) :
    classicalHamiltonian μ r lamR lamTheta ψ 1 ≤ classicalHamiltonian μ r lamR lamTheta ψ ω := by
  rw [classicalHamiltonian_def, classicalHamiltonian_def]; nlinarith [hω.2]

/-- Strict uniqueness of $M$'s minimizing control $\omega^* = 1$ on $[-1, 1]$ when
$\lambda_\theta > 0$. -/
theorem classicalHamiltonian_eq_at_one_iff {lamTheta ω : ℝ} (hlamTheta : 0 < lamTheta)
    (hω : ω ∈ admissibleOmega) (μ r lamR ψ : ℝ) :
    classicalHamiltonian μ r lamR lamTheta ψ ω =
      classicalHamiltonian μ r lamR lamTheta ψ 1 ↔ ω = 1 := by
  rw [classicalHamiltonian_def, classicalHamiltonian_def]
  exact ⟨fun h ↦ by nlinarith [hω.2], fun h ↦ by rw [h]⟩

/-- Value of `classicalHamiltonian` at $\lambda_\theta = 1$, $\omega^* = 1$, and a maximizing
heading $\psi^*$. -/
theorem classicalHamiltonian_at_saddle {r lamR ψStar : ℝ} (hr : r ≠ 0)
    (hcos : Real.cos ψStar = lamR / Real.sqrt (lamR ^ 2 + 1 / r ^ 2))
    (hsin : Real.sin ψStar = 1 / (r * Real.sqrt (lamR ^ 2 + 1 / r ^ 2))) (μ : ℝ) :
    classicalHamiltonian μ r lamR 1 ψStar 1 = μ * Real.sqrt (lamR ^ 2 + 1 / r ^ 2) - 1 := by
  have hdenom : lamR ^ 2 + (1 / r) ^ 2 ≠ 0 := by positivity
  have hiff := linear_trig_eq_sqrt_iff (ψ := ψStar) hdenom
  rw [one_div_pow, div_div] at hiff
  rw [classicalHamiltonian_eq_linear_trig, hiff.mpr ⟨hcos, hsin⟩, mul_one]

/-- Pointwise saddle-point inequality for `classicalHamiltonian` at $\lambda_\theta = 1$:
$\mathscr{H}(\psi, 1) \le \mathscr{H}(\psi^*, 1) \le \mathscr{H}(\psi^*, \omega)$ for all
$\psi \in \mathbb{R}$ and all $\omega \in [-1, 1]$. -/
theorem classicalHamiltonian_saddle {μ r lamR ψStar ψ ω : ℝ} (hμ : 0 ≤ μ) (hr : r ≠ 0)
    (hcos : Real.cos ψStar = lamR / Real.sqrt (lamR ^ 2 + 1 / r ^ 2))
    (hsin : Real.sin ψStar = 1 / (r * Real.sqrt (lamR ^ 2 + 1 / r ^ 2)))
    (hω : ω ∈ admissibleOmega) :
    classicalHamiltonian μ r lamR 1 ψ 1 ≤ classicalHamiltonian μ r lamR 1 ψStar 1 ∧
      classicalHamiltonian μ r lamR 1 ψStar 1 ≤ classicalHamiltonian μ r lamR 1 ψStar ω := by
  refine ⟨?_, classicalHamiltonian_one_le_of_mem_admissibleOmega zero_le_one hω μ r lamR ψStar⟩
  rw [classicalHamiltonian_at_saddle hr hcos hsin μ]
  simpa using classicalHamiltonian_le hμ r lamR 1 ψ 1

/-- Existence of an admissible maximizing heading $\psi^* \in [-\pi, \pi]$ for
`classicalHamiltonian` whenever $r \ne 0$. -/
theorem exists_classicalHamiltonian_saddle_psi {r : ℝ} (hr : r ≠ 0) (lamR : ℝ) :
    ∃ ψStar ∈ admissiblePsi,
      Real.cos ψStar = lamR / Real.sqrt (lamR ^ 2 + 1 / r ^ 2) ∧
        Real.sin ψStar = 1 / (r * Real.sqrt (lamR ^ 2 + 1 / r ^ 2)) := by
  have hdenom : lamR ^ 2 + (1 : ℝ) ^ 2 / r ^ 2 ≠ 0 := by positivity
  simpa only [one_pow] using exists_psi_div_sqrt hr hdenom

/-- Hamiltonian for the auxiliary min-max time game to reach the antipodal point:
$\mathscr{H} = \lambda_r \mu \cos \psi + \lambda_\theta ((\mu / r) \sin \psi - \omega) + 1$. -/
noncomputable def minTimeHamiltonian (μ r lamR lamTheta ψ ω : ℝ) : ℝ :=
  lamR * (μ * Real.cos ψ) + lamTheta * ((μ / r) * Real.sin ψ - ω) + 1

theorem minTimeHamiltonian_def (μ r lamR lamTheta ψ ω : ℝ) :
    minTimeHamiltonian μ r lamR lamTheta ψ ω =
      lamR * (μ * Real.cos ψ) + lamTheta * ((μ / r) * Real.sin ψ - ω) + 1 := rfl

theorem minTimeHamiltonian_eq_classicalHamiltonian_add_one (μ r lamR lamTheta ψ ω : ℝ) :
    minTimeHamiltonian μ r lamR lamTheta ψ ω =
      classicalHamiltonian μ r lamR lamTheta ψ ω + 1 := rfl

theorem minTimeHamiltonian_eq_pairing_add_one (μ r lamR lamTheta ψ ω : ℝ) :
    minTimeHamiltonian μ r lamR lamTheta ψ ω =
      lamR * rDot μ ψ + lamTheta * thetaDot μ r ψ ω + 1 := rfl

theorem minTimeHamiltonian_eq_linear_trig (μ r lamR lamTheta ψ ω : ℝ) :
    minTimeHamiltonian μ r lamR lamTheta ψ ω =
      μ * (lamR * Real.cos ψ + (lamTheta / r) * Real.sin ψ) - lamTheta * ω + 1 := by
  rw [minTimeHamiltonian_def]; ring

@[simp, grind =] theorem minTimeHamiltonian_zero_lambdaTheta (μ r lamR ψ ω : ℝ) :
    minTimeHamiltonian μ r lamR 0 ψ ω = lamR * (μ * Real.cos ψ) + 1 := by
  simp [minTimeHamiltonian]

/-- Nonvanishing of $\lambda_r^2 + \nu^2 / r^2$ when $r \ne 0$ and $(\lambda_r, \nu) \ne (0, 0)$. -/
theorem sq_add_div_sq_ne_zero {lamR ν r : ℝ} (hr : r ≠ 0) (h : lamR ≠ 0 ∨ ν ≠ 0) :
    lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0 := by
  rcases h with hlam | hν
  · positivity
  · have hpos : 0 < ν ^ 2 / r ^ 2 := div_pos (sq_pos_of_ne_zero hν) (sq_pos_of_ne_zero hr)
    linarith [sq_nonneg lamR]

private lemma minTime_linear_trig_eq_neg_sqrt_iff {r lamR ν ψ : ℝ}
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0) :
    lamR * Real.cos ψ + (ν / r) * Real.sin ψ = -Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) ↔
      Real.cos ψ = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) ∧
        Real.sin ψ = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)) := by
  have hdenom' : lamR ^ 2 + (ν / r) ^ 2 ≠ 0 := by rwa [div_pow]
  have hiff := linear_trig_eq_neg_sqrt_iff (ψ := ψ) hdenom'
  rw [div_pow] at hiff
  have hdiv : -(ν / r) / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) =
      -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)) := by ring
  rwa [hdiv] at hiff

/-- Pointwise lower bound on `minTimeHamiltonian` over $L$'s heading $\psi$ when $\mu \ge 0$. -/
theorem minTimeHamiltonian_ge {μ : ℝ} (hμ : 0 ≤ μ) (r lamR ν ψ ω : ℝ) :
    -μ * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) - ν * ω + 1 ≤
      minTimeHamiltonian μ r lamR ν ψ ω := by
  rw [minTimeHamiltonian_eq_linear_trig]
  have htrig := neg_sqrt_le_linear_trig lamR (ν / r) ψ
  rw [div_pow] at htrig
  linarith [mul_le_mul_of_nonneg_left htrig hμ]

/-- Characterization of $L$'s minimizing heading $\psi^*$ for `minTimeHamiltonian` when $\mu > 0$
and $\lambda_r^2 + \nu^2 / r^2 \ne 0$. -/
theorem minTimeHamiltonian_eq_min_psi_iff {μ r lamR ν : ℝ} (hμ : 0 < μ)
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0) (ψ ω : ℝ) :
    minTimeHamiltonian μ r lamR ν ψ ω =
        -μ * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) - ν * ω + 1 ↔
      Real.cos ψ = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) ∧
        Real.sin ψ = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)) := by
  have hiff := minTime_linear_trig_eq_neg_sqrt_iff (ψ := ψ) hdenom
  rw [minTimeHamiltonian_eq_linear_trig]
  exact ⟨fun h ↦ hiff.mp (by nlinarith), fun h ↦ by rw [hiff.mpr h]; ring⟩

private lemma neg_mul_neg_sign (ν : ℝ) : -ν * (-Real.sign ν) = |ν| := by
  obtain hn | rfl | hp := lt_trichotomy ν 0
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring

/-- Pointwise maximization of `minTimeHamiltonian` over $\omega \in [-1, 1]$ at
$\omega^* = -\mathrm{sign}(\nu)$. -/
theorem minTimeHamiltonian_le_at_neg_sign {ω : ℝ} (hω : ω ∈ admissibleOmega)
    (μ r lamR ν ψ : ℝ) :
    minTimeHamiltonian μ r lamR ν ψ ω ≤
      minTimeHamiltonian μ r lamR ν ψ (-Real.sign ν) := by
  rw [minTimeHamiltonian_eq_linear_trig, minTimeHamiltonian_eq_linear_trig]
  have h1 : -ν * ω ≤ |(-ν) * ω| := le_abs_self _
  rw [abs_mul, abs_neg] at h1
  have h2 : |ν| * |ω| ≤ |ν| * 1 :=
    mul_le_mul_of_nonneg_left (abs_le_one_iff_mem_admissibleOmega.mpr hω) (abs_nonneg ν)
  linarith [neg_mul_neg_sign ν]

/-- Strict uniqueness of $M$'s maximizing control $\omega^* = -\mathrm{sign}(\nu)$ on $[-1, 1]$
when $\nu \ne 0$. -/
theorem minTimeHamiltonian_eq_at_neg_sign_iff {ν ω : ℝ} (hν : ν ≠ 0)
    (hω : ω ∈ admissibleOmega) (μ r lamR ψ : ℝ) :
    minTimeHamiltonian μ r lamR ν ψ ω =
      minTimeHamiltonian μ r lamR ν ψ (-Real.sign ν) ↔ ω = -Real.sign ν := by
  rw [minTimeHamiltonian_eq_linear_trig, minTimeHamiltonian_eq_linear_trig]
  rcases hν.lt_or_gt with hn | hp
  · rw [Real.sign_of_neg hn, neg_neg]; exact ⟨fun h ↦ by nlinarith [hω.2], fun h ↦ by rw [h]⟩
  · rw [Real.sign_of_pos hp]; exact ⟨fun h ↦ by nlinarith [hω.1], fun h ↦ by rw [h]⟩

/-- When $\nu \le 0$, $M$'s control $\omega^* = 1$ maximizes `minTimeHamiltonian` over all
$\omega \in [-1, 1]$. -/
theorem minTimeHamiltonian_le_at_one {ν ω : ℝ} (hν : ν ≤ 0) (hω : ω ∈ admissibleOmega)
    (μ r lamR ψ : ℝ) :
    minTimeHamiltonian μ r lamR ν ψ ω ≤ minTimeHamiltonian μ r lamR ν ψ 1 := by
  rw [minTimeHamiltonian_def, minTimeHamiltonian_def]; nlinarith [hω.2]

/-- When $\nu < 0$, $\omega^* = 1$ is the unique maximizer of `minTimeHamiltonian` on $[-1, 1]$. -/
theorem minTimeHamiltonian_eq_at_one_iff {ν ω : ℝ} (hν : ν < 0) (hω : ω ∈ admissibleOmega)
    (μ r lamR ψ : ℝ) :
    minTimeHamiltonian μ r lamR ν ψ ω = minTimeHamiltonian μ r lamR ν ψ 1 ↔ ω = 1 := by
  have h := minTimeHamiltonian_eq_at_neg_sign_iff hν.ne hω μ r lamR ψ
  rwa [Real.sign_of_neg hν, neg_neg] at h

/-- Value of `minTimeHamiltonian` at the saddle controls $(\psi^*, -\mathrm{sign}(\nu))$. -/
theorem minTimeHamiltonian_at_saddle {r lamR ν ψStar : ℝ}
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0)
    (hcos : Real.cos ψStar = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2))
    (hsin : Real.sin ψStar = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2))) (μ : ℝ) :
    minTimeHamiltonian μ r lamR ν ψStar (-Real.sign ν) =
      -μ * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) + |ν| + 1 := by
  rw [minTimeHamiltonian_eq_linear_trig,
    (minTime_linear_trig_eq_neg_sqrt_iff hdenom).mpr ⟨hcos, hsin⟩]
  linarith [neg_mul_neg_sign ν]

/-- Pointwise saddle-point inequality for `minTimeHamiltonian` at $(\psi^*, -\mathrm{sign}(\nu))$:
$\mathscr{H}(\psi^*, \omega) \le \mathscr{H}(\psi^*, -\mathrm{sign}(\nu)) \le
\mathscr{H}(\psi, -\mathrm{sign}(\nu))$ for all $\psi \in \mathbb{R}$ and $\omega \in [-1, 1]$. -/
theorem minTimeHamiltonian_saddle {μ r lamR ν ψStar ψ ω : ℝ} (hμ : 0 ≤ μ)
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0)
    (hcos : Real.cos ψStar = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2))
    (hsin : Real.sin ψStar = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)))
    (hω : ω ∈ admissibleOmega) :
    minTimeHamiltonian μ r lamR ν ψStar ω ≤
        minTimeHamiltonian μ r lamR ν ψStar (-Real.sign ν) ∧
      minTimeHamiltonian μ r lamR ν ψStar (-Real.sign ν) ≤
        minTimeHamiltonian μ r lamR ν ψ (-Real.sign ν) := by
  refine ⟨minTimeHamiltonian_le_at_neg_sign hω μ r lamR ν ψStar, ?_⟩
  rw [minTimeHamiltonian_at_saddle hdenom hcos hsin μ]
  linarith [minTimeHamiltonian_ge hμ r lamR ν ψ (-Real.sign ν), neg_mul_neg_sign ν]

/-- Value of `minTimeHamiltonian` at $(\psi^*, 1)$:
$\mathscr{H}(\psi^*, 1) = -\mu \sqrt{\lambda_r^2 + \nu^2 / r^2} - \nu + 1$. -/
theorem minTimeHamiltonian_at_saddle_one {r lamR ν ψStar : ℝ}
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0)
    (hcos : Real.cos ψStar = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2))
    (hsin : Real.sin ψStar = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2))) (μ : ℝ) :
    minTimeHamiltonian μ r lamR ν ψStar 1 =
      -μ * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) - ν + 1 := by
  rw [minTimeHamiltonian_eq_linear_trig,
    (minTime_linear_trig_eq_neg_sqrt_iff hdenom).mpr ⟨hcos, hsin⟩]; ring

/-- Pointwise saddle-point inequality for `minTimeHamiltonian` at $(\psi^*, 1)$ when $\nu \le 0$:
$\mathscr{H}(\psi^*, \omega) \le \mathscr{H}(\psi^*, 1) \le \mathscr{H}(\psi, 1)$ for all
$\psi \in \mathbb{R}$ and all $\omega \in [-1, 1]$. -/
theorem minTimeHamiltonian_saddle_one {μ r lamR ν ψStar ψ ω : ℝ} (hμ : 0 ≤ μ) (hν : ν ≤ 0)
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0)
    (hcos : Real.cos ψStar = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2))
    (hsin : Real.sin ψStar = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)))
    (hω : ω ∈ admissibleOmega) :
    minTimeHamiltonian μ r lamR ν ψStar ω ≤ minTimeHamiltonian μ r lamR ν ψStar 1 ∧
      minTimeHamiltonian μ r lamR ν ψStar 1 ≤ minTimeHamiltonian μ r lamR ν ψ 1 := by
  refine ⟨minTimeHamiltonian_le_at_one hν hω μ r lamR ψStar, ?_⟩
  rw [minTimeHamiltonian_at_saddle_one hdenom hcos hsin μ]
  simpa using minTimeHamiltonian_ge hμ r lamR ν ψ 1

/-- Existence of an admissible minimizing heading $\psi^* \in [-\pi, \pi]$ for
`minTimeHamiltonian` whenever $r \ne 0$ and $\lambda_r^2 + \nu^2 / r^2 \ne 0$. -/
theorem exists_minTimeHamiltonian_saddle_psi {r lamR ν : ℝ} (hr : r ≠ 0)
    (hdenom : lamR ^ 2 + ν ^ 2 / r ^ 2 ≠ 0) :
    ∃ ψStar ∈ admissiblePsi,
      Real.cos ψStar = -lamR / Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) ∧
        Real.sin ψStar = -ν / (r * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2)) := by
  have hdenom' : (-lamR) ^ 2 + (-ν) ^ 2 / r ^ 2 ≠ 0 := by simpa only [neg_sq] using hdenom
  simpa only [neg_sq] using exists_psi_div_sqrt hr hdenom'

/-- Denominator reduction from the vanishing of the saddle Hamiltonian at $\omega = 1$: when
$\mu \ne 0$, $-\mu \sqrt{\lambda_r^2 + \nu^2 / r^2} - \nu + 1 = 0 \iff
\sqrt{\lambda_r^2 + \nu^2 / r^2} = (1 - \nu) / \mu$. -/
theorem minTimeHamiltonian_saddle_one_eq_zero_iff {μ r lamR ν : ℝ} (hμ : μ ≠ 0) :
    -μ * Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) - ν + 1 = 0 ↔
      Real.sqrt (lamR ^ 2 + ν ^ 2 / r ^ 2) = (1 - ν) / μ := by
  refine ⟨fun h ↦ eq_div_of_mul_eq hμ (by linarith), fun h ↦ ?_⟩
  rw [h]; field_simp; ring

end Papers.arxiv_2401_14994

end

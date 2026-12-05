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

public import Papers.arxiv_2401_09222.Defs
public import Papers.arxiv_2401_09222.LambdaMax

import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Comparison Between Local Trajectory Variation Exponent (LTVE) and FTLE

Formalizes Sections 3.1 and 3.2 (`content.tex:105-118, 148-183`) of Tsai and Leung,
*Local Trajectory Variation Exponent (LTVE) for Visualizing Dynamical Systems*
(`arXiv:2401.09222`):

1. **Attainment and basic properties of LTV and LTVE** (`content.tex:108-118`): nonnegativity,
   vanishing for constant trajectory fields, domain monotonicity, and attainment on closed
   domains $\Omega \subseteq \mathbb{R}^n$ via compactness of
   $\mathcal{B}^\Omega_\delta(\mathbf{x})$.
2. **LTVE vs. FTLE Comparison Theorem** (`content.tex:148-178`, `\label{Eqn:LTVEvsFTLE}`):
   the Euclidean $l^2$ metric `twoPointL2Dist` on $2$-trajectories, the inner-product expansion
   of $\|f(\mathbf{x} + \delta\mathbf{u}) - f(\mathbf{x}) - \delta\mathbf{u}\|^2$, two-sided
   comparison bounds between `ltv` and `ftleDisplacementProxy`, the logarithmic error bound
   $$|\mathrm{LTVE}(\mathbf{x}; \delta, T) - \sigma_0^T(\mathbf{x})| \le
     \frac{1}{|T|}\max\left\{\ln\left(1 + \frac{1}{\sqrt{\eta_*}}\right),
     \ln\left(1 + \frac{1}{\sqrt{\lambda_*}}\right)\right\},$$
   and the small-$\delta$ ($\delta \to 0^+$) asymptotic convergence of the finite-difference FTLE
   proxy to $\sigma_0^T(\mathbf{x})$ on the interior of $\Omega$.

## Source correspondence

- `content.tex`:
  Section 3.1 (`content.tex:105-118`) and Section 3.2 (`content.tex:148-183`,
  `\label{Eqn:LTVEvsFTLE}`).
-/

public section

open Set Filter Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2401_09222

/-! ### 1. Basic Properties & Attainment of LTV and LTVE -/

section LtvProperties

/-- Nonnegativity $\mathrm{LTV}(\mathbf{x}; \delta, T) \ge 0$ for any trajectory metric $d$. -/
theorem ltv_nonneg {E Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Φ → Φ → ℝ} (hd : IsTrajectoryMetric d) (Γ : E → Φ) (Ω : Set E) (δ : ℝ) (x : E)
    (hne : (sphereNeighborhood Ω δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω δ x)) :
    0 ≤ ltv d Γ Ω δ x := by
  rw [ltv_def]
  obtain ⟨u, hu⟩ := hne
  exact le_trans (hd.nonneg _ _) (le_csSup hbdd ⟨u, hu, rfl⟩)

/-- A trajectory field $\Gamma$ constant on $\Omega$ has zero local trajectory variation. -/
theorem ltv_eq_zero_of_const {E Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {d : Φ → Φ → ℝ} (hd : IsTrajectoryMetric d) {Γ : E → Φ} {Ω : Set E} {δ : ℝ} {x : E}
    (hconst : ∀ y ∈ Ω, Γ y = Γ x)
    (hne : (sphereNeighborhood Ω δ x).Nonempty) :
    ltv d Γ Ω δ x = 0 := by
  rw [ltv_def]
  obtain ⟨u₀, hu₀⟩ := hne
  have hmem0 : d (Γ (x + δ • u₀)) (Γ x) = 0 := by
    rw [hconst _ ((mem_sphereNeighborhood_iff _ _ _ _).mp hu₀).2, hd.self]
  refine le_antisymm (csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_) ?_
  · rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [hconst _ ((mem_sphereNeighborhood_iff _ _ _ _).mp hu).2, hd.self]
  · rw [← hmem0]
    refine le_csSup ⟨0, ?_⟩ ⟨u₀, hu₀, rfl⟩
    rintro _ ⟨u, hu, rfl⟩
    dsimp only
    rw [hconst _ ((mem_sphereNeighborhood_iff _ _ _ _).mp hu).2, hd.self]

/-- Domain monotonicity of `ltv`: enlarging $\Omega_1 \subseteq \Omega_2$ increases `ltv`. -/
theorem ltv_mono_domain {E Φ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : Φ → Φ → ℝ) (Γ : E → Φ) {Ω₁ Ω₂ : Set E} (hΩ : Ω₁ ⊆ Ω₂) (δ : ℝ) (x : E)
    (hne : (sphereNeighborhood Ω₁ δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ d (Γ (x + δ • u)) (Γ x)) '' sphereNeighborhood Ω₂ δ x)) :
    ltv d Γ Ω₁ δ x ≤ ltv d Γ Ω₂ δ x := by
  rw [ltv_def, ltv_def]
  obtain ⟨u₀, hu₀⟩ := hne
  refine csSup_le_csSup hbdd ⟨_, u₀, hu₀, rfl⟩ (image_mono ?_)
  intro u hu
  rw [mem_sphereNeighborhood_iff] at hu ⊢
  exact ⟨hu.1, hΩ hu.2⟩

/-- Compactness of the $\delta$-sphere neighborhood $\mathcal{B}^\Omega_\delta(\mathbf{x})$ in
$\mathbb{R}^n$ whenever $\Omega$ is closed. -/
theorem isCompact_sphereNeighborhood {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    (δ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsCompact (sphereNeighborhood Ω δ x) := by
  have heq : sphereNeighborhood Ω δ x =
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ∩ (fun u ↦ x + δ • u) ⁻¹' Ω := by
    ext u
    simp only [mem_inter_iff, mem_sphereNeighborhood_iff, mem_sphere_zero_iff_norm, mem_preimage]
  rw [heq]
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).inter_right ?_
  exact hΩ.preimage (Continuous.add continuous_const (Continuous.const_smul continuous_id δ))

/-- Attainment of `ltv` on a closed domain $\Omega \subseteq \mathbb{R}^n$ (`content.tex:111`):
when $\Omega$ is closed, $\mathcal{B}^\Omega_\delta(\mathbf{x})$ is nonempty, and
$\mathbf{u} \mapsto d(\Gamma(\mathbf{x} + \delta\mathbf{u}), \Gamma(\mathbf{x}))$ is continuous on
$\mathcal{B}^\Omega_\delta(\mathbf{x})$, the supremum is attained at some
$\mathbf{u} \in \mathcal{B}^\Omega_\delta(\mathbf{x})$. -/
theorem ltv_attained {n : ℕ} {Φ : Type*}
    (d : Φ → Φ → ℝ) (Γ : EuclideanSpace ℝ (Fin n) → Φ)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsClosed Ω)
    {δ : ℝ} (x : EuclideanSpace ℝ (Fin n))
    (hne : (sphereNeighborhood Ω δ x).Nonempty)
    (hcont : ContinuousOn (fun u ↦ d (Γ (x + δ • u)) (Γ x)) (sphereNeighborhood Ω δ x)) :
    ∃ u ∈ sphereNeighborhood Ω δ x, ltv d Γ Ω δ x = d (Γ (x + δ • u)) (Γ x) := by
  obtain ⟨u, hu, hu_max⟩ := (isCompact_sphereNeighborhood hΩ δ x).exists_isMaxOn hne hcont
  refine ⟨u, hu, ?_⟩
  rw [ltv_def]
  refine le_antisymm (csSup_le ⟨_, u, hu, rfl⟩ (forall_mem_image.mpr hu_max)) ?_
  exact le_csSup ⟨d (Γ (x + δ • u)) (Γ x), forall_mem_image.mpr hu_max⟩ ⟨u, hu, rfl⟩

end LtvProperties

/-! ### 2. LTVE vs. FTLE Comparison Theorem & Asymptotic Limits -/

section Comparison

/-- Euclidean $l^2$ trajectory metric on $2$-point trajectories `Fin 2 → E`:
$d(\Psi_1, \Psi_2) = \sqrt{\|\Psi_1(0) - \Psi_2(0)\|^2 + \|\Psi_1(1) - \Psi_2(1)\|^2}$. -/
@[expose] noncomputable def twoPointL2Dist {E : Type*} [NormedAddCommGroup E]
    (Ψ₁ Ψ₂ : Fin 2 → E) : ℝ :=
  Real.sqrt (‖Ψ₁ 0 - Ψ₂ 0‖ ^ 2 + ‖Ψ₁ 1 - Ψ₂ 1‖ ^ 2)

/-- Definitional formula for `twoPointL2Dist`. -/
theorem twoPointL2Dist_def {E : Type*} [NormedAddCommGroup E] :
    @twoPointL2Dist E _ =
      fun Ψ₁ Ψ₂ ↦ Real.sqrt (‖Ψ₁ 0 - Ψ₂ 0‖ ^ 2 + ‖Ψ₁ 1 - Ψ₂ 1‖ ^ 2) := rfl

@[simp, grind =]
theorem twoPointL2Dist_apply {E : Type*} [NormedAddCommGroup E] (Ψ₁ Ψ₂ : Fin 2 → E) :
    twoPointL2Dist Ψ₁ Ψ₂ = Real.sqrt (‖Ψ₁ 0 - Ψ₂ 0‖ ^ 2 + ‖Ψ₁ 1 - Ψ₂ 1‖ ^ 2) := rfl

/-- `twoPointL2Dist` satisfies the trajectory metric axioms (`IsTrajectoryMetric`). -/
theorem isTrajectoryMetric_twoPointL2Dist {E : Type*} [NormedAddCommGroup E] :
    IsTrajectoryMetric (@twoPointL2Dist E _) where
  eq_zero_iff Ψ₁ Ψ₂ := by
    rw [twoPointL2Dist_apply,
      Real.sqrt_eq_zero (add_nonneg (sq_nonneg _) (sq_nonneg _)),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)]
    simp only [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
    constructor
    · rintro ⟨h0, h1⟩
      ext i
      fin_cases i <;> assumption
    · rintro rfl
      exact ⟨rfl, rfl⟩
  symm Ψ₁ Ψ₂ := by
    simp only [twoPointL2Dist_apply, norm_sub_rev]
  triangle Ψ₁ Ψ₂ Ψ₃ := by
    simp only [twoPointL2Dist_apply]
    set a₁ := ‖Ψ₁ 0 - Ψ₃ 0‖
    set b₁ := ‖Ψ₁ 1 - Ψ₃ 1‖
    set a₂ := ‖Ψ₁ 0 - Ψ₂ 0‖
    set b₂ := ‖Ψ₁ 1 - Ψ₂ 1‖
    set a₃ := ‖Ψ₂ 0 - Ψ₃ 0‖
    set b₃ := ‖Ψ₂ 1 - Ψ₃ 1‖
    have ha : a₁ ≤ a₂ + a₃ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hb : b₁ ≤ b₂ + b₃ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have ha₁ : 0 ≤ a₁ := norm_nonneg _
    have hb₁ : 0 ≤ b₁ := norm_nonneg _
    have ha₂ : 0 ≤ a₂ := norm_nonneg _
    have hb₂ : 0 ≤ b₂ := norm_nonneg _
    have ha₃ : 0 ≤ a₃ := norm_nonneg _
    have hb₃ : 0 ≤ b₃ := norm_nonneg _
    have hcs : a₂ * a₃ + b₂ * b₃ ≤ Real.sqrt ((a₂ ^ 2 + b₂ ^ 2) * (a₃ ^ 2 + b₃ ^ 2)) := by
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [sq_nonneg (a₂ * b₃ - b₂ * a₃)]
    have hsq : a₁ ^ 2 + b₁ ^ 2 ≤
        (Real.sqrt (a₂ ^ 2 + b₂ ^ 2) + Real.sqrt (a₃ ^ 2 + b₃ ^ 2)) ^ 2 := by
      calc a₁ ^ 2 + b₁ ^ 2
        _ ≤ (a₂ + a₃) ^ 2 + (b₂ + b₃) ^ 2 := by nlinarith
        _ = (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2) + 2 * (a₂ * a₃ + b₂ * b₃) := by ring
        _ ≤ (a₂ ^ 2 + b₂ ^ 2) + (a₃ ^ 2 + b₃ ^ 2) +
              2 * Real.sqrt ((a₂ ^ 2 + b₂ ^ 2) * (a₃ ^ 2 + b₃ ^ 2)) := by linarith
        _ = (Real.sqrt (a₂ ^ 2 + b₂ ^ 2)) ^ 2 + (Real.sqrt (a₃ ^ 2 + b₃ ^ 2)) ^ 2 +
              2 * (Real.sqrt (a₂ ^ 2 + b₂ ^ 2) * Real.sqrt (a₃ ^ 2 + b₃ ^ 2)) := by
            rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              Real.sqrt_mul (by positivity)]
        _ = (Real.sqrt (a₂ ^ 2 + b₂ ^ 2) + Real.sqrt (a₃ ^ 2 + b₃ ^ 2)) ^ 2 := by ring
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩

/-- Distance between $2$-point displacement trajectories under `twoPointL2Dist` simplifies to
$\|f(\mathbf{y}) - f(\mathbf{x}) - (\mathbf{y} - \mathbf{x})\|$ (`content.tex:150`). -/
theorem twoPointL2Dist_twoPointDisplacement {E : Type*} [NormedAddCommGroup E]
    (f : E → E) (y x : E) :
    twoPointL2Dist (twoPointDisplacement f y) (twoPointDisplacement f x) =
      ‖f y - f x - (y - x)‖ := by
  rw [twoPointL2Dist_apply, twoPointDisplacement_zero, twoPointDisplacement_zero,
    twoPointDisplacement_one, twoPointDisplacement_one, sub_self, norm_zero,
    zero_pow two_ne_zero, zero_add, Real.sqrt_sq (norm_nonneg _)]
  congr 1
  abel

/-- Equivalence between `ltv` on $2$-point displacement trajectories and `ftleDisplacementProxy`
for $g(\mathbf{y}) = f(\mathbf{y}) - \mathbf{y}$ (`content.tex:168`). -/
theorem ltv_twoPointL2Dist_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) (δ : ℝ) (x : E) :
    ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x =
      ftleDisplacementProxy (fun y ↦ f y - y) Ω δ x := by
  rw [ltv_def, ftleDisplacementProxy_def]
  congr 1
  ext r
  simp only [mem_image, twoPointL2Dist_twoPointDisplacement]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    congr 1
    abel
  · rintro ⟨u, hu, rfl⟩
    refine ⟨u, hu, ?_⟩
    congr 1
    abel

/-- Inner-product expansion (`content.tex:154-158`):
$\|f(\mathbf{x} + \delta\mathbf{u}) - f(\mathbf{x}) - \delta\mathbf{u}\|^2 =
\|f(\mathbf{x} + \delta\mathbf{u}) - f(\mathbf{x})\|^2 + \delta^2 \|\mathbf{u}\|^2 -
2\delta \langle f(\mathbf{x} + \delta\mathbf{u}) - f(\mathbf{x}), \mathbf{u} \rangle$. -/
theorem norm_sub_delta_smul_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → E) (x u : E) (δ : ℝ) :
    ‖f (x + δ • u) - f x - δ • u‖ ^ 2 =
      ‖f (x + δ • u) - f x‖ ^ 2 + δ ^ 2 * ‖u‖ ^ 2 - 2 * δ * ⟪f (x + δ • u) - f x, u⟫_ℝ := by
  rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
  ring

/-- Upper comparison bound $\mathrm{LTV}(\mathbf{x}) \le \mathcal{F}_\delta(\mathbf{x}) + \delta$
(`content.tex:160-162`). -/
theorem ltv_twoPoint_le_ftleProxy_add_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) {δ : ℝ} (hδ : 0 ≤ δ) (x : E)
    (hne : (sphereNeighborhood Ω δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ ‖f (x + δ • u) - f x‖) '' sphereNeighborhood Ω δ x)) :
    ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x ≤ ftleDisplacementProxy f Ω δ x + δ := by
  rw [ltv_def, ftleDisplacementProxy_def]
  obtain ⟨u₀, hu₀⟩ := hne
  refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  dsimp only
  rw [twoPointL2Dist_twoPointDisplacement, add_sub_cancel_left]
  have hu1 : ‖u‖ = 1 := ((mem_sphereNeighborhood_iff _ _ _ _).mp hu).1
  calc ‖f (x + δ • u) - f x - δ • u‖
    _ ≤ ‖f (x + δ • u) - f x‖ + ‖δ • u‖ := norm_sub_le _ _
    _ = ‖f (x + δ • u) - f x‖ + δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ, hu1, mul_one]
    _ ≤ sSup ((fun v ↦ ‖f (x + δ • v) - f x‖) '' sphereNeighborhood Ω δ x) + δ :=
        add_le_add_left (le_csSup hbdd ⟨u, hu, rfl⟩) δ

/-- Lower comparison bound
$\mathcal{F}_\delta(\mathbf{x}) \le \mathrm{LTV}(\mathbf{x}) + \delta$ (`content.tex:169`). -/
theorem ftleProxy_le_ltv_add_delta {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) {δ : ℝ} (hδ : 0 ≤ δ) (x : E)
    (hne : (sphereNeighborhood Ω δ x).Nonempty)
    (hbdd : BddAbove ((fun u ↦ twoPointL2Dist (twoPointDisplacement f (x + δ • u))
      (twoPointDisplacement f x)) '' sphereNeighborhood Ω δ x)) :
    ftleDisplacementProxy f Ω δ x ≤ ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x + δ := by
  rw [ftleDisplacementProxy_def, ltv_def]
  obtain ⟨u₀, hu₀⟩ := hne
  refine csSup_le ⟨_, u₀, hu₀, rfl⟩ ?_
  rintro _ ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ = 1 := ((mem_sphereNeighborhood_iff _ _ _ _).mp hu).1
  have hstep : ‖f (x + δ • u) - f x‖ ≤
      twoPointL2Dist (twoPointDisplacement f (x + δ • u)) (twoPointDisplacement f x) + δ := by
    rw [twoPointL2Dist_twoPointDisplacement, add_sub_cancel_left]
    calc ‖f (x + δ • u) - f x‖
      _ = ‖(f (x + δ • u) - f x - δ • u) + δ • u‖ := by simp
      _ ≤ ‖f (x + δ • u) - f x - δ • u‖ + ‖δ • u‖ := norm_add_le _ _
      _ = ‖f (x + δ • u) - f x - δ • u‖ + δ := by
          rw [norm_smul, Real.norm_of_nonneg hδ, hu1, mul_one]
  exact hstep.trans (add_le_add_left (le_csSup hbdd ⟨u, hu, rfl⟩) δ)

/-- **LTVE vs. FTLE Comparison Theorem** (`\label{Eqn:LTVEvsFTLE}`, `content.tex:174-178`):
for $2$-point displacement trajectories under `twoPointL2Dist`,
$$|\mathrm{LTVE}(\mathbf{x}; \delta, T) - \sigma_\delta(\mathbf{x})| \le
  \frac{1}{|T|}\max\left\{\ln\left(1 + \frac{1}{\sqrt{\eta_*}}\right),
  \ln\left(1 + \frac{1}{\sqrt{\lambda_*}}\right)\right\}.$$ -/
private theorem abs_ltve_sub_ftleFiniteDiff_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E) (Ω : Set E) {δ T lamStar etaStar : ℝ}
    (hδ : 0 < δ) (hT : T ≠ 0) (hlam : 0 < lamStar) (heta : 0 < etaStar) (x : E)
    (hne : (sphereNeighborhood Ω δ x).Nonempty)
    (hbddF : BddAbove ((fun u ↦ ‖f (x + δ • u) - f x‖) '' sphereNeighborhood Ω δ x))
    (hbddL : BddAbove ((fun u ↦ twoPointL2Dist (twoPointDisplacement f (x + δ • u))
      (twoPointDisplacement f x)) '' sphereNeighborhood Ω δ x))
    (hF_ge : Real.sqrt lamStar * δ ≤ ftleDisplacementProxy f Ω δ x)
    (hL_ge : Real.sqrt etaStar * δ ≤ ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x) :
    |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftleFiniteDiff f Ω δ T x| ≤
      (1 / |T|) * max (Real.log (1 + 1 / Real.sqrt etaStar))
        (Real.log (1 + 1 / Real.sqrt lamStar)) := by
  set L := ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x
  set F := ftleDisplacementProxy f Ω δ x
  have hsqrt_lam : 0 < Real.sqrt lamStar := Real.sqrt_pos.mpr hlam
  have hsqrt_eta : 0 < Real.sqrt etaStar := Real.sqrt_pos.mpr heta
  have hF_pos : 0 < F := lt_of_lt_of_le (mul_pos hsqrt_lam hδ) hF_ge
  have hL_pos : 0 < L := lt_of_lt_of_le (mul_pos hsqrt_eta hδ) hL_ge
  have hdiff_eq :
      ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftleFiniteDiff f Ω δ T x =
        (1 / |T|) * Real.log (L / F) := by
    rw [ltve_def, ftleFiniteDiff_def, ← mul_sub,
      ← Real.log_div (mul_ne_zero (one_div_ne_zero hδ.ne') hL_pos.ne')
        (div_ne_zero hF_pos.ne' hδ.ne')]
    congr 2
    field_simp [hδ.ne', hF_pos.ne']
  have hT_nonneg : 0 ≤ 1 / |T| := (one_div_pos.mpr (abs_pos.mpr hT)).le
  rw [hdiff_eq, abs_mul, abs_of_nonneg hT_nonneg]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hT_nonneg
  · refine le_trans (neg_le_neg (le_max_left _ _)) ?_
    rw [neg_le, ← Real.log_inv (L / F), inv_div]
    refine Real.log_le_log (div_pos hF_pos hL_pos) ?_
    have hF_le : F ≤ L + δ := ftleProxy_le_ltv_add_delta f Ω hδ.le x hne hbddL
    calc F / L
      _ ≤ (L + δ) / L := div_le_div_of_nonneg_right hF_le hL_pos.le
      _ = 1 + δ / L := by rw [add_div, div_self hL_pos.ne']
      _ ≤ 1 + δ / (Real.sqrt etaStar * δ) :=
          add_le_add_right (div_le_div_of_nonneg_left hδ.le (mul_pos hsqrt_eta hδ) hL_ge) 1
      _ = 1 + 1 / Real.sqrt etaStar := by
          congr 1
          rw [mul_comm, div_mul_eq_div_div, div_self hδ.ne']
  · refine le_trans ?_ (le_max_right _ _)
    refine Real.log_le_log (div_pos hL_pos hF_pos) ?_
    have hL_le : L ≤ F + δ := ltv_twoPoint_le_ftleProxy_add_delta f Ω hδ.le x hne hbddF
    calc L / F
      _ ≤ (F + δ) / F := div_le_div_of_nonneg_right hL_le hF_pos.le
      _ = 1 + δ / F := by rw [add_div, div_self hF_pos.ne']
      _ ≤ 1 + δ / (Real.sqrt lamStar * δ) :=
          add_le_add_right (div_le_div_of_nonneg_left hδ.le (mul_pos hsqrt_lam hδ) hF_ge) 1
      _ = 1 + 1 / Real.sqrt lamStar := by
          congr 1
          rw [mul_comm, div_mul_eq_div_div, div_self hδ.ne']

/-- Specialization of `\label{Eqn:LTVEvsFTLE}` (`content.tex:174-178`) directly at the domain
minima $\lambda_* = \min_\Omega \Lambda_f$ and $\eta_* = \min_\Omega \Lambda_{f - \mathrm{id}}$.
-/
theorem abs_ltve_sub_ftleFiniteDiff_le_lambdaMin {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Ω : Set (EuclideanSpace ℝ (Fin n))) {δ T : ℝ}
    (hδ : 0 < δ) (hT : T ≠ 0)
    (hlam : 0 < lambdaMin f Ω) (heta : 0 < lambdaMin (fun y ↦ f y - y) Ω)
    (x : EuclideanSpace ℝ (Fin n))
    (hne : (sphereNeighborhood Ω δ x).Nonempty)
    (hbddF : BddAbove ((fun u ↦ ‖f (x + δ • u) - f x‖) '' sphereNeighborhood Ω δ x))
    (hbddL : BddAbove ((fun u ↦ twoPointL2Dist (twoPointDisplacement f (x + δ • u))
      (twoPointDisplacement f x)) '' sphereNeighborhood Ω δ x))
    (hF_ge : Real.sqrt (lambdaMin f Ω) * δ ≤ ftleDisplacementProxy f Ω δ x)
    (hL_ge : Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω) * δ ≤
      ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x) :
    |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftleFiniteDiff f Ω δ T x| ≤
      (1 / |T|) * max (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
        (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) :=
  abs_ltve_sub_ftleFiniteDiff_le f Ω hδ hT hlam heta x hne hbddF hbddL hF_ge hL_ge

/-- Small-$\delta$ limit of the finite-difference displacement rate at an interior point
$\mathbf{x} \in \mathrm{int}(\Omega)$:
$\lim_{\delta \to 0^+} \mathcal{F}_\delta(\mathbf{x}) / \delta =
\|\nabla f(\mathbf{x})\|_{\mathrm{op}}$. -/
theorem tendsto_ftleDisplacementProxy_div_delta {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior Ω) (hf : DifferentiableAt ℝ f x) :
    Tendsto (fun δ ↦ ftleDisplacementProxy f Ω δ x / δ)
      (nhdsWithin 0 (Ioi 0)) (nhds ‖fderiv ℝ f x‖) := by
  by_cases hn : n = 0
  · subst hn
    have hfd0 : fderiv ℝ f x = 0 :=
      ContinuousLinearMap.ext fun u ↦ by simp [Subsingleton.elim u 0]
    have hproxy0 : ∀ δ : ℝ, ftleDisplacementProxy f Ω δ x = 0 := by
      intro δ
      rw [ftleDisplacementProxy_def]
      have hemp : sphereNeighborhood Ω δ x = ∅ := by
        ext u
        have hu0 : u = 0 := Subsingleton.elim u 0
        simp [hu0]
      simp [hemp]
    simp [hfd0, hproxy0]
  · have : NeZero n := ⟨hn⟩
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
    have hsphere_eq : ∀ {δ : ℝ}, 0 < δ → δ < r₀ →
        sphereNeighborhood Ω δ x = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      intro δ hδ0 hδr₀
      ext u
      simp only [mem_sphereNeighborhood_iff, mem_sphere_zero_iff_norm, and_iff_left_iff_imp]
      intro hu1
      refine hr₀_sub ?_
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hu1,
        mul_one]
      exact hδr₀
    obtain ⟨e₀, he₀⟩ := unitSphere_nonempty n
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hlittle : (fun h ↦ f (x + h) - f x - fderiv ℝ f x h) =o[nhds 0] id :=
      hasFDerivAt_iff_isLittleO_nhds_zero.mp hf.hasFDerivAt
    obtain ⟨r₁, hr₁, hr₁_bound⟩ := Metric.mem_nhds_iff.mp (hlittle.def hε2)
    filter_upwards [Ioo_mem_nhdsGT (lt_min hr₀ hr₁)] with δ hδ
    have hδ0 : 0 < δ := hδ.1
    have hδr₀ : δ < r₀ := lt_of_lt_of_le hδ.2 (min_le_left _ _)
    have hδr₁ : δ < r₁ := lt_of_lt_of_le hδ.2 (min_le_right _ _)
    have hsph := hsphere_eq hδ0 hδr₀
    have happrox : ∀ u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        |‖f (x + δ • u) - f x‖ - δ * ‖fderiv ℝ f x u‖| ≤ (ε / 2) * δ := by
      intro u hu
      rw [mem_sphere_zero_iff_norm] at hu
      have hnorm_du : ‖δ • u‖ = δ := by
        rw [norm_smul, Real.norm_of_nonneg hδ0.le, hu, mul_one]
      have hmem1 : δ • u ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
        rw [mem_ball_zero_iff, hnorm_du]
        exact hδr₁
      have hb := hr₁_bound hmem1
      simp only [mem_ofPred_eq, id_eq, hnorm_du] at hb
      have hlin : δ * ‖fderiv ℝ f x u‖ = ‖fderiv ℝ f x (δ • u)‖ := by
        rw [map_smul, norm_smul, Real.norm_of_nonneg hδ0.le]
      rw [hlin]
      exact (abs_norm_sub_norm_le _ _).trans hb
    have hupper : ftleDisplacementProxy f Ω δ x / δ ≤ ‖fderiv ℝ f x‖ + ε / 2 := by
      rw [div_le_iff₀ hδ0, ftleDisplacementProxy_def, hsph]
      refine csSup_le ((unitSphere_nonempty n).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ = 1 := (mem_sphere_zero_iff_norm).mp hu
      have h1 := (abs_le.mp (happrox u hu)).2
      have h2 : ‖fderiv ℝ f x u‖ ≤ ‖fderiv ℝ f x‖ := by
        simpa [hu1] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) u
      nlinarith
    have hlower : ‖fderiv ℝ f x‖ - ε / 2 ≤ ftleDisplacementProxy f Ω δ x / δ := by
      rw [sub_le_iff_le_add]
      have hnonneg : 0 ≤ ftleDisplacementProxy f Ω δ x / δ + ε / 2 := by
        have h1 := (abs_le.mp (happrox e₀ he₀)).1
        have hle_sup : ‖f (x + δ • e₀) - f x‖ ≤ ftleDisplacementProxy f Ω δ x := by
          rw [ftleDisplacementProxy_def, hsph]
          refine le_csSup ⟨δ * (‖fderiv ℝ f x‖ + ε / 2), ?_⟩ ⟨e₀, he₀, rfl⟩
          rintro _ ⟨u, hu, rfl⟩
          have hu1 : ‖u‖ = 1 := (mem_sphere_zero_iff_norm).mp hu
          have h1' := (abs_le.mp (happrox u hu)).2
          have h2' : ‖fderiv ℝ f x u‖ ≤ ‖fderiv ℝ f x‖ := by
            simpa [hu1] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) u
          nlinarith
        have hdiv : ‖fderiv ℝ f x e₀‖ ≤ ftleDisplacementProxy f Ω δ x / δ + ε / 2 := by
          rw [← sub_le_iff_le_add, le_div_iff₀ hδ0]
          nlinarith
        linarith [norm_nonneg (fderiv ℝ f x e₀)]
      have hsq_bound : ‖fderiv ℝ f x‖ ^ 2 ≤ (ftleDisplacementProxy f Ω δ x / δ + ε / 2) ^ 2 := by
        rw [← lambdaMax_eq_opNorm_sq, lambdaMax_eq_sSup_unitSphere]
        refine csSup_le ((unitSphere_nonempty n).image _) ?_
        rintro _ ⟨u, hu, rfl⟩
        have h1 := (abs_le.mp (happrox u hu)).1
        have hle_sup : ‖f (x + δ • u) - f x‖ ≤ ftleDisplacementProxy f Ω δ x := by
          rw [ftleDisplacementProxy_def, hsph]
          refine le_csSup ⟨δ * (‖fderiv ℝ f x‖ + ε / 2), ?_⟩ ⟨u, hu, rfl⟩
          rintro _ ⟨w, hw, rfl⟩
          have hw1 : ‖w‖ = 1 := (mem_sphere_zero_iff_norm).mp hw
          have h1' := (abs_le.mp (happrox w hw)).2
          have h2' : ‖fderiv ℝ f x w‖ ≤ ‖fderiv ℝ f x‖ := by
            simpa [hw1] using ContinuousLinearMap.le_opNorm (fderiv ℝ f x) w
          nlinarith
        have hu_le : ‖fderiv ℝ f x u‖ ≤ ftleDisplacementProxy f Ω δ x / δ + ε / 2 := by
          rw [← sub_le_iff_le_add, le_div_iff₀ hδ0]
          nlinarith
        exact pow_le_pow_left₀ (norm_nonneg _) hu_le 2
      have habs := sq_le_sq.mp hsq_bound
      rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hnonneg] at habs
    rw [Real.dist_eq]
    have habs_le : |ftleDisplacementProxy f Ω δ x / δ - ‖fderiv ℝ f x‖| ≤ ε / 2 :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    linarith

/-- Small-$\delta$ limit of the finite-difference FTLE approximation at an interior point
$\mathbf{x} \in \mathrm{int}(\Omega)$ where $\nabla f(\mathbf{x}) \ne 0$:
$\lim_{\delta \to 0^+} \frac{1}{|T|}\ln(\mathcal{F}_\delta(\mathbf{x}) / \delta) =
\sigma_0^T(\mathbf{x})$. -/
theorem tendsto_ftleFiniteDiff_eq_ftle {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior Ω) (hf : DifferentiableAt ℝ f x)
    (hfd : fderiv ℝ f x ≠ 0) :
    Tendsto (fun δ ↦ ftleFiniteDiff f Ω δ T x)
      (nhdsWithin 0 (Ioi 0)) (nhds (ftle f T x)) := by
  have hlim := tendsto_ftleDisplacementProxy_div_delta hx hf
  have hnorm_ne : ‖fderiv ℝ f x‖ ≠ 0 := norm_ne_zero_iff.mpr hfd
  have hlog : Tendsto (fun δ ↦ Real.log (ftleDisplacementProxy f Ω δ x / δ))
      (nhdsWithin 0 (Ioi 0)) (nhds (Real.log ‖fderiv ℝ f x‖)) :=
    (Real.continuousAt_log hnorm_ne).tendsto.comp hlim
  have hmul : Tendsto (fun δ ↦ (1 / |T|) * Real.log (ftleDisplacementProxy f Ω δ x / δ))
      (nhdsWithin 0 (Ioi 0)) (nhds ((1 / |T|) * Real.log ‖fderiv ℝ f x‖)) :=
    hlog.const_mul (1 / |T|)
  have hftle_eq : ftle f T x = (1 / |T|) * Real.log ‖fderiv ℝ f x‖ := by
    rw [ftle_def, lambdaMax_eq_opNorm_sq, Real.sqrt_sq (norm_nonneg _)]
  simpa only [ftleFiniteDiff_def, hftle_eq] using hmul

/-- Small-$\delta$ limit of two-point `ltve` at an interior point
$\mathbf{x} \in \mathrm{int}(\Omega)$ where $\nabla (f - \mathrm{id})(\mathbf{x}) \ne 0$:
$\lim_{\delta \to 0^+} \mathrm{LTVE}(\mathbf{x}; \delta, T) =
\sigma_{f - \mathrm{id}, 0}^T(\mathbf{x})$. -/
theorem tendsto_ltve_twoPointL2Dist {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {T : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior Ω) (hf : DifferentiableAt ℝ f x)
    (hgd : fderiv ℝ (fun y ↦ f y - y) x ≠ 0) :
    Tendsto (fun δ ↦ ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x)
      (nhdsWithin 0 (Ioi 0)) (nhds (ftle (fun y ↦ f y - y) T x)) := by
  have hg : DifferentiableAt ℝ (fun y ↦ f y - y) x := hf.sub differentiableAt_id
  have heq : (fun δ ↦ ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x) =
      fun δ ↦ ftleFiniteDiff (fun y ↦ f y - y) Ω δ T x := by
    ext δ
    rw [ltve_def, ftleFiniteDiff_def, ltv_twoPointL2Dist_eq]
    congr 2
    ring
  rw [heq]
  exact tendsto_ftleFiniteDiff_eq_ftle hx hg hgd

/-- Exact limiting LTVE vs. FTLE comparison bound (`\label{Eqn:LTVEvsFTLE}`,
`content.tex:174-178`) for all $\mathbf{x} \in \Omega$ on a compact $C^1$ domain $\Omega$
with $\Lambda_f > 0$ and $\Lambda_{f - \mathrm{id}} > 0$ on $\Omega$. -/
theorem abs_ftle_sub_id_sub_ftle_le {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hf_diff : ∀ y ∈ Ω, DifferentiableAt ℝ f y)
    (hf_cont : ContinuousOn (fderiv ℝ f) Ω) (T : ℝ) (hT : T ≠ 0)
    (hlam_pos : ∀ y ∈ Ω, 0 < lambdaMax f y)
    (heta_pos : ∀ y ∈ Ω, 0 < lambdaMax (fun y ↦ f y - y) y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Ω) :
    |ftle (fun y ↦ f y - y) T x - ftle f T x| ≤
      (1 / |T|) * max
        (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
        (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) := by
  have hneΩ : Ω.Nonempty := ⟨x, hx⟩
  have hg_cont : ContinuousOn (fderiv ℝ (fun y ↦ f y - y)) Ω := by
    refine (hf_cont.sub
      (continuousOn_const (c := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))))).congr
      fun y hy ↦ ?_
    exact ((hf_diff y hy).hasFDerivAt.sub (hasFDerivAt_id y)).fderiv
  have hlam_min_pos : 0 < lambdaMin f Ω := lambdaMin_pos_of_pos hΩ hneΩ hf_cont hlam_pos
  have heta_min_pos : 0 < lambdaMin (fun y ↦ f y - y) Ω :=
    lambdaMin_pos_of_pos hΩ hneΩ hg_cont heta_pos
  have hlam_min_le : lambdaMin f Ω ≤ lambdaMax f x :=
    ((exists_eq_lambdaMin_and_le hΩ hneΩ hf_cont).2 x hx).2
  have heta_min_le : lambdaMin (fun y ↦ f y - y) Ω ≤ lambdaMax (fun y ↦ f y - y) x :=
    ((exists_eq_lambdaMin_and_le hΩ hneΩ hg_cont).2 x hx).2
  have hnf_pos : 0 < ‖fderiv ℝ f x‖ := by
    have hsq : 0 < ‖fderiv ℝ f x‖ ^ 2 := by
      rw [← lambdaMax_eq_opNorm_sq]
      exact hlam_pos x hx
    exact (sq_pos_iff.mp hsq) |> fun h ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have hng_pos : 0 < ‖fderiv ℝ (fun y ↦ f y - y) x‖ := by
    have hsq : 0 < ‖fderiv ℝ (fun y ↦ f y - y) x‖ ^ 2 := by
      rw [← lambdaMax_eq_opNorm_sq]
      exact heta_pos x hx
    exact (sq_pos_iff.mp hsq) |> fun h ↦ lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
  have hid_norm : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ = 1 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin n)) := by
      refine ⟨0, EuclideanSpace.single ⟨0, NeZero.pos n⟩ 1, fun h ↦ ?_⟩
      have h0 := congrFun (congrArg WithLp.ofLp h) ⟨0, NeZero.pos n⟩
      simp at h0
    simp
  have hfd_sub : fderiv ℝ (fun y ↦ f y - y) x =
      fderiv ℝ f x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) :=
    ((hf_diff x hx).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
  have hng_le : ‖fderiv ℝ (fun y ↦ f y - y) x‖ ≤ ‖fderiv ℝ f x‖ + 1 := by
    rw [hfd_sub]
    exact (norm_sub_le _ _).trans_eq (by rw [hid_norm])
  have hnf_le : ‖fderiv ℝ f x‖ ≤ ‖fderiv ℝ (fun y ↦ f y - y) x‖ + 1 := by
    have hadd : fderiv ℝ f x =
        fderiv ℝ (fun y ↦ f y - y) x +
          ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      rw [hfd_sub, sub_add_cancel]
    calc ‖fderiv ℝ f x‖
      _ ≤ ‖fderiv ℝ (fun y ↦ f y - y) x‖ +
            ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ := by
          conv_lhs => rw [hadd]
          exact norm_add_le _ _
      _ = ‖fderiv ℝ (fun y ↦ f y - y) x‖ + 1 := by rw [hid_norm]
  have hlam_sqrt_le : Real.sqrt (lambdaMin f Ω) ≤ ‖fderiv ℝ f x‖ := by
    calc Real.sqrt (lambdaMin f Ω)
      _ ≤ Real.sqrt (lambdaMax f x) := Real.sqrt_le_sqrt hlam_min_le
      _ = ‖fderiv ℝ f x‖ := by rw [lambdaMax_eq_opNorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have heta_sqrt_le : Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω) ≤
      ‖fderiv ℝ (fun y ↦ f y - y) x‖ := by
    calc Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)
      _ ≤ Real.sqrt (lambdaMax (fun y ↦ f y - y) x) := Real.sqrt_le_sqrt heta_min_le
      _ = ‖fderiv ℝ (fun y ↦ f y - y) x‖ := by
          rw [lambdaMax_eq_opNorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hdiff_eq : ftle (fun y ↦ f y - y) T x - ftle f T x =
      (1 / |T|) * Real.log (‖fderiv ℝ (fun y ↦ f y - y) x‖ / ‖fderiv ℝ f x‖) := by
    rw [ftle_def, ftle_def, lambdaMax_eq_opNorm_sq, lambdaMax_eq_opNorm_sq,
      Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _), ← mul_sub,
      ← Real.log_div hng_pos.ne' hnf_pos.ne']
  have hT_nonneg : 0 ≤ 1 / |T| := (one_div_pos.mpr (abs_pos.mpr hT)).le
  rw [hdiff_eq, abs_mul, abs_of_nonneg hT_nonneg]
  refine mul_le_mul_of_nonneg_left (abs_le.mpr ⟨?_, ?_⟩) hT_nonneg
  · refine le_trans (neg_le_neg (le_max_left _ _)) ?_
    rw [neg_le, ← Real.log_inv, inv_div]
    refine Real.log_le_log (div_pos hnf_pos hng_pos) ?_
    calc ‖fderiv ℝ f x‖ / ‖fderiv ℝ (fun y ↦ f y - y) x‖
      _ ≤ (‖fderiv ℝ (fun y ↦ f y - y) x‖ + 1) / ‖fderiv ℝ (fun y ↦ f y - y) x‖ :=
          div_le_div_of_nonneg_right hnf_le hng_pos.le
      _ = 1 + 1 / ‖fderiv ℝ (fun y ↦ f y - y) x‖ := by
          rw [add_div, div_self hng_pos.ne']
      _ ≤ 1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω) :=
          add_le_add_right
            (one_div_le_one_div_of_le (Real.sqrt_pos.mpr heta_min_pos) heta_sqrt_le) 1
  · refine le_trans ?_ (le_max_right _ _)
    refine Real.log_le_log (div_pos hng_pos hnf_pos) ?_
    calc ‖fderiv ℝ (fun y ↦ f y - y) x‖ / ‖fderiv ℝ f x‖
      _ ≤ (‖fderiv ℝ f x‖ + 1) / ‖fderiv ℝ f x‖ :=
          div_le_div_of_nonneg_right hng_le hnf_pos.le
      _ = 1 + 1 / ‖fderiv ℝ f x‖ := by
          rw [add_div, div_self hnf_pos.ne']
      _ ≤ 1 + 1 / Real.sqrt (lambdaMin f Ω) :=
          add_le_add_right
            (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hlam_min_pos) hlam_sqrt_le) 1

/-- Unconditional asymptotic version of `\label{Eqn:LTVEvsFTLE}` (`content.tex:148-178`):
at every interior point $\mathbf{x} \in \mathrm{int}(\Omega)$ (including global minima of
$\Lambda_f$ and $\Lambda_{f-\mathrm{id}}$), for every $\varepsilon > 0$ and all sufficiently small
$\delta > 0$, $|\mathrm{LTVE}(\mathbf{x}; \delta, T) - \sigma_0^T(\mathbf{x})|$ is bounded by
$\frac{1}{|T|} \max\{\ln(1 + 1/\sqrt{\eta_*}), \ln(1 + 1/\sqrt{\lambda_*})\} + \varepsilon$. -/
theorem eventually_abs_ltve_sub_ftle_le_add {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hf_diff : ∀ y ∈ Ω, DifferentiableAt ℝ f y)
    (hf_cont : ContinuousOn (fderiv ℝ f) Ω)
    (T : ℝ) (hT : T ≠ 0) (hlam_pos : ∀ y ∈ Ω, 0 < lambdaMax f y)
    (heta_pos : ∀ y ∈ Ω, 0 < lambdaMax (fun y ↦ f y - y) y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftle f T x| ≤
        (1 / |T|) * max
          (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) + ε := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hgd : fderiv ℝ (fun y ↦ f y - y) x ≠ 0 := by
    intro h0
    have hlam0 := heta_pos x hxΩ
    rw [lambdaMax_eq_opNorm_sq, h0, norm_zero, zero_pow two_ne_zero] at hlam0
    exact lt_irrefl 0 hlam0
  have hlim := tendsto_ltve_twoPointL2Dist (T := T) hx (hf_diff x hxΩ) hgd
  have hbound := abs_ftle_sub_id_sub_ftle_le hΩ hf_diff hf_cont T hT hlam_pos heta_pos hxΩ
  have hev : ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftle (fun y ↦ f y - y) T x| < ε := by
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp hlim ε hε
  filter_upwards [hev] with δ hδ
  calc |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftle f T x|
    _ ≤ |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftle (fun y ↦ f y - y) T x| +
          |ftle (fun y ↦ f y - y) T x - ftle f T x| := abs_sub_le _ _ _
    _ ≤ ε + (1 / |T|) * max
          (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) := add_le_add hδ.le hbound
    _ = (1 / |T|) * max
          (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) + ε := add_comm _ _

/-- Asymptotic finite-difference comparison bound corresponding to
`eventually_abs_ltve_sub_ftle_le_add`, holding for every $\mathbf{x} \in \mathrm{int}(\Omega)$
and any $\varepsilon > 0$ without requiring strict separation from $\lambda_*$ or $\eta_*$. -/
theorem eventually_abs_ltve_sub_ftleFiniteDiff_le_add {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hf_diff : ∀ y ∈ Ω, DifferentiableAt ℝ f y)
    (hf_cont : ContinuousOn (fderiv ℝ f) Ω)
    (T : ℝ) (hT : T ≠ 0) (hlam_pos : ∀ y ∈ Ω, 0 < lambdaMax f y)
    (heta_pos : ∀ y ∈ Ω, 0 < lambdaMax (fun y ↦ f y - y) y)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior Ω) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftleFiniteDiff f Ω δ T x| ≤
        (1 / |T|) * max
          (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) + ε := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hfd : fderiv ℝ f x ≠ 0 := by
    intro h0
    have hlam0 := hlam_pos x hxΩ
    rw [lambdaMax_eq_opNorm_sq, h0, norm_zero, zero_pow two_ne_zero] at hlam0
    exact lt_irrefl 0 hlam0
  have h1 := eventually_abs_ltve_sub_ftle_le_add hΩ hf_diff hf_cont T hT hlam_pos heta_pos hx
    (half_pos hε)
  have h2 : ∀ᶠ δ in nhdsWithin 0 (Ioi 0), |ftle f T x - ftleFiniteDiff f Ω δ T x| < ε / 2 := by
    have hlim := tendsto_ftleFiniteDiff_eq_ftle (T := T) hx (hf_diff x hxΩ) hfd
    filter_upwards [Metric.tendsto_nhds.mp hlim (ε / 2) (half_pos hε)] with δ hδ
    rw [Real.dist_eq, abs_sub_comm] at hδ
    exact hδ
  filter_upwards [h1, h2] with δ hδ1 hδ2
  calc |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftleFiniteDiff f Ω δ T x|
    _ ≤ |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftle f T x| +
          |ftle f T x - ftleFiniteDiff f Ω δ T x| := abs_sub_le _ _ _
    _ ≤ ((1 / |T|) * max
          (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) + ε / 2) + ε / 2 :=
        add_le_add hδ1 hδ2.le
    _ = (1 / |T|) * max
          (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) + ε := by ring

private theorem eventually_ltv_and_ftleProxy_ge {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ interior Ω) (hf : DifferentiableAt ℝ f x)
    {lamStar etaStar : ℝ} (hlam0 : 0 < lamStar) (hlam : lamStar < lambdaMax f x)
    (heta0 : 0 < etaStar) (heta : etaStar < lambdaMax (fun y ↦ f y - y) x) :
    ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      Real.sqrt lamStar * δ ≤ ftleDisplacementProxy f Ω δ x ∧
        Real.sqrt etaStar * δ ≤ ltv twoPointL2Dist (twoPointDisplacement f) Ω δ x := by
  have hlimF := tendsto_ftleDisplacementProxy_div_delta hx hf
  have hlam_lt : Real.sqrt lamStar < ‖fderiv ℝ f x‖ := by
    rw [lambdaMax_eq_opNorm_sq] at hlam
    calc Real.sqrt lamStar
      _ < Real.sqrt (‖fderiv ℝ f x‖ ^ 2) := Real.sqrt_lt_sqrt hlam0.le hlam
      _ = ‖fderiv ℝ f x‖ := Real.sqrt_sq (norm_nonneg _)
  have hg : DifferentiableAt ℝ (fun y ↦ f y - y) x := hf.sub differentiableAt_id
  have hlimG := tendsto_ftleDisplacementProxy_div_delta hx hg
  have heta_lt : Real.sqrt etaStar < ‖fderiv ℝ (fun y ↦ f y - y) x‖ := by
    rw [lambdaMax_eq_opNorm_sq] at heta
    calc Real.sqrt etaStar
      _ < Real.sqrt (‖fderiv ℝ (fun y ↦ f y - y) x‖ ^ 2) := Real.sqrt_lt_sqrt heta0.le heta
      _ = ‖fderiv ℝ (fun y ↦ f y - y) x‖ := Real.sqrt_sq (norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin,
    hlimF (Ioi_mem_nhds hlam_lt), hlimG (Ioi_mem_nhds heta_lt)] with δ hδ hF hG
  simp only [mem_preimage, mem_Ioi] at hδ hF hG
  refine ⟨le_of_lt ((lt_div_iff₀ hδ).mp hF), ?_⟩
  rw [ltv_twoPointL2Dist_eq]
  exact le_of_lt ((lt_div_iff₀ hδ).mp hG)

/-- Direct instantiation of `\label{Eqn:LTVEvsFTLE}` (`content.tex:148-178`) at the exact
domain minima $\lambda_* = \min_{\Omega} \Lambda_f$ and
$\eta_* = \min_{\Omega} \Lambda_{f - \mathrm{id}}$ whenever
$0 < \lambda_* < \Lambda_f(\mathbf{x})$ and
$0 < \eta_* < \Lambda_{f - \mathrm{id}}(\mathbf{x})$. -/
theorem eventually_abs_ltve_sub_ftleFiniteDiff_le_lambdaMin {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : IsCompact Ω)
    (hf_diff : ∀ y ∈ Ω, DifferentiableAt ℝ f y)
    {T : ℝ} (hT : T ≠ 0) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior Ω)
    (hlam0 : 0 < lambdaMin f Ω) (hlam_lt : lambdaMin f Ω < lambdaMax f x)
    (heta0 : 0 < lambdaMin (fun y ↦ f y - y) Ω)
    (heta_lt : lambdaMin (fun y ↦ f y - y) Ω < lambdaMax (fun y ↦ f y - y) x) :
    ∀ᶠ δ in nhdsWithin 0 (Ioi 0),
      |ltve twoPointL2Dist (twoPointDisplacement f) Ω δ T x - ftleFiniteDiff f Ω δ T x| ≤
        (1 / |T|) * max (Real.log (1 + 1 / Real.sqrt (lambdaMin (fun y ↦ f y - y) Ω)))
          (Real.log (1 + 1 / Real.sqrt (lambdaMin f Ω))) := by
  have hxΩ : x ∈ Ω := interior_subset hx
  have hf_cont_on : ContinuousOn f Ω := fun y hy ↦ (hf_diff y hy).continuousAt.continuousWithinAt
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have hev_ge :=
    eventually_ltv_and_ftleProxy_ge hx (hf_diff x hxΩ) hlam0 hlam_lt heta0 heta_lt
  filter_upwards [Ioo_mem_nhdsGT hr₀, hev_ge] with δ hδ ⟨hF_ge, hL_ge⟩
  have hmaps : MapsTo (fun u : EuclideanSpace ℝ (Fin n) ↦ x + δ • u)
      (sphereNeighborhood Ω δ x) Ω := fun _ hu ↦ hu.2
  have hne_sph : (sphereNeighborhood Ω δ x).Nonempty := by
    obtain ⟨e₀, he₀⟩ := unitSphere_nonempty n
    refine ⟨e₀, (mem_sphere_zero_iff_norm).mp he₀, hr₀_sub ?_⟩
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.1.le,
      (mem_sphere_zero_iff_norm).mp he₀, mul_one]
    exact hδ.2
  have hcomp_sph : IsCompact (sphereNeighborhood Ω δ x) :=
    isCompact_sphereNeighborhood hΩ.isClosed δ x
  have hshift_cont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin n) ↦ x + δ • u)
      (sphereNeighborhood Ω δ x) := by
    fun_prop
  have hbddF : BddAbove ((fun u ↦ ‖f (x + δ • u) - f x‖) '' sphereNeighborhood Ω δ x) :=
    (hcomp_sph.image_of_continuousOn
      (((hf_cont_on.comp hshift_cont hmaps).sub
        (continuousOn_const (c := f x))).norm)).bddAbove
  have hcontL : ContinuousOn (fun u ↦ twoPointL2Dist (twoPointDisplacement f (x + δ • u))
      (twoPointDisplacement f x)) (sphereNeighborhood Ω δ x) := by
    refine (((hf_cont_on.comp hshift_cont hmaps).sub
      ((continuousOn_const (c := f x)).add
        ((continuousOn_const (c := δ)).smul continuousOn_id))).norm).congr fun u _ ↦ ?_
    dsimp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, id_eq]
    rw [twoPointL2Dist_twoPointDisplacement, add_sub_cancel_left, sub_sub]
    rfl
  have hbddL : BddAbove ((fun u ↦ twoPointL2Dist (twoPointDisplacement f (x + δ • u))
      (twoPointDisplacement f x)) '' sphereNeighborhood Ω δ x) :=
    (hcomp_sph.image_of_continuousOn hcontL).bddAbove
  exact abs_ltve_sub_ftleFiniteDiff_le f Ω hδ.1 hT hlam0 heta0 x hne_sph hbddF hbddL hF_ge hL_ge

/-- Non-vacuity witness showing the hypotheses of `abs_ftle_sub_id_sub_ftle_le` and
`eventually_abs_ltve_sub_ftle_le_add` are jointly inhabited on the non-degenerate 2D linear
expansion flow map `f(x) = 2 • x` on `Metric.closedBall 0 1` at `x = 0` (`T = 1`). -/
theorem ltve_ftle_comparison_nonvacuous :
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (2 : ℝ) • y
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    IsCompact Ω ∧ (∀ y ∈ Ω, DifferentiableAt ℝ f y) ∧
      ContinuousOn (fderiv ℝ f) Ω ∧
      (∀ y ∈ Ω, 0 < lambdaMax f y) ∧
      (∀ y ∈ Ω, 0 < lambdaMax (fun y ↦ f y - y) y) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω := by
  refine ⟨isCompact_closedBall 0 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro y _
    exact (differentiableAt_id.const_smul (2 : ℝ))
  · have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • z) =
        fun _ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      funext fun y ↦ ((hasFDerivAt_id y).const_smul (2 : ℝ)).fderiv
    rw [hfd]
    exact continuousOn_const
  · intro y _
    have hfd : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • z) y =
        (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) :=
      ((hasFDerivAt_id y).const_smul (2 : ℝ)).fderiv
    have hid : Nontrivial (EuclideanSpace ℝ (Fin 2)) := by
      refine ⟨0, EuclideanSpace.single 0 1, fun h ↦ ?_⟩
      have h0 := congrFun (congrArg WithLp.ofLp h) 0
      simp at h0
    rw [lambdaMax_eq_opNorm_sq, hfd, norm_smul, ContinuousLinearMap.norm_id]
    norm_num
  · intro y _
    have hsub : (fun z : EuclideanSpace ℝ (Fin 2) ↦ (2 : ℝ) • z - z) = id := by
      ext z i; simp [two_smul]
    rw [hsub, lambdaMax_id]
    norm_num
  · rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero]
    exact Metric.mem_ball_self zero_lt_one

/-- Non-vacuity witness showing the strict-separation hypotheses of
`eventually_abs_ltve_sub_ftleFiniteDiff_le_lambdaMin` (`0 < λ_* < Λ_f(x)` and
`0 < η_* < Λ_{f - id}(x)`) are jointly inhabited on the nonlinear map
`f(x) = 2 x + (x₁^3 / 3) e₁` over `Metric.closedBall 0 1` at `x = (1 / 2) e₁`. -/
theorem eventually_ltve_ftle_lambdaMin_nonvacuous :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦
      (2 : ℝ) • y + ((1 / 3 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y) ^ 3) • e₀
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
    let x : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
    IsCompact Ω ∧ (∀ y ∈ Ω, DifferentiableAt ℝ f y) ∧
      x ∈ interior Ω ∧
      0 < lambdaMin f Ω ∧ lambdaMin f Ω < lambdaMax f x ∧
      0 < lambdaMin (fun y ↦ f y - y) Ω ∧
      lambdaMin (fun y ↦ f y - y) Ω < lambdaMax (fun y ↦ f y - y) x := by
  intro e₀ f Ω x
  let p₀ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₁_norm : ‖e₁‖ = 1 := by simp [e₁]
  have hp₀_e₀ : p₀ e₀ = 1 := by simp [p₀, e₀]
  have hp₀_e₁ : p₀ e₁ = 0 := by simp [p₀, e₁]
  have hp₀_0 : p₀ 0 = 0 := by simp [p₀]
  have hp₀_x : p₀ x = 1 / 2 := by simp [x, hp₀_e₀]
  have hcubic : ∀ c : ℝ, ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ c • z + ((1 / 3 : ℝ) * (p₀ z) ^ 3) • e₀)
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
          (((p₀ y) ^ 2) • p₀).smulRight e₀) y := by
    intro c y
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ c • z)
        (c • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) y :=
      (hasFDerivAt_id y).const_smul c
    have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 3 : ℝ) * (p₀ z) ^ 3)
        (((p₀ y) ^ 2) • p₀) y := by
      have hp := ((p₀.hasFDerivAt (x := y)).pow 3).const_mul (1 / 3 : ℝ)
      convert hp using 1
      ext z
      simp only [smul_apply, smul_eq_mul, Nat.add_one_sub_one]
      ring
    exact h1.add (h2.smul_const e₀)
  have hf_diff : ∀ y : EuclideanSpace ℝ (Fin 2), DifferentiableAt ℝ f y :=
    fun y ↦ (hcubic 2 y).differentiableAt
  have hg_eq : (fun y ↦ f y - y) =
      fun z ↦ (1 : ℝ) • z + ((1 / 3 : ℝ) * (p₀ z) ^ 3) • e₀ := by
    ext z i
    simp [f, p₀]
    ring
  have hfderiv_f : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ f y = (2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (((p₀ y) ^ 2) • p₀).smulRight e₀ :=
    fun y ↦ (hcubic 2 y).fderiv
  have hfderiv_g : ∀ y : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fun z ↦ f z - z) y =
        (1 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (((p₀ y) ^ 2) • p₀).smulRight e₀ := by
    intro y
    rw [hg_eq]
    exact (hcubic 1 y).fderiv
  have hneΩ : Ω.Nonempty := ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Ω := Metric.mem_closedBall_self zero_le_one
  have hx_int : x ∈ interior Ω := by
    rw [interior_closedBall (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_ball_zero_iff]
    simp [x, norm_smul, he₀_norm]
    norm_num
  have hlam_ge4 : ∀ y : EuclideanSpace ℝ (Fin 2), 4 ≤ lambdaMax f y := by
    intro y
    rw [lambdaMax_eq_opNorm_sq]
    have hev : fderiv ℝ f y e₁ = (2 : ℝ) • e₁ := by
      simp [hfderiv_f y, hp₀_e₁]
    have hnorm2 : (2 : ℝ) ≤ ‖fderiv ℝ f y‖ := by
      calc (2 : ℝ) = ‖(2 : ℝ) • e₁‖ := by simp [norm_smul, he₁_norm]
        _ = ‖fderiv ℝ f y e₁‖ := by rw [hev]
        _ ≤ ‖fderiv ℝ f y‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ e₁
        _ = ‖fderiv ℝ f y‖ := by rw [he₁_norm, mul_one]
    nlinarith [norm_nonneg (fderiv ℝ f y)]
  have heta_ge1 : ∀ y : EuclideanSpace ℝ (Fin 2), 1 ≤ lambdaMax (fun z ↦ f z - z) y := by
    intro y
    rw [lambdaMax_eq_opNorm_sq]
    have hev : fderiv ℝ (fun z ↦ f z - z) y e₁ = e₁ := by
      simp [hfderiv_g y, hp₀_e₁]
    have hnorm1 : (1 : ℝ) ≤ ‖fderiv ℝ (fun z ↦ f z - z) y‖ := by
      calc (1 : ℝ) = ‖e₁‖ := he₁_norm.symm
        _ = ‖fderiv ℝ (fun z ↦ f z - z) y e₁‖ := by rw [hev]
        _ ≤ ‖fderiv ℝ (fun z ↦ f z - z) y‖ * ‖e₁‖ := ContinuousLinearMap.le_opNorm _ e₁
        _ = ‖fderiv ℝ (fun z ↦ f z - z) y‖ := by rw [he₁_norm, mul_one]
    nlinarith [norm_nonneg (fderiv ℝ (fun z ↦ f z - z) y)]
  have hlam_min_ge4 : 4 ≤ lambdaMin f Ω := by
    rw [lambdaMin_def]
    exact le_csInf (hneΩ.image _) (by rintro _ ⟨y, _, rfl⟩; exact hlam_ge4 y)
  have heta_min_ge1 : 1 ≤ lambdaMin (fun z ↦ f z - z) Ω := by
    rw [lambdaMin_def]
    exact le_csInf (hneΩ.image _) (by rintro _ ⟨y, _, rfl⟩; exact heta_ge1 y)
  have hid_norm : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := ⟨0, e₀, fun h ↦ by
      have h0 := congrFun (congrArg WithLp.ofLp h) 0; simp [e₀] at h0⟩
    simp
  have hlam0_eq4 : lambdaMax f 0 = 4 := by
    rw [lambdaMax_eq_opNorm_sq, hfderiv_f 0, hp₀_0]
    simp [norm_smul, hid_norm]
    norm_num
  have heta0_eq1 : lambdaMax (fun z ↦ f z - z) 0 = 1 := by
    rw [lambdaMax_eq_opNorm_sq, hfderiv_g 0, hp₀_0]
    simp [hid_norm]
  have hlam_min_le4 : lambdaMin f Ω ≤ 4 := by
    rw [lambdaMin_def, ← hlam0_eq4]
    exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact lambdaMax_nonneg f y⟩ ⟨0, h0Ω, rfl⟩
  have heta_min_le1 : lambdaMin (fun z ↦ f z - z) Ω ≤ 1 := by
    rw [lambdaMin_def, ← heta0_eq1]
    exact csInf_le ⟨0, by rintro _ ⟨y, _, rfl⟩; exact lambdaMax_nonneg _ y⟩ ⟨0, h0Ω, rfl⟩
  have hlam_x_gt4 : 4 < lambdaMax f x := by
    rw [lambdaMax_eq_opNorm_sq]
    have hev : fderiv ℝ f x e₀ = (9 / 4 : ℝ) • e₀ := by
      simp only [hfderiv_f x, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, hp₀_x, hp₀_e₀, smul_eq_mul, mul_one]
      rw [← add_smul]
      norm_num
    have hnorm_ge : (9 / 4 : ℝ) ≤ ‖fderiv ℝ f x‖ := by
      calc (9 / 4 : ℝ) = ‖(9 / 4 : ℝ) • e₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
        _ = ‖fderiv ℝ f x e₀‖ := by rw [hev]
        _ ≤ ‖fderiv ℝ f x‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ e₀
        _ = ‖fderiv ℝ f x‖ := by rw [he₀_norm, mul_one]
    have hsq : (81 / 16 : ℝ) ≤ ‖fderiv ℝ f x‖ ^ 2 := by nlinarith
    linarith
  have heta_x_gt1 : 1 < lambdaMax (fun z ↦ f z - z) x := by
    rw [lambdaMax_eq_opNorm_sq]
    have hev : fderiv ℝ (fun z ↦ f z - z) x e₀ = (5 / 4 : ℝ) • e₀ := by
      simp only [hfderiv_g x, add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, hp₀_x, hp₀_e₀, smul_eq_mul, mul_one]
      rw [← add_smul]
      norm_num
    have hnorm_ge : (5 / 4 : ℝ) ≤ ‖fderiv ℝ (fun z ↦ f z - z) x‖ := by
      calc (5 / 4 : ℝ) = ‖(5 / 4 : ℝ) • e₀‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀_norm, mul_one]
        _ = ‖fderiv ℝ (fun z ↦ f z - z) x e₀‖ := by rw [hev]
        _ ≤ ‖fderiv ℝ (fun z ↦ f z - z) x‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ e₀
        _ = ‖fderiv ℝ (fun z ↦ f z - z) x‖ := by rw [he₀_norm, mul_one]
    have hsq : (25 / 16 : ℝ) ≤ ‖fderiv ℝ (fun z ↦ f z - z) x‖ ^ 2 := by nlinarith
    linarith
  exact ⟨isCompact_closedBall 0 1, fun y _ ↦ hf_diff y, hx_int,
    by linarith, by linarith, by linarith, by linarith⟩

end Comparison

end Papers.arxiv_2401_09222

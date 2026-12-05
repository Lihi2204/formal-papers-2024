module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Arjun Vijaywargiya, Guosheng Fu,
Stanley Osher, and Wuchen Li, "Efficient Computation of Mean field Control based
Barycenters from Reaction-Diffusion Systems", arXiv:2404.01586 (v1),
https://arxiv.org/abs/2404.01586v1. Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Order.SaddlePoint
public import Papers.arxiv_2404_01586.PDHGTerminalStep
public import Papers.arxiv_2404_01586.PDHGPrimalProx

/-!
# PDHG Initialization, Discrete Admissible Sets, and Saddle-Point Equivalence

Formalizes the Section 3.3 terminal density initialization, the discrete `L^1(\Omega)` terminal
stopping residual, convexity of the discrete Onsager-Boltzmann action and admissible primal-dual
finite element cones, the full G-prox PDHG step predicate `(3.8a)`–`(3.8d)`, the primal-dual
coupling and inner-product variational inequality machinery, and the exact equivalence between
PDHG fixed points and discrete Lagrangian saddle points (`arXiv:2404.01586v1`, Sections 3.2–3.3).
All declarations depend only on standard Lean axioms.

## Main declarations

* `pdhgInitTerminalDensity`, `pdhgInitTerminalDensity_mem_spatialFESpaceM`,
  `pdhgTerminalL1Error`: Section 3.3 terminal density initialization and `L^1` residual.
* `convexOn_discreteMFCAction_onsagerBoltzmann`, `posDensitySpaceW`, `convex_posDensitySpaceW`,
  `admissibleDiscretePrimalSet`, `convex_admissibleDiscretePrimalSet`, `discreteDualFESpace`,
  `convex_discreteDualFESpace`: discrete Onsager-Boltzmann action convexity and admissible cones.
* `discreteMFCLagrangian_eq_action_sub_pairing`, `IsPDHGStep`, `pdhgCoupling`,
  `pdhgCoupling_combo_left`, `pdhgCoupling_sub_left`, `pdhgCoupling_combo_right`,
  `pdhgCoupling_sub_right`, `discretePrimalInner`, `discretePrimalSqDist_combo_left`,
  `discretePrimalSqDist_polar`, `primal_prox_step_vi`: full PDHG step and VI building blocks.
* `isPDHGStep_fixed_iff_isSaddlePointOn`,
  `isPDHGStep_fixed_iff_isSaddlePointOn_onsagerBoltzmann`: fixed-point saddle-point equivalence.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.1–3.3, eqs. `(3.8a)`–`(3.8d)`: `pdhgInitTerminalDensity`,
  `pdhgTerminalL1Error`, `posDensitySpaceW`, `admissibleDiscretePrimalSet`, `discreteDualFESpace`,
  `IsPDHGStep`, `isPDHGStep_fixed_iff_isSaddlePointOn`,
  `isPDHGStep_fixed_iff_isSaddlePointOn_onsagerBoltzmann`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-! ### 1. Initialization, `L^1` Residual, Admissible Cones, and Saddle Equivalence -/

section SaddlePointAndInit

variable {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

/-- Section 3.3 terminal density initialization
`\varrho_h^0 = \frac{1}{N}\sum_{i=1}^N \rho_{i,h}^0`. -/
def pdhgInitTerminalDensity (N : ℕ) (ρ0_h : Fin N → SpaceField d)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, ρ0_h i x

theorem pdhgInitTerminalDensity_def (N : ℕ) (ρ0_h : Fin N → SpaceField d)
    (x : EuclideanSpace ℝ (Fin d)) :
    pdhgInitTerminalDensity N ρ0_h x = (1 / (N : ℝ)) * ∑ i : Fin N, ρ0_h i x := by rfl

@[simp, grind =] theorem pdhgInitTerminalDensity_apply (N : ℕ) (ρ0_h : Fin N → SpaceField d)
    (x : EuclideanSpace ℝ (Fin d)) :
    pdhgInitTerminalDensity N ρ0_h x = (1 / (N : ℝ)) * ∑ i : Fin N, ρ0_h i x := by rfl

/-- Membership of `pdhgInitTerminalDensity` in `spatialFESpaceM`. -/
theorem pdhgInitTerminalDensity_mem_spatialFESpaceM {ρ0_h : Fin N → SpaceField d}
    (hρ0 : ∀ i, ρ0_h i ∈ spatialFESpaceM a b M deg) :
    pdhgInitTerminalDensity N ρ0_h ∈ spatialFESpaceM a b M deg := by
  have heq : pdhgInitTerminalDensity N ρ0_h = (1 / (N : ℝ)) • ∑ i : Fin N, ρ0_h i := by
    ext x; simp
  rw [heq]; exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ hρ0 i)

/-- Section 3.3 terminal `L^1(\Omega)` error `‖\varrho_h^k - \varrho_h^{k+1}‖_{L^1(\Omega)}`. -/
def pdhgTerminalL1Error (a b : Fin d → ℝ) (ϱ_curr ϱ_next : SpaceField d) : ℝ :=
  ∫ x in boxDomain a b, |ϱ_curr x - ϱ_next x|

theorem pdhgTerminalL1Error_def (ϱ_curr ϱ_next : SpaceField d) :
    pdhgTerminalL1Error a b ϱ_curr ϱ_next = ∫ x in boxDomain a b, |ϱ_curr x - ϱ_next x| := by rfl

theorem pdhgTerminalL1Error_nonneg (ϱ_curr ϱ_next : SpaceField d) :
    0 ≤ pdhgTerminalL1Error a b ϱ_curr ϱ_next :=
  integral_nonneg fun _ ↦ abs_nonneg _

theorem pdhgTerminalL1Error_comm (ϱ₁ ϱ₂ : SpaceField d) :
    pdhgTerminalL1Error a b ϱ₁ ϱ₂ = pdhgTerminalL1Error a b ϱ₂ ϱ₁ := by
  simp only [pdhgTerminalL1Error_def, abs_sub_comm]

@[simp] theorem pdhgTerminalL1Error_self (ϱ : SpaceField d) :
    pdhgTerminalL1Error a b ϱ ϱ = 0 := by simp [pdhgTerminalL1Error_def]

/-- Convexity of the discrete Onsager-Boltzmann action `discreteMFCAction` on the positive-density
spacetime finite element cone (`0 < α`, `∀ i, 0 ≤ β i`, positive spatial/temporal mesh). -/
theorem convexOn_discreteMFCAction_onsagerBoltzmann (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {α : ℝ} (hα : 0 < α) {β : Fin N → ℝ}
    (hβ : ∀ i, 0 ≤ β i) :
    ConvexOn ℝ {u : PrimalTuple d N | ∀ i ti xj,
        0 < u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)}
      (fun u ↦ discreteMFCAction T a b N_T M deg (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
        u.1 u.2.1 u.2.2) := by
  refine ⟨fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum i ti xj ↦ ?_,
    fun u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum ↦ ?_⟩
  · rcases hc₁.eq_or_lt with rfl | hc₁p
    · rw [zero_add] at hsum; simpa [hsum] using hu₂ i ti xj
    · exact add_pos_of_pos_of_nonneg (mul_pos hc₁p (hu₁ i ti xj)) (mul_nonneg hc₂ (hu₂ i ti xj).le)
  · simp only [discreteMFCAction_onsagerBoltzmann, discreteSpacetimeIntegral_def, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun ti _ ↦ Finset.sum_le_sum fun xj _ ↦ ?_
    set w := timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj
    have hw : 0 < w := mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)
    let z₁ : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) :=
      (fun i ↦ u₁.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
       fun i ↦ u₁.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
       fun i ↦ u₁.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
    let z₂ : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) :=
      (fun i ↦ u₂.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
       fun i ↦ u₂.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
       fun i ↦ u₂.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
    have hc := (convexOn_onsagerBoltzmannDensity hα hβ).2
      (x := z₁) (fun i ↦ hu₁ i ti xj) (y := z₂) (fun i ↦ hu₂ i ti xj) hc₁ hc₂ hsum
    have hcomb : c₁ • z₁ + c₂ • z₂ =
        (fun i ↦ (c₁ • u₁ + c₂ • u₂).1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
         fun i ↦ (c₁ • u₁ + c₂ • u₂).2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
         fun i ↦ (c₁ • u₁ + c₂ • u₂).2.2 i (timeQuadNode T N_T deg ti)
           (spaceQuadNode a b M deg xj)) := rfl
    rw [hcomb] at hc
    have hm := mul_le_mul_of_nonneg_left hc hw.le
    simp only [smul_eq_mul] at hm; linarith

/-- Positive-density spacetime finite element cone `W_{h,+}` requiring `w_h ∈ W_h^deg` for all
density, flux, and source components and strict positivity of densities at all spacetime
Gauss-Legendre quadrature nodes. -/
def posDensitySpaceW (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) :
    Set (PrimalTuple d N) :=
  {u | (∀ i, u.1 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
    (∀ i r, (fun t x ↦ u.2.1 i t x r) ∈ spacetimeFESpaceW T a b N_T M deg) ∧
    (∀ i, u.2.2 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
    (∀ i ti xj, 0 < u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))}

theorem posDensitySpaceW_def :
    posDensitySpaceW T a b N_T M deg =
      {u : PrimalTuple d N | (∀ i, u.1 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
        (∀ i r, (fun t x ↦ u.2.1 i t x r) ∈ spacetimeFESpaceW T a b N_T M deg) ∧
        (∀ i, u.2.2 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
        (∀ i ti xj, 0 < u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))} := by
  rfl

@[simp, grind =] theorem mem_posDensitySpaceW_iff {u : PrimalTuple d N} :
    u ∈ posDensitySpaceW T a b N_T M deg ↔
      (∀ i, u.1 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
      (∀ i r, (fun t x ↦ u.2.1 i t x r) ∈ spacetimeFESpaceW T a b N_T M deg) ∧
      (∀ i, u.2.2 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
      (∀ i ti xj, 0 < u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) := by
  rfl

/-- Convexity of the positive-density spacetime finite element cone `posDensitySpaceW`. -/
theorem convex_posDensitySpaceW : Convex ℝ (posDensitySpaceW (N := N) T a b N_T M deg) := by
  intro u₁ hu₁ u₂ hu₂ c₁ c₂ hc₁ hc₂ hsum
  have h1 := mem_posDensitySpaceW_iff.mp hu₁
  have h2 := mem_posDensitySpaceW_iff.mp hu₂
  refine mem_posDensitySpaceW_iff.mpr
    ⟨fun i ↦ Submodule.add_mem _ (Submodule.smul_mem _ _ (h1.1 i))
      (Submodule.smul_mem _ _ (h2.1 i)),
    fun i r ↦ ?_,
    fun i ↦ Submodule.add_mem _ (Submodule.smul_mem _ _ (h1.2.2.1 i))
      (Submodule.smul_mem _ _ (h2.2.2.1 i)),
    fun i ti xj ↦ ?_⟩
  · have heq : (fun t x ↦ (c₁ • u₁ + c₂ • u₂).2.1 i t x r) =
        c₁ • (fun t x ↦ u₁.2.1 i t x r) + c₂ • (fun t x ↦ u₂.2.1 i t x r) := by
      ext t x; simp
    rw [heq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (h1.2.1 i r))
      (Submodule.smul_mem _ _ (h2.2.1 i r))
  · rcases hc₁.eq_or_lt with rfl | hc₁p
    · rw [zero_add] at hsum; simpa [hsum] using h2.2.2.2 i ti xj
    · exact add_pos_of_pos_of_nonneg (mul_pos hc₁p (h1.2.2.2 i ti xj))
        (mul_nonneg hc₂ (h2.2.2.2 i ti xj).le)

/-- Joint admissible primal domain `posDensitySpaceW ×ˢ nonnegSpatialFESpaceM` for `(u_h, ϱ_h)`. -/
def admissibleDiscretePrimalSet (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ)
    (deg : ℕ) : Set (PrimalTuple d N × SpaceField d) :=
  posDensitySpaceW T a b N_T M deg ×ˢ nonnegSpatialFESpaceM a b M deg

theorem admissibleDiscretePrimalSet_def :
    admissibleDiscretePrimalSet (N := N) T a b N_T M deg =
      posDensitySpaceW (N := N) T a b N_T M deg ×ˢ nonnegSpatialFESpaceM a b M deg := by rfl

@[simp, grind =] theorem mem_admissibleDiscretePrimalSet_iff
    {p : PrimalTuple d N × SpaceField d} :
    p ∈ admissibleDiscretePrimalSet T a b N_T M deg ↔
      p.1 ∈ posDensitySpaceW T a b N_T M deg ∧ p.2 ∈ nonnegSpatialFESpaceM a b M deg := by rfl

/-- Convexity of `admissibleDiscretePrimalSet`. -/
theorem convex_admissibleDiscretePrimalSet :
    Convex ℝ (admissibleDiscretePrimalSet (N := N) T a b N_T M deg) :=
  convex_posDensitySpaceW.prod convex_nonnegSpatialFESpaceM

/-- Admissible dual finite element space `[V_h^{deg+1}]^N` for `φ_h`. -/
def discreteDualFESpace (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ) :
    Set (DualTuple d N) :=
  {φ | ∀ i, φ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)}

theorem discreteDualFESpace_def :
    discreteDualFESpace T a b N_T M deg =
      {φ : DualTuple d N | ∀ i, φ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)} := by rfl

@[simp, grind =] theorem mem_discreteDualFESpace_iff {φ : DualTuple d N} :
    φ ∈ discreteDualFESpace T a b N_T M deg ↔
      ∀ i, φ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) := by rfl

/-- Convexity of `discreteDualFESpace`. -/
theorem convex_discreteDualFESpace :
    Convex ℝ (discreteDualFESpace (N := N) T a b N_T M deg) := fun _ h₁ _ h₂ _ _ _ _ _ ↦
  mem_discreteDualFESpace_iff.mpr fun i ↦ Submodule.add_mem _
    (Submodule.smul_mem _ _ (mem_discreteDualFESpace_iff.mp h₁ i))
    (Submodule.smul_mem _ _ (mem_discreteDualFESpace_iff.mp h₂ i))

/-- Rewrites `discreteMFCLagrangian` cleanly in terms of `discreteMFCAction`, `discretePDEPairing`,
`discreteTerminalPairing`, and `discreteInitialPairing`. -/
theorem discreteMFCLagrangian_eq_action_sub_pairing (V₁ : Fin N → ℝ → ℝ)
    (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ) (ρ0_h : Fin N → SpaceField d)
    (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N) :
    discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h u.1 u.2.1 u.2.2 ϱ φ =
      discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2 -
        discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ +
        discreteTerminalPairing T a b M deg ϱ φ -
        discreteInitialPairing a b M deg ρ0_h φ := by
  rw [discreteMFCLagrangian_def, discretePDEPairing_def]

/-- One full iteration `(u_curr, ϱ_curr, φ_curr) ↦ (u_next, ϱ_next, φ_next)` of the discrete
G-prox PDHG algorithm `(3.8a)`–`(3.8d)`. -/
def IsPDHGStep (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ0_h : Fin N → SpaceField d) (σ_u σ_φ : ℝ)
    (u_curr : PrimalTuple d N) (ϱ_curr : SpaceField d) (φ_curr : DualTuple d N)
    (u_next : PrimalTuple d N) (ϱ_next : SpaceField d) (φ_next : DualTuple d N) : Prop :=
  (u_next, ϱ_next) ∈ admissibleDiscretePrimalSet T a b N_T M deg ∧
  φ_next ∈ discreteDualFESpace T a b N_T M deg ∧
  IsMaxOn (pdhgDualObjective T a b N_T M deg σ_φ ρ0_h u_curr.1 u_curr.2.1 u_curr.2.2 ϱ_curr φ_curr)
    (discreteDualFESpace T a b N_T M deg) φ_next ∧
  IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_curr (pdhgExtrapolate φ_curr φ_next))
    (nonnegSpatialFESpaceM a b M deg) ϱ_next ∧
  IsMinOn (pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr (pdhgExtrapolate φ_curr φ_next))
    (posDensitySpaceW T a b N_T M deg) u_next

theorem isPDHGStep_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (ρ0_h : Fin N → SpaceField d) (σ_u σ_φ : ℝ)
    (u_curr : PrimalTuple d N) (ϱ_curr : SpaceField d) (φ_curr : DualTuple d N)
    (u_next : PrimalTuple d N) (ϱ_next : SpaceField d) (φ_next : DualTuple d N) :
    IsPDHGStep T a b N_T M deg V₁ V₂ F ρ0_h σ_u σ_φ
        u_curr ϱ_curr φ_curr u_next ϱ_next φ_next ↔
      (u_next, ϱ_next) ∈ admissibleDiscretePrimalSet T a b N_T M deg ∧
      φ_next ∈ discreteDualFESpace T a b N_T M deg ∧
      IsMaxOn
        (pdhgDualObjective T a b N_T M deg σ_φ ρ0_h u_curr.1 u_curr.2.1 u_curr.2.2 ϱ_curr φ_curr)
        (discreteDualFESpace T a b N_T M deg) φ_next ∧
      IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_curr (pdhgExtrapolate φ_curr φ_next))
        (nonnegSpatialFESpaceM a b M deg) ϱ_next ∧
      IsMinOn
        (pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr (pdhgExtrapolate φ_curr φ_next))
        (posDensitySpaceW T a b N_T M deg) u_next := by rfl

/-- Linear primal-dual coupling `-discretePDEPairing u φ + discreteTerminalPairing ϱ φ` appearing
in `discreteMFCLagrangian`. -/
def pdhgCoupling (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N) : ℝ :=
  -discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ +
    discreteTerminalPairing T a b M deg ϱ φ

/-- Definitional unfolding of `pdhgCoupling`. -/
theorem pdhgCoupling_def (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N) :
    pdhgCoupling T a b N_T M deg u ϱ φ =
      -discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ +
        discreteTerminalPairing T a b M deg ϱ φ := by rfl

/-- Linear-combination identity for `pdhgCoupling` in the primal pair `(u, ϱ)`. -/
theorem pdhgCoupling_combo_left (c₁ c₂ : ℝ) (u₁ u₂ : PrimalTuple d N)
    (ϱ₁ ϱ₂ : SpaceField d) (φ : DualTuple d N) :
    pdhgCoupling T a b N_T M deg (c₁ • u₁ + c₂ • u₂) (c₁ • ϱ₁ + c₂ • ϱ₂) φ =
      c₁ * pdhgCoupling T a b N_T M deg u₁ ϱ₁ φ +
        c₂ * pdhgCoupling T a b N_T M deg u₂ ϱ₂ φ := by
  rw [pdhgCoupling_def, pdhgCoupling_def, pdhgCoupling_def]
  have hp : discretePDEPairing T a b N_T M deg (c₁ • u₁ + c₂ • u₂).1
      (c₁ • u₁ + c₂ • u₂).2.1 (c₁ • u₁ + c₂ • u₂).2.2 φ =
      c₁ * discretePDEPairing T a b N_T M deg u₁.1 u₁.2.1 u₁.2.2 φ +
        c₂ * discretePDEPairing T a b N_T M deg u₂.1 u₂.2.1 u₂.2.2 φ :=
    discretePDEPairing_combo_left c₁ c₂ u₁.1 u₂.1 u₁.2.1 u₂.2.1 u₁.2.2 u₂.2.2 φ
  have ht : discreteTerminalPairing T a b M deg (c₁ • ϱ₁ + c₂ • ϱ₂) φ =
      c₁ * discreteTerminalPairing T a b M deg ϱ₁ φ +
        c₂ * discreteTerminalPairing T a b M deg ϱ₂ φ := by
    simp only [discreteTerminalPairing_def, ← dsi_combo]
    refine dsi_congr fun _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hp, ht]; ring

/-- Subtraction identity for `pdhgCoupling` in the primal pair `(u, ϱ)`. -/
theorem pdhgCoupling_sub_left (u₁ u₂ : PrimalTuple d N)
    (ϱ₁ ϱ₂ : SpaceField d) (φ : DualTuple d N) :
    pdhgCoupling T a b N_T M deg (u₁ - u₂) (ϱ₁ - ϱ₂) φ =
      pdhgCoupling T a b N_T M deg u₁ ϱ₁ φ - pdhgCoupling T a b N_T M deg u₂ ϱ₂ φ := by
  have hu : u₁ - u₂ = (1 : ℝ) • u₁ + (-1 : ℝ) • u₂ := by
    refine Prod.ext (funext fun i ↦ funext fun t ↦ funext fun x ↦ ?_)
      (Prod.ext (funext fun i ↦ funext fun t ↦ funext fun x ↦ ?_)
        (funext fun i ↦ funext fun t ↦ funext fun x ↦ ?_))
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
    · simp [sub_eq_add_neg]
  have hϱ : ϱ₁ - ϱ₂ = (1 : ℝ) • ϱ₁ + (-1 : ℝ) • ϱ₂ := by
    ext x; simp [sub_eq_add_neg]
  rw [hu, hϱ, pdhgCoupling_combo_left]; ring

/-- Linear-combination identity for `pdhgCoupling` in the dual argument `φ` on `[V_h^{deg+1}]^N`. -/
theorem pdhgCoupling_combo_right (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (c₁ c₂ : ℝ) (u : PrimalTuple d N) (ϱ : SpaceField d)
    {φ₁ φ₂ : DualTuple d N} (hφ₁ : ∀ i, φ₁ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hφ₂ : ∀ i, φ₂ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    pdhgCoupling T a b N_T M deg u ϱ (c₁ • φ₁ + c₂ • φ₂) =
      c₁ * pdhgCoupling T a b N_T M deg u ϱ φ₁ +
        c₂ * pdhgCoupling T a b N_T M deg u ϱ φ₂ := by
  rw [pdhgCoupling_def, pdhgCoupling_def, pdhgCoupling_def]
  rw [discretePDEPairing_combo hT hNT hab hM c₁ c₂ _ _ _ hφ₁ hφ₂,
    (discreteSlice_combo c₁ c₂ ϱ 0 φ₁ φ₂).1]; ring

/-- Subtraction identity for `pdhgCoupling` in the dual argument `φ` on `[V_h^{deg+1}]^N`. -/
theorem pdhgCoupling_sub_right (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (u : PrimalTuple d N) (ϱ : SpaceField d)
    {φ₁ φ₂ : DualTuple d N} (hφ₁ : ∀ i, φ₁ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1))
    (hφ₂ : ∀ i, φ₂ i ∈ spacetimeFESpaceV T a b N_T M (deg + 1)) :
    pdhgCoupling T a b N_T M deg u ϱ (φ₁ - φ₂) =
      pdhgCoupling T a b N_T M deg u ϱ φ₁ - pdhgCoupling T a b N_T M deg u ϱ φ₂ := by
  have hφ : φ₁ - φ₂ = (1 : ℝ) • φ₁ + (-1 : ℝ) • φ₂ := by ext; simp [sub_eq_add_neg]
  rw [hφ, pdhgCoupling_combo_right hT hNT hab hM 1 (-1) u ϱ hφ₁ hφ₂]; ring

/-- Discrete spacetime `L^2` inner product `(u, v)_h` on `PrimalTuple d N`. -/
def discretePrimalInner (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (u v : PrimalTuple d N) : ℝ :=
  discreteSpacetimeIntegral T a b N_T M deg fun t x ↦ ∑ i : Fin N,
    (u.1 i t x * v.1 i t x + ⟪u.2.1 i t x, v.2.1 i t x⟫_ℝ + u.2.2 i t x * v.2.2 i t x)

/-- Definitional unfolding of `discretePrimalInner`. -/
theorem discretePrimalInner_def (u v : PrimalTuple d N) :
    discretePrimalInner T a b N_T M deg u v =
      discreteSpacetimeIntegral T a b N_T M deg fun t x ↦ ∑ i : Fin N,
        (u.1 i t x * v.1 i t x + ⟪u.2.1 i t x, v.2.1 i t x⟫_ℝ +
          u.2.2 i t x * v.2.2 i t x) := by rfl

/-- Directional expansion of `discretePrimalSqDist` along `(1 - t) • u_next + t • u_star`. -/
theorem discretePrimalSqDist_combo_left (t : ℝ) (u_next u_star u_curr : PrimalTuple d N) :
    discretePrimalSqDist T a b N_T M deg ((1 - t) • u_next + t • u_star) u_curr -
        discretePrimalSqDist T a b N_T M deg u_next u_curr =
      2 * t * discretePrimalInner T a b N_T M deg (u_next - u_curr) (u_star - u_next) +
        t ^ 2 * discretePrimalSqDist T a b N_T M deg u_star u_next := by
  simp only [discretePrimalSqDist_def, discretePrimalInner_def, discreteSpacetimeIntegral_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun xj _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set q := timeQuadNode T N_T deg ti; set y := spaceQuadNode a b M deg xj
  have h1 : ((1 - t) • u_next + t • u_star).1 i q y - u_curr.1 i q y =
      (u_next.1 i q y - u_curr.1 i q y) + t * (u_star.1 i q y - u_next.1 i q y) := by
    change (1 - t) * u_next.1 i q y + t * u_star.1 i q y - u_curr.1 i q y = _
    ring
  have h2 : ((1 - t) • u_next + t • u_star).2.1 i q y - u_curr.2.1 i q y =
      (u_next.2.1 i q y - u_curr.2.1 i q y) + t • (u_star.2.1 i q y - u_next.2.1 i q y) := by
    change (1 - t) • u_next.2.1 i q y + t • u_star.2.1 i q y - u_curr.2.1 i q y = _
    module
  have h3 : ((1 - t) • u_next + t • u_star).2.2 i q y - u_curr.2.2 i q y =
      (u_next.2.2 i q y - u_curr.2.2 i q y) + t * (u_star.2.2 i q y - u_next.2.2 i q y) := by
    change (1 - t) * u_next.2.2 i q y + t * u_star.2.2 i q y - u_curr.2.2 i q y = _
    ring
  have hn :
      ‖(u_next.2.1 i q y - u_curr.2.1 i q y) + t • (u_star.2.1 i q y - u_next.2.1 i q y)‖ ^ 2 =
      ‖u_next.2.1 i q y - u_curr.2.1 i q y‖ ^ 2 +
        2 * t * ⟪u_next.2.1 i q y - u_curr.2.1 i q y, u_star.2.1 i q y - u_next.2.1 i q y⟫_ℝ +
        t ^ 2 * ‖u_star.2.1 i q y - u_next.2.1 i q y‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h1, h2, h3, hn]
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  ring

/-- Polarization three-point identity for `discretePrimalInner` and `discretePrimalSqDist`. -/
theorem discretePrimalSqDist_polar (u_next u_curr u_star : PrimalTuple d N) :
    2 * discretePrimalInner T a b N_T M deg (u_curr - u_next) (u_next - u_star) =
      discretePrimalSqDist T a b N_T M deg u_curr u_star -
        discretePrimalSqDist T a b N_T M deg u_next u_star -
        discretePrimalSqDist T a b N_T M deg u_next u_curr := by
  simp only [discretePrimalSqDist_def, discretePrimalInner_def, discreteSpacetimeIntegral_def,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun xj _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set q := timeQuadNode T N_T deg ti; set y := spaceQuadNode a b M deg xj
  have hvec : 2 * ⟪u_curr.2.1 i q y - u_next.2.1 i q y, u_next.2.1 i q y - u_star.2.1 i q y⟫_ℝ =
      ‖u_curr.2.1 i q y - u_star.2.1 i q y‖ ^ 2 -
        ‖u_next.2.1 i q y - u_star.2.1 i q y‖ ^ 2 -
        ‖u_next.2.1 i q y - u_curr.2.1 i q y‖ ^ 2 := by
    have h := norm_add_sq_real (u_next.2.1 i q y - u_star.2.1 i q y)
      (u_curr.2.1 i q y - u_next.2.1 i q y)
    rw [show (u_next.2.1 i q y - u_star.2.1 i q y) + (u_curr.2.1 i q y - u_next.2.1 i q y) =
      u_curr.2.1 i q y - u_star.2.1 i q y by abel,
      norm_sub_rev (u_curr.2.1 i q y) (u_next.2.1 i q y)] at h
    have hcomm := real_inner_comm (u_curr.2.1 i q y - u_next.2.1 i q y)
      (u_next.2.1 i q y - u_star.2.1 i q y)
    linarith
  simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply]
  have hsc1 : 2 * ((u_curr.1 i q y - u_next.1 i q y) * (u_next.1 i q y - u_star.1 i q y)) =
      (u_curr.1 i q y - u_star.1 i q y) ^ 2 - (u_next.1 i q y - u_star.1 i q y) ^ 2 -
        (u_next.1 i q y - u_curr.1 i q y) ^ 2 := by ring
  have hsc2 : 2 * ((u_curr.2.2 i q y - u_next.2.2 i q y) * (u_next.2.2 i q y - u_star.2.2 i q y)) =
      (u_curr.2.2 i q y - u_star.2.2 i q y) ^ 2 - (u_next.2.2 i q y - u_star.2.2 i q y) ^ 2 -
        (u_next.2.2 i q y - u_curr.2.2 i q y) ^ 2 := by ring
  calc _ = (timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj) *
        (2 * ((u_curr.1 i q y - u_next.1 i q y) * (u_next.1 i q y - u_star.1 i q y)) +
          2 * ⟪u_curr.2.1 i q y - u_next.2.1 i q y, u_next.2.1 i q y - u_star.2.1 i q y⟫_ℝ +
          2 * ((u_curr.2.2 i q y - u_next.2.2 i q y) * (u_next.2.2 i q y - u_star.2.2 i q y))) := by
        ring
    _ = _ := by rw [hsc1, hvec, hsc2]; ring

private lemma le_of_le_add_mul_Ioc {A B C : ℝ} (hC : 0 ≤ C)
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → A ≤ B + t * C) : A ≤ B := by
  by_contra hlt; push Not at hlt
  have hAB : 0 < A - B := sub_pos.mpr hlt
  set t := min 1 ((A - B) / (2 * (C + 1)))
  have ht0 : 0 < t := lt_min zero_lt_one (by positivity)
  have ht1 : t ≤ 1 := min_le_left _ _
  have ht2 : t ≤ (A - B) / (2 * (C + 1)) := min_le_right _ _
  have h1 := h t ht0 ht1
  have h2 : t * C ≤ ((A - B) / (2 * (C + 1))) * C := mul_le_mul_of_nonneg_right ht2 hC
  have h3 : ((A - B) / (2 * (C + 1))) * C ≤ (A - B) / 2 := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
  linarith

/-- First-order variational inequality for a convex physical primal proximal step on
`posDensitySpaceW`. -/
theorem primal_prox_step_vi (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    {σ_u : ℝ} (hσ_u : 0 < σ_u)
    (hH_conv : ConvexOn ℝ (posDensitySpaceW T a b N_T M deg)
      (fun u ↦ discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2))
    (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N) {u_next u : PrimalTuple d N}
    (hu_next : u_next ∈ posDensitySpaceW T a b N_T M deg)
    (hu : u ∈ posDensitySpaceW T a b N_T M deg)
    (hmin : IsMinOn (pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde)
      (posDensitySpaceW T a b N_T M deg) u_next) :
    discreteMFCAction T a b N_T M deg V₁ V₂ F u_next.1 u_next.2.1 u_next.2.2 -
        discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2 -
        discretePDEPairing T a b N_T M deg
          (u_next.1 - u.1) (u_next.2.1 - u.2.1) (u_next.2.2 - u.2.2) φ_tilde ≤
      (1 / σ_u) * discretePrimalInner T a b N_T M deg (u_curr - u_next) (u_next - u) := by
  have hC : 0 ≤ (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u u_next :=
    mul_nonneg (by positivity) (discretePrimalSqDist_nonneg hT hNT hab hM u u_next)
  have hinner_neg : discretePrimalInner T a b N_T M deg (u_curr - u_next) (u_next - u) =
      discretePrimalInner T a b N_T M deg (u_next - u_curr) (u - u_next) := by
    simp only [discretePrimalInner_def]
    refine dsti_congr fun ti xj ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, inner_sub_left, inner_sub_right]
    ring
  rw [hinner_neg]
  refine le_of_le_add_mul_Ioc hC fun t ht0 ht1 ↦ ?_
  have hu_t_mem : (1 - t) • u_next + t • u ∈ posDensitySpaceW T a b N_T M deg :=
    convex_posDensitySpaceW hu_next hu (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  have hle := isMinOn_iff.mp hmin _ hu_t_mem
  rw [pdhgPrimalObjective_def, pdhgPrimalObjective_def] at hle
  have hconv := hH_conv.2 hu_next hu (sub_nonneg.mpr ht1) ht0.le (sub_add_cancel 1 t)
  simp only [smul_eq_mul] at hconv
  have hpd_t : discretePDEPairing T a b N_T M deg ((1 - t) • u_next + t • u).1
      ((1 - t) • u_next + t • u).2.1 ((1 - t) • u_next + t • u).2.2 φ_tilde =
      (1 - t) * discretePDEPairing T a b N_T M deg u_next.1 u_next.2.1 u_next.2.2 φ_tilde +
        t * discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ_tilde :=
    discretePDEPairing_combo_left (1 - t) t u_next.1 u.1 u_next.2.1 u.2.1 u_next.2.2 u.2.2 φ_tilde
  have hpd_sub : discretePDEPairing T a b N_T M deg
      (u_next.1 - u.1) (u_next.2.1 - u.2.1) (u_next.2.2 - u.2.2) φ_tilde =
      discretePDEPairing T a b N_T M deg u_next.1 u_next.2.1 u_next.2.2 φ_tilde -
        discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ_tilde := by
    have h1 : u_next.1 - u.1 = (1 : ℝ) • u_next.1 + (-1 : ℝ) • u.1 := by ext; simp [sub_eq_add_neg]
    have h2 : u_next.2.1 - u.2.1 = (1 : ℝ) • u_next.2.1 + (-1 : ℝ) • u.2.1 := by
      ext i s y r; simp [sub_eq_add_neg]
    have h3 : u_next.2.2 - u.2.2 = (1 : ℝ) • u_next.2.2 + (-1 : ℝ) • u.2.2 := by
      ext; simp [sub_eq_add_neg]
    rw [h1, h2, h3, discretePDEPairing_combo_left]; ring
  have hsq_t := discretePrimalSqDist_combo_left (T := T) (a := a) (b := b) (N_T := N_T)
    (M := M) (deg := deg) t u_next u u_curr
  have hmul_t : t * (discreteMFCAction T a b N_T M deg V₁ V₂ F u_next.1 u_next.2.1 u_next.2.2 -
        discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2 -
        discretePDEPairing T a b N_T M deg
          (u_next.1 - u.1) (u_next.2.1 - u.2.1) (u_next.2.2 - u.2.2) φ_tilde) ≤
      t * ((1 / σ_u) * discretePrimalInner T a b N_T M deg (u_next - u_curr) (u - u_next) +
        t * ((1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u u_next)) := by
    have hsq_div : (1 / (2 * σ_u)) *
        (discretePrimalSqDist T a b N_T M deg ((1 - t) • u_next + t • u) u_curr -
          discretePrimalSqDist T a b N_T M deg u_next u_curr) =
        t * ((1 / σ_u) * discretePrimalInner T a b N_T M deg (u_next - u_curr) (u - u_next)) +
          t * (t * ((1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u u_next)) := by
      rw [hsq_t]; field_simp
    rw [hpd_t] at hle
    rw [hpd_sub]
    linarith [hconv, hle, hsq_div]
  exact le_of_mul_le_mul_left hmul_t ht0

/-- **Fixed-point saddle-point equivalence**: for `0 < σ_u`, `0 < σ_φ`, and any action `H_h`
convex on `posDensitySpaceW`, an admissible triple `(u*, ϱ*, φ*)` is a fixed point of
`IsPDHGStep` if and only if `((u*, ϱ*), φ*)` is a saddle point of `discreteMFCLagrangian` on
`admissibleDiscretePrimalSet × discreteDualFESpace`. -/
theorem isPDHGStep_fixed_iff_isSaddlePointOn (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (V₁ : Fin N → ℝ → ℝ)
    (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ) (ρ0_h : Fin N → SpaceField d)
    {σ_u σ_φ : ℝ} (hσ_u : 0 < σ_u) (hσ_φ : 0 < σ_φ)
    (hH_conv : ConvexOn ℝ (posDensitySpaceW T a b N_T M deg)
      (fun u ↦ discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2))
    {u_star : PrimalTuple d N} {ϱ_star : SpaceField d} {φ_star : DualTuple d N}
    (hu_star : (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_star : φ_star ∈ discreteDualFESpace T a b N_T M deg) :
    IsPDHGStep T a b N_T M deg V₁ V₂ F ρ0_h σ_u σ_φ
        u_star ϱ_star φ_star u_star ϱ_star φ_star ↔
      IsSaddlePointOn (admissibleDiscretePrimalSet T a b N_T M deg)
        (discreteDualFESpace T a b N_T M deg)
        (fun p φ ↦ discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
          p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
        (u_star, ϱ_star) φ_star := by
  have hu_star' := mem_admissibleDiscretePrimalSet_iff.mp hu_star
  have hφ_star' := mem_discreteDualFESpace_iff.mp hφ_star
  have hext_fix : pdhgExtrapolate φ_star φ_star = φ_star := by
    ext i t x; simp only [pdhgExtrapolate_apply]; ring
  have hbil_zero (ψ : DualTuple d N) :
      discreteDualBilinearForm T a b N_T M deg (φ_star - φ_star) ψ = 0 := by
    have h0 : φ_star - φ_star = (0 : ℝ) • φ_star + (0 : ℝ) • φ_star := by ext; simp
    rw [h0, discreteDualBilinearForm_comm,
      discreteDualBilinearForm_combo_right hT hNT hab hM 0 0 ψ hφ_star' hφ_star']
    simp
  have hlag_eq (u : PrimalTuple d N) (ϱ : SpaceField d) (φ : DualTuple d N) :
      discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h u.1 u.2.1 u.2.2 ϱ φ =
        discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2 +
          pdhgCoupling T a b N_T M deg u ϱ φ - discreteInitialPairing a b M deg ρ0_h φ := by
    rw [discreteMFCLagrangian_eq_action_sub_pairing, pdhgCoupling_def]; ring
  have hdual_iff : IsMaxOn
        (pdhgDualObjective T a b N_T M deg σ_φ ρ0_h u_star.1 u_star.2.1 u_star.2.2 ϱ_star φ_star)
        (discreteDualFESpace T a b N_T M deg) φ_star ↔
      ∀ φ ∈ discreteDualFESpace T a b N_T M deg,
        discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
            u_star.1 u_star.2.1 u_star.2.2 ϱ_star φ ≤
          discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
            u_star.1 u_star.2.1 u_star.2.2 ϱ_star φ_star := by
    rw [discreteDualFESpace_def, isMaxOn_pdhgDualObjective_iff_variational hT hNT hab hM hσ_φ ρ0_h
      u_star.1 u_star.2.1 u_star.2.2 ϱ_star hφ_star' hφ_star']
    refine ⟨fun hvar φ hφ ↦ ?_, fun hmax ψ hψ ↦ ?_⟩
    · have hφ' := mem_discreteDualFESpace_iff.mp hφ
      have hψ : ∀ i, (φ - φ_star) i ∈ spacetimeFESpaceV T a b N_T M (deg + 1) :=
        fun i ↦ Submodule.sub_mem _ (hφ' i) (hφ_star' i)
      have hv := hvar (φ - φ_star) hψ
      rw [hbil_zero] at hv
      have hdiff : discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
            u_star.1 u_star.2.1 u_star.2.2 ϱ_star φ -
          discreteMFCLagrangian T a b N_T M deg V₁ V₂ F ρ0_h
            u_star.1 u_star.2.1 u_star.2.2 ϱ_star φ_star =
          pdhgCoupling T a b N_T M deg u_star ϱ_star (φ - φ_star) -
            discreteInitialPairing a b M deg ρ0_h (φ - φ_star) := by
        rw [hlag_eq, hlag_eq, pdhgCoupling_sub_right hT hNT hab hM u_star ϱ_star hφ' hφ_star']
        have hinit : discreteInitialPairing a b M deg ρ0_h (φ - φ_star) =
            discreteInitialPairing a b M deg ρ0_h φ -
              discreteInitialPairing a b M deg ρ0_h φ_star := by
          have hφ_sub : φ - φ_star = (1 : ℝ) • φ + (-1 : ℝ) • φ_star := by
            ext; simp [sub_eq_add_neg]
          rw [hφ_sub, (discreteSlice_combo (T := T) 1 (-1) ϱ_star ρ0_h φ φ_star).2]; ring
        rw [hinit]; ring
      have hv' : σ_φ * (pdhgCoupling T a b N_T M deg u_star ϱ_star (φ - φ_star) -
          discreteInitialPairing a b M deg ρ0_h (φ - φ_star)) = 0 := by
        rw [pdhgCoupling_def]; linarith
      have h0 := (mul_eq_zero.mp hv').resolve_left hσ_φ.ne'
      linarith
    · rw [hbil_zero]
      have hplus : φ_star + ψ ∈ discreteDualFESpace T a b N_T M deg :=
        mem_discreteDualFESpace_iff.mpr fun i ↦ Submodule.add_mem _ (hφ_star' i) (hψ i)
      have hminus : φ_star - ψ ∈ discreteDualFESpace T a b N_T M deg :=
        mem_discreteDualFESpace_iff.mpr fun i ↦ Submodule.sub_mem _ (hφ_star' i) (hψ i)
      have h1 := hmax (φ_star + ψ) hplus
      have h2 := hmax (φ_star - ψ) hminus
      rw [hlag_eq, hlag_eq] at h1 h2
      have hcp : pdhgCoupling T a b N_T M deg u_star ϱ_star (φ_star + ψ) =
          pdhgCoupling T a b N_T M deg u_star ϱ_star φ_star +
            pdhgCoupling T a b N_T M deg u_star ϱ_star ψ := by
        have h : φ_star + ψ = (1 : ℝ) • φ_star + (1 : ℝ) • ψ := by ext; simp
        rw [h, pdhgCoupling_combo_right hT hNT hab hM 1 1 u_star ϱ_star hφ_star' hψ]; ring
      have hcm : pdhgCoupling T a b N_T M deg u_star ϱ_star (φ_star - ψ) =
          pdhgCoupling T a b N_T M deg u_star ϱ_star φ_star -
            pdhgCoupling T a b N_T M deg u_star ϱ_star ψ :=
        pdhgCoupling_sub_right hT hNT hab hM u_star ϱ_star hφ_star' hψ
      have hip : discreteInitialPairing a b M deg ρ0_h (φ_star + ψ) =
          discreteInitialPairing a b M deg ρ0_h φ_star +
            discreteInitialPairing a b M deg ρ0_h ψ := by
        have h : φ_star + ψ = (1 : ℝ) • φ_star + (1 : ℝ) • ψ := by ext; simp
        rw [h, (discreteSlice_combo (T := T) 1 1 ϱ_star ρ0_h φ_star ψ).2]; ring
      have him : discreteInitialPairing a b M deg ρ0_h (φ_star - ψ) =
          discreteInitialPairing a b M deg ρ0_h φ_star -
            discreteInitialPairing a b M deg ρ0_h ψ := by
        have h : φ_star - ψ = (1 : ℝ) • φ_star + (-1 : ℝ) • ψ := by ext; simp [sub_eq_add_neg]
        rw [h, (discreteSlice_combo (T := T) 1 (-1) ϱ_star ρ0_h φ_star ψ).2]; ring
      rw [hcp, hip] at h1
      rw [hcm, him] at h2
      have hc0 : pdhgCoupling T a b N_T M deg u_star ϱ_star ψ -
          discreteInitialPairing a b M deg ρ0_h ψ = 0 := by linarith
      rw [pdhgCoupling_def] at hc0
      have hmul : σ_φ * (-discretePDEPairing T a b N_T M deg u_star.1 u_star.2.1 u_star.2.2 ψ +
          discreteTerminalPairing T a b M deg ϱ_star ψ -
          discreteInitialPairing a b M deg ρ0_h ψ) = 0 := by rw [hc0, mul_zero]
      linarith
  have hterm_iff : IsMinOn (pdhgTerminalObjective T a b M deg σ_u ϱ_star φ_star)
        (nonnegSpatialFESpaceM a b M deg) ϱ_star ↔
      ∀ ϱ ∈ nonnegSpatialFESpaceM a b M deg,
        discreteTerminalPairing T a b M deg ϱ_star φ_star ≤
          discreteTerminalPairing T a b M deg ϱ φ_star := by
    rw [isMinOn_pdhgTerminalObjective_nonneg_iff_vi hab hM hσ_u ϱ_star φ_star hu_star'.2]
    refine ⟨fun hvi ϱ hϱ ↦ ?_, fun hle ν hν ↦ ?_⟩
    · have h0 := hvi ϱ hϱ
      have heq : discreteSpatialIntegral a b M deg (fun x ↦
          (ϱ_star x - ϱ_star x + σ_u * ∑ i : Fin N, φ_star i T x) * (ϱ x - ϱ_star x)) =
          σ_u * (discreteTerminalPairing T a b M deg ϱ φ_star -
            discreteTerminalPairing T a b M deg ϱ_star φ_star) := by
        rw [discreteTerminalPairing_def, discreteTerminalPairing_def,
          discreteSpatialIntegral_def, discreteSpatialIntegral_def, discreteSpatialIntegral_def,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq] at h0
      exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left hσ_u).mp h0)
    · have heq : discreteSpatialIntegral a b M deg (fun x ↦
          (ϱ_star x - ϱ_star x + σ_u * ∑ i : Fin N, φ_star i T x) * (ν x - ϱ_star x)) =
          σ_u * (discreteTerminalPairing T a b M deg ν φ_star -
            discreteTerminalPairing T a b M deg ϱ_star φ_star) := by
        rw [discreteTerminalPairing_def, discreteTerminalPairing_def,
          discreteSpatialIntegral_def, discreteSpatialIntegral_def, discreteSpatialIntegral_def,
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]
      exact mul_nonneg hσ_u.le (sub_nonneg.mpr (hle ν hν))
  have hphys_iff : IsMinOn (pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_star φ_star)
        (posDensitySpaceW T a b N_T M deg) u_star ↔
      ∀ u ∈ posDensitySpaceW T a b N_T M deg,
        discreteMFCAction T a b N_T M deg V₁ V₂ F u_star.1 u_star.2.1 u_star.2.2 -
            discretePDEPairing T a b N_T M deg u_star.1 u_star.2.1 u_star.2.2 φ_star ≤
          discreteMFCAction T a b N_T M deg V₁ V₂ F u.1 u.2.1 u.2.2 -
            discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ_star := by
    rw [isMinOn_iff]; refine ⟨fun hmin u hu ↦ ?_, fun hle u hu ↦ ?_⟩
    · have hvi := primal_prox_step_vi hT hNT hab hM V₁ V₂ F hσ_u hH_conv u_star φ_star
        hu_star'.1 hu (isMinOn_iff.mpr hmin)
      have hself : discretePrimalInner T a b N_T M deg (u_star - u_star) (u_star - u) = 0 := by
        simp only [discretePrimalInner_def, discreteSpacetimeIntegral_def]
        exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp
      have hpd_sub : discretePDEPairing T a b N_T M deg
          (u_star.1 - u.1) (u_star.2.1 - u.2.1) (u_star.2.2 - u.2.2) φ_star =
          discretePDEPairing T a b N_T M deg u_star.1 u_star.2.1 u_star.2.2 φ_star -
            discretePDEPairing T a b N_T M deg u.1 u.2.1 u.2.2 φ_star := by
        have h1 : u_star.1 - u.1 = (1 : ℝ) • u_star.1 + (-1 : ℝ) • u.1 := by
          ext; simp [sub_eq_add_neg]
        have h2 : u_star.2.1 - u.2.1 = (1 : ℝ) • u_star.2.1 + (-1 : ℝ) • u.2.1 := by
          ext i s y r; simp [sub_eq_add_neg]
        have h3 : u_star.2.2 - u.2.2 = (1 : ℝ) • u_star.2.2 + (-1 : ℝ) • u.2.2 := by
          ext; simp [sub_eq_add_neg]
        rw [h1, h2, h3, discretePDEPairing_combo_left]; ring
      rw [hself, mul_zero, hpd_sub] at hvi
      linarith
    · rw [pdhgPrimalObjective_def, pdhgPrimalObjective_def, discretePrimalSqDist_self, mul_zero,
        add_zero]
      have hnn := mul_nonneg (by positivity : 0 ≤ 1 / (2 * σ_u))
        (discretePrimalSqDist_nonneg (deg := deg) hT hNT hab hM u u_star)
      linarith [hle u hu]
  rw [isPDHGStep_def, hext_fix, hdual_iff, hterm_iff, hphys_iff]
  refine ⟨fun ⟨_, _, hd, ht, hp⟩ ⟨u, ϱ⟩ huϱ φ hφ ↦ ?_,
    fun hsad ↦ ⟨hu_star, hφ_star, fun φ hφ ↦ hsad (u_star, ϱ_star) hu_star φ hφ,
      fun ϱ hϱ ↦ ?_, fun u hu ↦ ?_⟩⟩
  · have huϱ' := mem_admissibleDiscretePrimalSet_iff.mp huϱ
    have h1 := hd φ hφ
    have h2 := ht ϱ huϱ'.2
    have h3 := hp u huϱ'.1
    dsimp only
    simp only [hlag_eq, pdhgCoupling_def] at h1 ⊢
    linarith
  · have h := hsad (u_star, ϱ) (mem_admissibleDiscretePrimalSet_iff.mpr ⟨hu_star'.1, hϱ⟩)
      φ_star hφ_star
    dsimp only at h
    simp only [hlag_eq, pdhgCoupling_def] at h
    linarith
  · have h := hsad (u, ϱ_star) (mem_admissibleDiscretePrimalSet_iff.mpr ⟨hu, hu_star'.2⟩)
      φ_star hφ_star
    dsimp only at h
    simp only [hlag_eq, pdhgCoupling_def] at h
    linarith

/-- Specialization of `isPDHGStep_fixed_iff_isSaddlePointOn` to the Onsager-Boltzmann action
(`0 < α`, `∀ i, 0 ≤ β i`). -/
theorem isPDHGStep_fixed_iff_isSaddlePointOn_onsagerBoltzmann (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) {α : ℝ} (hα : 0 < α) {β : Fin N → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (ρ0_h : Fin N → SpaceField d) {σ_u σ_φ : ℝ} (hσ_u : 0 < σ_u)
    (hσ_φ : 0 < σ_φ) {u_star : PrimalTuple d N} {ϱ_star : SpaceField d}
    {φ_star : DualTuple d N}
    (hu_star : (u_star, ϱ_star) ∈ admissibleDiscretePrimalSet T a b N_T M deg)
    (hφ_star : φ_star ∈ discreteDualFESpace T a b N_T M deg) :
    IsPDHGStep T a b N_T M deg (fun _ ↦ onsagerDriftMobility)
        (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
        ρ0_h σ_u σ_φ u_star ϱ_star φ_star u_star ϱ_star φ_star ↔
      IsSaddlePointOn (admissibleDiscretePrimalSet T a b N_T M deg)
        (discreteDualFESpace T a b N_T M deg)
        (fun p φ ↦ discreteMFCLagrangian T a b N_T M deg (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility α) (fun i ↦ boltzmannPotentialDensity (β i))
          ρ0_h p.1.1 p.1.2.1 p.1.2.2 p.2 φ)
        (u_star, ϱ_star) φ_star :=
  isPDHGStep_fixed_iff_isSaddlePointOn hT hNT hab hM _ _ _ ρ0_h hσ_u hσ_φ
    ((convexOn_discreteMFCAction_onsagerBoltzmann hT hNT hab hM hα hβ).subset
      (fun _ hu ↦ (mem_posDensitySpaceW_iff.mp hu).2.2.2) convex_posDensitySpaceW)
    hu_star hφ_star

end SaddlePointAndInit

end Papers.arxiv_2404_01586
end
end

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

public import Papers.arxiv_2404_01586.PDHGDualForm

/-!
# Physical Primal Proximal Step, Pointwise Decoupling, and Flux/Source Elimination

Formalizes the discrete physical spacetime `L^2` distance, the physical PDHG proximal objective,
shifted proximal centers, the Section 3.2.3 `(3.16)` frozen-`u_h^k` mismatch counterexample on
`unitCube3D`, quadrature-point parallel decoupling, closed-form elimination of fluxes and reaction
sources, and convexity of the reduced mobility-inverse terms (`arXiv:2404.01586v1`, Section 3.2,
eq. `(3.8d)`, Section 3.2.3, eqs. `(3.15)`–`(3.18)`, and Section 4.1). All declarations depend only
on standard Lean axioms.

## Main declarations

* `discretePrimalSqDist`, `discretePrimalSqDist_nonneg`, `discretePrimalSqDist_self`,
  `discretePrimalSqDist_comm`: discrete spacetime squared `L^2` distance on `PrimalTuple`.
* `pdhgPrimalObjective`, `pdhgProxCenterRho`, `pdhgProxCenterFlux`, `pdhgProxCenterSource`,
  `pdhgShiftedObjective`, `pdhgLiteralEq316Objective`, `pdhgShiftedObjective_eq_add_const`,
  `isMinOn_pdhgPrimalObjective_iff_shifted`, `errata_eq316_minimizer_mismatch_counterexample`:
  physical proximal objective, repaired proximal-center form, and frozen-`u_h^k` counterexample.
* `pdhgPointwisePrimalObj`, `isMinOn_pdhgPrimalObjective_iff_pointwise`, `pdhgOptimalFlux`,
  `pdhgOptimalSource`, `pdhgReducedDensityObj`, `isMinOn_pointwise_iff_reduced`,
  `convexOn_const_div_two_mul_add_of_concaveOn`: quadrature decoupling, closed-form flux/source
  elimination, and reduced density objective convexity helper.

## Source correspondence

* `arXiv:2404.01586v1`, Section 3.2, eq. `(3.8d)`, Section 3.2.3, eqs. `(3.15)`–`(3.18)`, and
  Section 4.1: `discretePrimalSqDist`, `pdhgPrimalObjective`, `pdhgProxCenterRho`,
  `pdhgProxCenterFlux`, `pdhgProxCenterSource`, `pdhgShiftedObjective`,
  `pdhgLiteralEq316Objective`, `pdhgShiftedObjective_eq_add_const`,
  `isMinOn_pdhgPrimalObjective_iff_shifted`, `errata_eq316_minimizer_mismatch_counterexample`,
  `pdhgPointwisePrimalObj`, `isMinOn_pdhgPrimalObjective_iff_pointwise`, `pdhgOptimalFlux`,
  `pdhgOptimalSource`, `pdhgReducedDensityObj`, `isMinOn_pointwise_iff_reduced`,
  `convexOn_const_div_two_mul_add_of_concaveOn`.

## Formalization Notes

* In `arXiv:2404.01586v1`, Section 3.2.3, eq. `(3.16)` writes
  `(u_h^k - \bar u_h, u_h^k - \bar u_h)_{\Omega_{t,h}}` with frozen `u_h^k` instead of `u_h`;
  `errata_eq316_minimizer_mismatch_counterexample` shows on `[0, 1]^3` that literal `(3.16)` has
  zero optimal flux whereas `(3.8d)` and `(3.17)` yield a nonzero optimal flux, and
  `isMinOn_pdhgPrimalObjective_iff_shifted` proves equivalence for `(u_h - \bar u_h)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2404_01586

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Polynomial Topology

/-! ### 1. Physical Primal Proximal Step, Decoupled Pointwise Solvers, and Reduction -/

section PrimalPhysicalStep

variable {d N : ℕ} {T : ℝ} {a b : Fin d → ℝ} {N_T : ℕ} {M : Fin d → ℕ} {deg : ℕ}

/-- Discrete spacetime squared `L^2` distance `‖u_h - v_h‖_h^2` between two physical tuples. -/
def discretePrimalSqDist (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (u_h v_h : PrimalTuple d N) : ℝ :=
  discreteSpacetimeIntegral T a b N_T M deg fun t x ↦ ∑ i : Fin N,
    ((u_h.1 i t x - v_h.1 i t x) ^ 2 + ‖u_h.2.1 i t x - v_h.2.1 i t x‖ ^ 2 +
      (u_h.2.2 i t x - v_h.2.2 i t x) ^ 2)

theorem discretePrimalSqDist_def (u_h v_h : PrimalTuple d N) :
    discretePrimalSqDist T a b N_T M deg u_h v_h = discreteSpacetimeIntegral T a b N_T M deg
      fun t x ↦ ∑ i : Fin N, ((u_h.1 i t x - v_h.1 i t x) ^ 2 +
        ‖u_h.2.1 i t x - v_h.2.1 i t x‖ ^ 2 + (u_h.2.2 i t x - v_h.2.2 i t x) ^ 2) := by rfl

/-- Nonnegativity of `discretePrimalSqDist`. -/
theorem discretePrimalSqDist_nonneg (hT : 0 < T) (hNT : 1 ≤ N_T) (hab : ∀ r, a r < b r)
    (hM : ∀ r, 1 ≤ M r) (u v : PrimalTuple d N) :
    0 ≤ discretePrimalSqDist T a b N_T M deg u v := by
  rw [discretePrimalSqDist_def, discreteSpacetimeIntegral_def]
  exact Finset.sum_nonneg fun ti _ ↦ Finset.sum_nonneg fun xj _ ↦
    mul_nonneg (mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)).le
      (Finset.sum_nonneg fun _ _ ↦ add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))
        (sq_nonneg _))

/-- Vanishing of `discretePrimalSqDist` on identical arguments. -/
@[simp] theorem discretePrimalSqDist_self (u : PrimalTuple d N) :
    discretePrimalSqDist T a b N_T M deg u u = 0 := by
  rw [discretePrimalSqDist_def, discreteSpacetimeIntegral_def]
  exact Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp

/-- Symmetry of `discretePrimalSqDist`. -/
theorem discretePrimalSqDist_comm (u v : PrimalTuple d N) :
    discretePrimalSqDist T a b N_T M deg u v = discretePrimalSqDist T a b N_T M deg v u := by
  rw [discretePrimalSqDist_def, discretePrimalSqDist_def]
  refine dsti_congr fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [norm_sub_rev]; ring

/-- Physical primal proximal objective minimized in Step 3 of PDHG. -/
def pdhgPrimalObjective (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ) (σ_u : ℝ)
    (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N) (u_h : PrimalTuple d N) : ℝ :=
  discreteMFCAction T a b N_T M deg V₁ V₂ F u_h.1 u_h.2.1 u_h.2.2 -
    discretePDEPairing T a b N_T M deg u_h.1 u_h.2.1 u_h.2.2 φ_tilde +
    (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u_h u_curr

theorem pdhgPrimalObjective_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (σ_u : ℝ) (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N) (u_h : PrimalTuple d N) :
    pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde u_h =
      discreteMFCAction T a b N_T M deg V₁ V₂ F u_h.1 u_h.2.1 u_h.2.2 -
        discretePDEPairing T a b N_T M deg u_h.1 u_h.2.1 u_h.2.2 φ_tilde +
        (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u_h u_curr := by rfl

/-- Shifted proximal density center
`\bar\rho_{i,h} = \rho_{i,h}^k + \sigma_u \partial_t\tilde\phi`. -/
def pdhgProxCenterRho (σ_u : ℝ) (ρ_curr : Fin N → SpacetimeScalar d) (φ_tilde : DualTuple d N)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ρ_curr i t x + σ_u * deriv (fun τ ↦ φ_tilde i τ x) t

theorem pdhgProxCenterRho_def (σ_u : ℝ) (ρ_curr : Fin N → SpacetimeScalar d)
    (φ_tilde : DualTuple d N) (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgProxCenterRho σ_u ρ_curr φ_tilde i t x =
      ρ_curr i t x + σ_u * deriv (fun τ ↦ φ_tilde i τ x) t := by rfl

@[simp, grind =] theorem pdhgProxCenterRho_apply (σ_u : ℝ) (ρ_curr : Fin N → SpacetimeScalar d)
    (φ_tilde : DualTuple d N) (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgProxCenterRho σ_u ρ_curr φ_tilde i t x =
      ρ_curr i t x + σ_u * deriv (fun τ ↦ φ_tilde i τ x) t := by rfl

/-- Shifted proximal flux center `\bar m_{i,h} = m_{i,h}^k + \sigma_u \nabla\tilde\phi`. -/
def pdhgProxCenterFlux (σ_u : ℝ) (m_curr : Fin N → SpacetimeVec d) (φ_tilde : DualTuple d N)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  m_curr i t x + σ_u • euclidGrad (φ_tilde i t) x

theorem pdhgProxCenterFlux_def (σ_u : ℝ) (m_curr : Fin N → SpacetimeVec d)
    (φ_tilde : DualTuple d N) (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgProxCenterFlux σ_u m_curr φ_tilde i t x =
      m_curr i t x + σ_u • euclidGrad (φ_tilde i t) x := by rfl

@[simp, grind =] theorem pdhgProxCenterFlux_apply (σ_u : ℝ) (m_curr : Fin N → SpacetimeVec d)
    (φ_tilde : DualTuple d N) (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgProxCenterFlux σ_u m_curr φ_tilde i t x =
      m_curr i t x + σ_u • euclidGrad (φ_tilde i t) x := by rfl

/-- Shifted proximal reaction center
`\bar s_{i,h} = s_{i,h}^k + \sigma_u (\Gamma^\top\tilde\phi)_i`. -/
def pdhgProxCenterSource (σ_u : ℝ) (s_curr : DualTuple d N) (φ_tilde : DualTuple d N)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  s_curr i t x + σ_u * cycDiff (φ_tilde · t x) i

theorem pdhgProxCenterSource_def (σ_u : ℝ) (s_curr : DualTuple d N) (φ_tilde : DualTuple d N)
    (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgProxCenterSource σ_u s_curr φ_tilde i t x =
      s_curr i t x + σ_u * cycDiff (φ_tilde · t x) i := by rfl

@[simp, grind =] theorem pdhgProxCenterSource_apply (σ_u : ℝ) (s_curr : DualTuple d N)
    (φ_tilde : DualTuple d N) (i : Fin N) (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    pdhgProxCenterSource σ_u s_curr φ_tilde i t x =
      s_curr i t x + σ_u * cycDiff (φ_tilde · t x) i := by rfl

/-- Repaired proximal-center objective `H_h(u_h) + \frac{1}{2\sigma_u} \|u_h - \bar u_h\|_h^2`. -/
def pdhgShiftedObjective (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ) (σ_u : ℝ)
    (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N) (u_h : PrimalTuple d N) : ℝ :=
  discreteMFCAction T a b N_T M deg V₁ V₂ F u_h.1 u_h.2.1 u_h.2.2 +
    (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u_h
      (pdhgProxCenterRho σ_u u_curr.1 φ_tilde, pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde,
        pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde)

theorem pdhgShiftedObjective_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (σ_u : ℝ) (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N) (u_h : PrimalTuple d N) :
    pdhgShiftedObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde u_h =
      discreteMFCAction T a b N_T M deg V₁ V₂ F u_h.1 u_h.2.1 u_h.2.2 +
        (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u_h
          (pdhgProxCenterRho σ_u u_curr.1 φ_tilde, pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde,
            pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde) := by rfl

/-- Literal objective of `(3.16)` with frozen `u_curr` in the quadratic penalty. -/
def pdhgLiteralEq316Objective (T : ℝ) (a b : Fin d → ℝ) (N_T : ℕ) (M : Fin d → ℕ) (deg : ℕ)
    (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ) (σ_u : ℝ)
    (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N) (u_h : PrimalTuple d N) : ℝ :=
  discreteMFCAction T a b N_T M deg V₁ V₂ F u_h.1 u_h.2.1 u_h.2.2 +
    (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u_curr
      (pdhgProxCenterRho σ_u u_curr.1 φ_tilde, pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde,
        pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde)

theorem pdhgLiteralEq316Objective_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) (σ_u : ℝ) (u_curr : PrimalTuple d N) (φ_tilde : DualTuple d N)
    (u_h : PrimalTuple d N) :
    pdhgLiteralEq316Objective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde u_h =
      discreteMFCAction T a b N_T M deg V₁ V₂ F u_h.1 u_h.2.1 u_h.2.2 +
        (1 / (2 * σ_u)) * discretePrimalSqDist T a b N_T M deg u_curr
          (pdhgProxCenterRho σ_u u_curr.1 φ_tilde, pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde,
            pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde) := by rfl

/-- Exact constant-shift identity between `pdhgPrimalObjective` and `pdhgShiftedObjective`. -/
theorem pdhgShiftedObjective_eq_add_const (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) {σ_u : ℝ} (hσ_u : σ_u ≠ 0) (u_curr : PrimalTuple d N)
    (φ_tilde : DualTuple d N) (u_h : PrimalTuple d N) :
    pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde u_h +
        (σ_u / 2) * discreteSpacetimeIntegral T a b N_T M deg (fun t x ↦ ∑ i : Fin N,
          ((deriv (fun τ ↦ φ_tilde i τ x) t) ^ 2 + ‖euclidGrad (φ_tilde i t) x‖ ^ 2 +
            (cycDiff (φ_tilde · t x) i) ^ 2)) +
        discretePDEPairing T a b N_T M deg u_curr.1 u_curr.2.1 u_curr.2.2 φ_tilde =
      pdhgShiftedObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde u_h := by
  rw [pdhgPrimalObjective_def, pdhgShiftedObjective_def,
    discretePDEPairing_eq_discreteSpacetimeIntegral,
    discretePDEPairing_eq_discreteSpacetimeIntegral,
    discreteMFCAction_def, discretePrimalSqDist_def, discretePrimalSqDist_def]
  simp only [discreteSpacetimeIntegral_def, pdhgProxCenterRho_apply, pdhgProxCenterFlux_apply,
    pdhgProxCenterSource_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun xj _ ↦
    Finset.sum_congr rfl fun i _ ↦ ?_
  set t := timeQuadNode T N_T deg ti; set x := spaceQuadNode a b M deg xj
  set gr := euclidGrad (φ_tilde i t) x
  have hnorm_sq : ‖u_h.2.1 i t x - (u_curr.2.1 i t x + σ_u • gr)‖ ^ 2 =
      ‖u_h.2.1 i t x - u_curr.2.1 i t x‖ ^ 2 -
        2 * σ_u * ⟪u_h.2.1 i t x - u_curr.2.1 i t x, gr⟫_ℝ + σ_u ^ 2 * ‖gr‖ ^ 2 := by
    rw [show u_h.2.1 i t x - (u_curr.2.1 i t x + σ_u • gr) =
      (u_h.2.1 i t x - u_curr.2.1 i t x) - σ_u • gr by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [hnorm_sq, inner_sub_left]; field_simp; ring

/-- Minimization of `pdhgPrimalObjective` over any set `S` is equivalent to minimization of the
repaired proximal-center objective `pdhgShiftedObjective`. -/
theorem isMinOn_pdhgPrimalObjective_iff_shifted (S : Set (PrimalTuple d N)) (V₁ : Fin N → ℝ → ℝ)
    (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ) {σ_u : ℝ} (hσ_u : 0 < σ_u)
    (u_curr u_next : PrimalTuple d N) (φ_tilde : DualTuple d N) :
    IsMinOn (pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde) S u_next ↔
      IsMinOn (pdhgShiftedObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde) S u_next := by
  simp only [isMinOn_iff, ← pdhgShiftedObjective_eq_add_const V₁ V₂ F hσ_u.ne' u_curr φ_tilde]
  exact ⟨fun h x hx ↦ by linarith [h x hx], fun h x hx ↦ by linarith [h x hx]⟩

/-- **Real-carrier mismatch counterexample on `unitCube3D` (`meshGrid16Cube3D`, `N_T = 8`, `T = 1`,
`deg = 3`, `N = 3`, `σ_u = 1`, `α = 1`, `β = 0`)**: literal `(3.16)` with frozen `u_h^k` has zero
flux minimizer `m_h = 0` over fixed-density fluxes, whereas `(3.8d)` and `(3.17)` yield the unique
nonzero optimal flux `m_h(i, t, x) = (1/2) * (1, 0, 0)`. -/
theorem errata_eq316_minimizer_mismatch_counterexample :
    ∃ (ρ_fix : Fin 3 → SpacetimeScalar 3) (s_fix : DualTuple 3 3)
      (u_curr : PrimalTuple 3 3) (φ_tilde : DualTuple 3 3) (m_true : Fin 3 → SpacetimeVec 3),
      (∀ i, ρ_fix i ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
      (∀ i, s_fix i ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
      (∀ i r, (fun t x ↦ u_curr.2.1 i t x r) ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
      (∀ i, φ_tilde i ∈ spacetimeFESpaceV 1 0 1 8 meshGrid16Cube3D 4) ∧
      (∀ i r, (fun t x ↦ m_true i t x r) ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3) ∧
      IsMinOn (fun m : Fin 3 → SpacetimeVec 3 ↦
          pdhgLiteralEq316Objective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
            (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1 u_curr
            φ_tilde (ρ_fix, m, s_fix))
        {m | ∀ i r, (fun t x ↦ m i t x r) ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3} 0 ∧
      IsMinOn (fun m : Fin 3 → SpacetimeVec 3 ↦
          pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
            (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1 u_curr
            φ_tilde (ρ_fix, m, s_fix))
        {m | ∀ i r, (fun t x ↦ m i t x r) ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3} m_true ∧
      (∀ ti xj i, m_true i (timeQuadNode 1 8 3 ti)
        (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj) ≠ 0) ∧
      ¬ IsMinOn (fun m : Fin 3 → SpacetimeVec 3 ↦
          pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
            (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1 u_curr
            φ_tilde (ρ_fix, m, s_fix))
        {m | ∀ i r, (fun t x ↦ m i t x r) ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3} 0 := by
  classical
  have hT : (0 : ℝ) < 1 := zero_lt_one
  have hNT : 1 ≤ 8 := by omega
  have hab : ∀ r : Fin 3, (0 : Fin 3 → ℝ) r < (1 : Fin 3 → ℝ) r := fun _ ↦ zero_lt_one
  have hM : ∀ r : Fin 3, 1 ≤ meshGrid16Cube3D r := fun r ↦ by simp [meshGrid16Cube3D_apply]
  let χ_st : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ := fun t x ↦
    if t ∈ Set.Icc 0 1 ∧ x ∈ boxDomain 0 1 then 1 else 0
  have hχ_mem : χ_st ∈ spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3 := mem_spacetimeFESpaceW_iff.mpr
    ⟨fun t x h ↦ ite_eq_right_iff.mpr fun ⟨ht, hx⟩ ↦ False.elim (h.elim (· ht) (· hx)),
      fun m n ↦ ⟨fun _ _ ↦ 1, by
        have heq : (fun (_ : ℝ) (_ : EuclideanSpace ℝ (Fin 3)) ↦ (1 : ℝ)) =
            fun t x ↦ t ^ 0 * FiniteElement.monomialFun 0 x := by
          ext; simp [FiniteElement.monomialFun_def]
        rw [heq]
        exact monomial_mem_spacetimeCoordPolySubmodule (Nat.zero_le 3) fun _ ↦ Nat.zero_le 3,
      fun t ht x hx ↦ by
        have ht1 : t ∈ Set.Icc (0 : ℝ) 1 := iUnion_partCoordCell_eq_Icc zero_le_one hNT ▸
          Set.mem_iUnion.mpr ⟨m, ht⟩
        have hx1 : x ∈ boxDomain (0 : Fin 3 → ℝ) 1 :=
          iUnion_partSpaceCell_eq_boxDomain (fun _ ↦ zero_le_one) hM ▸ Set.mem_iUnion.mpr ⟨n, hx⟩
        exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ⟨ht1, hx1⟩)⟩⟩
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let ρ_fix : Fin 3 → SpacetimeScalar 3 := fun _ ↦ χ_st
  let s_fix : DualTuple 3 3 := fun _ _ _ ↦ 0
  let u_curr : PrimalTuple 3 3 := (ρ_fix, 0, s_fix)
  let φ_tilde : DualTuple 3 3 := fun _ _ x ↦ x 0
  let m_true : Fin 3 → SpacetimeVec 3 := fun _ t x ↦ (1 / 2 * χ_st t x) • e₀
  have hφ_mem : ∀ i : Fin 3, φ_tilde i ∈ spacetimeFESpaceV 1 0 1 8 meshGrid16Cube3D 4 := fun i ↦ by
    refine mem_spacetimeFESpaceV_of_mem_spacetimeCoordPolySubmodule 1 0 1 8 meshGrid16Cube3D ?_
    have heq : φ_tilde i = fun t x ↦ t ^ 0 * FiniteElement.monomialFun (Pi.single 0 1) x := by
      ext t x; simp only [φ_tilde, pow_zero, one_mul, FiniteElement.monomialFun_def,
        Fin.prod_univ_three, Pi.single_eq_same, pow_one]
      have h1 : (Pi.single (M := fun _ : Fin 3 ↦ ℕ) (0 : Fin 3) 1) 1 = 0 :=
        Pi.single_eq_of_ne (by decide : (1 : Fin 3) ≠ 0) 1
      have h2 : (Pi.single (M := fun _ : Fin 3 ↦ ℕ) (0 : Fin 3) 1) 2 = 0 :=
        Pi.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0) 1
      rw [h1, h2]; simp
    rw [heq]; exact monomial_mem_spacetimeCoordPolySubmodule (Nat.zero_le 4) fun r ↦ by
      by_cases hr : r = 0 <;> simp [hr]
  have hm_true_mem : ∀ i r, (fun t x ↦ m_true i t x r) ∈
      spacetimeFESpaceW 1 0 1 8 meshGrid16Cube3D 3 := fun i r ↦ by
    have heq : (fun t x ↦ m_true i t x r) = ((1 / 2 : ℝ) * e₀ r) • χ_st := by
      ext t x; simp only [m_true, PiLp.smul_apply, smul_eq_mul, Pi.smul_apply]; ring
    exact heq ▸ Submodule.smul_mem _ _ hχ_mem
  have hχ_node (ti : TimeQuadIdx 8 3) (xj : SpaceQuadIdx meshGrid16Cube3D 3) :
      χ_st (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj) = 1 :=
    ite_eq_left_iff.mpr fun hnot ↦
      False.elim (hnot ⟨timeQuadNode_mem_Icc hT hNT ti, spaceQuadNode_mem_boxDomain hab hM xj⟩)
  have hgrad_node (i : Fin 3) (t : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
      euclidGrad (φ_tilde i t) x = e₀ := by
    ext r; rw [euclidGrad_apply]
    have hl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt
    change fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 0) x (EuclideanSpace.single r 1) = e₀ r
    rw [hl.fderiv]; simp [e₀, PiLp.single_apply, eq_comm]
  have hshift (m' : Fin 3 → SpacetimeVec 3) :
      pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1
          u_curr φ_tilde (ρ_fix, m', s_fix) -
        pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1
          u_curr φ_tilde (ρ_fix, m_true, s_fix) =
      discreteSpacetimeIntegral 1 0 1 8 meshGrid16Cube3D 3 fun t x ↦ ∑ i : Fin 3,
        ‖m' i t x - m_true i t x‖ ^ 2 := by
    rw [pdhgPrimalObjective_def, pdhgPrimalObjective_def,
      discreteMFCAction_onsagerBoltzmann, discreteMFCAction_onsagerBoltzmann,
      discretePDEPairing_eq_discreteSpacetimeIntegral,
      discretePDEPairing_eq_discreteSpacetimeIntegral,
      discretePrimalSqDist_def, discretePrimalSqDist_def]
    simp only [onsagerBoltzmannDensity_apply, discreteSpacetimeIntegral_def,
      Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun xj _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    set t := timeQuadNode 1 8 3 ti; set x := spaceQuadNode 0 1 meshGrid16Cube3D 3 xj
    have hρ1 : ρ_fix i t x = 1 := hχ_node ti xj
    have hm_tr : m_true i t x = ((1 / 2 : ℝ) • e₀) := by simp [m_true, t, x, hχ_node ti xj]
    have hgr : euclidGrad (φ_tilde i t) x = e₀ := hgrad_node i t x
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    have hei : ⟪e₀, e₀⟫_ℝ = 1 := by simp [e₀]
    have hcomp_id : ‖m' i t x‖ ^ 2 / 2 - ⟪m' i t x, e₀⟫_ℝ + (1 / 2) * ‖m' i t x‖ ^ 2 =
        ‖m' i t x - (1 / 2 : ℝ) • e₀‖ ^ 2 - 1 / 4 := by
      rw [norm_sub_sq_real (m' i t x) ((1 / 2 : ℝ) • e₀), real_inner_smul_right,
        norm_smul, Real.norm_eq_abs, he0]; ring
    simp only [u_curr, hρ1, onsagerDriftMobility_apply, mul_one, hgr, sub_zero, s_fix,
      Pi.zero_apply, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, zero_mul, hm_tr]
    have hsub_tr : ‖((1 / 2 : ℝ) • e₀)‖ ^ 2 / 2 - ⟪((1 / 2 : ℝ) • e₀), e₀⟫_ℝ +
        (1 / 2) * ‖((1 / 2 : ℝ) • e₀)‖ ^ 2 = -(1 / 4 : ℝ) := by
      rw [norm_smul, Real.norm_eq_abs, real_inner_smul_left, he0, hei]; norm_num
    have hlin : (‖m' i t x‖ ^ 2 / 2 - ⟪m' i t x, e₀⟫_ℝ + (1 / 2) * ‖m' i t x‖ ^ 2) -
        (‖((1 / 2 : ℝ) • e₀)‖ ^ 2 / 2 - ⟪((1 / 2 : ℝ) • e₀), e₀⟫_ℝ +
          (1 / 2) * ‖((1 / 2 : ℝ) • e₀)‖ ^ 2) =
        ‖m' i t x - (1 / 2 : ℝ) • e₀‖ ^ 2 := by linarith [hcomp_id, hsub_tr]
    calc _ = (timeQuadWeight 1 8 3 ti * spaceQuadWeight 0 1 meshGrid16Cube3D 3 xj) *
          ((‖m' i t x‖ ^ 2 / 2 - ⟪m' i t x, e₀⟫_ℝ + (1 / 2) * ‖m' i t x‖ ^ 2) -
          (‖((1 / 2 : ℝ) • e₀)‖ ^ 2 / 2 - ⟪((1 / 2 : ℝ) • e₀), e₀⟫_ℝ +
            (1 / 2) * ‖((1 / 2 : ℝ) • e₀)‖ ^ 2)) := by ring
      _ = _ := by rw [hlin]
  refine ⟨ρ_fix, s_fix, u_curr, φ_tilde, m_true, fun _ ↦ hχ_mem, fun _ ↦ Submodule.zero_mem _,
    fun _ _ ↦ Submodule.zero_mem _, hφ_mem, hm_true_mem, ?_, ?_, ?_, ?_⟩
  · intro m _
    simp only [pdhgLiteralEq316Objective_def, discreteMFCAction_onsagerBoltzmann,
      onsagerBoltzmannDensity_apply]
    refine add_le_add ?_ le_rfl
    simp only [discreteSpacetimeIntegral_def]
    refine Finset.sum_le_sum fun ti _ ↦ Finset.sum_le_sum fun xj _ ↦
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
        (mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)).le
    have hρ1 : ρ_fix i (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj) = 1 :=
      hχ_node ti xj
    simp only [Pi.zero_apply, norm_zero, s_fix, hρ1, onsagerDriftMobility_apply]
    norm_num
    positivity
  · intro m _
    have hnn : 0 ≤ discreteSpacetimeIntegral 1 0 1 8 meshGrid16Cube3D 3 fun t x ↦ ∑ i : Fin 3,
        ‖m i t x - m_true i t x‖ ^ 2 :=
      discreteSpacetimeIntegral_def 1 0 1 8 meshGrid16Cube3D 3 _ ▸ Finset.sum_nonneg fun ti _ ↦
        Finset.sum_nonneg fun xj _ ↦ mul_nonneg (mul_pos (timeQuadWeight_pos hT hNT ti)
          (spaceQuadWeight_pos hab hM xj)).le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [← hshift m] at hnn; exact sub_nonneg.mp hnn
  · intro ti xj i heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
    simp [m_true, hχ_node ti xj, e₀] at h0
  · intro h0
    have hle : pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1
          u_curr φ_tilde (ρ_fix, 0, s_fix) ≤
        pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1
          u_curr φ_tilde (ρ_fix, m_true, s_fix) := h0 hm_true_mem
    have hdiff : pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1
          u_curr φ_tilde (ρ_fix, 0, s_fix) -
        pdhgPrimalObjective 1 0 1 8 meshGrid16Cube3D 3 (fun _ ↦ onsagerDriftMobility)
          (fun _ ↦ onsagerReactionMobility 1) (fun _ ↦ boltzmannPotentialDensity 0) 1
          u_curr φ_tilde (ρ_fix, m_true, s_fix) =
        discreteSpacetimeIntegral 1 0 1 8 meshGrid16Cube3D 3 fun _ _ ↦ (3 / 4 : ℝ) := by
      rw [hshift 0]
      refine dsti_congr fun ti xj ↦ ?_
      have he0 : ‖e₀‖ = 1 := by simp [e₀]
      have hterm (i : Fin 3) : ‖(0 : Fin 3 → SpacetimeVec 3) i (timeQuadNode 1 8 3 ti)
          (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj) -
          m_true i (timeQuadNode 1 8 3 ti) (spaceQuadNode 0 1 meshGrid16Cube3D 3 xj)‖ ^ 2 =
          (1 / 4 : ℝ) := by
        simp only [Pi.zero_apply, zero_sub, norm_neg, m_true, hχ_node ti xj, mul_one, norm_smul,
          Real.norm_eq_abs, he0]
        norm_num
      simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have hpos : 0 < discreteSpacetimeIntegral 1 0 1 8 meshGrid16Cube3D 3 fun _ _ ↦ (3 / 4 : ℝ) := by
      rw [discreteSpacetimeIntegral_def]
      exact Finset.sum_pos (fun ti _ ↦ Finset.sum_pos (fun xj _ ↦ mul_pos
        (mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)) (by norm_num))
        ⟨⟨fun r ↦ ⟨0, hM r⟩, fun _ ↦ 0⟩, Finset.mem_univ _⟩) ⟨⟨0, 0⟩, Finset.mem_univ _⟩
    linarith

/-- Pointwise single-quadrature-point primal proximal objective in `((Fin N → ℝ) × (Fin N → ℝ^d) ×
(Fin N → ℝ))`. -/
def pdhgPointwisePrimalObj (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ)
    (ρ : Fin N → ℝ) (m : Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (‖m i‖ ^ 2 / (2 * V₁ i (ρ i)) + (s i) ^ 2 / (2 * V₂ i (ρ i) (ρ (cycNext i))) -
    F i (ρ i) + (1 / (2 * σ_u)) * ((ρ i - ρBar i) ^ 2 + ‖m i - mBar i‖ ^ 2 + (s i - sBar i) ^ 2))

theorem pdhgPointwisePrimalObj_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d))
    (sBar ρ : Fin N → ℝ) (m : Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin N → ℝ) :
    pdhgPointwisePrimalObj V₁ V₂ F σ_u ρBar mBar sBar ρ m s = ∑ i : Fin N,
      (‖m i‖ ^ 2 / (2 * V₁ i (ρ i)) + (s i) ^ 2 / (2 * V₂ i (ρ i) (ρ (cycNext i))) - F i (ρ i) +
        (1 / (2 * σ_u)) * ((ρ i - ρBar i) ^ 2 + ‖m i - mBar i‖ ^ 2 + (s i - sBar i) ^ 2)) := by
  rfl

/-- **Quadrature-point parallel decoupling**: minimizing `pdhgPrimalObjective` over FE tuples
`(ρ_h, m_h, s_h)` satisfying a pointwise nodal constraint `C : (Fin N → ℝ) → Prop` is equivalent
to minimizing `pdhgPointwisePrimalObj` independently at every spacetime quadrature point
`(ti, xj)`. -/
theorem isMinOn_pdhgPrimalObjective_iff_pointwise (hT : 0 < T) (hNT : 1 ≤ N_T)
    (hab : ∀ r, a r < b r) (hM : ∀ r, 1 ≤ M r) (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) {σ_u : ℝ} (hσ_u : 0 < σ_u) (u_curr u_next : PrimalTuple d N)
    (φ_tilde : DualTuple d N) (C : (Fin N → ℝ) → Prop)
    (hu_next : (∀ i, u_next.1 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
      (∀ i r, (fun t x ↦ u_next.2.1 i t x r) ∈ spacetimeFESpaceW T a b N_T M deg) ∧
      (∀ i, u_next.2.2 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
      ∀ ti xj, C fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) :
    IsMinOn (pdhgPrimalObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde)
        {u | (∀ i, u.1 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
          (∀ i r, (fun t x ↦ u.2.1 i t x r) ∈ spacetimeFESpaceW T a b N_T M deg) ∧
          (∀ i, u.2.2 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
          ∀ ti xj, C fun i ↦ u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)}
        u_next ↔
      ∀ (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg),
        IsMinOn (fun z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦
            pdhgPointwisePrimalObj V₁ V₂ F σ_u
              (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
                (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
                (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
                (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              z.1 z.2.1 z.2.2)
          {z | C z.1}
          (fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
           fun i ↦ u_next.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
           fun i ↦ u_next.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) := by
  rw [isMinOn_pdhgPrimalObjective_iff_shifted _ V₁ V₂ F hσ_u u_curr u_next φ_tilde]
  have hshift_eq (u : PrimalTuple d N) :
      pdhgShiftedObjective T a b N_T M deg V₁ V₂ F σ_u u_curr φ_tilde u =
        ∑ ti : TimeQuadIdx N_T deg, ∑ xj : SpaceQuadIdx M deg,
          (timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj) *
            pdhgPointwisePrimalObj V₁ V₂ F σ_u
              (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
                (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
                (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
                (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ u.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
              (fun i ↦ u.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) := by
    simp only [pdhgShiftedObjective_def, discreteMFCAction_def, discretePrimalSqDist_def,
      discreteSpacetimeIntegral_def, pdhgPointwisePrimalObj_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ti _ ↦ Finset.sum_congr rfl fun xj _ ↦
      Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [isMinOn_iff]; refine ⟨fun hmin ti₀ xj₀ z hz ↦ ?_, fun hpt u hu ↦ ?_⟩
  · let eW := spacetimeFENodalEquiv deg hT hNT hab hM
    let ρ' : Fin N → SpacetimeScalar d := fun i ↦
      (eW.symm fun ti xj ↦ if ti = ti₀ ∧ xj = xj₀ then z.1 i else
        u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)).1
    let m' : Fin N → SpacetimeVec d := fun i t x ↦ WithLp.toLp 2 fun r ↦
      (eW.symm fun ti xj ↦ if ti = ti₀ ∧ xj = xj₀ then z.2.1 i r else
        u_next.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) r).1 t x
    let s' : DualTuple d N := fun i ↦
      (eW.symm fun ti xj ↦ if ti = ti₀ ∧ xj = xj₀ then z.2.2 i else
        u_next.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)).1
    have hρ'_ev (i : Fin N) (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg) :
        ρ' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) =
          if ti = ti₀ ∧ xj = xj₀ then z.1 i else
            u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) := by
      have hev := congrFun (congrFun (eW.apply_symm_apply
        (fun ti xj ↦ if ti = ti₀ ∧ xj = xj₀ then z.1 i else
          u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))) ti) xj
      simpa only [eW, spacetimeFENodalEquiv_apply] using hev
    have hm'_ev (i : Fin N) (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg) :
        m' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) =
          if ti = ti₀ ∧ xj = xj₀ then z.2.1 i else
            u_next.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) := by
      ext r
      have hev := congrFun (congrFun (eW.apply_symm_apply
        (fun ti xj ↦ if ti = ti₀ ∧ xj = xj₀ then z.2.1 i r else
          u_next.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) r)) ti) xj
      rw [spacetimeFENodalEquiv_apply] at hev
      dsimp only [m']; split_ifs at hev ⊢ <;> exact hev
    have hs'_ev (i : Fin N) (ti : TimeQuadIdx N_T deg) (xj : SpaceQuadIdx M deg) :
        s' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) =
          if ti = ti₀ ∧ xj = xj₀ then z.2.2 i else
            u_next.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) := by
      have hev := congrFun (congrFun (eW.apply_symm_apply
        (fun ti xj ↦ if ti = ti₀ ∧ xj = xj₀ then z.2.2 i else
          u_next.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))) ti) xj
      simpa only [eW, spacetimeFENodalEquiv_apply] using hev
    have hu'_mem : (ρ', m', s') ∈ {u : PrimalTuple d N |
        (∀ i, u.1 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
        (∀ i r, (fun t x ↦ u.2.1 i t x r) ∈ spacetimeFESpaceW T a b N_T M deg) ∧
        (∀ i, u.2.2 i ∈ spacetimeFESpaceW T a b N_T M deg) ∧
        ∀ ti xj, C fun i ↦ u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)} :=
      ⟨fun i ↦ (eW.symm _).2, fun i r ↦ (eW.symm _).2, fun i ↦ (eW.symm _).2, fun ti xj ↦ by
        simp_rw [hρ'_ev]; split_ifs <;> [exact hz; exact hu_next.2.2.2 ti xj]⟩
    have hle := hmin (ρ', m', s') hu'_mem
    rw [hshift_eq u_next, hshift_eq (ρ', m', s')] at hle
    have hsum_eq : (∑ ti : TimeQuadIdx N_T deg, ∑ xj : SpaceQuadIdx M deg,
        timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj *
          pdhgPointwisePrimalObj V₁ V₂ F σ_u
            (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
              (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
              (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
              (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ ρ' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ m' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ s' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))) -
        (∑ ti : TimeQuadIdx N_T deg, ∑ xj : SpaceQuadIdx M deg,
        timeQuadWeight T N_T deg ti * spaceQuadWeight a b M deg xj *
          pdhgPointwisePrimalObj V₁ V₂ F σ_u
            (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
              (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
              (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
              (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ u_next.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
            (fun i ↦ u_next.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))) =
        timeQuadWeight T N_T deg ti₀ * spaceQuadWeight a b M deg xj₀ *
          (pdhgPointwisePrimalObj V₁ V₂ F σ_u
            (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            z.1 z.2.1 z.2.2 -
          pdhgPointwisePrimalObj V₁ V₂ F σ_u
            (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ u_next.2.1 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ u_next.2.2 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))) := by
      simp only [← Finset.sum_sub_distrib, ← mul_sub]
      rw [Finset.sum_eq_single ti₀ (fun ti _ hne ↦ Finset.sum_eq_zero fun xj _ ↦ by
          have hti : (fun i ↦ ρ' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) =
              fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) := by
            ext i; simp [hρ'_ev, hne]
          have hmi : (fun i ↦ m' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) =
              fun i ↦ u_next.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) := by
            ext i r; simp [hm'_ev, hne]
          have hsi : (fun i ↦ s' i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj)) =
              fun i ↦ u_next.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj) := by
            ext i; simp [hs'_ev, hne]
          rw [hti, hmi, hsi, sub_self, mul_zero]) (fun h ↦ absurd (Finset.mem_univ ti₀) h)]
      rw [Finset.sum_eq_single xj₀ (fun xj _ hne ↦ by
          have hti : (fun i ↦ ρ' i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj)) =
              fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj) := by
            ext i; simp [hρ'_ev, hne]
          have hmi : (fun i ↦ m' i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj)) =
              fun i ↦ u_next.2.1 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj) := by
            ext i r; simp [hm'_ev, hne]
          have hsi : (fun i ↦ s' i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj)) =
              fun i ↦ u_next.2.2 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj) := by
            ext i; simp [hs'_ev, hne]
          rw [hti, hmi, hsi, sub_self, mul_zero]) (fun h ↦ absurd (Finset.mem_univ xj₀) h)]
      have hti : (fun i ↦ ρ' i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀)) =
          z.1 := by ext i; simp [hρ'_ev]
      have hmi : (fun i ↦ m' i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀)) =
          z.2.1 := by ext i r; simp [hm'_ev]
      have hsi : (fun i ↦ s' i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀)) =
          z.2.2 := by ext i; simp [hs'_ev]
      rw [hti, hmi, hsi]
    have hdiff_nn : 0 ≤ timeQuadWeight T N_T deg ti₀ * spaceQuadWeight a b M deg xj₀ *
        (pdhgPointwisePrimalObj V₁ V₂ F σ_u
            (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            z.1 z.2.1 z.2.2 -
          pdhgPointwisePrimalObj V₁ V₂ F σ_u
            (fun i ↦ pdhgProxCenterRho σ_u u_curr.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterFlux σ_u u_curr.2.1 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ pdhgProxCenterSource σ_u u_curr.2.2 φ_tilde i
              (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ u_next.1 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ u_next.2.1 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))
            (fun i ↦ u_next.2.2 i (timeQuadNode T N_T deg ti₀) (spaceQuadNode a b M deg xj₀))) := by
      rw [← hsum_eq]; exact sub_nonneg.mpr hle
    exact le_of_sub_nonneg (nonneg_of_mul_nonneg_right hdiff_nn
      (mul_pos (timeQuadWeight_pos hT hNT ti₀) (spaceQuadWeight_pos hab hM xj₀)))
  · rw [hshift_eq u_next, hshift_eq u]
    refine Finset.sum_le_sum fun ti _ ↦ Finset.sum_le_sum fun xj _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_
      (mul_pos (timeQuadWeight_pos hT hNT ti) (spaceQuadWeight_pos hab hM xj)).le
    let z' : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) :=
      (fun i ↦ u.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
       fun i ↦ u.2.1 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj),
       fun i ↦ u.2.2 i (timeQuadNode T N_T deg ti) (spaceQuadNode a b M deg xj))
    exact (isMinOn_iff.mp (hpt ti xj)) z' (hu.2.2.2 ti xj)

/-- Closed-form optimal flux `(3.17a)` given density `ρ` and proximal center `mBar`. -/
def pdhgOptimalFlux (V₁ : Fin N → ℝ → ℝ) (σ_u : ℝ) (ρ : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) : EuclideanSpace ℝ (Fin d) :=
  (V₁ i (ρ i) / (σ_u + V₁ i (ρ i))) • mBar i

theorem pdhgOptimalFlux_def (V₁ : Fin N → ℝ → ℝ) (σ_u : ℝ) (ρ : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdhgOptimalFlux V₁ σ_u ρ mBar i = (V₁ i (ρ i) / (σ_u + V₁ i (ρ i))) • mBar i := by rfl

@[simp, grind =] theorem pdhgOptimalFlux_apply (V₁ : Fin N → ℝ → ℝ) (σ_u : ℝ) (ρ : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    pdhgOptimalFlux V₁ σ_u ρ mBar i = (V₁ i (ρ i) / (σ_u + V₁ i (ρ i))) • mBar i := by rfl

/-- Closed-form optimal reaction source `(3.17b)` given density `ρ` and proximal center `sBar`. -/
def pdhgOptimalSource (V₂ : Fin N → ℝ → ℝ → ℝ) (σ_u : ℝ) (ρ sBar : Fin N → ℝ) (i : Fin N) : ℝ :=
  (V₂ i (ρ i) (ρ (cycNext i)) / (σ_u + V₂ i (ρ i) (ρ (cycNext i)))) * sBar i

theorem pdhgOptimalSource_def (V₂ : Fin N → ℝ → ℝ → ℝ) (σ_u : ℝ) (ρ sBar : Fin N → ℝ)
    (i : Fin N) : pdhgOptimalSource V₂ σ_u ρ sBar i =
      (V₂ i (ρ i) (ρ (cycNext i)) / (σ_u + V₂ i (ρ i) (ρ (cycNext i)))) * sBar i := by rfl

@[simp, grind =] theorem pdhgOptimalSource_apply (V₂ : Fin N → ℝ → ℝ → ℝ) (σ_u : ℝ)
    (ρ sBar : Fin N → ℝ) (i : Fin N) : pdhgOptimalSource V₂ σ_u ρ sBar i =
      (V₂ i (ρ i) (ρ (cycNext i)) / (σ_u + V₂ i (ρ i) (ρ (cycNext i)))) * sBar i := by rfl

/-- Reduced density-only pointwise objective `(3.18)` obtained by eliminating `m` and `s`. -/
def pdhgReducedDensityObj (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ) (F : Fin N → ℝ → ℝ)
    (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ)
    (ρ : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, (‖mBar i‖ ^ 2 / (2 * (σ_u + V₁ i (ρ i))) +
    (sBar i) ^ 2 / (2 * (σ_u + V₂ i (ρ i) (ρ (cycNext i)))) +
    (1 / (2 * σ_u)) * (ρ i - ρBar i) ^ 2 - F i (ρ i))

theorem pdhgReducedDensityObj_def (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) (σ_u : ℝ) (ρBar : Fin N → ℝ) (mBar : Fin N → EuclideanSpace ℝ (Fin d))
    (sBar ρ : Fin N → ℝ) : pdhgReducedDensityObj V₁ V₂ F σ_u ρBar mBar sBar ρ =
      ∑ i : Fin N, (‖mBar i‖ ^ 2 / (2 * (σ_u + V₁ i (ρ i))) +
        (sBar i) ^ 2 / (2 * (σ_u + V₂ i (ρ i) (ρ (cycNext i)))) +
        (1 / (2 * σ_u)) * (ρ i - ρBar i) ^ 2 - F i (ρ i)) := by rfl

/-- Exact elimination of fluxes and reaction sources: when mobilities are strictly positive on `C`
and `0 < σ_u`, `(ρ, m, s)` minimizes `pdhgPointwisePrimalObj` over `{z | C z.1}` iff `m` and `s`
equal the closed forms `(3.17a)`–`(3.17b)` and `ρ` minimizes `pdhgReducedDensityObj` over `C`. -/
theorem isMinOn_pointwise_iff_reduced (V₁ : Fin N → ℝ → ℝ) (V₂ : Fin N → ℝ → ℝ → ℝ)
    (F : Fin N → ℝ → ℝ) {σ_u : ℝ} (hσ_u : 0 < σ_u) (ρBar : Fin N → ℝ)
    (mBar : Fin N → EuclideanSpace ℝ (Fin d)) (sBar : Fin N → ℝ) (C : (Fin N → ℝ) → Prop)
    (hV₁ : ∀ ρ, C ρ → ∀ i, 0 < V₁ i (ρ i)) (hV₂ : ∀ ρ, C ρ → ∀ i, 0 < V₂ i (ρ i) (ρ (cycNext i)))
    {ρ : Fin N → ℝ} (hρ : C ρ) (m : Fin N → EuclideanSpace ℝ (Fin d)) (s : Fin N → ℝ) :
    IsMinOn (fun z : (Fin N → ℝ) × (Fin N → EuclideanSpace ℝ (Fin d)) × (Fin N → ℝ) ↦
        pdhgPointwisePrimalObj V₁ V₂ F σ_u ρBar mBar sBar z.1 z.2.1 z.2.2) {z | C z.1}
        (ρ, m, s) ↔
      m = pdhgOptimalFlux V₁ σ_u ρ mBar ∧ s = pdhgOptimalSource V₂ σ_u ρ sBar ∧
        IsMinOn (pdhgReducedDensityObj V₁ V₂ F σ_u ρBar mBar sBar) {r | C r} ρ := by
  have hdecom {r : Fin N → ℝ} (hr : C r) (m' : Fin N → EuclideanSpace ℝ (Fin d))
      (s' : Fin N → ℝ) :
      pdhgPointwisePrimalObj V₁ V₂ F σ_u ρBar mBar sBar r m' s' =
        pdhgReducedDensityObj V₁ V₂ F σ_u ρBar mBar sBar r +
          ∑ i : Fin N, (((σ_u + V₁ i (r i)) / (2 * σ_u * V₁ i (r i))) *
              ‖m' i - pdhgOptimalFlux V₁ σ_u r mBar i‖ ^ 2 +
            ((σ_u + V₂ i (r i) (r (cycNext i))) / (2 * σ_u * V₂ i (r i) (r (cycNext i)))) *
              (s' i - pdhgOptimalSource V₂ σ_u r sBar i) ^ 2) := by
    have hm_sum : (∑ i : Fin N, (‖m' i‖ ^ 2 / (2 * V₁ i (r i)) +
        ‖m' i - mBar i‖ ^ 2 / (2 * σ_u))) =
        (∑ i : Fin N, ‖mBar i‖ ^ 2 / (2 * (σ_u + V₁ i (r i)))) +
          ∑ i : Fin N, ((σ_u + V₁ i (r i)) / (2 * σ_u * V₁ i (r i))) *
            ‖m' i - pdhgOptimalFlux V₁ σ_u r mBar i‖ ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      exact proxFlux_complete_sq hσ_u (hV₁ r hr i) (m' i) (mBar i)
    have hs_sum : (∑ i : Fin N, ((s' i) ^ 2 / (2 * V₂ i (r i) (r (cycNext i))) +
        (s' i - sBar i) ^ 2 / (2 * σ_u))) =
        (∑ i : Fin N, (sBar i) ^ 2 / (2 * (σ_u + V₂ i (r i) (r (cycNext i))))) +
          ∑ i : Fin N, ((σ_u + V₂ i (r i) (r (cycNext i))) /
              (2 * σ_u * V₂ i (r i) (r (cycNext i)))) *
            (s' i - pdhgOptimalSource V₂ σ_u r sBar i) ^ 2 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsq := proxFlux_complete_sq hσ_u (hV₂ r hr i) (s' i) (sBar i)
      simpa only [Real.norm_eq_abs, sq_abs, smul_eq_mul, pdhgOptimalSource_apply] using hsq
    have hsplit_p : pdhgPointwisePrimalObj V₁ V₂ F σ_u ρBar mBar sBar r m' s' =
        (∑ i : Fin N, (‖m' i‖ ^ 2 / (2 * V₁ i (r i)) + ‖m' i - mBar i‖ ^ 2 / (2 * σ_u))) +
        (∑ i : Fin N, ((s' i) ^ 2 / (2 * V₂ i (r i) (r (cycNext i))) +
          (s' i - sBar i) ^ 2 / (2 * σ_u))) +
        ∑ i : Fin N, ((1 / (2 * σ_u)) * (r i - ρBar i) ^ 2 - F i (r i)) := by
      simp only [pdhgPointwisePrimalObj_def, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    rw [hsplit_p, hm_sum, hs_sum]
    simp only [pdhgReducedDensityObj_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
  rw [isMinOn_iff, isMinOn_iff]; refine ⟨fun hmin ↦ ?_, fun ⟨hm, hs, hr⟩ z hz ↦ ?_⟩
  · have hopt := hmin (ρ, pdhgOptimalFlux V₁ σ_u ρ mBar, pdhgOptimalSource V₂ σ_u ρ sBar) hρ
    rw [hdecom hρ m s, hdecom hρ (pdhgOptimalFlux V₁ σ_u ρ mBar)
      (pdhgOptimalSource V₂ σ_u ρ sBar)] at hopt
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, Finset.sum_const_zero] at hopt
    have hm_nn (i : Fin N) : 0 ≤ ((σ_u + V₁ i (ρ i)) / (2 * σ_u * V₁ i (ρ i))) *
        ‖m i - pdhgOptimalFlux V₁ σ_u ρ mBar i‖ ^ 2 :=
      mul_nonneg (div_pos (add_pos hσ_u (hV₁ ρ hρ i))
        (mul_pos (mul_pos zero_lt_two hσ_u) (hV₁ ρ hρ i))).le (sq_nonneg _)
    have hs_nn (i : Fin N) : 0 ≤
        ((σ_u + V₂ i (ρ i) (ρ (cycNext i))) / (2 * σ_u * V₂ i (ρ i) (ρ (cycNext i)))) *
          (s i - pdhgOptimalSource V₂ σ_u ρ sBar i) ^ 2 :=
      mul_nonneg (div_pos (add_pos hσ_u (hV₂ ρ hρ i))
        (mul_pos (mul_pos zero_lt_two hσ_u) (hV₂ ρ hρ i))).le (sq_nonneg _)
    have hsum0 : ∑ i : Fin N, (((σ_u + V₁ i (ρ i)) / (2 * σ_u * V₁ i (ρ i))) *
          ‖m i - pdhgOptimalFlux V₁ σ_u ρ mBar i‖ ^ 2 +
        ((σ_u + V₂ i (ρ i) (ρ (cycNext i))) / (2 * σ_u * V₂ i (ρ i) (ρ (cycNext i)))) *
          (s i - pdhgOptimalSource V₂ σ_u ρ sBar i) ^ 2) = 0 :=
      le_antisymm (by linarith) (Finset.sum_nonneg fun i _ ↦ add_nonneg (hm_nn i) (hs_nn i))
    have hterms (i : Fin N) := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
      add_nonneg (hm_nn j) (hs_nn j)).mp hsum0 i (Finset.mem_univ i)
    refine ⟨funext fun i ↦ ?_, funext fun i ↦ ?_, fun r hr' ↦ ?_⟩
    · have hm0 : ((σ_u + V₁ i (ρ i)) / (2 * σ_u * V₁ i (ρ i))) *
          ‖m i - pdhgOptimalFlux V₁ σ_u ρ mBar i‖ ^ 2 = 0 :=
        le_antisymm (by linarith [hterms i, hs_nn i]) (hm_nn i)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hm0).resolve_left
        (div_pos (add_pos hσ_u (hV₁ ρ hρ i))
          (mul_pos (mul_pos zero_lt_two hσ_u) (hV₁ ρ hρ i))).ne')))
    · have hs0 : ((σ_u + V₂ i (ρ i) (ρ (cycNext i))) / (2 * σ_u * V₂ i (ρ i) (ρ (cycNext i)))) *
          (s i - pdhgOptimalSource V₂ σ_u ρ sBar i) ^ 2 = 0 :=
        le_antisymm (by linarith [hterms i, hm_nn i]) (hs_nn i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hs0).resolve_left
        (div_pos (add_pos hσ_u (hV₂ ρ hρ i))
          (mul_pos (mul_pos zero_lt_two hσ_u) (hV₂ ρ hρ i))).ne'))
    · have hopt' := hmin (r, pdhgOptimalFlux V₁ σ_u r mBar, pdhgOptimalSource V₂ σ_u r sBar) hr'
      rw [hdecom hρ m s, hdecom hr' _ _] at hopt'
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, add_zero, Finset.sum_const_zero] at hopt'
      have hpen : 0 ≤ ∑ i : Fin N, (((σ_u + V₁ i (ρ i)) / (2 * σ_u * V₁ i (ρ i))) *
            ‖m i - pdhgOptimalFlux V₁ σ_u ρ mBar i‖ ^ 2 +
          ((σ_u + V₂ i (ρ i) (ρ (cycNext i))) / (2 * σ_u * V₂ i (ρ i) (ρ (cycNext i)))) *
            (s i - pdhgOptimalSource V₂ σ_u ρ sBar i) ^ 2) :=
        Finset.sum_nonneg fun i _ ↦ add_nonneg (hm_nn i) (hs_nn i)
      linarith
  · subst hm hs; rw [hdecom hρ _ _, hdecom hz _ _]
    simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, add_zero, Finset.sum_const_zero]
    have hpen : 0 ≤ ∑ i : Fin N, (((σ_u + V₁ i (z.1 i)) / (2 * σ_u * V₁ i (z.1 i))) *
          ‖z.2.1 i - pdhgOptimalFlux V₁ σ_u z.1 mBar i‖ ^ 2 +
        ((σ_u + V₂ i (z.1 i) (z.1 (cycNext i))) /
            (2 * σ_u * V₂ i (z.1 i) (z.1 (cycNext i)))) *
          (z.2.2 i - pdhgOptimalSource V₂ σ_u z.1 sBar i) ^ 2) :=
      Finset.sum_nonneg fun i _ ↦ add_nonneg
        (mul_nonneg (div_pos (add_pos hσ_u (hV₁ z.1 hz i))
          (mul_pos (mul_pos zero_lt_two hσ_u) (hV₁ z.1 hz i))).le (sq_nonneg _))
        (mul_nonneg (div_pos (add_pos hσ_u (hV₂ z.1 hz i))
          (mul_pos (mul_pos zero_lt_two hσ_u) (hV₂ z.1 hz i))).le (sq_nonneg _))
    linarith [hr z.1 hz]

/-- If `V` is concave and nonnegative on a convex set `C`, `0 < σ_u`, and `0 ≤ c`, then
`x ↦ c / (2 * (σ_u + V x))` is convex on `C`. -/
theorem convexOn_const_div_two_mul_add_of_concaveOn {E : Type*} [AddCommMonoid E] [Module ℝ E]
    {C : Set E} {V : E → ℝ} (hV : ConcaveOn ℝ C V) (hVnn : ∀ x ∈ C, 0 ≤ V x)
    {σ_u c : ℝ} (hσ_u : 0 < σ_u) (hc : 0 ≤ c) :
    ConvexOn ℝ C fun x ↦ c / (2 * (σ_u + V x)) := by
  refine ⟨hV.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have h1 : 0 < σ_u + V x := add_pos_of_pos_of_nonneg hσ_u (hVnn x hx)
  have h2 : 0 < σ_u + V y := add_pos_of_pos_of_nonneg hσ_u (hVnn y hy)
  have hcomb : 0 < a * (σ_u + V x) + b * (σ_u + V y) := by
    rcases ha.eq_or_lt with rfl | hap
    · rw [zero_add] at hab; simpa [hab] using h2
    · exact add_pos_of_pos_of_nonneg (mul_pos hap h1) (mul_nonneg hb h2.le)
  have hconc : a * (σ_u + V x) + b * (σ_u + V y) ≤ σ_u + V (a • x + b • y) := by
    have hv := hV.2 hx hy ha hb hab
    simp only [smul_eq_mul] at hv
    linarith [show a * σ_u + b * σ_u = σ_u by rw [← add_mul, hab, one_mul]]
  have hmono : c / (2 * (σ_u + V (a • x + b • y))) ≤
      c / (2 * (a * (σ_u + V x) + b * (σ_u + V y))) :=
    div_le_div_of_nonneg_left hc (mul_pos zero_lt_two hcomb) (by linarith)
  have hpersp : (1 : ℝ) ^ 2 / (a * (2 * (σ_u + V x)) + b * (2 * (σ_u + V y))) ≤
      a * ((1 : ℝ) ^ 2 / (2 * (σ_u + V x))) + b * ((1 : ℝ) ^ 2 / (2 * (σ_u + V y))) := by
    simpa [smul_eq_mul, ← add_mul, hab] using norm_combo_sq_div_le (E := ℝ)
      (mul_pos zero_lt_two h1) (mul_pos zero_lt_two h2) ha hb hab 1 1
  have hcmul := mul_le_mul_of_nonneg_left hpersp hc
  have hl : c * ((1 : ℝ) ^ 2 / (a * (2 * (σ_u + V x)) + b * (2 * (σ_u + V y)))) =
      c / (2 * (a * (σ_u + V x) + b * (σ_u + V y))) := by ring
  have hr : c * (a * ((1 : ℝ) ^ 2 / (2 * (σ_u + V x))) + b * ((1 : ℝ) ^ 2 / (2 * (σ_u + V y)))) =
      a * (c / (2 * (σ_u + V x))) + b * (c / (2 * (σ_u + V y))) := by ring
  rw [hl, hr] at hcmul
  simpa only [smul_eq_mul] using hmono.trans hcmul

end PrimalPhysicalStep

end Papers.arxiv_2404_01586
end
end

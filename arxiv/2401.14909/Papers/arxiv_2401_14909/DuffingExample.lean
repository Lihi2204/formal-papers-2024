module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Aspeel, Necmiye Ozay, "A Simulation
   Preorder for Koopman-like Lifted Control Systems", arXiv:2401.14909 (v1),
   https://arxiv.org/abs/2401.14909. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_14909.VertexEnumeration

/-!
# Section 5: Discretized Duffing Oscillator and Disturbance Polyhedron Inflation

Formalizes the mathematical model, lifting maps, assumption verifications, and disturbance
polyhedron inflation monotonicity results of Section 5 (`Experiments and Discussion`,
`arxiv_v2.tex:428–432`) of Antoine Aspeel and Necmiye Ozay, *A Simulation Preorder for Koopman-like
Lifted Control Systems* (`arXiv:2401.14909v1`):

1. **Discretized Duffing control system**: explicit-Euler discretization with time step `0.1` of
   `\ddot{x} = 2 x - 2 x^3 - 0.5 \dot{x} + u` on the canonical box polytopes
   `X = Set.Icc ![-2, -3] ![2, 3]` and `U = Set.Icc (fun _ ↦ (-50 : ℝ)) (fun _ ↦ 50)`.
2. **Assumption 1 verification**: semialgebraic inequality representation of `X ×ˢ U`,
   polynomiality of `duffingDynamics` and the three monomial lifting functions
   `ψ₁(x) = [x, \dot{x}]^T`, `ψ₂(x) = [x, \dot{x}, x^2]^T`,
   `ψ₃(x) = [x, \dot{x}, x^2, x^3]^T`, and verification of `UnliftedComputationAssumption`.
3. **Assumption 2 verification for axis-aligned hyper-box disturbances**: proof that any affine
   lifted system on `(X, U)` with lifting map `joinBlock x (ψBar x)` (in particular `ψ₁, ψ₂, ψ₃`)
   and strictly ordered axis-aligned disturbance box `W = (boxHMatrix _).halfspacePolyhedron
   (boxHRHS h_lower h_upper)` satisfies `AffineSystemAssumption` and
   `AffineComparisonAssumption`.
4. **Disturbance polyhedron inflation monotonicity**: proof that inflating every component of the
   half-space right-hand side `h ↦ h + 10` enlarges `W` (turning an axis-aligned box
   `[h_lower, h_upper]` into `[h_lower - 10, h_upper + 10]`) and preserves simulation
   `LifSys_i ≼ \tilde{LifSys}_j`.

## Main declarations

- `Papers.arxiv_2401_14909.duffingStateSet`,
  `Papers.arxiv_2401_14909.duffingInputSet`,
  `Papers.arxiv_2401_14909.duffingDynamics`,
  `Papers.arxiv_2401_14909.duffingSystem`,
  `Papers.arxiv_2401_14909.duffingConstraintPoly`
- `Papers.arxiv_2401_14909.duffingPsi1`,
  `Papers.arxiv_2401_14909.duffingPsi2`,
  `Papers.arxiv_2401_14909.duffingPsi3`,
  `Papers.arxiv_2401_14909.duffing_satisfies_assumption1`,
  `Papers.arxiv_2401_14909.duffing_satisfies_assumption1_psi1`,
  `Papers.arxiv_2401_14909.duffing_affineSystemAssumption`,
  `Papers.arxiv_2401_14909.duffing_pair_satisfies_assumption2`
- `Papers.arxiv_2401_14909.ofAffine_refinesWith_id_of_subset`,
  `Papers.arxiv_2401_14909.halfspacePolyhedron_mono`,
  `Papers.arxiv_2401_14909.ofAffine_refines_inflated_by_ten`,
  `Papers.arxiv_2401_14909.halfspacePolyhedron_boxHRHS_add_ten_eq_Icc`,
  `Papers.arxiv_2401_14909.ofAffine_box_refines_inflated_by_ten`

## Source correspondence

In `arxiv_v2.tex` (`arXiv:2401.14909v1`):
- Section 5, discretized Duffing system, boxes `X, U`, and Assumption 1 verification (lines
  429–430): `duffingStateSet`, `duffingInputSet`, `isPolytope_duffingStateSet`,
  `isFullDimensional_duffingStateSet`, `isPolytope_duffingInputSet`,
  `isFullDimensional_duffingInputSet`, `duffingDynamics`, `duffingSystem`, `duffingConstraintPoly`,
  `duffing_state_input_eq_semialgebraic`, `isPolynomialStateInputFn_duffingConstraintPoly`,
  `isPolynomialDynamics_duffingDynamics`, `duffing_satisfies_assumption1`.
- Section 5, monomial lifting maps `ψ₁, ψ₂, ψ₃` and Assumption 2 on hyper-box disturbances
  (line 431): `duffingPsi1`, `duffingPsi2`, `duffingPsi3`, `duffing_affineSystemAssumption`,
  `duffing_psi1_assumption2`, `duffing_psi2_assumption2`, `duffing_psi3_assumption2`,
  `duffing_pair_satisfies_assumption2`.
- Section 5, polyhedron inflation `h_j ↦ h_j + 10` preserving simulation
  `LifSys_i ≼ \tilde{LifSys}_j` (lines 431–432): `ofAffine_refinesWith_id_of_subset`,
  `halfspacePolyhedron_mono`, `ofAffine_refines_inflated_by_ten`,
  `halfspacePolyhedron_boxHRHS_add_ten_eq_Icc`, `ofAffine_box_refines_inflated_by_ten`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2401_14909

open Set Function Matrix BigOperators
open scoped Pointwise

/-! ### Section 5: Discretized Duffing System & Disturbance Polyhedron Inflation -/

section DuffingExperiment

/-- The Duffing state constraint set `X = [-2, 2] × [-3, 3] ⊆ ℝ^2` (Section 5, line 429). -/
def duffingStateSet : Set (Fin 2 → ℝ) :=
  Set.Icc ![-2, -3] ![2, 3]

@[simp, grind =]
theorem mem_duffingStateSet_iff {x : Fin 2 → ℝ} :
    x ∈ duffingStateSet ↔ -2 ≤ x 0 ∧ x 0 ≤ 2 ∧ -3 ≤ x 1 ∧ x 1 ≤ 3 := by
  rw [duffingStateSet, Set.mem_Icc, Pi.le_def, Pi.le_def, Fin.forall_fin_two, Fin.forall_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  tauto

/-- `duffingStateSet` is a convex polytope. -/
theorem isPolytope_duffingStateSet : Convex.IsPolytope duffingStateSet :=
  isPolytope_Icc (by intro i; fin_cases i <;> norm_num)

/-- `duffingStateSet` is full-dimensional. -/
theorem isFullDimensional_duffingStateSet : Convex.IsFullDimensional duffingStateSet :=
  isFullDimensional_Icc (by intro i; fin_cases i <;> norm_num)

/-- The Duffing input constraint set `U = [-50, 50]^1 ⊆ ℝ^1` (Section 5, line 429). -/
def duffingInputSet : Set (Fin 1 → ℝ) :=
  Set.Icc (fun _ ↦ (-50 : ℝ)) (fun _ ↦ 50)

@[simp, grind =]
theorem mem_duffingInputSet_iff {u : Fin 1 → ℝ} :
    u ∈ duffingInputSet ↔ -50 ≤ u 0 ∧ u 0 ≤ 50 := by
  rw [duffingInputSet, Set.mem_Icc, Pi.le_def, Pi.le_def]
  constructor
  · intro h
    exact ⟨h.1 0, h.2 0⟩
  · intro h
    exact ⟨fun i ↦ by rw [Fin.eq_zero i]; exact h.1, fun i ↦ by rw [Fin.eq_zero i]; exact h.2⟩

/-- `duffingInputSet` is a convex polytope. -/
theorem isPolytope_duffingInputSet : Convex.IsPolytope duffingInputSet :=
  isPolytope_Icc (fun _ ↦ by norm_num)

/-- `duffingInputSet` is full-dimensional. -/
theorem isFullDimensional_duffingInputSet : Convex.IsFullDimensional duffingInputSet :=
  isFullDimensional_Icc (fun _ ↦ by norm_num)

/-- The explicit-Euler discretized Duffing dynamics `f_X : ℝ^2 → ℝ^1 → ℝ^2` with time step
`0.1 = 1 / 10` for `ẍ = 2 x - 2 x^3 - 0.5 ẋ + u` (Section 5, line 429). -/
noncomputable def duffingDynamics (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : Fin 2 → ℝ :=
  ![x 0 + (1 / 10 : ℝ) * x 1,
    x 1 + (1 / 10 : ℝ) * (2 * x 0 - 2 * (x 0) ^ 3 - (1 / 2 : ℝ) * x 1 + u 0)]

/-- The unlifted discretized Duffing control system `LifSys_X` (Section 5, line 429). -/
noncomputable def duffingSystem : System duffingStateSet duffingInputSet :=
  System.ofSingleValued duffingStateSet duffingInputSet duffingDynamics

/-- The six polynomial inequality functions `l_j(x, u) ≥ 0` (`j ∈ Fin 6`) defining
`duffingStateSet ×ˢ duffingInputSet` as required by Assumption 1. -/
def duffingConstraintPoly (j : Fin 6) (x : Fin 2 → ℝ) (u : Fin 1 → ℝ) : ℝ :=
  ![x 0 + 2, 2 - x 0, x 1 + 3, 3 - x 1, u 0 + 50, 50 - u 0] j

/-- `duffingStateSet ×ˢ duffingInputSet` has the semialgebraic representation
`{(x, u) | ∀ j : Fin 6, 0 ≤ duffingConstraintPoly j x u}` of Assumption 1. -/
theorem duffing_state_input_eq_semialgebraic :
    duffingStateSet ×ˢ duffingInputSet =
      {p : (Fin 2 → ℝ) × (Fin 1 → ℝ) | ∀ j : Fin 6, 0 ≤ duffingConstraintPoly j p.1 p.2} := by
  ext ⟨x, u⟩
  simp only [mem_prod, mem_duffingStateSet_iff, mem_duffingInputSet_iff, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hx0lo, hx0hi, hx1lo, hx1hi⟩, ⟨hu0lo, hu0hi⟩⟩ j
    fin_cases j <;> dsimp [duffingConstraintPoly] <;> linarith
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    dsimp [duffingConstraintPoly] at h0 h1 h2 h3 h4 h5
    exact ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Every constraint function `duffingConstraintPoly j` (`j ∈ Fin 6`) is polynomial. -/
theorem isPolynomialStateInputFn_duffingConstraintPoly (j : Fin 6) :
    IsPolynomialStateInputFn (duffingConstraintPoly j) := by
  fin_cases j
  · exact (isPolynomialStateInputFn_stateProj 0).add (isPolynomialStateInputFn_const 2)
  · exact (isPolynomialStateInputFn_const 2).sub (isPolynomialStateInputFn_stateProj 0)
  · exact (isPolynomialStateInputFn_stateProj 1).add (isPolynomialStateInputFn_const 3)
  · exact (isPolynomialStateInputFn_const 3).sub (isPolynomialStateInputFn_stateProj 1)
  · exact (isPolynomialStateInputFn_inputProj 0).add (isPolynomialStateInputFn_const 50)
  · exact (isPolynomialStateInputFn_const 50).sub (isPolynomialStateInputFn_inputProj 0)

/-- The discretized Duffing dynamics `duffingDynamics` is polynomial (Section 5, line 430). -/
theorem isPolynomialDynamics_duffingDynamics :
    IsPolynomialDynamics duffingDynamics := by
  intro i
  fin_cases i
  · dsimp [duffingDynamics]
    exact (isPolynomialStateInputFn_stateProj 0).add
      ((isPolynomialStateInputFn_const (1 / 10 : ℝ)).mul (isPolynomialStateInputFn_stateProj 1))
  · dsimp [duffingDynamics]
    exact (isPolynomialStateInputFn_stateProj 1).add
      ((isPolynomialStateInputFn_const (1 / 10 : ℝ)).mul
        ((((isPolynomialStateInputFn_const 2).mul (isPolynomialStateInputFn_stateProj 0)).sub
          ((isPolynomialStateInputFn_const 2).mul
            ((isPolynomialStateInputFn_stateProj 0).pow 3))).sub
          ((isPolynomialStateInputFn_const (1 / 2 : ℝ)).mul
            (isPolynomialStateInputFn_stateProj 1))
          |>.add (isPolynomialStateInputFn_inputProj 0)))

/-- Auxiliary coordinates for `duffingPsi1` (`0` extra lifted states). -/
def duffingPsi1Bar (_x : Fin 2 → ℝ) : Fin 0 → ℝ :=
  Fin.elim0

/-- Auxiliary coordinate `ψ₂^{\bar{x}}(x) = [x²] ∈ ℝ^1` for `duffingPsi2`. -/
def duffingPsi2Bar (x : Fin 2 → ℝ) : Fin 1 → ℝ :=
  fun _ ↦ (x 0) ^ 2

/-- Auxiliary coordinates `ψ₃^{\bar{x}}(x) = [x², x³]ᵀ ∈ ℝ^2` for `duffingPsi3`. -/
def duffingPsi3Bar (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(x 0) ^ 2, (x 0) ^ 3]

/-- The first Duffing lifting function `ψ₁(x) = [x, ẋ]ᵀ ∈ ℝ^{2 + 0}` (Section 5, line 431). -/
def duffingPsi1 (x : Fin 2 → ℝ) : Fin (2 + 0) → ℝ :=
  joinBlock x (duffingPsi1Bar x)

/-- The second Duffing lifting function `ψ₂(x) = [x, ẋ, x²]ᵀ ∈ ℝ^{2 + 1}` (Section 5, line 431). -/
def duffingPsi2 (x : Fin 2 → ℝ) : Fin (2 + 1) → ℝ :=
  joinBlock x (duffingPsi2Bar x)

/-- The third Duffing lifting function `ψ₃(x) = [x, ẋ, x², x³]ᵀ ∈ ℝ^{2 + 2}`
(Section 5, line 431). -/
def duffingPsi3 (x : Fin 2 → ℝ) : Fin (2 + 2) → ℝ :=
  joinBlock x (duffingPsi3Bar x)

@[simp]
theorem duffingPsi1_eq (x : Fin 2 → ℝ) : duffingPsi1 x = x := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) k
  exact joinBlock_apply_castAdd x (duffingPsi1Bar x) i

theorem duffingPsi2_eq_vec (x : Fin 2 → ℝ) : duffingPsi2 x = ![x 0, x 1, (x 0) ^ 2] := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by fin_cases k <;> simp) with rfl | rfl | rfl
  · exact joinBlock_apply_castAdd x (duffingPsi2Bar x) 0
  · exact joinBlock_apply_castAdd x (duffingPsi2Bar x) 1
  · exact joinBlock_apply_natAdd x (duffingPsi2Bar x) 0

theorem duffingPsi3_eq_vec (x : Fin 2 → ℝ) :
    duffingPsi3 x = ![x 0, x 1, (x 0) ^ 2, (x 0) ^ 3] := by
  ext k
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by fin_cases k <;> simp) with
    rfl | rfl | rfl | rfl
  · exact joinBlock_apply_castAdd x (duffingPsi3Bar x) 0
  · exact joinBlock_apply_castAdd x (duffingPsi3Bar x) 1
  · exact joinBlock_apply_natAdd x (duffingPsi3Bar x) 0
  · exact joinBlock_apply_natAdd x (duffingPsi3Bar x) 1

/-- `duffingPsi1` is a polynomial lifting function. -/
theorem isPolynomialVecMap_duffingPsi1 : IsPolynomialVecMap duffingPsi1 := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ Fin.elim0 j) k
  have hfun : (fun x : Fin 2 → ℝ ↦ duffingPsi1 x (Fin.castAdd 0 i)) = fun x ↦ x i :=
    funext fun x ↦ joinBlock_apply_castAdd x (duffingPsi1Bar x) i
  rw [hfun]
  exact isPolynomialFn_proj i

/-- `duffingPsi2` is a polynomial lifting function. -/
theorem isPolynomialVecMap_duffingPsi2 : IsPolynomialVecMap duffingPsi2 := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hfun : (fun x : Fin 2 → ℝ ↦ duffingPsi2 x (Fin.castAdd 1 i)) = fun x ↦ x i :=
      funext fun x ↦ joinBlock_apply_castAdd x (duffingPsi2Bar x) i
    rw [hfun]
    exact isPolynomialFn_proj i
  · have hfun : (fun x : Fin 2 → ℝ ↦ duffingPsi2 x (Fin.natAdd 2 j)) = fun x ↦ (x 0) ^ 2 :=
      funext fun x ↦ joinBlock_apply_natAdd x (duffingPsi2Bar x) j
    rw [hfun]
    exact (isPolynomialFn_proj 0).pow 2

/-- `duffingPsi3` is a polynomial lifting function. -/
theorem isPolynomialVecMap_duffingPsi3 : IsPolynomialVecMap duffingPsi3 := by
  intro k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have hfun : (fun x : Fin 2 → ℝ ↦ duffingPsi3 x (Fin.castAdd 2 i)) = fun x ↦ x i :=
      funext fun x ↦ joinBlock_apply_castAdd x (duffingPsi3Bar x) i
    rw [hfun]
    exact isPolynomialFn_proj i
  · rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
    · have hfun : (fun x : Fin 2 → ℝ ↦ duffingPsi3 x (Fin.natAdd 2 0)) = fun x ↦ (x 0) ^ 2 :=
        funext fun x ↦
          (joinBlock_apply_natAdd x (duffingPsi3Bar x) 0).trans (by simp [duffingPsi3Bar])
      rw [hfun]
      exact (isPolynomialFn_proj 0).pow 2
    · have hfun : (fun x : Fin 2 → ℝ ↦ duffingPsi3 x (Fin.natAdd 2 1)) = fun x ↦ (x 0) ^ 3 :=
        funext fun x ↦
          (joinBlock_apply_natAdd x (duffingPsi3Bar x) 1).trans (by simp [duffingPsi3Bar])
      rw [hfun]
      exact (isPolynomialFn_proj 0).pow 3

/-- Canonical left-inverse property `projMatrix 2 nABar *ᵥ joinBlock x (ψBar x) = x`. -/
theorem projMatrix_joinBlock_duffing {nABar : ℕ}
    (ψBar : (Fin 2 → ℝ) → (Fin nABar → ℝ)) (x : Fin 2 → ℝ) :
    projMatrix 2 nABar *ᵥ joinBlock x (ψBar x) = x := by
  rw [projMatrix_mulVec, fstBlock_joinBlock]

/-- Verification of Assumption 1 (`\label{assumption:computation:unlifted}`, Section 5, line 430):
the discretized Duffing system `duffingSystem`, paired with any affine lifted system
`LiftedSystem.ofAffine duffingStateSet duffingInputSet ψ_Z A_Z B_Z C_Z W_Z hleft` whose lifting map
`ψ_Z` is polynomial (such as `duffingPsi1`, `duffingPsi2`, or `duffingPsi3`) and whose disturbance
set `W_Z` is a nonempty convex polyhedron, satisfies `UnliftedComputationAssumption`. -/
theorem duffing_satisfies_assumption1
    {nZ : ℕ} (ψ_Z : (Fin 2 → ℝ) → (Fin nZ → ℝ))
    (hpoly_ψ : IsPolynomialVecMap ψ_Z)
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin 1) ℝ)
    (C_Z : Matrix (Fin 2) (Fin nZ) ℝ) (W_Z : Set (Fin nZ → ℝ))
    (hpoly_W : TauCeti.IsConvexPolyhedron W_Z) (hne_W : W_Z.Nonempty)
    (hleft : ∀ x : Fin 2 → ℝ, C_Z *ᵥ ψ_Z x = x) :
    UnliftedComputationAssumption duffingStateSet duffingInputSet duffingSystem
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet ψ_Z A_Z B_Z C_Z W_Z hleft)
      duffingConstraintPoly duffingDynamics A_Z B_Z C_Z W_Z :=
  ⟨duffing_state_input_eq_semialgebraic, isPolynomialStateInputFn_duffingConstraintPoly,
    rfl, isPolynomialDynamics_duffingDynamics, hpoly_W, hne_W,
    fun _ _ ↦ rfl, fun _ ↦ rfl, hpoly_ψ⟩

/-- Concrete instantiation of `UnliftedComputationAssumption` on `duffingSystem` and the degree-1
lifting map `duffingPsi1` with bounded box `W_1 = Set.Icc (-1 : Fin (2 + 0) → ℝ) 1`. -/
theorem duffing_satisfies_assumption1_psi1 :
    UnliftedComputationAssumption duffingStateSet duffingInputSet duffingSystem
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet duffingPsi1 0 0 (projMatrix 2 0)
        (Set.Icc (-1 : Fin (2 + 0) → ℝ) 1) (projMatrix_joinBlock_duffing duffingPsi1Bar))
      duffingConstraintPoly duffingDynamics 0 0 (projMatrix 2 0)
      (Set.Icc (-1 : Fin (2 + 0) → ℝ) 1) :=
  duffing_satisfies_assumption1 duffingPsi1 isPolynomialVecMap_duffingPsi1 0 0 (projMatrix 2 0)
    (Set.Icc (-1 : Fin (2 + 0) → ℝ) 1)
    (isConvexPolyhedron_Icc (-1) 1)
    (Set.nonempty_Icc.mpr (fun _ ↦ by norm_num))
    (projMatrix_joinBlock_duffing duffingPsi1Bar)

/-- Any affine lifted system on `(duffingStateSet, duffingInputSet)` with lifting map
`fun x ↦ joinBlock x (ψBar x)` (polynomial) and strictly ordered axis-aligned disturbance hyper-box
`W = (boxHMatrix (2 + nABar)).halfspacePolyhedron (boxHRHS h_lower h_upper)` satisfies the lifted
system clauses of Assumption 2 (`AffineSystemAssumption`, Section 5, line 431). -/
theorem duffing_affineSystemAssumption {nABar : ℕ}
    (ψBar : (Fin 2 → ℝ) → (Fin nABar → ℝ))
    (hpoly_ψ : IsPolynomialVecMap (fun x ↦ joinBlock x (ψBar x)))
    (A : Matrix (Fin (2 + nABar)) (Fin (2 + nABar)) ℝ)
    (B : Matrix (Fin (2 + nABar)) (Fin 1) ℝ)
    {h_lower h_upper : Fin (2 + nABar) → ℝ}
    (hlt : ∀ k : Fin (2 + nABar), h_lower k < h_upper k) :
    let W := (boxHMatrix (2 + nABar)).halfspacePolyhedron (boxHRHS h_lower h_upper)
    AffineSystemAssumption
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet (fun x ↦ joinBlock x (ψBar x))
        A B (projMatrix 2 nABar) W (projMatrix_joinBlock_duffing ψBar))
      ψBar A B W := by
  intro W
  have hW_eq : W = Set.Icc h_lower h_upper := (Icc_eq_halfspacePolyhedron h_lower h_upper).symm
  refine ⟨fun _ ↦ rfl, fun _ ↦ rfl, hpoly_ψ, fun _ _ ↦ rfl, ?_, ?_⟩
  · rw [hW_eq]
    exact isConvexPolyhedron_Icc h_lower h_upper
  · rw [hW_eq]
    exact isFullDimensional_Icc hlt

/-- Any affine lifted system on Duffing state/input sets using `duffingPsi1` and a strictly ordered
hyper-box disturbance satisfies `AffineSystemAssumption`. -/
theorem duffing_psi1_assumption2
    (A₁ : Matrix (Fin (2 + 0)) (Fin (2 + 0)) ℝ) (B₁ : Matrix (Fin (2 + 0)) (Fin 1) ℝ)
    {h_lower h_upper : Fin (2 + 0) → ℝ} (hlt : ∀ k, h_lower k < h_upper k) :
    let W₁ := (boxHMatrix (2 + 0)).halfspacePolyhedron (boxHRHS h_lower h_upper)
    AffineSystemAssumption
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet duffingPsi1 A₁ B₁ (projMatrix 2 0) W₁
        (projMatrix_joinBlock_duffing duffingPsi1Bar))
      duffingPsi1Bar A₁ B₁ W₁ :=
  duffing_affineSystemAssumption duffingPsi1Bar isPolynomialVecMap_duffingPsi1 A₁ B₁ hlt

/-- Any affine lifted system on Duffing state/input sets using `duffingPsi2` and a strictly ordered
hyper-box disturbance satisfies `AffineSystemAssumption`. -/
theorem duffing_psi2_assumption2
    (A₂ : Matrix (Fin (2 + 1)) (Fin (2 + 1)) ℝ) (B₂ : Matrix (Fin (2 + 1)) (Fin 1) ℝ)
    {h_lower h_upper : Fin (2 + 1) → ℝ} (hlt : ∀ k, h_lower k < h_upper k) :
    let W₂ := (boxHMatrix (2 + 1)).halfspacePolyhedron (boxHRHS h_lower h_upper)
    AffineSystemAssumption
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet duffingPsi2 A₂ B₂ (projMatrix 2 1) W₂
        (projMatrix_joinBlock_duffing duffingPsi2Bar))
      duffingPsi2Bar A₂ B₂ W₂ :=
  duffing_affineSystemAssumption duffingPsi2Bar isPolynomialVecMap_duffingPsi2 A₂ B₂ hlt

/-- Any affine lifted system on Duffing state/input sets using `duffingPsi3` and a strictly ordered
hyper-box disturbance satisfies `AffineSystemAssumption`. -/
theorem duffing_psi3_assumption2
    (A₃ : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ) (B₃ : Matrix (Fin (2 + 2)) (Fin 1) ℝ)
    {h_lower h_upper : Fin (2 + 2) → ℝ} (hlt : ∀ k, h_lower k < h_upper k) :
    let W₃ := (boxHMatrix (2 + 2)).halfspacePolyhedron (boxHRHS h_lower h_upper)
    AffineSystemAssumption
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet duffingPsi3 A₃ B₃ (projMatrix 2 2) W₃
        (projMatrix_joinBlock_duffing duffingPsi3Bar))
      duffingPsi3Bar A₃ B₃ W₃ :=
  duffing_affineSystemAssumption duffingPsi3Bar isPolynomialVecMap_duffingPsi3 A₃ B₃ hlt

/-- Any pair of Duffing affine lifted systems (`ψYBar`, `ψZBar`, e.g., any pair from
`{duffingPsi1, duffingPsi2, duffingPsi3}`) with strictly ordered axis-aligned hyper-box disturbance
sets satisfies full Assumption 2 (`AffineComparisonAssumption`, Section 5, line 431). -/
theorem duffing_pair_satisfies_assumption2 {nYBar nZBar : ℕ}
    (ψYBar : (Fin 2 → ℝ) → (Fin nYBar → ℝ))
    (ψZBar : (Fin 2 → ℝ) → (Fin nZBar → ℝ))
    (hpoly_ψY : IsPolynomialVecMap (fun x ↦ joinBlock x (ψYBar x)))
    (hpoly_ψZ : IsPolynomialVecMap (fun x ↦ joinBlock x (ψZBar x)))
    (A_Y : Matrix (Fin (2 + nYBar)) (Fin (2 + nYBar)) ℝ)
    (B_Y : Matrix (Fin (2 + nYBar)) (Fin 1) ℝ)
    {h_Y_lo h_Y_hi : Fin (2 + nYBar) → ℝ} (hlt_Y : ∀ k, h_Y_lo k < h_Y_hi k)
    (A_Z : Matrix (Fin (2 + nZBar)) (Fin (2 + nZBar)) ℝ)
    (B_Z : Matrix (Fin (2 + nZBar)) (Fin 1) ℝ)
    {h_Z_lo h_Z_hi : Fin (2 + nZBar) → ℝ} (hlt_Z : ∀ k, h_Z_lo k < h_Z_hi k) :
    let W_Y := (boxHMatrix (2 + nYBar)).halfspacePolyhedron (boxHRHS h_Y_lo h_Y_hi)
    let W_Z := (boxHMatrix (2 + nZBar)).halfspacePolyhedron (boxHRHS h_Z_lo h_Z_hi)
    AffineComparisonAssumption
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet (fun x ↦ joinBlock x (ψYBar x))
        A_Y B_Y (projMatrix 2 nYBar) W_Y (projMatrix_joinBlock_duffing ψYBar))
      (LiftedSystem.ofAffine duffingStateSet duffingInputSet (fun x ↦ joinBlock x (ψZBar x))
        A_Z B_Z (projMatrix 2 nZBar) W_Z (projMatrix_joinBlock_duffing ψZBar))
      ψYBar ψZBar A_Y B_Y W_Y A_Z B_Z W_Z :=
  ⟨isPolytope_duffingStateSet, isFullDimensional_duffingStateSet,
    isPolytope_duffingInputSet, isFullDimensional_duffingInputSet,
    duffing_affineSystemAssumption ψYBar hpoly_ψY A_Y B_Y hlt_Y,
    duffing_affineSystemAssumption ψZBar hpoly_ψZ A_Z B_Z hlt_Z⟩

/-- Polyhedron inflation lemma (Section 5, line 431): if `W₁ ⊆ W₂` and `W₁` is nonempty, then the
affine lifted system with disturbance set `W₁` refines the affine lifted system with the same
`(ψ, A, B, C)` and inflated disturbance set `W₂` via the identity refinement map `I`. -/
theorem ofAffine_refinesWith_id_of_subset
    {nX nU nY : ℕ} {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}
    (ψ : (Fin nX → ℝ) → (Fin nY → ℝ))
    (A : Matrix (Fin nY) (Fin nY) ℝ) (B : Matrix (Fin nY) (Fin nU) ℝ)
    (C : Matrix (Fin nX) (Fin nY) ℝ)
    {W₁ W₂ : Set (Fin nY → ℝ)} (hW₁ : W₁.Nonempty) (hsub : W₁ ⊆ W₂)
    (hleft : ∀ x : Fin nX → ℝ, C *ᵥ ψ x = x) :
    (LiftedSystem.ofAffine X U ψ A B C W₁ hleft).RefinesWith
      (LiftedSystem.ofAffine X U ψ A B C W₂ hleft)
      (setValuedId (Fin nY → ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x _hx
    simp
  · intro z _hz u _hu
    simp only [setValuedId_apply, setValuedImage2_singleton, setValuedImage_setValuedId,
      LiftedSystem.ofAffine_f]
    exact add_subset_add Subset.rfl hsub
  · intro z
    simp
  · intro z _hz u _hu y _hy hfy
    rcases hW₁ with ⟨w₀, hw₀⟩
    have hmem : A *ᵥ y + B *ᵥ u + w₀ ∈
        (LiftedSystem.ofAffine X U ψ A B C W₁ hleft).f y u :=
      add_mem_add (mem_singleton (A *ᵥ y + B *ᵥ u)) hw₀
    rw [hfy] at hmem
    exact False.elim hmem

/-- If `h₁ ≤ h₂` componentwise (for example `h₂ = h₁ + 10`), then
`H.halfspacePolyhedron h₁ ⊆ H.halfspacePolyhedron h₂`. -/
theorem halfspacePolyhedron_mono {I : Type*} {nY : ℕ}
    (H : Matrix I (Fin nY) ℝ) {h₁ h₂ : I → ℝ} (hle : h₁ ≤ h₂) :
    H.halfspacePolyhedron h₁ ⊆ H.halfspacePolyhedron h₂ :=
  fun _z hz i ↦ le_trans (hz i) (hle i)

/-- Inflating each component of the axis-aligned box right-hand side `boxHRHS h_lower h_upper` by
`10` produces the inflated box `Set.Icc (fun i ↦ h_lower i - 10) (fun i ↦ h_upper i + 10)`. -/
theorem halfspacePolyhedron_boxHRHS_add_ten_eq_Icc {n : ℕ} (h_lower h_upper : Fin n → ℝ) :
    (boxHMatrix n).halfspacePolyhedron (fun k ↦ boxHRHS h_lower h_upper k + 10) =
      Set.Icc (fun i ↦ h_lower i - 10) (fun i ↦ h_upper i + 10) := by
  have heq : (fun k ↦ boxHRHS h_lower h_upper k + 10) =
      boxHRHS (fun i ↦ h_lower i - 10) (fun i ↦ h_upper i + 10) := by
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) k
    · simp only [boxHRHS_apply_castAdd]
      ring
    · simp only [boxHRHS_apply_natAdd]
  rw [heq, ← Icc_eq_halfspacePolyhedron]

/-- Disturbance inflation monotonicity (Section 5, lines 431–432): inflating the right-hand side
vector `h` of an affine lifted system's disturbance polyhedron `H.halfspacePolyhedron h` to
`h + 10` preserves any existing simulation relation `LifSys_i ≼ LifSys_j`, yielding
`LifSys_i ≼ LifSys̃_j`. -/
theorem ofAffine_refines_inflated_by_ten
    {nX nU nY nZ : ℕ} {I : Type*}
    {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}
    (lsysY : LiftedSystem X U nY)
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    (H_Z : Matrix I (Fin nZ) ℝ) (h_Z : I → ℝ)
    (hne : (H_Z.halfspacePolyhedron h_Z).Nonempty)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    (href : lsysY.Refines
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z (H_Z.halfspacePolyhedron h_Z) hleft)) :
    lsysY.Refines
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z
        (H_Z.halfspacePolyhedron (fun i ↦ h_Z i + 10)) hleft) := by
  refine href.trans ⟨setValuedId (Fin nZ → ℝ), ?_⟩
  refine ofAffine_refinesWith_id_of_subset ψ_Z A_Z B_Z C_Z hne ?_ hleft
  exact halfspacePolyhedron_mono H_Z (fun i ↦ by linarith)

/-- Axis-aligned hyper-box specialization of `ofAffine_refines_inflated_by_ten` (Section 5, lines
431–432): for any nonempty axis-aligned box disturbance `W = (boxHMatrix nZ).halfspacePolyhedron
(boxHRHS h_lower h_upper)` (`h_lower ≤ h_upper`), inflating `h ↦ h + 10` preserves simulation
`LifSys_i ≼ \tilde{LifSys}_j`. -/
theorem ofAffine_box_refines_inflated_by_ten
    {nX nU nZ : ℕ} {nY : ℕ}
    {X : Set (Fin nX → ℝ)} {U : Set (Fin nU → ℝ)}
    (lsysY : LiftedSystem X U nY)
    (ψ_Z : (Fin nX → ℝ) → (Fin nZ → ℝ))
    (A_Z : Matrix (Fin nZ) (Fin nZ) ℝ) (B_Z : Matrix (Fin nZ) (Fin nU) ℝ)
    (C_Z : Matrix (Fin nX) (Fin nZ) ℝ)
    {h_lower h_upper : Fin nZ → ℝ} (hle : h_lower ≤ h_upper)
    (hleft : ∀ x : Fin nX → ℝ, C_Z *ᵥ ψ_Z x = x)
    (href : lsysY.Refines
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z
        ((boxHMatrix nZ).halfspacePolyhedron (boxHRHS h_lower h_upper)) hleft)) :
    lsysY.Refines
      (LiftedSystem.ofAffine X U ψ_Z A_Z B_Z C_Z
        ((boxHMatrix nZ).halfspacePolyhedron (fun k ↦ boxHRHS h_lower h_upper k + 10)) hleft) :=
  ofAffine_refines_inflated_by_ten lsysY ψ_Z A_Z B_Z C_Z (boxHMatrix nZ) (boxHRHS h_lower h_upper)
    (by rw [← Icc_eq_halfspacePolyhedron]; exact Set.nonempty_Icc.mpr hle) hleft href

end DuffingExperiment

end Papers.arxiv_2401_14909

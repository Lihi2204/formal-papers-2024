module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2407_02020.APAPC
public import Papers.arxiv_2407_02020.Chebyshev
public import Papers.arxiv_2407_02020.Defs

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Strongly Convex Communication-Friendly Reformulation and Spectral Preconditioning

Formalizes Sections 4.1–4.2 and Appendices B.1–B.3 of Yarmoshik et al., *Decentralized
Optimization with Coupled Constraints* (`arXiv:2407.02020`): canonical primal solution,
preconditioned zero-sum gossip operators, lifted primal-dual spaces and constraint operators,
equivalence of the augmented-Lagrangian reformulation, gradient and Bregman identities, smoothness
and strong convexity of `G`, singular-value bounds for `B`, Chebyshev preconditioning into
`K u = b'`, compatibility with `apapcPrimalSol`, and Appendix B.3 parameter bounds.

## Main declarations

* `coupledPrimalSol`, `coupledPrimalSol_spec`, `eq_coupledPrimalSol_of_isMinOn`,
  `IsZeroSumGossipPrecond`, `IsZeroSumGossipPrecond.cond_le`,
  `isZeroSumGossipPrecond_liftedGossipOp`, `chebyshevGossipOp`, `natDegree_chebyshevGossipPoly_le`,
  `isZeroSumGossipPrecond_chebyshevGossipOp`, `chebyshevGossipOp_apply_eq_sub_chebyshevIterOp`.
* `LiftedAmbientSpace`, `LiftedSubspace`, `liftedSubspaceIncl`, `ambientConstraintOp`,
  `liftedConstraintOp`, `sigmaMaxSq_liftedConstraintOp_eq`, `sigmaMinPosSq_liftedConstraintOp_eq`,
  `augmentedObj`, `liftedObj`, `exists_dual_coupledBlockOp_add_eq_iff`,
  `existsUnique_zeroSum_coupledBlockOp_add_eq_iff`,
  `IsCoupledConstraintRegular.exists_liftedConstraintOp_eq`,
  `liftedConstraintOp_isMinOn_liftedObj_iff`, `ambientConstraintOp_isMinOn_augmentedObj_iff`.
* `liftedSubspaceIncl_gradient_liftedObj`, `bregmanDivergence_liftedObj`,
  `isSmoothStronglyConvex_liftedObj`, `liftedConstraintOp_spectral_bounds`,
  `ambientConstraintOp_spectral_bounds`.
* `chebyshevCoupledScale`, `chebyshevMuB`, `chebyshevLB`, `chebyshevPrecondOp`,
  `chebyshevPrecondOp_spectral_bounds`, `natDegree_chebyshevConstraintPoly_le`,
  `chebyshevPrecondOp_apply_eq_iff`, `chebyshevPrecondOp_adjoint_apply_sub`,
  `apapcPrimalSol_chebyshevPrecondOp_fst_eq_coupledPrimalSol`, `chebyshevLB_div_chebyshevMuB_le`,
  `quarter_mul_le_chebyshev_muG`, `chebyshev_LG_le_max`, `chebyshev_LG_div_muG_eq`,
  `isSmoothStronglyConvex_liftedObj_chebyshev`, `exists_reformulation_two_node_witness`.

## Source correspondence

* `\label{eq:main}`: `coupledPrimalSol`, `coupledPrimalSol_spec`, `eq_coupledPrimalSol_of_isMinOn`.
* `\label{eq:range_pW}`,
  `\label{alg:mult_pW}`: `IsZeroSumGossipPrecond`, `IsZeroSumGossipPrecond.cond_le`,
  `isZeroSumGossipPrecond_liftedGossipOp`, `chebyshevGossipOp`, `natDegree_chebyshevGossipPoly_le`,
  `isZeroSumGossipPrecond_chebyshevGossipOp`, `chebyshevGossipOp_apply_eq_sub_chebyshevIterOp`.
* `\label{eq:lifted}`, `\label{eq:G}`: `LiftedAmbientSpace`, `LiftedSubspace`, `liftedSubspaceIncl`,
  `ambientConstraintOp`, `liftedConstraintOp`, `augmentedObj`, `liftedObj`,
  `exists_dual_coupledBlockOp_add_eq_iff`, `existsUnique_zeroSum_coupledBlockOp_add_eq_iff`,
  `IsCoupledConstraintRegular.exists_liftedConstraintOp_eq`,
  `liftedConstraintOp_isMinOn_liftedObj_iff`, `ambientConstraintOp_isMinOn_augmentedObj_iff`.
* `\label{lem:G}`,
  `\label{app:lem:G}`: `liftedSubspaceIncl_gradient_liftedObj`, `bregmanDivergence_liftedObj`,
  `isSmoothStronglyConvex_liftedObj`.
* `\label{lem:B}`, `\label{app:lem:B}`:
  `liftedConstraintOp_spectral_bounds`, `ambientConstraintOp_spectral_bounds`.
* `\label{lem:prob_cheb}`, `\label{eq:kappa_mK}`: `chebyshevCoupledScale`, `chebyshevMuB`,
  `chebyshevLB`, `chebyshevPrecondOp`, `chebyshevPrecondOp_spectral_bounds`,
  `natDegree_chebyshevConstraintPoly_le`, `chebyshevPrecondOp_apply_eq_iff`,
  `chebyshevPrecondOp_adjoint_apply_sub`,
  `apapcPrimalSol_chebyshevPrecondOp_fst_eq_coupledPrimalSol`, `chebyshevLB_div_chebyshevMuB_le`,
  `quarter_mul_le_chebyshev_muG`, `chebyshev_LG_le_max`, `chebyshev_LG_div_muG_eq`,
  `isSmoothStronglyConvex_liftedObj_chebyshev`.

## Formalization Notes

None.
-/

@[expose] public section

open Matrix Module PaperLib.Optimization.FirstOrder Set SimpleGraph
open scoped InnerProductSpace

namespace Papers.arxiv_2407_02020

/-! ### 1. Canonical Primal Solution of the Coupled-Constraint Problem -/

section CoupledPrimalSol
variable {n m : ℕ} {d : Fin n → ℕ}
/-- Canonical primal solution `x^*` minimizing `separableObj f` on `∑ i, (A_i x_i - b_i) = 0`. -/
noncomputable def coupledPrimalSol (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m) : PrimalSpace n d :=
  Classical.epsilon fun xStar ↦ (∑ i : Fin n, ((A i).toEuclideanLin (xStar i) - b i) = 0) ∧
    IsMinOn (separableObj f) {x | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0} xStar
theorem coupledPrimalSol_def (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m) :
    coupledPrimalSol f A b = Classical.epsilon fun xStar ↦
      (∑ i : Fin n, ((A i).toEuclideanLin (xStar i) - b i) = 0) ∧
      IsMinOn (separableObj f) {x | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0}
        xStar := rfl
/-- When `[NeZero n]`, every `f_i` is smooth and strongly convex, and the coupled constraint is
feasible, `coupledPrimalSol f A b` is feasible and minimizes `separableObj f`. -/
theorem coupledPrimalSol_spec [NeZero n] {μ_f L_f : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hfeas : ∃ x : PrimalSpace n d, ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0) :
    (∑ i : Fin n, ((A i).toEuclideanLin (coupledPrimalSol f A b i) - b i) = 0) ∧
      IsMinOn (separableObj f) {x | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0}
        (coupledPrimalSol f A b) := by
  obtain ⟨xStar, hxStar, _⟩ := existsUnique_coupledConstrainedMin hf A b hfeas
  let P : PrimalSpace n d → Prop := fun x ↦ (∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0) ∧
    IsMinOn (separableObj f) {x' | ∑ i : Fin n, ((A i).toEuclideanLin (x' i) - b i) = 0} x
  change P (coupledPrimalSol f A b); rw [coupledPrimalSol_def]
  exact Classical.epsilon_spec (p := P) ⟨xStar, hxStar⟩
/-- Any feasible minimizer `x` of `separableObj f` over `{x | ∑ i, (A_i x_i - b_i) = 0}` equals
`coupledPrimalSol f A b`. -/
theorem eq_coupledPrimalSol_of_isMinOn [NeZero n] {μ_f L_f : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m} {x : PrimalSpace n d}
    (hx : ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0)
    (hmin : IsMinOn (separableObj f)
      {x' | ∑ i : Fin n, ((A i).toEuclideanLin (x' i) - b i) = 0} x) :
    x = coupledPrimalSol f A b := by
  obtain ⟨_, _, huniq⟩ := existsUnique_coupledConstrainedMin hf A b ⟨x, hx⟩
  exact (huniq x ⟨hx, hmin⟩).trans
    (huniq (coupledPrimalSol f A b) (coupledPrimalSol_spec hf ⟨x, hx⟩)).symm
end CoupledPrimalSol

/-! ### 2. Preconditioned Zero-Sum Gossip Operators -/

private lemma adjoint_eq_self_of_isSymmetric {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hSymm : T.toLinearMap.IsSymmetric) :
    T.adjoint = T := ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ by
  rw [ContinuousLinearMap.adjoint_inner_left]; exact (hSymm x y).symm
/-- Symmetric positive semidefinite gossip preconditioner `W'` on `DualNodeSpace n m` with range
`zeroSumSubspace n m`, kernel `consensusSubspace n m`, and squared bounds `(μ_W', L_W')`. -/
def IsZeroSumGossipPrecond {n m : ℕ} (μ_W' L_W' : ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) : Prop :=
  W'.toLinearMap.IsSymmetric ∧ (∀ y : DualNodeSpace n m, 0 ≤ ⟪y, W' y⟫_ℝ) ∧
    LinearMap.range W'.toLinearMap = zeroSumSubspace n m ∧
    LinearMap.ker W'.toLinearMap = consensusSubspace n m ∧ 0 < μ_W' ∧ μ_W' ≤ L_W' ∧
    μ_W' ≤ lambdaMinPos W' ^ 2 ∧ lambdaMax W' ^ 2 ≤ L_W'
theorem isZeroSumGossipPrecond_def {n m : ℕ} (μ_W' L_W' : ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) :
    IsZeroSumGossipPrecond μ_W' L_W' W' = (W'.toLinearMap.IsSymmetric ∧
      (∀ y : DualNodeSpace n m, 0 ≤ ⟪y, W' y⟫_ℝ) ∧
      LinearMap.range W'.toLinearMap = zeroSumSubspace n m ∧
      LinearMap.ker W'.toLinearMap = consensusSubspace n m ∧ 0 < μ_W' ∧ μ_W' ≤ L_W' ∧
      μ_W' ≤ lambdaMinPos W' ^ 2 ∧ lambdaMax W' ^ 2 ≤ L_W') := rfl
@[simp, grind =] theorem isZeroSumGossipPrecond_iff {n m : ℕ} {μ_W' L_W' : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} :
    IsZeroSumGossipPrecond μ_W' L_W' W' ↔ W'.toLinearMap.IsSymmetric ∧
      (∀ y : DualNodeSpace n m, 0 ≤ ⟪y, W' y⟫_ℝ) ∧
      LinearMap.range W'.toLinearMap = zeroSumSubspace n m ∧
      LinearMap.ker W'.toLinearMap = consensusSubspace n m ∧ 0 < μ_W' ∧ μ_W' ≤ L_W' ∧
      μ_W' ≤ lambdaMinPos W' ^ 2 ∧ lambdaMax W' ^ 2 ≤ L_W' := Iff.rfl
/-- Spectral condition-ratio bound `λ_max(W') / λ_{min^+}(W') ≤ √(L_W' / μ_W')`. -/
theorem IsZeroSumGossipPrecond.cond_le {n m : ℕ} {μ_W' L_W' : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') :
    lambdaMax W' / lambdaMinPos W' ≤ Real.sqrt (L_W' / μ_W') := by
  rcases hW' with ⟨_, _, _, _, hμ, hμL, hmin, hmax⟩; rw [Real.sqrt_div (hμ.trans_le hμL).le]
  exact div_le_div₀ (Real.sqrt_nonneg _)
    ((Real.sqrt_sq (lambdaMax_nonneg W')).symm.trans_le (Real.sqrt_le_sqrt hmax))
    (Real.sqrt_pos.mpr hμ)
    ((Real.sqrt_le_sqrt hmin).trans_eq (Real.sqrt_sq (lambdaMinPos_nonneg W')))
/-- Under `[NeZero m]` and `IsGossipMatrix G μ_W L_W W`, `liftedGossipOp m W` satisfies
`IsZeroSumGossipPrecond μ_W L_W`. -/
theorem isZeroSumGossipPrecond_liftedGossipOp {n m : ℕ} [NeZero m] {G : SimpleGraph (Fin n)}
    {μ_W L_W : ℝ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) :
    IsZeroSumGossipPrecond μ_W L_W (liftedGossipOp m W) := by
  obtain ⟨hPSD, _, hker, hμ, hμL, hmin, hmax⟩ := isGossipMatrix_iff.mp hW
  have hSymm : W.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPSD.isHermitian
  exact ⟨isSymmetric_liftedGossipOp m hSymm, inner_liftedGossipOp_nonneg m hPSD,
    range_liftedGossipOp_eq_zeroSumSubspace hSymm hker,
    ker_liftedGossipOp_eq_consensusSubspace hker, hμ, hμL,
    by rwa [lambdaMinPos_liftedGossipOp], by rwa [lambdaMax_liftedGossipOp]⟩
/-- Chebyshev-preconditioned gossip operator `W' = P_{√μ_W, √L_W}(W ⊗ I_m)`. -/
noncomputable def chebyshevGossipOp {n : ℕ} (m : ℕ) (μ_W L_W : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    DualNodeSpace n m →L[ℝ] DualNodeSpace n m :=
  clmPolyApply (chebyshevFilterPoly (Real.sqrt μ_W) (Real.sqrt L_W)) (liftedGossipOp m W)
theorem chebyshevGossipOp_def {n : ℕ} (m : ℕ) (μ_W L_W : ℝ) (W : Matrix (Fin n) (Fin n) ℝ) :
    chebyshevGossipOp m μ_W L_W W =
      clmPolyApply (chebyshevFilterPoly (Real.sqrt μ_W) (Real.sqrt L_W)) (liftedGossipOp m W) := rfl
/-- Degree bound `deg P_{√μ_W, √L_W} ≤ ⌈√(√(L_W / μ_W))⌉₊` when `0 < μ_W ≤ L_W`. -/
theorem natDegree_chebyshevGossipPoly_le {μ_W L_W : ℝ} (hμ : 0 < μ_W) (hL : μ_W ≤ L_W) :
    (chebyshevFilterPoly (Real.sqrt μ_W) (Real.sqrt L_W)).natDegree ≤
      ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ := by
  rw [Real.sqrt_div (hμ.trans_le hL).le μ_W]
  exact natDegree_chebyshevFilterPoly_le (Real.sqrt_pos.mpr hμ) (Real.sqrt_le_sqrt hL)
/-- Under `[NeZero m]` and `IsGossipMatrix G μ_W L_W W`, `chebyshevGossipOp m μ_W L_W W` satisfies
`IsZeroSumGossipPrecond ((11 / 15)^2) ((19 / 15)^2)`. -/
theorem isZeroSumGossipPrecond_chebyshevGossipOp {n m : ℕ} [NeZero m] {G : SimpleGraph (Fin n)}
    {μ_W L_W : ℝ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) :
    IsZeroSumGossipPrecond ((11 / 15 : ℝ) ^ 2) ((19 / 15 : ℝ) ^ 2)
      (chebyshevGossipOp m μ_W L_W W) := by
  rw [chebyshevGossipOp_def]; set W_op := liftedGossipOp m W
  obtain ⟨hSymm_W, hPSD_W, _, hKer_W, hμ, _, hMin_W, hMax_W⟩ :=
    isZeroSumGossipPrecond_iff.mp (isZeroSumGossipPrecond_liftedGossipOp (m := m) hW)
  set M := posSemidefSqrt W_op
  have hM_adj_comp : M.adjoint.comp M = W_op := by
    rw [adjoint_eq_self_of_isSymmetric (isSymmetric_posSemidefSqrt hSymm_W)]
    exact posSemidefSqrt_comp_self hSymm_W hPSD_W
  have hμ_M : Real.sqrt μ_W ≤ M.smallestNonzeroSingularValue ^ 2 := by
    rw [smallestNonzeroSingularValue_sq_posSemidefSqrt hSymm_W hPSD_W, ← lambdaMinPos_def]
    exact (Real.sqrt_le_sqrt hMin_W).trans_eq (Real.sqrt_sq (lambdaMinPos_nonneg W_op))
  have hL_M : ‖M‖ ^ 2 ≤ Real.sqrt L_W := by
    rw [opNorm_sq_posSemidefSqrt hSymm_W hPSD_W, ← lambdaMax_def]
    exact (Real.sqrt_sq (lambdaMax_nonneg W_op)).symm.trans_le (Real.sqrt_le_sqrt hMax_W)
  obtain ⟨hB_symm, hB_psd, hB_ker, hB_range, hB_norm, hSup, hInf, hB_smin⟩ :=
    chebyshevFilterPoly_gram_bounds (Real.sqrt_pos.mpr hμ) hμ_M hL_M
  have hKer_M := (ker_posSemidefSqrt hSymm_W hPSD_W).trans hKer_W; rw [← hM_adj_comp]
  refine ⟨hB_symm, hB_psd, ?_, hB_ker.trans hKer_M, by norm_num, by norm_num, ?_, ?_⟩
  · rw [hB_range, hKer_M, orthogonal_consensusSubspace_eq_zeroSumSubspace]
  · rw [lambdaMinPos_def]; exact pow_le_pow_left₀ (by norm_num) (hInf.trans hB_smin) 2
  · rw [lambdaMax_def]; exact pow_le_pow_left₀ (norm_nonneg _) (hB_norm.trans hSup) 2
/-- Two-term Chebyshev iteration identity for `chebyshevGossipOp` when `0 < μ_W ≤ L_W`. -/
theorem chebyshevGossipOp_apply_eq_sub_chebyshevIterOp {n m : ℕ} {μ_W L_W : ℝ}
    (hμ : 0 < μ_W) (hL : μ_W ≤ L_W) (W : Matrix (Fin n) (Fin n) ℝ) (y : DualNodeSpace n m) :
    chebyshevGossipOp m μ_W L_W W y = y - chebyshevIterOp y (liftedGossipOp m W) 0
      (Real.sqrt μ_W) (Real.sqrt L_W) ⌈Real.sqrt (Real.sqrt (L_W / μ_W))⌉₊ := by
  rw [chebyshevGossipOp_def, ← sub_zero y,
    clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIterOp (Real.sqrt_pos.mpr hμ)
      (Real.sqrt_le_sqrt hL) (map_zero _), sub_zero, Real.sqrt_div (hμ.trans_le hL).le μ_W]

/-! ### 3. Lifted Spaces, Constraint Operator `B`, and Augmented Objective `G` -/

/-- Ambient lifted primal-dual product space `X × (ℝ^m)^n` with the `ℓ₂` product inner product. -/
abbrev LiftedAmbientSpace (n m : ℕ) (d : Fin n → ℕ) : Type :=
  WithLp 2 (PrimalSpace n d × DualNodeSpace n m)
/-- Zero-sum lifted primal-dual subspace `U = X × L_m^⊥` with the `ℓ₂` product inner product. -/
abbrev LiftedSubspace (n m : ℕ) (d : Fin n → ℕ) : Type :=
  WithLp 2 (PrimalSpace n d × zeroSumSubspace n m)

section LiftedOperators
variable {n m : ℕ} {d : Fin n → ℕ}
/-- Canonical isometric linear inclusion `U = X × L_m^⊥ ↪ X × (ℝ^m)^n`. -/
noncomputable def liftedSubspaceIncl : LiftedSubspace n m d →ₗᵢ[ℝ] LiftedAmbientSpace n m d where
  toFun u := WithLp.toLp 2 (u.ofLp.1, (u.ofLp.2 : DualNodeSpace n m))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]; rfl
@[simp, grind =] theorem liftedSubspaceIncl_fst (u : LiftedSubspace n m d) :
    (liftedSubspaceIncl u).fst = u.fst := rfl
@[simp, grind =] theorem liftedSubspaceIncl_snd (u : LiftedSubspace n m d) :
    (liftedSubspaceIncl u).snd = (u.snd : DualNodeSpace n m) := rfl
theorem norm_liftedSubspaceIncl (u : LiftedSubspace n m d) : ‖liftedSubspaceIncl u‖ = ‖u‖ :=
  liftedSubspaceIncl.norm_map u
/-- Ambient coupled constraint operator `B_amb(x, y) = A x + γ W' y` on `LiftedAmbientSpace`. -/
noncomputable def ambientConstraintOp (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) :
    LiftedAmbientSpace n m d →L[ℝ] DualNodeSpace n m :=
  (coupledBlockOp A).comp (WithLp.fstL 2 ℝ (PrimalSpace n d) (DualNodeSpace n m)) +
    (γ • W').comp (WithLp.sndL 2 ℝ (PrimalSpace n d) (DualNodeSpace n m))
theorem ambientConstraintOp_def (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) :
    ambientConstraintOp A W' γ =
      (coupledBlockOp A).comp (WithLp.fstL 2 ℝ (PrimalSpace n d) (DualNodeSpace n m)) +
        (γ • W').comp (WithLp.sndL 2 ℝ (PrimalSpace n d) (DualNodeSpace n m)) := rfl
@[simp, grind =] theorem ambientConstraintOp_apply (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) (u : LiftedAmbientSpace n m d) :
    ambientConstraintOp A W' γ u = coupledBlockOp A u.ofLp.1 + γ • W' u.ofLp.2 := rfl
/-- Adjoint formula `(ambientConstraintOp A W' γ)† z = (A† z, γ W'† z)`. -/
@[simp] theorem ambientConstraintOp_adjoint_apply (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) (z : DualNodeSpace n m) :
    (ambientConstraintOp A W' γ).adjoint z =
      WithLp.toLp 2 ((coupledBlockOp A).adjoint z, γ • W'.adjoint z) :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, ambientConstraintOp_apply, WithLp.prod_inner_apply,
      inner_add_right, inner_smul_right]; dsimp only [WithLp.ofLp_toLp]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real,
      ContinuousLinearMap.adjoint_inner_left]
/-- Symmetric-preconditioner specialization `(ambientConstraintOp A W' γ)† z = (A† z, γ W' z)`. -/
theorem ambientConstraintOp_adjoint_apply_of_isSymmetric
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (γ : ℝ) (z : DualNodeSpace n m) : (ambientConstraintOp A W' γ).adjoint z =
      WithLp.toLp 2 ((coupledBlockOp A).adjoint z, γ • W' z) := by
  rw [ambientConstraintOp_adjoint_apply, adjoint_eq_self_of_isSymmetric hSymm]
/-- Restricted lifted constraint operator `B(x, y) = A x + γ W' y` on `LiftedSubspace n m d`. -/
noncomputable def liftedConstraintOp (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) :
    LiftedSubspace n m d →L[ℝ] DualNodeSpace n m :=
  (ambientConstraintOp A W' γ).comp liftedSubspaceIncl.toContinuousLinearMap
theorem liftedConstraintOp_def (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) :
    liftedConstraintOp A W' γ =
      (ambientConstraintOp A W' γ).comp liftedSubspaceIncl.toContinuousLinearMap := rfl
@[simp, grind =] theorem liftedConstraintOp_apply (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) (u : LiftedSubspace n m d) :
    liftedConstraintOp A W' γ u =
      coupledBlockOp A u.ofLp.1 + γ • W' (u.ofLp.2 : DualNodeSpace n m) := rfl
@[simp] theorem ambientConstraintOp_liftedSubspaceIncl
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) (u : LiftedSubspace n m d) :
    ambientConstraintOp A W' γ (liftedSubspaceIncl u) = liftedConstraintOp A W' γ u := rfl
@[simp] theorem liftedConstraintOp_adjoint_fst (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (γ : ℝ) (z : DualNodeSpace n m) :
    ((liftedConstraintOp A W' γ).adjoint z).fst = (coupledBlockOp A).adjoint z :=
  ext_inner_right ℝ fun x ↦ by
    let u₀ : LiftedSubspace n m d := WithLp.toLp 2 (x, 0)
    have h := ContinuousLinearMap.adjoint_inner_left (liftedConstraintOp A W' γ) u₀ z
    rw [WithLp.prod_inner_apply, liftedConstraintOp_apply] at h
    simpa [u₀, ContinuousLinearMap.adjoint_inner_left] using h
/-- Explicit adjoint formula for `liftedConstraintOp A W' γ` when `W'` is symmetric and maps into
`zeroSumSubspace n m`. -/
@[simp] theorem liftedConstraintOp_adjoint_apply (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (hRange : LinearMap.range W'.toLinearMap ≤ zeroSumSubspace n m)
    (γ : ℝ) (z : DualNodeSpace n m) :
    (liftedConstraintOp A W' γ).adjoint z = WithLp.toLp 2 ((coupledBlockOp A).adjoint z,
      ⟨γ • W' z, Submodule.smul_mem _ γ (hRange (LinearMap.mem_range_self _ z))⟩) :=
  ext_inner_right ℝ fun u ↦ by
    rw [ContinuousLinearMap.adjoint_inner_left, liftedConstraintOp_apply, WithLp.prod_inner_apply,
      inner_add_right, inner_smul_right]; dsimp only [WithLp.ofLp_toLp]
    rw [ContinuousLinearMap.adjoint_inner_left, Submodule.coe_inner, inner_smul_left,
      RCLike.conj_to_real]
    exact congrArg (⟪z, coupledBlockOp A u.ofLp.1⟫_ℝ + ·)
      (congrArg (γ * ·) (hSymm z (u.ofLp.2 : DualNodeSpace n m)).symm)
/-- Including `(liftedConstraintOp A W' γ)† z` into `LiftedAmbientSpace` recovers
`(ambientConstraintOp A W' γ)† z` when `W'` is symmetric and `range W' ≤ L_m^⊥`. -/
theorem liftedSubspaceIncl_liftedConstraintOp_adjoint
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (hRange : LinearMap.range W'.toLinearMap ≤ zeroSumSubspace n m)
    (γ : ℝ) (z : DualNodeSpace n m) :
    liftedSubspaceIncl ((liftedConstraintOp A W' γ).adjoint z) =
      (ambientConstraintOp A W' γ).adjoint z := by
  rw [liftedConstraintOp_adjoint_apply A hSymm hRange γ z,
    ambientConstraintOp_adjoint_apply_of_isSymmetric A hSymm γ z]; rfl
private lemma liftedConstraintOp_comp_adjoint_eq (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (hRange : LinearMap.range W'.toLinearMap ≤ zeroSumSubspace n m) (γ : ℝ) :
    (liftedConstraintOp A W' γ).adjoint.adjoint.comp (liftedConstraintOp A W' γ).adjoint =
      (ambientConstraintOp A W' γ).adjoint.adjoint.comp (ambientConstraintOp A W' γ).adjoint :=
  ContinuousLinearMap.ext fun z₁ ↦ ext_inner_right ℝ fun z₂ ↦ by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left (liftedConstraintOp A W' γ).adjoint,
      ContinuousLinearMap.adjoint_inner_left (ambientConstraintOp A W' γ).adjoint,
      ← liftedSubspaceIncl_liftedConstraintOp_adjoint A hSymm hRange γ z₁,
      ← liftedSubspaceIncl_liftedConstraintOp_adjoint A hSymm hRange γ z₂,
      liftedSubspaceIncl.inner_map_map]
/-- Equality of `sigmaMaxSq` for `liftedConstraintOp` and `ambientConstraintOp`. -/
theorem sigmaMaxSq_liftedConstraintOp_eq (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (hRange : LinearMap.range W'.toLinearMap ≤ zeroSumSubspace n m) (γ : ℝ) :
    sigmaMaxSq (liftedConstraintOp A W' γ) = sigmaMaxSq (ambientConstraintOp A W' γ) := by
  rw [← sigmaMaxSq_adjoint (liftedConstraintOp A W' γ),
    ← sigmaMaxSq_adjoint (ambientConstraintOp A W' γ), ← lambdaMax_adjoint_comp_self,
    ← lambdaMax_adjoint_comp_self, liftedConstraintOp_comp_adjoint_eq A hSymm hRange γ]
/-- Equality of `sigmaMinPosSq` for `liftedConstraintOp` and `ambientConstraintOp`. -/
theorem sigmaMinPosSq_liftedConstraintOp_eq (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (hRange : LinearMap.range W'.toLinearMap ≤ zeroSumSubspace n m) (γ : ℝ) :
    sigmaMinPosSq (liftedConstraintOp A W' γ) = sigmaMinPosSq (ambientConstraintOp A W' γ) := by
  rw [← sigmaMinPosSq_adjoint (liftedConstraintOp A W' γ),
    ← sigmaMinPosSq_adjoint (ambientConstraintOp A W' γ), ← lambdaMinPos_adjoint_comp_self,
    ← lambdaMinPos_adjoint_comp_self, liftedConstraintOp_comp_adjoint_eq A hSymm hRange γ]
/-- Augmented objective `G_amb(x, y) = F(x) + (r / 2) ‖A x + γ W' y - b‖^2`. -/
noncomputable def augmentedObj (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (r γ : ℝ) (u : LiftedAmbientSpace n m d) : ℝ :=
  separableObj f u.ofLp.1 + (r / 2) * ‖ambientConstraintOp A W' γ u - b‖ ^ 2
theorem augmentedObj_def (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (r γ : ℝ) (u : LiftedAmbientSpace n m d) :
    augmentedObj f A b W' r γ u =
      separableObj f u.ofLp.1 + (r / 2) * ‖ambientConstraintOp A W' γ u - b‖ ^ 2 := rfl
/-- Restricted lifted objective `G(x, y) = F(x) + (r / 2) ‖A x + γ W' y - b‖^2`. -/
noncomputable def liftedObj (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (r γ : ℝ) (u : LiftedSubspace n m d) : ℝ :=
  augmentedObj f A b W' r γ (liftedSubspaceIncl u)
theorem liftedObj_def (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (r γ : ℝ) (u : LiftedSubspace n m d) :
    liftedObj f A b W' r γ u = augmentedObj f A b W' r γ (liftedSubspaceIncl u) := rfl
theorem liftedObj_apply (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (r γ : ℝ) (u : LiftedSubspace n m d) :
    liftedObj f A b W' r γ u =
      separableObj f u.ofLp.1 + (r / 2) * ‖liftedConstraintOp A W' γ u - b‖ ^ 2 := rfl
private lemma augmentedObj_of_constraint_eq (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (r : ℝ) {γ : ℝ}
    {u : LiftedAmbientSpace n m d} (hu : ambientConstraintOp A W' γ u = b) :
    augmentedObj f A b W' r γ u = separableObj f u.ofLp.1 := by
  rw [augmentedObj_def, hu, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
private lemma liftedObj_of_constraint_eq (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (r : ℝ) {γ : ℝ}
    {u : LiftedSubspace n m d} (hu : liftedConstraintOp A W' γ u = b) :
    liftedObj f A b W' r γ u = separableObj f u.ofLp.1 := by
  rw [liftedObj_apply, hu, sub_self, norm_zero, sq, mul_zero, mul_zero, add_zero]
/-- Solvability of `A x + γ W' y = b` in `y : DualNodeSpace n m` is equivalent to
`∑ i, (A_i x_i - b_i) = 0` when `range W' = L_m^⊥` and `γ ≠ 0`. -/
theorem exists_dual_coupledBlockOp_add_eq_iff {μ_W' L_W' γ : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m}
    (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') (hγ : γ ≠ 0)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m) (x : PrimalSpace n d) :
    (∃ y : DualNodeSpace n m, coupledBlockOp A x + γ • W' y = b) ↔
      ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0 := by
  rw [← coupledBlockOp_sub_mem_zeroSumSubspace_iff, ← (isZeroSumGossipPrecond_iff.mp hW').2.2.1,
    LinearMap.mem_range]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨(-γ) • y, ?_⟩, fun ⟨z, hz⟩ ↦ ⟨(-γ⁻¹) • z, ?_⟩⟩
  · change W' ((-γ) • y) = coupledBlockOp A x - b
    rw [map_smul, neg_smul, eq_sub_iff_add_eq', ← hy, add_neg_cancel_right]
  · change W' z = coupledBlockOp A x - b at hz
    rw [map_smul, smul_smul, mul_neg, mul_inv_cancel₀ hγ, neg_one_smul, hz]; abel
/-- Unique solvability of `A x + γ W' y = b` in `y : zeroSumSubspace n m` is equivalent to
`∑ i, (A_i x_i - b_i) = 0`. -/
theorem existsUnique_zeroSum_coupledBlockOp_add_eq_iff {μ_W' L_W' γ : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m}
    (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') (hγ : γ ≠ 0)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m) (x : PrimalSpace n d) :
    (∃! y : zeroSumSubspace n m, coupledBlockOp A x + γ • W' (y : DualNodeSpace n m) = b) ↔
      ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0 := by
  have hKer := (isZeroSumGossipPrecond_iff.mp hW').2.2.2.1
  refine ⟨fun ⟨y, hy, _⟩ ↦
    (exists_dual_coupledBlockOp_add_eq_iff hW' hγ A b x).mp ⟨(y : DualNodeSpace n m), hy⟩,
    fun hx ↦ ?_⟩
  obtain ⟨z, hz⟩ := (exists_dual_coupledBlockOp_add_eq_iff hW' hγ A b x).mpr hx
  let y₀ : zeroSumSubspace n m :=
    ⟨(zeroSumSubspace n m).starProjection z, Submodule.starProjection_apply_mem _ z⟩
  have hdiff_orth : z - (y₀ : DualNodeSpace n m) ∈ (zeroSumSubspace n m)ᗮ :=
    Submodule.sub_starProjection_mem_orthogonal z
  rw [orthogonal_zeroSumSubspace_eq_consensusSubspace, ← hKer, LinearMap.mem_ker] at hdiff_orth
  have hW_eq : W' (y₀ : DualNodeSpace n m) = W' z :=
    (sub_eq_zero.mp (by rw [← map_sub]; exact hdiff_orth)).symm
  refine ⟨y₀, by dsimp only; rwa [hW_eq], fun y₁ hy₁ ↦ ?_⟩
  have hsub : γ • W' ((y₁ - y₀ : zeroSumSubspace n m) : DualNodeSpace n m) = 0 := by
    rw [Submodule.coe_sub, map_sub, smul_sub]
    exact sub_eq_zero.mpr <| add_left_cancel (hy₁.trans (by rw [← hW_eq] at hz; exact hz.symm))
  have hker_mem : ((y₁ - y₀ : zeroSumSubspace n m) : DualNodeSpace n m) ∈
      (zeroSumSubspace n m)ᗮ := by
    rw [orthogonal_zeroSumSubspace_eq_consensusSubspace, ← hKer, LinearMap.mem_ker]
    exact (smul_eq_zero.mp hsub).resolve_left hγ
  exact sub_eq_zero.mp <| Subtype.ext <|
    inner_self_eq_zero.mp ((Submodule.mem_orthogonal _ _).mp hker_mem _ (y₁ - y₀).2)
/-- Feasibility of `liftedConstraintOp A W' γ` from primal coupled feasibility. -/
theorem exists_liftedConstraintOp_eq {μ_W' L_W' γ : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m}
    (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') (hγ : γ ≠ 0)
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hfeas : ∃ x : PrimalSpace n d, ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0) :
    ∃ u₀ : LiftedSubspace n m d, liftedConstraintOp A W' γ u₀ = b := by
  obtain ⟨x₀, hx₀⟩ := hfeas
  obtain ⟨y₀, hy₀, _⟩ := (existsUnique_zeroSum_coupledBlockOp_add_eq_iff hW' hγ A b x₀).mpr hx₀
  exact ⟨WithLp.toLp 2 (x₀, y₀), hy₀⟩
/-- Feasibility of `liftedConstraintOp A W' γ` under `IsCoupledConstraintRegular`. -/
theorem IsCoupledConstraintRegular.exists_liftedConstraintOp_eq [NeZero n] {μ_A L_A μ_W' L_W' γ : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m}
    (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') (hγ : γ ≠ 0) :
    ∃ u₀ : LiftedSubspace n m d, liftedConstraintOp A W' γ u₀ = b :=
  Papers.arxiv_2407_02020.exists_liftedConstraintOp_eq hW' hγ
    (isCoupledConstraintRegular_iff.mp hA).1
/-- Equivalence of constrained minimizers of `liftedObj` on `LiftedSubspace` and primal coupled
minimizers of `separableObj f`. -/
theorem liftedConstraintOp_isMinOn_liftedObj_iff {μ_W' L_W' : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m}
    (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') {γ : ℝ} (hγ : γ ≠ 0)
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m) (r : ℝ)
    (uStar : LiftedSubspace n m d) :
    (liftedConstraintOp A W' γ uStar = b ∧
        IsMinOn (liftedObj f A b W' r γ) {u | liftedConstraintOp A W' γ u = b} uStar) ↔
      (liftedConstraintOp A W' γ uStar = b ∧ IsMinOn (separableObj f)
        {x | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0} uStar.ofLp.1) := by
  refine and_congr_right fun huStar ↦ ?_; rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin x hx ↦ ?_, fun hmin u hu ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hx
    obtain ⟨y, hy, _⟩ := (existsUnique_zeroSum_coupledBlockOp_add_eq_iff hW' hγ A b x).mpr hx
    have hu : liftedConstraintOp A W' γ (WithLp.toLp 2 (x, y)) = b := hy
    have hle := hmin (WithLp.toLp 2 (x, y)) hu
    rwa [liftedObj_of_constraint_eq f r huStar, liftedObj_of_constraint_eq f r hu] at hle
  · rw [Set.mem_ofPred_eq] at hu
    rw [liftedObj_of_constraint_eq f r huStar, liftedObj_of_constraint_eq f r hu]
    exact hmin u.ofLp.1
      ((exists_dual_coupledBlockOp_add_eq_iff hW' hγ A b u.ofLp.1).mp ⟨(u.ofLp.2 : _), hu⟩)
/-- Equivalence of constrained minimizers of `augmentedObj` on `LiftedAmbientSpace` and primal
coupled minimizers of `separableObj f`. -/
theorem ambientConstraintOp_isMinOn_augmentedObj_iff {μ_W' L_W' : ℝ}
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m}
    (hW' : IsZeroSumGossipPrecond μ_W' L_W' W') {γ : ℝ} (hγ : γ ≠ 0)
    (f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ)
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m) (r : ℝ)
    (uStar : LiftedAmbientSpace n m d) :
    (ambientConstraintOp A W' γ uStar = b ∧
        IsMinOn (augmentedObj f A b W' r γ) {u | ambientConstraintOp A W' γ u = b} uStar) ↔
      (ambientConstraintOp A W' γ uStar = b ∧ IsMinOn (separableObj f)
        {x | ∑ i : Fin n, ((A i).toEuclideanLin (x i) - b i) = 0} uStar.ofLp.1) := by
  refine and_congr_right fun huStar ↦ ?_; rw [isMinOn_iff, isMinOn_iff]
  refine ⟨fun hmin x hx ↦ ?_, fun hmin u hu ↦ ?_⟩
  · rw [Set.mem_ofPred_eq] at hx
    obtain ⟨y, hy⟩ := (exists_dual_coupledBlockOp_add_eq_iff hW' hγ A b x).mpr hx
    have hu : ambientConstraintOp A W' γ (WithLp.toLp 2 (x, y)) = b := hy
    have hle := hmin (WithLp.toLp 2 (x, y)) hu
    rwa [augmentedObj_of_constraint_eq f r huStar, augmentedObj_of_constraint_eq f r hu] at hle
  · rw [Set.mem_ofPred_eq] at hu
    rw [augmentedObj_of_constraint_eq f r huStar, augmentedObj_of_constraint_eq f r hu]
    exact hmin u.ofLp.1
      ((exists_dual_coupledBlockOp_add_eq_iff hW' hγ A b u.ofLp.1).mp ⟨u.ofLp.2, hu⟩)
end LiftedOperators

/-! ### 4. Explicit Gradient Formula and Smoothness / Strong Convexity of `G` -/

section GradientAndStrongConvexity
variable {n m : ℕ} {d : Fin n → ℕ}
private lemma contDiff_separableObj {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i)) : ContDiff ℝ 1 (separableObj f) := by
  let pr := fun i : Fin n ↦ PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin n ↦ EuclideanSpace ℝ (Fin (d j))) i
  rw [show separableObj f = fun x ↦ ∑ i : Fin n, f i (pr i x) from funext (separableObj_def f)]
  exact ContDiff.sum fun i _ ↦ (hf i).comp (pr i).contDiff
private lemma hasFDerivAt_separableObj {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i)) (x : PrimalSpace n d) :
    HasFDerivAt (separableObj f) (innerSL ℝ (WithLp.toLp 2 fun i ↦ gradient (f i) (x i))) x := by
  let pr := fun i : Fin n ↦ PiLp.proj (𝕜 := ℝ) 2 (fun j : Fin n ↦ EuclideanSpace ℝ (Fin (d j))) i
  have hsum := HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) fun i _ ↦
    HasFDerivAt.comp x (hasGradientAt_iff_hasFDerivAt_innerSL.mp
      (((hf i).differentiable one_ne_zero (x i)).hasGradientAt)) (pr i).hasFDerivAt
  rwa [show (∑ i ∈ (Finset.univ : Finset (Fin n)), f i ∘ ⇑(pr i)) = separableObj f by
    ext x'; simp [separableObj_def, pr],
    show (∑ i ∈ (Finset.univ : Finset (Fin n)), (innerSL ℝ (gradient (f i) (x i))).comp (pr i)) =
      innerSL ℝ (WithLp.toLp 2 fun i ↦ gradient (f i) (x i)) by
      ext w; simp [PiLp.inner_apply, pr]] at hsum
private lemma hasFDerivAt_quadPenalty {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (M : E →L[ℝ] F) (b : F) (r : ℝ) (u : E) :
    HasFDerivAt (fun v : E ↦ (r / 2) * ‖M v - b‖ ^ 2)
      (innerSL ℝ (M.adjoint (r • (M u - b)))) u := by
  have hrmul := (HasFDerivAt.comp (g := fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
    (f := fun x : E ↦ M x - b) u (hasFDerivAt_half_norm_sq (M u - b))
    (M.hasFDerivAt.sub_const b)).const_mul r
  have hfun : (fun v : E ↦ r * (((fun x : F ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ fun x : E ↦ M x - b) v)) =
      fun v : E ↦ (r / 2) * ‖M v - b‖ ^ 2 := by ext v; dsimp only [Function.comp_apply]; ring
  have hlin : r • ((innerSL ℝ (M u - b)).comp M) = innerSL ℝ (M.adjoint (r • (M u - b))) := by
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply, smul_eq_mul]
    rw [ContinuousLinearMap.adjoint_inner_left, inner_smul_left, RCLike.conj_to_real]
  rwa [hfun, hlin] at hrmul
/-- Explicit block gradient formula for `liftedObj` and compatibility with `liftedSubspaceIncl` and
`augmentedObj`. -/
theorem liftedSubspaceIncl_gradient_liftedObj
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i))
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hSymm : W'.toLinearMap.IsSymmetric)
    (hRange : LinearMap.range W'.toLinearMap ≤ zeroSumSubspace n m)
    (r γ : ℝ) (u : LiftedSubspace n m d) :
    let z := r • (liftedConstraintOp A W' γ u - b)
    liftedSubspaceIncl (gradient (liftedObj f A b W' r γ) u) =
      gradient (augmentedObj f A b W' r γ) (liftedSubspaceIncl u) ∧
    liftedSubspaceIncl (gradient (liftedObj f A b W' r γ) u) = WithLp.toLp 2
      (WithLp.toLp 2 (fun i ↦ gradient (f i) (u.ofLp.1 i) + ((A i)ᵀ).toEuclideanLin (z i)),
        γ • W' z) := by
  intro z
  let fstSub := WithLp.fstL 2 ℝ (PrimalSpace n d) (zeroSumSubspace n m)
  let fstAmb := WithLp.fstL 2 ℝ (PrimalSpace n d) (DualNodeSpace n m)
  set gF : PrimalSpace n d := WithLp.toLp 2 fun i ↦ gradient (f i) (u.ofLp.1 i)
  have hF_u := hasFDerivAt_separableObj hf u.ofLp.1
  have hd₁_sub := HasFDerivAt.comp (g := separableObj f) (f := fstSub) u hF_u fstSub.hasFDerivAt
  rw [show (innerSL ℝ gF).comp fstSub = innerSL ℝ (WithLp.toLp 2 (gF, 0)) by
    ext w; simp [fstSub]] at hd₁_sub
  have hd₁_amb := HasFDerivAt.comp (g := separableObj f) (f := fstAmb) (liftedSubspaceIncl u) hF_u
    fstAmb.hasFDerivAt
  rw [show (innerSL ℝ gF).comp fstAmb = innerSL ℝ (WithLp.toLp 2 (gF, 0)) by
    ext w; simp [fstAmb]] at hd₁_amb
  have hd_sub := hd₁_sub.add (hasFDerivAt_quadPenalty (liftedConstraintOp A W' γ) b r u)
  rw [show (separableObj f ∘ ⇑fstSub + fun v ↦ (r / 2) * ‖liftedConstraintOp A W' γ v - b‖ ^ 2) =
    liftedObj f A b W' r γ from funext fun v ↦ (liftedObj_apply f A b W' r γ v).symm,
    ← map_add (innerSL ℝ)] at hd_sub
  have hd_amb := hd₁_amb.add
    (hasFDerivAt_quadPenalty (ambientConstraintOp A W' γ) b r (liftedSubspaceIncl u))
  rw [show (separableObj f ∘ ⇑fstAmb +
    fun v ↦ (r / 2) * ‖ambientConstraintOp A W' γ v - b‖ ^ 2) = augmentedObj f A b W' r γ from
    funext fun v ↦ (augmentedObj_def f A b W' r γ v).symm, ← map_add (innerSL ℝ)] at hd_amb
  have hincl : liftedSubspaceIncl (gradient (liftedObj f A b W' r γ) u) =
      WithLp.toLp 2 (gF, 0) + (ambientConstraintOp A W' γ).adjoint z := by
    rw [(hasGradientAt_iff_hasFDerivAt_innerSL.mpr hd_sub).gradient, map_add,
      liftedSubspaceIncl_liftedConstraintOp_adjoint A hSymm hRange γ z]; rfl
  refine ⟨hincl.trans (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hd_amb).gradient.symm, ?_⟩
  rw [hincl, ambientConstraintOp_adjoint_apply_of_isSymmetric A hSymm γ z]
  exact WithLp.ofLp_injective 2 <| Prod.ext
    (WithLp.ofLp_injective 2 <| funext fun i ↦ by simp [gF]) (by simp)
/-- Exact Bregman-divergence decomposition `D_G(u₂, u₁) = D_F(x₂, x₁) + (r / 2) ‖B(u₂ - u₁)‖^2`. -/
theorem bregmanDivergence_liftedObj
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ} (hf : ∀ i : Fin n, ContDiff ℝ 1 (f i))
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (b : DualNodeSpace n m)
    (W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m) (r γ : ℝ) (u₂ u₁ : LiftedSubspace n m d) :
    bregmanDivergence (liftedObj f A b W' r γ) u₂ u₁ =
      bregmanDivergence (separableObj f) u₂.ofLp.1 u₁.ofLp.1 +
        (r / 2) * ‖liftedConstraintOp A W' γ (u₂ - u₁)‖ ^ 2 := by
  set B := liftedConstraintOp A W' γ
  let fstSub := WithLp.fstL 2 ℝ (PrimalSpace n d) (zeroSumSubspace n m)
  have hd₁ := HasFDerivAt.comp (g := separableObj f) (f := fstSub) u₁
    (((contDiff_separableObj hf).differentiable one_ne_zero u₁.ofLp.1).hasFDerivAt)
    fstSub.hasFDerivAt
  have hd₂ := HasFDerivAt.comp (g := fun x : DualNodeSpace n m ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
    (f := fun v : LiftedSubspace n m d ↦ B v - b) u₁ (hasFDerivAt_half_norm_sq (B u₁ - b))
    (B.hasFDerivAt.sub_const b)
  have hfun : liftedObj f A b W' r γ = fun v ↦ 1 * (separableObj f ∘ fstSub) v +
      r * (((fun x : DualNodeSpace n m ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ fun v ↦ B v - b) v) := by
    ext v; rw [liftedObj_apply]; dsimp only [Function.comp_apply]
    rw [show fstSub v = v.ofLp.1 from rfl, ← show B = liftedConstraintOp A W' γ from rfl]; ring
  rw [hfun, bregmanDivergence_linear_comb hd₁.differentiableAt hd₂.differentiableAt,
    one_mul, hd₁.bregmanDivergence_eq, hd₂.bregmanDivergence_eq]
  have hb₁ : bregmanDivergence (separableObj f) u₂.ofLp.1 u₁.ofLp.1 =
      (separableObj f ∘ fstSub) u₂ - (separableObj f ∘ fstSub) u₁ -
        ((fderiv ℝ (separableObj f) u₁.ofLp.1).comp fstSub) (u₂ - u₁) := by
    rw [bregmanDivergence_def]; rfl
  have hb₂ : ((fun x : DualNodeSpace n m ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ fun v ↦ B v - b) u₂ -
      ((fun x : DualNodeSpace n m ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∘ fun v ↦ B v - b) u₁ -
      ((innerSL ℝ (B u₁ - b)).comp B) (u₂ - u₁) = (1 / 2 : ℝ) * ‖B (u₂ - u₁)‖ ^ 2 := by
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [show B u₂ - b = (B u₁ - b) + B (u₂ - u₁) by rw [map_sub]; abel,
      norm_add_sq_real (B u₁ - b) (B (u₂ - u₁))]; ring
  rw [← hb₁, hb₂]; ring
private lemma norm_add_sq_ge_neg_add_half {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a w : E) : -‖a‖ ^ 2 + (1 / 2 : ℝ) * ‖w‖ ^ 2 ≤ ‖a + w‖ ^ 2 := by
  have hnn : 0 ≤ 2 * ‖a + (1 / 2 : ℝ) • w‖ ^ 2 := by positivity
  rw [norm_add_sq_real a ((1 / 2 : ℝ) • w), inner_smul_right, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow] at hnn
  rw [norm_add_sq_real a w]; linarith
private lemma norm_add_sq_le_two_mul_add {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a w : E) : ‖a + w‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  linarith [parallelogram_law_with_norm ℝ a w, sq_nonneg ‖a - w‖]
private lemma precond_smul_norm_sq_le {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} {L_W' : ℝ}
    (hmax : lambdaMax W' ^ 2 ≤ L_W') (γ : ℝ) (y : DualNodeSpace n m) :
    ‖γ • W' y‖ ^ 2 ≤ γ ^ 2 * L_W' * ‖y‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  have h1 : ‖W' y‖ ^ 2 ≤ lambdaMax W' ^ 2 * ‖y‖ ^ 2 := by
    rw [lambdaMax_def, ← sigmaMaxSq_def]; exact norm_apply_sq_le_sigmaMaxSq_mul_norm_sq W' y
  exact mul_le_mul_of_nonneg_left
    (h1.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))) (sq_nonneg γ)
private lemma precond_smul_norm_sq_ge {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} {μ_W' : ℝ}
    (hmin : μ_W' ≤ lambdaMinPos W' ^ 2) (γ : ℝ) {y : DualNodeSpace n m}
    (hy : y ∈ (LinearMap.ker W'.toLinearMap)ᗮ) : γ ^ 2 * μ_W' * ‖y‖ ^ 2 ≤ ‖γ • W' y‖ ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hmin (sq_nonneg _)).trans
    (lambdaMinPos_sq_mul_norm_sq_le hy)) (sq_nonneg γ)
/-- Smoothness and strong convexity of `liftedObj` on `U = X × L_m^⊥` for `r = μ_f / (2 L_A)` and
`γ^2 = (μ_A + L_A) / μ_W'`. -/
theorem isSmoothStronglyConvex_liftedObj [NeZero n] {μ_f L_f μ_A L_A μ_W' L_W' r γ : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hW' : IsZeroSumGossipPrecond μ_W' L_W' W')
    (hr : r = μ_f / (2 * L_A)) (hγ : γ ^ 2 = (μ_A + L_A) / μ_W') :
    IsSmoothStronglyConvex (μ_f * min (1 / 2) ((μ_A + L_A) / (4 * L_A)))
      (max (L_f + μ_f) (μ_f * ((μ_A + L_A) / L_A) * (L_W' / μ_W')))
      (liftedObj f A b W' r γ) := by
  obtain ⟨hμf, hLf, hF_cd, hF_breg⟩ :=
    isSmoothStronglyConvex_iff.mp (isSmoothStronglyConvex_separableObj hf)
  obtain ⟨_, hμA, hLA, hA_sup, _⟩ := isCoupledConstraintRegular_iff.mp hA
  obtain ⟨_, _, _, hW'_ker, hμW', _, hW'_min, hW'_max⟩ := isZeroSumGossipPrecond_iff.mp hW'
  have hLA_pos : 0 < L_A := hμA.trans_le hLA; have hr_nn : 0 ≤ r := by rw [hr]; positivity
  set μ_G := μ_f * min (1 / 2) ((μ_A + L_A) / (4 * L_A))
  set L_G := max (L_f + μ_f) (μ_f * ((μ_A + L_A) / L_A) * (L_W' / μ_W'))
  have hμG_le_LG : μ_G ≤ L_G := by
    have h1 : μ_G ≤ μ_f * (1 / 2) := mul_le_mul_of_nonneg_left (min_le_left _ _) hμf.le
    linarith [le_max_left (L_f + μ_f) (μ_f * ((μ_A + L_A) / L_A) * (L_W' / μ_W'))]
  let fstSub := WithLp.fstL 2 ℝ (PrimalSpace n d) (zeroSumSubspace n m)
  have hcd : ContDiff ℝ 1 (liftedObj f A b W' r γ) := by
    rw [show liftedObj f A b W' r γ = fun u ↦ separableObj f (fstSub u) +
      (r / 2) * ‖liftedConstraintOp A W' γ u - b‖ ^ 2 from funext (liftedObj_apply f A b W' r γ)]
    exact (hF_cd.comp fstSub.contDiff).add (contDiff_const.mul ((contDiff_norm_sq ℝ).comp
      ((liftedConstraintOp A W' γ).contDiff.sub contDiff_const)))
  have hc_x1 : (r / 2) * L_A = μ_f / 4 := by rw [hr]; field_simp [hLA_pos.ne']; ring
  have hc_y1 : μ_f * (μ_A + L_A) / (8 * L_A) = (r / 4) * (γ ^ 2 * μ_W') := by
    rw [hr, hγ]; field_simp [hLA_pos.ne', hμW'.ne']; ring
  have hc_x2 : r * L_A = μ_f / 2 := by rw [hr]; field_simp [hLA_pos.ne']
  have hc_y2 : r * (γ ^ 2 * L_W') = (μ_f * ((μ_A + L_A) / L_A) * (L_W' / μ_W')) / 2 := by
    rw [hr, hγ]; field_simp [hLA_pos.ne', hμW'.ne']
  refine isSmoothStronglyConvex_iff.mpr
    ⟨mul_pos hμf (lt_min (by norm_num) (by positivity)), hμG_le_LG, hcd, fun u₁ u₂ ↦ ?_⟩
  rw [bregmanDivergence_liftedObj (fun i ↦ (isSmoothStronglyConvex_iff.mp (hf i)).2.2.1)
    A b W' r γ u₂ u₁]
  set dx : PrimalSpace n d := u₂.ofLp.1 - u₁.ofLp.1
  set dy : zeroSumSubspace n m := u₂.ofLp.2 - u₁.ofLp.2
  change μ_G / 2 * ‖u₂ - u₁‖ ^ 2 ≤ bregmanDivergence (separableObj f) u₂.ofLp.1 u₁.ofLp.1 +
      r / 2 * ‖coupledBlockOp A dx + γ • W' (dy : DualNodeSpace n m)‖ ^ 2 ∧
    bregmanDivergence (separableObj f) u₂.ofLp.1 u₁.ofLp.1 +
      r / 2 * ‖coupledBlockOp A dx + γ • W' (dy : DualNodeSpace n m)‖ ^ 2 ≤
      L_G / 2 * ‖u₂ - u₁‖ ^ 2
  have hnorm_u : ‖u₂ - u₁‖ ^ 2 = ‖dx‖ ^ 2 + ‖dy‖ ^ 2 := WithLp.prod_norm_sq_eq_of_L2 (u₂ - u₁)
  have hA_dx : ‖coupledBlockOp A dx‖ ^ 2 ≤ L_A * ‖dx‖ ^ 2 :=
    (norm_apply_sq_le_sigmaMaxSq_mul_norm_sq (coupledBlockOp A) dx).trans
      (mul_le_mul_of_nonneg_right ((sigmaMaxSq_coupledBlockOp_eq_sup A).trans_le hA_sup)
        (sq_nonneg _))
  have hW_low : γ ^ 2 * μ_W' * ‖dy‖ ^ 2 ≤ ‖γ • W' (dy : DualNodeSpace n m)‖ ^ 2 := by
    rw [← Submodule.norm_coe dy]; refine precond_smul_norm_sq_ge hW'_min γ ?_
    rw [hW'_ker, orthogonal_consensusSubspace_eq_zeroSumSubspace]; exact dy.2
  have hW_upp : ‖γ • W' (dy : DualNodeSpace n m)‖ ^ 2 ≤ γ ^ 2 * L_W' * ‖dy‖ ^ 2 := by
    rw [← Submodule.norm_coe dy]; exact precond_smul_norm_sq_le hW'_max γ _
  obtain ⟨hFb_low, hFb_upp⟩ := hF_breg u₁.ofLp.1 u₂.ofLp.1
  change μ_f / 2 * ‖dx‖ ^ 2 ≤ bregmanDivergence (separableObj f) u₂.ofLp.1 u₁.ofLp.1 at hFb_low
  change bregmanDivergence (separableObj f) u₂.ofLp.1 u₁.ofLp.1 ≤ L_f / 2 * ‖dx‖ ^ 2 at hFb_upp
  refine ⟨?_, ?_⟩
  · have hyoung := mul_le_mul_of_nonneg_left
      (norm_add_sq_ge_neg_add_half (coupledBlockOp A dx) (γ • W' (dy : DualNodeSpace n m)))
      (div_nonneg hr_nn zero_le_two)
    have hax := (mul_le_mul_of_nonneg_left hA_dx (div_nonneg hr_nn zero_le_two)).trans_eq
      (by rw [← mul_assoc, hc_x1])
    have hwy : (μ_f * (μ_A + L_A) / (8 * L_A)) * ‖dy‖ ^ 2 ≤
        (r / 4) * ‖γ • W' (dy : DualNodeSpace n m)‖ ^ 2 := by
      rw [hc_y1, mul_assoc]; exact mul_le_mul_of_nonneg_left hW_low (by positivity)
    have hx_min := mul_le_mul_of_nonneg_right (show μ_G / 2 ≤ μ_f / 4 by
      dsimp only [μ_G]
      linarith [mul_le_mul_of_nonneg_left (min_le_left (1 / 2) ((μ_A + L_A) / (4 * L_A))) hμf.le])
      (sq_nonneg ‖dx‖)
    have hy_min := mul_le_mul_of_nonneg_right (show μ_G / 2 ≤ μ_f * (μ_A + L_A) / (8 * L_A) by
      dsimp only [μ_G]
      linarith [mul_le_mul_of_nonneg_left (min_le_right (1 / 2) ((μ_A + L_A) / (4 * L_A))) hμf.le,
        show μ_f * ((μ_A + L_A) / (4 * L_A)) / 2 = μ_f * (μ_A + L_A) / (8 * L_A) by ring])
      (sq_nonneg ‖dy‖)
    rw [hnorm_u, mul_add]; linarith
  · have hyoung := mul_le_mul_of_nonneg_left
      (norm_add_sq_le_two_mul_add (coupledBlockOp A dx) (γ • W' (dy : DualNodeSpace n m)))
      (div_nonneg hr_nn zero_le_two)
    have hax := (mul_le_mul_of_nonneg_left hA_dx hr_nn).trans_eq (by rw [← mul_assoc, hc_x2])
    have hwy := (mul_le_mul_of_nonneg_left hW_upp hr_nn).trans_eq (by rw [← mul_assoc, hc_y2])
    have hx_max := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_left (L_f + μ_f)
        (μ_f * ((μ_A + L_A) / L_A) * (L_W' / μ_W'))) zero_le_two) (sq_nonneg ‖dx‖)
    have hy_max := mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right (L_f + μ_f)
        (μ_f * ((μ_A + L_A) / L_A) * (L_W' / μ_W'))) zero_le_two) (sq_nonneg ‖dy‖)
    rw [hnorm_u, mul_add]; linarith
end GradientAndStrongConvexity

/-! ### 5. Singular-Value and Condition Bounds for the Lifted Constraint Operator `B` -/

section ConstraintSpectralBounds
variable {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
private lemma coupledBlockOp_adjoint_norm_sq_le {L_A : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ}
    (hA_sup : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin n ↦ sigmaMaxSq (A i).toEuclideanLin.toContinuousLinearMap) ≤ L_A)
    (z : DualNodeSpace n m) : ‖(coupledBlockOp A).adjoint z‖ ^ 2 ≤ L_A * ‖z‖ ^ 2 := by
  refine (norm_apply_sq_le_sigmaMaxSq_mul_norm_sq _ z).trans
    (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  rw [sigmaMaxSq_adjoint, sigmaMaxSq_coupledBlockOp_eq_sup]; exact hA_sup
/-- Squared singular-value and condition-number bounds for `liftedConstraintOp A W' γ` when
`γ^2 = (μ_A + L_A) / μ_W'`. -/
theorem liftedConstraintOp_spectral_bounds {μ_A L_A μ_W' L_W' γ : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hW' : IsZeroSumGossipPrecond μ_W' L_W' W')
    (hγ : γ ^ 2 = (μ_A + L_A) / μ_W') :
    let B := liftedConstraintOp A W' γ
    μ_A / 2 ≤ sigmaMinPosSq B ∧ sigmaMaxSq B ≤ L_A + (L_A + μ_A) * (L_W' / μ_W') ∧
      sigmaMaxSq B / sigmaMinPosSq B ≤ 2 * (L_A / μ_A + (L_W' / μ_W') * (1 + L_A / μ_A)) := by
  intro B
  obtain ⟨_, hμA, hLA, hA_sup, hS_min⟩ := isCoupledConstraintRegular_iff.mp hA
  obtain ⟨hW'_symm, _, hW'_range, hW'_ker, hμW', hLW'_ge, hW'_min, hW'_max⟩ :=
    isZeroSumGossipPrecond_iff.mp hW'
  have hLA_pos : 0 < L_A := hμA.trans_le hLA; have hLW'_pos : 0 < L_W' := hμW'.trans_le hLW'_ge
  let T := B.adjoint; set L_B := L_A + (L_A + μ_A) * (L_W' / μ_W')
  have hLB_nn : 0 ≤ L_B := by dsimp only [L_B]; positivity
  have hT_norm_sq : ∀ z : DualNodeSpace n m,
      ‖T z‖ ^ 2 = ‖(coupledBlockOp A).adjoint z‖ ^ 2 + ‖γ • W' z‖ ^ 2 := fun z ↦ by
    change ‖(liftedConstraintOp A W' γ).adjoint z‖ ^ 2 = _
    rw [liftedConstraintOp_adjoint_apply A hW'_symm hW'_range.le γ z, WithLp.prod_norm_sq_eq_of_L2]
    rfl
  have hmax : sigmaMaxSq B ≤ L_B := by
    rw [← sigmaMaxSq_adjoint B, sigmaMaxSq_def]; change ‖T‖ ^ 2 ≤ L_B
    have hbound : ∀ z : DualNodeSpace n m, ‖T z‖ ≤ Real.sqrt L_B * ‖z‖ := fun z ↦ by
      have hAz := coupledBlockOp_adjoint_norm_sq_le hA_sup z
      have hWz := precond_smul_norm_sq_le hW'_max γ z
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      calc ‖T z‖ ^ 2 ≤ (L_A + γ ^ 2 * L_W') * ‖z‖ ^ 2 := by rw [hT_norm_sq z]; linarith
        _ = (Real.sqrt L_B * ‖z‖) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hLB_nn]; congr 1
          dsimp only [L_B]; rw [hγ]; field_simp [hμW'.ne']; ring
    simpa [Real.sq_sqrt hLB_nn] using
      pow_le_pow_left₀ (norm_nonneg T) (T.opNorm_le_bound (Real.sqrt_nonneg _) hbound) 2
  have hT_ne : T ≠ 0 := fun hT0 ↦ hA.avgGramMatrix_ne_zero <|
    Matrix.toEuclideanLin.injective <| LinearMap.ext fun v₀ ↦ by
      rw [map_zero, LinearMap.zero_apply, ← LinearMap.mem_ker, mem_ker_avgGramMatrix_iff]; intro i
      let z₀ : DualNodeSpace n m := WithLp.toLp 2 fun _ : Fin n ↦ v₀
      have hfst : ((liftedConstraintOp A W' γ).adjoint z₀).fst = 0 := by
        rw [show (liftedConstraintOp A W' γ).adjoint z₀ = 0 from DFunLike.congr_fun hT0 z₀]; rfl
      rw [liftedConstraintOp_adjoint_fst] at hfst
      simpa [z₀] using congr_fun (congr_arg (WithLp.ofLp (p := 2)) hfst) i
  have hmin : μ_A / 2 ≤ sigmaMinPosSq B := by
    rw [← sigmaMinPosSq_adjoint B, sigmaMinPosSq_def]
    obtain ⟨z, hz_orth, hz_norm, hz_eq⟩ :=
      T.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hT_ne
    change μ_A / 2 ≤ T.smallestNonzeroSingularValue ^ 2; rw [← hz_eq]
    let v : DualNodeSpace n m := (consensusSubspace n m).starProjection z; let u := z - v
    have hv_mem : v ∈ consensusSubspace n m := Submodule.starProjection_apply_mem _ z
    have hu_orth_cons : u ∈ (consensusSubspace n m)ᗮ :=
      Submodule.sub_starProjection_mem_orthogonal z
    have huv_eq : u + v = z := sub_add_cancel z v
    have huv_orth : ⟪u, v⟫_ℝ = 0 :=
      real_inner_comm v u ▸ (Submodule.mem_orthogonal _ _).mp hu_orth_cons v hv_mem
    have hz1 : ‖u‖ ^ 2 + ‖v‖ ^ 2 = 1 := by
      have hp : ‖z‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
        rw [← huv_eq, norm_add_sq_real u v, huv_orth]; ring
      simpa [hz_norm] using hp.symm
    let v₀ : EuclideanSpace ℝ (Fin m) := v 0
    have hv_const : ∀ i : Fin n, v i = v₀ := fun i ↦ mem_consensusSubspace_iff.mp hv_mem i 0
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hv_norm_sq : ‖v‖ ^ 2 = (n : ℝ) * ‖v₀‖ ^ 2 := by rw [PiLp.norm_sq_eq_of_L2]; simp [hv_const]
    set S_op := (avgGramMatrix A).toEuclideanLin.toContinuousLinearMap
    have hv₀_orth : v₀ ∈ (LinearMap.ker S_op.toLinearMap)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro w₀ hw₀
      have hw₀_A := (mem_ker_avgGramMatrix_iff A w₀).mp hw₀
      let w : DualNodeSpace n m := WithLp.toLp 2 fun _ : Fin n ↦ w₀
      have hw_cons : w ∈ consensusSubspace n m := mem_consensusSubspace_iff.mpr fun _ _ ↦ rfl
      have hw_W : W' w = 0 := LinearMap.mem_ker.mp (hW'_ker.symm ▸ hw_cons)
      have hw_A : (coupledBlockOp A).adjoint w = 0 := WithLp.ofLp_injective 2 <| funext fun i ↦ by
        change ((coupledBlockOp A).adjoint w) i = 0
        rw [coupledBlockOp_adjoint_apply, show w i = w₀ from rfl, hw₀_A i]
      have hw_ker : w ∈ LinearMap.ker T.toLinearMap := by
        rw [LinearMap.mem_ker]; change (liftedConstraintOp A W' γ).adjoint w = 0
        rw [liftedConstraintOp_adjoint_apply A hW'_symm hW'_range.le γ w]
        exact WithLp.ofLp_injective 2 <| Prod.ext (by simp [hw_A]) (Subtype.ext (by simp [hw_W]))
      have hzw := real_inner_comm w z ▸ (Submodule.mem_orthogonal _ _).mp hz_orth w hw_ker
      have huw := real_inner_comm w u ▸ (Submodule.mem_orthogonal _ _).mp hu_orth_cons w hw_cons
      rw [← huv_eq, inner_add_left, huw, zero_add,
        show ⟪v, w⟫_ℝ = (n : ℝ) * ⟪v₀, w₀⟫_ℝ by rw [PiLp.inner_apply]; simp [hv_const, w]] at hzw
      exact real_inner_comm v₀ w₀ ▸ (mul_eq_zero.mp hzw).resolve_left hn_pos.ne'
    have hS_pos := Matrix.isPositive_toEuclideanLin_iff.mpr (posSemidef_avgGramMatrix A)
    have hS_ray := lambdaMinPos_mul_norm_sq_le_inner hS_pos.1
      (fun y ↦ by simpa [S_op, real_inner_comm] using hS_pos.2 y) hv₀_orth
    have hAv_low : μ_A * ‖v‖ ^ 2 ≤ ‖(coupledBlockOp A).adjoint v‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2 _ ((coupledBlockOp A).adjoint v), hv_norm_sq,
        show ∑ i : Fin n, ‖((coupledBlockOp A).adjoint v) i‖ ^ 2 =
          (n : ℝ) * ⟪v₀, (avgGramMatrix A).toEuclideanLin v₀⟫_ℝ by
            rw [mul_inner_avgGramMatrix_eq_sum_norm_sq]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [coupledBlockOp_adjoint_apply, hv_const i]]
      calc μ_A * ((n : ℝ) * ‖v₀‖ ^ 2) = (n : ℝ) * (μ_A * ‖v₀‖ ^ 2) := by ring
        _ ≤ (n : ℝ) * (lambdaMinPos S_op * ‖v₀‖ ^ 2) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hS_min (sq_nonneg _)) hn_pos.le
        _ ≤ (n : ℝ) * ⟪v₀, (avgGramMatrix A).toEuclideanLin v₀⟫_ℝ :=
            mul_le_mul_of_nonneg_left hS_ray hn_pos.le
    have hAu_upp := coupledBlockOp_adjoint_norm_sq_le hA_sup u
    have hWv : W' v = 0 := LinearMap.mem_ker.mp (hW'_ker.symm ▸ hv_mem)
    have hWu_low : (μ_A + L_A) * ‖u‖ ^ 2 ≤ ‖γ • W' u‖ ^ 2 := by
      rw [show μ_A + L_A = γ ^ 2 * μ_W' by rw [hγ]; field_simp [hμW'.ne']]
      exact precond_smul_norm_sq_ge hW'_min γ (hW'_ker.symm ▸ hu_orth_cons)
    have hyoung := norm_add_sq_ge_neg_add_half
      ((coupledBlockOp A).adjoint u) ((coupledBlockOp A).adjoint v)
    rw [← map_add, huv_eq] at hyoung
    rw [hT_norm_sq z, show W' z = W' u by rw [← huv_eq, map_add, hWv, add_zero],
      ← mul_one (μ_A / 2), ← hz1, mul_add]
    linarith [mul_nonneg hμA.le (sq_nonneg ‖u‖)]
  refine ⟨hmin, hmax, (div_le_div₀ hLB_nn hmax (half_pos hμA) hmin).trans_eq ?_⟩
  dsimp only [L_B]; field_simp [hμA.ne']; ring
/-- Ambient corollary of `liftedConstraintOp_spectral_bounds` for `ambientConstraintOp A W' γ`. -/
theorem ambientConstraintOp_spectral_bounds {μ_A L_A μ_W' L_W' γ : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W' : DualNodeSpace n m →L[ℝ] DualNodeSpace n m} (hW' : IsZeroSumGossipPrecond μ_W' L_W' W')
    (hγ : γ ^ 2 = (μ_A + L_A) / μ_W') :
    let B_amb := ambientConstraintOp A W' γ
    μ_A / 2 ≤ sigmaMinPosSq B_amb ∧ sigmaMaxSq B_amb ≤ L_A + (L_A + μ_A) * (L_W' / μ_W') ∧
      sigmaMaxSq B_amb / sigmaMinPosSq B_amb ≤
        2 * (L_A / μ_A + (L_W' / μ_W') * (1 + L_A / μ_A)) := by
  obtain ⟨hSymm, _, hRange, _⟩ := isZeroSumGossipPrecond_iff.mp hW'; dsimp only
  rw [← sigmaMinPosSq_liftedConstraintOp_eq A hSymm hRange.le γ,
    ← sigmaMaxSq_liftedConstraintOp_eq A hSymm hRange.le γ]
  exact liftedConstraintOp_spectral_bounds hA hW' hγ
end ConstraintSpectralBounds

/-! ### 6. Chebyshev-Preconditioned Reformulation and Appendix B.3 Bounds -/

/-- Coupled-constraint gossip scaling `γ = √((μ_A + L_A) / (11 / 15)^2)` under Chebyshev gossip. -/
noncomputable def chebyshevCoupledScale (μ_A L_A : ℝ) : ℝ :=
  Real.sqrt ((μ_A + L_A) / ((11 / 15 : ℝ) ^ 2))
theorem chebyshevCoupledScale_def (μ_A L_A : ℝ) :
    chebyshevCoupledScale μ_A L_A = Real.sqrt ((μ_A + L_A) / ((11 / 15 : ℝ) ^ 2)) := rfl
/-- Lower squared singular-value parameter `μ_B = μ_A / 2` under Chebyshev gossip. -/
noncomputable def chebyshevMuB (μ_A : ℝ) : ℝ := μ_A / 2
theorem chebyshevMuB_def (μ_A : ℝ) : chebyshevMuB μ_A = μ_A / 2 := rfl
/-- Upper squared singular-value parameter `L_B = L_A + (L_A + μ_A) ((19 / 15)^2 / (11 / 15)^2)`. -/
noncomputable def chebyshevLB (μ_A L_A : ℝ) : ℝ :=
  L_A + (L_A + μ_A) * (((19 / 15 : ℝ) ^ 2) / ((11 / 15 : ℝ) ^ 2))
theorem chebyshevLB_def (μ_A L_A : ℝ) :
    chebyshevLB μ_A L_A =
      L_A + (L_A + μ_A) * (((19 / 15 : ℝ) ^ 2) / ((11 / 15 : ℝ) ^ 2)) := rfl
/-- Chebyshev-preconditioned lifted constraint operator `K = √(P_{μ_B, L_B}(B† B))`. -/
noncomputable def chebyshevPrecondOp {n m : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ_A L_A μ_W L_W : ℝ) : LiftedSubspace n m d →L[ℝ] LiftedSubspace n m d :=
  let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
  posSemidefSqrt
    (clmPolyApply (chebyshevFilterPoly (chebyshevMuB μ_A) (chebyshevLB μ_A L_A)) (B.adjoint.comp B))
theorem chebyshevPrecondOp_def {n m : ℕ} {d : Fin n → ℕ}
    (A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ) (W : Matrix (Fin n) (Fin n) ℝ)
    (μ_A L_A μ_W L_W : ℝ) :
    chebyshevPrecondOp A W μ_A L_A μ_W L_W =
      let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
      posSemidefSqrt (clmPolyApply (chebyshevFilterPoly (chebyshevMuB μ_A) (chebyshevLB μ_A L_A))
        (B.adjoint.comp B)) := rfl

section ChebyshevPrecondTheorems
variable {n m : ℕ} [NeZero n] {d : Fin n → ℕ}
private lemma chebyshevCoupledScale_sq {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hLA : μ_A ≤ L_A) :
    chebyshevCoupledScale μ_A L_A ^ 2 = (μ_A + L_A) / ((11 / 15 : ℝ) ^ 2) := by
  rw [chebyshevCoupledScale_def, Real.sq_sqrt]; exact div_nonneg (by linarith) (by norm_num)
private lemma chebyshevCoupledScale_ne_zero {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hLA : μ_A ≤ L_A) :
    chebyshevCoupledScale μ_A L_A ≠ 0 := by
  rw [chebyshevCoupledScale_def]
  exact (Real.sqrt_pos.mpr (div_pos (by linarith) (by norm_num))).ne'
private lemma chebyshev_B_sv_bounds {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) :
    let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
    0 < chebyshevMuB μ_A ∧ chebyshevMuB μ_A ≤ chebyshevLB μ_A L_A ∧
      chebyshevMuB μ_A ≤ B.smallestNonzeroSingularValue ^ 2 ∧ ‖B‖ ^ 2 ≤ chebyshevLB μ_A L_A := by
  intro B; have : NeZero m := ⟨hA.m_pos.ne'⟩
  obtain ⟨_, hμA, hLA, _⟩ := isCoupledConstraintRegular_iff.mp hA
  obtain ⟨hB_min, hB_max, _⟩ := liftedConstraintOp_spectral_bounds hA
    (isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW) (chebyshevCoupledScale_sq hμA hLA)
  rw [← chebyshevMuB_def, sigmaMinPosSq_def] at hB_min
  rw [← chebyshevLB_def, sigmaMaxSq_def] at hB_max
  exact ⟨by rw [chebyshevMuB_def]; positivity, by rw [chebyshevMuB_def, chebyshevLB_def]; nlinarith,
    hB_min, hB_max⟩
/-- Degree bound `deg P_{μ_B, L_B} ≤ ⌈√(L_B / μ_B)⌉₊` when `0 < μ_A ≤ L_A`. -/
theorem natDegree_chebyshevConstraintPoly_le {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hLA : μ_A ≤ L_A) :
    (chebyshevFilterPoly (chebyshevMuB μ_A) (chebyshevLB μ_A L_A)).natDegree ≤
      ⌈Real.sqrt (chebyshevLB μ_A L_A / chebyshevMuB μ_A)⌉₊ := by
  refine natDegree_chebyshevFilterPoly_le (by rw [chebyshevMuB_def]; positivity) ?_
  rw [chebyshevMuB_def, chebyshevLB_def]; nlinarith
/-- Spectral compression and kernel preservation for `chebyshevPrecondOp`. -/
theorem chebyshevPrecondOp_spectral_bounds {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) :
    let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    K.toLinearMap.IsSymmetric ∧ (∀ u : LiftedSubspace n m d, 0 ≤ ⟪u, K u⟫_ℝ) ∧
      LinearMap.ker K.toLinearMap = LinearMap.ker B.toLinearMap ∧
      (11 / 15 : ℝ) ≤ sigmaMinPosSq K ∧ sigmaMaxSq K ≤ (19 / 15 : ℝ) ∧
      sigmaMaxSq K / sigmaMinPosSq K ≤ (19 / 11 : ℝ) := by
  intro B K; obtain ⟨hμB_pos, _, hB_min, hB_max⟩ := chebyshev_B_sv_bounds hA hW
  obtain ⟨hSymm, hPSD, hKer, _, hK_max, hK_min⟩ :=
    posSemidefSqrt_chebyshevFilterPoly_gram_bounds (M := B) hμB_pos hB_min hB_max
  rw [← sigmaMaxSq_def] at hK_max; rw [← sigmaMinPosSq_def] at hK_min
  exact ⟨hSymm, hPSD, hKer, hK_min, hK_max,
    (div_le_div₀ (by norm_num) hK_max (by norm_num) hK_min).trans_eq (by norm_num)⟩
/-- Constraint equivalence `K u = K u₀ ↔ B u = b` and range membership `K u₀ ∈ range K`. -/
theorem chebyshevPrecondOp_apply_eq_iff {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b) (u : LiftedSubspace n m d) :
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    K u₀ ∈ LinearMap.range K.toLinearMap ∧ (K u = K u₀ ↔ liftedConstraintOp A
      (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A) u = b) := by
  intro K
  set B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
  obtain ⟨_, _, hKer, _⟩ := chebyshevPrecondOp_spectral_bounds hA hW
  refine ⟨LinearMap.mem_range_self _ u₀, ?_⟩
  rw [← sub_eq_zero (a := K u), ← map_sub, ← hu₀, ← sub_eq_zero (a := B u), ← map_sub]
  exact SetLike.ext_iff.mp hKer (u - u₀)
/-- Normal-residual polynomial identity `K† (K u - K u₀) = P_{μ_B, L_B}(B† B)(u - u₀)` and its
two-term Chebyshev-iteration evaluation `u - chebyshevIter u B b μ_B L_B`. -/
theorem chebyshevPrecondOp_adjoint_apply_sub {G : SimpleGraph (Fin n)} {μ_A L_A μ_W L_W : ℝ}
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b) (u : LiftedSubspace n m d) :
    let B := liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W) (chebyshevCoupledScale μ_A L_A)
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    K.adjoint (K u - K u₀) =
      clmPolyApply (chebyshevFilterPoly (chebyshevMuB μ_A) (chebyshevLB μ_A L_A))
        (B.adjoint.comp B) (u - u₀) ∧
    K.adjoint (K u - K u₀) = u - chebyshevIter u B b (chebyshevMuB μ_A) (chebyshevLB μ_A L_A) := by
  intro B K; obtain ⟨hμB_pos, hμB_le_LB, hB_min, hB_max⟩ := chebyshev_B_sv_bounds hA hW
  obtain ⟨hT_symm, hT_psd, _⟩ := chebyshevFilterPoly_gram_bounds hμB_pos hB_min hB_max
  obtain ⟨hK_symm, _⟩ := chebyshevPrecondOp_spectral_bounds hA hW
  have h1 : K.adjoint (K u - K u₀) = clmPolyApply (chebyshevFilterPoly (chebyshevMuB μ_A)
      (chebyshevLB μ_A L_A)) (B.adjoint.comp B) (u - u₀) := by
    rw [adjoint_eq_self_of_isSymmetric hK_symm, ← map_sub K u u₀, ← ContinuousLinearMap.comp_apply]
    exact DFunLike.congr_fun (posSemidefSqrt_comp_self hT_symm hT_psd) (u - u₀)
  exact ⟨h1, h1.trans (clmPolyApply_chebyshevFilterPoly_eq_sub_chebyshevIter hμB_pos hμB_le_LB hu₀)⟩
/-- Explicit upper bound `L_B / μ_B ≤ 8 (L_A / μ_A) + 6` for `0 < μ_A ≤ L_A`. -/
theorem chebyshevLB_div_chebyshevMuB_le {μ_A L_A : ℝ} (hμA : 0 < μ_A) (hLA : μ_A ≤ L_A) :
    chebyshevLB μ_A L_A / chebyshevMuB μ_A ≤ 8 * (L_A / μ_A) + 6 := by
  rw [chebyshevLB_def, chebyshevMuB_def]
  have hquot : 0 < L_A / μ_A := div_pos (hμA.trans_le hLA) hμA
  rw [show (L_A + (L_A + μ_A) * (((19 / 15 : ℝ) ^ 2) / ((11 / 15 : ℝ) ^ 2))) / (μ_A / 2) =
    (964 / 121 : ℝ) * (L_A / μ_A) + (722 / 121 : ℝ) by field_simp [hμA.ne']; ring]; linarith
/-- Explicit lower bound `μ_f / 4 ≤ μ_G` when `0 ≤ μ_f` and `0 < μ_A ≤ L_A`. -/
theorem quarter_mul_le_chebyshev_muG {μ_f μ_A L_A : ℝ} (hμf : 0 ≤ μ_f) (hμA : 0 < μ_A)
    (hLA : μ_A ≤ L_A) : μ_f / 4 ≤ μ_f * min (1 / 2) ((μ_A + L_A) / (4 * L_A)) := by
  have hLA_pos : 0 < L_A := hμA.trans_le hLA
  linarith [mul_le_mul_of_nonneg_left (le_min (by norm_num)
    ((le_div_iff₀ (by positivity)).mpr (by linarith)) :
      (1 / 4 : ℝ) ≤ min (1 / 2) ((μ_A + L_A) / (4 * L_A))) hμf]
/-- Explicit upper bound `L_G ≤ max (L_f + μ_f) (6 μ_f)` when `0 ≤ μ_f` and `0 < μ_A ≤ L_A`. -/
theorem chebyshev_LG_le_max {μ_f L_f μ_A L_A : ℝ} (hμf : 0 ≤ μ_f) (hμA : 0 < μ_A)
    (hLA : μ_A ≤ L_A) :
    max (L_f + μ_f)
        (μ_f * ((μ_A + L_A) / L_A) * (((19 / 15 : ℝ) ^ 2) / ((11 / 15 : ℝ) ^ 2))) ≤
      max (L_f + μ_f) (6 * μ_f) := by
  have hLA_pos : 0 < L_A := hμA.trans_le hLA; refine max_le_max le_rfl ?_
  have h1 : (μ_A + L_A) / L_A ≤ 2 := (div_le_iff₀ hLA_pos).mpr (by linarith)
  have hprod : ((μ_A + L_A) / L_A) * (((19 / 15 : ℝ) ^ 2) / ((11 / 15 : ℝ) ^ 2)) ≤ 6 := by
    nlinarith [show ((19 / 15 : ℝ) ^ 2) / ((11 / 15 : ℝ) ^ 2) ≤ 3 by norm_num,
      show 0 ≤ (μ_A + L_A) / L_A by positivity]
  nlinarith
/-- Condition-number identity `max (L_f + μ_f) (6 μ_f) / (μ_f / 4) = 4 max (1 + L_f / μ_f) 6`. -/
theorem chebyshev_LG_div_muG_eq {μ_f L_f : ℝ} (hμf : 0 < μ_f) :
    max (L_f + μ_f) (6 * μ_f) / (μ_f / 4) = 4 * max (1 + L_f / μ_f) 6 := by
  rw [show max (L_f + μ_f) (6 * μ_f) = μ_f * max (1 + L_f / μ_f) 6 by
    rw [mul_max_of_nonneg _ _ hμf.le, show μ_f * (1 + L_f / μ_f) = L_f + μ_f by
      field_simp [hμf.ne']; ring, mul_comm μ_f 6]]; field_simp [hμf.ne']
/-- Under Chebyshev gossip preconditioning, `liftedObj` with `r = μ_f / (2 L_A)` and
`γ = chebyshevCoupledScale μ_A L_A` satisfies
`IsSmoothStronglyConvex (μ_f / 4) (max (L_f + μ_f) (6 * μ_f))`. -/
theorem isSmoothStronglyConvex_liftedObj_chebyshev {G : SimpleGraph (Fin n)}
    {μ_f L_f μ_A L_A μ_W L_W : ℝ} {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) :
    IsSmoothStronglyConvex (μ_f / 4) (max (L_f + μ_f) (6 * μ_f))
      (liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
        (chebyshevCoupledScale μ_A L_A)) := by
  have : NeZero m := ⟨hA.m_pos.ne'⟩; have hμf : 0 < μ_f := (isSmoothStronglyConvex_iff.mp (hf 0)).1
  obtain ⟨_, hμA, hLA, _⟩ := isCoupledConstraintRegular_iff.mp hA
  exact (isSmoothStronglyConvex_liftedObj hf hA
    (isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW) rfl
    (chebyshevCoupledScale_sq hμA hLA)).mono (by positivity)
      (quarter_mul_le_chebyshev_muG hμf.le hμA hLA) (chebyshev_LG_le_max hμf.le hμA hLA)
/-- Exact primal-component equivalence between `apapcPrimalSol (liftedObj ...) K (K u₀)` and
`coupledPrimalSol f A b` for any feasible `u₀` satisfying `B u₀ = b`. -/
theorem apapcPrimalSol_chebyshevPrecondOp_fst_eq_coupledPrimalSol
    {G : SimpleGraph (Fin n)} {μ_f L_f μ_A L_A μ_W L_W : ℝ}
    {f : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → ℝ}
    (hf : ∀ i : Fin n, IsSmoothStronglyConvex μ_f L_f (f i))
    {A : ∀ i : Fin n, Matrix (Fin m) (Fin (d i)) ℝ} {b : DualNodeSpace n m}
    (hA : IsCoupledConstraintRegular μ_A L_A A b)
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsGossipMatrix G μ_W L_W W) {u₀ : LiftedSubspace n m d}
    (hu₀ : liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
      (chebyshevCoupledScale μ_A L_A) u₀ = b) :
    let G_obj := liftedObj f A b (chebyshevGossipOp m μ_W L_W W) (μ_f / (2 * L_A))
      (chebyshevCoupledScale μ_A L_A)
    let K := chebyshevPrecondOp A W μ_A L_A μ_W L_W
    (apapcPrimalSol G_obj K (K u₀)).ofLp.1 = coupledPrimalSol f A b := by
  intro G_obj K; have : NeZero m := ⟨hA.m_pos.ne'⟩
  obtain ⟨_, hμA, hLA, _⟩ := isCoupledConstraintRegular_iff.mp hA
  obtain ⟨hμG, _, hG_cd, hG_breg⟩ :=
    isSmoothStronglyConvex_iff.mp (isSmoothStronglyConvex_liftedObj_chebyshev hf hA hW)
  obtain ⟨hb'_mem, _⟩ := chebyshevPrecondOp_apply_eq_iff hA hW hu₀ u₀
  obtain ⟨huStar_K, huStar_minK⟩ := apapcPrimalSol_spec hμG
    (hG_cd.differentiable one_ne_zero) (fun u₁ u₂ ↦ (hG_breg u₁ u₂).1) hb'_mem
  set uStar := apapcPrimalSol G_obj K (K u₀)
  have hset_eq : {u : LiftedSubspace n m d | K u = K u₀} =
      {u | liftedConstraintOp A (chebyshevGossipOp m μ_W L_W W)
        (chebyshevCoupledScale μ_A L_A) u = b} :=
    Set.ext fun u ↦ (chebyshevPrecondOp_apply_eq_iff hA hW hu₀ u).2
  have huStar_B := (chebyshevPrecondOp_apply_eq_iff hA hW hu₀ uStar).2.mp huStar_K
  rw [hset_eq] at huStar_minK
  have hW' := isZeroSumGossipPrecond_chebyshevGossipOp (m := m) hW
  have hγ_ne := chebyshevCoupledScale_ne_zero hμA hLA
  obtain ⟨_, hxStar_min⟩ :=
    (liftedConstraintOp_isMinOn_liftedObj_iff hW' hγ_ne f A b (μ_f / (2 * L_A)) uStar).mp
      ⟨huStar_B, huStar_minK⟩
  exact eq_coupledPrimalSol_of_isMinOn hf
    ((exists_dual_coupledBlockOp_add_eq_iff hW' hγ_ne A b uStar.ofLp.1).mp
      ⟨(uStar.ofLp.2 : _), huStar_B⟩) hxStar_min
end ChebyshevPrecondTheorems

/-! ### 7. Concrete Multi-Agent Non-Vacuity Witness -/

section Witness
/-- Concrete two-node (`n = 2`, `m = 1`, `d_i = 1`) coupled-constraint witness on `⊤` inhabiting
`IsSmoothStronglyConvex` (`0 < μ_f < L_f`), `IsCoupledConstraintRegular` (`b ≠ 0`),
`IsGossipMatrix`, `IsZeroSumGossipPrecond`, and a nonzero `chebyshevPrecondOp`. -/
theorem exists_reformulation_two_node_witness :
    ∃ (f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ)
      (A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ) (b : DualNodeSpace 2 1)
      (W : Matrix (Fin 2) (Fin 2) ℝ),
      b ≠ 0 ∧ (∀ i : Fin 2, IsSmoothStronglyConvex 1 2 (f i)) ∧
      IsCoupledConstraintRegular 1 1 A b ∧ IsGossipMatrix (⊤ : SimpleGraph (Fin 2)) 1 1 W ∧
      IsZeroSumGossipPrecond ((11 / 15 : ℝ) ^ 2) ((19 / 15 : ℝ) ^ 2)
        (chebyshevGossipOp 1 1 1 W) ∧ chebyshevPrecondOp A W 1 1 1 1 ≠ 0 := by
  let f : ∀ _ : Fin 2, EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun _ ↦ regLinRegLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 1
  let A : ∀ _ : Fin 2, Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
  let b : DualNodeSpace 2 1 := WithLp.toLp 2 fun _ : Fin 2 ↦ EuclideanSpace.single 0 1
  let W : Matrix (Fin 2) (Fin 2) ℝ := Matrix.consensusProjMatrix (Fin 2)
  have hb_ne : b ≠ 0 := fun hb0 ↦ by
    have h0 := congr_fun (congr_arg (WithLp.ofLp (p := 2))
      (congr_fun (congr_arg (WithLp.ofLp (p := 2)) hb0) 0)) 0; simp [b] at h0
  set I_op := (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin.toContinuousLinearMap
  have hIv : ∀ v : EuclideanSpace ℝ (Fin 1), I_op v = v := fun v ↦ by
    ext k; fin_cases k; simp [I_op, Matrix.toEuclideanLin]
  have hId_norm : ‖I_op‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by rw [hIv v, one_mul]
  have hId_max : sigmaMaxSq I_op ≤ 1 := by
    rw [sigmaMaxSq_def]; simpa using pow_le_pow_left₀ (norm_nonneg _) hId_norm 2
  have hf_sc : ∀ i : Fin 2, IsSmoothStronglyConvex 1 2 (f i) := fun _ ↦
    (isSmoothStronglyConvex_regLinRegLoss (1 : Matrix (Fin 1) (Fin 1) ℝ) 0 zero_lt_one).mono
      zero_lt_one le_rfl (by linarith [hId_max])
  have hS_eq : avgGramMatrix A = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [avgGramMatrix_def, Fin.sum_univ_two]; ext r c; fin_cases r; fin_cases c; simp [A]; norm_num
  have hI_ne : I_op ≠ 0 := fun h0 ↦ by
    have h1 := congr_arg norm (show I_op (EuclideanSpace.single 0 1) = 0 from
      DFunLike.congr_fun h0 _)
    rw [hIv, PiLp.norm_single] at h1; norm_num at h1
  have hS_min : (1 : ℝ) ≤ lambdaMinPos (avgGramMatrix A).toEuclideanLin.toContinuousLinearMap := by
    rw [hS_eq, lambdaMinPos_def]
    obtain ⟨v, _, hv_norm, hv_eq⟩ :=
      I_op.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hI_ne
    rw [← hv_eq, hIv v, hv_norm]
  have hA_reg : IsCoupledConstraintRegular 1 1 A b :=
    isCoupledConstraintRegular_iff.mpr ⟨⟨b, by simp [A]⟩, zero_lt_one, le_rfl,
      Finset.sup'_le _ _ fun _ _ ↦ hId_max, hS_min⟩
  set P := W.toEuclideanLin.toContinuousLinearMap
  have hP_idem : ∀ v : EuclideanSpace ℝ (Fin 2), P (P v) = P v := fun v ↦
    WithLp.ofLp_injective 2 <| by
      change W *ᵥ (W *ᵥ v.ofLp) = W *ᵥ v.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.consensusProjMatrix_mul_self]
  have hP_symm : P.toLinearMap.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr Matrix.isHermitian_consensusProjMatrix
  have hP_norm : ‖P‖ ≤ 1 := P.opNorm_le_bound zero_le_one fun v ↦ by
    rcases eq_or_ne (P v) 0 with h0 | hne; · simp [h0]
    refine le_of_mul_le_mul_left ?_ (norm_pos_iff.mpr hne)
    calc ‖P v‖ * ‖P v‖ = ‖P v‖ ^ 2 := (sq ‖P v‖).symm
      _ = ⟪P v, P v⟫_ℝ := (real_inner_self_eq_norm_sq (P v)).symm
      _ = ⟪P (P v), v⟫_ℝ := (hP_symm (P v) v).symm
      _ ≤ ‖P v‖ * (1 * ‖v‖) := by rw [hP_idem v, one_mul]; exact real_inner_le_norm (P v) v
  have hP_ne : P ≠ 0 := fun h0 ↦ Matrix.consensusProjMatrix_ne_zero (Fin 2) <|
    Matrix.toEuclideanLin.injective <| by
      rw [map_zero]; exact LinearMap.toContinuousLinearMap.injective h0
  obtain ⟨u, hu_orth, hu_norm, hu_eq⟩ :=
    P.exists_norm_eq_one_mem_ker_orthogonal_norm_apply_eq hP_ne
  have hPu : P u = u := by
    have hker : u - P u ∈ LinearMap.ker P.toLinearMap := by
      rw [LinearMap.mem_ker]; change P (u - P u) = 0; rw [map_sub, hP_idem u, sub_self]
    have horth : u - P u ∈ (LinearMap.ker P.toLinearMap)ᗮ := Submodule.sub_mem _ hu_orth <|
      (Submodule.mem_orthogonal _ _).mpr fun w hw ↦
        (hP_symm w u).symm.trans (by rw [show P.toLinearMap w = 0 from hw, inner_zero_left])
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp
      ((Submodule.mem_orthogonal _ _).mp horth _ hker))).symm
  have hW_gossip : IsGossipMatrix (⊤ : SimpleGraph (Fin 2)) 1 1 W := by
    refine isGossipMatrix_iff.mpr ⟨Matrix.posSemidef_consensusProjMatrix, ?_, ?_,
      zero_lt_one, le_rfl, ?_, ?_⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [W, Matrix.consensusProjMatrix_apply] <;>
        norm_num
    · intro y; rw [Matrix.consensusProjMatrix_mulVec_eq_zero_iff]
      exact ⟨fun ⟨c, hc⟩ i j ↦ by simp [hc], fun h ↦ ⟨y 0, funext fun i ↦ h i 0⟩⟩
    · rw [lambdaMinPos_def, ← hu_eq, hPu, hu_norm, one_pow]
    · rw [lambdaMax_def]; simpa using pow_le_pow_left₀ (norm_nonneg P) hP_norm 2
  obtain ⟨_, _, _, hK_min, _⟩ := chebyshevPrecondOp_spectral_bounds hA_reg hW_gossip
  exact ⟨f, A, b, W, hb_ne, hf_sc, hA_reg, hW_gossip,
    isZeroSumGossipPrecond_chebyshevGossipOp (m := 1) hW_gossip,
    (sigmaMinPosSq_pos_iff _).mp (by linarith)⟩
end Witness

end Papers.arxiv_2407_02020


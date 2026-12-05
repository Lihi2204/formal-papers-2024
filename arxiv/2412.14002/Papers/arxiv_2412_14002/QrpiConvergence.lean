module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Panagiotis D. Grontas, Anastasios Tsiamis,
   John Lygeros, "Operator Splitting for Convex Constrained Markov Decision Processes",
   arXiv:2412.14002, https://arxiv.org/abs/2412.14002. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14002.Algorithm
public import PaperLib.Optimization.FirstOrder.PolyhedralQuadraticPGD

/-!
# Convergence of Quadratically Regularized Policy Iteration (QRPI)

Formalization of Section IV.A (Equation (15) and Proposition 1)
and Appendix B.1 of Grontas, Tsiamis, and Lygeros, *Operator Splitting for Convex Constrained
Markov Decision Processes* (`arXiv:2412.14002`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Block coordinate ascent (Equation (15))**: `qrpi_block_coordinate_ascent` establishes that
   the QRPI iterates `(V_{ℓ+1}, φ_{ℓ+1}, d_{ℓ+1})` perform exact cyclic block coordinate
   maximization on the dual function `regMdpDualKappa` over `(V, φ)` with `φ ≥ 0`, together with
   Lagrangian primal recovery and complementary slackness.
2. **Polyhedral quadratic projected gradient reformulation**: `qrpiPhiIter` coincides with
   unit-stepsize projected gradient descent (`Optimization.polyhedralQuadProjGradIter`) for the
   symmetric positive semidefinite orthogonal projection operator `qrpiProjQ` and linear term
   `qrpiLinR` over `nonnegOrthant S A`, with `1 * ‖qrpiProjQ M‖ < 2`.
3. **Existence of regularized MDP primal-dual solutions**: `exists_regMdp_primal_dual_solution`
   extracts KKT multipliers `(VStar, φStar)` at `TauCeti.proximalMap (cmdpPrimalF M) σ w` via
   `TauCeti.mem_active_cone_of_forall_inner_le_zero`, and `fixedPoint_of_mem_qrpiOptSet` recovers
   a primal-dual solution from any minimizer in `Optimization.polyhedralQuadOptSet`.
4. **R-linear convergence (Proposition 1)**: `prop_qrpi_convergence` proves global R-linear
   convergence of `(V_{ℓ+1}, φ_{ℓ+1}, d_{ℓ+1})` to `(VStar, φStar, prox_{σ f}(w))`, plus a
   concrete `TabularMDP (Fin 2) Unit` non-vacuity witness `qrpiConvergence_witness`.
-/

public section

noncomputable section

open scoped BigOperators NNReal InnerProductSpace Topology
open Filter Set

namespace Papers.arxiv_2412_14002

section BlockCoordinateAscent

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- **Equation (15)**: at every iteration `ℓ`, QRPI
performs exact cyclic block coordinate ascent on the regularized dual objective
`regMdpDualKappa`, maximizing over `V ∈ ℝ^S` and `φ ∈ ℝ_{\ge 0}^{SA}`, and recovers the primal
Lagrangian minimizer `d_{ℓ+1}` satisfying complementary slackness `⟪φ_{ℓ+1}, d_{ℓ+1}⟫ = 0`. -/
theorem qrpi_block_coordinate_ascent [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w φ₀ : StateActionSpace S A) (ℓ : ℕ) :
    let (Vℓ1, φℓ1, dℓ1) := qrpiIter M σ w φ₀ ℓ
    IsMaxOn (fun V ↦ regMdpDualKappa M σ w V (qrpiPhiIter M σ w φ₀ ℓ)) Set.univ Vℓ1 ∧
      IsMaxOn (fun φ ↦ regMdpDualKappa M σ w Vℓ1 φ)
        {φ : StateActionSpace S A | ∀ sa, 0 ≤ φ.ofLp sa} φℓ1 ∧
      dℓ1 = regMdpLagrangianMinimizer M σ w Vℓ1 φℓ1 ∧ ⟪φℓ1, dℓ1⟫_ℝ = 0 := by
  dsimp only
  rw [qrpiIter_components, qrpiPhiIter_succ]
  have hV := regMdpVMaximizer_isMaxOn M hσ w (qrpiPhiIter M σ w φ₀ ℓ)
  have hφ := regMdpPhiMaximizer_isMaxOn M hσ w (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ))
  have hadv := regMdp_advantage_decomposition M hσ w
    (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ))
  exact ⟨hV, hφ, hadv.1, hadv.2.2⟩

end BlockCoordinateAscent

section PolyhedralPGDReformulation

/-- Nonnegative orthant `ℝ_{\ge 0}^{S \times A}` inside `StateActionSpace S A`. -/
@[expose] def nonnegOrthant (S A : Type*) : Set (StateActionSpace S A) :=
  {φ | ∀ sa : S × A, 0 ≤ φ.ofLp sa}

section OrthantProps

variable {S A : Type*} [Fintype S] [Fintype A]

private def orthCoordCLM (sa : S × A) : StateActionSpace S A →L[ℝ] ℝ :=
  (PiLp.proj 2 (fun _ : S × A ↦ ℝ) sa).toContinuousLinearMap

private lemma orthCoordCLM_apply (sa : S × A) (φ : StateActionSpace S A) :
    orthCoordCLM sa φ = φ.ofLp sa := rfl

omit [Fintype S] [Fintype A] in
/-- Definitional unfolding of `nonnegOrthant`. -/
lemma nonnegOrthant_def :
    nonnegOrthant S A = {φ : StateActionSpace S A | ∀ sa : S × A, 0 ≤ φ.ofLp sa} := rfl

omit [Fintype S] [Fintype A] in
/-- Membership characterization of `nonnegOrthant`. -/
@[simp, grind =]
lemma mem_nonnegOrthant_iff (φ : StateActionSpace S A) :
    φ ∈ nonnegOrthant S A ↔ ∀ sa : S × A, 0 ≤ φ.ofLp sa := Iff.rfl

omit [Fintype S] [Fintype A] in
/-- `nonnegOrthant S A` is nonempty (containing `0`). -/
theorem nonnegOrthant_nonempty : (nonnegOrthant S A).Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

omit [Fintype S] [Fintype A] in
/-- `nonnegOrthant S A` is a convex polyhedron. -/
theorem nonnegOrthant_isConvexPolyhedron [Finite S] [Finite A] :
    TauCeti.IsConvexPolyhedron (nonnegOrthant S A) := by
  have : Fintype S := Fintype.ofFinite S
  have : Fintype A := Fintype.ofFinite A
  let g : S × A → (StateActionSpace S A →ᴬ[ℝ] ℝ) := fun sa ↦
    -(orthCoordCLM sa).toContinuousAffineMap
  have heq : nonnegOrthant S A = {φ : StateActionSpace S A | ∀ sa, g sa φ ≤ 0} := by
    ext φ
    simp only [mem_nonnegOrthant_iff, Set.mem_ofPred_eq, g, ContinuousAffineMap.neg_apply,
      ContinuousLinearMap.coe_toContinuousAffineMap, orthCoordCLM_apply, neg_nonpos]
  rw [heq]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

omit [Fintype S] [Fintype A] in
/-- `nonnegOrthant S A` is closed. -/
theorem nonnegOrthant_isClosed [Finite S] [Finite A] : IsClosed (nonnegOrthant S A) :=
  (nonnegOrthant_isConvexPolyhedron).isClosed

omit [Fintype S] [Fintype A] in
/-- `nonnegOrthant S A` is complete. -/
theorem nonnegOrthant_isComplete [Finite S] [Finite A] : IsComplete (nonnegOrthant S A) :=
  (nonnegOrthant_isClosed).isComplete

omit [Fintype S] [Fintype A] in
/-- `nonnegOrthant S A` is convex. -/
theorem nonnegOrthant_convex : Convex ℝ (nonnegOrthant S A) := by
  intro x hx y hy a b ha hb _ sa
  exact add_nonneg (mul_nonneg ha (hx sa)) (mul_nonneg hb (hy sa))

/-- Hilbert projection onto `nonnegOrthant S A` equals the coordinatewise positive part
`sa ↦ max (u.ofLp sa) 0`. -/
theorem hilbertProjection_nonnegOrthant_eq_posPart (u : StateActionSpace S A) :
    GameTheory.hilbertProjection (nonnegOrthant S A) nonnegOrthant_nonempty
        nonnegOrthant_isComplete nonnegOrthant_convex u =
      WithLp.toLp 2 (fun sa : S × A ↦ max (u.ofLp sa) 0) := by
  symm
  rw [GameTheory.eq_hilbertProjection_iff]
  refine ⟨fun sa ↦ le_max_right _ _, fun y hy ↦ ?_⟩
  rw [PiLp.inner_apply]
  refine Finset.sum_nonpos fun sa _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, WithLp.ofLp_sub, Pi.sub_apply]
  have hy_nn : 0 ≤ y.ofLp sa := hy sa
  rcases le_or_gt 0 (u.ofLp sa) with hu | hu
  · rw [max_eq_left hu, sub_self, mul_zero]
  · rw [max_eq_right hu.le, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos hy_nn hu.le

end OrthantProps

section OperatorSetup

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

/-- Orthogonal projection matrix `Q = I - B (B^⊤ B)^{-1} B^⊤` onto `ker(B^⊤)` appearing in the
quadratic projected gradient reformulation of QRPI. -/
@[expose] def qrpiProjQ [DecidableEq S] (M : TabularMDP S A) :
    StateActionSpace S A →L[ℝ] StateActionSpace S A :=
  ContinuousLinearMap.id ℝ _ -
    (bellmanMatOp M).comp ((bellmanNormalInvOp M).comp (bellmanMatOp M).adjoint)

/-- Definitional unfolding of `qrpiProjQ`. -/
lemma qrpiProjQ_def [DecidableEq S] (M : TabularMDP S A) :
    qrpiProjQ M = ContinuousLinearMap.id ℝ _ -
      (bellmanMatOp M).comp ((bellmanNormalInvOp M).comp (bellmanMatOp M).adjoint) := rfl

/-- Action of `qrpiProjQ` on a vector `x`. -/
@[simp, grind =]
lemma qrpiProjQ_apply [DecidableEq S] (M : TabularMDP S A) (x : StateActionSpace S A) :
    qrpiProjQ M x = x - bellmanMatOp M (bellmanNormalInvOp M ((bellmanMatOp M).adjoint x)) := rfl

/-- `qrpiProjQ M` is self-adjoint (symmetric). -/
theorem qrpiProjQ_symm [DecidableEq S] (M : TabularMDP S A) (x y : StateActionSpace S A) :
    ⟪qrpiProjQ M x, y⟫_ℝ = ⟪x, qrpiProjQ M y⟫_ℝ := by
  let u : StateSpace S := bellmanNormalInvOp M ((bellmanMatOp M).adjoint x)
  let v : StateSpace S := bellmanNormalInvOp M ((bellmanMatOp M).adjoint y)
  have hu : (bellmanMatOp M).adjoint (bellmanMatOp M u) = (bellmanMatOp M).adjoint x :=
    bellmanNormalOp_bellmanNormalInvOp M _
  have hv : (bellmanMatOp M).adjoint (bellmanMatOp M v) = (bellmanMatOp M).adjoint y :=
    bellmanNormalOp_bellmanNormalInvOp M _
  have h1 : ⟪bellmanMatOp M u, y⟫_ℝ = ⟪bellmanMatOp M u, bellmanMatOp M v⟫_ℝ := by
    rw [bellmanMatOp_inner, ← hv, ← bellmanMatOp_inner]
  have h2 : ⟪x, bellmanMatOp M v⟫_ℝ = ⟪bellmanMatOp M u, bellmanMatOp M v⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, ← hu, ContinuousLinearMap.adjoint_inner_left]
  simp only [qrpiProjQ_apply, inner_sub_left, inner_sub_right]
  change ⟪x, y⟫_ℝ - ⟪bellmanMatOp M u, y⟫_ℝ = ⟪x, y⟫_ℝ - ⟪x, bellmanMatOp M v⟫_ℝ
  linarith

/-- `qrpiProjQ M` is idempotent: `Q^2 = Q`. -/
theorem qrpiProjQ_idemp [DecidableEq S] (M : TabularMDP S A) (x : StateActionSpace S A) :
    qrpiProjQ M (qrpiProjQ M x) = qrpiProjQ M x := by
  simp only [qrpiProjQ_apply, map_sub]
  rw [bellmanNormalInvOp_bellmanNormalOp]
  abel

/-- `qrpiProjQ M` is positive semidefinite. -/
theorem qrpiProjQ_psd [DecidableEq S] (M : TabularMDP S A) (x : StateActionSpace S A) :
    0 ≤ ⟪qrpiProjQ M x, x⟫_ℝ := by
  calc
    0 ≤ ⟪qrpiProjQ M x, qrpiProjQ M x⟫_ℝ := real_inner_self_nonneg
    _ = ⟪qrpiProjQ M (qrpiProjQ M x), x⟫_ℝ := (qrpiProjQ_symm M (qrpiProjQ M x) x).symm
    _ = ⟪qrpiProjQ M x, x⟫_ℝ := by rw [qrpiProjQ_idemp]

/-- Operator norm bound `‖qrpiProjQ M‖ ≤ 1` (hence `1 * ‖qrpiProjQ M‖ < 2`). -/
theorem norm_qrpiProjQ_le_one [DecidableEq S] (M : TabularMDP S A) :
    ‖qrpiProjQ M‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hnorm_sq : ‖qrpiProjQ M x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have horth : ⟪qrpiProjQ M x, x - qrpiProjQ M x⟫_ℝ = 0 := by
      rw [inner_sub_right, ← qrpiProjQ_symm M (qrpiProjQ M x) x, qrpiProjQ_idemp, sub_self]
    have hpyth : ‖x‖ ^ 2 = ‖qrpiProjQ M x‖ ^ 2 + ‖x - qrpiProjQ M x‖ ^ 2 := by
      have hx : x = qrpiProjQ M x + (x - qrpiProjQ M x) := by abel
      conv_lhs => rw [hx]
      rw [norm_add_sq_real, horth]
      ring
    linarith [sq_nonneg ‖x - qrpiProjQ M x‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq

/-- Linear term `r` in the quadratic program minimized by QRPI over `nonnegOrthant S A`:
`r = Q (c - σ^{-1} w) + ((1 - γ) / σ) B (B^⊤ B)^{-1} ρ`. -/
@[expose] def qrpiLinR [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w : StateActionSpace S A) : StateActionSpace S A :=
  qrpiProjQ M (costVec M - (σ : ℝ)⁻¹ • w) +
    ((1 - M.γ) / (σ : ℝ)) • bellmanMatOp M (bellmanNormalInvOp M (initDistVec M))

/-- Definitional unfolding of `qrpiLinR`. -/
lemma qrpiLinR_def [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0) (w : StateActionSpace S A) :
    qrpiLinR M σ w = qrpiProjQ M (costVec M - (σ : ℝ)⁻¹ • w) +
      ((1 - M.γ) / (σ : ℝ)) • bellmanMatOp M (bellmanNormalInvOp M (initDistVec M)) := rfl

private lemma regMdpAdvantage_vMaximizer_eq [DecidableEq S] (M : TabularMDP S A) (σ : ℝ≥0)
    (w φ : StateActionSpace S A) :
    regMdpAdvantage M σ w (regMdpVMaximizer M σ w φ) =
      φ - (1 : ℝ) • (qrpiProjQ M φ - qrpiLinR M σ w) := by
  let u₀ : StateActionSpace S A := costVec M - (σ : ℝ)⁻¹ • w
  have hu₀_eq : (σ : ℝ)⁻¹ • w - costVec M + φ = φ - u₀ := by
    dsimp only [u₀]; abel
  have hV_eq : regMdpVMaximizer M σ w φ =
      bellmanNormalInvOp M ((bellmanMatOp M).adjoint (φ - u₀)) +
        ((1 - M.γ) / (σ : ℝ)) • bellmanNormalInvOp M (initDistVec M) := by
    change bellmanNormalInvOp M
        ((bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φ) +
          ((1 - M.γ) / (σ : ℝ)) • initDistVec M) = _
    rw [hu₀_eq, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul]
  have hBV_eq : bellmanMatOp M (regMdpVMaximizer M σ w φ) =
      (φ - qrpiProjQ M φ) - (u₀ - qrpiProjQ M u₀) +
        ((1 - M.γ) / (σ : ℝ)) • bellmanMatOp M (bellmanNormalInvOp M (initDistVec M)) := by
    rw [hV_eq, ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
      ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
    simp only [qrpiProjQ_apply]
    abel
  have hadv_eq : regMdpAdvantage M σ w (regMdpVMaximizer M σ w φ) =
      u₀ + bellmanMatOp M (regMdpVMaximizer M σ w φ) := by
    change costVec M + bellmanMatOp M (regMdpVMaximizer M σ w φ) - (σ : ℝ)⁻¹ • w = _
    dsimp only [u₀]
    abel
  rw [hadv_eq, hBV_eq]
  dsimp only [qrpiLinR, u₀]
  rw [one_smul]
  abel

/-- One step of `qrpiPhiIter` coincides with unit-stepsize projected gradient descent for the
polyhedral quadratic objective `(qrpiProjQ M, qrpiLinR M σ w)` on `nonnegOrthant S A`. -/
theorem qrpiPhiStep_eq_polyhedralQuadProjGradStep [DecidableEq S] (M : TabularMDP S A)
    (σ : ℝ≥0) (w φ : StateActionSpace S A) :
    regMdpPhiMaximizer M σ w (regMdpVMaximizer M σ w φ) =
      Optimization.polyhedralQuadProjGradStep (qrpiProjQ M) (qrpiLinR M σ w)
        (nonnegOrthant S A) nonnegOrthant_nonempty nonnegOrthant_isComplete
        nonnegOrthant_convex 1 φ := by
  rw [Optimization.polyhedralQuadProjGradStep_def, hilbertProjection_nonnegOrthant_eq_posPart,
    ← regMdpAdvantage_vMaximizer_eq]
  rfl

/-- All QRPI dual iterates `qrpiPhiIter M σ w φ₀ ℓ` equal the polyhedral quadratic projected
gradient descent iterates `Optimization.polyhedralQuadProjGradIter` with stepsize `α = 1`. -/
theorem qrpiPhiIter_eq_polyhedralQuadProjGradIter [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (_hσ : 0 < σ) (w φ₀ : StateActionSpace S A) (ℓ : ℕ) :
    qrpiPhiIter M σ w φ₀ ℓ =
      Optimization.polyhedralQuadProjGradIter (qrpiProjQ M) (qrpiLinR M σ w)
        (nonnegOrthant S A) nonnegOrthant_nonempty nonnegOrthant_isComplete
        nonnegOrthant_convex 1 φ₀ ℓ := by
  induction ℓ with
  | zero =>
    rw [qrpiPhiIter_zero, Optimization.polyhedralQuadProjGradIter_zero]
  | succ k ih =>
    rw [qrpiPhiIter_succ, ih, Optimization.polyhedralQuadProjGradIter_succ,
      qrpiPhiStep_eq_polyhedralQuadProjGradStep]

end OperatorSetup

end PolyhedralPGDReformulation

section PrimalDualExistence

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

private lemma single_bellmanMatOp_inner [DecidableEq S] (M : TabularMDP S A)
    (s' : S) (y : StateActionSpace S A) :
    ⟪bellmanMatOp M (EuclideanSpace.single s' (1 : ℝ)), y⟫_ℝ =
      ((bellmanMatOp M).adjoint y).ofLp s' := by
  rw [bellmanMatOp_inner, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]

omit [Nonempty S] [Nonempty A] in
private lemma single_sa_inner [DecidableEq S] [DecidableEq A]
    (sa : S × A) (y : StateActionSpace S A) :
    ⟪-(EuclideanSpace.single sa (1 : ℝ)), y⟫_ℝ = -y.ofLp sa := by
  rw [inner_neg_left, EuclideanSpace.inner_single_left]
  simp only [map_one, one_mul]

omit [Nonempty S] in
private lemma eq_sum_single_state [DecidableEq S] (V : StateSpace S) :
    V = ∑ s' : S, V.ofLp s' • EuclideanSpace.single s' (1 : ℝ) := by
  ext s
  change V.ofLp s = (∑ s' : S, V.ofLp s' • EuclideanSpace.single s' (1 : ℝ)).ofLp s
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change V.ofLp s = ∑ s' : S, V.ofLp s' * (PiLp.single (β := fun _ : S ↦ ℝ) 2 s' (1 : ℝ)).ofLp s
  simp only [PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_eq_single s (fun s' _ hs' ↦ by simp [hs'.symm])
    (fun hs ↦ absurd (Finset.mem_univ s) hs)]
  simp

omit [Nonempty S] [Nonempty A] in
private lemma eq_sum_single_sa [DecidableEq S] [DecidableEq A] (φ : StateActionSpace S A) :
    φ = ∑ sa : S × A, φ.ofLp sa • EuclideanSpace.single sa (1 : ℝ) := by
  ext sa
  change φ.ofLp sa = (∑ sa' : S × A, φ.ofLp sa' • EuclideanSpace.single sa' (1 : ℝ)).ofLp sa
  rw [WithLp.ofLp_sum]
  simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  change φ.ofLp sa =
    ∑ sa' : S × A, φ.ofLp sa' * (PiLp.single (β := fun _ : S × A ↦ ℝ) 2 sa' (1 : ℝ)).ofLp sa
  simp only [PiLp.ofLp_single, Pi.single_apply]
  rw [Finset.sum_eq_single sa (fun sa' _ hsa' ↦ by simp [hsa'.symm])
    (fun hsa ↦ absurd (Finset.mem_univ sa) hsa)]
  simp

private lemma regMdpVMaximizer_of_kkt [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w dStar : StateActionSpace S A) (VStar : StateSpace S)
    (φStar : StateActionSpace S A) (hdD : dStar ∈ occupancySet M)
    (hd_eq : dStar = regMdpLagrangianMinimizer M σ w VStar φStar) :
    VStar = regMdpVMaximizer M σ w φStar := by
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  have hinv_d : (σ : ℝ)⁻¹ • dStar =
      (σ : ℝ)⁻¹ • w - costVec M + φStar - bellmanMatOp M VStar := by
    have hsub : dStar - w = (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar) := by
      have hd_def : regMdpLagrangianMinimizer M σ w VStar φStar =
          w + (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar) := rfl
      rw [hd_eq, hd_def]
      module
    have hmul := congrArg ((σ : ℝ)⁻¹ • ·) hsub
    rw [smul_smul, inv_mul_cancel₀ hσ_ne, one_smul, smul_sub] at hmul
    rw [show (σ : ℝ)⁻¹ • dStar = (σ : ℝ)⁻¹ • w + ((σ : ℝ)⁻¹ • dStar - (σ : ℝ)⁻¹ • w) by abel,
      hmul]
    abel
  have hadj := congrArg (bellmanMatOp M).adjoint hinv_d
  have hflow := ((mem_occupancySet_iff_adjoint M dStar).mp hdD).2
  have hadj_d : (bellmanMatOp M).adjoint dStar = -((1 - M.γ) • initDistVec M) :=
    eq_neg_of_add_eq_zero_left hflow
  rw [map_smul, hadj_d, map_sub, smul_neg, smul_smul, ← div_eq_inv_mul] at hadj
  have hnorm : (bellmanMatOp M).adjoint (bellmanMatOp M VStar) =
      (bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φStar) +
        ((1 - M.γ) / (σ : ℝ)) • initDistVec M := by
    rw [show (bellmanMatOp M).adjoint (bellmanMatOp M VStar) =
        (bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φStar) -
          (-(((1 - M.γ) / (σ : ℝ)) • initDistVec M)) by rw [hadj]; abel]
    abel
  exact bellmanNormalInvOp_apply_unique M hnorm

/-- **Existence of a primal-dual solution for the regularized MDP (Eq. (9) / (10))**:
for `0 < σ` and `w : StateActionSpace S A`, the proximal point
`dStar := TauCeti.proximalMap (cmdpPrimalF M) σ w` is supported by dual KKT multipliers
`(VStar, φStar)` forming a fixed point of QRPI and belonging to `polyhedralQuadOptSet`. -/
theorem exists_regMdp_primal_dual_solution [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w : StateActionSpace S A) :
    let dStar := TauCeti.proximalMap (cmdpPrimalF M) σ w
    ∃ VStar : StateSpace S, ∃ φStar : StateActionSpace S A,
      dStar ∈ occupancySet M ∧
      (∀ sa, 0 ≤ φStar.ofLp sa) ∧
      dStar = regMdpLagrangianMinimizer M σ w VStar φStar ∧
      ⟪φStar, dStar⟫_ℝ = 0 ∧
      VStar = regMdpVMaximizer M σ w φStar ∧
      φStar = regMdpPhiMaximizer M σ w VStar ∧
      φStar ∈ Optimization.polyhedralQuadOptSet (qrpiProjQ M) (qrpiLinR M σ w)
        (nonnegOrthant S A) := by
  classical
  have hσ_pos : (0 : ℝ) < σ := NNReal.coe_pos.2 hσ
  have hσ_ne : (σ : ℝ) ≠ 0 := hσ_pos.ne'
  set dStar : StateActionSpace S A := TauCeti.proximalMap (cmdpPrimalF M) σ w
  have hsubdiff : (σ : ℝ)⁻¹ • (w - dStar) ∈
      TauCeti.subdifferential (innerₗ (StateActionSpace S A)) (cmdpPrimalF M) dStar := by
    rw [← TauCeti.mem_moreauYosidaResolvent_iff_mem_subdifferential
      (isProper_cmdpPrimalF M) (convex_epigraph_cmdpPrimalF M) hσ,
      ← TauCeti.eq_proximalMap_iff_mem_moreauYosidaResolvent
      (isProper_cmdpPrimalF M) (convex_epigraph_cmdpPrimalF M)
      (lowerSemicontinuous_cmdpPrimalF M) hσ]
  rw [TauCeti.mem_subdifferential_iff] at hsubdiff
  rcases hsubdiff with ⟨_, hfdStar_ne_top, hsub_ineq⟩
  have hdD : dStar ∈ occupancySet M := by
    by_contra hnot
    exact hfdStar_ne_top (cmdpPrimalF_of_notMem M hnot)
  let a : (S × A) ⊕ S ⊕ S → StateActionSpace S A := fun idx ↦
    match idx with
    | Sum.inl sa => -(EuclideanSpace.single sa (1 : ℝ))
    | Sum.inr (Sum.inl s') => bellmanMatOp M (EuclideanSpace.single s' (1 : ℝ))
    | Sum.inr (Sum.inr s') => -(bellmanMatOp M (EuclideanSpace.single s' (1 : ℝ)))
  let b : (S × A) ⊕ S ⊕ S → ℝ := fun idx ↦
    match idx with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl s') => -((1 - M.γ) * (initDistVec M).ofLp s')
    | Sum.inr (Sum.inr s') => (1 - M.γ) * (initDistVec M).ofLp s'
  have hmem_iff : ∀ y : StateActionSpace S A, y ∈ occupancySet M ↔ ∀ i, ⟪a i, y⟫_ℝ ≤ b i := by
    intro y
    rw [mem_occupancySet_iff_adjoint]
    constructor
    · rintro ⟨hnn, hbal⟩ (sa | (s' | s'))
      · dsimp only [a, b]
        rw [single_sa_inner]
        linarith [hnn sa]
      · dsimp only [a, b]
        rw [single_bellmanMatOp_inner]
        have h0 := congrFun (congrArg WithLp.ofLp hbal) s'
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, Pi.zero_apply] at h0
        linarith
      · dsimp only [a, b]
        rw [inner_neg_left, single_bellmanMatOp_inner]
        have h0 := congrFun (congrArg WithLp.ofLp hbal) s'
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, Pi.zero_apply] at h0
        linarith
    · intro hall
      refine ⟨fun sa ↦ ?_, ?_⟩
      · have h1 := hall (Sum.inl sa)
        dsimp only [a, b] at h1
        rw [single_sa_inner] at h1
        linarith
      · ext s'
        have h1 := hall (Sum.inr (Sum.inl s'))
        have h2 := hall (Sum.inr (Sum.inr s'))
        dsimp only [a, b] at h1 h2
        rw [single_bellmanMatOp_inner] at h1
        rw [inner_neg_left, single_bellmanMatOp_inner] at h2
        simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          WithLp.ofLp_zero, Pi.zero_apply]
        linarith
  let v : StateActionSpace S A := -(costVec M + (σ : ℝ)⁻¹ • (dStar - w))
  have hv_le : ∀ y : StateActionSpace S A, (∀ i, ⟪a i, y⟫_ℝ ≤ b i) → ⟪v, y - dStar⟫_ℝ ≤ 0 := by
    intro y hy
    have hyD : y ∈ occupancySet M := (hmem_iff y).mpr hy
    have hineq := hsub_ineq y
    rw [cmdpPrimalF_of_mem M hdD, cmdpPrimalF_of_mem M hyD] at hineq
    simp only [innerₗ_apply_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hineq
    have hcomm3 : ⟪(σ : ℝ)⁻¹ • (w - dStar), y - dStar⟫_ℝ =
        ⟪y - dStar, (σ : ℝ)⁻¹ • (w - dStar)⟫_ℝ := real_inner_comm _ _
    have hv_eq : v = (σ : ℝ)⁻¹ • (w - dStar) - costVec M := by
      dsimp only [v]; module
    rw [hv_eq, inner_sub_left, inner_sub_right (costVec M) y dStar]
    rw [← hcomm3] at hineq
    linarith
  obtain ⟨c, hc_nn, hc_comp, hc_sum⟩ :=
    TauCeti.mem_active_cone_of_forall_inner_le_zero a b ((hmem_iff dStar).mp hdD) hv_le
  let φStar : StateActionSpace S A := WithLp.toLp 2 (fun sa ↦ c (Sum.inl sa))
  let VStar : StateSpace S :=
    WithLp.toLp 2 (fun s' ↦ c (Sum.inr (Sum.inl s')) - c (Sum.inr (Sum.inr s')))
  have hsum_split :
      (∑ i : (S × A) ⊕ S ⊕ S, c i • a i) = bellmanMatOp M VStar - φStar := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    have h1 : (∑ sa : S × A, c (Sum.inl sa) • a (Sum.inl sa)) = -φStar := by
      have hφ_sum : φStar = ∑ sa : S × A, c (Sum.inl sa) • EuclideanSpace.single sa (1 : ℝ) :=
        eq_sum_single_sa φStar
      rw [hφ_sum]
      simp only [Finset.sum_neg_distrib, a, smul_neg]
    have h2 :
        (∑ s' : S, c (Sum.inr (Sum.inl s')) • a (Sum.inr (Sum.inl s'))) +
          (∑ s' : S, c (Sum.inr (Sum.inr s')) • a (Sum.inr (Sum.inr s'))) =
        bellmanMatOp M VStar := by
      rw [← Finset.sum_add_distrib]
      have hV_sum : VStar =
          ∑ s' : S, VStar.ofLp s' • EuclideanSpace.single s' (1 : ℝ) := eq_sum_single_state VStar
      conv_rhs => rw [hV_sum, map_sum]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      simp only [a, VStar, sub_smul, ContinuousLinearMap.map_sub,
        ContinuousLinearMap.map_smul, smul_neg]
      abel
    rw [h1, h2]
    abel
  have hφ_nn : ∀ sa, 0 ≤ φStar.ofLp sa := fun sa ↦ hc_nn (Sum.inl sa)
  have hd_eq : dStar = regMdpLagrangianMinimizer M σ w VStar φStar := by
    have hvv : -(costVec M + (σ : ℝ)⁻¹ • (dStar - w)) = bellmanMatOp M VStar - φStar :=
      hc_sum.trans hsum_split
    have hvv' : costVec M + (σ : ℝ)⁻¹ • (dStar - w) = -(bellmanMatOp M VStar - φStar) := by
      rw [← neg_neg (costVec M + (σ : ℝ)⁻¹ • (dStar - w)), hvv]
    have hsub : (σ : ℝ)⁻¹ • (dStar - w) = -costVec M - bellmanMatOp M VStar + φStar := by
      rw [show (σ : ℝ)⁻¹ • (dStar - w) = (costVec M + (σ : ℝ)⁻¹ • (dStar - w)) - costVec M by
        abel, hvv']
      abel
    have hmul := congrArg ((σ : ℝ) • ·) hsub
    rw [smul_smul, mul_inv_cancel₀ hσ_ne, one_smul] at hmul
    rw [eq_add_of_sub_eq' hmul]
    change w + (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar) =
      w + (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar)
    rfl
  have hcomp_coord : ∀ sa : S × A, φStar.ofLp sa * dStar.ofLp sa = 0 := by
    intro sa
    have hd_nn := occupancySet_nonneg M hdD sa
    rcases eq_or_lt_of_le hd_nn with hd0 | hdpos
    · rw [← hd0, mul_zero]
    · have hlt : ⟪a (Sum.inl sa), dStar⟫_ℝ < b (Sum.inl sa) := by
        dsimp only [a, b]
        rw [single_sa_inner]
        linarith
      have hc0 : c (Sum.inl sa) = 0 := hc_comp (Sum.inl sa) hlt
      change c (Sum.inl sa) * dStar.ofLp sa = 0
      rw [hc0, zero_mul]
  have hcomp : ⟪φStar, dStar⟫_ℝ = 0 := by
    rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun sa _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    rw [mul_comm, hcomp_coord sa]
  have hV_eq : VStar = regMdpVMaximizer M σ w φStar :=
    regMdpVMaximizer_of_kkt M hσ w dStar VStar φStar hdD hd_eq
  have hφ_eq : φStar = regMdpPhiMaximizer M σ w VStar := by
    have hd_adv : dStar = (σ : ℝ) • (φStar - regMdpAdvantage M σ w VStar) := by
      have hd_def : regMdpLagrangianMinimizer M σ w VStar φStar =
          w + (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar) := rfl
      have hadv_def : regMdpAdvantage M σ w VStar =
          costVec M + bellmanMatOp M VStar - (σ : ℝ)⁻¹ • w := rfl
      rw [hd_eq, hd_def, hadv_def, smul_add, smul_sub, smul_sub, smul_sub, smul_add, smul_neg,
        smul_smul, mul_inv_cancel₀ hσ_ne, one_smul]
      abel
    ext sa
    rw [ofLp_regMdpPhiMaximizer]
    have hd_sa : dStar.ofLp sa =
        (σ : ℝ) * (φStar.ofLp sa - (regMdpAdvantage M σ w VStar).ofLp sa) := by
      have h0 := congrFun (congrArg WithLp.ofLp hd_adv) sa
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sub,
        Pi.sub_apply] at h0
      exact h0
    have hd_nn : 0 ≤ dStar.ofLp sa := occupancySet_nonneg M hdD sa
    have hdiff_nn : 0 ≤ φStar.ofLp sa - (regMdpAdvantage M σ w VStar).ofLp sa := by
      rw [hd_sa] at hd_nn
      exact nonneg_of_mul_nonneg_right hd_nn hσ_pos
    have hprod : φStar.ofLp sa * (φStar.ofLp sa - (regMdpAdvantage M σ w VStar).ofLp sa) = 0 := by
      have h0 := hcomp_coord sa
      rw [hd_sa] at h0
      have h1 : (σ : ℝ) * (φStar.ofLp sa *
          (φStar.ofLp sa - (regMdpAdvantage M σ w VStar).ofLp sa)) = 0 := by
        rw [← mul_left_comm, h0]
      exact (mul_eq_zero.mp h1).resolve_left hσ_ne
    rcases le_or_gt 0 ((regMdpAdvantage M σ w VStar).ofLp sa) with ha | ha
    · rw [max_eq_left ha]
      rcases mul_eq_zero.mp hprod with h0 | h0
      · have : (regMdpAdvantage M σ w VStar).ofLp sa ≤ 0 := by linarith
        linarith
      · linarith
    · rw [max_eq_right ha.le]
      rcases mul_eq_zero.mp hprod with h0 | h0
      · exact h0
      · exfalso; linarith [hφ_nn sa]
  have hopt : φStar ∈ Optimization.polyhedralQuadOptSet (qrpiProjQ M) (qrpiLinR M σ w)
      (nonnegOrthant S A) := by
    have hfix_step : φStar = Optimization.polyhedralQuadProjGradStep (qrpiProjQ M) (qrpiLinR M σ w)
        (nonnegOrthant S A) nonnegOrthant_nonempty nonnegOrthant_isComplete
        nonnegOrthant_convex 1 φStar := by
      rw [← qrpiPhiStep_eq_polyhedralQuadProjGradStep, ← hV_eq, ← hφ_eq]
    rw [Optimization.polyhedralQuadProjGradStep_def, one_smul] at hfix_step
    have hvar : ∀ y ∈ nonnegOrthant S A,
        0 ≤ ⟪qrpiProjQ M φStar - qrpiLinR M σ w, y - φStar⟫_ℝ := by
      intro y hy
      have hproj := (GameTheory.eq_hilbertProjection_iff
        (K := nonnegOrthant S A) nonnegOrthant_nonempty nonnegOrthant_isComplete
        nonnegOrthant_convex).mp hfix_step
      have hle := hproj.2 y hy
      rw [show (φStar - (qrpiProjQ M φStar - qrpiLinR M σ w)) - φStar =
          -(qrpiProjQ M φStar - qrpiLinR M σ w) by abel, inner_neg_left] at hle
      linarith
    rw [Optimization.polyhedralQuadOptSet_def]
    refine ⟨hφ_nn, fun y hy ↦ ?_⟩
    have hsub := Optimization.polyhedralQuadObj_sub (qrpiProjQ_symm M) (qrpiLinR M σ w) φStar y
    have h1 := hvar y hy
    have h2 := qrpiProjQ_psd M (y - φStar)
    linarith
  exact ⟨VStar, φStar, hdD, hφ_nn, hd_eq, hcomp, hV_eq, hφ_eq, hopt⟩

/-- Every constrained minimizer `φStar` of the polyhedral quadratic objective
`(qrpiProjQ M, qrpiLinR M σ w)` over `nonnegOrthant S A` is a fixed point of QRPI and induces an
optimal primal-dual pair `(VStar, φStar)` recovering
`dStar = TauCeti.proximalMap (cmdpPrimalF M) σ w`. -/
theorem fixedPoint_of_mem_qrpiOptSet [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w : StateActionSpace S A) {φStar : StateActionSpace S A}
    (hφStar : φStar ∈ Optimization.polyhedralQuadOptSet (qrpiProjQ M) (qrpiLinR M σ w)
      (nonnegOrthant S A)) :
    regMdpPhiMaximizer M σ w (regMdpVMaximizer M σ w φStar) = φStar ∧
      let VStar := regMdpVMaximizer M σ w φStar
      let dStar := regMdpPrimalFromDual M σ w VStar
      dStar ∈ occupancySet M ∧
        dStar = TauCeti.proximalMap (cmdpPrimalF M) σ w ∧
        IsMinOn (regMdpPrimalObj M σ w) (occupancySet M) dStar ∧
        IsMaxOn (fun p : StateSpace S × StateActionSpace S A ↦ regMdpDualKappa M σ w p.1 p.2)
          {p | ∀ sa, 0 ≤ p.2.ofLp sa} (VStar, φStar) := by
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.2 hσ).ne'
  have hfix : regMdpPhiMaximizer M σ w (regMdpVMaximizer M σ w φStar) = φStar := by
    rw [qrpiPhiStep_eq_polyhedralQuadProjGradStep, Optimization.polyhedralQuadProjGradStep_def,
      one_smul]
    symm
    rw [GameTheory.eq_hilbertProjection_iff]
    refine ⟨hφStar.1, fun y hy ↦ ?_⟩
    have hvar := Optimization.inner_grad_nonneg_of_mem_polyhedralQuadOptSet
      (qrpiProjQ_symm M) (qrpiLinR M σ w) nonnegOrthant_convex hφStar hy
    rw [show (φStar - (qrpiProjQ M φStar - qrpiLinR M σ w)) - φStar =
        -(qrpiProjQ M φStar - qrpiLinR M σ w) by abel, inner_neg_left]
    linarith
  set VStar : StateSpace S := regMdpVMaximizer M σ w φStar
  set dStar : StateActionSpace S A := regMdpPrimalFromDual M σ w VStar
  have hadv := regMdp_advantage_decomposition M hσ w VStar
  have hd_eq : dStar = regMdpLagrangianMinimizer M σ w VStar φStar := by
    rw [← hfix]; exact hadv.1
  have hcomp : ⟪φStar, dStar⟫_ℝ = 0 := by
    rw [← hfix]; exact hadv.2.2
  have hd_flow : (bellmanMatOp M).adjoint dStar + (1 - M.γ) • initDistVec M = 0 := by
    have hinv_d : (σ : ℝ)⁻¹ • dStar =
        (σ : ℝ)⁻¹ • w - costVec M + φStar - bellmanMatOp M VStar := by
      have hsub : dStar - w = (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar) := by
        have hd_def : regMdpLagrangianMinimizer M σ w VStar φStar =
            w + (σ : ℝ) • (-costVec M - bellmanMatOp M VStar + φStar) := rfl
        rw [hd_eq, hd_def]
        module
      have hmul := congrArg ((σ : ℝ)⁻¹ • ·) hsub
      rw [smul_smul, inv_mul_cancel₀ hσ_ne, one_smul, smul_sub] at hmul
      rw [show (σ : ℝ)⁻¹ • dStar = (σ : ℝ)⁻¹ • w + ((σ : ℝ)⁻¹ • dStar - (σ : ℝ)⁻¹ • w) by abel,
        hmul]
      abel
    have hadj := congrArg (bellmanMatOp M).adjoint hinv_d
    rw [map_sub, regMdpVMaximizer_normal_eq M σ w φStar, map_smul] at hadj
    have hadj_eq : (σ : ℝ)⁻¹ • (bellmanMatOp M).adjoint dStar =
        -(((1 - M.γ) / (σ : ℝ)) • initDistVec M) := by
      rw [hadj]; abel
    have hmul := congrArg ((σ : ℝ) • ·) hadj_eq
    rw [smul_smul, mul_inv_cancel₀ hσ_ne, one_smul, smul_neg, smul_smul,
      mul_div_cancel₀ _ hσ_ne] at hmul
    rw [hmul, neg_add_cancel]
  have hdD : dStar ∈ occupancySet M :=
    (mem_occupancySet_iff_adjoint M dStar).mpr
      ⟨regMdpPrimalFromDual_nonneg M σ w VStar, hd_flow⟩
  have hpd := proximalMap_cmdpPrimalF_of_dual_pair M hσ w dStar VStar φStar hdD
    ((mem_nonnegOrthant_iff φStar).mp hφStar.1) hd_eq hcomp
  exact ⟨hfix, hdD, by rw [← hpd.1], hpd.2.1, hpd.2.2⟩

end PrimalDualExistence

section MainConvergenceTheorem

variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]

private lemma norm_regMdpPrimalFromDual_sub_le [DecidableEq S] (M : TabularMDP S A)
    (σ : ℝ≥0) (w : StateActionSpace S A) (V₁ V₂ : StateSpace S) :
    ‖regMdpPrimalFromDual M σ w V₁ - regMdpPrimalFromDual M σ w V₂‖ ≤
      (σ : ℝ) * ‖bellmanMatOp M‖ * ‖V₁ - V₂‖ := by
  have h1 : regMdpPrimalFromDual M σ w V₁ - regMdpPrimalFromDual M σ w V₂ =
      (σ : ℝ) • WithLp.toLp 2 (fun sa : S × A ↦
        max (-(regMdpAdvantage M σ w V₁).ofLp sa) 0 -
          max (-(regMdpAdvantage M σ w V₂).ofLp sa) 0) := by
    ext sa
    simp only [WithLp.ofLp_sub, Pi.sub_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      ofLp_regMdpPrimalFromDual]
    ring
  rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hpos_le :
      ‖WithLp.toLp 2 (fun sa : S × A ↦
          max (-(regMdpAdvantage M σ w V₁).ofLp sa) 0 -
            max (-(regMdpAdvantage M σ w V₂).ofLp sa) 0)‖ ≤
        ‖bellmanMatOp M (V₁ - V₂)‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun sa _ ↦ ?_)
    simp only [Real.norm_eq_abs, sq_abs]
    have hadv_diff : (regMdpAdvantage M σ w V₁).ofLp sa - (regMdpAdvantage M σ w V₂).ofLp sa =
        (bellmanMatOp M (V₁ - V₂)).ofLp sa := by
      have hadv1 : regMdpAdvantage M σ w V₁ = costVec M + bellmanMatOp M V₁ - (σ : ℝ)⁻¹ • w := rfl
      have hadv2 : regMdpAdvantage M σ w V₂ = costVec M + bellmanMatOp M V₂ - (σ : ℝ)⁻¹ • w := rfl
      rw [hadv1, hadv2]
      simp only [WithLp.ofLp_sub, WithLp.ofLp_add, Pi.sub_apply, Pi.add_apply, map_sub]
      ring
    have hlip :
        |max (-(regMdpAdvantage M σ w V₁).ofLp sa) 0 -
            max (-(regMdpAdvantage M σ w V₂).ofLp sa) 0| ≤
          |(bellmanMatOp M (V₁ - V₂)).ofLp sa| := by
      rw [← hadv_diff]
      have h0 := abs_max_sub_max_le_abs (-(regMdpAdvantage M σ w V₁).ofLp sa)
        (-(regMdpAdvantage M σ w V₂).ofLp sa) 0
      rwa [show -(regMdpAdvantage M σ w V₁).ofLp sa - -(regMdpAdvantage M σ w V₂).ofLp sa =
          -((regMdpAdvantage M σ w V₁).ofLp sa - (regMdpAdvantage M σ w V₂).ofLp sa) by ring,
        abs_neg] at h0
    exact sq_le_sq.mpr hlip
  have hB : ‖bellmanMatOp M (V₁ - V₂)‖ ≤ ‖bellmanMatOp M‖ * ‖V₁ - V₂‖ :=
    ContinuousLinearMap.le_opNorm _ _
  calc
    (σ : ℝ) * ‖WithLp.toLp 2 (fun sa : S × A ↦
          max (-(regMdpAdvantage M σ w V₁).ofLp sa) 0 -
            max (-(regMdpAdvantage M σ w V₂).ofLp sa) 0)‖
      ≤ (σ : ℝ) * ‖bellmanMatOp M (V₁ - V₂)‖ := mul_le_mul_of_nonneg_left hpos_le σ.2
    _ ≤ (σ : ℝ) * (‖bellmanMatOp M‖ * ‖V₁ - V₂‖) := mul_le_mul_of_nonneg_left hB σ.2
    _ = (σ : ℝ) * ‖bellmanMatOp M‖ * ‖V₁ - V₂‖ := by ring

private lemma tendsto_of_rate {E : Type*} [NormedAddCommGroup E] (seq : ℕ → E) (lim : E)
    {C r : ℝ} (hr_pos : 0 < r) (hr_lt : r < 1) (hbd : ∀ ℓ, ‖seq ℓ - lim‖ ≤ C * r ^ ℓ) :
    Tendsto seq atTop (nhds lim) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun ℓ : ℕ ↦ C * r ^ ℓ) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul C
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hbd hlim

/-- **Proposition 1**: For any `TabularMDP`, `0 < σ`, outer
vector `w`, and arbitrary initialization `φ₀ : StateActionSpace S A`, the QRPI iterates
`(V_{ℓ+1}, φ_{ℓ+1}, d_{ℓ+1}) = qrpiIter M σ w φ₀ ℓ` converge at a global R-linear rate `r ∈ (0, 1)`
to a primal-dual solution `(VStar, φStar, dStar)` of the quadratically regularized MDP Eq. (9),
where `dStar = TauCeti.proximalMap (cmdpPrimalF M) σ w`. -/
theorem prop_qrpi_convergence [DecidableEq S] (M : TabularMDP S A)
    {σ : ℝ≥0} (hσ : 0 < σ) (w φ₀ : StateActionSpace S A) :
    let dStar := TauCeti.proximalMap (cmdpPrimalF M) σ w
    ∃ VStar : StateSpace S, ∃ φStar : StateActionSpace S A,
      ∃ C_d > 0, ∃ C_V > 0, ∃ C_φ > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
        IsMinOn (regMdpPrimalObj M σ w) (occupancySet M) dStar ∧
        dStar = regMdpPrimalFromDual M σ w VStar ∧
        (∀ sa, 0 ≤ φStar.ofLp sa) ∧
        IsMaxOn (fun p : StateSpace S × StateActionSpace S A ↦ regMdpDualKappa M σ w p.1 p.2)
          {p | ∀ sa, 0 ≤ p.2.ofLp sa} (VStar, φStar) ∧
        (∀ ℓ : ℕ,
          let (Vℓ1, φℓ1, dℓ1) := qrpiIter M σ w φ₀ ℓ
          ‖φℓ1 - φStar‖ ≤ C_φ * r ^ ℓ ∧
            ‖Vℓ1 - VStar‖ ≤ C_V * r ^ ℓ ∧
            ‖dℓ1 - dStar‖ ≤ C_d * r ^ ℓ) ∧
        Tendsto (fun ℓ ↦ (qrpiIter M σ w φ₀ ℓ).1) atTop (nhds VStar) ∧
        Tendsto (fun ℓ ↦ (qrpiIter M σ w φ₀ ℓ).2.1) atTop (nhds φStar) ∧
        Tendsto (fun ℓ ↦ (qrpiIter M σ w φ₀ ℓ).2.2) atTop (nhds dStar) := by
  dsimp only
  set dStar : StateActionSpace S A := TauCeti.proximalMap (cmdpPrimalF M) σ w
  obtain ⟨_, φ₀Star, _, _, _, _, _, _, hopt₀⟩ := exists_regMdp_primal_dual_solution M hσ w
  have hopt_ne :
      (Optimization.polyhedralQuadOptSet (qrpiProjQ M) (qrpiLinR M σ w)
        (nonnegOrthant S A)).Nonempty := ⟨φ₀Star, hopt₀⟩
  have hα_lt : (1 : ℝ) * ‖qrpiProjQ M‖ < 2 := by linarith [norm_qrpiProjQ_le_one M]
  obtain ⟨φStar, hφStar, C_φ, hCφ_pos, r, ⟨hr_pos, hr_lt⟩, hbound⟩ :=
    Optimization.exists_mem_polyhedralQuadOptSet_rlinear (qrpiProjQ_symm M) (qrpiProjQ_psd M)
      (qrpiLinR M σ w) nonnegOrthant_isConvexPolyhedron nonnegOrthant_nonempty
      nonnegOrthant_isComplete nonnegOrthant_convex hopt_ne zero_lt_one hα_lt φ₀
  have hfp := fixedPoint_of_mem_qrpiOptSet M hσ w hφStar
  rcases hfp with ⟨_, _, hdStar_eq, hdStar_min, hκ_max⟩
  set VStar : StateSpace S := regMdpVMaximizer M σ w φStar
  let C_V : ℝ := ‖bellmanNormalInvOp M‖ * ‖(bellmanMatOp M).adjoint‖ * C_φ + 1
  have hCV_pos : 0 < C_V := by positivity
  let C_d : ℝ := (σ : ℝ) * ‖bellmanMatOp M‖ * C_V + 1
  have hCd_pos : 0 < C_d := by positivity
  have hφ_seq : ∀ k : ℕ, ‖qrpiPhiIter M σ w φ₀ k - φStar‖ ≤ C_φ * r ^ k := fun k ↦ by
    rw [qrpiPhiIter_eq_polyhedralQuadProjGradIter M hσ w φ₀ k]
    exact hbound k
  have hrates : ∀ ℓ : ℕ,
      let (Vℓ1, φℓ1, dℓ1) := qrpiIter M σ w φ₀ ℓ
      ‖φℓ1 - φStar‖ ≤ C_φ * r ^ ℓ ∧
        ‖Vℓ1 - VStar‖ ≤ C_V * r ^ ℓ ∧
        ‖dℓ1 - dStar‖ ≤ C_d * r ^ ℓ := by
    intro ℓ
    dsimp only
    rw [qrpiIter_components]
    have hφ_bd : ‖qrpiPhiIter M σ w φ₀ (ℓ + 1) - φStar‖ ≤ C_φ * r ^ ℓ := by
      have h1 := hφ_seq (ℓ + 1)
      have hr_pow : r ^ (ℓ + 1) ≤ r ^ ℓ := by
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg hr_pos.le ℓ) hr_lt.le
      calc
        ‖qrpiPhiIter M σ w φ₀ (ℓ + 1) - φStar‖ ≤ C_φ * r ^ (ℓ + 1) := h1
        _ ≤ C_φ * r ^ ℓ := mul_le_mul_of_nonneg_left hr_pow hCφ_pos.le
    have hV_diff : regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ) - VStar =
        bellmanNormalInvOp M
          ((bellmanMatOp M).adjoint (qrpiPhiIter M σ w φ₀ ℓ - φStar)) := by
      have hV1 : regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ) =
          bellmanNormalInvOp M
            ((bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + qrpiPhiIter M σ w φ₀ ℓ) +
              ((1 - M.γ) / (σ : ℝ)) • initDistVec M) := rfl
      have hV2 : VStar = bellmanNormalInvOp M
          ((bellmanMatOp M).adjoint ((σ : ℝ)⁻¹ • w - costVec M + φStar) +
            ((1 - M.γ) / (σ : ℝ)) • initDistVec M) := rfl
      rw [hV1, hV2, ← ContinuousLinearMap.map_sub]
      congr 1
      rw [add_sub_add_right_eq_sub, ← ContinuousLinearMap.map_sub]
      congr 1
      abel
    have hV_bd : ‖regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ) - VStar‖ ≤ C_V * r ^ ℓ := by
      rw [hV_diff]
      have h1 :
          ‖bellmanNormalInvOp M ((bellmanMatOp M).adjoint (qrpiPhiIter M σ w φ₀ ℓ - φStar))‖ ≤
            ‖bellmanNormalInvOp M‖ * ‖(bellmanMatOp M).adjoint‖ *
              ‖qrpiPhiIter M σ w φ₀ ℓ - φStar‖ := by
        rw [mul_assoc]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      have h2 :
          ‖bellmanNormalInvOp M‖ * ‖(bellmanMatOp M).adjoint‖ *
              ‖qrpiPhiIter M σ w φ₀ ℓ - φStar‖ ≤
            ‖bellmanNormalInvOp M‖ * ‖(bellmanMatOp M).adjoint‖ * (C_φ * r ^ ℓ) :=
        mul_le_mul_of_nonneg_left (hφ_seq ℓ) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have h3 : ‖bellmanNormalInvOp M‖ * ‖(bellmanMatOp M).adjoint‖ * (C_φ * r ^ ℓ) ≤
          C_V * r ^ ℓ := by
        dsimp only [C_V]
        nlinarith [pow_nonneg hr_pos.le ℓ]
      exact h1.trans (h2.trans h3)
    have hd_bd :
        ‖regMdpPrimalFromDual M σ w (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ)) - dStar‖ ≤
          C_d * r ^ ℓ := by
      have hd_eq_v : dStar = regMdpPrimalFromDual M σ w VStar := hdStar_eq.symm
      rw [hd_eq_v]
      have h1 := norm_regMdpPrimalFromDual_sub_le M σ w
        (regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ)) VStar
      have h2 : (σ : ℝ) * ‖bellmanMatOp M‖ *
          ‖regMdpVMaximizer M σ w (qrpiPhiIter M σ w φ₀ ℓ) - VStar‖ ≤
            (σ : ℝ) * ‖bellmanMatOp M‖ * (C_V * r ^ ℓ) :=
        mul_le_mul_of_nonneg_left hV_bd (mul_nonneg σ.2 (norm_nonneg _))
      have h3 : (σ : ℝ) * ‖bellmanMatOp M‖ * (C_V * r ^ ℓ) ≤ C_d * r ^ ℓ := by
        dsimp only [C_d]
        nlinarith [pow_nonneg hr_pos.le ℓ]
      exact h1.trans (h2.trans h3)
    exact ⟨hφ_bd, hV_bd, hd_bd⟩
  have hdStar_min' : IsMinOn (regMdpPrimalObj M σ w) (occupancySet M) dStar := by
    change IsMinOn (regMdpPrimalObj M σ w) (occupancySet M)
      (TauCeti.proximalMap (cmdpPrimalF M) σ w)
    rw [← hdStar_eq]
    exact hdStar_min
  refine ⟨VStar, φStar, C_d, hCd_pos, C_V, hCV_pos, C_φ, hCφ_pos, r, ⟨hr_pos, hr_lt⟩,
    hdStar_min', hdStar_eq.symm, (mem_nonnegOrthant_iff φStar).mp hφStar.1, hκ_max, hrates, ?_,
    ?_, ?_⟩
  · exact tendsto_of_rate _ VStar hr_pos hr_lt fun ℓ ↦ (hrates ℓ).2.1
  · exact tendsto_of_rate _ φStar hr_pos hr_lt fun ℓ ↦ (hrates ℓ).1
  · exact tendsto_of_rate _ dStar hr_pos hr_lt fun ℓ ↦ (hrates ℓ).2.2

end MainConvergenceTheorem

section Witness

private def witnessMDP : TabularMDP (Fin 2) Unit where
  P := fun _ _ ↦ PMF.pure 0
  c := fun s _ ↦ (s : ℝ)
  γ := 1 / 2
  hγ_pos := by norm_num
  hγ_lt := by norm_num
  ρ := PMF.pure 0

/-- Non-vacuity witness on a concrete 2-state, 1-action `TabularMDP (Fin 2) Unit` verifying both
`qrpi_block_coordinate_ascent` and `prop_qrpi_convergence` without vacuous hypotheses. -/
theorem qrpiConvergence_witness :
    ∃ M : TabularMDP (Fin 2) Unit, ∃ σ : ℝ≥0, 0 < σ ∧
      ∃ w φ₀ : StateActionSpace (Fin 2) Unit,
        (∀ ℓ : ℕ,
          let (Vℓ1, φℓ1, dℓ1) := qrpiIter M σ w φ₀ ℓ
          IsMaxOn (fun V ↦ regMdpDualKappa M σ w V (qrpiPhiIter M σ w φ₀ ℓ)) Set.univ Vℓ1 ∧
            IsMaxOn (fun φ ↦ regMdpDualKappa M σ w Vℓ1 φ)
              {φ : StateActionSpace (Fin 2) Unit | ∀ sa, 0 ≤ φ.ofLp sa} φℓ1 ∧
            dℓ1 = regMdpLagrangianMinimizer M σ w Vℓ1 φℓ1 ∧ ⟪φℓ1, dℓ1⟫_ℝ = 0) ∧
        (let dStar := TauCeti.proximalMap (cmdpPrimalF M) σ w
          ∃ VStar : StateSpace (Fin 2), ∃ φStar : StateActionSpace (Fin 2) Unit,
            ∃ C_d > 0, ∃ C_V > 0, ∃ C_φ > 0, ∃ r ∈ Set.Ioo (0 : ℝ) 1,
              IsMinOn (regMdpPrimalObj M σ w) (occupancySet M) dStar ∧
              dStar = regMdpPrimalFromDual M σ w VStar ∧
              (∀ sa, 0 ≤ φStar.ofLp sa) ∧
              (∀ ℓ : ℕ,
                let (Vℓ1, φℓ1, dℓ1) := qrpiIter M σ w φ₀ ℓ
                ‖φℓ1 - φStar‖ ≤ C_φ * r ^ ℓ ∧
                  ‖Vℓ1 - VStar‖ ≤ C_V * r ^ ℓ ∧
                  ‖dℓ1 - dStar‖ ≤ C_d * r ^ ℓ) ∧
              Tendsto (fun ℓ ↦ (qrpiIter M σ w φ₀ ℓ).2.2) atTop (nhds dStar)) := by
  refine ⟨witnessMDP, 1, one_pos, 0, 0,
    fun ℓ ↦ qrpi_block_coordinate_ascent witnessMDP one_pos 0 0 ℓ,
    ?_⟩
  obtain ⟨VStar, φStar, C_d, hCd, C_V, hCV, C_φ, hCφ, r, hr, hmin, hd, hφ, _, hrates, _, _,
    htend⟩ :=
    prop_qrpi_convergence witnessMDP one_pos 0 0
  exact ⟨VStar, φStar, C_d, hCd, C_V, hCV, C_φ, hCφ, r, hr, hmin, hd, hφ, hrates, htend⟩

end Witness

end Papers.arxiv_2412_14002

end
end

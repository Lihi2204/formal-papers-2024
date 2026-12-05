module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brayan M. Shali, Henk J. van Waarde,
   "Towards a representer theorem for identification of passive systems", arXiv:2404.08297 (v1),
   https://arxiv.org/abs/2404.08297. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.RowCol
public import Papers.arxiv_2404_08297.NonnegativeRepresenter

/-!
# Semidefinite Programming Formulation and Schur-Complement LMI Equivalences

This module formalizes the finite-dimensional coordinate reduction, block-matrix representations,
Schur-complement linear matrix inequality (LMI) characterizations, and semidefinite programming
(SDP) reformulation for regularized identification of nonnegative input-output operators, proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_08297.conjCLM`, `Papers.arxiv_2404_08297.tupleIso`,
  `Papers.arxiv_2404_08297.pushKernel`,
  `Papers.arxiv_2404_08297.isMinOn_kernelNonnegCost_pushKernel_iff`: isometric reduction of
  `IsNonnegOp`, `nonnegCLMSet`, `IsSymmetricKernel`, `IsPosSemidefKernel`, `kernelColOp`, `gramOp`,
  `gramSqrt`, `kernelInputOutputOp`, and `kernelNonnegCost` from any finite-dimensional real
  Hilbert space `U` onto `EuclideanSpace ℝ (Fin m)` via `stdOrthonormalBasis ℝ U`.
* `Papers.arxiv_2404_08297.signalTupleEuclideanEquiv`,
  `Papers.arxiv_2404_08297.matrixToTupleCLM`, `Papers.arxiv_2404_08297.tupleCLMToMatrix`,
  `Papers.arxiv_2404_08297.mem_nonnegCLMSet_matrixToTupleCLM_iff`,
  `Papers.arxiv_2404_08297.kernelColMatrix`, `Papers.arxiv_2404_08297.gramMatrix`,
  `Papers.arxiv_2404_08297.gramSqrtMatrix`: isometric identification
  `SignalTuple n (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin m)`, mutual
  star-algebra and norm-preserving equivalences with `(Fin n × Fin m) × (Fin n × Fin m)` real
  matrices, characterization `M ∈ ℬ⁺((ℝᵐ)ⁿ) ↔ (M + Mᵀ).PosSemidef`, and matrix representations
  `K_i`, `K`, and `K^{1/2}`.
* `Papers.arxiv_2404_08297.sdpResidualBlock`, `Papers.arxiv_2404_08297.sdpDataFitBlock`,
  `Papers.arxiv_2404_08297.norm_sq_le_iff_posSemidef_sdpResidualBlock`,
  `Papers.arxiv_2404_08297.sdpOpNormBlock`,
  `Papers.arxiv_2404_08297.opNorm_matrixToTupleCLM_le_iff_posSemidef_sdpOpNormBlock`,
  `Papers.arxiv_2404_08297.sdpGramNormBlock`,
  `Papers.arxiv_2404_08297.posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_nonneg`,
  `Papers.arxiv_2404_08297.opNorm_gramSqrt_conj_le_iff_posSemidef_sdpGramNormBlock`:
  Schur-complement LMI equivalences for squared Euclidean residuals and operator norms, together
  with the `K^{1/2}`-free Gram congruence equivalence via orthogonal decomposition along
  `ker K^{1/2}`.
* `Papers.arxiv_2404_08297.sdpObjective`, `Papers.arxiv_2404_08297.sdpLiteralFeasibleSet`,
  `Papers.arxiv_2404_08297.sdpFeasibleSet`, `Papers.arxiv_2404_08297.sdpLift`,
  `Papers.arxiv_2404_08297.isMinOn_sdpObjective_sdpFeasibleSet_iff`,
  `Papers.arxiv_2404_08297.exists_isMinOn_sdpObjective_sdpFeasibleSet`,
  `Papers.arxiv_2404_08297.isMinOn_nonnegRegCost_of_isMinOn_sdpObjective_featureKernel`,
  `Papers.arxiv_2404_08297.sdpLiteralFeasibleSet_eq_sdpFeasibleSet_of_gramMatrix_ne_zero`,
  `Papers.arxiv_2404_08297.exists_sdpLiteralFeasibleSet_unbounded_of_gramMatrix_eq_zero`:
  SDP equivalence and unconditional attainment on `sdpFeasibleSet`, verbatim equivalence on
  `sdpLiteralFeasibleSet` whenever `K ≠ 0`, and unboundedness counterexample when `K = 0`.

## Source correspondence

* Section VI (`sec:computation`, `arXiv:2404.08297v1`, lines 525–530, equation (53)):
  `exists_linearIsometryEquiv_euclideanSpace`, `isMinOn_kernelNonnegCost_pushKernel_iff`,
  `signalTupleEuclideanEquiv`, `matrixToTupleCLM`, `tupleCLMToMatrix`,
  `mem_nonnegCLMSet_matrixToTupleCLM_iff`, `kernelColMatrix`, `gramMatrix`, `gramSqrtMatrix`.
* Section VI (lines 530–555, equations (54)–(58) / `eq:SDP_pi`, `eq:SDP_p0`, `eq:SDP_p0_re`):
  `sdpResidualBlock`, `sdpDataFitBlock`, `norm_sq_le_iff_posSemidef_sdpResidualBlock`,
  `sdpOpNormBlock`, `opNorm_matrixToTupleCLM_le_iff_posSemidef_sdpOpNormBlock`,
  `sdpGramNormBlock`, `exists_gramSqrtMatrix_mulVec_add_ker`,
  `posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_nonneg`,
  `nonneg_of_posSemidef_sdpGramNormBlock_of_ne_zero`,
  `opNorm_gramSqrt_conj_le_iff_posSemidef_sdpGramNormBlock`.
* Section VI (lines 557–564, Corollary 2 / `cor:semi`, display `eq:SDP`):
  `sdpObjective`, `sdpLiteralFeasibleSet`, `sdpFeasibleSet`, `sdpLift`,
  `kernelNonnegCost_le_sdpObjective_of_mem_sdpFeasibleSet`,
  `isMinOn_kernelNonnegCost_of_isMinOn_sdpObjective`,
  `isMinOn_sdpObjective_of_isMinOn_kernelNonnegCost`,
  `isMinOn_sdpObjective_sdpFeasibleSet_iff`, `exists_isMinOn_sdpObjective_sdpFeasibleSet`,
  `isMinOn_nonnegRegCost_of_isMinOn_sdpObjective_featureKernel`,
  `sdpLiteralFeasibleSet_eq_sdpFeasibleSet_of_gramMatrix_ne_zero`,
  `isMinOn_kernelNonnegCost_of_isMinOn_sdpLiteralFeasibleSet`,
  `exists_isMinOn_sdpObjective_sdpLiteralFeasibleSet_of_gramMatrix_ne_zero`.

## Formalization Notes

* In Section VI (`arXiv:2404.08297v1`, lines 538–564, equations (55)–(56) / `eq:SDP_p0`,
  `eq:SDP_p0_re` and Corollary 2 / `cor:semi`), the proof that `(55)` and `(56)` are equivalent
  cancels `p₀ (z₁ᵀ z₁ + z₂ᵀ z₂)` using `z₁ᵀ z₁ ≥ 0` and `z₂ᵀ z₂ ≥ 0`, which implicitly requires
  `0 ≤ p₀`. Whenever `gramMatrix k u ≠ 0`, `(56)` automatically forces `0 ≤ p₀`
  (`nonneg_of_posSemidef_sdpGramNormBlock_of_ne_zero`), so Corollary 2 holds verbatim on
  `sdpLiteralFeasibleSet`. However, in the degenerate case `gramMatrix k u = 0` (for example on
  `m = 1, n = 1` with `γ = 1`, bilinear kernel `k v₁ v₂ = ⟪v₁, v₂⟫_ℝ • id`, and `u 0 = y 0 = 0`),
  `sdpGramNormBlock p₀ 0 0 = 0` is positive semidefinite for arbitrarily negative `p₀ < 0`, making
  `sdpObjective 1` unbounded below on `sdpLiteralFeasibleSet` even though `M = 0` minimizes
  `kernelNonnegCost` (`exists_sdpLiteralFeasibleSet_unbounded_of_gramMatrix_eq_zero`). Both
  `sdpLiteralFeasibleSet` (valid whenever `K ≠ 0`) and `sdpFeasibleSet` (adding `0 ≤ p₀`, valid
  unconditionally for all symmetric positive semidefinite kernels) are formalized below.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_08297

/-! ### Isometric reduction from a finite-dimensional Hilbert space `U` to `ℝᵐ` -/

section IsometricReduction

/-- Canonical linear isometric equivalence between any finite-dimensional real Hilbert space `U`
and `EuclideanSpace ℝ (Fin (Module.finrank ℝ U))`. -/
def euclideanIso (U : Type*) [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [FiniteDimensional ℝ U] :
    U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ U)) :=
  (stdOrthonormalBasis ℝ U).repr

theorem exists_linearIsometryEquiv_euclideanSpace (U : Type*) [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [FiniteDimensional ℝ U] :
    ∃ (m : ℕ), Nonempty (U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)) :=
  ⟨Module.finrank ℝ U, ⟨euclideanIso U⟩⟩

section GeneralIso

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Coordinatewise `ℓ₂`-product linear isometry `SignalTuple n U ≃ₗᵢ[ℝ] SignalTuple n V` induced by
`e : U ≃ₗᵢ[ℝ] V`. -/
def tupleIso {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) : SignalTuple n U ≃ₗᵢ[ℝ] SignalTuple n V :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin n ↦ e

theorem tupleIso_def {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) :
    tupleIso (n := n) e = LinearIsometryEquiv.piLpCongrRight 2 fun _ : Fin n ↦ e := by rfl

@[simp, grind =]
theorem tupleIso_apply {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) (u : SignalTuple n U) (i : Fin n) :
    tupleIso e u i = e (u i) := by rfl

@[simp, grind =]
theorem tupleIso_symm {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) :
    (tupleIso (n := n) e).symm = tupleIso e.symm := by rfl

/-- Conjugation of a bounded linear operator `T : U →L[ℝ] U` along a linear isometry
`e : U ≃ₗᵢ[ℝ] V`. -/
def conjCLM (e : U ≃ₗᵢ[ℝ] V) (T : U →L[ℝ] U) : V →L[ℝ] V :=
  e.toLinearIsometry.toContinuousLinearMap.comp
    (T.comp e.symm.toLinearIsometry.toContinuousLinearMap)

theorem conjCLM_def (e : U ≃ₗᵢ[ℝ] V) (T : U →L[ℝ] U) :
    conjCLM e T =
      e.toLinearIsometry.toContinuousLinearMap.comp
        (T.comp e.symm.toLinearIsometry.toContinuousLinearMap) := by rfl

@[simp, grind =]
theorem conjCLM_apply (e : U ≃ₗᵢ[ℝ] V) (T : U →L[ℝ] U) (v : V) :
    conjCLM e T v = e (T (e.symm v)) := by simp [conjCLM_def]

@[simp]
theorem conjCLM_symm_conjCLM (e : U ≃ₗᵢ[ℝ] V) (T : U →L[ℝ] U) :
    conjCLM e.symm (conjCLM e T) = T := by ext u; simp

@[simp]
theorem conjCLM_conjCLM_symm (e : U ≃ₗᵢ[ℝ] V) (S : V →L[ℝ] V) :
    conjCLM e (conjCLM e.symm S) = S := by ext v; simp

theorem conjCLM_comp (e : U ≃ₗᵢ[ℝ] V) (T₁ T₂ : U →L[ℝ] U) :
    conjCLM e (T₁.comp T₂) = (conjCLM e T₁).comp (conjCLM e T₂) := by ext v; simp

theorem norm_conjCLM (e : U ≃ₗᵢ[ℝ] V) (T : U →L[ℝ] U) : ‖conjCLM e T‖ = ‖T‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg T) fun v ↦ ?_
    rw [conjCLM_apply, e.norm_map]
    exact (T.le_opNorm _).trans_eq (by rw [e.symm.norm_map])
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (conjCLM e T)) fun u ↦ ?_
    calc ‖T u‖ = ‖conjCLM e T (e u)‖ := by simp
      _ ≤ ‖conjCLM e T‖ * ‖u‖ := ((conjCLM e T).le_opNorm (e u)).trans_eq (by rw [e.norm_map])

theorem isNonnegOp_conj_iff (e : U ≃ₗᵢ[ℝ] V) {G : U → U} :
    IsNonnegOp (fun v : V ↦ e (G (e.symm v))) ↔ IsNonnegOp G := by
  rw [isNonnegOp_iff, isNonnegOp_iff]
  refine ⟨fun h u ↦ ?_, fun h v ↦ ?_⟩
  · have hu := h (e u); rwa [e.symm_apply_apply, e.inner_map_map] at hu
  · calc (0 : ℝ) ≤ ⟪G (e.symm v), e.symm v⟫_ℝ := h (e.symm v)
      _ = ⟪e (G (e.symm v)), v⟫_ℝ := by rw [← e.inner_map_map, e.apply_symm_apply]

theorem mem_nonnegCLMSet_conjCLM_iff (e : U ≃ₗᵢ[ℝ] V) {T : U →L[ℝ] U} :
    conjCLM e T ∈ nonnegCLMSet V ↔ T ∈ nonnegCLMSet U := by
  rw [mem_nonnegCLMSet_iff, mem_nonnegCLMSet_iff,
    show (conjCLM e T : V → V) = fun v : V ↦ e (T (e.symm v)) from funext (conjCLM_apply e T)]
  exact isNonnegOp_conj_iff e

private theorem adjoint_linearIsometryEquiv_toCLM [CompleteSpace U] [CompleteSpace V]
    (e : U ≃ₗᵢ[ℝ] V) :
    e.toLinearIsometry.toContinuousLinearMap.adjoint =
      e.symm.toLinearIsometry.toContinuousLinearMap := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  change ⟪v, e u⟫_ℝ = ⟪e.symm v, u⟫_ℝ
  rw [← e.inner_map_map (e.symm v) u, e.apply_symm_apply]

theorem adjoint_conjCLM [CompleteSpace U] [CompleteSpace V] (e : U ≃ₗᵢ[ℝ] V) (T : U →L[ℝ] U) :
    (conjCLM e T).adjoint = conjCLM e T.adjoint := by
  rw [conjCLM_def, conjCLM_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_linearIsometryEquiv_toCLM,
    adjoint_linearIsometryEquiv_toCLM, LinearIsometryEquiv.symm_symm,
    ContinuousLinearMap.comp_assoc]

theorem isPositive_conjCLM_iff [CompleteSpace U] [CompleteSpace V]
    (e : U ≃ₗᵢ[ℝ] V) {T : U →L[ℝ] U} : (conjCLM e T).IsPositive ↔ T.IsPositive := by
  rw [ContinuousLinearMap.isPositive_iff', ContinuousLinearMap.isPositive_iff']
  have hSA : IsSelfAdjoint (conjCLM e T) ↔ IsSelfAdjoint T := by
    rw [IsSelfAdjoint, IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.star_eq_adjoint, adjoint_conjCLM]
    exact ⟨fun h ↦ by simpa using congr_arg (conjCLM e.symm) h, fun h ↦ congr_arg (conjCLM e) h⟩
  rw [hSA]
  refine and_congr_right fun _ ↦ ⟨fun h u ↦ RCLike.nonneg_iff.mpr ⟨?_, rfl⟩,
    fun h v ↦ RCLike.nonneg_iff.mpr ⟨?_, rfl⟩⟩
  · have hu := (RCLike.nonneg_iff.mp (h (e u))).1
    simpa only [RCLike.re_to_real, conjCLM_apply, e.symm_apply_apply, e.inner_map_map] using hu
  · have hv := (RCLike.nonneg_iff.mp (h (e.symm v))).1
    simp only [RCLike.re_to_real] at hv ⊢
    calc (0 : ℝ) ≤ ⟪T (e.symm v), e.symm v⟫_ℝ := hv
      _ = ⟪conjCLM e T v, v⟫_ℝ := by
          rw [conjCLM_apply, ← e.inner_map_map _ (e.symm v), e.apply_symm_apply]

/-- Pushforward of an operator-valued kernel `k : U → U → (U →L[ℝ] U)` along `e : U ≃ₗᵢ[ℝ] V`. -/
def pushKernel (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U)) (x y : V) : V →L[ℝ] V :=
  conjCLM e (k (e.symm x) (e.symm y))

theorem pushKernel_def (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U)) (x y : V) :
    pushKernel e k x y = conjCLM e (k (e.symm x) (e.symm y)) := by rfl

@[simp, grind =]
theorem pushKernel_apply (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U)) (x y z : V) :
    pushKernel e k x y z = e (k (e.symm x) (e.symm y) (e.symm z)) := by simp [pushKernel_def]

theorem gramOp_pushKernel {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U)) (u : Fin n → U) :
    gramOp (pushKernel e k) (fun i ↦ e (u i)) = conjCLM (tupleIso e) (gramOp k u) := by
  refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_; simp [gramOp_apply, map_sum]

theorem kernelColOp_pushKernel {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U))
    (u : Fin n → U) (x : V) :
    kernelColOp (pushKernel e k) (fun i ↦ e (u i)) x =
      (tupleIso e).toLinearIsometry.toContinuousLinearMap.comp
        ((kernelColOp k u (e.symm x)).comp e.symm.toLinearIsometry.toContinuousLinearMap) := by
  refine ContinuousLinearMap.ext fun z ↦ PiLp.ext fun i ↦ ?_; simp [kernelColOp_apply]

end GeneralIso

section CompleteIso

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem isSymmetricKernel_pushKernel_iff (e : U ≃ₗᵢ[ℝ] V) {k : U → U → (U →L[ℝ] U)} :
    IsSymmetricKernel (pushKernel e k) ↔ IsSymmetricKernel k := by
  rw [isSymmetricKernel_iff, isSymmetricKernel_iff]
  refine ⟨fun h u v ↦ ?_, fun h x y ↦ by rw [pushKernel_def, pushKernel_def, adjoint_conjCLM, h]⟩
  have huv := h (e u) (e v)
  rw [pushKernel_def, pushKernel_def, adjoint_conjCLM, e.symm_apply_apply,
    e.symm_apply_apply] at huv
  simpa using congr_arg (conjCLM e.symm) huv

omit [CompleteSpace U] [CompleteSpace V] in
theorem isPosSemidefKernel_pushKernel_iff (e : U ≃ₗᵢ[ℝ] V) {k : U → U → (U →L[ℝ] U)} :
    IsPosSemidefKernel (pushKernel e k) ↔ IsPosSemidefKernel k := by
  rw [isPosSemidefKernel_iff, isPosSemidefKernel_iff]
  refine ⟨fun h n u v ↦ by simpa [e.inner_map_map] using h n (fun i ↦ e (u i)) (fun i ↦ e (v i)),
    fun h n x y ↦ ?_⟩
  have hy := h n (fun i ↦ e.symm (x i)) (fun i ↦ e.symm (y i))
  have hsum : (∑ i : Fin n, ∑ j : Fin n,
      ⟪e.symm (y i), k (e.symm (x i)) (e.symm (x j)) (e.symm (y j))⟫_ℝ) =
      ∑ i : Fin n, ∑ j : Fin n, ⟪y i, pushKernel e k (x i) (x j) (y j)⟫_ℝ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [pushKernel_apply, ← e.inner_map_map (e.symm (y i)), e.apply_symm_apply]
  rwa [hsum] at hy

theorem adjoint_kernelColOp_pushKernel {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U))
    (u : Fin n → U) (x : V) :
    (kernelColOp (pushKernel e k) (fun i ↦ e (u i)) x).adjoint =
      e.toLinearIsometry.toContinuousLinearMap.comp
        ((kernelColOp k u (e.symm x)).adjoint.comp
          (tupleIso e).symm.toLinearIsometry.toContinuousLinearMap) := by
  rw [kernelColOp_pushKernel, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_linearIsometryEquiv_toCLM,
    adjoint_linearIsometryEquiv_toCLM, LinearIsometryEquiv.symm_symm,
    ContinuousLinearMap.comp_assoc]

theorem gramSqrt_pushKernel {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k) (u : Fin n → U) :
    gramSqrt (pushKernel e k) (fun i ↦ e (u i)) = conjCLM (tupleIso e) (gramSqrt k u) := by
  symm
  refine (eq_gramSqrt_iff ((isSymmetricKernel_pushKernel_iff e).mpr hk_sym)
    ((isPosSemidefKernel_pushKernel_iff e).mpr hk_psd) (fun i ↦ e (u i))).mpr
    ⟨(isPositive_conjCLM_iff (tupleIso e)).mpr (isPositive_gramSqrt k u), ?_⟩
  rw [← conjCLM_comp, gramSqrt_comp_self hk_sym hk_psd u, gramOp_pushKernel]

theorem kernelInputOutputOp_pushKernel {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) (k : U → U → (U →L[ℝ] U))
    (u : Fin n → U) (M : SignalTuple n U →L[ℝ] SignalTuple n U) (x : V) :
    kernelInputOutputOp (pushKernel e k) (fun i ↦ e (u i)) (conjCLM (tupleIso e) M) x =
      e (kernelInputOutputOp k u M (e.symm x)) := by
  rw [kernelInputOutputOp_apply, kernelInputOutputOp_apply, adjoint_kernelColOp_pushKernel,
    kernelColOp_pushKernel]
  simp [conjCLM_apply, -tupleIso_symm]

theorem kernelNonnegCost_pushKernel {n : ℕ} (e : U ≃ₗᵢ[ℝ] V) {k : U → U → (U →L[ℝ] U)}
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → U) (γ : ℝ) (M : SignalTuple n U →L[ℝ] SignalTuple n U) :
    kernelNonnegCost (pushKernel e k) (fun i ↦ e (u i)) (fun i ↦ e (y i)) γ
        (conjCLM (tupleIso e) M) = kernelNonnegCost k u y γ M := by
  rw [kernelNonnegCost_eq_dataMisfit_add, kernelNonnegCost_eq_dataMisfit_add,
    gramSqrt_pushKernel e hk_sym hk_psd u, ← conjCLM_comp, ← conjCLM_comp,
    norm_conjCLM (tupleIso e)]
  congr 1; rw [dataMisfit_apply, dataMisfit_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [kernelInputOutputOp_pushKernel, e.symm_apply_apply, ← map_sub, e.norm_map]

/-- Isometric reduction of the kernel optimization problem: for any linear isometry `e : U ≃ₗᵢ[ℝ] V`
(in particular `e : U ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin m)` when `U` is finite-dimensional), `M`
minimizes `kernelNonnegCost` on `nonnegCLMSet (SignalTuple n U)` if and only if
`conjCLM (tupleIso e) M` minimizes the pushed-forward `kernelNonnegCost` on
`nonnegCLMSet (SignalTuple n V)`. -/
theorem isMinOn_kernelNonnegCost_pushKernel_iff {n : ℕ} (e : U ≃ₗᵢ[ℝ] V)
    {k : U → U → (U →L[ℝ] U)} (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → U) (γ : ℝ) {M : SignalTuple n U →L[ℝ] SignalTuple n U} :
    IsMinOn (kernelNonnegCost (pushKernel e k) (fun i ↦ e (u i)) (fun i ↦ e (y i)) γ)
        (nonnegCLMSet (SignalTuple n V)) (conjCLM (tupleIso e) M) ↔
      IsMinOn (kernelNonnegCost k u y γ) (nonnegCLMSet (SignalTuple n U)) M := by
  constructor
  · intro hmin M' hM'
    have hle := hmin ((mem_nonnegCLMSet_conjCLM_iff (tupleIso e)).mpr hM')
    change kernelNonnegCost (pushKernel e k) _ _ γ (conjCLM (tupleIso e) M) ≤
      kernelNonnegCost (pushKernel e k) _ _ γ (conjCLM (tupleIso e) M') at hle
    rwa [kernelNonnegCost_pushKernel e hk_sym hk_psd,
      kernelNonnegCost_pushKernel e hk_sym hk_psd] at hle
  · intro hmin N hN
    set M' := conjCLM (tupleIso e).symm N
    have hN_eq : N = conjCLM (tupleIso e) M' := (conjCLM_conjCLM_symm (tupleIso e) N).symm
    have hM'_mem : M' ∈ nonnegCLMSet (SignalTuple n U) := by
      rwa [hN_eq, mem_nonnegCLMSet_conjCLM_iff] at hN
    change kernelNonnegCost (pushKernel e k) _ _ γ (conjCLM (tupleIso e) M) ≤
      kernelNonnegCost (pushKernel e k) _ _ γ N
    rw [hN_eq, kernelNonnegCost_pushKernel e hk_sym hk_psd,
      kernelNonnegCost_pushKernel e hk_sym hk_psd]
    exact hmin hM'_mem

end CompleteIso

end IsometricReduction

/-! ### Block-coordinate isometry `(ℝᵐ)ⁿ ≃ₗᵢ[ℝ] ℝ^{n × m}` and matrix representations -/

section MatrixRepresentation

/-- Block-coordinate linear isometry identifying `SignalTuple n (EuclideanSpace ℝ (Fin m))` with
`EuclideanSpace ℝ (Fin n × Fin m)`. -/
def signalTupleEuclideanEquiv (n m : ℕ) :
    SignalTuple n (EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n × Fin m) :=
  (LinearIsometryEquiv.piLpCurry ℝ 2 (fun (_ : Fin n) (_ : Fin m) ↦ ℝ)).symm.trans
    (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Equiv.sigmaEquivProd (Fin n) (Fin m)))

section FixedDims

variable {n m : ℕ}

@[simp, grind =]
theorem signalTupleEuclideanEquiv_apply
    (u : SignalTuple n (EuclideanSpace ℝ (Fin m))) (ij : Fin n × Fin m) :
    signalTupleEuclideanEquiv n m u ij = u ij.1 ij.2 := by rfl

@[simp, grind =]
theorem signalTupleEuclideanEquiv_symm_apply
    (v : EuclideanSpace ℝ (Fin n × Fin m)) (i : Fin n) (j : Fin m) :
    (signalTupleEuclideanEquiv n m).symm v i j = v (i, j) := by rfl

/-- Bounded linear operator on `SignalTuple n (EuclideanSpace ℝ (Fin m))` represented by a matrix
`M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ`. -/
def matrixToTupleCLM (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ] SignalTuple n (EuclideanSpace ℝ (Fin m)) :=
  conjCLM (signalTupleEuclideanEquiv n m).symm
    (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) M)

theorem matrixToTupleCLM_def (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    matrixToTupleCLM M =
      conjCLM (signalTupleEuclideanEquiv n m).symm
        (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) M) := by rfl

/-- Matrix in `Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ` representing a bounded linear operator `T`
on `SignalTuple n (EuclideanSpace ℝ (Fin m))`. -/
def tupleCLMToMatrix (T : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ)).symm
    (conjCLM (signalTupleEuclideanEquiv n m) T)

theorem tupleCLMToMatrix_def (T : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) : tupleCLMToMatrix T =
      (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ)).symm
        (conjCLM (signalTupleEuclideanEquiv n m) T) := by rfl

@[simp, grind =]
theorem tupleCLMToMatrix_matrixToTupleCLM (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    tupleCLMToMatrix (matrixToTupleCLM M) = M := by
  simp [tupleCLMToMatrix_def, matrixToTupleCLM_def]

@[simp, grind =]
theorem matrixToTupleCLM_tupleCLMToMatrix (T : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    matrixToTupleCLM (tupleCLMToMatrix T) = T := by
  simp [tupleCLMToMatrix_def, matrixToTupleCLM_def]

@[simp]
theorem ofLp_signalTupleEuclideanEquiv_matrixToTupleCLM
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (u : SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    (signalTupleEuclideanEquiv n m (matrixToTupleCLM M u)).ofLp =
      M *ᵥ (signalTupleEuclideanEquiv n m u).ofLp := by simp [matrixToTupleCLM_def]

@[simp]
theorem matrixToTupleCLM_zero :
    matrixToTupleCLM (0 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) = 0 := by
  ext u i j; simp [matrixToTupleCLM_def]

@[simp]
theorem matrixToTupleCLM_one :
    matrixToTupleCLM (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) = 1 := by
  ext u i j; simp [matrixToTupleCLM_def]

theorem matrixToTupleCLM_add (M N : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    matrixToTupleCLM (M + N) = matrixToTupleCLM M + matrixToTupleCLM N := by
  ext u i j; simp [matrixToTupleCLM_def]

theorem matrixToTupleCLM_smul (c : ℝ) (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    matrixToTupleCLM (c • M) = c • matrixToTupleCLM M := by ext u i j; simp [matrixToTupleCLM_def]

theorem matrixToTupleCLM_mul (M N : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    matrixToTupleCLM (M * N) = (matrixToTupleCLM M).comp (matrixToTupleCLM N) := by
  rw [matrixToTupleCLM_def, map_mul, ContinuousLinearMap.mul_def, conjCLM_comp]; rfl

@[simp]
theorem adjoint_matrixToTupleCLM (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    (matrixToTupleCLM M).adjoint = matrixToTupleCLM Mᵀ := by
  have hstar : (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) M).adjoint =
      Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) Mᵀ := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]; rfl
  rw [matrixToTupleCLM_def, adjoint_conjCLM, hstar, ← matrixToTupleCLM_def]

@[simp]
theorem tupleCLMToMatrix_zero : tupleCLMToMatrix
    (0 : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SignalTuple n (EuclideanSpace ℝ (Fin m))) = 0 := by
  rw [← matrixToTupleCLM_zero, tupleCLMToMatrix_matrixToTupleCLM]

@[simp]
theorem tupleCLMToMatrix_one : tupleCLMToMatrix
    (1 : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SignalTuple n (EuclideanSpace ℝ (Fin m))) = 1 := by
  rw [← matrixToTupleCLM_one, tupleCLMToMatrix_matrixToTupleCLM]

theorem tupleCLMToMatrix_add (T S : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    tupleCLMToMatrix (T + S) = tupleCLMToMatrix T + tupleCLMToMatrix S := by
  nth_rw 1 [← matrixToTupleCLM_tupleCLMToMatrix T, ← matrixToTupleCLM_tupleCLMToMatrix S]
  rw [← matrixToTupleCLM_add, tupleCLMToMatrix_matrixToTupleCLM]

theorem tupleCLMToMatrix_smul (c : ℝ) (T : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    tupleCLMToMatrix (c • T) = c • tupleCLMToMatrix T := by
  nth_rw 1 [← matrixToTupleCLM_tupleCLMToMatrix T]
  rw [← matrixToTupleCLM_smul, tupleCLMToMatrix_matrixToTupleCLM]

theorem tupleCLMToMatrix_comp (T S : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    tupleCLMToMatrix (T.comp S) = tupleCLMToMatrix T * tupleCLMToMatrix S := by
  nth_rw 1 [← matrixToTupleCLM_tupleCLMToMatrix T, ← matrixToTupleCLM_tupleCLMToMatrix S]
  rw [← matrixToTupleCLM_mul, tupleCLMToMatrix_matrixToTupleCLM]

@[simp]
theorem tupleCLMToMatrix_adjoint (T : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    tupleCLMToMatrix T.adjoint = (tupleCLMToMatrix T)ᵀ := by
  nth_rw 1 [← matrixToTupleCLM_tupleCLMToMatrix T]
  rw [adjoint_matrixToTupleCLM, tupleCLMToMatrix_matrixToTupleCLM]

theorem norm_matrixToTupleCLM (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    ‖matrixToTupleCLM M‖ = ‖Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) M‖ :=
  norm_conjCLM (signalTupleEuclideanEquiv n m).symm
    (Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) M)

theorem inner_matrixToTupleCLM (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (u v : SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    ⟪matrixToTupleCLM M u, v⟫_ℝ =
      (signalTupleEuclideanEquiv n m v).ofLp ⬝ᵥ
        (M *ᵥ (signalTupleEuclideanEquiv n m u).ofLp) := by
  rw [real_inner_comm, ← (signalTupleEuclideanEquiv n m).inner_map_map,
    show signalTupleEuclideanEquiv n m (matrixToTupleCLM M u) =
      Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) M (signalTupleEuclideanEquiv n m u)
      by simp [matrixToTupleCLM_def],
    Matrix.inner_toEuclideanCLM]

theorem isPositive_matrixToTupleCLM_iff {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} :
    (matrixToTupleCLM M).IsPositive ↔ M.PosSemidef := by
  rw [ContinuousLinearMap.isPositive_iff', Matrix.posSemidef_iff_dotProduct_mulVec]
  have hSA : IsSelfAdjoint (matrixToTupleCLM M) ↔ M.IsHermitian := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_matrixToTupleCLM,
      Matrix.IsHermitian]
    exact ⟨fun h ↦ by simpa using congr_arg tupleCLMToMatrix h,
      fun h ↦ congr_arg matrixToTupleCLM h⟩
  rw [hSA]
  refine and_congr_right fun _ ↦ ⟨fun h x ↦ ?_, fun h u ↦ RCLike.nonneg_iff.mpr
    ⟨by rw [RCLike.re_to_real, inner_matrixToTupleCLM]; exact h _, rfl⟩⟩
  let u := (signalTupleEuclideanEquiv n m).symm (WithLp.toLp 2 x)
  have hu := (RCLike.nonneg_iff.mp (h u)).1
  rwa [RCLike.re_to_real, inner_matrixToTupleCLM,
    show (signalTupleEuclideanEquiv n m u).ofLp = x by simp [u]] at hu

/-- A matrix `M` represents an operator in `nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))`
if and only if its symmetric part `M + Mᵀ` is positive semidefinite. -/
theorem mem_nonnegCLMSet_matrixToTupleCLM_iff {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} :
    matrixToTupleCLM M ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m))) ↔
      (M + Mᵀ).PosSemidef := by
  rw [mem_nonnegCLMSet_iff, isNonnegOp_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hquad : ∀ x : Fin n × Fin m → ℝ,
      star x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x)) := fun x ↦ by
    change x ⬝ᵥ ((M + Mᵀ) *ᵥ x) = 2 * (x ⬝ᵥ (M *ᵥ x))
    rw [Matrix.add_mulVec, dotProduct_add,
      show x ⬝ᵥ (Mᵀ *ᵥ x) = x ⬝ᵥ (M *ᵥ x) by
        rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm], two_mul]
  refine ⟨fun h ↦ ⟨Matrix.isHermitian_add_transpose_self M, fun x ↦ ?_⟩, fun ⟨_, h⟩ u ↦ ?_⟩
  · let u := (signalTupleEuclideanEquiv n m).symm (WithLp.toLp 2 x)
    have hu := h u
    rw [inner_matrixToTupleCLM, show (signalTupleEuclideanEquiv n m u).ofLp = x by simp [u]] at hu
    rw [hquad]; linarith
  · have hx := h (signalTupleEuclideanEquiv n m u).ofLp
    rw [inner_matrixToTupleCLM]; rw [hquad] at hx; linarith

/-- Dual characterization: `T ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))` if and only
if `tupleCLMToMatrix T + (tupleCLMToMatrix T)ᵀ` is positive semidefinite. -/
theorem tupleCLMToMatrix_add_transpose_posSemidef_iff
    {T : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SignalTuple n (EuclideanSpace ℝ (Fin m))} :
    (tupleCLMToMatrix T + (tupleCLMToMatrix T)ᵀ).PosSemidef ↔
      T ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m))) := by
  rw [← mem_nonnegCLMSet_matrixToTupleCLM_iff, matrixToTupleCLM_tupleCLMToMatrix]

section KernelExplicit

variable (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
  (u : Fin n → EuclideanSpace ℝ (Fin m))

/-- Block-column matrix `K_i : Matrix (Fin n × Fin m) (Fin m) ℝ` representing the sample kernel
column operator `kernelColOp k u (u i)`. -/
def kernelColMatrix (i : Fin n) : Matrix (Fin n × Fin m) (Fin m) ℝ :=
  Matrix.of fun ij l ↦ k (u ij.1) (u i) (EuclideanSpace.single l 1) ij.2

theorem kernelColMatrix_def (i : Fin n) :
    kernelColMatrix k u i =
      Matrix.of fun ij l ↦ k (u ij.1) (u i) (EuclideanSpace.single l 1) ij.2 := by rfl

@[simp, grind =]
theorem kernelColMatrix_apply (i : Fin n) (ij : Fin n × Fin m) (l : Fin m) :
    kernelColMatrix k u i ij l = k (u ij.1) (u i) (EuclideanSpace.single l 1) ij.2 := by rfl

theorem kernelColMatrix_mulVec (i : Fin n) (x : EuclideanSpace ℝ (Fin m)) :
    kernelColMatrix k u i *ᵥ x.ofLp =
      (signalTupleEuclideanEquiv n m (kernelColOp k u (u i) x)).ofLp := by
  ext ij
  simp only [Matrix.mulVec, dotProduct, kernelColMatrix_apply,
    signalTupleEuclideanEquiv_apply, kernelColOp_apply]
  have hx : x = ∑ l : Fin m, x l • EuclideanSpace.single l (1 : ℝ) := by
    simpa using ((EuclideanSpace.basisFun (Fin m) ℝ).sum_repr x).symm
  conv_rhs => rw [hx, map_sum]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem transpose_kernelColMatrix_mulVec (i : Fin n) (w : EuclideanSpace ℝ (Fin n × Fin m)) :
    (kernelColMatrix k u i)ᵀ *ᵥ w.ofLp =
      ((kernelColOp k u (u i)).adjoint ((signalTupleEuclideanEquiv n m).symm w)).ofLp := by
  suffices WithLp.toLp 2 ((kernelColMatrix k u i)ᵀ *ᵥ w.ofLp) =
      (kernelColOp k u (u i)).adjoint ((signalTupleEuclideanEquiv n m).symm w) by
    exact congr_arg WithLp.ofLp this
  refine ext_inner_right ℝ fun x ↦ ?_
  calc ⟪WithLp.toLp 2 ((kernelColMatrix k u i)ᵀ *ᵥ w.ofLp), x⟫_ℝ
      = x.ofLp ⬝ᵥ ((kernelColMatrix k u i)ᵀ *ᵥ w.ofLp) := by
          rw [EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_toLp]; rfl
    _ = w.ofLp ⬝ᵥ (kernelColMatrix k u i *ᵥ x.ofLp) := by
          rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    _ = ⟪(signalTupleEuclideanEquiv n m).symm w, kernelColOp k u (u i) x⟫_ℝ := by
          rw [kernelColMatrix_mulVec, dotProduct_comm, ← show star w.ofLp = w.ofLp from rfl,
            ← EuclideanSpace.inner_eq_star_dotProduct,
            ← (signalTupleEuclideanEquiv n m).inner_map_map,
            LinearIsometryEquiv.apply_symm_apply]
    _ = ⟪(kernelColOp k u (u i)).adjoint ((signalTupleEuclideanEquiv n m).symm w), x⟫_ℝ :=
          (ContinuousLinearMap.adjoint_inner_left _ _ _).symm

/-- Matrix representation `K : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ` of `gramOp k u`. -/
def gramMatrix : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := tupleCLMToMatrix (gramOp k u)

theorem gramMatrix_def : gramMatrix k u = tupleCLMToMatrix (gramOp k u) := by rfl

@[simp]
theorem matrixToTupleCLM_gramMatrix : matrixToTupleCLM (gramMatrix k u) = gramOp k u :=
  matrixToTupleCLM_tupleCLMToMatrix (gramOp k u)

/-- Matrix representation `K^{1/2} : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ` of `gramSqrt k u`. -/
def gramSqrtMatrix : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ := tupleCLMToMatrix (gramSqrt k u)

theorem gramSqrtMatrix_def : gramSqrtMatrix k u = tupleCLMToMatrix (gramSqrt k u) := by rfl

@[simp]
theorem matrixToTupleCLM_gramSqrtMatrix : matrixToTupleCLM (gramSqrtMatrix k u) = gramSqrt k u :=
  matrixToTupleCLM_tupleCLMToMatrix (gramSqrt k u)

theorem posSemidef_gramSqrtMatrix : (gramSqrtMatrix k u).PosSemidef := by
  rw [← isPositive_matrixToTupleCLM_iff, matrixToTupleCLM_gramSqrtMatrix]
  exact isPositive_gramSqrt k u

@[simp]
theorem transpose_gramSqrtMatrix : (gramSqrtMatrix k u)ᵀ = gramSqrtMatrix k u := by
  rw [gramSqrtMatrix_def, ← tupleCLMToMatrix_adjoint, adjoint_gramSqrt]

/-- Matrix coordinate formula for the `i`-th residual `K_i* M (K_i u_i) - y_i`. -/
theorem ofLp_residual_matrixToTupleCLM (y : Fin n → EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (i : Fin n) :
    ((kernelColOp k u (u i)).adjoint (matrixToTupleCLM M (kernelColOp k u (u i) (u i))) -
        y i).ofLp =
      (kernelColMatrix k u i)ᵀ *ᵥ (M *ᵥ (kernelColMatrix k u i *ᵥ (u i).ofLp)) - (y i).ofLp := by
  rw [WithLp.ofLp_sub]; congr 1
  set w := signalTupleEuclideanEquiv n m (matrixToTupleCLM M (kernelColOp k u (u i) (u i)))
  have hw_symm : (signalTupleEuclideanEquiv n m).symm w =
      matrixToTupleCLM M (kernelColOp k u (u i) (u i)) :=
    (signalTupleEuclideanEquiv n m).symm_apply_apply _
  have hw_ofLp : w.ofLp = M *ᵥ (kernelColMatrix k u i *ᵥ (u i).ofLp) := by
    rw [ofLp_signalTupleEuclideanEquiv_matrixToTupleCLM, kernelColMatrix_mulVec]
  rw [← hw_symm, ← transpose_kernelColMatrix_mulVec, hw_ofLp]

/-- Operator-norm identity `‖K^{1/2} M K^{1/2}‖ = ‖matrixToTupleCLM (K^{1/2} M K^{1/2})‖`. -/
theorem opNorm_gramSqrt_conj_matrixToTupleCLM (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    ‖(gramSqrt k u).comp ((matrixToTupleCLM M).comp (gramSqrt k u))‖ =
      ‖matrixToTupleCLM (gramSqrtMatrix k u * M * gramSqrtMatrix k u)‖ := by
  rw [Matrix.mul_assoc, matrixToTupleCLM_mul, matrixToTupleCLM_mul,
    matrixToTupleCLM_gramSqrtMatrix]

end KernelExplicit

section KernelImplicit

variable {k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}

theorem posSemidef_gramMatrix (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) : (gramMatrix k u).PosSemidef := by
  rw [← isPositive_matrixToTupleCLM_iff, matrixToTupleCLM_gramMatrix]
  exact isPositive_gramOp hk_sym hk_psd u

theorem transpose_gramMatrix (hk_sym : IsSymmetricKernel k)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) : (gramMatrix k u)ᵀ = gramMatrix k u := by
  rw [gramMatrix_def, ← tupleCLMToMatrix_adjoint,
    (isSelfAdjoint_gramOp_of_isSymmetricKernel hk_sym u).adjoint_eq]

theorem gramSqrtMatrix_mul_self (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) :
    gramSqrtMatrix k u * gramSqrtMatrix k u = gramMatrix k u := by
  rw [gramSqrtMatrix_def, ← tupleCLMToMatrix_comp, gramSqrt_comp_self hk_sym hk_psd u,
    gramMatrix_def]

end KernelImplicit

end FixedDims

end MatrixRepresentation

/-! ### Schur-complement LMI characterizations for squared norms and operator norms -/

section SchurLMI

/-- Bordered `(m + 1) × (m + 1)` symmetric block matrix `[I, r; rᵀ, p_i]` encoding the squared
Euclidean norm bound `‖r‖₂² ≤ p_i`. -/
def sdpResidualBlock {m : ℕ} (r : Fin m → ℝ) (p_i : ℝ) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  Matrix.fromBlocks 1 (Matrix.replicateCol Unit r) (Matrix.replicateRow Unit r)
    (Matrix.of fun _ _ : Unit ↦ p_i)

theorem sdpResidualBlock_def {m : ℕ} (r : Fin m → ℝ) (p_i : ℝ) :
    sdpResidualBlock r p_i =
      Matrix.fromBlocks 1 (Matrix.replicateCol Unit r) (Matrix.replicateRow Unit r)
        (Matrix.of fun _ _ : Unit ↦ p_i) := by rfl

/-- Sample data-fit LMI block `[I, K_iᵀ M K_i u_i - y_i; u_iᵀ K_iᵀ Mᵀ K_i - y_iᵀ, p_i]`. -/
def sdpDataFitBlock {n m : ℕ}
    (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (u y : Fin n → EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (p : Fin n → ℝ) (i : Fin n) :
    Matrix (Fin m ⊕ Unit) (Fin m ⊕ Unit) ℝ :=
  sdpResidualBlock
    (((kernelColMatrix k u i)ᵀ * M * kernelColMatrix k u i) *ᵥ (u i).ofLp - (y i).ofLp) (p i)

theorem sdpDataFitBlock_def {n m : ℕ}
    (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (u y : Fin n → EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (p : Fin n → ℝ) (i : Fin n) :
    sdpDataFitBlock k u y M p i =
      sdpResidualBlock
        (((kernelColMatrix k u i)ᵀ * M * kernelColMatrix k u i) *ᵥ (u i).ofLp - (y i).ofLp)
        (p i) := by rfl

/-- The lower-left row block of `sdpDataFitBlock` equals `u_iᵀ K_iᵀ Mᵀ K_i - y_iᵀ`. -/
theorem toBlocks₂₁_sdpDataFitBlock {n m : ℕ}
    (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (u y : Fin n → EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (p : Fin n → ℝ) (i : Fin n) :
    (sdpDataFitBlock k u y M p i).toBlocks₂₁ =
      Matrix.replicateRow Unit
        ((u i).ofLp ᵥ* ((kernelColMatrix k u i)ᵀ * Mᵀ * kernelColMatrix k u i) -
          (y i).ofLp) := by
  rw [sdpDataFitBlock_def, sdpResidualBlock_def, Matrix.toBlocks_fromBlocks₂₁]; congr 1
  rw [← show ((kernelColMatrix k u i)ᵀ * M * kernelColMatrix k u i)ᵀ =
      (kernelColMatrix k u i)ᵀ * Mᵀ * kernelColMatrix k u i
      by simp [Matrix.transpose_mul, Matrix.mul_assoc], Matrix.vecMul_transpose]

theorem isHermitian_sdpResidualBlock {m : ℕ} (r : Fin m → ℝ) (p_i : ℝ) :
    (sdpResidualBlock r p_i).IsHermitian := by
  rw [sdpResidualBlock_def]
  refine Matrix.IsHermitian.fromBlocks Matrix.isHermitian_one ?_
    (Matrix.IsHermitian.ext fun _ _ ↦ rfl)
  rw [Matrix.conjTranspose_replicateCol]; rfl

private theorem dotProduct_mulVec_sdpResidualBlock {m : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (p_i : ℝ) (w : Fin m ⊕ Unit → ℝ) :
    let x : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (w ∘ Sum.inl)
    let s : ℝ := w (Sum.inr ())
    star w ⬝ᵥ (sdpResidualBlock v.ofLp p_i *ᵥ w) =
      ‖x + s • v‖ ^ 2 + (p_i - ‖v‖ ^ 2) * s ^ 2 := by
  intro x s
  rw [show star w = w from rfl, sdpResidualBlock_def, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.one_mulVec, dotProduct_add]
  have h11 : (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, x, sq]
  have h12 : (w ∘ Sum.inl) ⬝ᵥ (Matrix.replicateCol Unit v.ofLp *ᵥ (w ∘ Sum.inr)) =
      s * ⟪x, v⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Function.comp_apply,
      Matrix.replicateCol_apply, Real.inner_apply, Finset.mul_sum, x, s]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have h21 : (w ∘ Sum.inr) ⬝ᵥ (Matrix.replicateRow Unit v.ofLp *ᵥ (w ∘ Sum.inl)) =
      s * ⟪x, v⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Function.comp_apply,
      Matrix.replicateRow_apply, Real.inner_apply, PUnit.default_eq_unit, x, s]
    exact congr_arg _ (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have h22 : (w ∘ Sum.inr) ⬝ᵥ ((Matrix.of fun _ _ : Unit ↦ p_i) *ᵥ (w ∘ Sum.inr)) =
      p_i * s ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_unique, Function.comp_apply,
      Matrix.of_apply, PUnit.default_eq_unit, s]; ring
  have hexp : ‖x + s • v‖ ^ 2 + (p_i - ‖v‖ ^ 2) * s ^ 2 =
      ‖x‖ ^ 2 + 2 * (s * ⟪x, v⟫_ℝ) + p_i * s ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  rw [h11, h12, h21, h22, hexp]; ring

/-- Schur-complement LMI equivalence for squared Euclidean norms: for all `m : ℕ`,
`v : EuclideanSpace ℝ (Fin m)`, and `p_i : ℝ`, `‖v‖ ^ 2 ≤ p_i` holds if and only if
`sdpResidualBlock v.ofLp p_i` is positive semidefinite. -/
theorem norm_sq_le_iff_posSemidef_sdpResidualBlock {m : ℕ}
    (v : EuclideanSpace ℝ (Fin m)) (p_i : ℝ) :
    ‖v‖ ^ 2 ≤ p_i ↔ (sdpResidualBlock v.ofLp p_i).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hp ↦ ⟨isHermitian_sdpResidualBlock v.ofLp p_i, fun w ↦ ?_⟩, fun ⟨_, hpsd⟩ ↦ ?_⟩
  · rw [dotProduct_mulVec_sdpResidualBlock]; have := sub_nonneg.mpr hp; positivity
  · let w : Fin m ⊕ Unit → ℝ := Sum.elim (-v.ofLp) (fun _ : Unit ↦ (1 : ℝ))
    have hw := hpsd w
    rw [dotProduct_mulVec_sdpResidualBlock,
      show WithLp.toLp 2 (w ∘ Sum.inl) + w (Sum.inr ()) • v = 0 by ext j; simp [w],
      show w (Sum.inr ()) = 1 from rfl, norm_zero] at hw
    linarith

/-- Sample data-fit LMI equivalence:
`‖K_i* M (K_i u_i) - y_i‖² ≤ p_i ↔ (sdpDataFitBlock k u y M p i).PosSemidef`. -/
theorem norm_residual_sq_le_iff_posSemidef_sdpDataFitBlock {n m : ℕ}
    (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (u y : Fin n → EuclideanSpace ℝ (Fin m))
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) (p : Fin n → ℝ) (i : Fin n) :
    ‖(kernelColOp k u (u i)).adjoint (matrixToTupleCLM M (kernelColOp k u (u i) (u i))) -
        y i‖ ^ 2 ≤ p i ↔ (sdpDataFitBlock k u y M p i).PosSemidef := by
  rw [norm_sq_le_iff_posSemidef_sdpResidualBlock, ofLp_residual_matrixToTupleCLM,
    sdpDataFitBlock_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Symmetric `2 × 2` block matrix `[p₀ I, A; Aᵀ, p₀ I]` characterizing the spectral/operator norm
bound `‖A‖₂ ≤ p₀`. -/
def sdpOpNormBlock {ι : Type*} [DecidableEq ι] (p₀ : ℝ) (A : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (p₀ • 1) A Aᵀ (p₀ • 1)

theorem sdpOpNormBlock_def {ι : Type*} [DecidableEq ι] (p₀ : ℝ) (A : Matrix ι ι ℝ) :
    sdpOpNormBlock p₀ A = Matrix.fromBlocks (p₀ • 1) A Aᵀ (p₀ • 1) := by rfl

theorem isHermitian_sdpOpNormBlock {ι : Type*} [DecidableEq ι]
    (p₀ : ℝ) (A : Matrix ι ι ℝ) : (sdpOpNormBlock p₀ A).IsHermitian := by
  rw [sdpOpNormBlock_def]; have hp₀ : IsSelfAdjoint p₀ := rfl
  exact Matrix.IsHermitian.fromBlocks (Matrix.isHermitian_one.smul hp₀) rfl
    (Matrix.isHermitian_one.smul hp₀)

theorem dotProduct_mulVec_sdpOpNormBlock {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p₀ : ℝ) (A : Matrix ι ι ℝ) (w : ι ⊕ ι → ℝ) :
    let x₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (w ∘ Sum.inl)
    let x₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 (w ∘ Sum.inr)
    star w ⬝ᵥ (sdpOpNormBlock p₀ A *ᵥ w) =
      p₀ * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) +
        2 * ⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x₂⟫_ℝ := by
  intro x₁ x₂
  rw [show star w = w from rfl, sdpOpNormBlock_def, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have h11 : (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) = ‖x₁‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, x₁, sq]
  have h22 : (w ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) = ‖x₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, x₂, sq]
  have h12 : (w ∘ Sum.inl) ⬝ᵥ (A *ᵥ (w ∘ Sum.inr)) =
      ⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x₂⟫_ℝ := by rw [Matrix.inner_toEuclideanCLM]
  have h21 : (w ∘ Sum.inr) ⬝ᵥ (Aᵀ *ᵥ (w ∘ Sum.inl)) =
      ⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x₂⟫_ℝ := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm, h12]
  rw [h11, h22, h12, h21]
  change (p₀ * ‖x₁‖ ^ 2 + ⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x₂⟫_ℝ) +
      (⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x₂⟫_ℝ + p₀ * ‖x₂‖ ^ 2) =
    p₀ * (‖x₁‖ ^ 2 + ‖x₂‖ ^ 2) + 2 * ⟪x₁, Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A x₂⟫_ℝ
  ring

/-- General Euclidean operator-norm LMI characterization: on any nonempty finite index type `ι`,
`‖Matrix.toEuclideanCLM A‖ ≤ p₀` holds if and only if `sdpOpNormBlock p₀ A` is positive
semidefinite. -/
theorem opNorm_toEuclideanCLM_le_iff_posSemidef_sdpOpNormBlock {ι : Type*}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (p₀ : ℝ) (A : Matrix ι ι ℝ) :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ ≤ p₀ ↔ (sdpOpNormBlock p₀ A).PosSemidef := by
  set T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun hp₀_ge ↦ ⟨isHermitian_sdpOpNormBlock p₀ A, fun w ↦ ?_⟩, fun ⟨_, hpsd⟩ ↦ ?_⟩
  · have hp₀_nonneg : 0 ≤ p₀ := (norm_nonneg T).trans hp₀_ge
    rw [dotProduct_mulVec_sdpOpNormBlock]
    set x₁ : EuclideanSpace ℝ ι := WithLp.toLp 2 (w ∘ Sum.inl)
    set x₂ : EuclideanSpace ℝ ι := WithLp.toLp 2 (w ∘ Sum.inr)
    have hcs := (abs_le.mp (abs_real_inner_le_norm x₁ (T x₂))).1
    have hTx₂ : ‖T x₂‖ ≤ p₀ * ‖x₂‖ :=
      (T.le_opNorm x₂).trans (mul_le_mul_of_nonneg_right hp₀_ge (norm_nonneg x₂))
    have hmul : -2 * p₀ * ‖x₁‖ * ‖x₂‖ ≤ 2 * ⟪x₁, T x₂⟫_ℝ := by nlinarith [norm_nonneg x₁]
    nlinarith [mul_nonneg hp₀_nonneg (sq_nonneg (‖x₁‖ - ‖x₂‖))]
  · obtain ⟨i₀⟩ := ‹Nonempty ι›
    let e₀ : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
    have he₀_sq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [e₀, PiLp.single_apply]
    have hp₀_nonneg : 0 ≤ p₀ := by
      have hw0 := hpsd (Sum.elim e₀.ofLp 0)
      rw [dotProduct_mulVec_sdpOpNormBlock,
        show WithLp.toLp 2 ((Sum.elim e₀.ofLp (0 : ι → ℝ)) ∘ Sum.inl) = e₀ from rfl,
        show WithLp.toLp 2 ((Sum.elim e₀.ofLp (0 : ι → ℝ)) ∘ Sum.inr) = 0 from rfl,
        he₀_sq, norm_zero, map_zero, inner_zero_right] at hw0
      linarith
    refine ContinuousLinearMap.opNorm_le_bound T hp₀_nonneg fun x₂ ↦ ?_
    by_cases hTx : T x₂ = 0
    · rw [hTx, norm_zero]; positivity
    · have hTx_pos : 0 < ‖T x₂‖ := norm_pos_iff.mpr hTx
      have hx₂_pos : 0 < ‖x₂‖ := norm_pos_iff.mpr fun h0 ↦ hTx (by rw [h0, map_zero])
      let x₁ : EuclideanSpace ℝ ι := (-(‖x₂‖ / ‖T x₂‖)) • T x₂
      have hx₁_norm : ‖x₁‖ = ‖x₂‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos hx₂_pos hTx_pos),
          div_mul_cancel₀ _ hTx_pos.ne']
      have hx₁_inner : ⟪x₁, T x₂⟫_ℝ = -‖x₂‖ * ‖T x₂‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
        change -(‖x₂‖ / ‖T x₂‖) * ‖T x₂‖ ^ 2 = -‖x₂‖ * ‖T x₂‖; field_simp [hTx_pos.ne']
      have hw := hpsd (Sum.elim x₁.ofLp x₂.ofLp)
      rw [dotProduct_mulVec_sdpOpNormBlock,
        show WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp ∘ Sum.inl) = x₁ from rfl,
        show WithLp.toLp 2 (Sum.elim x₁.ofLp x₂.ofLp ∘ Sum.inr) = x₂ from rfl,
        hx₁_norm, hx₁_inner] at hw
      nlinarith

/-- Operator-norm LMI characterization on `SignalTuple n (EuclideanSpace ℝ (Fin m))`: for
`[NeZero n] [NeZero m]`, all `p₀ : ℝ`, and `A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ`,
`‖matrixToTupleCLM A‖ ≤ p₀ ↔ (sdpOpNormBlock p₀ A).PosSemidef`. -/
theorem opNorm_matrixToTupleCLM_le_iff_posSemidef_sdpOpNormBlock {n m : ℕ}
    [NeZero n] [NeZero m] (p₀ : ℝ) (A : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    ‖matrixToTupleCLM A‖ ≤ p₀ ↔ (sdpOpNormBlock p₀ A).PosSemidef := by
  have : Nonempty (Fin n × Fin m) := ⟨(0, 0)⟩
  rw [norm_matrixToTupleCLM, opNorm_toEuclideanCLM_le_iff_posSemidef_sdpOpNormBlock]

theorem transpose_gramSqrtMatrix_conj {n m : ℕ}
    (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (u : Fin n → EuclideanSpace ℝ (Fin m)) (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    (gramSqrtMatrix k u * M * gramSqrtMatrix k u)ᵀ =
      gramSqrtMatrix k u * Mᵀ * gramSqrtMatrix k u := by
  simp [Matrix.transpose_mul, Matrix.mul_assoc]

/-- Specialization of `opNorm_matrixToTupleCLM_le_iff_posSemidef_sdpOpNormBlock` to
`K^{1/2} M K^{1/2}`. -/
theorem opNorm_gramSqrt_conj_le_iff_posSemidef_sdpOpNormBlock {n m : ℕ} [NeZero n] [NeZero m]
    (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
      (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
    (u : Fin n → EuclideanSpace ℝ (Fin m)) (p₀ : ℝ)
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    ‖(gramSqrt k u).comp ((matrixToTupleCLM M).comp (gramSqrt k u))‖ ≤ p₀ ↔
      (sdpOpNormBlock p₀ (gramSqrtMatrix k u * M * gramSqrtMatrix k u)).PosSemidef := by
  rw [opNorm_gramSqrt_conj_matrixToTupleCLM,
    opNorm_matrixToTupleCLM_le_iff_posSemidef_sdpOpNormBlock]

/-- Square-root-free `2 × 2` Gram block matrix `[p₀ K, K M K; K Mᵀ K, p₀ K]`. -/
def sdpGramNormBlock {ι : Type*} [Fintype ι] (p₀ : ℝ) (K M : Matrix ι ι ℝ) :
    Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  Matrix.fromBlocks (p₀ • K) (K * M * K) (K * Mᵀ * K) (p₀ • K)

theorem sdpGramNormBlock_def {ι : Type*} [Fintype ι] (p₀ : ℝ) (K M : Matrix ι ι ℝ) :
    sdpGramNormBlock p₀ K M =
      Matrix.fromBlocks (p₀ • K) (K * M * K) (K * Mᵀ * K) (p₀ • K) := by rfl

section GramCongruence

variable {n m : ℕ} {k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}

/-- Unconditional forward congruence implication (valid for all `p₀ : ℝ`, including `p₀ < 0`):
positive semidefiniteness of `sdpOpNormBlock p₀ (K^{1/2} M K^{1/2})` implies positive
semidefiniteness of `sdpGramNormBlock p₀ K M`. -/
theorem posSemidef_sdpGramNormBlock_of_sdpOpNormBlock
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) (p₀ : ℝ)
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (h : (sdpOpNormBlock p₀ (gramSqrtMatrix k u * M * gramSqrtMatrix k u)).PosSemidef) :
    (sdpGramNormBlock p₀ (gramMatrix k u) M).PosSemidef := by
  set S := gramSqrtMatrix k u
  set B : Matrix ((Fin n × Fin m) ⊕ (Fin n × Fin m))
      ((Fin n × Fin m) ⊕ (Fin n × Fin m)) ℝ := Matrix.fromBlocks S 0 0 S
  have hS_sq : S * S = gramMatrix k u := gramSqrtMatrix_mul_self hk_sym hk_psd u
  have hB_conj : Bᴴ = B := by change Bᵀ = B; simp [B, S, Matrix.fromBlocks_transpose]
  have hcong : Bᴴ * sdpOpNormBlock p₀ (S * M * S) * B =
      sdpGramNormBlock p₀ (gramMatrix k u) M := by
    rw [hB_conj, sdpOpNormBlock_def, sdpGramNormBlock_def]
    simp only [B, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS_sq]
    · calc S * (S * M * S) * S = (S * S) * M * (S * S) := by simp only [Matrix.mul_assoc]
        _ = gramMatrix k u * M * gramMatrix k u := by rw [hS_sq]
    · rw [show (S * M * S)ᵀ = S * Mᵀ * S by simp [S, Matrix.transpose_mul, Matrix.mul_assoc]]
      calc S * (S * Mᵀ * S) * S = (S * S) * Mᵀ * (S * S) := by simp only [Matrix.mul_assoc]
        _ = gramMatrix k u * Mᵀ * gramMatrix k u := by rw [hS_sq]
    · rw [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hS_sq]
  rw [← hcong]; exact h.conjTranspose_mul_mul_same B

/-- Orthogonal range-kernel decomposition for `gramSqrtMatrix k u`: every vector `x` in
`Fin n × Fin m → ℝ` decomposes as `x = K^{1/2} *ᵥ x̄ + z` with `K^{1/2} *ᵥ z = 0` and
`x ⬝ᵥ x = x̄ ⬝ᵥ (K *ᵥ x̄) + z ⬝ᵥ z`. -/
theorem exists_gramSqrtMatrix_mulVec_add_ker
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) (x : Fin n × Fin m → ℝ) :
    ∃ xbar z : Fin n × Fin m → ℝ, x = gramSqrtMatrix k u *ᵥ xbar + z ∧
      gramSqrtMatrix k u *ᵥ z = 0 ∧ x ⬝ᵥ x = xbar ⬝ᵥ (gramMatrix k u *ᵥ xbar) + z ⬝ᵥ z := by
  let S := gramSqrtMatrix k u
  let S_clm := Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) S
  have hS_adj : S_clm.adjoint = S_clm := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    change Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) Sᵀ = S_clm
    rw [transpose_gramSqrtMatrix]
  let R : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin m)) := LinearMap.range S_clm.toLinearMap
  let xE : EuclideanSpace ℝ (Fin n × Fin m) := WithLp.toLp 2 x
  let pE : EuclideanSpace ℝ (Fin n × Fin m) := R.starProjection xE
  let zE : EuclideanSpace ℝ (Fin n × Fin m) := xE - pE
  have hp_mem : pE ∈ R := R.starProjection_apply_mem xE
  obtain ⟨xbarE, hxbarE⟩ : ∃ y : EuclideanSpace ℝ (Fin n × Fin m), S_clm y = pE :=
    R.starProjection_apply_mem xE
  have hz_orth : zE ∈ Rᗮ := R.sub_starProjection_mem_orthogonal xE
  have hSzE : S_clm zE = 0 := by
    refine inner_self_eq_zero (𝕜 := ℝ).mp ?_
    calc ⟪S_clm zE, S_clm zE⟫_ℝ
        = ⟪zE, S_clm.adjoint (S_clm zE)⟫_ℝ := (ContinuousLinearMap.adjoint_inner_right _ _ _).symm
      _ = 0 := by
          rw [hS_adj, real_inner_comm]
          exact Submodule.inner_right_of_mem_orthogonal
            (LinearMap.mem_range_self S_clm.toLinearMap (S_clm zE)) hz_orth
  refine ⟨xbarE.ofLp, zE.ofLp, congr_arg WithLp.ofLp
    (show xE = S_clm xbarE + (xE - pE) by rw [hxbarE, add_sub_cancel]),
    congr_arg WithLp.ofLp hSzE, ?_⟩
  have horth : ⟪pE, zE⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal hp_mem hz_orth
  have hpyth : ‖xE‖ ^ 2 = ‖pE‖ ^ 2 + ‖zE‖ ^ 2 := by
    rw [show xE = pE + zE from (add_sub_cancel pE xE).symm, norm_add_sq_real, horth]; ring
  have hvec : xbarE.ofLp ᵥ* S = S *ᵥ xbarE.ofLp := by
    rw [← Matrix.mulVec_transpose, transpose_gramSqrtMatrix]
  have hp_dot : xbarE.ofLp ⬝ᵥ (gramMatrix k u *ᵥ xbarE.ofLp) = ‖pE‖ ^ 2 := by
    calc xbarE.ofLp ⬝ᵥ (gramMatrix k u *ᵥ xbarE.ofLp)
        = (S *ᵥ xbarE.ofLp) ⬝ᵥ (S *ᵥ xbarE.ofLp) := by
            rw [← gramSqrtMatrix_mul_self hk_sym hk_psd u, ← Matrix.mulVec_mulVec,
              Matrix.dotProduct_mulVec, hvec]
      _ = pE.ofLp ⬝ᵥ pE.ofLp := by rw [show pE.ofLp = S *ᵥ xbarE.ofLp by rw [← hxbarE]; rfl]
      _ = ‖pE‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
  rw [show x ⬝ᵥ x = ‖xE‖ ^ 2 by rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, xE, sq],
    hp_dot,
    show zE.ofLp ⬝ᵥ zE.ofLp = ‖zE‖ ^ 2 by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq], hpyth]

private theorem dotProduct_mulVec_sdpGramNormBlock (p₀ : ℝ)
    {K : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ} (hK : Kᵀ = K)
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ)
    (w : (Fin n × Fin m) ⊕ (Fin n × Fin m) → ℝ) :
    let x₁ := w ∘ Sum.inl
    let x₂ := w ∘ Sum.inr
    star w ⬝ᵥ (sdpGramNormBlock p₀ K M *ᵥ w) =
      p₀ * (x₁ ⬝ᵥ (K *ᵥ x₁) + x₂ ⬝ᵥ (K *ᵥ x₂)) + 2 * (x₁ ⬝ᵥ ((K * M * K) *ᵥ x₂)) := by
  intro x₁ x₂
  rw [show star w = w from rfl, sdpGramNormBlock_def, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.smul_mulVec, dotProduct_add,
    dotProduct_smul, smul_eq_mul]
  have h21 : x₂ ⬝ᵥ ((K * Mᵀ * K) *ᵥ x₁) = x₁ ⬝ᵥ ((K * M * K) *ᵥ x₂) := by
    rw [← show (K * M * K)ᵀ = K * Mᵀ * K by simp [Matrix.transpose_mul, hK, Matrix.mul_assoc],
      Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  change (p₀ * (x₁ ⬝ᵥ (K *ᵥ x₁)) + x₁ ⬝ᵥ ((K * M * K) *ᵥ x₂)) +
      (x₂ ⬝ᵥ ((K * Mᵀ * K) *ᵥ x₁) + p₀ * (x₂ ⬝ᵥ (K *ᵥ x₂))) =
    p₀ * (x₁ ⬝ᵥ (K *ᵥ x₁) + x₂ ⬝ᵥ (K *ᵥ x₂)) + 2 * (x₁ ⬝ᵥ ((K * M * K) *ᵥ x₂))
  rw [h21]; ring

/-- Exact equivalence between `sdpOpNormBlock p₀ (K^{1/2} M K^{1/2})` and
`sdpGramNormBlock p₀ K M` under `0 ≤ p₀`, valid for all symmetric positive semidefinite kernels `k`
(including `K = 0`) via the orthogonal range-kernel decomposition of `K^{1/2}`. -/
theorem posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_nonneg
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u : Fin n → EuclideanSpace ℝ (Fin m)) {p₀ : ℝ} (hp₀ : 0 ≤ p₀)
    (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    (sdpOpNormBlock p₀ (gramSqrtMatrix k u * M * gramSqrtMatrix k u)).PosSemidef ↔
      (sdpGramNormBlock p₀ (gramMatrix k u) M).PosSemidef := by
  refine ⟨posSemidef_sdpGramNormBlock_of_sdpOpNormBlock hk_sym hk_psd u p₀ M, fun hgram ↦ ?_⟩
  set S := gramSqrtMatrix k u; set K := gramMatrix k u
  have hK_tr : Kᵀ = K := transpose_gramMatrix hk_sym u
  have hS_sq : S * S = K := gramSqrtMatrix_mul_self hk_sym hk_psd u
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_sdpOpNormBlock p₀ (S * M * S), fun w ↦ ?_⟩
  obtain ⟨xbar₁, z₁, hx₁_eq, hSz₁, hx₁_dot⟩ :=
    exists_gramSqrtMatrix_mulVec_add_ker hk_sym hk_psd u (w ∘ Sum.inl)
  obtain ⟨xbar₂, z₂, hx₂_eq, hSz₂, hx₂_dot⟩ :=
    exists_gramSqrtMatrix_mulVec_add_ker hk_sym hk_psd u (w ∘ Sum.inr)
  have hw_quad : star w ⬝ᵥ (sdpOpNormBlock p₀ (S * M * S) *ᵥ w) =
      star (Sum.elim xbar₁ xbar₂) ⬝ᵥ (sdpGramNormBlock p₀ K M *ᵥ Sum.elim xbar₁ xbar₂) +
        p₀ * (z₁ ⬝ᵥ z₁ + z₂ ⬝ᵥ z₂) := by
    rw [dotProduct_mulVec_sdpOpNormBlock, dotProduct_mulVec_sdpGramNormBlock p₀ hK_tr M]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
    have hnorm₁ : ‖(WithLp.toLp 2 (w ∘ Sum.inl) : EuclideanSpace ℝ (Fin n × Fin m))‖ ^ 2 =
        (w ∘ Sum.inl) ⬝ᵥ (w ∘ Sum.inl) := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hnorm₂ : ‖(WithLp.toLp 2 (w ∘ Sum.inr) : EuclideanSpace ℝ (Fin n × Fin m))‖ ^ 2 =
        (w ∘ Sum.inr) ⬝ᵥ (w ∘ Sum.inr) := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
    have hcross : ⟪(WithLp.toLp 2 (w ∘ Sum.inl) : EuclideanSpace ℝ (Fin n × Fin m)),
        Matrix.toEuclideanCLM (n := Fin n × Fin m) (𝕜 := ℝ) (S * M * S)
          (WithLp.toLp 2 (w ∘ Sum.inr))⟫_ℝ = xbar₁ ⬝ᵥ ((K * M * K) *ᵥ xbar₂) := by
      rw [Matrix.inner_toEuclideanCLM]
      change (w ∘ Sum.inl) ⬝ᵥ ((S * M * S) *ᵥ (w ∘ Sum.inr)) = xbar₁ ⬝ᵥ ((K * M * K) *ᵥ xbar₂)
      have hSx₁ : S *ᵥ (w ∘ Sum.inl) = K *ᵥ xbar₁ := by
        rw [hx₁_eq, Matrix.mulVec_add, hSz₁, add_zero, Matrix.mulVec_mulVec, hS_sq]
      have hSx₂ : S *ᵥ (w ∘ Sum.inr) = K *ᵥ xbar₂ := by
        rw [hx₂_eq, Matrix.mulVec_add, hSz₂, add_zero, Matrix.mulVec_mulVec, hS_sq]
      have hvecS : (w ∘ Sum.inl) ᵥ* S = S *ᵥ (w ∘ Sum.inl) := by
        rw [← Matrix.mulVec_transpose, transpose_gramSqrtMatrix]
      have hvecK : xbar₁ ᵥ* K = K *ᵥ xbar₁ := by rw [← Matrix.mulVec_transpose, hK_tr]
      calc (w ∘ Sum.inl) ⬝ᵥ ((S * M * S) *ᵥ (w ∘ Sum.inr))
          = (S *ᵥ (w ∘ Sum.inl)) ⬝ᵥ (M *ᵥ (K *ᵥ xbar₂)) := by
              rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hSx₂,
                Matrix.dotProduct_mulVec, hvecS]
        _ = xbar₁ ⬝ᵥ ((K * M * K) *ᵥ xbar₂) := by
              rw [hSx₁, ← hvecK, ← Matrix.dotProduct_mulVec, Matrix.mul_assoc,
                ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    rw [hnorm₁, hnorm₂, hx₁_dot, hx₂_dot, hcross]; ring
  rw [hw_quad]
  have hgram_nonneg := hgram.dotProduct_mulVec_nonneg (Sum.elim xbar₁ xbar₂)
  have hz₁_nonneg : 0 ≤ z₁ ⬝ᵥ z₁ := Finset.sum_nonneg fun ij _ ↦ mul_self_nonneg (z₁ ij)
  have hz₂_nonneg : 0 ≤ z₂ ⬝ᵥ z₂ := Finset.sum_nonneg fun ij _ ↦ mul_self_nonneg (z₂ ij)
  nlinarith

/-- Whenever `gramMatrix k u ≠ 0`, positive semidefiniteness of
`sdpGramNormBlock p₀ (gramMatrix k u) M` automatically forces `0 ≤ p₀` (without any prior sign
assumption on `p₀`). -/
theorem nonneg_of_posSemidef_sdpGramNormBlock_of_ne_zero
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    {u : Fin n → EuclideanSpace ℝ (Fin m)} (hK_ne : gramMatrix k u ≠ 0)
    {p₀ : ℝ} {M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ}
    (h : (sdpGramNormBlock p₀ (gramMatrix k u) M).PosSemidef) : 0 ≤ p₀ := by
  set K := gramMatrix k u
  have hK_psd : K.PosSemidef := posSemidef_gramMatrix hk_sym hk_psd u
  obtain ⟨v, hv⟩ : ∃ v : Fin n × Fin m → ℝ, K *ᵥ v ≠ 0 := by
    by_contra! hall; apply hK_ne; ext ij kl
    simpa [Matrix.mulVec_single] using congr_fun (hall (Pi.single kl 1)) ij
  have hv_pos : 0 < v ⬝ᵥ (K *ᵥ v) :=
    lt_of_le_of_ne' (hK_psd.dotProduct_mulVec_nonneg v) (mt hK_psd.dotProduct_mulVec_zero_iff.mp hv)
  have hw := h.dotProduct_mulVec_nonneg (Sum.elim v 0)
  rw [dotProduct_mulVec_sdpGramNormBlock p₀ (transpose_gramMatrix hk_sym u) M] at hw
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.mulVec_zero, dotProduct_zero,
    add_zero, mul_zero] at hw
  nlinarith

/-- Unconditional LMI equivalence when `gramMatrix k u ≠ 0` (for all `p₀ : ℝ`):
`(sdpOpNormBlock p₀ (K^{1/2} M K^{1/2})).PosSemidef ↔ (sdpGramNormBlock p₀ K M).PosSemidef`. -/
theorem posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_ne_zero
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    {u : Fin n → EuclideanSpace ℝ (Fin m)} (hK_ne : gramMatrix k u ≠ 0)
    (p₀ : ℝ) (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    (sdpOpNormBlock p₀ (gramSqrtMatrix k u * M * gramSqrtMatrix k u)).PosSemidef ↔
      (sdpGramNormBlock p₀ (gramMatrix k u) M).PosSemidef :=
  ⟨posSemidef_sdpGramNormBlock_of_sdpOpNormBlock hk_sym hk_psd u p₀ M, fun hgram ↦
    (posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_nonneg hk_sym hk_psd u
      (nonneg_of_posSemidef_sdpGramNormBlock_of_ne_zero hk_sym hk_psd hK_ne hgram) M).mpr hgram⟩

/-- Full square-root-free operator-norm LMI characterization when `gramMatrix k u ≠ 0`: for
`[NeZero n] [NeZero m]`, all `p₀ : ℝ` (without assuming `0 ≤ p₀`), and all `M`,
`‖K^{1/2} M K^{1/2}‖ ≤ p₀ ↔ (sdpGramNormBlock p₀ (gramMatrix k u) M).PosSemidef`. -/
theorem opNorm_gramSqrt_conj_le_iff_posSemidef_sdpGramNormBlock [NeZero n] [NeZero m]
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    {u : Fin n → EuclideanSpace ℝ (Fin m)} (hK_ne : gramMatrix k u ≠ 0)
    (p₀ : ℝ) (M : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ) :
    ‖(gramSqrt k u).comp ((matrixToTupleCLM M).comp (gramSqrt k u))‖ ≤ p₀ ↔
      (sdpGramNormBlock p₀ (gramMatrix k u) M).PosSemidef := by
  rw [opNorm_gramSqrt_conj_le_iff_posSemidef_sdpOpNormBlock,
    posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_ne_zero hk_sym hk_psd hK_ne]

end GramCongruence

end SchurLMI

/-! ### Semidefinite program and degenerate Gram-zero counterexample -/

section SemidefiniteProgram

/-- Linear SDP objective `(∑ i, p i) + γ * p₀` on triples `(M, p, p₀)`. -/
def sdpObjective {n m : ℕ} (γ : ℝ)
    (x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ) : ℝ :=
  (∑ i : Fin n, x.2.1 i) + γ * x.2.2

theorem sdpObjective_def {n m : ℕ} (γ : ℝ) :
    sdpObjective (n := n) (m := m) γ = fun x ↦ (∑ i : Fin n, x.2.1 i) + γ * x.2.2 := by rfl

@[simp, grind =]
theorem sdpObjective_apply {n m : ℕ} (γ : ℝ)
    (x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ) :
    sdpObjective γ x = (∑ i : Fin n, x.2.1 i) + γ * x.2.2 := by rfl

section SDPDefs

variable {n m : ℕ} (k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)))
  (u y : Fin n → EuclideanSpace ℝ (Fin m))

/-- Literal SDP feasible set consisting of triples `(M, p, p₀)` such that `M + Mᵀ` is positive
semidefinite, `sdpDataFitBlock k u y M p i` is positive semidefinite for all `i`, and
`sdpGramNormBlock p₀ (gramMatrix k u) M` is positive semidefinite. -/
def sdpLiteralFeasibleSet : Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ) :=
  {x | (x.1 + x.1ᵀ).PosSemidef ∧ (∀ i : Fin n, (sdpDataFitBlock k u y x.1 x.2.1 i).PosSemidef) ∧
    (sdpGramNormBlock x.2.2 (gramMatrix k u) x.1).PosSemidef}

theorem sdpLiteralFeasibleSet_def : sdpLiteralFeasibleSet k u y =
    {x | (x.1 + x.1ᵀ).PosSemidef ∧ (∀ i : Fin n, (sdpDataFitBlock k u y x.1 x.2.1 i).PosSemidef) ∧
      (sdpGramNormBlock x.2.2 (gramMatrix k u) x.1).PosSemidef} := by rfl

@[simp, grind =]
theorem mem_sdpLiteralFeasibleSet_iff
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ} :
    x ∈ sdpLiteralFeasibleSet k u y ↔ (x.1 + x.1ᵀ).PosSemidef ∧
      (∀ i : Fin n, (sdpDataFitBlock k u y x.1 x.2.1 i).PosSemidef) ∧
      (sdpGramNormBlock x.2.2 (gramMatrix k u) x.1).PosSemidef := by rfl

/-- Repaired SDP feasible set augmenting `sdpLiteralFeasibleSet k u y` with `0 ≤ p₀`, ensuring
equivalence with the kernel problem even when `gramMatrix k u = 0`. -/
def sdpFeasibleSet : Set (Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ) :=
  {x | (x.1 + x.1ᵀ).PosSemidef ∧ (∀ i : Fin n, (sdpDataFitBlock k u y x.1 x.2.1 i).PosSemidef) ∧
    (sdpGramNormBlock x.2.2 (gramMatrix k u) x.1).PosSemidef ∧ 0 ≤ x.2.2}

theorem sdpFeasibleSet_def : sdpFeasibleSet k u y =
    {x | (x.1 + x.1ᵀ).PosSemidef ∧ (∀ i : Fin n, (sdpDataFitBlock k u y x.1 x.2.1 i).PosSemidef) ∧
      (sdpGramNormBlock x.2.2 (gramMatrix k u) x.1).PosSemidef ∧ 0 ≤ x.2.2} := by rfl

@[simp, grind =]
theorem mem_sdpFeasibleSet_iff
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ} :
    x ∈ sdpFeasibleSet k u y ↔ (x.1 + x.1ᵀ).PosSemidef ∧
      (∀ i : Fin n, (sdpDataFitBlock k u y x.1 x.2.1 i).PosSemidef) ∧
      (sdpGramNormBlock x.2.2 (gramMatrix k u) x.1).PosSemidef ∧ 0 ≤ x.2.2 := by rfl

/-- Tight epigraph lift mapping an operator `M` on `SignalTuple n (EuclideanSpace ℝ (Fin m))` to
`(tupleCLMToMatrix M, fun i ↦ ‖K_i* M (K_i u_i) - y_i‖², ‖K^{1/2} M K^{1/2}‖)`. -/
def sdpLift (M : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ :=
  (tupleCLMToMatrix M,
    (fun i ↦ ‖(kernelColOp k u (u i)).adjoint (M (kernelColOp k u (u i) (u i))) - y i‖ ^ 2),
    ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖)

theorem sdpLift_def (M : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) : sdpLift k u y M =
      (tupleCLMToMatrix M,
        (fun i ↦ ‖(kernelColOp k u (u i)).adjoint (M (kernelColOp k u (u i) (u i))) - y i‖ ^ 2),
        ‖(gramSqrt k u).comp (M.comp (gramSqrt k u))‖) := by rfl

@[simp, grind =]
theorem fst_sdpLift (M : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) : (sdpLift k u y M).1 = tupleCLMToMatrix M := by rfl

theorem sdpObjective_sdpLift (γ : ℝ) (M : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
    SignalTuple n (EuclideanSpace ℝ (Fin m))) :
    sdpObjective γ (sdpLift k u y M) = kernelNonnegCost k u y γ M := by
  rw [sdpObjective_apply, sdpLift_def, kernelNonnegCost_def]

end SDPDefs

section SDPMin

variable {n m : ℕ} [NeZero n] [NeZero m] {k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}

theorem sdpLift_mem_sdpFeasibleSet (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → EuclideanSpace ℝ (Fin m))
    {M : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SignalTuple n (EuclideanSpace ℝ (Fin m))}
    (hM : M ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))) :
    sdpLift k u y M ∈ sdpFeasibleSet k u y := by
  rw [mem_sdpFeasibleSet_iff, sdpLift_def]
  refine ⟨tupleCLMToMatrix_add_transpose_posSemidef_iff.mpr hM, fun i ↦ ?_, ?_, norm_nonneg _⟩
  · rw [← norm_residual_sq_le_iff_posSemidef_sdpDataFitBlock, matrixToTupleCLM_tupleCLMToMatrix]
  · apply posSemidef_sdpGramNormBlock_of_sdpOpNormBlock hk_sym hk_psd
    rw [← opNorm_gramSqrt_conj_le_iff_posSemidef_sdpOpNormBlock,
      matrixToTupleCLM_tupleCLMToMatrix]

/-- Every SDP-feasible point `(M, p, p₀) ∈ sdpFeasibleSet k u y` upper-bounds `kernelNonnegCost` at
`matrixToTupleCLM M`. -/
theorem kernelNonnegCost_le_sdpObjective_of_mem_sdpFeasibleSet
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 ≤ γ)
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ}
    (hx : x ∈ sdpFeasibleSet k u y) :
    kernelNonnegCost k u y γ (matrixToTupleCLM x.1) ≤ sdpObjective γ x := by
  rcases (mem_sdpFeasibleSet_iff k u y).mp hx with ⟨_, hp, hgram, hp₀⟩
  rw [kernelNonnegCost_def, sdpObjective_apply]
  refine add_le_add (Finset.sum_le_sum fun i _ ↦
    (norm_residual_sq_le_iff_posSemidef_sdpDataFitBlock k u y x.1 x.2.1 i).mpr (hp i))
    (mul_le_mul_of_nonneg_left
      ((opNorm_gramSqrt_conj_le_iff_posSemidef_sdpOpNormBlock k u x.2.2 x.1).mpr
        ((posSemidef_sdpOpNormBlock_iff_sdpGramNormBlock_of_nonneg hk_sym hk_psd u hp₀ x.1).mpr
          hgram)) hγ)

/-- Repaired SDP minimizer recovery: for `0 < γ` and any symmetric positive semidefinite kernel `k`,
every minimizer `x = (M, p, p₀)` of `sdpObjective γ` on `sdpFeasibleSet k u y` yields a minimizer
`matrixToTupleCLM M ∈ nonnegCLMSet _` of `kernelNonnegCost k u y γ` whose induced operator
`kernelInputOutputOp k u (matrixToTupleCLM M)` is nonnegative. -/
theorem isMinOn_kernelNonnegCost_of_isMinOn_sdpObjective
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ}
    (hx_mem : x ∈ sdpFeasibleSet k u y)
    (hx_min : IsMinOn (sdpObjective γ) (sdpFeasibleSet k u y) x) :
    matrixToTupleCLM x.1 ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m))) ∧
      IsMinOn (kernelNonnegCost k u y γ)
        (nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))) (matrixToTupleCLM x.1) ∧
      IsNonnegOp (kernelInputOutputOp k u (matrixToTupleCLM x.1)) := by
  have hM_mem : matrixToTupleCLM x.1 ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m))) :=
    mem_nonnegCLMSet_matrixToTupleCLM_iff.mpr ((mem_sdpFeasibleSet_iff k u y).mp hx_mem).1
  refine ⟨hM_mem, fun M' hM' ↦ ?_, isNonnegOp_kernelInputOutputOp k u hM_mem⟩
  calc kernelNonnegCost k u y γ (matrixToTupleCLM x.1)
      ≤ sdpObjective γ x :=
        kernelNonnegCost_le_sdpObjective_of_mem_sdpFeasibleSet hk_sym hk_psd u y hγ.le hx_mem
    _ ≤ sdpObjective γ (sdpLift k u y M') :=
        hx_min (sdpLift_mem_sdpFeasibleSet hk_sym hk_psd u y hM')
    _ = kernelNonnegCost k u y γ M' := sdpObjective_sdpLift k u y γ M'

/-- Converse lifting: every minimizer `M` of `kernelNonnegCost k u y γ` on `nonnegCLMSet` lifts via
`sdpLift` to a feasible global minimizer of `sdpObjective γ` on `sdpFeasibleSet k u y`. -/
theorem isMinOn_sdpObjective_of_isMinOn_kernelNonnegCost
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {M : SignalTuple n (EuclideanSpace ℝ (Fin m)) →L[ℝ]
      SignalTuple n (EuclideanSpace ℝ (Fin m))}
    (hM_mem : M ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m))))
    (hM_min : IsMinOn (kernelNonnegCost k u y γ)
      (nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))) M) :
    sdpLift k u y M ∈ sdpFeasibleSet k u y ∧
      IsMinOn (sdpObjective γ) (sdpFeasibleSet k u y) (sdpLift k u y M) := by
  refine ⟨sdpLift_mem_sdpFeasibleSet hk_sym hk_psd u y hM_mem, fun x hx ↦ ?_⟩
  calc sdpObjective γ (sdpLift k u y M) = kernelNonnegCost k u y γ M :=
        sdpObjective_sdpLift k u y γ M
    _ ≤ kernelNonnegCost k u y γ (matrixToTupleCLM x.1) :=
        hM_min (mem_nonnegCLMSet_matrixToTupleCLM_iff.mpr ((mem_sdpFeasibleSet_iff k u y).mp hx).1)
    _ ≤ sdpObjective γ x :=
        kernelNonnegCost_le_sdpObjective_of_mem_sdpFeasibleSet hk_sym hk_psd u y hγ.le hx

/-- Exact characterization of SDP minimizers on `sdpFeasibleSet k u y`. -/
theorem isMinOn_sdpObjective_sdpFeasibleSet_iff
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ}
    (hx : x ∈ sdpFeasibleSet k u y) :
    IsMinOn (sdpObjective γ) (sdpFeasibleSet k u y) x ↔
      IsMinOn (kernelNonnegCost k u y γ)
          (nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))) (matrixToTupleCLM x.1) ∧
        sdpObjective γ x = kernelNonnegCost k u y γ (matrixToTupleCLM x.1) := by
  refine ⟨fun hmin ↦ ?_, fun ⟨hM_min, hval⟩ x' hx' ↦ ?_⟩
  · obtain ⟨hM_mem, hM_min, _⟩ :=
      isMinOn_kernelNonnegCost_of_isMinOn_sdpObjective hk_sym hk_psd u y hγ hx hmin
    refine ⟨hM_min, le_antisymm ?_
      (kernelNonnegCost_le_sdpObjective_of_mem_sdpFeasibleSet hk_sym hk_psd u y hγ.le hx)⟩
    calc sdpObjective γ x ≤ sdpObjective γ (sdpLift k u y (matrixToTupleCLM x.1)) :=
          hmin (sdpLift_mem_sdpFeasibleSet hk_sym hk_psd u y hM_mem)
      _ = kernelNonnegCost k u y γ (matrixToTupleCLM x.1) := sdpObjective_sdpLift _ _ _ _ _
  · change sdpObjective γ x ≤ sdpObjective γ x'
    calc sdpObjective γ x = kernelNonnegCost k u y γ (matrixToTupleCLM x.1) := hval
      _ ≤ kernelNonnegCost k u y γ (matrixToTupleCLM x'.1) :=
        hM_min (mem_nonnegCLMSet_matrixToTupleCLM_iff.mpr ((mem_sdpFeasibleSet_iff k u y).mp hx').1)
      _ ≤ sdpObjective γ x' :=
          kernelNonnegCost_le_sdpObjective_of_mem_sdpFeasibleSet hk_sym hk_psd u y hγ.le hx'

/-- Unconditional attainment of an optimal SDP solution on `sdpFeasibleSet k u y` for `0 < γ` and
any symmetric positive semidefinite operator-valued kernel `k`. -/
theorem exists_isMinOn_sdpObjective_sdpFeasibleSet
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    (u y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ x ∈ sdpFeasibleSet k u y, IsMinOn (sdpObjective γ) (sdpFeasibleSet k u y) x := by
  obtain ⟨W, hNACG, hIPS, hCS, ϕ, hk_eq⟩ :=
    isSymmetricKernel_and_isPosSemidefKernel_iff_exists_featureMap.mp ⟨hk_sym, hk_psd⟩
  let : NormedAddCommGroup W := hNACG
  let : InnerProductSpace ℝ W := hIPS
  let : CompleteSpace W := hCS
  obtain ⟨M, hM_mem, hM_min⟩ := exists_isMinOn_kernelNonnegCost ϕ u y hγ
  rw [← show k = featureKernel ϕ from funext fun v₁ ↦ funext (hk_eq v₁)] at hM_min
  exact ⟨sdpLift k u y M,
    isMinOn_sdpObjective_of_isMinOn_kernelNonnegCost hk_sym hk_psd u y hγ hM_mem hM_min⟩

end SDPMin

/-- Feature-space recovery from an SDP minimizer: when `k = featureKernel ϕ`, every minimizer
`x = (M, p, p₀)` of `sdpObjective γ` on `sdpFeasibleSet (featureKernel ϕ) u y` recovers a global
minimizer `Q̂ = Φ (matrixToTupleCLM M) Φ*` of `nonnegRegCost ϕ u y γ` on `nonnegCLMSet W` with
`sosInputOutputOp ϕ Q̂ = kernelInputOutputOp (featureKernel ϕ) u (matrixToTupleCLM M)`. -/
theorem isMinOn_nonnegRegCost_of_isMinOn_sdpObjective_featureKernel
    {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {n m : ℕ} [NeZero n] [NeZero m]
    (ϕ : EuclideanSpace ℝ (Fin m) → (EuclideanSpace ℝ (Fin m) →L[ℝ] W))
    (u y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ}
    (hx_mem : x ∈ sdpFeasibleSet (featureKernel ϕ) u y)
    (hx_min : IsMinOn (sdpObjective γ) (sdpFeasibleSet (featureKernel ϕ) u y) x) :
    let Qhat := (sampleRowOp ϕ u).comp ((matrixToTupleCLM x.1).comp (sampleRowOp ϕ u).adjoint)
    Qhat ∈ nonnegCLMSet W ∧ IsMinOn (nonnegRegCost ϕ u y γ) (nonnegCLMSet W) Qhat ∧
      sosInputOutputOp ϕ Qhat =
        kernelInputOutputOp (featureKernel ϕ) u (matrixToTupleCLM x.1) ∧
      IsNonnegOp (sosInputOutputOp ϕ Qhat) := by
  obtain ⟨hM_mem, hM_min, hG_nonneg⟩ := isMinOn_kernelNonnegCost_of_isMinOn_sdpObjective
    (isSymmetricKernel_featureKernel ϕ) (isPosSemidefKernel_featureKernel ϕ) u y hγ hx_mem hx_min
  obtain ⟨hQ_mem, hQ_min, hQ_sos⟩ :=
    isMinOn_nonnegRegCost_and_eq_kernelInputOutputOp ϕ u y hγ hM_mem hM_min
  exact ⟨hQ_mem, hQ_min, hQ_sos, hQ_sos.symm ▸ hG_nonneg⟩

section GramNeZero

variable {n m : ℕ} {k : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) →
    (EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m))}

/-- Whenever `gramMatrix k u ≠ 0`, `sdpLiteralFeasibleSet k u y` coincides identically with
`sdpFeasibleSet k u y` because positive semidefiniteness of `sdpGramNormBlock` forces `0 ≤ p₀`. -/
theorem sdpLiteralFeasibleSet_eq_sdpFeasibleSet_of_gramMatrix_ne_zero
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    {u : Fin n → EuclideanSpace ℝ (Fin m)} (hK_ne : gramMatrix k u ≠ 0)
    (y : Fin n → EuclideanSpace ℝ (Fin m)) :
    sdpLiteralFeasibleSet k u y = sdpFeasibleSet k u y := by
  ext x; simp only [mem_sdpLiteralFeasibleSet_iff, mem_sdpFeasibleSet_iff]
  exact ⟨fun ⟨h1, h2, h3⟩ ↦
    ⟨h1, h2, h3, nonneg_of_posSemidef_sdpGramNormBlock_of_ne_zero hk_sym hk_psd hK_ne h3⟩,
    fun ⟨h1, h2, h3, _⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Verbatim SDP recovery on `sdpLiteralFeasibleSet k u y` whenever `gramMatrix k u ≠ 0`. -/
theorem isMinOn_kernelNonnegCost_of_isMinOn_sdpLiteralFeasibleSet [NeZero n] [NeZero m]
    (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    {u : Fin n → EuclideanSpace ℝ (Fin m)} (hK_ne : gramMatrix k u ≠ 0)
    (y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ)
    {x : Matrix (Fin n × Fin m) (Fin n × Fin m) ℝ × (Fin n → ℝ) × ℝ}
    (hx_mem : x ∈ sdpLiteralFeasibleSet k u y)
    (hx_min : IsMinOn (sdpObjective γ) (sdpLiteralFeasibleSet k u y) x) :
    matrixToTupleCLM x.1 ∈ nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m))) ∧
      IsMinOn (kernelNonnegCost k u y γ)
        (nonnegCLMSet (SignalTuple n (EuclideanSpace ℝ (Fin m)))) (matrixToTupleCLM x.1) ∧
      IsNonnegOp (kernelInputOutputOp k u (matrixToTupleCLM x.1)) := by
  have hset := sdpLiteralFeasibleSet_eq_sdpFeasibleSet_of_gramMatrix_ne_zero hk_sym hk_psd hK_ne y
  rw [hset] at hx_mem hx_min
  exact isMinOn_kernelNonnegCost_of_isMinOn_sdpObjective hk_sym hk_psd u y hγ hx_mem hx_min

/-- Unconditional SDP minimizer existence on `sdpLiteralFeasibleSet k u y` whenever
`gramMatrix k u ≠ 0` and `0 < γ`. -/
theorem exists_isMinOn_sdpObjective_sdpLiteralFeasibleSet_of_gramMatrix_ne_zero
    [NeZero n] [NeZero m] (hk_sym : IsSymmetricKernel k) (hk_psd : IsPosSemidefKernel k)
    {u : Fin n → EuclideanSpace ℝ (Fin m)} (hK_ne : gramMatrix k u ≠ 0)
    (y : Fin n → EuclideanSpace ℝ (Fin m)) {γ : ℝ} (hγ : 0 < γ) :
    ∃ x ∈ sdpLiteralFeasibleSet k u y,
      IsMinOn (sdpObjective γ) (sdpLiteralFeasibleSet k u y) x := by
  rw [sdpLiteralFeasibleSet_eq_sdpFeasibleSet_of_gramMatrix_ne_zero hk_sym hk_psd hK_ne y]
  exact exists_isMinOn_sdpObjective_sdpFeasibleSet hk_sym hk_psd u y hγ

end GramNeZero

end SemidefiniteProgram

section GramZeroCounterexample

/-- Degenerate `gramMatrix k u = 0` counterexample: on `m = 1, n = 1` with `γ = 1 > 0`, bilinear
kernel `k v₁ v₂ = ⟪v₁, v₂⟫_ℝ • id`, and `u 0 = y 0 = 0`, `k` is symmetric and positive semidefinite
with `gramMatrix k u = 0`, `sdpGramNormBlock (-1) (gramMatrix k u) 0` is positive semidefinite
whereas `sdpOpNormBlock (-1) (gramSqrtMatrix k u * 0 * gramSqrtMatrix k u)` is not, `0` minimizes
`kernelNonnegCost k u y 1` on `nonnegCLMSet`, yet `sdpObjective 1` is unbounded below and attains no
minimum on `sdpLiteralFeasibleSet k u y`. -/
theorem exists_sdpLiteralFeasibleSet_unbounded_of_gramMatrix_eq_zero :
    let U1 := EuclideanSpace ℝ (Fin 1)
    let k : U1 → U1 → (U1 →L[ℝ] U1) := fun v₁ v₂ ↦ ⟪v₁, v₂⟫_ℝ • ContinuousLinearMap.id ℝ U1
    let u : Fin 1 → U1 := fun _ ↦ 0
    let y : Fin 1 → U1 := fun _ ↦ 0
    let γ : ℝ := 1
    0 < γ ∧ IsSymmetricKernel k ∧ IsPosSemidefKernel k ∧ gramMatrix k u = 0 ∧
      (sdpGramNormBlock (-1) (gramMatrix k u) 0).PosSemidef ∧
      ¬ (sdpOpNormBlock (-1) (gramSqrtMatrix k u * 0 * gramSqrtMatrix k u)).PosSemidef ∧
      (0 : SignalTuple 1 U1 →L[ℝ] SignalTuple 1 U1) ∈ nonnegCLMSet (SignalTuple 1 U1) ∧
      IsMinOn (kernelNonnegCost k u y γ) (nonnegCLMSet (SignalTuple 1 U1)) 0 ∧
      (∀ B : ℝ, ∃ x ∈ sdpLiteralFeasibleSet k u y, sdpObjective γ x < B) ∧
      ¬ ∃ x ∈ sdpLiteralFeasibleSet k u y,
          IsMinOn (sdpObjective γ) (sdpLiteralFeasibleSet k u y) x := by
  intro U1 k u y γ
  have hinner_u1 : ∀ a b : U1, ⟪a, b⟫_ℝ = a 0 * b 0 := fun a b ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_one, Real.inner_apply, mul_comm]
  have hk_sym : IsSymmetricKernel k := by
    rw [isSymmetricKernel_iff]; intro v₁ v₂
    refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun z ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [k, smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_left, real_inner_smul_right, real_inner_comm v₂ v₁]
  have hk_psd : IsPosSemidefKernel k := by
    rw [isPosSemidefKernel_iff]; intro n' u' v'
    rw [show (∑ i : Fin n', ∑ j : Fin n', ⟪v' i, k (u' i) (u' j) (v' j)⟫_ℝ) =
        (∑ i : Fin n', u' i 0 * v' i 0) ^ 2 by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k (u' i) (u' j) (v' j) = ⟪u' i, u' j⟫_ℝ • v' j by simp [k],
        real_inner_smul_right, hinner_u1, hinner_u1]; ring]
    exact sq_nonneg _
  have hgram0 : gramMatrix k u = 0 := by
    rw [gramMatrix_def, show gramOp k u = 0 by
      refine ContinuousLinearMap.ext fun w ↦ PiLp.ext fun i ↦ ?_; rw [gramOp_apply]; simp [k, u],
      tupleCLMToMatrix_zero]
  have hgram_block0 : ∀ p₀ : ℝ, sdpGramNormBlock p₀ (gramMatrix k u) 0 = 0 := fun p₀ ↦ by
    rw [hgram0, sdpGramNormBlock_def]; simp
  have hop_not_psd :
      ¬ (sdpOpNormBlock (-1) (gramSqrtMatrix k u * 0 * gramSqrtMatrix k u)).PosSemidef := by
    rw [← opNorm_matrixToTupleCLM_le_iff_posSemidef_sdpOpNormBlock (n := 1) (m := 1)]
    linarith [norm_nonneg (matrixToTupleCLM (gramSqrtMatrix k u * 0 * gramSqrtMatrix k u))]
  have hmin0 : IsMinOn (kernelNonnegCost k u y γ) (nonnegCLMSet (SignalTuple 1 U1)) 0 := by
    intro M _; change kernelNonnegCost k u y 1 0 ≤ kernelNonnegCost k u y 1 M
    rw [show kernelNonnegCost k u y 1 0 = 0 by simp [kernelNonnegCost_def, y], kernelNonnegCost_def]
    positivity
  have hunbdd : ∀ B : ℝ, ∃ x ∈ sdpLiteralFeasibleSet k u y, sdpObjective γ x < B := fun B ↦ by
    refine ⟨(0, 0, B - 1), ?_, by simp [γ]⟩
    rw [mem_sdpLiteralFeasibleSet_iff]
    refine ⟨by simp [Matrix.PosSemidef.zero], fun i ↦ ?_, ?_⟩
    · rw [← norm_residual_sq_le_iff_posSemidef_sdpDataFitBlock]; simp [y]
    · dsimp only; rw [hgram_block0]; exact Matrix.PosSemidef.zero
  have hno_min : ¬ ∃ x ∈ sdpLiteralFeasibleSet k u y,
      IsMinOn (sdpObjective γ) (sdpLiteralFeasibleSet k u y) x := by
    rintro ⟨x, _, hxmin⟩; obtain ⟨x', hx'_mem, hx'_lt⟩ := hunbdd (sdpObjective γ x)
    exact (lt_of_le_of_lt (hxmin hx'_mem) hx'_lt).false
  exact ⟨by norm_num [γ], hk_sym, hk_psd, hgram0,
    by rw [hgram_block0]; exact Matrix.PosSemidef.zero,
    hop_not_psd, zero_mem_nonnegCLMSet, hmin0, hunbdd, hno_min⟩

end GramZeroCounterexample

end Papers.arxiv_2404_08297

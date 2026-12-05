module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingrong Wei, Long Chen, "Accelerated
   Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
   Generalization", arXiv:2406.09772 (v2), https://arxiv.org/abs/2406.09772v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_09772.BregmanLemmas
public import PaperLib.Optimization.GameTheory.VariationalInequality
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.SaddlePoint

import PaperLib.Optimization.FirstOrder.Smoothness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Unified Monotone Operator Flows, Saddle-Point KKT Systems, and HB-Saddle Stability

Formalization of the unified `2 × 2` monotone operator flow, bilinear saddle-point KKT theory,
and continuous-time exponential stability of the HB-saddle flow from Jingrong Wei and Long Chen,
*Accelerated Over-Relaxation Heavy-Ball Method: Achieving Global Accelerated Convergence with Broad
Generalization* (`arXiv:2406.09772`, staged revision `arXiv:2406.09772v2`, Section 1, Section 3,
and Appendix G.1–G.2) on arbitrary real inner product and Hilbert spaces under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Skew operators & monotone equations**: `monotoneOp`,
  `inner_skew_iff_forall_inner_self_eq_zero`, `adjoint_eq_neg_iff_forall_inner_self_eq_zero`,
  `adjoint_eq_neg_iff_inner_skew`, `norm_monotoneOp_sub_le`, `lipschitzWith_monotoneOp`,
  `isStronglyMonotoneOperatorOn_monotoneOp`, `existsUnique_monotoneOp_eq_zero`.
- **Monotone accelerated flow & Theorem G.1**: `IsMonotoneAccFlow`, `IsAGDFlowIci`,
  `isMonotoneAccFlow_zero_iff`, `monotoneAccFlowField`, `monotoneLyapunov`,
  `monotoneLyapunov_nonneg`, `monotoneLyapunov_eq_zero_iff`, `monotoneLyapunovGrad`,
  `hasFDerivAt_monotoneLyapunov`, `monotoneAccFlow_strong_lyapunov`, `monotoneAccFlow_exp_decay`.
- **Quadratic matrix symmetric-part bound (App. G.1)**: `monotoneFlowQuadMatrix`,
  `monotoneFlowQuadMatrix_eq_mul`, `dotProduct_mulVec_eq_symPart`,
  `symPart_monotoneFlowQuadMatrix`, `symPart_monotoneFlowQuadMatrix_sub_eq`,
  `posSemidef_fromBlocks_topLeft`, `posSemidef_symPart_monotoneFlowQuadMatrix_sub`,
  `dotProduct_monotoneFlowQuadMatrix_ge`.
- **Saddle-point KKT & uniqueness (Sec. 3)**: `saddleLagrangian`, `IsSaddleKKT`,
  `isSaddlePointOn_iff_isSaddleKKT`, `saddleMonotoneOp`,
  `isStronglyMonotoneOperatorOn_saddleMonotoneOp`, `norm_saddleMonotoneOp_sub_le`,
  `norm_saddleMonotoneOp_sub_le_add`, `existsUnique_isSaddleKKT_of_strongConvexOn`,
  `existsUnique_saddlePoint_of_strongConvexOn`.
- **HB-saddle flow, Theorem G.2, & `μf = μg` block specialization**: `IsHBSaddleFlow`,
  `hbSaddleFlowField`, `saddleLyapunov`, `saddleLyapunov_nonneg`, `saddleLyapunov_eq_zero_iff`,
  `saddleLyapunovGrad`, `hasFDerivAt_saddleLyapunov`, `hbSaddleFlow_strong_lyapunov`,
  `hbSaddleFlow_exp_decay`, `saddlePotential`, `saddleGradPotential`, `saddleSkewCLM`,
  `isMonotoneAccFlow_saddle_iff_isHBSaddleFlow`, `hbSaddleFlow_exp_decay_of_monotoneAccFlow`.

## Source correspondence

From `AOR-HB-ICLR.tex` (`arXiv:2406.09772v2`):
- Section 1 & Appendix G.1 (Eqs. (51)–(54), Theorem G.1, lines 278–297 and 1640–1755):
  `monotoneOp`, `isStronglyMonotoneOperatorOn_monotoneOp`, `existsUnique_monotoneOp_eq_zero`,
  `IsMonotoneAccFlow`, `monotoneLyapunov`, `monotoneAccFlow_strong_lyapunov`,
  `monotoneAccFlow_exp_decay`, `posSemidef_symPart_monotoneFlowQuadMatrix_sub`.
- Section 3 & Appendix G.2 (Eqs. (11), (24)–(25), (55)–(57), Theorem G.2, lines 223–244, 560–606,
  and 1756–1812): `saddleLagrangian`, `IsSaddleKKT`, `isSaddlePointOn_iff_isSaddleKKT`,
  `isStronglyMonotoneOperatorOn_saddleMonotoneOp`, `existsUnique_saddlePoint_of_strongConvexOn`,
  `IsHBSaddleFlow`, `saddleLyapunov`, `hbSaddleFlow_strong_lyapunov`, `hbSaddleFlow_exp_decay`,
  `isMonotoneAccFlow_saddle_iff_isHBSaddleFlow`, `hbSaddleFlow_exp_decay_of_monotoneAccFlow`.
-/

@[expose] public section

noncomputable section

open Filter Set Matrix
open scoped InnerProductSpace

namespace Papers.arxiv_2406_09772

/-! ### Private calculus, inner-product, and matrix helpers -/

section Helpers

private lemma inner_sub_sub_eq_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y xStar : E) :
    ⟪y - xStar, y - x⟫_ℝ = (1 / 2 : ℝ) * ‖y - xStar‖ ^ 2 + (1 / 2 : ℝ) * ‖y - x‖ ^ 2 -
        (1 / 2 : ℝ) * ‖x - xStar‖ ^ 2 := by
  have h : ‖x - xStar‖ ^ 2 = ‖(y - xStar) - (y - x)‖ ^ 2 := by rw [sub_sub_sub_cancel_left]
  rw [norm_sub_sq_real (y - xStar) (y - x)] at h; linarith

private lemma strong_lyapunov_inner_id {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : ℝ} (hμ : μ ≠ 0) (a b c : E) :
    -(⟪a, b⟫_ℝ + μ * ⟪c, -b - μ⁻¹ • a⟫_ℝ) = ⟪a, c - b⟫_ℝ + μ * ⟪c, b⟫_ℝ := by
  rw [inner_sub_right, inner_neg_right, inner_smul_right, inner_sub_right, real_inner_comm a c]
  have hmul : μ * μ⁻¹ = 1 := mul_inv_cancel₀ hμ
  calc -(⟪a, b⟫_ℝ + μ * (-⟪c, b⟫_ℝ - μ⁻¹ * ⟪a, c⟫_ℝ))
      = -⟪a, b⟫_ℝ + (μ * μ⁻¹) * ⟪a, c⟫_ℝ + μ * ⟪c, b⟫_ℝ := by ring
    _ = ⟪a, c⟫_ℝ - ⟪a, b⟫_ℝ + μ * ⟪c, b⟫_ℝ := by rw [hmul, one_mul]; ring

private lemma bregman_strong_lyapunov_piece {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {μ : ℝ} {f : E → ℝ} {gradf : E → E} (hf : StrongConvexOn univ μ f)
    {xStar : E} (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    {x : E} (hx : HasFDerivAt f (innerSL ℝ (gradf x)) x) (y : E) :
    bregmanDivergence f x xStar + (μ / 2) * ‖y - xStar‖ ^ 2 + (μ / 2) * ‖y - x‖ ^ 2 ≤
      ⟪gradf x - gradf xStar, x - xStar⟫_ℝ + μ * ⟪y - xStar, y - x⟫_ℝ := by
  have hid : μ * ⟪y - xStar, y - x⟫_ℝ = (μ / 2) * ‖y - xStar‖ ^ 2 + (μ / 2) * ‖y - x‖ ^ 2 -
      (μ / 2) * ‖x - xStar‖ ^ 2 := by rw [inner_sub_sub_eq_norm_sq x y xStar]; ring
  have hsymm := inner_grad_sub_eq_bregmanDivergence_add hx hxStar
  have hsc := half_mul_norm_sub_sq_le_bregmanDivergence hf hx xStar
  linarith

private lemma hasFDerivAt_bregmanDivergence_comp {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] {f : E → ℝ}
    {gradf : E → E} {xStar : E} (hxStar : HasFDerivAt f (innerSL ℝ (gradf xStar)) xStar)
    (π : Z →L[ℝ] E) {z : Z} (hz : HasFDerivAt f (innerSL ℝ (gradf (π z))) (π z)) :
    HasFDerivAt (fun w : Z ↦ bregmanDivergence f (π w) xStar)
      ((innerSL ℝ (gradf (π z) - gradf xStar)).comp π) z := by
  have heq : (fun w : Z ↦ bregmanDivergence f (π w) xStar) = fun w : Z ↦ f (π w) - f xStar -
      (innerSL ℝ (gradf xStar) (π w) - innerSL ℝ (gradf xStar) xStar) := by
    funext w; rw [bregmanDivergence_eq_sub_inner hxStar (π w), innerSL_apply_apply,
      innerSL_apply_apply, inner_sub_right]
  rw [heq]
  have hf1 := (hz.comp z (π.hasFDerivAt (x := z))).sub_const (f xStar)
  have hf2 := (((innerSL ℝ (gradf xStar)).comp π).hasFDerivAt (x := z)).sub_const
    (innerSL ℝ (gradf xStar) xStar)
  refine (hf1.sub hf2).congr_fderiv ?_; ext dh; simp

private lemma hasFDerivAt_half_mul_norm_sub_sq_comp {E Z : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (μ : ℝ) (xStar : E) (π : Z →L[ℝ] E) (z : Z) :
    HasFDerivAt (fun w : Z ↦ (μ / 2) * ‖π w - xStar‖ ^ 2)
      ((innerSL ℝ (μ • (π z - xStar))).comp π) z := by
  refine ((((π.hasFDerivAt (x := z)).sub_const xStar).norm_sq).const_smul (μ / 2)).congr_fderiv
    ?_
  ext dh; simp [innerSL_apply_apply]; ring

private lemma eq_of_half_mul_norm_sub_sq_nonpos {E : Type*} [NormedAddCommGroup E] {c : ℝ}
    (hc : 0 < c) {x y : E} (h : (c / 2) * ‖x - y‖ ^ 2 ≤ 0) : x = y :=
  sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by nlinarith) (sq_nonneg _))))

private lemma posSemidef_smul_real {ι : Type*} {c : ℝ} (hc : 0 ≤ c) {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) : (c • P).PosSemidef := by
  refine ⟨IsSelfAdjoint.smul (show IsSelfAdjoint c from rfl) hP.1, fun v ↦ ?_⟩
  have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * (c • P) i j * xj) =
      c * v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * P i j * xj := by
    simp [Finsupp.mul_sum, mul_assoc, mul_left_comm]
  rw [hsum]; exact mul_nonneg hc (hP.2 v)

private lemma opNorm_le_of_inner {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] {A : U →L[ℝ] P} {B : P →L[ℝ] U}
    (hAB : ∀ u p, ⟪A u, p⟫_ℝ = ⟪u, B p⟫_ℝ) : ‖A‖ ≤ ‖B‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun u ↦ ?_
  by_cases hu : A u = 0
  · simp only [hu, norm_zero]; positivity
  · have hsq : ‖A u‖ * ‖A u‖ ≤ (‖B‖ * ‖u‖) * ‖A u‖ := calc
      ‖A u‖ * ‖A u‖ = ⟪A u, A u⟫_ℝ := by rw [← sq, real_inner_self_eq_norm_sq]
      _ = ⟪u, B (A u)⟫_ℝ := hAB u (A u)
      _ ≤ ‖u‖ * ‖B (A u)‖ := real_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖B‖ * ‖A u‖) := by gcongr; exact B.le_opNorm _
      _ = (‖B‖ * ‖u‖) * ‖A u‖ := by ring
    exact le_of_mul_le_mul_right hsq (norm_pos_iff.mpr hu)

end Helpers

/-! ### 1. Skew-symmetric operators and monotone operator equations (Section 1 & App. G.1) -/

section SkewOperatorsAndMonotoneEq

/-- Decomposed monotone operator `A x = gradF x + N x`. -/
def monotoneOp {H : Type*} [Add H] (gradF N : H → H) (x : H) : H := gradF x + N x

/-- Definitional formula for `monotoneOp`. -/
theorem monotoneOp_def {H : Type*} [Add H] (gradF N : H → H) :
    monotoneOp gradF N = fun x ↦ gradF x + N x := rfl

/-- Application identity for `monotoneOp`. -/
@[simp, grind =]
theorem monotoneOp_apply {H : Type*} [Add H] (gradF N : H → H) (x : H) :
    monotoneOp gradF N x = gradF x + N x := rfl

/-- With `N = 0`, `monotoneOp` reduces to `gradF`. -/
@[simp] theorem monotoneOp_zero {H : Type*} [AddMonoid H] (gradF : H → H) :
    monotoneOp gradF 0 = gradF := by ext x; simp

/-- Pointwise reduction of `monotoneOp` when `N = 0`. -/
theorem monotoneOp_zero_apply {H : Type*} [AddMonoid H] (gradF : H → H) (x : H) :
    monotoneOp gradF 0 x = gradF x := add_zero (gradF x)

section InnerMonotone

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a real inner product space, `∀ u v, ⟪N u, v⟫_ℝ = -⟪u, N v⟫_ℝ` iff `∀ v, ⟪N v, v⟫_ℝ = 0`. -/
theorem inner_skew_iff_forall_inner_self_eq_zero (N : E →L[ℝ] E) :
    (∀ u v : E, ⟪N u, v⟫_ℝ = -⟪u, N v⟫_ℝ) ↔ ∀ v : E, ⟪N v, v⟫_ℝ = 0 := by
  refine ⟨fun h v ↦ ?_, fun h u v ↦ ?_⟩
  · have hvv := h v v
    rw [real_inner_comm v (N v)]; rw [real_inner_comm v (N v)] at hvv; linarith
  · have huv := h (u + v)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, h u, h v,
      real_inner_comm u (N v)] at huv; linarith

/-- Lipschitz bound `‖A x - A y‖ ≤ (L_F + ‖N‖) * ‖x - y‖` for `A = gradF + N`. -/
theorem norm_monotoneOp_sub_le {L_F : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L_F F gradF) (N : E →L[ℝ] E) (x y : E) :
    ‖monotoneOp gradF N x - monotoneOp gradF N y‖ ≤ (L_F + ‖N‖) * ‖x - y‖ := by
  have hsub : monotoneOp gradF N x - monotoneOp gradF N y = (gradF x - gradF y) + N (x - y) := by
    simp only [monotoneOp_apply, map_sub]; abel
  rw [hsub]
  calc ‖(gradF x - gradF y) + N (x - y)‖ ≤ ‖gradF x - gradF y‖ + ‖N (x - y)‖ := norm_add_le _ _
    _ ≤ L_F * ‖x - y‖ + ‖N‖ * ‖x - y‖ := add_le_add (hsmooth.lipschitz x y) (N.le_opNorm _)
    _ = (L_F + ‖N‖) * ‖x - y‖ := by ring

/-- `LipschitzWith` formulation for `monotoneOp gradF N` with constant `L_F + ‖N‖`. -/
theorem lipschitzWith_monotoneOp {L_F : ℝ} {F : E → ℝ} {gradF : E → E}
    (hsmooth : TauCeti.HasLipschitzGrad L_F F gradF) (N : E →L[ℝ] E) :
    LipschitzWith ⟨L_F + ‖N‖, add_nonneg hsmooth.nonneg (norm_nonneg N)⟩ (monotoneOp gradF N) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_monotoneOp_sub_le hsmooth N x y

/-- `μ`-strong monotonicity of `monotoneOp gradF N` for `μ`-strongly convex `F` and skew `N`. -/
theorem isStronglyMonotoneOperatorOn_monotoneOp {μ : ℝ} {F : E → ℝ} {gradF : E → E}
    (hF : StrongConvexOn univ μ F) (hF_grad : ∀ z : E, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    {N : E →L[ℝ] E} (hN : ∀ v : E, ⟪N v, v⟫_ℝ = 0) :
    GameTheory.IsStronglyMonotoneOperatorOn univ μ (monotoneOp gradF N) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro x _ y _
  have hdiff : monotoneOp gradF N x - monotoneOp gradF N y =
      (gradF x - gradF y) + N (x - y) := by simp only [monotoneOp_apply, map_sub]; abel
  rw [hdiff, inner_add_left, hN (x - y), add_zero]
  exact mul_norm_sub_sq_le_inner_grad_sub hF hF_grad x y

/-- On `Set.univ`, variational inequality solutions of `G` coincide with zeros `G x = 0`. -/
theorem isVariationalInequalitySol_univ_iff_eq_zero (G : E → E) (x : E) :
    GameTheory.IsVariationalInequalitySol univ G x ↔ G x = 0 := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun hz ↦ ⟨mem_univ x, fun y _ ↦ by simp [hz]⟩⟩
  have h0 := h (x - G x) (mem_univ _)
  rw [show x - G x - x = -G x by abel, inner_neg_right, real_inner_self_eq_norm_sq] at h0
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

end InnerMonotone

section HilbertMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space, `N.adjoint = -N` if and only if `∀ v, ⟪N v, v⟫_ℝ = 0`. -/
theorem adjoint_eq_neg_iff_forall_inner_self_eq_zero (N : H →L[ℝ] H) :
    N.adjoint = -N ↔ ∀ v : H, ⟪N v, v⟫_ℝ = 0 := by
  rw [eq_comm, ContinuousLinearMap.eq_adjoint_iff (-N) N]
  have hneg : (∀ u v : H, ⟪(-N) u, v⟫_ℝ = ⟪u, N v⟫_ℝ) ↔ ∀ u v : H, ⟪N u, v⟫_ℝ = -⟪u, N v⟫_ℝ :=
    forall₂_congr fun u v ↦ by
      simp only [neg_apply, inner_neg_left]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact hneg.trans (inner_skew_iff_forall_inner_self_eq_zero N)

/-- On a real Hilbert space, `N.adjoint = -N` iff `∀ u v, ⟪N u, v⟫_ℝ = -⟪u, N v⟫_ℝ`. -/
theorem adjoint_eq_neg_iff_inner_skew (N : H →L[ℝ] H) :
    N.adjoint = -N ↔ ∀ u v : H, ⟪N u, v⟫_ℝ = -⟪u, N v⟫_ℝ :=
  (adjoint_eq_neg_iff_forall_inner_self_eq_zero N).trans
    (inner_skew_iff_forall_inner_self_eq_zero N).symm

/-- Skew-adjoint operators on a real Hilbert space satisfy `⟪N v, v⟫_ℝ = 0`. -/
theorem inner_self_eq_zero_of_adjoint_eq_neg {N : H →L[ℝ] H} (hN : N.adjoint = -N) (v : H) :
    ⟪N v, v⟫_ℝ = 0 := (adjoint_eq_neg_iff_forall_inner_self_eq_zero N).mp hN v

/-- Hilbert-space `μ`-strong monotonicity of `monotoneOp gradF N` when `N.adjoint = -N`. -/
theorem isStronglyMonotoneOperatorOn_monotoneOp_of_adjoint {μ : ℝ} {F : H → ℝ} {gradF : H → H}
    (hF : StrongConvexOn univ μ F) (hF_grad : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    {N : H →L[ℝ] H} (hN : N.adjoint = -N) :
    GameTheory.IsStronglyMonotoneOperatorOn univ μ (monotoneOp gradF N) :=
  isStronglyMonotoneOperatorOn_monotoneOp hF hF_grad (inner_self_eq_zero_of_adjoint_eq_neg hN)

/-- **Existence and uniqueness of a zero** of `monotoneOp gradF N x = 0` on a real Hilbert space. -/
theorem existsUnique_monotoneOp_eq_zero {μ L_F : ℝ} {F : H → ℝ} {gradF : H → H}
    (hμ : 0 < μ) (hF : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L_F F gradF)
    {N : H →L[ℝ] H} (hN : ∀ v : H, ⟪N v, v⟫_ℝ = 0) :
    ∃! xStar : H, monotoneOp gradF N xStar = 0 := by
  rcases subsingleton_or_nontrivial H with _ | _
  · exact ⟨0, Subsingleton.elim _ _, fun y _ ↦ Subsingleton.elim y 0⟩
  · have hμL : μ ≤ L_F + ‖N‖ :=
      (hF.le_of_hasLipschitzGrad hsmooth).trans (le_add_of_nonneg_right (norm_nonneg N))
    have hvi := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      Set.univ_nonempty isComplete_univ convex_univ hμ hμL
      (isStronglyMonotoneOperatorOn_monotoneOp hF hsmooth.hasFDerivAt hN)
      (fun x _ y _ ↦ norm_monotoneOp_sub_le hsmooth N x y)
    simpa only [isVariationalInequalitySol_univ_iff_eq_zero] using hvi

/-- Hilbert-space specialization of `existsUnique_monotoneOp_eq_zero` using `N.adjoint = -N`. -/
theorem existsUnique_monotoneOp_eq_zero_of_adjoint {μ L_F : ℝ} {F : H → ℝ} {gradF : H → H}
    (hμ : 0 < μ) (hF : StrongConvexOn univ μ F) (hsmooth : TauCeti.HasLipschitzGrad L_F F gradF)
    {N : H →L[ℝ] H} (hN : N.adjoint = -N) : ∃! xStar : H, monotoneOp gradF N xStar = 0 :=
  existsUnique_monotoneOp_eq_zero hμ hF hsmooth (inner_self_eq_zero_of_adjoint_eq_neg hN)

end HilbertMonotone

end SkewOperatorsAndMonotoneEq

/-! ### 2. Unified `2 × 2` monotone accelerated flow and Theorem G.1 -/

section MonotoneAccFlow

section FlowDefs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unified `2 × 2` monotone operator accelerated gradient flow on `[0, ∞)`. -/
def IsMonotoneAccFlow (μ : ℝ) (gradF N : E → E) (x y : ℝ → E) : Prop :=
  ∀ t ≥ (0 : ℝ),
    HasDerivAt x (y t - x t) t ∧ HasDerivAt y (x t - y t - μ⁻¹ • (gradF (x t) + N (y t))) t

/-- Definitional formula for `IsMonotoneAccFlow`. -/
theorem isMonotoneAccFlow_def (μ : ℝ) (gradF N : E → E) (x y : ℝ → E) :
    IsMonotoneAccFlow μ gradF N x y = (∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧
      HasDerivAt y (x t - y t - μ⁻¹ • (gradF (x t) + N (y t))) t) := rfl

/-- Logical characterization of `IsMonotoneAccFlow`. -/
theorem isMonotoneAccFlow_iff (μ : ℝ) (gradF N : E → E) (x y : ℝ → E) :
    IsMonotoneAccFlow μ gradF N x y ↔ ∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧
      HasDerivAt y (x t - y t - μ⁻¹ • (gradF (x t) + N (y t))) t := Iff.rfl

/-- Strongly convex accelerated gradient flow restricted to `[0, ∞)`. -/
def IsAGDFlowIci (μ : ℝ) (gradf : E → E) (x y : ℝ → E) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt x (y t - x t) t ∧ HasDerivAt y (x t - y t - μ⁻¹ • gradf (x t)) t

/-- Definitional formula for `IsAGDFlowIci`. -/
theorem isAGDFlowIci_def (μ : ℝ) (gradf : E → E) (x y : ℝ → E) :
    IsAGDFlowIci μ gradf x y = (∀ t ≥ (0 : ℝ),
      HasDerivAt x (y t - x t) t ∧ HasDerivAt y (x t - y t - μ⁻¹ • gradf (x t)) t) := rfl

/-- Logical characterization of `IsAGDFlowIci`. -/
theorem isAGDFlowIci_iff (μ : ℝ) (gradf : E → E) (x y : ℝ → E) :
    IsAGDFlowIci μ gradf x y ↔ ∀ t ≥ (0 : ℝ),
      HasDerivAt x (y t - x t) t ∧ HasDerivAt y (x t - y t - μ⁻¹ • gradf (x t)) t := Iff.rfl

/-- Specialization of the unified `2 × 2` monotone flow to `N = 0`, recovering `IsAGDFlowIci`. -/
theorem isMonotoneAccFlow_zero_iff (μ : ℝ) (gradf : E → E) (x y : ℝ → E) :
    IsMonotoneAccFlow μ gradf (0 : E → E) x y ↔ IsAGDFlowIci μ gradf x y := by
  simp [isMonotoneAccFlow_def, isAGDFlowIci_def]

/-- Vector field `G(x, y) = (y - x, x - y - μ⁻¹ • (gradF x + N y))` on `WithLp 2 (E × E)`. -/
def monotoneAccFlowField (μ : ℝ) (gradF N : E → E) (z : WithLp 2 (E × E)) :
    WithLp 2 (E × E) :=
  WithLp.toLp 2 (z.snd - z.fst, z.fst - z.snd - μ⁻¹ • (gradF z.fst + N z.snd))

/-- Definitional formula for `monotoneAccFlowField`. -/
theorem monotoneAccFlowField_def (μ : ℝ) (gradF N : E → E) :
    monotoneAccFlowField μ gradF N = fun z : WithLp 2 (E × E) ↦
      WithLp.toLp 2 (z.snd - z.fst, z.fst - z.snd - μ⁻¹ • (gradF z.fst + N z.snd)) := rfl

/-- Application identity for `monotoneAccFlowField`. -/
@[simp, grind =]
theorem monotoneAccFlowField_apply (μ : ℝ) (gradF N : E → E) (z : WithLp 2 (E × E)) :
    monotoneAccFlowField μ gradF N z =
      WithLp.toLp 2 (z.snd - z.fst, z.fst - z.snd - μ⁻¹ • (gradF z.fst + N z.snd)) := rfl

/-- When `N = 0`, `monotoneAccFlowField` reduces to the AGD flow vector field. -/
theorem monotoneAccFlowField_zero_apply (μ : ℝ) (gradf : E → E) (z : WithLp 2 (E × E)) :
    monotoneAccFlowField μ gradf 0 z =
      WithLp.toLp 2 (z.snd - z.fst, z.fst - z.snd - μ⁻¹ • gradf z.fst) := by
  simp [monotoneAccFlowField_apply]

/-- Equilibrium property: `monotoneOp gradF N xStar = 0` gives an equilibrium `(xStar, xStar)`. -/
theorem monotoneAccFlowField_eq_zero_of_monotoneOp_eq_zero {μ : ℝ} {gradF N : E → E} {xStar : E}
    (hzero : monotoneOp gradF N xStar = 0) :
    monotoneAccFlowField μ gradF N (WithLp.toLp 2 (xStar, xStar)) = 0 := by
  rw [monotoneOp_apply] at hzero; simp [monotoneAccFlowField_apply, hzero]

/-- Equivalence between `IsMonotoneAccFlow` and the single `WithLp 2 (E × E)` ODE. -/
theorem isMonotoneAccFlow_iff_hasDerivAt_withLp (μ : ℝ) (gradF N : E → E) (x y : ℝ → E) :
    IsMonotoneAccFlow μ gradF N x y ↔
      ∀ t ≥ (0 : ℝ), HasDerivAt (fun s ↦ WithLp.toLp 2 (x s, y s))
        (monotoneAccFlowField μ gradF N (WithLp.toLp 2 (x t, y t))) t := by
  rw [isMonotoneAccFlow_iff]
  refine forall₂_congr fun t _ ↦ ⟨fun ⟨hx, hy⟩ ↦ ?_, fun hz ↦ ?_⟩
  · exact ((WithLp.prodContinuousLinearEquiv 2 ℝ E E).symm.hasFDerivAt.comp_hasDerivAt
      t (hx.prodMk hy)).congr_deriv rfl
  · exact ⟨((WithLp.fstL 2 ℝ E E).hasFDerivAt.comp_hasDerivAt t hz).congr_deriv rfl,
      ((WithLp.sndL 2 ℝ E E).hasFDerivAt.comp_hasDerivAt t hz).congr_deriv rfl⟩

/-- Mixed Bregman–quadratic Lyapunov functional `D_F(x, x*) + (μ / 2) * ‖y - x*‖ ^ 2`. -/
def monotoneLyapunov (μ : ℝ) (F : E → ℝ) (xStar x y : E) : ℝ :=
  bregmanDivergence F x xStar + (μ / 2) * ‖y - xStar‖ ^ 2

/-- Definitional formula for `monotoneLyapunov`. -/
theorem monotoneLyapunov_def (μ : ℝ) (F : E → ℝ) (xStar x y : E) :
    monotoneLyapunov μ F xStar x y = bregmanDivergence F x xStar + (μ / 2) * ‖y - xStar‖ ^ 2 :=
  rfl

/-- Gradient vector `(gradF x - gradF x*, μ • (y - x*))` of `monotoneLyapunov`. -/
def monotoneLyapunovGrad (μ : ℝ) (gradF : E → E) (xStar : E) (z : WithLp 2 (E × E)) :
    WithLp 2 (E × E) :=
  WithLp.toLp 2 (gradF z.fst - gradF xStar, μ • (z.snd - xStar))

/-- Definitional formula for `monotoneLyapunovGrad`. -/
theorem monotoneLyapunovGrad_def (μ : ℝ) (gradF : E → E) (xStar : E) :
    monotoneLyapunovGrad μ gradF xStar = fun z : WithLp 2 (E × E) ↦
      WithLp.toLp 2 (gradF z.fst - gradF xStar, μ • (z.snd - xStar)) := rfl

/-- Application identity for `monotoneLyapunovGrad`. -/
@[simp, grind =]
theorem monotoneLyapunovGrad_apply (μ : ℝ) (gradF : E → E) (xStar : E) (z : WithLp 2 (E × E)) :
    monotoneLyapunovGrad μ gradF xStar z =
      WithLp.toLp 2 (gradF z.fst - gradF xStar, μ • (z.snd - xStar)) := rfl

end FlowDefs

section TheoremG1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Quadratic lower bound `(μ / 2) * (‖x - x*‖ ^ 2 + ‖y - x*‖ ^ 2) ≤ ℰ(x, y)`. -/
theorem monotoneLyapunov_ge_half_mul_norm_sq {μ : ℝ} {F : E → ℝ} {xStar : E}
    (hF : StrongConvexOn univ μ F) (hxStar : DifferentiableAt ℝ F xStar) (x y : E) :
    (μ / 2) * (‖x - xStar‖ ^ 2 + ‖y - xStar‖ ^ 2) ≤ monotoneLyapunov μ F xStar x y := by
  have hbreg := half_mul_norm_sub_sq_le_bregmanDivergence_of_differentiableAt hF hxStar x
  rw [norm_sub_rev xStar x] at hbreg; rw [monotoneLyapunov_def]; linarith

/-- Nonnegativity of `monotoneLyapunov` for `0 ≤ μ` and `μ`-strongly convex `F`. -/
theorem monotoneLyapunov_nonneg {μ : ℝ} (hμ : 0 ≤ μ) {F : E → ℝ} {xStar : E}
    (hF : StrongConvexOn univ μ F) (hxStar : DifferentiableAt ℝ F xStar) (x y : E) :
    0 ≤ monotoneLyapunov μ F xStar x y := by
  have hge := monotoneLyapunov_ge_half_mul_norm_sq hF hxStar x y
  have hnn : 0 ≤ (μ / 2) * (‖x - xStar‖ ^ 2 + ‖y - xStar‖ ^ 2) := by positivity
  linarith

/-- Zero characterization `monotoneLyapunov μ F xStar x y = 0 ↔ x = xStar ∧ y = xStar`. -/
theorem monotoneLyapunov_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) {F : E → ℝ} {xStar : E}
    (hF : StrongConvexOn univ μ F) (hxStar : DifferentiableAt ℝ F xStar) (x y : E) :
    monotoneLyapunov μ F xStar x y = 0 ↔ x = xStar ∧ y = xStar := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hx, hy⟩ ↦ by simp [monotoneLyapunov_def, hx, hy]⟩
  have hge := monotoneLyapunov_ge_half_mul_norm_sq hF hxStar x y
  rw [h0] at hge
  refine ⟨eq_of_half_mul_norm_sub_sq_nonpos hμ ?_, eq_of_half_mul_norm_sub_sq_nonpos hμ ?_⟩
  · have : 0 ≤ (μ / 2) * ‖y - xStar‖ ^ 2 := by positivity
    linarith
  · have : 0 ≤ (μ / 2) * ‖x - xStar‖ ^ 2 := by positivity
    linarith

/-- Fréchet differentiability of `monotoneLyapunov` on `WithLp 2 (E × E)`. -/
theorem hasFDerivAt_monotoneLyapunov {μ : ℝ} {F : E → ℝ} {gradF : E → E} {xStar : E}
    (hxStar : HasFDerivAt F (innerSL ℝ (gradF xStar)) xStar) {z : WithLp 2 (E × E)}
    (hz : HasFDerivAt F (innerSL ℝ (gradF z.fst)) z.fst) :
    HasFDerivAt (fun w : WithLp 2 (E × E) ↦ monotoneLyapunov μ F xStar w.fst w.snd)
      (innerSL ℝ (monotoneLyapunovGrad μ gradF xStar z)) z := by
  have h1 := hasFDerivAt_bregmanDivergence_comp hxStar (WithLp.fstL 2 ℝ E E) hz
  have h2 := hasFDerivAt_half_mul_norm_sub_sq_comp μ xStar (WithLp.sndL 2 ℝ E E) z
  refine (h1.add h2).congr_fderiv ?_
  ext dh; simp [monotoneLyapunovGrad_apply, WithLp.prod_inner_apply, inner_sub_left,
    real_inner_smul_left]

/-- Strong Lyapunov inequality for the monotone operator accelerated flow:
`-⟪∇ℰ(x, y), 𝒢(x, y)⟫_ℝ ≥ ℰ(x, y) + (μ / 2) * ‖y - x‖ ^ 2`. -/
theorem monotoneAccFlow_strong_lyapunov {μ : ℝ} (hμ : μ ≠ 0) {F : E → ℝ} {gradF : E → E}
    (hF : StrongConvexOn univ μ F) {xStar : E}
    (hxStar : HasFDerivAt F (innerSL ℝ (gradF xStar)) xStar) {N : E →L[ℝ] E}
    (hN : ∀ v : E, ⟪N v, v⟫_ℝ = 0) (hzero : monotoneOp gradF N xStar = 0) {x y : E}
    (hx : HasFDerivAt F (innerSL ℝ (gradF x)) x) :
    monotoneLyapunov μ F xStar x y + (μ / 2) * ‖y - x‖ ^ 2 ≤
      -⟪monotoneLyapunovGrad μ gradF xStar (WithLp.toLp 2 (x, y)),
        monotoneAccFlowField μ gradF N (WithLp.toLp 2 (x, y))⟫_ℝ := by
  have hzero' : N xStar = -gradF xStar := by
    rw [monotoneOp_apply] at hzero; exact eq_neg_of_add_eq_zero_right hzero
  have hskew : ⟪y - xStar, N (y - xStar)⟫_ℝ = 0 := by rw [real_inner_comm]; exact hN (y - xStar)
  have hinner_y : ⟪y - xStar, x - y - μ⁻¹ • (gradF x + N y)⟫_ℝ =
      ⟪y - xStar, -(y - x) - μ⁻¹ • (gradF x - gradF xStar)⟫_ℝ := by
    have heq : x - y - μ⁻¹ • (gradF x + N y) =
        (-(y - x) - μ⁻¹ • (gradF x - gradF xStar)) - μ⁻¹ • N (y - xStar) := by
      rw [map_sub, hzero']; simp only [smul_add, smul_sub, smul_neg]; abel
    rw [heq, inner_sub_right, inner_smul_right, hskew, mul_zero, sub_zero]
  have hpair : -⟪monotoneLyapunovGrad μ gradF xStar (WithLp.toLp 2 (x, y)),
        monotoneAccFlowField μ gradF N (WithLp.toLp 2 (x, y))⟫_ℝ =
      ⟪gradF x - gradF xStar, x - xStar⟫_ℝ + μ * ⟪y - xStar, y - x⟫_ℝ := by
    simp only [monotoneLyapunovGrad_apply, monotoneAccFlowField_apply, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, real_inner_smul_left]
    rw [hinner_y, strong_lyapunov_inner_id hμ (gradF x - gradF xStar) (y - x) (y - xStar),
      show (y - xStar) - (y - x) = x - xStar by abel]
  rw [hpair, monotoneLyapunov_def]
  exact bregman_strong_lyapunov_piece hF hxStar hx y

/-- `WithLp 2 (E × E)` formulation of `monotoneAccFlow_strong_lyapunov` for
`strong_lyapunov_exp_decay`. -/
theorem monotoneAccFlow_strong_lyapunov_withLp {μ : ℝ} (hμ : 0 < μ) {F : E → ℝ} {gradF : E → E}
    (hF : StrongConvexOn univ μ F) (hF_grad : ∀ z : E, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    {xStar : E} {N : E →L[ℝ] E} (hN : ∀ v : E, ⟪N v, v⟫_ℝ = 0)
    (hzero : monotoneOp gradF N xStar = 0) (w : WithLp 2 (E × E)) :
    1 * monotoneLyapunov μ F xStar w.fst w.snd ≤
      -⟪monotoneLyapunovGrad μ gradF xStar w, monotoneAccFlowField μ gradF N w⟫_ℝ := by
  have hstrong := monotoneAccFlow_strong_lyapunov hμ.ne' hF (hF_grad xStar) hN hzero
    (x := w.fst) (y := w.snd) (hF_grad w.fst)
  have hnonneg : 0 ≤ (μ / 2) * ‖w.snd - w.fst‖ ^ 2 := by positivity
  have hrew : WithLp.toLp 2 (w.fst, w.snd) = w := rfl
  rw [hrew] at hstrong; linarith

/-- Exponential Lyapunov decay of the monotone operator accelerated flow:
`ℰ(x t, y t) ≤ Real.exp (-t) * ℰ(x 0, y 0)` for all `t ≥ 0`. -/
theorem monotoneAccFlow_exp_decay {μ : ℝ} (hμ : 0 < μ) {F : E → ℝ} {gradF : E → E}
    (hF : StrongConvexOn univ μ F) (hF_grad : ∀ z : E, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    {xStar : E} {N : E →L[ℝ] E} (hN : ∀ v : E, ⟪N v, v⟫_ℝ = 0)
    (hzero : monotoneOp gradF N xStar = 0) {x y : ℝ → E}
    (hflow : IsMonotoneAccFlow μ gradF N x y) : ∀ t ≥ (0 : ℝ),
    monotoneLyapunov μ F xStar (x t) (y t) ≤
      Real.exp (-t) * monotoneLyapunov μ F xStar (x 0) (y 0) := fun t ht ↦ by
  simpa using strong_lyapunov_exp_decay
    (fun w ↦ hasFDerivAt_monotoneLyapunov (hF_grad xStar) (hF_grad w.fst))
    (monotoneAccFlow_strong_lyapunov_withLp hμ hF hF_grad hN hzero)
    ((isMonotoneAccFlow_iff_hasDerivAt_withLp μ gradF N x y).mp hflow) t ht

/-- Hilbert-space exponential decay of `IsMonotoneAccFlow` assuming `N.adjoint = -N`. -/
theorem monotoneAccFlow_exp_decay_of_adjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {μ : ℝ} (hμ : 0 < μ) {F : H → ℝ} {gradF : H → H}
    (hF : StrongConvexOn univ μ F) (hF_grad : ∀ z : H, HasFDerivAt F (innerSL ℝ (gradF z)) z)
    {xStar : H} {N : H →L[ℝ] H} (hN : N.adjoint = -N) (hzero : monotoneOp gradF N xStar = 0)
    {x y : ℝ → H} (hflow : IsMonotoneAccFlow μ gradF N x y) : ∀ t ≥ (0 : ℝ),
    monotoneLyapunov μ F xStar (x t) (y t) ≤
      Real.exp (-t) * monotoneLyapunov μ F xStar (x 0) (y 0) :=
  monotoneAccFlow_exp_decay hμ hF hF_grad (inner_self_eq_zero_of_adjoint_eq_neg hN) hzero hflow

end TheoremG1

end MonotoneAccFlow

/-! ### 3. Linear symmetric-part quadratic matrix calculation (Appendix G.1, L1711–1752) -/

section MonotoneFlowMatrixCalc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block matrix `M = [A, -A; -μ I + A, μ I + N]` when `∇F(x) = A x`. -/
def monotoneFlowQuadMatrix (μ : ℝ) (A Nmat : Matrix ι ι ℝ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks A (-A) (-μ • (1 : Matrix ι ι ℝ) + A) (μ • (1 : Matrix ι ι ℝ) + Nmat)

omit [Fintype ι] in
/-- Definitional formula for `monotoneFlowQuadMatrix`. -/
theorem monotoneFlowQuadMatrix_def (μ : ℝ) (A Nmat : Matrix ι ι ℝ) :
    monotoneFlowQuadMatrix μ A Nmat =
      fromBlocks A (-A) (-μ • (1 : Matrix ι ι ℝ) + A) (μ • (1 : Matrix ι ι ℝ) + Nmat) := rfl

/-- Block factorization `diag(A, μ I) * [I, -I; -I + μ⁻¹ A, I + μ⁻¹ N] = M` for `μ ≠ 0`. -/
theorem monotoneFlowQuadMatrix_eq_mul {μ : ℝ} (hμ : μ ≠ 0) (A Nmat : Matrix ι ι ℝ) :
    fromBlocks A 0 0 (μ • (1 : Matrix ι ι ℝ)) *
        fromBlocks (1 : Matrix ι ι ℝ) (-1) (-1 + μ⁻¹ • A) (1 + μ⁻¹ • Nmat) =
      monotoneFlowQuadMatrix μ A Nmat := by
  rw [fromBlocks_multiply, monotoneFlowQuadMatrix_def]
  congr 1 <;> simp [smul_add, smul_smul, mul_inv_cancel₀ hμ]

omit [DecidableEq ι] in
/-- For any real matrix `M`, `v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (((1 / 2) • (M + Mᵀ)) *ᵥ v)`. -/
theorem dotProduct_mulVec_eq_symPart (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    v ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (((1 / 2 : ℝ) • (M + Mᵀ)) *ᵥ v) := by
  have htr : v ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ v) := by
    rw [dotProduct_mulVec, vecMul_transpose, dotProduct_comm]
  rw [smul_mulVec, add_mulVec, dotProduct_smul, dotProduct_add, htr]
  simp only [smul_eq_mul]; ring

omit [Fintype ι] in
/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of `monotoneFlowQuadMatrix μ A Nmat`. -/
theorem symPart_monotoneFlowQuadMatrix {μ : ℝ} {A Nmat : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hN : Nmatᵀ = -Nmat) :
    (1 / 2 : ℝ) • (monotoneFlowQuadMatrix μ A Nmat + (monotoneFlowQuadMatrix μ A Nmat)ᵀ) =
      fromBlocks A (-(μ / 2) • (1 : Matrix ι ι ℝ)) (-(μ / 2) • (1 : Matrix ι ι ℝ))
        (μ • (1 : Matrix ι ι ℝ)) := by
  have hAT : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have h1T : (1 : Matrix ι ι ℝ)ᵀ = 1 := Matrix.transpose_one
  rw [monotoneFlowQuadMatrix_def, fromBlocks_transpose, transpose_neg, transpose_add,
    transpose_add, transpose_smul, transpose_smul, hAT, h1T, hN, fromBlocks_add, fromBlocks_smul]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij] <;> ring

omit [Fintype ι] in
/-- Exact block difference between `(1 / 2) • (M + Mᵀ)` and the two-term lower bound. -/
theorem symPart_monotoneFlowQuadMatrix_sub_eq {μ : ℝ} {A Nmat : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hN : Nmatᵀ = -Nmat) :
    (1 / 2 : ℝ) • (monotoneFlowQuadMatrix μ A Nmat + (monotoneFlowQuadMatrix μ A Nmat)ᵀ) -
        ((1 / 2 : ℝ) • fromBlocks A 0 0 (μ • (1 : Matrix ι ι ℝ)) +
          (1 / 2 : ℝ) • fromBlocks (μ • (1 : Matrix ι ι ℝ)) (-μ • (1 : Matrix ι ι ℝ))
            (-μ • (1 : Matrix ι ι ℝ)) (μ • (1 : Matrix ι ι ℝ))) =
      fromBlocks ((1 / 2 : ℝ) • (A - μ • (1 : Matrix ι ι ℝ))) 0 0 0 := by
  rw [symPart_monotoneFlowQuadMatrix hA hN, fromBlocks_smul, fromBlocks_smul, fromBlocks_add,
    sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;> simp [hij] <;> ring

omit [Fintype ι] [DecidableEq ι] in
/-- A block matrix `fromBlocks P 0 0 0` is positive semidefinite whenever `P` is. -/
theorem posSemidef_fromBlocks_topLeft {P : Matrix ι ι ℝ} (hP : P.PosSemidef) :
    (fromBlocks P (0 : Matrix ι ι ℝ) 0 0).PosSemidef := by
  refine ⟨IsHermitian.fromBlocks hP.1 (by simp) isHermitian_zero, fun v ↦ ?_⟩
  obtain ⟨⟨v₁, v₂⟩, hv⟩ := Finsupp.sumFinsuppEquivProdFinsupp.symm.surjective v
  rw [← hv, Finsupp.sumFinsuppEquivProdFinsupp_symm_apply]
  simpa [Finsupp.sum_sumElim, Function.comp_def, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
    fromBlocks_apply₂₁, fromBlocks_apply₂₂] using hP.2 v₁

omit [Fintype ι] in
/-- Loewner bound: `(1 / 2) • diag(A, μ I) + (1 / 2) • [μ I, -μ I; -μ I, μ I] ⪯ symPart M`. -/
theorem posSemidef_symPart_monotoneFlowQuadMatrix_sub {μ : ℝ} {A Nmat : Matrix ι ι ℝ}
    (hAμ : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef) (hN : Nmatᵀ = -Nmat) :
    ((1 / 2 : ℝ) • (monotoneFlowQuadMatrix μ A Nmat + (monotoneFlowQuadMatrix μ A Nmat)ᵀ) -
        ((1 / 2 : ℝ) • fromBlocks A 0 0 (μ • (1 : Matrix ι ι ℝ)) +
          (1 / 2 : ℝ) • fromBlocks (μ • (1 : Matrix ι ι ℝ)) (-μ • (1 : Matrix ι ι ℝ))
            (-μ • (1 : Matrix ι ι ℝ)) (μ • (1 : Matrix ι ι ℝ)))).PosSemidef := by
  have hA : A.IsHermitian := by
    rw [← sub_add_cancel A (μ • (1 : Matrix ι ι ℝ))]
    exact hAμ.1.add (IsSelfAdjoint.smul (show IsSelfAdjoint μ from rfl) isHermitian_one)
  rw [symPart_monotoneFlowQuadMatrix_sub_eq hA hN]
  exact posSemidef_fromBlocks_topLeft (posSemidef_smul_real (by norm_num) hAμ)

/-- Quadratic-form version of the matrix symmetric-part inequality on `ι ⊕ ι → ℝ`. -/
theorem dotProduct_monotoneFlowQuadMatrix_ge {μ : ℝ} {A Nmat : Matrix ι ι ℝ}
    (hAμ : (A - μ • (1 : Matrix ι ι ℝ)).PosSemidef) (hN : Nmatᵀ = -Nmat) (x y : ι → ℝ) :
    (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x) + μ * (y ⬝ᵥ y)) + (μ / 2) * ((x - y) ⬝ᵥ (x - y)) ≤
      Sum.elim x y ⬝ᵥ (monotoneFlowQuadMatrix μ A Nmat *ᵥ Sum.elim x y) := by
  have hpsd := (posSemidef_symPart_monotoneFlowQuadMatrix_sub hAμ hN).dotProduct_mulVec_nonneg
    (Sum.elim x y)
  simp only [star_trivial] at hpsd
  have hsym := dotProduct_mulVec_eq_symPart (monotoneFlowQuadMatrix μ A Nmat) (Sum.elim x y)
  have h1 : Sum.elim x y ⬝ᵥ
      (((1 / 2 : ℝ) • fromBlocks A 0 0 (μ • (1 : Matrix ι ι ℝ))) *ᵥ Sum.elim x y) =
      (1 / 2 : ℝ) * (x ⬝ᵥ (A *ᵥ x) + μ * (y ⬝ᵥ y)) := by
    rw [smul_mulVec, fromBlocks_mulVec, dotProduct_smul, dotProduct_block]
    simp [smul_mulVec, one_mulVec, smul_eq_mul]
  have h2 : Sum.elim x y ⬝ᵥ (((1 / 2 : ℝ) • fromBlocks (μ • (1 : Matrix ι ι ℝ))
        (-μ • (1 : Matrix ι ι ℝ)) (-μ • (1 : Matrix ι ι ℝ)) (μ • (1 : Matrix ι ι ℝ))) *ᵥ
        Sum.elim x y) = (μ / 2) * ((x - y) ⬝ᵥ (x - y)) := by
    rw [smul_mulVec, fromBlocks_mulVec, dotProduct_smul, dotProduct_block]
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, neg_smul, smul_mulVec, one_mulVec,
      neg_mulVec, smul_eq_mul, dotProduct_add, dotProduct_smul, dotProduct_neg, dotProduct_sub,
      sub_dotProduct]
    rw [dotProduct_comm y x]; ring
  rw [sub_mulVec, add_mulVec, dotProduct_sub, dotProduct_add, h1, h2] at hpsd; linarith

end MonotoneFlowMatrixCalc

/-! ### 4. Bilinear saddle-point problem, KKT system, and unique existence (Section 3) -/

section SaddlePointAndKKT

section LagrangianAndKKT

/-- Saddle-point Lagrangian `ℒ(u, p) = f u - g p + ⟪B u, p⟫_ℝ`. -/
def saddleLagrangian {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] (f : U → ℝ) (g : P → ℝ)
    (B : U →L[ℝ] P) (u : U) (p : P) : ℝ := f u - g p + ⟪B u, p⟫_ℝ

/-- Definitional formula for `saddleLagrangian`. -/
theorem saddleLagrangian_def {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] (f : U → ℝ) (g : P → ℝ) (B : U →L[ℝ] P) :
    saddleLagrangian f g B = fun u p ↦ f u - g p + ⟪B u, p⟫_ℝ := rfl

/-- Application identity for `saddleLagrangian`. -/
@[simp, grind =]
theorem saddleLagrangian_apply {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] (f : U → ℝ) (g : P → ℝ) (B : U →L[ℝ] P)
    (u : U) (p : P) : saddleLagrangian f g B u p = f u - g p + ⟪B u, p⟫_ℝ := rfl

section KKTDefs

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- First-order KKT conditions `gradf u + Bstar p = 0 ∧ B u - gradg p = 0`. -/
def IsSaddleKKT (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (u : U) (p : P) : Prop := gradf u + Bstar p = 0 ∧ B u - gradg p = 0

/-- Definitional formula for `IsSaddleKKT`. -/
theorem isSaddleKKT_def (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (u : U) (p : P) :
    IsSaddleKKT gradf gradg B Bstar u p = (gradf u + Bstar p = 0 ∧ B u - gradg p = 0) := rfl

/-- Logical characterization of `IsSaddleKKT`. -/
theorem isSaddleKKT_iff (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (u : U) (p : P) :
    IsSaddleKKT gradf gradg B Bstar u p ↔ gradf u + Bstar p = 0 ∧ B u - gradg p = 0 := Iff.rfl

end KKTDefs

/-- First-order KKT characterization of global saddle points for convex Fréchet-differentiable
`f, g` with adjoint coupling `∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ`. -/
theorem isSaddlePointOn_iff_isSaddleKKT {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P} {B : U →L[ℝ] P}
    {Bstar : P →L[ℝ] U} (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g)
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) {u : U} {p : P}
    (hu : HasFDerivAt f (innerSL ℝ (gradf u)) u) (hp : HasFDerivAt g (innerSL ℝ (gradg p)) p) :
    IsSaddlePointOn univ univ (saddleLagrangian f g B) u p ↔
      IsSaddleKKT gradf gradg B Bstar u p := by
  constructor
  · intro hsad
    have hu_min : IsMinOn (fun x ↦ f x + ⟪B x, p⟫_ℝ) univ u := by
      rw [isMinOn_iff]; intro x _
      have hle := hsad x (mem_univ x) p (mem_univ p)
      simp only [saddleLagrangian_apply] at hle; linarith
    have hlin_u : ∀ x, ⟪B x, p⟫_ℝ = innerSL ℝ (Bstar p) x := fun x ↦ by
      rw [innerSL_apply_apply, hB, real_inner_comm]
    have hu_deriv : HasFDerivAt (fun x ↦ f x + ⟪B x, p⟫_ℝ)
        (innerSL ℝ (gradf u + Bstar p)) u := by
      simp_rw [hlin_u]
      exact (hu.add ((innerSL ℝ (Bstar p)).hasFDerivAt (x := u))).congr_fderiv (by ext dx; simp)
    have hp_min : IsMinOn (fun y ↦ g y - ⟪B u, y⟫_ℝ) univ p := by
      rw [isMinOn_iff]; intro y _
      have hle := hsad u (mem_univ u) y (mem_univ y)
      simp only [saddleLagrangian_apply] at hle; linarith
    have hlin_p : ∀ y, ⟪B u, y⟫_ℝ = innerSL ℝ (B u) y :=
      fun y ↦ (innerSL_apply_apply ℝ (B u) y).symm
    have hp_deriv : HasFDerivAt (fun y ↦ g y - ⟪B u, y⟫_ℝ)
        (innerSL ℝ (gradg p - B u)) p := by
      simp_rw [hlin_p]
      exact (hp.sub ((innerSL ℝ (B u)).hasFDerivAt (x := p))).congr_fderiv (by ext dy; simp)
    have h1 := grad_eq_zero_of_isMinOn (g := fun _ ↦ gradf u + Bstar p) hu_deriv hu_min
    have h2' := grad_eq_zero_of_isMinOn (g := fun _ ↦ gradg p - B u) hp_deriv hp_min
    exact ⟨h1, by rw [← neg_sub, h2', neg_zero]⟩
  · rintro ⟨h1, h2⟩ x _ y _
    have hgf : gradf u = -Bstar p := eq_neg_of_add_eq_zero_left h1
    have hgg : gradg p = B u := (sub_eq_zero.mp h2).symm
    have htan_f := hf.add_inner_le_of_hasFDerivAt hu x
    have htan_g := hg.add_inner_le_of_hasFDerivAt hp y
    have hinner_f : ⟪gradf u, x - u⟫_ℝ = ⟪B u, p⟫_ℝ - ⟪B x, p⟫_ℝ := by
      rw [hgf, inner_neg_left, real_inner_comm (x - u) (Bstar p), ← hB, map_sub, inner_sub_left]
      ring
    have hinner_g : ⟪gradg p, y - p⟫_ℝ = ⟪B u, y⟫_ℝ - ⟪B u, p⟫_ℝ := by
      rw [hgg, inner_sub_right]
    simp only [saddleLagrangian_apply]; linarith

/-- Hilbert-space saddle-point KKT equivalence using `B.adjoint`. -/
theorem isSaddlePointOn_iff_isSaddleKKT_adjoint {U P : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [CompleteSpace U] [NormedAddCommGroup P] [InnerProductSpace ℝ P]
    [CompleteSpace P] {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (B : U →L[ℝ] P) (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ univ g) {u : U} {p : P}
    (hu : HasFDerivAt f (innerSL ℝ (gradf u)) u) (hp : HasFDerivAt g (innerSL ℝ (gradg p)) p) :
    IsSaddlePointOn univ univ (saddleLagrangian f g B) u p ↔
      IsSaddleKKT gradf gradg B B.adjoint u p :=
  isSaddlePointOn_iff_isSaddleKKT hf hg
    (fun u' p' ↦ (B.adjoint_inner_right u' p').symm) hu hp

end LagrangianAndKKT

section SaddleMonotoneOperator

section SaddleOpDefs

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Monotone saddle-point operator `J ∇L(u, p) = (gradf u + Bstar p, gradg p - B u)`. -/
def saddleMonotoneOp (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U)
    (z : WithLp 2 (U × P)) : WithLp 2 (U × P) :=
  WithLp.toLp 2 (gradf z.fst + Bstar z.snd, gradg z.snd - B z.fst)

/-- Definitional formula for `saddleMonotoneOp`. -/
theorem saddleMonotoneOp_def (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) : saddleMonotoneOp gradf gradg B Bstar = fun z : WithLp 2 (U × P) ↦
      WithLp.toLp 2 (gradf z.fst + Bstar z.snd, gradg z.snd - B z.fst) := rfl

/-- Application identity for `saddleMonotoneOp`. -/
@[simp, grind =]
theorem saddleMonotoneOp_apply (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (z : WithLp 2 (U × P)) :
    saddleMonotoneOp gradf gradg B Bstar z =
      WithLp.toLp 2 (gradf z.fst + Bstar z.snd, gradg z.snd - B z.fst) := rfl

/-- Zeros of `saddleMonotoneOp` are precisely the KKT saddle points. -/
theorem saddleMonotoneOp_eq_zero_iff (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (z : WithLp 2 (U × P)) :
    saddleMonotoneOp gradf gradg B Bstar z = 0 ↔
      IsSaddleKKT gradf gradg B Bstar z.fst z.snd := by
  rw [saddleMonotoneOp_apply, isSaddleKKT_iff, ← WithLp.ofLp_eq_zero]
  simp only [Prod.mk_eq_zero, and_congr_right_iff]; intro _; rw [← neg_eq_zero, neg_sub]

end SaddleOpDefs

section SaddleOpInner

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- If `⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ` for all `u, p`, then `‖Bstar‖ = ‖B‖`. -/
theorem opNorm_eq_of_inner_adjoint {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) : ‖Bstar‖ = ‖B‖ :=
  le_antisymm
    (opNorm_le_of_inner fun p u ↦ by rw [real_inner_comm u (Bstar p), ← hB, real_inner_comm])
    (opNorm_le_of_inner hB)

/-- `(min μf μg)`-strong monotonicity of `saddleMonotoneOp` on `WithLp 2 (U × P)`. -/
theorem isStronglyMonotoneOperatorOn_saddleMonotoneOp {μf μg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_grad : ∀ u : U, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hg_grad : ∀ p : P, HasFDerivAt g (innerSL ℝ (gradg p)) p)
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) :
    GameTheory.IsStronglyMonotoneOperatorOn univ (min μf μg)
      (saddleMonotoneOp gradf gradg B Bstar) := by
  rw [GameTheory.isStronglyMonotoneOperatorOn_iff]; intro z₁ _ z₂ _
  have hcross : ⟪Bstar (z₁.snd - z₂.snd), z₁.fst - z₂.fst⟫_ℝ -
      ⟪B (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ = 0 := by
    rw [real_inner_comm (z₁.fst - z₂.fst) (Bstar (z₁.snd - z₂.snd)), ← hB, sub_self]
  have h1 : gradf z₁.fst + Bstar z₁.snd - (gradf z₂.fst + Bstar z₂.snd) =
      (gradf z₁.fst - gradf z₂.fst) + Bstar (z₁.snd - z₂.snd) := by rw [map_sub]; abel
  have h2 : gradg z₁.snd - B z₁.fst - (gradg z₂.snd - B z₂.fst) =
      (gradg z₁.snd - gradg z₂.snd) - B (z₁.fst - z₂.fst) := by rw [map_sub]; abel
  have hA : ⟪(gradf z₁.fst - gradf z₂.fst) + Bstar (z₁.snd - z₂.snd), z₁.fst - z₂.fst⟫_ℝ =
      ⟪gradf z₁.fst - gradf z₂.fst, z₁.fst - z₂.fst⟫_ℝ +
        ⟪Bstar (z₁.snd - z₂.snd), z₁.fst - z₂.fst⟫_ℝ := inner_add_left _ _ _
  have hB' : ⟪(gradg z₁.snd - gradg z₂.snd) - B (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ =
      ⟪gradg z₁.snd - gradg z₂.snd, z₁.snd - z₂.snd⟫_ℝ -
        ⟪B (z₁.fst - z₂.fst), z₁.snd - z₂.snd⟫_ℝ := inner_sub_left _ _ _
  have hinner : ⟪saddleMonotoneOp gradf gradg B Bstar z₁ -
      saddleMonotoneOp gradf gradg B Bstar z₂, z₁ - z₂⟫_ℝ =
      ⟪gradf z₁.fst - gradf z₂.fst, z₁.fst - z₂.fst⟫_ℝ +
        ⟪gradg z₁.snd - gradg z₂.snd, z₁.snd - z₂.snd⟫_ℝ := by
    simp only [saddleMonotoneOp_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst,
      WithLp.ofLp_snd, WithLp.sub_fst, WithLp.sub_snd, WithLp.toLp_fst, WithLp.toLp_snd]
    rw [h1, h2, hA, hB']; linarith
  have hf_mono := mul_norm_sub_sq_le_inner_grad_sub hf hf_grad z₁.fst z₂.fst
  have hg_mono := mul_norm_sub_sq_le_inner_grad_sub hg hg_grad z₁.snd z₂.snd
  have hmin : min μf μg * ‖z₁ - z₂‖ ^ 2 ≤
      μf * ‖z₁.fst - z₂.fst‖ ^ 2 + μg * ‖z₁.snd - z₂.snd‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left μf μg) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (min_le_right μf μg) (sq_nonneg _))
  linarith

/-- Tight Lipschitz bound `(max Lf Lg + ‖B‖)` for `saddleMonotoneOp` on `WithLp 2 (U × P)`. -/
theorem norm_saddleMonotoneOp_sub_le {Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (z₁ z₂ : WithLp 2 (U × P)) :
    ‖saddleMonotoneOp gradf gradg B Bstar z₁ - saddleMonotoneOp gradf gradg B Bstar z₂‖ ≤
      (max Lf Lg + ‖B‖) * ‖z₁ - z₂‖ := by
  let dgrad : WithLp 2 (U × P) :=
    WithLp.toLp 2 (gradf z₁.fst - gradf z₂.fst, gradg z₁.snd - gradg z₂.snd)
  let dcoup : WithLp 2 (U × P) :=
    WithLp.toLp 2 (Bstar (z₁.snd - z₂.snd), -B (z₁.fst - z₂.fst))
  have hsplit : saddleMonotoneOp gradf gradg B Bstar z₁ -
      saddleMonotoneOp gradf gradg B Bstar z₂ = dgrad + dcoup := by
    apply WithLp.ofLp_injective 2; ext <;> simp [dgrad, dcoup, map_sub] <;> abel
  have hdgrad : ‖dgrad‖ ≤ max Lf Lg * ‖z₁ - z₂‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (le_max_of_le_left hf_smooth.nonneg) (norm_nonneg _))
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 := (hf_smooth.lipschitz z₁.fst z₂.fst).trans
      (mul_le_mul_of_nonneg_right (le_max_left Lf Lg) (norm_nonneg _))
    have h2 := (hg_smooth.lipschitz z₁.snd z₂.snd).trans
      (mul_le_mul_of_nonneg_right (le_max_right Lf Lg) (norm_nonneg _))
    simpa [dgrad, mul_pow, mul_add] using
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (pow_le_pow_left₀ (norm_nonneg _) h2 2)
  have hdcoup : ‖dcoup‖ ≤ ‖B‖ * ‖z₁ - z₂‖ := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg B) (norm_nonneg _))
    rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
    have h1 : ‖Bstar (z₁.snd - z₂.snd)‖ ≤ ‖B‖ * ‖z₁.snd - z₂.snd‖ := by
      simpa [opNorm_eq_of_inner_adjoint hB] using Bstar.le_opNorm (z₁.snd - z₂.snd)
    have h2 : ‖-B (z₁.fst - z₂.fst)‖ ≤ ‖B‖ * ‖z₁.fst - z₂.fst‖ := by
      rw [norm_neg]; exact B.le_opNorm _
    simpa [dcoup, mul_pow, mul_add, add_comm] using
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) h2 2) (pow_le_pow_left₀ (norm_nonneg _) h1 2)
  rw [hsplit]
  calc ‖dgrad + dcoup‖ ≤ ‖dgrad‖ + ‖dcoup‖ := norm_add_le _ _
    _ ≤ max Lf Lg * ‖z₁ - z₂‖ + ‖B‖ * ‖z₁ - z₂‖ := add_le_add hdgrad hdcoup
    _ = (max Lf Lg + ‖B‖) * ‖z₁ - z₂‖ := by ring

/-- Additive Lipschitz bound `(Lf + Lg + ‖B‖)` for `saddleMonotoneOp`. -/
theorem norm_saddleMonotoneOp_sub_le_add {Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (z₁ z₂ : WithLp 2 (U × P)) :
    ‖saddleMonotoneOp gradf gradg B Bstar z₁ - saddleMonotoneOp gradf gradg B Bstar z₂‖ ≤
      (Lf + Lg + ‖B‖) * ‖z₁ - z₂‖ := by
  have hmax : max Lf Lg ≤ Lf + Lg :=
    max_le (le_add_of_nonneg_right hg_smooth.nonneg) (le_add_of_nonneg_left hf_smooth.nonneg)
  exact (norm_saddleMonotoneOp_sub_le hf_smooth hg_smooth hB z₁ z₂).trans
    (mul_le_mul_of_nonneg_right (add_le_add_left hmax ‖B‖) (norm_nonneg _))

/-- `LipschitzWith` formulation for `saddleMonotoneOp` with constant `max Lf Lg + ‖B‖`. -/
theorem lipschitzWith_saddleMonotoneOp {Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) :
    LipschitzWith
      ⟨max Lf Lg + ‖B‖, add_nonneg (le_max_of_le_left hf_smooth.nonneg) (norm_nonneg B)⟩
      (saddleMonotoneOp gradf gradg B Bstar) :=
  LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm]; exact norm_saddleMonotoneOp_sub_le hf_smooth hg_smooth hB z₁ z₂

end SaddleOpInner

section SaddleHilbert

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Hilbert-space `(min μf μg)`-strong monotonicity of `saddleMonotoneOp` using `B.adjoint`. -/
theorem isStronglyMonotoneOperatorOn_saddleMonotoneOp_adjoint {μf μg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_grad : ∀ u : U, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hg_grad : ∀ p : P, HasFDerivAt g (innerSL ℝ (gradg p)) p) (B : U →L[ℝ] P) :
    GameTheory.IsStronglyMonotoneOperatorOn univ (min μf μg)
      (saddleMonotoneOp gradf gradg B B.adjoint) :=
  isStronglyMonotoneOperatorOn_saddleMonotoneOp hf hg hf_grad hg_grad
    (fun u p ↦ (B.adjoint_inner_right u p).symm)

/-- **Existence and uniqueness of a saddle KKT point** on arbitrary real Hilbert spaces `U, P`. -/
theorem existsUnique_isSaddleKKT_of_strongConvexOn {μf μg Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hμf : 0 < μf) (hμg : 0 < μg)
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) :
    ∃! z : U × P, IsSaddleKKT gradf gradg B Bstar z.1 z.2 := by
  by_cases hsub : Subsingleton U ∧ Subsingleton P
  · obtain ⟨_, _⟩ := hsub
    exact ⟨(0, 0), ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩,
      fun z _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  · have hμL : min μf μg ≤ max Lf Lg + ‖B‖ := by
      rcases subsingleton_or_nontrivial U with hU | _
      · have : Nontrivial P := not_subsingleton_iff_nontrivial.mp fun hP ↦ hsub ⟨hU, hP⟩
        exact (min_le_right μf μg).trans ((hg.le_of_hasLipschitzGrad hg_smooth).trans
          ((le_max_right Lf Lg).trans (le_add_of_nonneg_right (norm_nonneg B))))
      · exact (min_le_left μf μg).trans ((hf.le_of_hasLipschitzGrad hf_smooth).trans
          ((le_max_left Lf Lg).trans (le_add_of_nonneg_right (norm_nonneg B))))
    obtain ⟨w, hw, huniq⟩ := GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
      Set.univ_nonempty isComplete_univ convex_univ (lt_min hμf hμg) hμL
      (isStronglyMonotoneOperatorOn_saddleMonotoneOp hf hg hf_smooth.hasFDerivAt
        hg_smooth.hasFDerivAt hB)
      (fun z₁ _ z₂ _ ↦ norm_saddleMonotoneOp_sub_le hf_smooth hg_smooth hB z₁ z₂)
    rw [isVariationalInequalitySol_univ_iff_eq_zero, saddleMonotoneOp_eq_zero_iff] at hw
    refine ⟨(w.fst, w.snd), hw, fun z hz ↦ ?_⟩
    exact congrArg WithLp.ofLp <| huniq (WithLp.toLp 2 z)
      ((isVariationalInequalitySol_univ_iff_eq_zero _ _).mpr
        ((saddleMonotoneOp_eq_zero_iff gradf gradg B Bstar (WithLp.toLp 2 z)).mpr hz))

/-- **Existence and uniqueness of the saddle point** (`IsSaddlePointOn` and `IsSaddleKKT`) on
arbitrary real Hilbert spaces `U, P`. -/
theorem existsUnique_saddlePoint_of_strongConvexOn {μf μg Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hμf : 0 < μf) (hμg : 0 < μg)
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (B : U →L[ℝ] P) :
    ∃! z : U × P, IsSaddlePointOn univ univ (saddleLagrangian f g B) z.1 z.2 ∧
      IsSaddleKKT gradf gradg B B.adjoint z.1 z.2 := by
  obtain ⟨zStar, hkkt, huniq⟩ := existsUnique_isSaddleKKT_of_strongConvexOn hμf hμg hf hg
    hf_smooth hg_smooth (fun u p ↦ (B.adjoint_inner_right u p).symm)
  have hsad : IsSaddlePointOn univ univ (saddleLagrangian f g B) zStar.1 zStar.2 :=
    (isSaddlePointOn_iff_isSaddleKKT_adjoint B (hf.convexOn (fun _ ↦ by positivity))
      (hg.convexOn (fun _ ↦ by positivity)) (hf_smooth.hasFDerivAt zStar.1)
      (hg_smooth.hasFDerivAt zStar.2)).mpr hkkt
  exact ⟨zStar, ⟨hsad, hkkt⟩, fun z hz ↦ huniq z hz.2⟩

/-- Pure `IsSaddlePointOn` uniqueness corollary on arbitrary real Hilbert spaces. -/
theorem existsUnique_isSaddlePointOn_of_strongConvexOn {μf μg Lf Lg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} (hμf : 0 < μf) (hμg : 0 < μg)
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_smooth : TauCeti.HasLipschitzGrad Lf f gradf)
    (hg_smooth : TauCeti.HasLipschitzGrad Lg g gradg) (B : U →L[ℝ] P) :
    ∃! z : U × P, IsSaddlePointOn univ univ (saddleLagrangian f g B) z.1 z.2 := by
  obtain ⟨zStar, ⟨hsad, _⟩, huniq⟩ := existsUnique_saddlePoint_of_strongConvexOn hμf hμg hf hg
    hf_smooth hg_smooth B
  refine ⟨zStar, hsad, fun z hz ↦ huniq z ⟨hz, ?_⟩⟩
  exact (isSaddlePointOn_iff_isSaddleKKT_adjoint B (hf.convexOn (fun _ ↦ by positivity))
    (hg.convexOn (fun _ ↦ by positivity)) (hf_smooth.hasFDerivAt z.1)
    (hg_smooth.hasFDerivAt z.2)).mp hz

end SaddleHilbert

end SaddleMonotoneOperator

end SaddlePointAndKKT

/-! ### 5. HB-saddle flow, Theorem G.2, and `μf = μg` block specialization (Sec. 3 & App. G.2) -/

section HBSaddleFlow

section SaddleFlowDefs

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Continuous-time heavy-ball saddle-point flow on `[0, ∞)`. -/
def IsHBSaddleFlow (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℝ → U) (p q : ℝ → P) : Prop :=
  ∀ t ≥ (0 : ℝ), HasDerivAt u (v t - u t) t ∧ HasDerivAt p (q t - p t) t ∧
    HasDerivAt v (u t - v t - μf⁻¹ • (gradf (u t) + Bstar (q t))) t ∧
    HasDerivAt q (p t - q t - μg⁻¹ • (gradg (p t) - B (v t))) t

/-- Definitional formula for `IsHBSaddleFlow`. -/
theorem isHBSaddleFlow_def (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℝ → U) (p q : ℝ → P) :
    IsHBSaddleFlow μf μg gradf gradg B Bstar u v p q =
      (∀ t ≥ (0 : ℝ), HasDerivAt u (v t - u t) t ∧ HasDerivAt p (q t - p t) t ∧
        HasDerivAt v (u t - v t - μf⁻¹ • (gradf (u t) + Bstar (q t))) t ∧
        HasDerivAt q (p t - q t - μg⁻¹ • (gradg (p t) - B (v t))) t) := rfl

/-- Logical characterization of `IsHBSaddleFlow`. -/
theorem isHBSaddleFlow_iff (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (u v : ℝ → U) (p q : ℝ → P) :
    IsHBSaddleFlow μf μg gradf gradg B Bstar u v p q ↔
      ∀ t ≥ (0 : ℝ), HasDerivAt u (v t - u t) t ∧ HasDerivAt p (q t - p t) t ∧
        HasDerivAt v (u t - v t - μf⁻¹ • (gradf (u t) + Bstar (q t))) t ∧
        HasDerivAt q (p t - q t - μg⁻¹ • (gradg (p t) - B (v t))) t := Iff.rfl

/-- Product vector field `G((u, p), (v, q))` for the HB-saddle flow. -/
def hbSaddleFlowField (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))) :
    WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (w.snd.fst - w.fst.fst, w.snd.snd - w.fst.snd),
    WithLp.toLp 2 (w.fst.fst - w.snd.fst - μf⁻¹ • (gradf w.fst.fst + Bstar w.snd.snd),
      w.fst.snd - w.snd.snd - μg⁻¹ • (gradg w.fst.snd - B w.snd.fst)))

/-- Definitional formula for `hbSaddleFlowField`. -/
theorem hbSaddleFlowField_def (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) : hbSaddleFlowField μf μg gradf gradg B Bstar =
      fun w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P)) ↦
        WithLp.toLp 2 (WithLp.toLp 2 (w.snd.fst - w.fst.fst, w.snd.snd - w.fst.snd),
          WithLp.toLp 2 (w.fst.fst - w.snd.fst - μf⁻¹ • (gradf w.fst.fst + Bstar w.snd.snd),
            w.fst.snd - w.snd.snd - μg⁻¹ • (gradg w.fst.snd - B w.snd.fst))) := rfl

/-- Application identity for `hbSaddleFlowField`. -/
@[simp, grind =]
theorem hbSaddleFlowField_apply (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (B : U →L[ℝ] P)
    (Bstar : P →L[ℝ] U) (w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))) :
    hbSaddleFlowField μf μg gradf gradg B Bstar w =
      WithLp.toLp 2 (WithLp.toLp 2 (w.snd.fst - w.fst.fst, w.snd.snd - w.fst.snd),
        WithLp.toLp 2 (w.fst.fst - w.snd.fst - μf⁻¹ • (gradf w.fst.fst + Bstar w.snd.snd),
          w.fst.snd - w.snd.snd - μg⁻¹ • (gradg w.fst.snd - B w.snd.fst))) := rfl

/-- Equilibrium property: `IsSaddleKKT` implies `hbSaddleFlowField` vanishes at the equilibrium. -/
theorem hbSaddleFlowField_eq_zero_of_isSaddleKKT {μf μg : ℝ} {gradf : U → U} {gradg : P → P}
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} {uStar : U} {pStar : P}
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) :
    hbSaddleFlowField μf μg gradf gradg B Bstar
      (WithLp.toLp 2 (WithLp.toLp 2 (uStar, pStar), WithLp.toLp 2 (uStar, pStar))) = 0 := by
  have h2 : gradg pStar - B uStar = 0 := by rw [← neg_sub, hkkt.2, neg_zero]
  simp [hbSaddleFlowField_apply, hkkt.1, h2]

/-- Equivalence between `IsHBSaddleFlow` and the single `WithLp 2` product ODE. -/
theorem isHBSaddleFlow_iff_hasDerivAt_withLp (μf μg : ℝ) (gradf : U → U) (gradg : P → P)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u v : ℝ → U) (p q : ℝ → P) :
    IsHBSaddleFlow μf μg gradf gradg B Bstar u v p q ↔ ∀ t ≥ (0 : ℝ),
      HasDerivAt (fun s ↦ WithLp.toLp 2 (WithLp.toLp 2 (u s, p s), WithLp.toLp 2 (v s, q s)))
        (hbSaddleFlowField μf μg gradf gradg B Bstar
          (WithLp.toLp 2 (WithLp.toLp 2 (u t, p t), WithLp.toLp 2 (v t, q t)))) t := by
  rw [isHBSaddleFlow_iff]; refine forall₂_congr fun t _ ↦ ?_
  let e1 := (WithLp.prodContinuousLinearEquiv 2 ℝ U P).symm
  let e2 := (WithLp.prodContinuousLinearEquiv 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P))).symm
  constructor
  · rintro ⟨hu, hp, hv, hq⟩
    have hup := e1.hasFDerivAt.comp_hasDerivAt t (hu.prodMk hp)
    have hvq := e1.hasFDerivAt.comp_hasDerivAt t (hv.prodMk hq)
    exact (e2.hasFDerivAt.comp_hasDerivAt t (hup.prodMk hvq)).congr_deriv rfl
  · intro hz
    have hf := (WithLp.fstL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P))).hasFDerivAt.comp_hasDerivAt
      t hz
    have hs := (WithLp.sndL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P))).hasFDerivAt.comp_hasDerivAt
      t hz
    exact ⟨((WithLp.fstL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl,
      ((WithLp.sndL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hf).congr_deriv rfl,
      ((WithLp.fstL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hs).congr_deriv rfl,
      ((WithLp.sndL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hs).congr_deriv rfl⟩

/-- Continuous-time Lyapunov functional for the heavy-ball saddle-point flow. -/
def saddleLyapunov (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ) (uStar : U) (pStar : P)
    (u v : U) (p q : P) : ℝ :=
  bregmanDivergence f u uStar + bregmanDivergence g p pStar +
    (μf / 2) * ‖v - uStar‖ ^ 2 + (μg / 2) * ‖q - pStar‖ ^ 2

/-- Definitional formula for `saddleLyapunov`. -/
theorem saddleLyapunov_def (μf μg : ℝ) (f : U → ℝ) (g : P → ℝ) (uStar : U) (pStar : P)
    (u v : U) (p q : P) : saddleLyapunov μf μg f g uStar pStar u v p q =
      bregmanDivergence f u uStar + bregmanDivergence g p pStar +
        (μf / 2) * ‖v - uStar‖ ^ 2 + (μg / 2) * ‖q - pStar‖ ^ 2 := rfl

/-- Gradient vector of `saddleLyapunov` on `WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))`. -/
def saddleLyapunovGrad (μf μg : ℝ) (gradf : U → U) (gradg : P → P) (uStar : U) (pStar : P)
    (w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))) :
    WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P)) :=
  WithLp.toLp 2 (WithLp.toLp 2 (gradf w.fst.fst - gradf uStar, gradg w.fst.snd - gradg pStar),
    WithLp.toLp 2 (μf • (w.snd.fst - uStar), μg • (w.snd.snd - pStar)))

/-- Definitional formula for `saddleLyapunovGrad`. -/
theorem saddleLyapunovGrad_def (μf μg : ℝ) (gradf : U → U) (gradg : P → P)
    (uStar : U) (pStar : P) : saddleLyapunovGrad μf μg gradf gradg uStar pStar =
      fun w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P)) ↦
        WithLp.toLp 2 (WithLp.toLp 2 (gradf w.fst.fst - gradf uStar, gradg w.fst.snd - gradg pStar),
          WithLp.toLp 2 (μf • (w.snd.fst - uStar), μg • (w.snd.snd - pStar))) := rfl

/-- Application identity for `saddleLyapunovGrad`. -/
@[simp, grind =]
theorem saddleLyapunovGrad_apply (μf μg : ℝ) (gradf : U → U) (gradg : P → P)
    (uStar : U) (pStar : P) (w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))) :
    saddleLyapunovGrad μf μg gradf gradg uStar pStar w =
      WithLp.toLp 2 (WithLp.toLp 2 (gradf w.fst.fst - gradf uStar, gradg w.fst.snd - gradg pStar),
        WithLp.toLp 2 (μf • (w.snd.fst - uStar), μg • (w.snd.snd - pStar))) := rfl

end SaddleFlowDefs

section TheoremG2

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Quadratic lower bound on `saddleLyapunov` for strongly convex `f, g`. -/
theorem saddleLyapunov_ge_half_mul_norm_sq {μf μg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {uStar : U} {pStar : P} (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (huStar : DifferentiableAt ℝ f uStar) (hpStar : DifferentiableAt ℝ g pStar)
    (u v : U) (p q : P) : (μf / 2) * (‖u - uStar‖ ^ 2 + ‖v - uStar‖ ^ 2) +
        (μg / 2) * (‖p - pStar‖ ^ 2 + ‖q - pStar‖ ^ 2) ≤
      saddleLyapunov μf μg f g uStar pStar u v p q := by
  have hbf := half_mul_norm_sub_sq_le_bregmanDivergence_of_differentiableAt hf huStar u
  have hbg := half_mul_norm_sub_sq_le_bregmanDivergence_of_differentiableAt hg hpStar p
  rw [norm_sub_rev uStar u] at hbf; rw [norm_sub_rev pStar p] at hbg
  rw [saddleLyapunov_def]; linarith

/-- Nonnegativity of `saddleLyapunov` when `0 ≤ μf`, `0 ≤ μg`, and `f, g` are strongly convex. -/
theorem saddleLyapunov_nonneg {μf μg : ℝ} (hμf : 0 ≤ μf) (hμg : 0 ≤ μg) {f : U → ℝ} {g : P → ℝ}
    {uStar : U} {pStar : P} (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (huStar : DifferentiableAt ℝ f uStar) (hpStar : DifferentiableAt ℝ g pStar)
    (u v : U) (p q : P) : 0 ≤ saddleLyapunov μf μg f g uStar pStar u v p q := by
  have hge := saddleLyapunov_ge_half_mul_norm_sq hf hg huStar hpStar u v p q
  have hnn : 0 ≤ (μf / 2) * (‖u - uStar‖ ^ 2 + ‖v - uStar‖ ^ 2) +
      (μg / 2) * (‖p - pStar‖ ^ 2 + ‖q - pStar‖ ^ 2) := by positivity
  linarith

/-- Zero characterization of `saddleLyapunov`:
`ℰ = 0 ↔ u = uStar ∧ v = uStar ∧ p = pStar ∧ q = pStar`. -/
theorem saddleLyapunov_eq_zero_iff {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg) {f : U → ℝ}
    {g : P → ℝ} {uStar : U} {pStar : P} (hf : StrongConvexOn univ μf f)
    (hg : StrongConvexOn univ μg g) (huStar : DifferentiableAt ℝ f uStar)
    (hpStar : DifferentiableAt ℝ g pStar) (u v : U) (p q : P) :
    saddleLyapunov μf μg f g uStar pStar u v p q = 0 ↔
      u = uStar ∧ v = uStar ∧ p = pStar ∧ q = pStar := by
  refine ⟨fun h0 ↦ ?_, fun ⟨hu, hv, hp, hq⟩ ↦ by simp [saddleLyapunov_def, hu, hv, hp, hq]⟩
  have hge := saddleLyapunov_ge_half_mul_norm_sq hf hg huStar hpStar u v p q
  rw [h0] at hge
  refine ⟨eq_of_half_mul_norm_sub_sq_nonpos hμf ?_, eq_of_half_mul_norm_sub_sq_nonpos hμf ?_,
    eq_of_half_mul_norm_sub_sq_nonpos hμg ?_, eq_of_half_mul_norm_sub_sq_nonpos hμg ?_⟩
  · have : 0 ≤ (μf / 2) * ‖v - uStar‖ ^ 2 + (μg / 2) * (‖p - pStar‖ ^ 2 + ‖q - pStar‖ ^ 2) := by
      positivity
    linarith
  · have : 0 ≤ (μf / 2) * ‖u - uStar‖ ^ 2 + (μg / 2) * (‖p - pStar‖ ^ 2 + ‖q - pStar‖ ^ 2) := by
      positivity
    linarith
  · have : 0 ≤ (μf / 2) * (‖u - uStar‖ ^ 2 + ‖v - uStar‖ ^ 2) + (μg / 2) * ‖q - pStar‖ ^ 2 := by
      positivity
    linarith
  · have : 0 ≤ (μf / 2) * (‖u - uStar‖ ^ 2 + ‖v - uStar‖ ^ 2) + (μg / 2) * ‖p - pStar‖ ^ 2 := by
      positivity
    linarith

/-- Fréchet differentiability of `saddleLyapunov` on
`WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))`. -/
theorem hasFDerivAt_saddleLyapunov {μf μg : ℝ} {f : U → ℝ} {g : P → ℝ}
    {gradf : U → U} {gradg : P → P} {uStar : U} {pStar : P}
    (huStar : HasFDerivAt f (innerSL ℝ (gradf uStar)) uStar)
    (hpStar : HasFDerivAt g (innerSL ℝ (gradg pStar)) pStar)
    {w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))}
    (hu : HasFDerivAt f (innerSL ℝ (gradf w.fst.fst)) w.fst.fst)
    (hp : HasFDerivAt g (innerSL ℝ (gradg w.fst.snd)) w.fst.snd) :
    HasFDerivAt
      (fun z : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P)) ↦
        saddleLyapunov μf μg f g uStar pStar z.fst.fst z.snd.fst z.fst.snd z.snd.snd)
      (innerSL ℝ (saddleLyapunovGrad μf μg gradf gradg uStar pStar w)) w := by
  let πu := (WithLp.fstL 2 ℝ U P).comp (WithLp.fstL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P)))
  let πp := (WithLp.sndL 2 ℝ U P).comp (WithLp.fstL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P)))
  let πv := (WithLp.fstL 2 ℝ U P).comp (WithLp.sndL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P)))
  let πq := (WithLp.sndL 2 ℝ U P).comp (WithLp.sndL 2 ℝ (WithLp 2 (U × P)) (WithLp 2 (U × P)))
  have h1 := hasFDerivAt_bregmanDivergence_comp huStar πu hu
  have h2 := hasFDerivAt_bregmanDivergence_comp hpStar πp hp
  have h3 := hasFDerivAt_half_mul_norm_sub_sq_comp μf uStar πv w
  have h4 := hasFDerivAt_half_mul_norm_sub_sq_comp μg pStar πq w
  refine (((h1.add h2).add h3).add h4).congr_fderiv ?_
  ext dh; simp [saddleLyapunovGrad_apply, πu, πp, πv, πq, WithLp.prod_inner_apply, inner_sub_left,
    real_inner_smul_left]; ring

/-- Strong Lyapunov inequality for the heavy-ball saddle-point flow:
`-⟪∇ℰ(u, v, p, q), 𝒢(u, v, p, q)⟫_ℝ ≥ ℰ + (μf / 2) * ‖v - u‖ ^ 2 + (μg / 2) * ‖q - p‖ ^ 2`. -/
theorem hbSaddleFlow_strong_lyapunov {μf μg : ℝ} (hμf : μf ≠ 0) (hμg : μg ≠ 0)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    {uStar : U} {pStar : P} (huStar : HasFDerivAt f (innerSL ℝ (gradf uStar)) uStar)
    (hpStar : HasFDerivAt g (innerSL ℝ (gradg pStar)) pStar) {B : U →L[ℝ] P}
    {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ)
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : U} {p q : P}
    (hu : HasFDerivAt f (innerSL ℝ (gradf u)) u) (hp : HasFDerivAt g (innerSL ℝ (gradg p)) p) :
    saddleLyapunov μf μg f g uStar pStar u v p q +
        (μf / 2) * ‖v - u‖ ^ 2 + (μg / 2) * ‖q - p‖ ^ 2 ≤
      -⟪saddleLyapunovGrad μf μg gradf gradg uStar pStar
          (WithLp.toLp 2 (WithLp.toLp 2 (u, p), WithLp.toLp 2 (v, q))),
        hbSaddleFlowField μf μg gradf gradg B Bstar
          (WithLp.toLp 2 (WithLp.toLp 2 (u, p), WithLp.toLp 2 (v, q)))⟫_ℝ := by
  have hinner_v : ⟪v - uStar, u - v - μf⁻¹ • (gradf u + Bstar q)⟫_ℝ =
      ⟪v - uStar, -(v - u) - μf⁻¹ • (gradf u - gradf uStar)⟫_ℝ -
        μf⁻¹ * ⟪v - uStar, Bstar (q - pStar)⟫_ℝ := by
    have h1 : Bstar pStar = -gradf uStar := eq_neg_of_add_eq_zero_right hkkt.1
    have heq : u - v - μf⁻¹ • (gradf u + Bstar q) =
        (-(v - u) - μf⁻¹ • (gradf u - gradf uStar)) - μf⁻¹ • Bstar (q - pStar) := by
      rw [map_sub, h1]; simp only [smul_add, smul_sub, smul_neg]; abel
    rw [heq, inner_sub_right, inner_smul_right]
  have hinner_q : ⟪q - pStar, p - q - μg⁻¹ • (gradg p - B v)⟫_ℝ =
      ⟪q - pStar, -(q - p) - μg⁻¹ • (gradg p - gradg pStar)⟫_ℝ +
        μg⁻¹ * ⟪q - pStar, B (v - uStar)⟫_ℝ := by
    have h2 : B uStar = gradg pStar := sub_eq_zero.mp hkkt.2
    have heq : p - q - μg⁻¹ • (gradg p - B v) =
        (-(q - p) - μg⁻¹ • (gradg p - gradg pStar)) + μg⁻¹ • B (v - uStar) := by
      rw [map_sub, h2]; simp only [smul_sub]; abel
    rw [heq, inner_add_right, inner_smul_right]
  have hcross : ⟪v - uStar, Bstar (q - pStar)⟫_ℝ - ⟪q - pStar, B (v - uStar)⟫_ℝ = 0 := by
    rw [← hB, real_inner_comm (B (v - uStar)) (q - pStar), sub_self]
  have hpair : -⟪saddleLyapunovGrad μf μg gradf gradg uStar pStar
        (WithLp.toLp 2 (WithLp.toLp 2 (u, p), WithLp.toLp 2 (v, q))),
        hbSaddleFlowField μf μg gradf gradg B Bstar
          (WithLp.toLp 2 (WithLp.toLp 2 (u, p), WithLp.toLp 2 (v, q)))⟫_ℝ =
      (⟪gradf u - gradf uStar, u - uStar⟫_ℝ + μf * ⟪v - uStar, v - u⟫_ℝ) +
        (⟪gradg p - gradg pStar, p - pStar⟫_ℝ + μg * ⟪q - pStar, q - p⟫_ℝ) := by
    simp only [saddleLyapunovGrad_apply, hbSaddleFlowField_apply, WithLp.prod_inner_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, real_inner_smul_left]
    rw [hinner_v, hinner_q]
    have hsplit : -(⟪gradf u - gradf uStar, v - u⟫_ℝ + ⟪gradg p - gradg pStar, q - p⟫_ℝ +
        (μf * (⟪v - uStar, -(v - u) - μf⁻¹ • (gradf u - gradf uStar)⟫_ℝ -
          μf⁻¹ * ⟪v - uStar, Bstar (q - pStar)⟫_ℝ) +
         μg * (⟪q - pStar, -(q - p) - μg⁻¹ • (gradg p - gradg pStar)⟫_ℝ +
          μg⁻¹ * ⟪q - pStar, B (v - uStar)⟫_ℝ))) =
        -(⟪gradf u - gradf uStar, v - u⟫_ℝ +
          μf * ⟪v - uStar, -(v - u) - μf⁻¹ • (gradf u - gradf uStar)⟫_ℝ) +
        -(⟪gradg p - gradg pStar, q - p⟫_ℝ +
          μg * ⟪q - pStar, -(q - p) - μg⁻¹ • (gradg p - gradg pStar)⟫_ℝ) +
        ((μf * μf⁻¹) * ⟪v - uStar, Bstar (q - pStar)⟫_ℝ -
          (μg * μg⁻¹) * ⟪q - pStar, B (v - uStar)⟫_ℝ) := by ring
    rw [hsplit, mul_inv_cancel₀ hμf, mul_inv_cancel₀ hμg, one_mul, one_mul, hcross, add_zero,
      strong_lyapunov_inner_id hμf (gradf u - gradf uStar) (v - u) (v - uStar),
      strong_lyapunov_inner_id hμg (gradg p - gradg pStar) (q - p) (q - pStar),
      show (v - uStar) - (v - u) = u - uStar by abel,
      show (q - pStar) - (q - p) = p - pStar by abel]
  have hpf := bregman_strong_lyapunov_piece hf huStar hu v
  have hpg := bregman_strong_lyapunov_piece hg hpStar hp q
  rw [hpair, saddleLyapunov_def]; linarith

/-- Product-space strong Lyapunov inequality for `hbSaddleFlowField`. -/
theorem hbSaddleFlow_strong_lyapunov_withLp {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_grad : ∀ u : U, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hg_grad : ∀ p : P, HasFDerivAt g (innerSL ℝ (gradg p)) p) {uStar : U} {pStar : P}
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ)
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar)
    (w : WithLp 2 (WithLp 2 (U × P) × WithLp 2 (U × P))) :
    1 * saddleLyapunov μf μg f g uStar pStar w.fst.fst w.snd.fst w.fst.snd w.snd.snd ≤
      -⟪saddleLyapunovGrad μf μg gradf gradg uStar pStar w,
        hbSaddleFlowField μf μg gradf gradg B Bstar w⟫_ℝ := by
  have hstrong := hbSaddleFlow_strong_lyapunov hμf.ne' hμg.ne' hf hg
    (hf_grad uStar) (hg_grad pStar) hB hkkt (v := w.snd.fst) (q := w.snd.snd)
    (hf_grad w.fst.fst) (hg_grad w.fst.snd)
  have hnn : 0 ≤ (μf / 2) * ‖w.snd.fst - w.fst.fst‖ ^ 2 +
      (μg / 2) * ‖w.snd.snd - w.fst.snd‖ ^ 2 := by positivity
  have hrew : WithLp.toLp 2 (WithLp.toLp 2 (w.fst.fst, w.fst.snd),
      WithLp.toLp 2 (w.snd.fst, w.snd.snd)) = w := rfl
  rw [hrew] at hstrong; linarith

/-- Exponential Lyapunov decay of the heavy-ball saddle-point flow:
`saddleLyapunov ... (u t) (v t) (p t) (q t) ≤ Real.exp (-t) * saddleLyapunov ... 0` for `t ≥ 0`. -/
theorem hbSaddleFlow_exp_decay {μf μg : ℝ} (hμf : 0 < μf) (hμg : 0 < μg)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_grad : ∀ u : U, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hg_grad : ∀ p : P, HasFDerivAt g (innerSL ℝ (gradg p)) p) {uStar : U} {pStar : P}
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ)
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℝ → U} {p q : ℝ → P}
    (hflow : IsHBSaddleFlow μf μg gradf gradg B Bstar u v p q) :
    ∀ t ≥ (0 : ℝ), saddleLyapunov μf μg f g uStar pStar (u t) (v t) (p t) (q t) ≤
      Real.exp (-t) * saddleLyapunov μf μg f g uStar pStar (u 0) (v 0) (p 0) (q 0) :=
  fun t ht ↦ by
    simpa using strong_lyapunov_exp_decay
      (fun w ↦ hasFDerivAt_saddleLyapunov (hf_grad uStar) (hg_grad pStar)
        (hf_grad w.fst.fst) (hg_grad w.fst.snd))
      (hbSaddleFlow_strong_lyapunov_withLp hμf hμg hf hg hf_grad hg_grad hB hkkt)
      ((isHBSaddleFlow_iff_hasDerivAt_withLp μf μg gradf gradg B Bstar u v p q).mp hflow) t ht

/-- Hilbert-space exponential decay of `IsHBSaddleFlow` using `B.adjoint` and
`IsSaddlePointOn`. -/
theorem hbSaddleFlow_exp_decay_adjoint [CompleteSpace U] [CompleteSpace P] {μf μg : ℝ}
    (hμf : 0 < μf) (hμg : 0 < μg) {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g)
    (hf_grad : ∀ u : U, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hg_grad : ∀ p : P, HasFDerivAt g (innerSL ℝ (gradg p)) p) {uStar : U} {pStar : P}
    (B : U →L[ℝ] P) (hsad : IsSaddlePointOn univ univ (saddleLagrangian f g B) uStar pStar)
    {u v : ℝ → U} {p q : ℝ → P} (hflow : IsHBSaddleFlow μf μg gradf gradg B B.adjoint u v p q) :
    ∀ t ≥ (0 : ℝ), saddleLyapunov μf μg f g uStar pStar (u t) (v t) (p t) (q t) ≤
      Real.exp (-t) * saddleLyapunov μf μg f g uStar pStar (u 0) (v 0) (p 0) (q 0) :=
  hbSaddleFlow_exp_decay hμf hμg hf hg hf_grad hg_grad
    (fun u p ↦ (B.adjoint_inner_right u p).symm)
    ((isSaddlePointOn_iff_isSaddleKKT_adjoint B (hf.convexOn (fun _ ↦ by positivity))
      (hg.convexOn (fun _ ↦ by positivity)) (hf_grad uStar) (hg_grad pStar)).mp hsad) hflow

end TheoremG2

section SaddleBlockSpecialization

/-- Separable saddle potential `F(u, p) = f u + g p` on `WithLp 2 (U × P)`. -/
def saddlePotential {U P : Type*} (f : U → ℝ) (g : P → ℝ) (x : WithLp 2 (U × P)) : ℝ :=
  f x.fst + g x.snd

/-- Definitional formula for `saddlePotential`. -/
theorem saddlePotential_def {U P : Type*} (f : U → ℝ) (g : P → ℝ) :
    saddlePotential f g = fun x : WithLp 2 (U × P) ↦ f x.fst + g x.snd := rfl

/-- Application identity for `saddlePotential`. -/
@[simp, grind =]
theorem saddlePotential_apply {U P : Type*} (f : U → ℝ) (g : P → ℝ) (x : WithLp 2 (U × P)) :
    saddlePotential f g x = f x.fst + g x.snd := rfl

/-- Gradient vector `(gradf u, gradg p)` of `saddlePotential f g` on `WithLp 2 (U × P)`. -/
def saddleGradPotential {U P : Type*} (gradf : U → U) (gradg : P → P) (x : WithLp 2 (U × P)) :
    WithLp 2 (U × P) := WithLp.toLp 2 (gradf x.fst, gradg x.snd)

/-- Definitional formula for `saddleGradPotential`. -/
theorem saddleGradPotential_def {U P : Type*} (gradf : U → U) (gradg : P → P) :
    saddleGradPotential gradf gradg = fun x : WithLp 2 (U × P) ↦
      WithLp.toLp 2 (gradf x.fst, gradg x.snd) := rfl

/-- Application identity for `saddleGradPotential`. -/
@[simp, grind =]
theorem saddleGradPotential_apply {U P : Type*} (gradf : U → U) (gradg : P → P)
    (x : WithLp 2 (U × P)) :
    saddleGradPotential gradf gradg x = WithLp.toLp 2 (gradf x.fst, gradg x.snd) := rfl

section BlockNormed

variable {U P : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Block skew-symmetric operator `N(v, q) = (Bstar q, -B v)` on `WithLp 2 (U × P)`. -/
def saddleSkewCLM (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) :
    WithLp 2 (U × P) →L[ℝ] WithLp 2 (U × P) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ U P).symm.toContinuousLinearMap.comp
    ((Bstar.comp (WithLp.sndL 2 ℝ U P)).prod ((-B).comp (WithLp.fstL 2 ℝ U P)))

/-- Definitional formula for `saddleSkewCLM`. -/
theorem saddleSkewCLM_def (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) :
    saddleSkewCLM B Bstar =
      (WithLp.prodContinuousLinearEquiv 2 ℝ U P).symm.toContinuousLinearMap.comp
        ((Bstar.comp (WithLp.sndL 2 ℝ U P)).prod ((-B).comp (WithLp.fstL 2 ℝ U P))) := rfl

/-- Application identity for `saddleSkewCLM`. -/
@[simp, grind =]
theorem saddleSkewCLM_apply (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (x : WithLp 2 (U × P)) :
    saddleSkewCLM B Bstar x = WithLp.toLp 2 (Bstar x.snd, -B x.fst) := rfl

/-- `monotoneOp` of `(saddleGradPotential gradf gradg, saddleSkewCLM B Bstar)` equals
`saddleMonotoneOp`. -/
theorem monotoneOp_saddlePotential_eq_saddleMonotoneOp (gradf : U → U) (gradg : P → P)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) :
    monotoneOp (saddleGradPotential gradf gradg) (saddleSkewCLM B Bstar) =
      saddleMonotoneOp gradf gradg B Bstar := by
  ext x
  simp only [monotoneOp_apply, saddleGradPotential_apply, saddleSkewCLM_apply,
    saddleMonotoneOp_apply]
  apply WithLp.ofLp_injective 2; ext <;> simp [sub_eq_add_neg]

/-- **Block specialization of `IsHBSaddleFlow` to `IsMonotoneAccFlow`**: when `μf = μg = μ`,
`(u, p)` and `(v, q)` solve `IsHBSaddleFlow` iff `(WithLp.toLp 2 (u, p), WithLp.toLp 2 (v, q))`
solves `IsMonotoneAccFlow` for `saddleGradPotential gradf gradg` and `saddleSkewCLM B Bstar`. -/
theorem isMonotoneAccFlow_saddle_iff_isHBSaddleFlow (μ : ℝ) (gradf : U → U) (gradg : P → P)
    (B : U →L[ℝ] P) (Bstar : P →L[ℝ] U) (u v : ℝ → U) (p q : ℝ → P) :
    IsMonotoneAccFlow μ (saddleGradPotential gradf gradg) (saddleSkewCLM B Bstar)
        (fun t ↦ WithLp.toLp 2 (u t, p t)) (fun t ↦ WithLp.toLp 2 (v t, q t)) ↔
      IsHBSaddleFlow μ μ gradf gradg B Bstar u v p q := by
  rw [isMonotoneAccFlow_iff, isHBSaddleFlow_iff]
  refine forall₂_congr fun t _ ↦ ⟨fun ⟨hx, hy⟩ ↦ ?_, fun ⟨hu, hp, hv, hq⟩ ↦ ?_⟩
  · refine ⟨((WithLp.fstL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hx).congr_deriv rfl,
      ((WithLp.sndL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hx).congr_deriv rfl,
      ((WithLp.fstL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hy).congr_deriv
        (by simp [sub_eq_add_neg, add_assoc]),
      ((WithLp.sndL 2 ℝ U P).hasFDerivAt.comp_hasDerivAt t hy).congr_deriv
        (by simp [sub_eq_add_neg, add_assoc])⟩
  · let e := (WithLp.prodContinuousLinearEquiv 2 ℝ U P).symm
    refine ⟨(e.hasFDerivAt.comp_hasDerivAt t (hu.prodMk hp)).congr_deriv rfl,
      (e.hasFDerivAt.comp_hasDerivAt t (hv.prodMk hq)).congr_deriv ?_⟩
    apply WithLp.ofLp_injective 2; ext <;> simp [e, sub_eq_add_neg, add_assoc]

end BlockNormed

section BlockInner

variable {U P : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P]

/-- Fréchet derivative of `saddlePotential f g` on `WithLp 2 (U × P)`. -/
theorem hasFDerivAt_saddlePotential {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    {x : WithLp 2 (U × P)} (hx1 : HasFDerivAt f (innerSL ℝ (gradf x.fst)) x.fst)
    (hx2 : HasFDerivAt g (innerSL ℝ (gradg x.snd)) x.snd) :
    HasFDerivAt (saddlePotential f g) (innerSL ℝ (saddleGradPotential gradf gradg x)) x := by
  have h1 := hx1.comp x (WithLp.fstL 2 ℝ U P).hasFDerivAt
  have h2 := hx2.comp x (WithLp.sndL 2 ℝ U P).hasFDerivAt
  refine (h1.add h2).congr_fderiv ?_
  ext dh; simp [saddleGradPotential_apply, WithLp.prod_inner_apply]

/-- `saddlePotential f g` is `(min μf μg)`-strongly convex on `WithLp 2 (U × P)`. -/
theorem strongConvexOn_saddlePotential {μf μg : ℝ} {f : U → ℝ} {g : P → ℝ}
    (hf : StrongConvexOn univ μf f) (hg : StrongConvexOn univ μg g) :
    StrongConvexOn univ (min μf μg) (saddlePotential f g) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hfx := hf.2 (mem_univ x.fst) (mem_univ y.fst) ha hb hab
  have hgx := hg.2 (mem_univ x.snd) (mem_univ y.snd) ha hb hab
  have hmin : (a * b) * (min μf μg / 2 * ‖x - y‖ ^ 2) ≤
      a * b * (μf / 2 * ‖x.fst - y.fst‖ ^ 2) + a * b * (μg / 2 * ‖x.snd - y.snd‖ ^ 2) := by
    have hab0 : 0 ≤ a * b := mul_nonneg ha hb
    rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.sub_fst, WithLp.sub_snd]
    have h1 : min μf μg / 2 * ‖x.fst - y.fst‖ ^ 2 ≤ μf / 2 * ‖x.fst - y.fst‖ ^ 2 := by
      gcongr; exact min_le_left μf μg
    have h2 : min μf μg / 2 * ‖x.snd - y.snd‖ ^ 2 ≤ μg / 2 * ‖x.snd - y.snd‖ ^ 2 := by
      gcongr; exact min_le_right μf μg
    nlinarith
  simp only [saddlePotential_apply, smul_eq_mul, WithLp.add_fst, WithLp.add_snd, WithLp.smul_fst,
    WithLp.smul_snd] at hfx hgx ⊢
  linarith

/-- Skew-symmetry inner-product property `⟪N x, x⟫_ℝ = 0` for `saddleSkewCLM`. -/
theorem inner_saddleSkewCLM_self_eq_zero {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U}
    (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ) (x : WithLp 2 (U × P)) :
    ⟪saddleSkewCLM B Bstar x, x⟫_ℝ = 0 := by
  simp only [saddleSkewCLM_apply, WithLp.prod_inner_apply, WithLp.ofLp_fst, WithLp.ofLp_snd,
    inner_neg_left]
  rw [real_inner_comm x.fst (Bstar x.snd), ← hB, add_neg_cancel]

/-- On Hilbert spaces `U, P`, `saddleSkewCLM B B.adjoint` is skew-adjoint. -/
theorem adjoint_saddleSkewCLM [CompleteSpace U] [CompleteSpace P] (B : U →L[ℝ] P) :
    (saddleSkewCLM B B.adjoint).adjoint = -saddleSkewCLM B B.adjoint :=
  (adjoint_eq_neg_iff_forall_inner_self_eq_zero (saddleSkewCLM B B.adjoint)).mpr
    (inner_saddleSkewCLM_self_eq_zero fun u p ↦ (B.adjoint_inner_right u p).symm)

/-- When `μf = μg = μ`, `monotoneLyapunov` for `saddlePotential f g` coincides with
`saddleLyapunov`. -/
theorem monotoneLyapunov_saddlePotential_eq_saddleLyapunov (μ : ℝ) {f : U → ℝ} {g : P → ℝ}
    {uStar : U} {pStar : P} (huStar : DifferentiableAt ℝ f uStar)
    (hpStar : DifferentiableAt ℝ g pStar) (u v : U) (p q : P) :
    monotoneLyapunov μ (saddlePotential f g) (WithLp.toLp 2 (uStar, pStar))
        (WithLp.toLp 2 (u, p)) (WithLp.toLp 2 (v, q)) =
      saddleLyapunov μ μ f g uStar pStar u v p q := by
  have hf' : HasFDerivAt (saddlePotential f g)
      ((fderiv ℝ f uStar).comp (WithLp.fstL 2 ℝ U P) +
        (fderiv ℝ g pStar).comp (WithLp.sndL 2 ℝ U P)) (WithLp.toLp 2 (uStar, pStar)) :=
    (huStar.hasFDerivAt.comp _ (WithLp.fstL 2 ℝ U P).hasFDerivAt).add
      (hpStar.hasFDerivAt.comp _ (WithLp.sndL 2 ℝ U P).hasFDerivAt)
  rw [monotoneLyapunov_def, hf'.bregmanDivergence_eq, saddleLyapunov_def,
    bregmanDivergence_def, bregmanDivergence_def, WithLp.prod_norm_sq_eq_of_L2]
  simp [saddlePotential_apply, mul_add]; ring

/-- When `μf = μg = μ`, exponential decay of `IsHBSaddleFlow` also follows directly from
`monotoneAccFlow_exp_decay` via the product-space block specialization. -/
theorem hbSaddleFlow_exp_decay_of_monotoneAccFlow {μ : ℝ} (hμ : 0 < μ)
    {f : U → ℝ} {g : P → ℝ} {gradf : U → U} {gradg : P → P}
    (hf : StrongConvexOn univ μ f) (hg : StrongConvexOn univ μ g)
    (hf_grad : ∀ u : U, HasFDerivAt f (innerSL ℝ (gradf u)) u)
    (hg_grad : ∀ p : P, HasFDerivAt g (innerSL ℝ (gradg p)) p) {uStar : U} {pStar : P}
    {B : U →L[ℝ] P} {Bstar : P →L[ℝ] U} (hB : ∀ u p, ⟪B u, p⟫_ℝ = ⟪u, Bstar p⟫_ℝ)
    (hkkt : IsSaddleKKT gradf gradg B Bstar uStar pStar) {u v : ℝ → U} {p q : ℝ → P}
    (hflow : IsHBSaddleFlow μ μ gradf gradg B Bstar u v p q) :
    ∀ t ≥ (0 : ℝ), saddleLyapunov μ μ f g uStar pStar (u t) (v t) (p t) (q t) ≤
      Real.exp (-t) * saddleLyapunov μ μ f g uStar pStar (u 0) (v 0) (p 0) (q 0) := by
  have hF : StrongConvexOn univ μ (saddlePotential f g) := by
    simpa [min_self] using strongConvexOn_saddlePotential hf hg
  have hF_grad : ∀ z : WithLp 2 (U × P),
      HasFDerivAt (saddlePotential f g) (innerSL ℝ (saddleGradPotential gradf gradg z)) z :=
    fun z ↦ hasFDerivAt_saddlePotential (hf_grad z.fst) (hg_grad z.snd)
  have hzero : monotoneOp (saddleGradPotential gradf gradg) (saddleSkewCLM B Bstar)
      (WithLp.toLp 2 (uStar, pStar)) = 0 := by
    rw [monotoneOp_saddlePotential_eq_saddleMonotoneOp, saddleMonotoneOp_eq_zero_iff]; exact hkkt
  have hdec := monotoneAccFlow_exp_decay hμ hF hF_grad (inner_saddleSkewCLM_self_eq_zero hB) hzero
    ((isMonotoneAccFlow_saddle_iff_isHBSaddleFlow μ gradf gradg B Bstar u v p q).mpr hflow)
  intro t ht
  have heq := fun s ↦ monotoneLyapunov_saddlePotential_eq_saddleLyapunov μ
    (hf_grad uStar).differentiableAt (hg_grad pStar).differentiableAt (u s) (v s) (p s) (q s)
  simpa only [heq] using hdec t ht

end BlockInner

end SaddleBlockSpecialization

end HBSaddleFlow

end Papers.arxiv_2406_09772

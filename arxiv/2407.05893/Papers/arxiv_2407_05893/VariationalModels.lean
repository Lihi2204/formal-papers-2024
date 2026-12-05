module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Marques Alves, Dirk A. Lorenz, Emanuele
   Naldi, "A general framework for inexact splitting algorithms with relative errors and
   applications to Chambolle-Pock and Davis-Yin methods", arXiv:2407.05893,
   https://arxiv.org/abs/2407.05893. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.GroupSparse
public import Mathlib.Basic.Real.Sign
public import Papers.arxiv_2407_05893.ChambollePock
public import Papers.arxiv_2407_05893.DavisYin

import PaperLib.Analysis.Convex.FenchelRockafellar
import PaperLib.Analysis.Convex.SmoothMin
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Variational Imaging and Signal-Processing Applications

Formalization of Section 4 of Alves–Lorenz–Naldi (`arXiv:2407.05893`,
under standard Lean axioms), specializing inexact Chambolle–Pock and Davis–Yin splitting to
regularized finite-dimensional least-squares models on `EuclideanSpace ℝ (Fin n)`.

## Main declarations

- **Section 4.1**: `cpLeastSquaresObj`,
  `lipschitzWith_cpLeastSquaresGrad`, `eq_resolvent_cpLeastSquaresGrad_iff`, `l1ScaledObj`,
  `mem_subdifferential_l1ScaledObj_iff`, `mem_opInv_subdifferential_l1ScaledObj_iff`, `clipVec`,
  `resolvent_opInv_subdifferential_l1ScaledObj`, `firstDiffOp`, `norm_firstDiffOp_le`,
  `cpDualizedOp`, `norm_sq_cpDualizedOp_le`, `exists_isMinOn_cpProblem`, `thm_hpe_cp_variational`,
  `thm_hpe_cp_variational_firstDiffOp`.
- **Section 4.2**: `huberLossScaled`, `huberGradScalar`,
  `hasDerivAt_huberLossScaled`, `huberVecObj`, `huberVecGrad`, `hasGradientAt_huberVecObj`,
  `lipschitzWith_one_huberVecGrad`, `huberTVObj`, `huberTVGrad`, `isCocoercive_huberTVGrad`,
  `softThreshVec`, `resolvent_subdifferential_l1ScaledObj`, `fbSmoothObj`, `fbSmoothGrad`,
  `isCocoercive_fb_operator`, `exists_isMinOn_dyProblem`, `thm_hpe_dy_huber_tv`,
  `thm_hpe_dy_huber_tv_unit`, `thm_hpe_dy_huber_tv_firstDiffOp`.
- **Non-vacuity witnesses**: `exists_nontrivial_hpe_cp_variational_witness` and
  `exists_nontrivial_hpe_dy_huber_tv_witness`.

## Source correspondence

- `main.tex`: `\label{sec:cp-experiment}` (`\eqref{eq:problem-CP}`),
  `\label{sec:standard-CP}` (dualized operator norm and exact $\tau\theta\|D\|^2 \le 1$ step
  criterion), and `\label{sec:dy-experiment}` (`\eqref{eq:HPE_DY_experiment}`).

## Formalization Notes

None.
-/

@[expose] public section

open Bornology Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace NNReal BigOperators

namespace Papers.arxiv_2407_05893

/-! ### Private Helpers -/

section Helpers

private lemma convex_epigraph_coe_of_convexOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f) :
    Convex ℝ {p : E × ℝ | (f p.1 : EReal) ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [Set.mem_ofPred_eq, EReal.coe_le_coe_iff] at hp hq ⊢
  exact (hf.2 (mem_univ p.1) (mem_univ q.1) ha hb hab).trans (by dsimp; nlinarith)

private lemma subdifferential_coe_eq_singleton_of_hasGradientAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g : E → E} (hf : ConvexOn ℝ Set.univ f)
    (hg : ∀ z : E, HasGradientAt f (g z) z) (x : E) :
    TauCeti.subdifferential (innerₗ E) (fun z ↦ (f z : EReal)) x = {g x} := by
  ext v; rw [Set.mem_singleton_iff, TauCeti.mem_subdifferential_coe_iff]
  refine ⟨fun hv ↦ ?_, fun h y ↦ ?_⟩
  · have hdir : ∀ w : E, ⟪v, w⟫_ℝ ≤ ⟪g x, w⟫_ℝ := fun w ↦ by
      have hline : HasDerivAt (fun t : ℝ ↦ x + t • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add x
      have hfderiv : HasFDerivAt f (innerSL ℝ (g x)) (x + (0 : ℝ) • w) := by
        simpa only [zero_smul, add_zero] using hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg x)
      have hcomp : HasDerivAt (fun t : ℝ ↦ f (x + t • w)) ⟪g x, w⟫_ℝ 0 := by
        simpa [Function.comp_def] using hfderiv.comp_hasDerivAt 0 hline
      have hslope : Tendsto (fun t : ℝ ↦ (f (x + t • w) - f x) / t) (𝓝[>] 0) (𝓝 ⟪g x, w⟫_ℝ) := by
        simpa [slope, sub_zero, zero_smul, add_zero, smul_eq_mul, inv_mul_eq_div] using
          hcomp.tendsto_slope_zero_right
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hmem := hv (x + t • w)
      rw [add_sub_cancel_left, innerₗ_apply_apply, real_inner_smul_left, real_inner_comm] at hmem
      exact (le_div_iff₀ ht).mpr (by linarith)
    have hneg := hdir (v - g x)
    rw [← sub_nonpos, ← inner_sub_left, real_inner_self_eq_norm_sq] at hneg
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - g x)]))
  · rw [h, innerₗ_apply_apply, real_inner_comm]
    exact (convexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦ hg z).mp
      hf x (mem_univ x) y (mem_univ y)

private lemma norm_le_sum_abs {k : ℕ} (z : EuclideanSpace ℝ (Fin k)) :
    ‖z‖ ≤ ∑ i : Fin k, |z i| := by
  refine le_of_sq_le_sq ?_ (Finset.sum_nonneg fun i _ ↦ abs_nonneg (z i))
  rw [EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin k, z i ^ 2 = ∑ i : Fin k, |z i| * |z i| :=
        Finset.sum_congr rfl fun i _ ↦ by rw [← sq_abs (z i), sq]
    _ ≤ ∑ i : Fin k, |z i| * (∑ j : Fin k, |z j|) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ abs_nonneg (z j))
          (Finset.mem_univ i)) (abs_nonneg _)
    _ = (∑ i : Fin k, |z i|) ^ 2 := by rw [← Finset.sum_mul, sq]

end Helpers

/-! ### Section 4.1: Chambolle–Pock Variational Model -/

section ChambollePockModel

section LeastSquares

variable {n m : ℕ} (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (f : EuclideanSpace ℝ (Fin m))

/-- Squared $\ell_2$ least-squares data-fidelity objective $x \mapsto \frac{1}{2}\|H x - f\|_2^2$.
-/
noncomputable def cpLeastSquaresObj (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * ‖H x - f‖ ^ 2

/-- Definitional unfolding of `cpLeastSquaresObj`. -/
theorem cpLeastSquaresObj_def :
    cpLeastSquaresObj H f = fun x ↦ (1 / 2 : ℝ) * ‖H x - f‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `cpLeastSquaresObj`. -/
@[simp, grind =]
theorem cpLeastSquaresObj_apply (x : EuclideanSpace ℝ (Fin n)) :
    cpLeastSquaresObj H f x = (1 / 2 : ℝ) * ‖H x - f‖ ^ 2 := rfl

/-- Nonnegativity of `cpLeastSquaresObj`. -/
theorem cpLeastSquaresObj_nonneg (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ cpLeastSquaresObj H f x := by rw [cpLeastSquaresObj_apply]; positivity

/-- Continuity of `cpLeastSquaresObj`. -/
@[continuity, fun_prop]
theorem continuous_cpLeastSquaresObj : Continuous (cpLeastSquaresObj H f) :=
  continuous_const.mul ((H.continuous.sub continuous_const).norm.pow 2)

/-- Fréchet gradient of `cpLeastSquaresObj H f` at `x`, given by `H.adjoint (H x - f)`. -/
theorem hasGradientAt_cpLeastSquaresObj (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (cpLeastSquaresObj H f) (H.adjoint (H x - f)) x := by
  have hhalf := (show HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) ↦ H z - f) H x by
    simpa using H.hasFDerivAt.sub_const f).norm_sq.const_mul (1 / 2 : ℝ)
  have hclm : (1 / 2 : ℝ) • ((2 : ℕ) • (innerSL ℝ (H x - f)).comp H) =
      innerSL ℝ (H.adjoint (H x - f)) := by
    ext v; simp [ContinuousLinearMap.adjoint_inner_left]
  rw [hclm] at hhalf; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hhalf

/-- Exact `gradient` evaluation for `cpLeastSquaresObj H f`. -/
@[simp]
theorem gradient_cpLeastSquaresObj (x : EuclideanSpace ℝ (Fin n)) :
    gradient (cpLeastSquaresObj H f) x = H.adjoint (H x - f) :=
  (hasGradientAt_cpLeastSquaresObj H f x).gradient

/-- Global convexity of `cpLeastSquaresObj H f`. -/
theorem convexOn_cpLeastSquaresObj : ConvexOn ℝ Set.univ (cpLeastSquaresObj H f) := by
  refine (convexOn_iff_inner_sub_nonneg_of_hasGradientAt convex_univ
    fun x _ ↦ hasGradientAt_cpLeastSquaresObj H f x).mpr fun x _ y _ ↦ ?_
  have hsub : H.adjoint (H y - f) - H.adjoint (H x - f) = H.adjoint (H (y - x)) := by
    rw [← map_sub, show (H y - f) - (H x - f) = H (y - x) by rw [map_sub]; abel]
  rw [hsub, ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- `‖H‖ ^ 2`-Lipschitz bound for `x ↦ H.adjoint (H x - f)`. -/
theorem norm_cpLeastSquaresGrad_sub_le (x y : EuclideanSpace ℝ (Fin n)) :
    ‖H.adjoint (H x - f) - H.adjoint (H y - f)‖ ≤ ‖H‖ ^ 2 * ‖x - y‖ := by
  rw [show H.adjoint (H x - f) - H.adjoint (H y - f) = H.adjoint (H (x - y)) by
    rw [← map_sub, show (H x - f) - (H y - f) = H (x - y) by rw [map_sub]; abel]]
  calc ‖H.adjoint (H (x - y))‖ ≤ ‖H.adjoint‖ * ‖H (x - y)‖ := H.adjoint.le_opNorm _
    _ = ‖H‖ * ‖H (x - y)‖ := by rw [ContinuousLinearMap.adjoint.norm_map H]
    _ ≤ ‖H‖ * (‖H‖ * ‖x - y‖) := mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg H)
    _ = ‖H‖ ^ 2 * ‖x - y‖ := by ring

/-- `LipschitzWith (‖H‖₊ ^ 2)` bound for `x ↦ H.adjoint (H x - f)`. -/
theorem lipschitzWith_cpLeastSquaresGrad :
    LipschitzWith (‖H‖₊ ^ 2) (fun x ↦ H.adjoint (H x - f)) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [dist_eq_norm, NNReal.coe_pow] using norm_cpLeastSquaresGrad_sub_le H f x y

/-- Cocoercivity of `x ↦ H.adjoint (H x - f)` with modulus `1 / β` (`0 < β`, `‖H‖ ^ 2 ≤ β`). -/
theorem isCocoercive_cpLeastSquaresGrad {β : ℝ} (hβ : 0 < β) (hH : ‖H‖ ^ 2 ≤ β) :
    IsCocoercive (1 / β) (fun x ↦ H.adjoint (H x - f)) := by
  have hgrad : gradient (cpLeastSquaresObj H f) = fun x ↦ H.adjoint (H x - f) :=
    funext (gradient_cpLeastSquaresObj H f)
  rw [← hgrad]
  refine isCocoercive_gradient_of_convexOn_lipschitz hβ (convexOn_cpLeastSquaresObj H f)
    (fun x ↦ by rw [gradient_cpLeastSquaresObj]; exact hasGradientAt_cpLeastSquaresObj H f x)
    (fun x y ↦ by
      rw [gradient_cpLeastSquaresObj, gradient_cpLeastSquaresObj]
      exact (norm_cpLeastSquaresGrad_sub_le H f x y).trans
        (mul_le_mul_of_nonneg_right hH (norm_nonneg _)))

/-- Properness of the extended-real lift of `cpLeastSquaresObj H f`. -/
theorem isProperPotential_coe_cpLeastSquaresObj :
    VariationalAnalysis.IsProperPotential (fun x ↦ (cpLeastSquaresObj H f x : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- Convexity of the real epigraph of `(cpLeastSquaresObj H f · : EReal)`. -/
theorem convex_epigraph_coe_cpLeastSquaresObj :
    Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ | (cpLeastSquaresObj H f p.1 : EReal) ≤ p.2} :=
  convex_epigraph_coe_of_convexOn (convexOn_cpLeastSquaresObj H f)

/-- Lower semicontinuity of the extended-real lift of `cpLeastSquaresObj H f`. -/
theorem lowerSemicontinuous_coe_cpLeastSquaresObj :
    LowerSemicontinuous (fun x ↦ (cpLeastSquaresObj H f x : EReal)) :=
  (continuous_coe_real_ereal.comp (continuous_cpLeastSquaresObj H f)).lowerSemicontinuous

/-- Pointwise convex subdifferential of `cpLeastSquaresObj H f`: singleton `{H.adjoint (H x - f)}`.
-/
theorem subdifferential_coe_cpLeastSquaresObj (x : EuclideanSpace ℝ (Fin n)) :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (cpLeastSquaresObj H f z : EReal)) x = {H.adjoint (H x - f)} :=
  subdifferential_coe_eq_singleton_of_hasGradientAt (convexOn_cpLeastSquaresObj H f)
    (hasGradientAt_cpLeastSquaresObj H f) x

/-- Operator equality between `∂(cpLeastSquaresObj H f)` and `ofFun (H^* (H · - f))`. -/
theorem subdifferential_coe_cpLeastSquaresObj_eq_ofFun :
    TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ (cpLeastSquaresObj H f z : EReal)) =
      MonotoneOperator.ofFun (fun z ↦ H.adjoint (H z - f)) :=
  funext fun x ↦ subdifferential_coe_cpLeastSquaresObj H f x

/-- Maximal monotonicity of `MonotoneOperator.ofFun (fun z ↦ H.adjoint (H z - f))`. -/
theorem isMaximalMonotone_cpLeastSquaresGrad :
    MonotoneOperator.IsMaximalMonotone
      (MonotoneOperator.ofFun (fun z : EuclideanSpace ℝ (Fin n) ↦ H.adjoint (H z - f))) := by
  rw [← subdifferential_coe_cpLeastSquaresObj_eq_ofFun H f]
  exact MonotoneOperator.isMaximalMonotone_subdifferential
    (isProperPotential_coe_cpLeastSquaresObj H f) (convex_epigraph_coe_cpLeastSquaresObj H f)
    (lowerSemicontinuous_coe_cpLeastSquaresObj H f)

/-- Linear-system characterization of the resolvent of `x ↦ H.adjoint (H x - f)` for `τ > 0`. -/
theorem eq_resolvent_cpLeastSquaresGrad_iff {τ : ℝ} (hτ : 0 < τ)
    (x u : EuclideanSpace ℝ (Fin n)) :
    u = MonotoneOperator.resolvent
        (MonotoneOperator.ofFun (fun z ↦ H.adjoint (H z - f))) τ x ↔
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + τ • H.adjoint.comp H) u =
        x + τ • H.adjoint f := by
  rw [(isMaximalMonotone_cpLeastSquaresGrad H f).eq_resolvent_iff hτ]
  simp only [MonotoneOperator.mem_ofFun_iff, exists_eq_left, FunLike.coe_add, Pi.add_apply,
    ContinuousLinearMap.id_apply, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    map_sub, smul_sub]
  refine ⟨fun h ↦ by rw [← h]; abel, fun h ↦ ?_⟩
  rw [show u + (τ • H.adjoint (H u) - τ • H.adjoint f) =
      (u + τ • H.adjoint (H u)) - τ • H.adjoint f by abel, h]; abel

/-- The resolvent of `x ↦ H.adjoint (H x - f)` satisfies the regularized normal equation. -/
theorem resolvent_cpLeastSquaresGrad_spec {τ : ℝ} (hτ : 0 < τ) (x : EuclideanSpace ℝ (Fin n)) :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) + τ • H.adjoint.comp H)
        (MonotoneOperator.resolvent
          (MonotoneOperator.ofFun (fun z ↦ H.adjoint (H z - f))) τ x) =
      x + τ • H.adjoint f :=
  (eq_resolvent_cpLeastSquaresGrad_iff H f hτ x _).mp rfl

end LeastSquares

/-- Scaled $\ell_1$ regularizer $z \mapsto \lambda \|z\|_1 = \lambda \sum_{i=1}^k |z_i|$. -/
noncomputable def l1ScaledObj {k : ℕ} (lam : ℝ) (z : EuclideanSpace ℝ (Fin k)) : ℝ :=
  Optimization.weightedL1 lam z

/-- Definitional unfolding of `l1ScaledObj`. -/
theorem l1ScaledObj_def {k : ℕ} (lam : ℝ) :
    l1ScaledObj (k := k) lam = fun z ↦ lam * ∑ i : Fin k, |z i| := rfl

/-- Pointwise evaluation formula for `l1ScaledObj`. -/
@[simp, grind =]
theorem l1ScaledObj_apply {k : ℕ} (lam : ℝ) (z : EuclideanSpace ℝ (Fin k)) :
    l1ScaledObj lam z = lam * ∑ i : Fin k, |z i| := rfl

/-- Nonnegativity of `l1ScaledObj` for `0 ≤ lam`. -/
theorem l1ScaledObj_nonneg {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) (z : EuclideanSpace ℝ (Fin k)) :
    0 ≤ l1ScaledObj lam z := Optimization.weightedL1_nonneg hlam z

/-- Continuity of `l1ScaledObj`. -/
@[continuity, fun_prop]
theorem continuous_l1ScaledObj {k : ℕ} (lam : ℝ) : Continuous (l1ScaledObj (k := k) lam) :=
  Optimization.continuous_weightedL1 lam

/-- Global convexity of `l1ScaledObj` for `0 ≤ lam`. -/
theorem convexOn_l1ScaledObj {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (l1ScaledObj (k := k) lam) := Optimization.convexOn_weightedL1 hlam

/-- Properness of the extended-real lift of `l1ScaledObj lam`. -/
theorem isProperPotential_coe_l1ScaledObj {k : ℕ} (lam : ℝ) :
    VariationalAnalysis.IsProperPotential
      (fun z : EuclideanSpace ℝ (Fin k) ↦ (l1ScaledObj lam z : EReal)) :=
  ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩

/-- Convexity of the real epigraph of `(l1ScaledObj lam · : EReal)` for `0 ≤ lam`. -/
theorem convex_epigraph_coe_l1ScaledObj {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin k) × ℝ | (l1ScaledObj lam p.1 : EReal) ≤ p.2} :=
  convex_epigraph_coe_of_convexOn (convexOn_l1ScaledObj hlam)

/-- Lower semicontinuity of the extended-real lift of `l1ScaledObj lam`. -/
theorem lowerSemicontinuous_coe_l1ScaledObj {k : ℕ} (lam : ℝ) :
    LowerSemicontinuous (fun z : EuclideanSpace ℝ (Fin k) ↦ (l1ScaledObj lam z : EReal)) :=
  Optimization.lowerSemicontinuous_weightedL1_ereal lam

/-- Coordinatewise subdifferential characterization of `l1ScaledObj lam` for `0 ≤ lam`. -/
theorem mem_subdifferential_l1ScaledObj_iff {k : ℕ} {lam : ℝ} (hlam : 0 ≤ lam)
    (z v : EuclideanSpace ℝ (Fin k)) :
    v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k)))
        (fun w ↦ (l1ScaledObj lam w : EReal)) z ↔
      ∀ i : Fin k, (0 < z i → v i = lam) ∧ (z i < 0 → v i = -lam) ∧ (z i = 0 → |v i| ≤ lam) := by
  change v ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k)))
      (fun w ↦ (Optimization.weightedL1 lam w : EReal)) z ↔ _
  rw [Optimization.mem_subdifferential_weightedL1_iff hlam]
  refine ⟨fun ⟨ha, hp, hn⟩ i ↦ ⟨hp i, hn i, fun _ ↦ ha i⟩, fun h ↦
    ⟨fun i ↦ ?_, fun i hi ↦ (h i).1 hi, fun i hi ↦ (h i).2.1 hi⟩⟩
  rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
  · rw [(h i).2.1 hlt, abs_neg, abs_of_nonneg hlam]
  · exact (h i).2.2 heq
  · rw [(h i).1 hgt, abs_of_nonneg hlam]

/-- Coordinatewise characterization of `opInv (∂(l1ScaledObj lam))` for `lam > 0`. -/
theorem mem_opInv_subdifferential_l1ScaledObj_iff {k : ℕ} {lam : ℝ} (hlam : 0 < lam)
    (y z : EuclideanSpace ℝ (Fin k)) :
    z ∈ MonotoneOperator.opInv
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k)))
          (fun w ↦ (l1ScaledObj lam w : EReal))) y ↔
      ∀ i : Fin k, |y i| ≤ lam ∧ (y i = -lam → z i ≤ 0) ∧ (|y i| < lam → z i = 0) ∧
        (y i = lam → 0 ≤ z i) := by
  rw [MonotoneOperator.mem_opInv_iff, mem_subdifferential_l1ScaledObj_iff hlam.le]
  refine forall_congr' fun i ↦ ⟨fun ⟨hp, hn, hz⟩ ↦ ?_, fun ⟨ha, hn, hm, hp⟩ ↦ ?_⟩
  · have hy : |y i| ≤ lam := by
      rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
      · rw [hn hlt, abs_neg, abs_of_nonneg hlam.le]
      · exact hz heq
      · rw [hp hgt, abs_of_nonneg hlam.le]
    refine ⟨hy, fun h ↦ not_lt.mp fun hgt ↦ by linarith [hp hgt], fun h ↦ ?_,
      fun h ↦ not_lt.mp fun hlt ↦ by linarith [hn hlt]⟩
    rcases lt_trichotomy (z i) 0 with hlt | heq | hgt
    · rw [hn hlt, abs_neg, abs_of_nonneg hlam.le] at h; exact absurd h (lt_irrefl lam)
    · exact heq
    · rw [hp hgt, abs_of_nonneg hlam.le] at h; exact absurd h (lt_irrefl lam)
  · refine ⟨fun hz ↦ ?_, fun hz ↦ ?_, fun _ ↦ ha⟩
    · rcases (abs_eq hlam.le).mp (le_antisymm ha (not_lt.mp fun h ↦ hz.ne' (hm h))) with h1 | h2
      · exact h1
      · exact absurd (hn h2) (not_le.mpr hz)
    · rcases (abs_eq hlam.le).mp (le_antisymm ha (not_lt.mp fun h ↦ hz.ne (hm h))) with h1 | h2
      · exact absurd (hp h1) (not_le.mpr hz)
      · exact h2

/-- Componentwise box clipping onto `[-lam, lam]^k`:
`(clipVec lam y) i = min (max (y i) (-lam)) lam`. -/
noncomputable def clipVec {k : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 fun i ↦ min (max (y i) (-lam)) lam

/-- Definitional unfolding of `clipVec`. -/
theorem clipVec_def {k : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) :
    clipVec lam y = WithLp.toLp 2 fun i ↦ min (max (y i) (-lam)) lam := rfl

/-- Coordinate evaluation of `clipVec`. -/
@[simp, grind =]
theorem clipVec_apply {k : ℕ} (lam : ℝ) (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    clipVec lam y i = min (max (y i) (-lam)) lam := rfl

/-- Closed-form clipping formula for `resolvent (opInv (∂(l1ScaledObj lam))) θ y` (`θ, lam > 0`).
-/
theorem resolvent_opInv_subdifferential_l1ScaledObj {k : ℕ} {θ lam : ℝ}
    (hθ : 0 < θ) (hlam : 0 < lam) (y : EuclideanSpace ℝ (Fin k)) :
    MonotoneOperator.resolvent (MonotoneOperator.opInv
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k)))
          (fun w ↦ (l1ScaledObj lam w : EReal)))) θ y = clipVec lam y := by
  have hA := MonotoneOperator.isMaximalMonotone_subdifferential
    (isProperPotential_coe_l1ScaledObj (k := k) lam)
    (convex_epigraph_coe_l1ScaledObj hlam.le) (lowerSemicontinuous_coe_l1ScaledObj lam)
  symm; rw [hA.opInv.eq_resolvent_iff_mem hθ, MonotoneOperator.mem_opInv_iff,
    mem_subdifferential_l1ScaledObj_iff hlam.le]
  intro i
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    clipVec_apply]
  rcases lt_or_ge (y i) (-lam) with hlo | hlo
  · have hc : min (max (y i) (-lam)) lam = -lam := by
      rw [max_eq_right hlo.le, min_eq_left (by linarith)]
    have hz : θ⁻¹ * (y i - min (max (y i) (-lam)) lam) < 0 := by
      rw [hc]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hθ) (by linarith)
    exact ⟨fun hp ↦ absurd hp (not_lt.mpr hz.le), fun _ ↦ hc, fun h0 ↦ absurd h0 hz.ne⟩
  · rcases le_or_gt (y i) lam with hhi | hhi
    · have hc : min (max (y i) (-lam)) lam = y i := by rw [max_eq_left hlo, min_eq_left hhi]
      have hz : θ⁻¹ * (y i - min (max (y i) (-lam)) lam) = 0 := by rw [hc, sub_self, mul_zero]
      exact ⟨fun hp ↦ absurd hz.symm hp.ne, fun hn ↦ absurd hz hn.ne,
        fun _ ↦ by rw [hc, abs_le]; exact ⟨hlo, hhi⟩⟩
    · have hc : min (max (y i) (-lam)) lam = lam := by
        rw [max_eq_left (by linarith), min_eq_right hhi.le]
      have hz : 0 < θ⁻¹ * (y i - min (max (y i) (-lam)) lam) := by
        rw [hc]; exact mul_pos (inv_pos.mpr hθ) (sub_pos.mpr hhi)
      exact ⟨fun _ ↦ hc, fun hn ↦ absurd hn (not_lt.mpr hz.le), fun h0 ↦ absurd h0 hz.ne'⟩

/-- First-order discrete difference operator `EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ]
EuclideanSpace ℝ (Fin n)` mapping `x ↦ (fun i ↦ x i.succ - x i.castSucc)`. -/
noncomputable def firstDiffOp (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun i : Fin n ↦ x i.succ - x i.castSucc
  map_add' x y := by ext i; simp; ring
  map_smul' c x := by ext i; simp [mul_sub]
  cont := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    (PiLp.continuous_apply 2 _ i.succ).sub (PiLp.continuous_apply 2 _ i.castSucc)

/-- Definitional unfolding of `firstDiffOp`. -/
theorem firstDiffOp_def (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) :
    firstDiffOp n x = WithLp.toLp 2 fun i : Fin n ↦ x i.succ - x i.castSucc := rfl

/-- Coordinate evaluation of `firstDiffOp`. -/
@[simp, grind =]
theorem firstDiffOp_apply (n : ℕ) (x : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    firstDiffOp n x i = x i.succ - x i.castSucc := rfl

/-- Operator norm bound `‖firstDiffOp n‖ ≤ 2`. -/
theorem norm_firstDiffOp_le (n : ℕ) : ‖firstDiffOp n‖ ≤ 2 :=
  ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ by
    have hsq : ‖firstDiffOp n x‖ ^ 2 ≤ (2 * ‖x‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq]
      have h1 : ∑ i : Fin n, x i.succ ^ 2 ≤ ∑ j : Fin (n + 1), x j ^ 2 := by
        rw [Fin.sum_univ_succ]; linarith [sq_nonneg (x 0)]
      have h2 : ∑ i : Fin n, x i.castSucc ^ 2 ≤ ∑ j : Fin (n + 1), x j ^ 2 := by
        rw [Fin.sum_univ_castSucc]; linarith [sq_nonneg (x (Fin.last n))]
      calc ∑ i : Fin n, (firstDiffOp n x i) ^ 2
            = ∑ i : Fin n, (x i.succ - x i.castSucc) ^ 2 := rfl
        _ ≤ ∑ i : Fin n, (2 * x i.succ ^ 2 + 2 * x i.castSucc ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by nlinarith [sq_nonneg (x i.succ + x i.castSucc)]
        _ = 2 * ∑ i : Fin n, x i.succ ^ 2 + 2 * ∑ i : Fin n, x i.castSucc ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 2 * (∑ j : Fin (n + 1), x j ^ 2) + 2 * (∑ j : Fin (n + 1), x j ^ 2) := by linarith
        _ = 2 ^ 2 * ∑ j : Fin (n + 1), x j ^ 2 := by ring
    exact le_of_sq_le_sq hsq (mul_nonneg (by norm_num) (norm_nonneg x))

section DualizedOp

variable {n m k : ℕ} (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))

/-- Dualized block operator $x \mapsto (H x, D x)$ for standard-form Chambolle–Pock splitting. -/
noncomputable def cpDualizedOp :
    EuclideanSpace ℝ (Fin n) →L[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ
    (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm :
      EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →L[ℝ]
        WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).comp (H.prod D)

/-- Definitional unfolding of `cpDualizedOp`. -/
theorem cpDualizedOp_def : cpDualizedOp H D =
    ((WithLp.prodContinuousLinearEquiv 2 ℝ
      (EuclideanSpace ℝ (Fin m)) (EuclideanSpace ℝ (Fin k))).symm :
        EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k) →L[ℝ]
          WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))).comp (H.prod D) := rfl

/-- Evaluation formula for `cpDualizedOp H D`. -/
@[simp, grind =]
theorem cpDualizedOp_apply (x : EuclideanSpace ℝ (Fin n)) :
    cpDualizedOp H D x = WithLp.toLp 2 (H x, D x) := rfl

/-- Adjoint formula for `cpDualizedOp H D`. -/
theorem cpDualizedOp_adjoint_apply
    (w : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k))) :
    (cpDualizedOp H D).adjoint w = H.adjoint w.fst + D.adjoint w.snd := by
  refine ext_inner_left ℝ fun x ↦ ?_
  simp only [ContinuousLinearMap.adjoint_inner_right, cpDualizedOp_apply, WithLp.prod_inner_apply,
    inner_add_right]
  rfl

/-- Squared operator norm estimate `‖cpDualizedOp H D‖ ^ 2 ≤ ‖H‖ ^ 2 + ‖D‖ ^ 2`. -/
theorem norm_sq_cpDualizedOp_le : ‖cpDualizedOp H D‖ ^ 2 ≤ ‖H‖ ^ 2 + ‖D‖ ^ 2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _)
    (ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_) 2).trans_eq
    (Real.sq_sqrt (by positivity))
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x))
  rw [cpDualizedOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd,
    mul_pow, Real.sq_sqrt (by positivity)]
  refine (add_le_add (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (H.le_opNorm x) 2)
    (by simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm x) 2)).trans_eq
    (by ring)

end DualizedOp

section CPConvergence

variable {n m k : ℕ} (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
  (f : EuclideanSpace ℝ (Fin m))

/-- Unconditional finite-dimensional minimizer attainment for the TV/$\ell_1$ regularized
least-squares problem `min_x cpLeastSquaresObj H f x + l1ScaledObj lam (D x)` (`lam > 0`). -/
theorem exists_isMinOn_cpProblem {lam : ℝ} (hlam : 0 < lam) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam (D z)) Set.univ xStar := by
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam (D z)
  let T := cpDualizedOp H D
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.ker T.toLinearMap
  have : CompleteSpace K := FiniteDimensional.completeSpace ℝ K
  let T_P : Kᗮ →ₗ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin k)) :=
    T.toLinearMap.comp Kᗮ.subtype
  have hker : LinearMap.ker T_P = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    exact Subtype.ext ((Submodule.disjoint_def.mp K.orthogonal_disjoint) _ hu u.2)
  obtain ⟨c, _, hc_anti⟩ := T_P.exists_antilipschitzWith hker
  let R : ℝ := (c : ℝ) * Real.sqrt ((2 * ‖f‖) ^ 2 + (Φ 0 / lam) ^ 2)
  have hR_nonneg : 0 ≤ R := mul_nonneg c.coe_nonneg (Real.sqrt_nonneg _)
  let S : Set (EuclideanSpace ℝ (Fin n)) := (Kᗮ : Set _) ∩ Metric.closedBall 0 R
  have hS_compact : IsCompact S :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset
      ((Submodule.isClosed_of_finiteDimensional Kᗮ).inter Metric.isClosed_closedBall)
      Set.inter_subset_right
  have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S :=
    ⟨Submodule.zero_mem _, Metric.mem_closedBall_self hR_nonneg⟩
  have hΦ_cont : Continuous Φ :=
    (continuous_cpLeastSquaresObj H f).add ((continuous_l1ScaledObj lam).comp D.continuous)
  obtain ⟨xStar, _, hxStar_min⟩ := hS_compact.exists_isMinOn ⟨0, h0S⟩ hΦ_cont.continuousOn
  refine ⟨xStar, fun y _ ↦ ?_⟩
  let yP : EuclideanSpace ℝ (Fin n) := Kᗮ.starProjection y
  have hy_sub : y - yP ∈ K := by
    dsimp only [yP]
    rw [K.starProjection_orthogonal_val y, sub_sub_cancel]; exact K.starProjection_apply_mem y
  have hTy_eq : T y = T yP := sub_eq_zero.mp ((map_sub T y yP).symm.trans hy_sub)
  have hHy_eq : H y = H yP := by simpa [T] using congrArg WithLp.fst hTy_eq
  have hDy_eq : D y = D yP := by simpa [T] using congrArg WithLp.snd hTy_eq
  have hΦy_eq : Φ y = Φ yP := by
    dsimp only [Φ]; rw [cpLeastSquaresObj_apply, cpLeastSquaresObj_apply, hHy_eq, hDy_eq]
  change Φ xStar ≤ Φ y; rw [hΦy_eq]
  rcases le_or_gt (Φ yP) (Φ 0) with hle | hlt
  · refine hxStar_min ⟨Kᗮ.starProjection_apply_mem y, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hΦ0 : Φ 0 = (1 / 2 : ℝ) * ‖f‖ ^ 2 := by
      simp [Φ, cpLeastSquaresObj_apply, l1ScaledObj_apply]
    have hH_le : ‖H yP‖ ≤ 2 * ‖f‖ := by
      have h1 : (1 / 2 : ℝ) * ‖H yP - f‖ ^ 2 ≤ (1 / 2 : ℝ) * ‖f‖ ^ 2 :=
        (le_add_of_nonneg_right (l1ScaledObj_nonneg hlam.le _)).trans (hΦ0 ▸ hle)
      have hsq : ‖H yP - f‖ ≤ ‖f‖ := le_of_sq_le_sq (by linarith) (norm_nonneg f)
      calc ‖H yP‖ = ‖(H yP - f) + f‖ := by congr 1; abel
        _ ≤ ‖H yP - f‖ + ‖f‖ := norm_add_le _ _
        _ ≤ 2 * ‖f‖ := by linarith
    have hD_le : ‖D yP‖ ≤ Φ 0 / lam := by
      have h1 : lam * ∑ i : Fin k, |(D yP) i| ≤ Φ 0 :=
        (le_add_of_nonneg_left (cpLeastSquaresObj_nonneg H f yP)).trans hle
      have h2 := mul_le_mul_of_nonneg_left (norm_le_sum_abs (D yP)) hlam.le
      exact (le_div_iff₀ hlam).mpr (by rw [mul_comm]; exact h2.trans h1)
    have hTyP_sq : ‖T yP‖ ^ 2 ≤ (2 * ‖f‖) ^ 2 + (Φ 0 / lam) ^ 2 := by
      rw [cpDualizedOp_apply, WithLp.prod_norm_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hH_le 2)
        (pow_le_pow_left₀ (norm_nonneg _) hD_le 2)
    have hanti := hc_anti.le_mul_dist ⟨yP, Kᗮ.starProjection_apply_mem y⟩ 0
    simp only [dist_zero_right, map_zero] at hanti
    exact hanti.trans (mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le hTyP_sq) c.coe_nonneg)
  · exact (hxStar_min h0S).trans hlt.le

/-- **Section 4.1.2 (Inexact Chambolle–Pock for regularized least squares)**: weak convergence of
Algorithm 3 applied to $\min_x \frac{1}{2}\|H x - f\|_2^2 + \lambda\|D x\|_1$
with $\|D\| \le 2$, $\tau = 1/(2\kappa)$, $\theta = \kappa/2$ ($\kappa > 0$), $\lambda > 0$, and
$\sigma \in [0, 1)$. -/
theorem thm_hpe_cp_variational {lam κ σ : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) (hD : ‖D‖ ≤ 2) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {x xTilde a : ℕ → EuclideanSpace ℝ (Fin n)} {y yTilde : ℕ → EuclideanSpace ℝ (Fin k)}
    (ha : ∀ j : ℕ, a (j + 1) = H.adjoint (H (xTilde (j + 1)) - f))
    (hyTilde : ∀ j : ℕ, yTilde (j + 1) = clipVec lam (y j + (κ / 2) • D
      (xTilde (j + 1) - (1 / (2 * κ)) • (a (j + 1) + D.adjoint (y j)))))
    (herr : ∀ j : ℕ, (1 / (2 * κ))⁻¹ * ‖(1 / (2 * κ)) • a (j + 1) + xTilde (j + 1) -
          (x j - (1 / (2 * κ)) • D.adjoint (y j))‖ ^ 2 ≤
        σ ^ 2 * MonotoneOperator.metricNorm (cpPrecond D (1 / (2 * κ)) (κ / 2))
          (WithLp.toLp 2 (xTilde (j + 1) - x j, yTilde (j + 1) - y j)) ^ 2)
    (hux : ∀ j : ℕ, x (j + 1) = (x j - (1 / (2 * κ)) • D.adjoint (y j)) - (1 / (2 * κ)) • a (j + 1))
    (huy : ∀ j : ℕ, y (j + 1) = yTilde (j + 1)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin n)) (yStar : EuclideanSpace ℝ (Fin k)),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam (D z)) Set.univ xStar ∧
      (∀ (z₁ : EuclideanSpace ℝ (Fin n)) (z₂ : EuclideanSpace ℝ (Fin k)),
        cpLagrangian D (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar z₂ ≤
          cpLagrangian D (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar yStar ∧
        cpLagrangian D (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar yStar ≤
          cpLagrangian D (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) z₁ yStar) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
          (WithLp.toLp 2 (xTilde j, yTilde j)))
        atTop (𝓝 (toWeakSpace ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin k)))
          (WithLp.toLp 2 (xStar, yStar)))) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (xTilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) xStar)) := by
  let f₁ : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (cpLeastSquaresObj H f z : EReal)
  let f₂ : EuclideanSpace ℝ (Fin k) → EReal := fun z ↦ (l1ScaledObj lam z : EReal)
  have hf₁_prop := isProperPotential_coe_cpLeastSquaresObj H f
  have hf₁_conv := convex_epigraph_coe_cpLeastSquaresObj H f
  have hf₂_prop := isProperPotential_coe_l1ScaledObj (k := k) lam
  have hf₂_conv := convex_epigraph_coe_l1ScaledObj (k := k) hlam.le
  have hstep : (1 / (2 * κ)) * (κ / 2) * ‖D‖ ^ 2 ≤ 1 := by
    have hmul : (1 / (2 * κ)) * (κ / 2) = (1 / 4 : ℝ) := by field_simp [hκ.ne']; norm_num
    have hD2 : ‖D‖ ^ 2 ≤ 4 :=
      (pow_le_pow_left₀ (norm_nonneg D) hD 2).trans_eq (by norm_num)
    rw [hmul]; linarith
  have hCP : ChambollePockIter D
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f₁)
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k))) f₂)
      x xTilde a y yTilde (1 / (2 * κ)) (κ / 2) σ :=
    { tau_pos := by positivity, theta_pos := by positivity, step_cond := hstep
      sigma_nonneg := hσ₀, sigma_lt_one := hσ₁
      a_mem := fun j ↦ by rw [subdifferential_coe_cpLeastSquaresObj, Set.mem_singleton_iff, ha j]
      yTilde_eq := fun j ↦ by
        rw [hyTilde j, resolvent_opInv_subdifferential_l1ScaledObj (by positivity) hlam]
      error_cond := herr, update_x := hux, update_y := huy }
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_cpProblem H D f hlam
  have hzero_min : (0 : EuclideanSpace ℝ (Fin n)) ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
        (fun z ↦ f₁ z + f₂ (D z)) x₀ := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨?_, ?_, fun z ↦ ?_⟩
    · dsimp only [f₁, f₂]; rw [← EReal.coe_add]; exact EReal.coe_ne_bot _
    · dsimp only [f₁, f₂]; rw [← EReal.coe_add]; exact EReal.coe_ne_top _
    · simpa only [f₁, f₂, ← EReal.coe_add, EReal.coe_le_coe_iff, innerₗ_apply_apply,
        inner_zero_right, EReal.coe_zero, add_zero] using isMinOn_univ_iff.mp hx₀ z
  have hqual : ∃ z₀ : EuclideanSpace ℝ (Fin n), f₁ z₀ ≠ ⊤ ∧ f₂ (D z₀) ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 (D z₀), f₂ w ≤ M := by
    refine ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _, l1ScaledObj lam (D 0) + 1, ?_⟩
    filter_upwards [(continuous_l1ScaledObj lam).continuousAt.eventually
      (gt_mem_nhds (lt_add_one (l1ScaledObj lam (D 0))))] with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  rw [TauCeti.subdifferential_innerₗ_add_comp_eq D hf₁_conv hf₂_conv
    hf₁_prop.ne_bot hf₂_prop.ne_bot hqual x₀] at hzero_min
  obtain ⟨v₁, hv₁, _, ⟨v₂, hv₂, rfl⟩, hsum⟩ := Set.mem_add.1 hzero_min
  have hne : (MonotoneOperator.zeroSet (cpPrimalOp D
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f₁)
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin k))) f₂))).Nonempty :=
    ⟨x₀, by
      rw [MonotoneOperator.mem_zeroSet_iff, mem_cpPrimalOp_iff]; exact ⟨v₁, hv₁, v₂, hv₂, hsum⟩⟩
  obtain ⟨xStar, yStar, hmin, hsad, hweak_pair, hweak_x⟩ :=
    thm_chambolle_pock_convex_weak_conv D hf₁_prop hf₁_conv
      (lowerSemicontinuous_coe_cpLeastSquaresObj H f)
      hf₂_prop hf₂_conv (lowerSemicontinuous_coe_l1ScaledObj (k := k) lam) hne hCP
  refine ⟨xStar, yStar, fun z _ ↦ ?_, hsad, hweak_pair, hweak_x⟩
  simpa only [f₁, f₂, ← EReal.coe_add, EReal.coe_le_coe_iff] using hmin (mem_univ z)

end CPConvergence

/-- Specialized Section 4.1.2 convergence theorem for `D = firstDiffOp n`. -/
theorem thm_hpe_cp_variational_firstDiffOp {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m)) {lam κ σ : ℝ}
    (hlam : 0 < lam) (hκ : 0 < κ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {x xTilde a : ℕ → EuclideanSpace ℝ (Fin (n + 1))} {y yTilde : ℕ → EuclideanSpace ℝ (Fin n)}
    (ha : ∀ j : ℕ, a (j + 1) = H.adjoint (H (xTilde (j + 1)) - f))
    (hyTilde : ∀ j : ℕ, yTilde (j + 1) = clipVec lam (y j + (κ / 2) • firstDiffOp n
      (xTilde (j + 1) - (1 / (2 * κ)) • (a (j + 1) + (firstDiffOp n).adjoint (y j)))))
    (herr : ∀ j : ℕ, (1 / (2 * κ))⁻¹ * ‖(1 / (2 * κ)) • a (j + 1) + xTilde (j + 1) -
          (x j - (1 / (2 * κ)) • (firstDiffOp n).adjoint (y j))‖ ^ 2 ≤
        σ ^ 2 * MonotoneOperator.metricNorm (cpPrecond (firstDiffOp n) (1 / (2 * κ)) (κ / 2))
          (WithLp.toLp 2 (xTilde (j + 1) - x j, yTilde (j + 1) - y j)) ^ 2)
    (hux : ∀ j : ℕ, x (j + 1) =
      (x j - (1 / (2 * κ)) • (firstDiffOp n).adjoint (y j)) - (1 / (2 * κ)) • a (j + 1))
    (huy : ∀ j : ℕ, y (j + 1) = yTilde (j + 1)) :
    ∃ (xStar : EuclideanSpace ℝ (Fin (n + 1))) (yStar : EuclideanSpace ℝ (Fin n)),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam (firstDiffOp n z))
        Set.univ xStar ∧
      (∀ (z₁ : EuclideanSpace ℝ (Fin (n + 1))) (z₂ : EuclideanSpace ℝ (Fin n)),
        cpLagrangian (firstDiffOp n) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar z₂ ≤
          cpLagrangian (firstDiffOp n) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar yStar ∧
        cpLagrangian (firstDiffOp n) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar yStar ≤
          cpLagrangian (firstDiffOp n) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) z₁ yStar) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (xTilde j, yTilde j)))
        atTop (𝓝 (toWeakSpace ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin n)))
          (WithLp.toLp 2 (xStar, yStar)))) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (xTilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin (n + 1))) xStar)) :=
  thm_hpe_cp_variational H (firstDiffOp n) f hlam hκ (norm_firstDiffOp_le n) hσ₀ hσ₁
    ha hyTilde herr hux huy

end ChambollePockModel

/-! ### Section 4.2: Huber–TV Regularized Least Squares & Davis–Yin / Forward–Backward -/

section DavisYinModel

/-- Scaled scalar Huber loss `δ * VariationalAnalysis.huberLoss δ t`. -/
noncomputable def huberLossScaled (δ t : ℝ) : ℝ := δ * VariationalAnalysis.huberLoss δ t

/-- Definitional unfolding of `huberLossScaled`. -/
theorem huberLossScaled_def (δ t : ℝ) :
    huberLossScaled δ t = δ * VariationalAnalysis.huberLoss δ t := rfl

/-- Quadratic-regime formula for `huberLossScaled` when `|t| ≤ δ`. -/
@[simp, grind =]
theorem huberLossScaled_of_abs_le {δ t : ℝ} (h : |t| ≤ δ) :
    huberLossScaled δ t = (1 / 2 : ℝ) * t ^ 2 := by
  rw [huberLossScaled_def, VariationalAnalysis.huberLoss_of_abs_le h]
  rcases eq_or_ne δ 0 with rfl | hδ
  · simp [abs_nonpos_iff.mp h]
  · field_simp [hδ]

/-- Linear-regime formula for `huberLossScaled` when `δ < |t|`. -/
theorem huberLossScaled_of_lt_abs {δ t : ℝ} (h : δ < |t|) :
    huberLossScaled δ t = δ * (|t| - δ / 2) := by
  rw [huberLossScaled_def, VariationalAnalysis.huberLoss_of_lt_abs h]

/-- Evenness of `huberLossScaled`. -/
@[simp]
theorem huberLossScaled_neg (δ t : ℝ) : huberLossScaled δ (-t) = huberLossScaled δ t := by
  simp [huberLossScaled_def]

/-- Nonnegativity of `huberLossScaled` for `0 ≤ δ`. -/
theorem huberLossScaled_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) : 0 ≤ huberLossScaled δ t := by
  by_cases h : |t| ≤ δ
  · rw [huberLossScaled_of_abs_le h]; positivity
  · rw [huberLossScaled_of_lt_abs (lt_of_not_ge h)]
    exact mul_nonneg hδ (by linarith [lt_of_not_ge h])

/-- Derivative of `huberLossScaled δ`: `t` for `|t| ≤ δ`, `δ` for `t > δ`, and `-δ` for `t < -δ`. -/
noncomputable def huberGradScalar (δ t : ℝ) : ℝ :=
  if |t| ≤ δ then t else if 0 ≤ t then δ else -δ

/-- Definitional unfolding of `huberGradScalar`. -/
theorem huberGradScalar_def (δ t : ℝ) :
    huberGradScalar δ t = if |t| ≤ δ then t else if 0 ≤ t then δ else -δ := rfl

/-- Quadratic-regime formula for `huberGradScalar` when `|t| ≤ δ`. -/
@[simp, grind =]
theorem huberGradScalar_of_abs_le {δ t : ℝ} (h : |t| ≤ δ) : huberGradScalar δ t = t := by
  simp [huberGradScalar, h]

/-- Upper saturation formula for `huberGradScalar` when `δ < t` and `0 ≤ δ`. -/
theorem huberGradScalar_of_lt {δ t : ℝ} (hδ : 0 ≤ δ) (h : δ < t) : huberGradScalar δ t = δ := by
  simp [huberGradScalar, not_le.mpr (lt_of_lt_of_le h (le_abs_self t)), hδ.trans h.le]

/-- Lower saturation formula for `huberGradScalar` when `t < -δ` and `0 ≤ δ`. -/
theorem huberGradScalar_of_lt_neg {δ t : ℝ} (hδ : 0 ≤ δ) (h : t < -δ) :
    huberGradScalar δ t = -δ := by
  have ht : ¬ 0 ≤ t := not_le.mpr (by linarith)
  have habs : ¬ |t| ≤ δ := not_le.mpr (by linarith [neg_le_abs t])
  simp [huberGradScalar, habs, ht]

/-- Clamping identity `huberGradScalar δ t = min (max t (-δ)) δ` for `0 ≤ δ`. -/
theorem huberGradScalar_eq_clip {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    huberGradScalar δ t = min (max t (-δ)) δ := by
  by_cases h : |t| ≤ δ
  · obtain ⟨hlo, hhi⟩ := abs_le.mp h
    rw [huberGradScalar_of_abs_le h, max_eq_left hlo, min_eq_left hhi]
  · rcases lt_abs.mp (lt_of_not_ge h) with hpos | hneg
    · rw [huberGradScalar_of_lt hδ hpos, max_eq_left (by linarith), min_eq_right hpos.le]
    · have hlt : t < -δ := by linarith
      rw [huberGradScalar_of_lt_neg hδ hlt, max_eq_right hlt.le, min_eq_left (by linarith)]

/-- Oddness of `huberGradScalar` for `0 ≤ δ`. -/
@[simp]
theorem huberGradScalar_neg {δ : ℝ} (hδ : 0 ≤ δ) (t : ℝ) :
    huberGradScalar δ (-t) = -huberGradScalar δ t := by
  rw [huberGradScalar_def, huberGradScalar_def, abs_neg]
  by_cases h : |t| ≤ δ
  · simp [h]
  · have hne : t ≠ 0 := by rintro rfl; simp only [abs_zero] at h; exact h hδ
    rcases lt_or_gt_of_ne hne with ht | ht
    · simp [h, not_le.mpr ht, (neg_pos.mpr ht).le]
    · simp [h, ht.le, not_le.mpr (neg_lt_zero.mpr ht)]

private lemma huberLossScaled_eq_smoothAbs (δ t : ℝ) :
    huberLossScaled δ t = δ * Convex.smoothAbs δ t - δ ^ 2 / 2 := by
  rw [huberLossScaled_def, Convex.smoothAbs_eq_huberLoss_add]; ring

private lemma huberGradScalar_eq_mul_smoothAbsDeriv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    huberGradScalar δ t = δ * Convex.smoothAbsDeriv δ t := by
  by_cases h : |t| ≤ δ
  · rw [huberGradScalar_of_abs_le h, Convex.smoothAbsDeriv_of_abs_le hδ h]; field_simp [hδ.ne']
  · rcases lt_abs.mp (lt_of_not_ge h) with hpos | hneg
    · rw [huberGradScalar_of_lt hδ.le hpos, Convex.smoothAbsDeriv_of_le hδ hpos.le, mul_one]
    · have hlt : t < -δ := by linarith
      rw [huberGradScalar_of_lt_neg hδ.le hlt, Convex.smoothAbsDeriv_of_le_neg hδ hlt.le]; ring

/-- Exact derivative of `huberLossScaled δ` for `δ > 0`. -/
theorem hasDerivAt_huberLossScaled {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (huberLossScaled δ) (huberGradScalar δ t) t := by
  have heq : huberLossScaled δ = fun s ↦ δ * Convex.smoothAbs δ s - δ ^ 2 / 2 :=
    funext (huberLossScaled_eq_smoothAbs δ)
  rw [heq, huberGradScalar_eq_mul_smoothAbsDeriv hδ]
  simpa using ((Convex.hasDerivAt_smoothAbs hδ t).const_mul δ).sub_const (δ ^ 2 / 2)

/-- Continuity of `huberLossScaled δ` for `0 ≤ δ`. -/
@[continuity, fun_prop]
theorem continuous_huberLossScaled {δ : ℝ} (hδ : 0 ≤ δ) : Continuous (huberLossScaled δ) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [show huberLossScaled 0 = 0 from funext fun t ↦ by simp [huberLossScaled_def]]
    exact continuous_const
  · exact continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_huberLossScaled hδ_pos t).continuousAt

/-- `1`-Lipschitzness of `huberGradScalar δ` for `0 ≤ δ`. -/
theorem abs_huberGradScalar_sub_le {δ : ℝ} (hδ : 0 ≤ δ) (t₁ t₂ : ℝ) :
    |huberGradScalar δ t₁ - huberGradScalar δ t₂| ≤ |t₁ - t₂| := by
  rw [huberGradScalar_eq_clip hδ, huberGradScalar_eq_clip hδ]
  have hmin (a b : ℝ) : |min a δ - min b δ| ≤ |a - b| := by
    rcases le_total a δ with ha | ha <;> rcases le_total b δ with hb | hb <;>
      simp [ha, hb, abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  have hmax (a b : ℝ) : |max a (-δ) - max b (-δ)| ≤ |a - b| := by
    rcases le_total a (-δ) with ha | ha <;> rcases le_total b (-δ) with hb | hb <;>
      simp [ha, hb, abs_le] <;>
      constructor <;> linarith [le_abs_self (a - b), neg_le_abs (a - b)]
  exact (hmin _ _).trans (hmax t₁ t₂)

/-- Global convexity of `huberLossScaled δ` for `0 ≤ δ`. -/
theorem convexOn_huberLossScaled {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (huberLossScaled δ) := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [show huberLossScaled 0 = 0 from funext fun t ↦ by simp [huberLossScaled_def]]
    exact convexOn_const 0 convex_univ
  · refine Monotone.convexOn_univ_of_deriv
      (fun t ↦ (hasDerivAt_huberLossScaled hδ_pos t).differentiableAt) ?_
    rw [show deriv (huberLossScaled δ) = fun t ↦ δ * Convex.smoothAbsDeriv δ t from
      funext fun t ↦ by
        rw [(hasDerivAt_huberLossScaled hδ_pos t).deriv,
          huberGradScalar_eq_mul_smoothAbsDeriv hδ_pos]]
    exact (Convex.monotone_smoothAbsDeriv hδ_pos).const_mul hδ_pos.le

section HuberVec

variable {k : ℕ} (δ : ℝ)

/-- Vector Huber loss $L_\delta(y) = \sum_{i=1}^k h_\delta(y_i)$ on `EuclideanSpace ℝ (Fin k)`. -/
noncomputable def huberVecObj (y : EuclideanSpace ℝ (Fin k)) : ℝ :=
  ∑ i : Fin k, huberLossScaled δ (y i)

/-- Definitional unfolding of `huberVecObj`. -/
theorem huberVecObj_def :
    huberVecObj (k := k) δ = fun y ↦ ∑ i : Fin k, huberLossScaled δ (y i) := rfl

/-- Pointwise evaluation formula for `huberVecObj`. -/
@[simp, grind =]
theorem huberVecObj_apply (y : EuclideanSpace ℝ (Fin k)) :
    huberVecObj δ y = ∑ i : Fin k, huberLossScaled δ (y i) := rfl

/-- Gradient vector $\nabla L_\delta(y) \in \mathbb{R}^k$ with components `huberGradScalar δ (y i)`.
-/
noncomputable def huberVecGrad (y : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  WithLp.toLp 2 fun i ↦ huberGradScalar δ (y i)

/-- Definitional unfolding of `huberVecGrad`. -/
theorem huberVecGrad_def (y : EuclideanSpace ℝ (Fin k)) :
    huberVecGrad δ y = WithLp.toLp 2 fun i ↦ huberGradScalar δ (y i) := rfl

/-- Coordinate evaluation of `huberVecGrad`. -/
@[simp, grind =]
theorem huberVecGrad_apply (y : EuclideanSpace ℝ (Fin k)) (i : Fin k) :
    huberVecGrad δ y i = huberGradScalar δ (y i) := rfl

end HuberVec

/-- Nonnegativity of `huberVecObj` for `0 ≤ δ`. -/
theorem huberVecObj_nonneg {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) (y : EuclideanSpace ℝ (Fin k)) :
    0 ≤ huberVecObj δ y := Finset.sum_nonneg fun i _ ↦ huberLossScaled_nonneg hδ (y i)

/-- Continuity of `huberVecObj δ` for `0 ≤ δ`. -/
@[continuity, fun_prop]
theorem continuous_huberVecObj {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    Continuous (huberVecObj (k := k) δ) := by
  rw [huberVecObj_def]
  have hc : ∀ i : Fin k, Continuous fun z : EuclideanSpace ℝ (Fin k) ↦
      huberLossScaled δ (z i) := fun i ↦
    (continuous_huberLossScaled hδ).comp ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _))
  fun_prop

/-- Fréchet gradient of `huberVecObj δ` (`δ > 0`). -/
theorem hasGradientAt_huberVecObj {k : ℕ} {δ : ℝ} (hδ : 0 < δ)
    (y : EuclideanSpace ℝ (Fin k)) :
    HasGradientAt (huberVecObj δ) (huberVecGrad δ y) y := by
  rw [hasGradientAt_iff_hasFDerivAt_innerSL, hasFDerivAt_iff_isLittleO_nhds_zero]
  have hterm : ∀ i : Fin k, (fun h : EuclideanSpace ℝ (Fin k) ↦
      huberLossScaled δ (y i + h i) - huberLossScaled δ (y i) -
        h i * huberGradScalar δ (y i)) =o[𝓝 0] (fun h ↦ h) := fun i ↦ by
    have ht0 : Tendsto (fun h : EuclideanSpace ℝ (Fin k) ↦ h i) (𝓝 0) (𝓝 0) :=
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 (fun _ : Fin k ↦ ℝ))).tendsto' 0 0 rfl
    have hd := (hasDerivAt_iff_isLittleO_nhds_zero.mp
      (hasDerivAt_huberLossScaled hδ (y i))).comp_tendsto ht0
    have hb : (fun h : EuclideanSpace ℝ (Fin k) ↦ h i) =O[𝓝 0] (fun h ↦ h) :=
      Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun h ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i)
    simpa [Function.comp_def, smul_eq_mul] using hd.trans_isBigO hb
  have hsum : (fun h : EuclideanSpace ℝ (Fin k) ↦ ∑ i : Fin k,
      (huberLossScaled δ (y i + h i) - huberLossScaled δ (y i) -
        h i * huberGradScalar δ (y i))) =o[𝓝 0] (fun h ↦ h) := by
    classical
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty => simp
    | @insert i s his ih =>
      simpa only [Finset.sum_insert his] using (hterm i).add ih
  refine hsum.congr' (Eventually.of_forall fun h ↦ ?_) EventuallyEq.rfl
  simp [huberVecObj_apply, huberVecGrad_apply, PiLp.inner_apply, Finset.sum_sub_distrib, mul_comm]

/-- Global convexity of `huberVecObj δ` for `0 ≤ δ`. -/
theorem convexOn_huberVecObj {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    ConvexOn ℝ Set.univ (huberVecObj (k := k) δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [huberVecObj_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [smul_eq_mul] using
      (convexOn_huberLossScaled hδ).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab

/-- `1`-Lipschitz norm bound for `huberVecGrad δ` (`0 ≤ δ`). -/
theorem norm_huberVecGrad_sub_le {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ)
    (y₁ y₂ : EuclideanSpace ℝ (Fin k)) :
    ‖huberVecGrad δ y₁ - huberVecGrad δ y₂‖ ≤ ‖y₁ - y₂‖ := by
  have hsq : ‖huberVecGrad δ y₁ - huberVecGrad δ y₂‖ ^ 2 ≤ ‖y₁ - y₂‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    change (huberGradScalar δ (y₁ i) - huberGradScalar δ (y₂ i)) ^ 2 ≤ (y₁ i - y₂ i) ^ 2
    rw [← sq_abs (huberGradScalar δ (y₁ i) - huberGradScalar δ (y₂ i)), ← sq_abs (y₁ i - y₂ i)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_huberGradScalar_sub_le hδ (y₁ i) (y₂ i)) 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- `LipschitzWith 1` bound for `huberVecGrad δ` (`0 ≤ δ`). -/
theorem lipschitzWith_one_huberVecGrad {k : ℕ} {δ : ℝ} (hδ : 0 ≤ δ) :
    LipschitzWith 1 (huberVecGrad (k := k) δ) :=
  LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ by
    simpa [dist_eq_norm] using norm_huberVecGrad_sub_le hδ y₁ y₂

section HuberTV

variable {n k : ℕ}

/-- Smooth Huber–TV composition objective `x ↦ lam₂ * huberVecObj δ (D x)`. -/
noncomputable def huberTVObj (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := lam₂ * huberVecObj δ (D x)

/-- Definitional unfolding of `huberTVObj`. -/
theorem huberTVObj_def (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    huberTVObj lam₂ δ D = fun x ↦ lam₂ * huberVecObj δ (D x) := rfl

/-- Pointwise evaluation formula for `huberTVObj`. -/
@[simp, grind =]
theorem huberTVObj_apply (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : huberTVObj lam₂ δ D x = lam₂ * huberVecObj δ (D x) := rfl

/-- Nonnegativity of `huberTVObj` when `0 ≤ lam₂` and `0 ≤ δ`. -/
theorem huberTVObj_nonneg {lam₂ δ : ℝ} (hlam₂ : 0 ≤ lam₂) (hδ : 0 ≤ δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : 0 ≤ huberTVObj lam₂ δ D x :=
  mul_nonneg hlam₂ (huberVecObj_nonneg hδ (D x))

/-- Continuity of `huberTVObj lam₂ δ D` when `0 ≤ δ`. -/
@[continuity, fun_prop]
theorem continuous_huberTVObj (lam₂ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    Continuous (huberTVObj lam₂ δ D) :=
  continuous_const.mul ((continuous_huberVecObj hδ).comp D.continuous)

/-- Gradient of `huberTVObj`: `lam₂ • D.adjoint (huberVecGrad δ (D x))`. -/
noncomputable def huberTVGrad (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  lam₂ • D.adjoint (huberVecGrad δ (D x))

/-- Definitional unfolding of `huberTVGrad`. -/
theorem huberTVGrad_def (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    huberTVGrad lam₂ δ D = fun x ↦ lam₂ • D.adjoint (huberVecGrad δ (D x)) := rfl

/-- Pointwise evaluation formula for `huberTVGrad`. -/
@[simp, grind =]
theorem huberTVGrad_apply (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    huberTVGrad lam₂ δ D x = lam₂ • D.adjoint (huberVecGrad δ (D x)) := rfl

/-- Fréchet gradient of `huberTVObj lam₂ δ D` (`δ > 0`). -/
theorem hasGradientAt_huberTVObj (lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (huberTVObj lam₂ δ D) (huberTVGrad lam₂ δ D x) x := by
  have hcomp := (hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_huberVecObj hδ (D x))).comp x D.hasFDerivAt
  have hmul : HasFDerivAt (huberTVObj lam₂ δ D)
      (lam₂ • (innerSL ℝ (huberVecGrad δ (D x))).comp D) x := by
    simpa [huberTVObj_def] using hcomp.const_mul lam₂
  have hclm : lam₂ • (innerSL ℝ (huberVecGrad δ (D x))).comp D =
      innerSL ℝ (huberTVGrad lam₂ δ D x) := by
    ext v; simp [huberTVGrad_apply, ContinuousLinearMap.adjoint_inner_left]
  rw [hclm] at hmul; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hmul

/-- Exact `gradient` evaluation for `huberTVObj lam₂ δ D` (`δ > 0`). -/
@[simp]
theorem gradient_huberTVObj (lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : gradient (huberTVObj lam₂ δ D) x = huberTVGrad lam₂ δ D x :=
  (hasGradientAt_huberTVObj lam₂ hδ D x).gradient

/-- Global convexity of `huberTVObj lam₂ δ D` for `0 ≤ lam₂` and `0 ≤ δ`. -/
theorem convexOn_huberTVObj {lam₂ δ : ℝ} (hlam₂ : 0 ≤ lam₂) (hδ : 0 ≤ δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ConvexOn ℝ Set.univ (huberTVObj lam₂ δ D) :=
  ((convexOn_huberVecObj hδ).comp_linearMap D.toLinearMap).smul hlam₂

/-- `lam₂ * ‖D‖ ^ 2`-Lipschitz bound for `huberTVGrad lam₂ δ D` (`0 ≤ lam₂`, `0 ≤ δ`). -/
theorem norm_huberTVGrad_sub_le {lam₂ δ : ℝ} (hlam₂ : 0 ≤ lam₂) (hδ : 0 ≤ δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖huberTVGrad lam₂ δ D x - huberTVGrad lam₂ δ D y‖ ≤ lam₂ * ‖D‖ ^ 2 * ‖x - y‖ := by
  rw [huberTVGrad_apply, huberTVGrad_apply, ← smul_sub, ← map_sub, norm_smul,
    Real.norm_of_nonneg hlam₂]
  have hvec := norm_huberVecGrad_sub_le hδ (D x) (D y)
  have hDx : ‖D x - D y‖ ≤ ‖D‖ * ‖x - y‖ := by rw [← map_sub]; exact D.le_opNorm (x - y)
  calc lam₂ * ‖D.adjoint (huberVecGrad δ (D x) - huberVecGrad δ (D y))‖
        ≤ lam₂ * (‖D.adjoint‖ * ‖huberVecGrad δ (D x) - huberVecGrad δ (D y)‖) :=
      mul_le_mul_of_nonneg_left (D.adjoint.le_opNorm _) hlam₂
    _ ≤ lam₂ * (‖D‖ * (‖D‖ * ‖x - y‖)) := by
      rw [ContinuousLinearMap.adjoint.norm_map D]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hvec.trans hDx) (norm_nonneg D)) hlam₂
    _ = lam₂ * ‖D‖ ^ 2 * ‖x - y‖ := by ring

/-- `(1 / β)`-cocoercivity of `huberTVGrad lam₂ δ D` for any `β > 0` with `lam₂ * ‖D‖ ^ 2 ≤ β`. -/
theorem isCocoercive_huberTVGrad {lam₂ δ β : ℝ} (hlam₂ : 0 ≤ lam₂) (hδ : 0 < δ) (hβ : 0 < β)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) (hD : lam₂ * ‖D‖ ^ 2 ≤ β) :
    IsCocoercive (1 / β) (huberTVGrad lam₂ δ D) := by
  have hgrad : gradient (huberTVObj lam₂ δ D) = huberTVGrad lam₂ δ D :=
    funext (gradient_huberTVObj lam₂ hδ D)
  rw [← hgrad]
  refine isCocoercive_gradient_of_convexOn_lipschitz hβ (convexOn_huberTVObj hlam₂ hδ.le D)
    (fun x ↦ by rw [gradient_huberTVObj _ hδ]; exact hasGradientAt_huberTVObj lam₂ hδ D x)
    (fun x y ↦ by
      rw [gradient_huberTVObj _ hδ, gradient_huberTVObj _ hδ]
      exact (norm_huberTVGrad_sub_le hlam₂ hδ.le D x y).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _)))

/-- Specialized `(1 / (4 * lam₂))`-cocoercivity of `huberTVGrad lam₂ δ D` when `‖D‖ ≤ 2`. -/
theorem isCocoercive_huberTVGrad_of_opNorm_le_two {lam₂ δ : ℝ}
    (hlam₂ : 0 < lam₂) (hδ : 0 < δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) (hD : ‖D‖ ≤ 2) :
    IsCocoercive (1 / (4 * lam₂)) (huberTVGrad lam₂ δ D) :=
  isCocoercive_huberTVGrad hlam₂.le hδ (by positivity) D <| by
    have hD2 : ‖D‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg D) hD 2; nlinarith

end HuberTV

/-- `(1 / (4 * lam₂))`-cocoercivity of `huberTVGrad lam₂ δ (firstDiffOp n)`. -/
theorem isCocoercive_huberTVGrad_firstDiffOp {n : ℕ} {lam₂ δ : ℝ}
    (hlam₂ : 0 < lam₂) (hδ : 0 < δ) :
    IsCocoercive (1 / (4 * lam₂)) (huberTVGrad lam₂ δ (firstDiffOp n)) :=
  isCocoercive_huberTVGrad_of_opNorm_le_two hlam₂ hδ (firstDiffOp n) (norm_firstDiffOp_le n)

/-- Componentwise soft-thresholding operator on `EuclideanSpace ℝ (Fin n)`:
`(softThreshVec η x) i = max (x i - η) 0 - max (-x i - η) 0`. -/
noncomputable def softThreshVec {n : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) := EuclideanSpace.softThreshold η x

/-- Definitional unfolding of `softThreshVec`. -/
theorem softThreshVec_def {n : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    softThreshVec η x = WithLp.toLp 2 fun i ↦ max (x i - η) 0 - max (-x i - η) 0 := rfl

/-- Coordinate evaluation of `softThreshVec`. -/
@[simp, grind =]
theorem softThreshVec_apply {n : ℕ} (η : ℝ) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    softThreshVec η x i = max (x i - η) 0 - max (-x i - η) 0 := rfl

/-- Sign-magnitude representation `softThreshVec η x i = Real.sign (x i) * max (|x i| - η) 0` for
`0 ≤ η`. -/
theorem softThreshVec_apply_eq_sign_mul {n : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    softThreshVec η x i = Real.sign (x i) * max (|x i| - η) 0 := by
  rcases lt_trichotomy (x i) 0 with hneg | h0 | hpos
  · rw [Real.sign_of_neg hneg, neg_one_mul, abs_of_neg hneg]
    simp [softThreshVec_apply, max_eq_right (by linarith : x i - η ≤ 0)]
  · rw [h0, Real.sign_zero, zero_mul]
    simp [softThreshVec_apply, h0, max_eq_right (neg_nonpos.mpr hη)]
  · rw [Real.sign_of_pos hpos, one_mul, abs_of_pos hpos]
    simp [softThreshVec_apply, max_eq_right (by linarith : -x i - η ≤ 0)]

/-- Moreau residual identity `clipVec η x + softThreshVec η x = x` for `0 ≤ η`. -/
theorem clipVec_add_softThreshVec {n : ℕ} {η : ℝ} (hη : 0 ≤ η) (x : EuclideanSpace ℝ (Fin n)) :
    clipVec η x + softThreshVec η x = x := by
  ext i
  change min (max (x i) (-η)) η + Real.softThreshold η (x i) = x i
  linarith [Real.sub_softThreshold_eq_min_max hη (x i)]

/-- Closed-form soft-thresholding formula for `resolvent (∂(l1ScaledObj lam₁)) γ x` (`γ, lam₁ > 0`).
-/
theorem resolvent_subdifferential_l1ScaledObj {n : ℕ} {γ lam₁ : ℝ}
    (hγ : 0 < γ) (hlam₁ : 0 < lam₁) (x : EuclideanSpace ℝ (Fin n)) :
    MonotoneOperator.resolvent
        (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n)))
          (fun w ↦ (l1ScaledObj lam₁ w : EReal)))
        γ x = softThreshVec (γ * lam₁) x := by
  have hA := MonotoneOperator.isMaximalMonotone_subdifferential
    (isProperPotential_coe_l1ScaledObj (k := n) lam₁)
    (convex_epigraph_coe_l1ScaledObj hlam₁.le) (lowerSemicontinuous_coe_l1ScaledObj lam₁)
  symm; rw [hA.eq_resolvent_iff_mem hγ, mem_subdifferential_l1ScaledObj_iff hlam₁.le]
  intro i; have hη : 0 ≤ γ * lam₁ := mul_nonneg hγ.le hlam₁.le
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
    softThreshVec_apply]
  change (0 < Real.softThreshold (γ * lam₁) (x i) →
        γ⁻¹ * (x i - Real.softThreshold (γ * lam₁) (x i)) = lam₁) ∧
      (Real.softThreshold (γ * lam₁) (x i) < 0 →
        γ⁻¹ * (x i - Real.softThreshold (γ * lam₁) (x i)) = -lam₁) ∧
      (Real.softThreshold (γ * lam₁) (x i) = 0 →
        |γ⁻¹ * (x i - Real.softThreshold (γ * lam₁) (x i))| ≤ lam₁)
  refine ⟨fun hp ↦ ?_, fun hn ↦ ?_, fun h0 ↦ ?_⟩
  · rw [Real.softThreshold_of_ge hη ((Real.softThreshold_pos_iff hη).mp hp).le, sub_sub_cancel]
    field_simp [hγ.ne']
  · rw [Real.softThreshold_of_le_neg hη ((Real.softThreshold_neg_iff hη).mp hn).le,
      sub_add_cancel_left]; field_simp [hγ.ne']
  · rw [h0, sub_zero, abs_mul, abs_of_pos (inv_pos.mpr hγ)]
    exact (mul_le_mul_of_nonneg_left ((Real.softThreshold_eq_zero_iff hη).mp h0)
      (inv_pos.mpr hγ).le).trans_eq (by field_simp [hγ.ne'])

section ForwardBackward

variable {n m k : ℕ} (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (f : EuclideanSpace ℝ (Fin m))

/-- Forward–backward smooth objective `cpLeastSquaresObj H f x + huberTVObj lam₂ δ D x`. -/
noncomputable def fbSmoothObj (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := cpLeastSquaresObj H f x + huberTVObj lam₂ δ D x

/-- Definitional unfolding of `fbSmoothObj`. -/
theorem fbSmoothObj_def (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    fbSmoothObj H f lam₂ δ D = fun x ↦ cpLeastSquaresObj H f x + huberTVObj lam₂ δ D x := rfl

/-- Pointwise evaluation formula for `fbSmoothObj`. -/
@[simp, grind =]
theorem fbSmoothObj_apply (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    fbSmoothObj H f lam₂ δ D x = cpLeastSquaresObj H f x + huberTVObj lam₂ δ D x := rfl

/-- Forward–backward smooth gradient:
`x ↦ H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x))`. -/
noncomputable def fbSmoothGrad (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x))

/-- Definitional unfolding of `fbSmoothGrad`. -/
theorem fbSmoothGrad_def (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    fbSmoothGrad H f lam₂ δ D =
      fun x ↦ H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x)) := rfl

/-- Pointwise evaluation formula for `fbSmoothGrad`. -/
@[simp, grind =]
theorem fbSmoothGrad_apply (lam₂ δ : ℝ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    fbSmoothGrad H f lam₂ δ D x =
      H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x)) := rfl

/-- Fréchet gradient of `fbSmoothObj H f lam₂ δ D` (`δ > 0`). -/
theorem hasGradientAt_fbSmoothObj (lam₂ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    HasGradientAt (fbSmoothObj H f lam₂ δ D) (fbSmoothGrad H f lam₂ δ D x) x := by
  have hsum := (hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hasGradientAt_cpLeastSquaresObj H f x)).add
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hasGradientAt_huberTVObj lam₂ hδ D x))
  rw [← map_add] at hsum; exact hasGradientAt_iff_hasFDerivAt_innerSL.mpr hsum

/-- Global convexity of `fbSmoothObj H f lam₂ δ D` (`0 ≤ lam₂`, `0 ≤ δ`). -/
theorem convexOn_fbSmoothObj {lam₂ δ : ℝ} (hlam₂ : 0 ≤ lam₂) (hδ : 0 ≤ δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ConvexOn ℝ Set.univ (fbSmoothObj H f lam₂ δ D) :=
  (convexOn_cpLeastSquaresObj H f).add (convexOn_huberTVObj hlam₂ hδ D)

/-- Lipschitz bound `(‖H‖ ^ 2 + lam₂ * ‖D‖ ^ 2)` for `fbSmoothGrad`. -/
theorem norm_fbSmoothGrad_sub_le {lam₂ δ : ℝ} (hlam₂ : 0 ≤ lam₂) (hδ : 0 ≤ δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (x y : EuclideanSpace ℝ (Fin n)) :
    ‖fbSmoothGrad H f lam₂ δ D x - fbSmoothGrad H f lam₂ δ D y‖ ≤
      (‖H‖ ^ 2 + lam₂ * ‖D‖ ^ 2) * ‖x - y‖ := by
  rw [show fbSmoothGrad H f lam₂ δ D x - fbSmoothGrad H f lam₂ δ D y =
      (H.adjoint (H x - f) - H.adjoint (H y - f)) +
        (huberTVGrad lam₂ δ D x - huberTVGrad lam₂ δ D y) by
    simp only [fbSmoothGrad_apply, huberTVGrad_apply]; abel]
  calc ‖(H.adjoint (H x - f) - H.adjoint (H y - f)) +
        (huberTVGrad lam₂ δ D x - huberTVGrad lam₂ δ D y)‖
        ≤ ‖H.adjoint (H x - f) - H.adjoint (H y - f)‖ +
          ‖huberTVGrad lam₂ δ D x - huberTVGrad lam₂ δ D y‖ := norm_add_le _ _
    _ ≤ ‖H‖ ^ 2 * ‖x - y‖ + lam₂ * ‖D‖ ^ 2 * ‖x - y‖ :=
      add_le_add (norm_cpLeastSquaresGrad_sub_le H f x y) (norm_huberTVGrad_sub_le hlam₂ hδ D x y)
    _ = (‖H‖ ^ 2 + lam₂ * ‖D‖ ^ 2) * ‖x - y‖ := by ring

/-- **Section 4.2.3 forward–backward cocoercivity estimate**: for `0 < lam₂`, `0 < δ`, and
`‖D‖ ≤ 2`, `x ↦ H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x))` is
`(1 / (‖H‖ ^ 2 + 4 * lam₂))`-cocoercive. -/
theorem isCocoercive_fb_operator {lam₂ δ : ℝ} (hlam₂ : 0 < lam₂) (hδ : 0 < δ)
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k)) (hD : ‖D‖ ≤ 2) :
    IsCocoercive (1 / (‖H‖ ^ 2 + 4 * lam₂))
      (fun x ↦ H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x))) := by
  have hgrad : gradient (fbSmoothObj H f lam₂ δ D) =
      fun x ↦ H.adjoint (H x - f) + lam₂ • D.adjoint (huberVecGrad δ (D x)) :=
    funext fun x ↦ (hasGradientAt_fbSmoothObj H f lam₂ hδ D x).gradient
  rw [← hgrad]
  refine isCocoercive_gradient_of_convexOn_lipschitz (by positivity)
    (convexOn_fbSmoothObj H f hlam₂.le hδ.le D)
    (fun x ↦ by rw [hgrad]; exact hasGradientAt_fbSmoothObj H f lam₂ hδ D x)
    (fun x y ↦ by
      rw [hgrad]
      have hD2 : ‖D‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg D) hD 2
      have hle : ‖H‖ ^ 2 + lam₂ * ‖D‖ ^ 2 ≤ ‖H‖ ^ 2 + 4 * lam₂ := by nlinarith
      exact (norm_fbSmoothGrad_sub_le H f hlam₂.le hδ.le D x y).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg _)))

end ForwardBackward

/-- Forward–backward cocoercivity specialized to `D = firstDiffOp n`. -/
theorem isCocoercive_fb_operator_firstDiffOp {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m)) {lam₂ δ : ℝ} (hlam₂ : 0 < lam₂) (hδ : 0 < δ) :
    IsCocoercive (1 / (‖H‖ ^ 2 + 4 * lam₂))
      (fun x ↦ H.adjoint (H x - f) +
        lam₂ • (firstDiffOp n).adjoint (huberVecGrad δ (firstDiffOp n x))) :=
  isCocoercive_fb_operator H f hlam₂ hδ (firstDiffOp n) (norm_firstDiffOp_le n)

/-- Unconditional finite-dimensional minimizer attainment for the Huber–TV regularized
least-squares problem (`lam₁ > 0`, `lam₂ ≥ 0`, `δ ≥ 0`). -/
theorem exists_isMinOn_dyProblem {n m k : ℕ}
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
    (f : EuclideanSpace ℝ (Fin m)) {lam₁ lam₂ δ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 ≤ lam₂) (hδ : 0 ≤ δ) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam₁ z + huberTVObj lam₂ δ D z)
        Set.univ xStar := by
  let Φ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam₁ z + huberTVObj lam₂ δ D z
  let R : ℝ := Φ 0 / lam₁
  have hR_nonneg : 0 ≤ R := div_nonneg (add_nonneg (add_nonneg (cpLeastSquaresObj_nonneg H f 0)
    (l1ScaledObj_nonneg hlam₁.le 0)) (huberTVObj_nonneg hlam₂ hδ D 0)) hlam₁.le
  have hΦ_cont : Continuous Φ :=
    ((continuous_cpLeastSquaresObj H f).add (continuous_l1ScaledObj lam₁)).add
      (continuous_huberTVObj lam₂ hδ D)
  obtain ⟨xStar, _, hxStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_nonneg⟩ hΦ_cont.continuousOn
  refine ⟨xStar, fun y _ ↦ ?_⟩
  rcases le_or_gt (Φ y) (Φ 0) with hle | hlt
  · refine hxStar_min ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : lam₁ * ‖y‖ ≤ l1ScaledObj lam₁ y :=
      mul_le_mul_of_nonneg_left (norm_le_sum_abs y) hlam₁.le
    have h2 : l1ScaledObj lam₁ y ≤ Φ y := by
      dsimp only [Φ]; linarith [cpLeastSquaresObj_nonneg H f y, huberTVObj_nonneg hlam₂ hδ D y]
    exact (le_div_iff₀ hlam₁).mpr (by rw [mul_comm]; exact h1.trans (h2.trans hle))
  · exact (hxStar_min (Metric.mem_closedBall_self hR_nonneg)).trans hlt.le

section DYConvergence

variable {n m k : ℕ} (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m))
  (D : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin k))
  (f : EuclideanSpace ℝ (Fin m))

/-- **Section 4.2.2 (Inexact Davis–Yin for Huber–TV regularized least squares)**: weak convergence
of Algorithm 3 applied to
$\min_x \frac{1}{2}\|Hx - f\|_2^2 + \lambda_1 \|x\|_1 + \lambda_2 L_\delta(Dx)$ with
`β = 4 * lam₂` (assuming `‖D‖ ≤ 2`) and `γ ∈ (0, 2 / β)`. -/
theorem thm_hpe_dy_huber_tv {lam₁ lam₂ δ γ σ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hδ : 0 < δ) (hD : ‖D‖ ≤ 2)
    (hγ₀ : 0 < γ) (hγ₁ : γ < 2 / (4 * lam₂)) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {wTilde x1Tilde x2Tilde a1 : ℕ → EuclideanSpace ℝ (Fin n)}
    (ha1 : ∀ j : ℕ, a1 (j + 1) = H.adjoint (H (x1Tilde (j + 1)) - f))
    (hx2 : ∀ j : ℕ, x2Tilde (j + 1) = softThreshVec (γ * lam₁)
      (x1Tilde (j + 1) - γ • a1 (j + 1) - γ • huberTVGrad lam₂ δ D (x1Tilde (j + 1))))
    (herr : ∀ j : ℕ, let α := dyAlpha γ (4 * lam₂);
      ‖x1Tilde (j + 1) + γ • a1 (j + 1) - wTilde j‖ ≤ σ *
        ‖(1 + α)⁻¹ • (α • x1Tilde (j + 1) + x2Tilde (j + 1)) + γ • a1 (j + 1) - wTilde j‖)
    (hupd : ∀ j : ℕ, let α := dyAlpha γ (4 * lam₂);
      wTilde (j + 1) = wTilde j + (1 + α)⁻¹ • (x2Tilde (j + 1) - x1Tilde (j + 1))) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam₁ z + huberTVObj lam₂ δ D z)
        Set.univ xStar ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (x1Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) xStar)) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (x2Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) xStar)) := by
  let f₁ : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (cpLeastSquaresObj H f z : EReal)
  let f₂ : EuclideanSpace ℝ (Fin n) → EReal := fun z ↦ (l1ScaledObj lam₁ z : EReal)
  let g : EuclideanSpace ℝ (Fin n) → ℝ := huberTVObj lam₂ δ D
  have hgrad_g : gradient g = huberTVGrad lam₂ δ D := funext (gradient_huberTVObj lam₂ hδ D)
  have hD2 : ‖D‖ ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (norm_nonneg D) hD 2
  have hIter : InexactDavisYinIter
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f₁)
      (TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin n))) f₂)
      (gradient g) wTilde x1Tilde x2Tilde a1 (4 * lam₂) γ σ :=
    { beta_pos := by positivity, gamma_pos := hγ₀, gamma_lt := hγ₁
      sigma_nonneg := hσ₀, sigma_lt_one := hσ₁
      a1_mem := fun j ↦ by rw [subdifferential_coe_cpLeastSquaresObj, Set.mem_singleton_iff, ha1 j]
      x2_eq := fun j ↦ by rw [hx2 j, hgrad_g, resolvent_subdifferential_l1ScaledObj hγ₀ hlam₁]
      error_cond := herr, update := hupd }
  have hqual : ∃ x₀ : EuclideanSpace ℝ (Fin n), f₁ x₀ ≠ ⊤ ∧ f₂ x₀ ≠ ⊤ ∧
      ∃ M : ℝ, ∀ᶠ w in 𝓝 x₀, f₂ w ≤ M := by
    refine ⟨0, EReal.coe_ne_top _, EReal.coe_ne_top _,
      l1ScaledObj (k := n) lam₁ (0 : EuclideanSpace ℝ (Fin n)) + 1, ?_⟩
    filter_upwards [(continuous_l1ScaledObj lam₁).continuousAt.eventually
      (gt_mem_nhds (lt_add_one (l1ScaledObj (k := n) lam₁ 0)))] with w hw
    exact EReal.coe_le_coe_iff.mpr hw.le
  obtain ⟨x₀, hx₀⟩ := exists_isMinOn_dyProblem H D f hlam₁ hlam₂.le hδ.le
  have hmin_ne : ∃ x, IsMinOn (fun z ↦ f₁ z + f₂ z + (g z : EReal)) Set.univ x := ⟨x₀, fun z _ ↦ by
    simpa only [f₁, f₂, g, ← EReal.coe_add, EReal.coe_le_coe_iff] using hx₀ (mem_univ z)⟩
  obtain ⟨xStar, hxStar_min, hx1, hx2_lim⟩ := thm_inexact_davis_yin_convex_minimization
    (isProperPotential_coe_cpLeastSquaresObj H f) (convex_epigraph_coe_cpLeastSquaresObj H f)
    (lowerSemicontinuous_coe_cpLeastSquaresObj H f)
    (isProperPotential_coe_l1ScaledObj (k := n) lam₁)
    (convex_epigraph_coe_l1ScaledObj (k := n) hlam₁.le)
    (lowerSemicontinuous_coe_l1ScaledObj (k := n) lam₁) (convexOn_huberTVObj hlam₂.le hδ.le D)
    (by positivity) (fun x ↦ by rw [hgrad_g]; exact hasGradientAt_huberTVObj lam₂ hδ D x)
    (fun x y ↦ by
      rw [hgrad_g]
      exact (norm_huberTVGrad_sub_le hlam₂.le hδ.le D x y).trans
        (mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)))
    hqual hmin_ne hIter
  refine ⟨xStar, fun z _ ↦ ?_, hx1, hx2_lim⟩
  simpa only [f₁, f₂, g, ← EReal.coe_add, EReal.coe_le_coe_iff] using hxStar_min (mem_univ z)

/-- Specialized Section 4.2.2 convergence theorem with canonical stepsize `γ = 1 / (4 * lam₂)`.
-/
theorem thm_hpe_dy_huber_tv_unit {lam₁ lam₂ δ σ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hδ : 0 < δ) (hD : ‖D‖ ≤ 2) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {wTilde x1Tilde x2Tilde a1 : ℕ → EuclideanSpace ℝ (Fin n)}
    (ha1 : ∀ j : ℕ, a1 (j + 1) = H.adjoint (H (x1Tilde (j + 1)) - f))
    (hx2 : ∀ j : ℕ, x2Tilde (j + 1) = softThreshVec ((1 / (4 * lam₂)) * lam₁)
      (x1Tilde (j + 1) - (1 / (4 * lam₂)) • a1 (j + 1) -
        (1 / (4 * lam₂)) • huberTVGrad lam₂ δ D (x1Tilde (j + 1))))
    (herr : ∀ j : ℕ, let α := dyAlpha (1 / (4 * lam₂)) (4 * lam₂);
      ‖x1Tilde (j + 1) + (1 / (4 * lam₂)) • a1 (j + 1) - wTilde j‖ ≤ σ *
        ‖(1 + α)⁻¹ • (α • x1Tilde (j + 1) + x2Tilde (j + 1)) +
          (1 / (4 * lam₂)) • a1 (j + 1) - wTilde j‖)
    (hupd : ∀ j : ℕ, let α := dyAlpha (1 / (4 * lam₂)) (4 * lam₂);
      wTilde (j + 1) = wTilde j + (1 + α)⁻¹ • (x2Tilde (j + 1) - x1Tilde (j + 1))) :
    ∃ xStar : EuclideanSpace ℝ (Fin n),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam₁ z + huberTVObj lam₂ δ D z)
        Set.univ xStar ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (x1Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) xStar)) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (x2Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) xStar)) :=
  thm_hpe_dy_huber_tv H D f hlam₁ hlam₂ hδ hD (by positivity)
    (div_lt_div_of_pos_right one_lt_two (by positivity)) hσ₀ hσ₁ ha1 hx2 herr hupd

end DYConvergence

/-- Specialized Section 4.2.2 convergence theorem for `D = firstDiffOp n` and `γ = 1 / (4 * lam₂)`.
-/
theorem thm_hpe_dy_huber_tv_firstDiffOp {n m : ℕ}
    (H : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m))
    (f : EuclideanSpace ℝ (Fin m)) {lam₁ lam₂ δ σ : ℝ}
    (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hδ : 0 < δ) (hσ₀ : 0 ≤ σ) (hσ₁ : σ < 1)
    {wTilde x1Tilde x2Tilde a1 : ℕ → EuclideanSpace ℝ (Fin (n + 1))}
    (ha1 : ∀ j : ℕ, a1 (j + 1) = H.adjoint (H (x1Tilde (j + 1)) - f))
    (hx2 : ∀ j : ℕ, x2Tilde (j + 1) = softThreshVec ((1 / (4 * lam₂)) * lam₁)
      (x1Tilde (j + 1) - (1 / (4 * lam₂)) • a1 (j + 1) -
        (1 / (4 * lam₂)) • huberTVGrad lam₂ δ (firstDiffOp n) (x1Tilde (j + 1))))
    (herr : ∀ j : ℕ, let α := dyAlpha (1 / (4 * lam₂)) (4 * lam₂);
      ‖x1Tilde (j + 1) + (1 / (4 * lam₂)) • a1 (j + 1) - wTilde j‖ ≤ σ *
        ‖(1 + α)⁻¹ • (α • x1Tilde (j + 1) + x2Tilde (j + 1)) +
          (1 / (4 * lam₂)) • a1 (j + 1) - wTilde j‖)
    (hupd : ∀ j : ℕ, let α := dyAlpha (1 / (4 * lam₂)) (4 * lam₂);
      wTilde (j + 1) = wTilde j + (1 + α)⁻¹ • (x2Tilde (j + 1) - x1Tilde (j + 1))) :
    ∃ xStar : EuclideanSpace ℝ (Fin (n + 1)),
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam₁ z +
          huberTVObj lam₂ δ (firstDiffOp n) z) Set.univ xStar ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (x1Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin (n + 1))) xStar)) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin (n + 1))) (x2Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin (n + 1))) xStar)) :=
  thm_hpe_dy_huber_tv_unit H (firstDiffOp n) f hlam₁ hlam₂ hδ (norm_firstDiffOp_le n) hσ₀ hσ₁
    ha1 hx2 herr hupd

end DavisYinModel

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-degenerate intended-domain witness for `thm_hpe_cp_variational_firstDiffOp` on
`EuclideanSpace ℝ (Fin 2)` with `D = firstDiffOp 1`, `H = id`, `f = !₂[1, 1]`, and nonzero
global minimizer `xStar = !₂[1, 1]`. -/
theorem exists_nontrivial_hpe_cp_variational_witness :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2)) (lam κ σ : ℝ)
      (xTilde : ℕ → EuclideanSpace ℝ (Fin 2)) (yTilde : ℕ → EuclideanSpace ℝ (Fin 1))
      (xStar : EuclideanSpace ℝ (Fin 2)) (yStar : EuclideanSpace ℝ (Fin 1)),
      0 < lam ∧ 0 < κ ∧ 0 ≤ σ ∧ σ < 1 ∧ xStar ≠ 0 ∧
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam (firstDiffOp 1 z))
        Set.univ xStar ∧
      (∀ (z₁ : EuclideanSpace ℝ (Fin 2)) (z₂ : EuclideanSpace ℝ (Fin 1)),
        cpLagrangian (firstDiffOp 1) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar z₂ ≤
          cpLagrangian (firstDiffOp 1) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar yStar ∧
        cpLagrangian (firstDiffOp 1) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) xStar yStar ≤
          cpLagrangian (firstDiffOp 1) (fun z ↦ (cpLeastSquaresObj H f z : EReal))
            (fun z ↦ (l1ScaledObj lam z : EReal)) z₁ yStar) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
          (WithLp.toLp 2 (xTilde j, yTilde j)))
        atTop (𝓝 (toWeakSpace ℝ
          (WithLp 2 (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)))
          (WithLp.toLp 2 (xStar, yStar)))) := by
  let H := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let f : EuclideanSpace ℝ (Fin 2) := !₂[1, 1]
  have hf_ne : f ≠ 0 := fun h ↦ by
    simpa [f] using congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h
  have hDf : firstDiffOp 1 f = 0 := by ext i; fin_cases i; simp [f]
  let x : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ f
  let a : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
  obtain ⟨xStar, yStar, hmin, hsad, hweak_pair, hweak_x⟩ := thm_hpe_cp_variational_firstDiffOp H f
    (lam := 1) (κ := 1) (σ := 1 / 2) zero_lt_one zero_lt_one (by norm_num) (by norm_num)
    (x := x) (xTilde := x) (a := a) (y := y) (yTilde := y)
    (fun _ ↦ by simp [a, x, H, ContinuousLinearMap.adjoint_id])
    (fun _ ↦ by ext i; fin_cases i; simp [y, x, a, hDf, clipVec_apply])
    (fun _ ↦ by
      have h0 : (1 / (2 * (1 : ℝ))) • a 1 + x 1 -
          (x 0 - (1 / (2 * (1 : ℝ))) • (firstDiffOp 1).adjoint (y 0)) = 0 := by simp [a, x, y]
      rw [h0, norm_zero, sq, mul_zero, mul_zero]; exact mul_nonneg (sq_nonneg _) (sq_nonneg _))
    (fun _ ↦ by simp [x, y, a]) (fun _ ↦ rfl)
  have hxStar_eq : xStar = f := (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))).injective
    (tendsto_nhds_unique hweak_x tendsto_const_nhds)
  rw [hxStar_eq] at hmin hsad hweak_pair
  exact ⟨H, f, 1, 1, 1 / 2, x, y, f, yStar, zero_lt_one, zero_lt_one, by norm_num, by norm_num,
    hf_ne, hmin, hsad, hweak_pair⟩

/-- Non-degenerate intended-domain witness for `thm_hpe_dy_huber_tv_firstDiffOp` on
`EuclideanSpace ℝ (Fin 2)` with `D = firstDiffOp 1`, `H = id`, `f = !₂[2, 2]`, and nonzero
global minimizer `xStar = !₂[3 / 2, 3 / 2]`. -/
theorem exists_nontrivial_hpe_dy_huber_tv_witness :
    ∃ (H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (f : EuclideanSpace ℝ (Fin 2)) (lam₁ lam₂ δ σ : ℝ)
      (x1Tilde x2Tilde : ℕ → EuclideanSpace ℝ (Fin 2)) (xStar : EuclideanSpace ℝ (Fin 2)),
      0 < lam₁ ∧ 0 < lam₂ ∧ 0 < δ ∧ 0 ≤ σ ∧ σ < 1 ∧ xStar ≠ 0 ∧
      IsMinOn (fun z ↦ cpLeastSquaresObj H f z + l1ScaledObj lam₁ z +
          huberTVObj lam₂ δ (firstDiffOp 1) z) Set.univ xStar ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (x1Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) ∧
      Tendsto (fun j ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (x2Tilde j))
        atTop (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) xStar)) := by
  let H := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  let f : EuclideanSpace ℝ (Fin 2) := !₂[2, 2]
  let xStar : EuclideanSpace ℝ (Fin 2) := !₂[3 / 2, 3 / 2]
  have hxStar_ne : xStar ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) h; norm_num [xStar] at h0
  have hgrad_xStar : huberTVGrad 1 1 (firstDiffOp 1) xStar = 0 := by
    have hDxStar : firstDiffOp 1 xStar = 0 := by ext i; fin_cases i; simp [xStar]
    have hv0 : huberVecGrad 1 (0 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i; fin_cases i; simp [huberVecGrad_apply]
    rw [huberTVGrad_apply, hDxStar, hv0, map_zero, smul_zero]
  let wTilde : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[11 / 8, 11 / 8]
  let x1Tilde : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ xStar
  let a1 : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ !₂[-1 / 2, -1 / 2]
  obtain ⟨xLim, hmin, hx1, hx2⟩ := thm_hpe_dy_huber_tv_firstDiffOp H f (lam₁ := 1 / 2)
    (lam₂ := 1) (δ := 1) (σ := 1 / 2) (by norm_num) zero_lt_one zero_lt_one (by norm_num)
    (by norm_num) (wTilde := wTilde) (x1Tilde := x1Tilde) (x2Tilde := x1Tilde) (a1 := a1)
    (fun _ ↦ by ext i; fin_cases i <;>
      simp [a1, x1Tilde, xStar, f, H, ContinuousLinearMap.adjoint_id] <;> norm_num)
    (fun _ ↦ by
      dsimp only [x1Tilde, a1]; rw [hgrad_xStar]
      ext i; fin_cases i <;> simp [xStar, softThreshVec_apply] <;> norm_num)
    (fun _ ↦ by
      have h0 : x1Tilde 1 + (1 / (4 * (1 : ℝ))) • a1 1 - wTilde 0 = 0 := by
        ext i; fin_cases i <;> simp [x1Tilde, a1, wTilde, xStar] <;> norm_num
      rw [h0, norm_zero]; exact mul_nonneg (by norm_num) (norm_nonneg _))
    (fun _ ↦ by ext i; fin_cases i <;> simp [wTilde, x1Tilde])
  have hxLim_eq : xLim = xStar := (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2))).injective
    (tendsto_nhds_unique hx1 tendsto_const_nhds)
  rw [hxLim_eq] at hmin hx1 hx2
  exact ⟨H, f, 1 / 2, 1, 1, 1 / 2, x1Tilde, x1Tilde, xStar, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, by norm_num, hxStar_ne, hmin, hx1, hx2⟩

end Witnesses

end Papers.arxiv_2407_05893

end

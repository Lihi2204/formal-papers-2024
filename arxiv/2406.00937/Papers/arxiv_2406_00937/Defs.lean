module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quoc Tran-Dinh, "Stochastic
   Variance-Reduced Forward-Reflected-Backward Splitting Methods for Nonmonotone Generalized
   Equations", arXiv:2406.00937, https://arxiv.org/abs/2406.00937. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.Cohypomonotone
public import PaperLib.Probability.StochasticApproximation.VarianceReduction
public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Core Definitions, Assumptions, and Equivalences for VFR and VFRBS

This module defines the finite-sum generalized equation and nonlinear equation models, the basic
assumptions (Assumptions 1.1–1.4), special-case equivalences (VIP, fixed-point reformulation,
forward-backward residual certification, and the implementable resolvent form of VFRBS), the
forward-reflected quantity `S_γ^k`, the class of stochastic unbiased variance-reduced estimators
(Definition 2.1), the VFR and VFRBS update schemes, and all convergence-theorem constants from
Quoc Tran-Dinh (ICML 2025, `arXiv:2406.00937`).

All declarations live in `namespace Papers.arxiv_2406_00937` and build on canonical
`Mathlib` and `PaperLib` carriers (`MonotoneOperator.IsMaximalMonotone`,
`MonotoneOperator.IsWeakMintyAt`, `MonotoneOperator.resolvent`, `MonotoneOperator.fbResidual`,
`ProbabilityTheory.miniBatchAvg`, `MeasureTheory.Filtration`, `MeasureTheory.condExp`).
-/

public section

namespace Papers.arxiv_2406_00937

open Finset MeasureTheory MonotoneOperator ProbabilityTheory Set
open scoped InnerProductSpace MeasureTheory ProbabilityTheory

/-! ### Section 1.1–1.2: Finite-Sum Operators and Basic Assumptions -/

section FiniteSumAndAssumptions

variable {H : Type*}

/-- The finite-sum single-valued operator $G(x) = \frac{1}{n}\sum_{i=1}^n G_i(x)$
(`eq:finite_sum_form`). -/
noncomputable def finiteSumOp [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (x : H) : H :=
  (n : ℝ)⁻¹ • ∑ i : Fin n, G i x

/-- Definitional expansion of `finiteSumOp`. -/
theorem finiteSumOp_def [AddCommMonoid H] [Module ℝ H] {n : ℕ} (G : Fin n → H → H) :
    finiteSumOp G = fun x ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, G i x := by rfl

/-- Pointwise evaluation of `finiteSumOp`. -/
@[simp]
theorem finiteSumOp_apply [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (x : H) :
    finiteSumOp G x = (n : ℝ)⁻¹ • ∑ i : Fin n, G i x := by rfl

/-- `finiteSumOp` agrees with `ProbabilityTheory.miniBatchAvg` over `Finset.univ`. -/
theorem finiteSumOp_eq_miniBatchAvg [AddCommMonoid H] [Module ℝ H] {n : ℕ}
    (G : Fin n → H → H) (x : H) :
    finiteSumOp G x = miniBatchAvg (fun i : Fin n ↦ G i x) Finset.univ := by
  simp [finiteSumOp_apply, miniBatchAvg_def]

/-- Assumption 1.3 (`as:A1`, `eq:L_smooth`): $L$-averaged Lipschitz continuity of the finite-sum
operator family `G : Fin n → H → H`, namely
$\frac{1}{n}\sum_{i=1}^n \|G_i x - G_i y\|^2 \le L^2 \|x - y\|^2$ for all $x, y \in H$. -/
def IsAveragedLipschitz [SeminormedAddCommGroup H] {n : ℕ}
    (G : Fin n → H → H) (L : ℝ) : Prop :=
  0 ≤ L ∧ ∀ x y : H, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2

/-- Definitional expansion of `IsAveragedLipschitz`. -/
theorem isAveragedLipschitz_def [SeminormedAddCommGroup H] {n : ℕ}
    (G : Fin n → H → H) (L : ℝ) :
    IsAveragedLipschitz G L ↔
      0 ≤ L ∧ ∀ x y : H, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Characterization of `IsAveragedLipschitz`. -/
@[simp]
theorem isAveragedLipschitz_iff [SeminormedAddCommGroup H] {n : ℕ}
    {G : Fin n → H → H} {L : ℝ} :
    IsAveragedLipschitz G L ↔
      0 ≤ L ∧ ∀ x y : H, (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 := by
  rfl

/-- Equation `eq:L_smooth2` (`supp_docs.tex:467`): $L$-averaged Lipschitz continuity implies
$\|G x - G y\|^2 \le \frac{1}{n}\sum_{i=1}^n \|G_i x - G_i y\|^2$. -/
theorem norm_finiteSumOp_sub_sq_le_avg [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {n : ℕ} (hn : 0 < n) (G : Fin n → H → H) (x y : H) :
    ‖finiteSumOp G x - finiteSumOp G y‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 := by
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsub : finiteSumOp G x - finiteSumOp G y =
      miniBatchAvg (fun i : Fin n ↦ G i x - G i y) Finset.univ := by
    simp only [finiteSumOp_eq_miniBatchAvg, miniBatchAvg_sub]
  rw [hsub]
  have hvar := ProbabilityTheory.sum_norm_sub_miniBatchAvg_sq_eq
    (Finset.univ : Finset (Fin n)) (fun i ↦ G i x - G i y)
  have hnonneg : 0 ≤ ∑ i : Fin n,
      ‖(G i x - G i y) - miniBatchAvg (fun j ↦ G j x - G j y) Finset.univ‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [hvar, Finset.card_univ, Fintype.card_fin] at hnonneg
  have hle : (n : ℝ) * ‖miniBatchAvg (fun i : Fin n ↦ G i x - G i y) Finset.univ‖ ^ 2 ≤
      ∑ i : Fin n, ‖G i x - G i y‖ ^ 2 := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hnR.le)
  rwa [← mul_assoc, inv_mul_cancel₀ hnR.ne', one_mul] at hdiv

/-- Equation `eq:L_smooth2`: $L$-averaged Lipschitz continuity implies squared $L$-Lipschitz
continuity of `finiteSumOp G`. -/
theorem IsAveragedLipschitz.norm_finiteSumOp_sub_sq_le [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) (x y : H) :
    ‖finiteSumOp G x - finiteSumOp G y‖ ^ 2 ≤ L ^ 2 * ‖x - y‖ ^ 2 :=
  (norm_finiteSumOp_sub_sq_le_avg hn G x y).trans (hG.2 x y)

/-- $L$-averaged Lipschitz continuity implies $L$-Lipschitz continuity of `finiteSumOp G`. -/
theorem IsAveragedLipschitz.norm_finiteSumOp_sub_le [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {n : ℕ} (hn : 0 < n) {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) (x y : H) :
    ‖finiteSumOp G x - finiteSumOp G y‖ ≤ L * ‖x - y‖ := by
  have hsq : ‖finiteSumOp G x - finiteSumOp G y‖ ^ 2 ≤ (L * ‖x - y‖) ^ 2 := by
    rw [mul_pow]
    exact hG.norm_finiteSumOp_sub_sq_le hn x y
  have hrhs : 0 ≤ L * ‖x - y‖ := mul_nonneg hG.1 (norm_nonneg _)
  nlinarith [norm_nonneg (finiteSumOp G x - finiteSumOp G y)]

/-- Section 1.2(b) (`eq:VIP`): for `T = VariationalAnalysis.convexNormalCone X`, the generalized
equation $0 \in G x^\star + N_X(x^\star)$ is equivalent to the variational inequality
$x^\star \in X$ and $\forall x \in X, \langle G x^\star, x - x^\star \rangle \ge 0$. -/
theorem mem_zeroSet_convexNormalCone_iff_vip [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (G : H → H) (X : Set H) (xStar : H) :
    xStar ∈ zeroSet (opAdd (ofFun G) (VariationalAnalysis.convexNormalCone X)) ↔
      xStar ∈ X ∧ ∀ x ∈ X, 0 ≤ ⟪G xStar, x - xStar⟫_ℝ := by
  rw [mem_zeroSet_iff, mem_opAdd_iff]
  constructor
  · rintro ⟨_, hG, v, hv, hsum⟩
    rw [mem_ofFun_iff] at hG
    subst hG
    have hv_eq : v = -G xStar := eq_neg_of_add_eq_zero_right hsum
    rw [hv_eq, VariationalAnalysis.mem_convexNormalCone_iff] at hv
    refine ⟨hv.1, fun x hx ↦ ?_⟩
    have hle := hv.2 x hx
    rw [inner_neg_left] at hle
    linarith
  · rintro ⟨hxStar, hvip⟩
    refine ⟨G xStar, rfl, -G xStar, ?_, add_neg_cancel _⟩
    rw [VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨hxStar, fun x hx ↦ ?_⟩
    rw [inner_neg_left]
    linarith [hvip x hx]

/-- Section 1.2(d) (`eq:FP_prob`): for $\lambda \ne 0$, solving $G x^\star = 0$ is equivalent to
finding a fixed point of $F = \mathrm{Id} - \lambda G$. -/
theorem mem_zeroSet_ofFun_iff_fixedPoint [AddCommGroup H] [Module ℝ H]
    (G : H → H) {lam : ℝ} (hlam : lam ≠ 0) (xStar : H) :
    xStar ∈ zeroSet (ofFun G) ↔ xStar = xStar - lam • G xStar := by
  rw [mem_zeroSet_iff, mem_ofFun_iff]
  constructor
  · intro h
    rw [← h, smul_zero, sub_zero]
  · intro h
    have h0 : lam • G xStar = 0 := by
      have h1 : xStar - (xStar - lam • G xStar) = 0 := by rw [← h, sub_self]
      simpa only [sub_sub_cancel] using h1
    exact ((smul_eq_zero.mp h0).resolve_left hlam).symm

/-- Section 4.1(c) (`main_paper.tex:656`): for maximally monotone `T` and $\eta > 0$, the
forward-backward splitting residual $\mathcal{G}_\eta(x)$ vanishes iff $0 \in G x + T x$. -/
theorem fbResidual_eq_zero_iff_mem_zeroSet_of_isMaximalMonotone
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H → Set H} (hT : IsMaximalMonotone T) (G : H → H) {η : ℝ} (hη : 0 < η) (x : H) :
    fbResidual G (resolvent T η) η x = 0 ↔ x ∈ zeroSet (opAdd (ofFun G) T) :=
  fbResidual_eq_zero_iff_mem_zeroSet hη.ne' (hT.hasSingleValuedResolvent hη) x

/-- Section 4.1(c) (`main_paper.tex:658`): for maximally monotone `T`, $\eta > 0$, and any
$v \in T x$, $\|\mathcal{G}_\eta(x)\| \le \|G x + v\|$. -/
theorem norm_fbResidual_le_norm_add_of_isMaximalMonotone
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H → Set H} (hT : IsMaximalMonotone T) (G : H → H) {η : ℝ} (hη : 0 < η)
    {x v : H} (hv : v ∈ T x) :
    ‖fbResidual G (resolvent T η) η x‖ ≤ ‖G x + v‖ := by
  have hJ := hT.hasSingleValuedResolvent hη
  have hfirm := hT.isFirmlyNonexpansive_resolvent hη
  have hJ_lip : LipschitzWith 1 (resolvent T η) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    have hsq := hfirm a b
    have hle : ‖resolvent T η a - resolvent T η b‖ ^ 2 ≤ ‖a - b‖ ^ 2 := by
      linarith [sq_nonneg ‖a - resolvent T η a - (b - resolvent T η b)‖]
    nlinarith [norm_nonneg (resolvent T η a - resolvent T η b), norm_nonneg (a - b)]
  have hw : G x + v ∈ opAdd (ofFun G) T x := mem_opAdd_iff.mpr ⟨G x, rfl, v, hv, rfl⟩
  exact norm_fbResidual_le_norm_of_mem hη hJ hJ_lip hw

/-- Section 4.1(b) (`eq:VROG4NI_impl`): equivalence between the implicit VFRBS update
$x^{k+1} = x^k - \eta \widetilde{S}_\gamma^k - \eta(\gamma v^{k+1} - (2\gamma - 1) v^k)$
with $v^k \in T x^k, v^{k+1} \in T x^{k+1}$ and the implementable resolvent form
$y^{k+1} = x^k - \eta \widetilde{S}_\gamma^k + \gamma^{-1}(2\gamma - 1)(y^k - x^k)$,
$x^{k+1} = J_{\gamma \eta T}(y^{k+1})$ when $T$ is maximally monotone, $\gamma > 0$, $\eta > 0$.
-/
theorem vfrbs_impl_equiv_implicit
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H → Set H} (hT : IsMaximalMonotone T) {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (xk yk sk xnext : H) (hxk : xk = resolvent T (γ * η) yk) :
    xnext = resolvent T (γ * η) (xk - η • sk + ((2 * γ - 1) / γ) • (yk - xk)) ↔
      ∃ vk ∈ T xk, ∃ vnext ∈ T xnext,
        yk = xk + (γ * η) • vk ∧
        xnext = xk - η • sk - η • (γ • vnext - (2 * γ - 1) • vk) := by
  have hγη : 0 < γ * η := mul_pos hγ hη
  set vk0 : H := (γ * η)⁻¹ • (yk - xk) with hvk0_def
  have hvk_mem : vk0 ∈ T xk := by
    rw [hvk0_def, hxk]
    exact hT.sub_resolvent_mem hγη yk
  have hyk_eq : yk = xk + (γ * η) • vk0 := by
    rw [hvk0_def, smul_inv_smul₀ hγη.ne']
    abel
  have hcoeff : ((2 * γ - 1) / γ) • (yk - xk) = (η * (2 * γ - 1)) • vk0 := by
    rw [hvk0_def, smul_smul]
    congr 1
    field_simp [hγ.ne', hη.ne']
  rw [hT.eq_resolvent_iff hγη]
  constructor
  · rintro ⟨vnext, hvnext, hres⟩
    refine ⟨vk0, hvk_mem, vnext, hvnext, hyk_eq, ?_⟩
    rw [hcoeff] at hres
    have h1 : xnext = xk - η • sk + (η * (2 * γ - 1)) • vk0 - (γ * η) • vnext :=
      eq_sub_of_add_eq hres
    rw [h1]
    module
  · rintro ⟨vk, _, vnext, hvnext, hyk', hxnext⟩
    have hvk_eq : vk = vk0 := by
      have hsub : yk - xk = (γ * η) • vk := by rw [hyk']; abel
      rw [hvk0_def, hsub, inv_smul_smul₀ hγη.ne']
    refine ⟨vnext, hvnext, ?_⟩
    rw [hxnext, hcoeff, ← hvk_eq]
    module

end FiniteSumAndAssumptions

/-! ### Section 2: Forward-Reflected Quantity and Unbiased VR Estimators -/

section FRQAndEstimators

variable {Ω H : Type*}

/-- One-step shifted iterate `x^{k-1}` under the paper's convention `x^{-2} = x^{-1} = x^0`. -/
def seqPrev (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) : H :=
  x (k - 1) ω

/-- Definitional expansion of `seqPrev`. -/
theorem seqPrev_def (x : ℕ → Ω → H) : seqPrev x = fun k ω ↦ x (k - 1) ω := by rfl

/-- `seqPrev` at `k = 0` equals `x 0` (encoding `x^{-1} = x^0`). -/
@[simp]
theorem seqPrev_zero (x : ℕ → Ω → H) (ω : Ω) : seqPrev x 0 ω = x 0 ω := by rfl

/-- `seqPrev` at `k + 1` equals `x k`. -/
@[simp]
theorem seqPrev_succ (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) : seqPrev x (k + 1) ω = x k ω := by rfl

/-- Previous term of a scalar sequence `a : ℕ → ℝ` with convention `a_{-1} = 0` (used for
`Δ_{k-1}` with `Δ_{-1} = 0` and `U_{k-1}` with `U_{-1} = 0`). -/
def realSeqPrev (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => a k

/-- `realSeqPrev` at `0` is `0`. -/
@[simp]
theorem realSeqPrev_zero (a : ℕ → ℝ) : realSeqPrev a 0 = 0 := by rfl

/-- `realSeqPrev` at `k + 1` is `a k`. -/
@[simp]
theorem realSeqPrev_succ (a : ℕ → ℝ) (k : ℕ) : realSeqPrev a (k + 1) = a k := by rfl

/-- The forward-reflected quantity $S_\gamma^k := G x^k - \gamma G x^{k-1}$ (`eq:Sk_op`),
using the convention $x^{-1} = x^0$. -/
noncomputable def frq [AddCommGroup H] [Module ℝ H] (G : H → H) (γ : ℝ)
    (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) : H :=
  G (x k ω) - γ • G (seqPrev x k ω)

/-- Definitional expansion of `frq`. -/
theorem frq_def [AddCommGroup H] [Module ℝ H] (G : H → H) (γ : ℝ) (x : ℕ → Ω → H) :
    frq G γ x = fun k ω ↦ G (x k ω) - γ • G (seqPrev x k ω) := by rfl

/-- Pointwise evaluation of `frq`. -/
@[simp]
theorem frq_apply [AddCommGroup H] [Module ℝ H] (G : H → H) (γ : ℝ)
    (x : ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    frq G γ x k ω = G (x k ω) - γ • G (seqPrev x k ω) := by rfl

/-- At `k = 0`, $S_\gamma^0 = (1 - \gamma) G x^0$. -/
theorem frq_zero [AddCommGroup H] [Module ℝ H] (G : H → H) (γ : ℝ)
    (x : ℕ → Ω → H) (ω : Ω) :
    frq G γ x 0 ω = (1 - γ) • G (x 0 ω) := by
  rw [frq_apply, seqPrev_zero, sub_smul, one_smul]

/-- The average squared component increment
$U_k := \frac{1}{n} \sum_{i=1}^n \mathbb{E}[\|G_i x^k - G_i x^{k-1}\|^2]$
from Definition 2.1 (`de:ub_SG_estimator`). -/
noncomputable def avgSqIncrement {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H) (μ : Measure Ω) (k : ℕ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ

/-- Definitional expansion of `avgSqIncrement`. -/
theorem avgSqIncrement_def {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H) (μ : Measure Ω) :
    avgSqIncrement G x μ =
      fun k ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := by
  rfl

/-- Pointwise evaluation of `avgSqIncrement`. -/
@[simp]
theorem avgSqIncrement_apply {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H) (μ : Measure Ω) (k : ℕ) :
    avgSqIncrement G x μ k =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := by
  rfl

/-- At `k = 0`, `avgSqIncrement G x μ 0 = 0` since `x^{-1} = x^0`. -/
theorem avgSqIncrement_zero {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H) (μ : Measure Ω) :
    avgSqIncrement G x μ 0 = 0 := by
  simp [avgSqIncrement_apply]

/-- Nonnegativity of `avgSqIncrement`. -/
theorem avgSqIncrement_nonneg {mΩ : MeasurableSpace Ω} [SeminormedAddCommGroup H]
    {n : ℕ} (G : Fin n → H → H) (x : ℕ → Ω → H) (μ : Measure Ω) (k : ℕ) :
    0 ≤ avgSqIncrement G x μ k := by
  rw [avgSqIncrement_apply]
  refine mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ ?_)
  exact integral_nonneg fun _ ↦ sq_nonneg _

/-- Under $L$-averaged Lipschitz continuity (Assumption 1.3), `avgSqIncrement` is bounded by
$L^2 \mathbb{E}[\|x^k - x^{k-1}\|^2]$. -/
theorem IsAveragedLipschitz.avgSqIncrement_le {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] {n : ℕ} {G : Fin n → H → H} {L : ℝ}
    (hG : IsAveragedLipschitz G L) {x : ℕ → Ω → H} {μ : Measure Ω} {k : ℕ}
    (hint_G : ∀ i : Fin n, Integrable (fun ω ↦ ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2) μ)
    (hint_x : Integrable (fun ω ↦ ‖x k ω - seqPrev x k ω‖ ^ 2) μ) :
    avgSqIncrement G x μ k ≤ L ^ 2 * ∫ ω, ‖x k ω - seqPrev x k ω‖ ^ 2 ∂μ := by
  have hsum : ∀ s : Finset (Fin n),
      Integrable (fun ω ↦ ∑ i ∈ s, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2) μ ∧
      ∫ ω, (∑ i ∈ s, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2) ∂μ =
        ∑ i ∈ s, ∫ ω, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 ∂μ := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp, by simp⟩
    | @insert a s ha ih =>
      have h1 : ∀ ω, ∑ i ∈ insert a s, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 =
          ‖G a (x k ω) - G a (seqPrev x k ω)‖ ^ 2 +
            ∑ i ∈ s, ‖G i (x k ω) - G i (seqPrev x k ω)‖ ^ 2 :=
        fun ω ↦ Finset.sum_insert ha
      simp_rw [h1]
      refine ⟨(hint_G a).add ih.1, ?_⟩
      rw [integral_add (hint_G a) ih.1, ih.2, Finset.sum_insert ha]
  rw [avgSqIncrement_apply, ← (hsum Finset.univ).2, ← integral_const_mul, ← integral_const_mul]
  exact integral_mono ((hsum Finset.univ).1.const_mul _)
    (hint_x.const_mul _) fun ω ↦ hG.2 (x k ω) (seqPrev x k ω)

/-- Definition 2.1 (`de:ub_SG_estimator`, `eq:ub_SG_estimator`): a stochastic estimator
`Stilde : ℕ → Ω → H` is a *stochastic unbiased variance-reduced estimator* of `S_γ^k` relative to
filtration `ℱ` and probability measure `μ`, with parameters `ρ ∈ (0, 1]`, `C ≥ 0`, `Chat ≥ 0`,
and nonnegative sequence `Δ : ℕ → ℝ` (convention `Δ_{-1} = 0`). -/
structure IsUnbiasedVREstimator {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {n : ℕ} (G : Fin n → H → H) (γ : ℝ)
    (ℱ : Filtration ℕ mΩ) (μ : Measure Ω)
    (x Stilde : ℕ → Ω → H) (ρ C Chat : ℝ) (Δ : ℕ → ℝ) : Prop where
  /-- Contraction rate $\rho \in (0, 1]$. -/
  hρ_pos : 0 < ρ
  /-- Contraction rate $\rho \le 1$. -/
  hρ_le : ρ ≤ 1
  /-- Current-step variance coefficient $C \ge 0$. -/
  hC_nonneg : 0 ≤ C
  /-- Previous-step variance coefficient $\hat{C} \ge 0$. -/
  hChat_nonneg : 0 ≤ Chat
  /-- Nonnegativity of the variance-control sequence $\Delta_k \ge 0$. -/
  hΔ_nonneg : ∀ k, 0 ≤ Δ k
  /-- Square-integrability of the estimator error $\widetilde{S}_\gamma^k - S_\gamma^k$. -/
  hErr_L2 : ∀ k, MemLp (fun ω ↦ Stilde k ω - frq (finiteSumOp G) γ x k ω) 2 μ
  /-- Unbiasedness: $\mathbb{E}_k[\widetilde{S}_\gamma^k - S_\gamma^k] = 0$ a.s. -/
  hunbiased : ∀ k, μ[fun ω ↦ Stilde k ω - frq (finiteSumOp G) γ x k ω | ℱ k] =ᵐ[μ] 0
  /-- Bounded variance: $\mathbb{E}[\|\widetilde{S}_\gamma^k - S_\gamma^k\|^2] \le \Delta_k$. -/
  hvar : ∀ k, ∫ ω, ‖Stilde k ω - frq (finiteSumOp G) γ x k ω‖ ^ 2 ∂μ ≤ Δ k
  /-- Variance-reduction recurrence:
  $\Delta_k \le (1 - \rho) \Delta_{k-1} + C U_k + \hat{C} U_{k-1}$. -/
  hrec : ∀ k, Δ k ≤ (1 - ρ) * realSeqPrev Δ k +
    C * avgSqIncrement G x μ k + Chat * realSeqPrev (avgSqIncrement G x μ) k

/-- At `k = 0`, any `IsUnbiasedVREstimator` has `Δ 0 = 0` (since `Δ_{-1} = 0`, `U_0 = 0`,
`U_{-1} = 0`, and `Δ_0 ≥ 0`). -/
theorem IsUnbiasedVREstimator.delta_zero_eq {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {n : ℕ} {G : Fin n → H → H} {γ : ℝ} {ℱ : Filtration ℕ mΩ} {μ : Measure Ω}
    {x Stilde : ℕ → Ω → H} {ρ C Chat : ℝ} {Δ : ℕ → ℝ}
    (h : IsUnbiasedVREstimator G γ ℱ μ x Stilde ρ C Chat Δ) :
    Δ 0 = 0 := by
  have hle := h.hrec 0
  simp only [realSeqPrev_zero, avgSqIncrement_zero, mul_zero, add_zero] at hle
  linarith [h.hΔ_nonneg 0]

end FRQAndEstimators

/-! ### Sections 3 & 4: VFR / VFRBS Trajectories and Convergence Constants -/

section AlgorithmsAndConstants

variable {Ω H : Type*}

/-- Algorithm `(VFR)` (`eq:VROG4NE`, `main_paper.tex:461`):
$x^{k+1} = x^k - \eta \widetilde{S}_\gamma^k$ for all $k \ge 0$, with $\widetilde{S}_\gamma^0 =
(1 - \gamma) G x^0$. -/
def IsVFRTrajectory [AddCommGroup H] [Module ℝ H]
    (G : H → H) (γ η : ℝ) (x Stilde : ℕ → Ω → H) : Prop :=
  (∀ ω, Stilde 0 ω = (1 - γ) • G (x 0 ω)) ∧
    ∀ k ω, x (k + 1) ω = x k ω - η • Stilde k ω

/-- Definitional expansion of `IsVFRTrajectory`. -/
theorem isVFRTrajectory_def [AddCommGroup H] [Module ℝ H]
    (G : H → H) (γ η : ℝ) (x Stilde : ℕ → Ω → H) :
    IsVFRTrajectory G γ η x Stilde ↔
      (∀ ω, Stilde 0 ω = (1 - γ) • G (x 0 ω)) ∧
      ∀ k ω, x (k + 1) ω = x k ω - η • Stilde k ω := by rfl

/-- Characterization of `IsVFRTrajectory`. -/
@[simp]
theorem isVFRTrajectory_iff [AddCommGroup H] [Module ℝ H]
    {G : H → H} {γ η : ℝ} {x Stilde : ℕ → Ω → H} :
    IsVFRTrajectory G γ η x Stilde ↔
      (∀ ω, Stilde 0 ω = (1 - γ) • G (x 0 ω)) ∧
      ∀ k ω, x (k + 1) ω = x k ω - η • Stilde k ω := by rfl

/-- Algorithm `(VFRBS)` (`eq:VROG4NI`, `main_paper.tex:603`):
$x^{k+1} = x^k - \eta \widetilde{S}_\gamma^k - \eta(\gamma v^{k+1} - (2\gamma - 1) v^k)$
with $v^k \in T x^k$ for all $k \ge 0$, and $\widetilde{S}_\gamma^0 = (1 - \gamma) G x^0$. -/
def IsVFRBSTrajectory [AddCommGroup H] [Module ℝ H]
    (G : H → H) (T : H → Set H) (γ η : ℝ) (x v Stilde : ℕ → Ω → H) : Prop :=
  (∀ ω, Stilde 0 ω = (1 - γ) • G (x 0 ω)) ∧
    (∀ k ω, v k ω ∈ T (x k ω)) ∧
    ∀ k ω, x (k + 1) ω = x k ω - η • Stilde k ω - η • (γ • v (k + 1) ω - (2 * γ - 1) • v k ω)

/-- Definitional expansion of `IsVFRBSTrajectory`. -/
theorem isVFRBSTrajectory_def [AddCommGroup H] [Module ℝ H]
    (G : H → H) (T : H → Set H) (γ η : ℝ) (x v Stilde : ℕ → Ω → H) :
    IsVFRBSTrajectory G T γ η x v Stilde ↔
      (∀ ω, Stilde 0 ω = (1 - γ) • G (x 0 ω)) ∧
      (∀ k ω, v k ω ∈ T (x k ω)) ∧
      ∀ k ω, x (k + 1) ω = x k ω - η • Stilde k ω -
        η • (γ • v (k + 1) ω - (2 * γ - 1) • v k ω) := by rfl

/-- Characterization of `IsVFRBSTrajectory`. -/
@[simp]
theorem isVFRBSTrajectory_iff [AddCommGroup H] [Module ℝ H]
    {G : H → H} {T : H → Set H} {γ η : ℝ} {x v Stilde : ℕ → Ω → H} :
    IsVFRBSTrajectory G T γ η x v Stilde ↔
      (∀ ω, Stilde 0 ω = (1 - γ) • G (x 0 ω)) ∧
      (∀ k ω, v k ω ∈ T (x k ω)) ∧
      ∀ k ω, x (k + 1) ω = x k ω - η • Stilde k ω -
        η • (γ • v (k + 1) ω - (2 * γ - 1) • v k ω) := by rfl

/-- Constant $M$ in `eq:VROG4NE_constants` (`main_paper.tex:482`) for Theorem 3.1:
$M := \frac{\gamma(1 + 5\gamma)}{3(2\gamma - 1)} + \frac{1 + 6\gamma}{3(2\gamma - 1)}
\frac{C + \hat{C}}{\rho}$. -/
noncomputable def vfrM (γ ρ C Chat : ℝ) : ℝ :=
  γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) +
    (1 + 6 * γ) / (3 * (2 * γ - 1)) * ((C + Chat) / ρ)

/-- Definitional expansion of `vfrM`. -/
theorem vfrM_def (γ ρ C Chat : ℝ) :
    vfrM γ ρ C Chat = γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) +
      (1 + 6 * γ) / (3 * (2 * γ - 1)) * ((C + Chat) / ρ) := by rfl

/-- Constant $\delta := \frac{2\gamma - 1}{8 \sqrt{M}}$ in `eq:VROG4NE_constants`. -/
noncomputable def vfrDelta (γ ρ C Chat : ℝ) : ℝ :=
  (2 * γ - 1) / (8 * Real.sqrt (vfrM γ ρ C Chat))

/-- Definitional expansion of `vfrDelta`. -/
theorem vfrDelta_def (γ ρ C Chat : ℝ) :
    vfrDelta γ ρ C Chat = (2 * γ - 1) / (8 * Real.sqrt (vfrM γ ρ C Chat)) := by rfl

/-- Constant $\Theta_1 := \frac{2(1 + L^2 \eta^2)}{\gamma(1 - \gamma)\eta^2}$ in Theorem 3.1. -/
noncomputable def vfrTheta1 (γ L η : ℝ) : ℝ :=
  2 * (1 + L ^ 2 * η ^ 2) / (γ * (1 - γ) * η ^ 2)

/-- Definitional expansion of `vfrTheta1`. -/
theorem vfrTheta1_def (γ L η : ℝ) :
    vfrTheta1 γ L η = 2 * (1 + L ^ 2 * η ^ 2) / (γ * (1 - γ) * η ^ 2) := by rfl

/-- Constant $\Theta_2 := \frac{8(1 + L^2 \eta^2)}{3(2\gamma - 1)(1 - M L^2 \eta^2)}$
in Theorem 3.1. -/
noncomputable def vfrTheta2 (γ M L η : ℝ) : ℝ :=
  8 * (1 + L ^ 2 * η ^ 2) / (3 * (2 * γ - 1) * (1 - M * L ^ 2 * η ^ 2))

/-- Definitional expansion of `vfrTheta2`. -/
theorem vfrTheta2_def (γ M L η : ℝ) :
    vfrTheta2 γ M L η = 8 * (1 + L ^ 2 * η ^ 2) / (3 * (2 * γ - 1) * (1 - M * L ^ 2 * η ^ 2)) := by
  rfl

/-- Constant $M := 4\gamma^2 + \frac{4\gamma}{1 - \gamma}\frac{C + \hat{C}}{\rho}$
in `eq:VROG4NI_const` (`main_paper.tex:669`) for Theorem 4.1. -/
noncomputable def vfrbsM (γ ρ C Chat : ℝ) : ℝ :=
  4 * γ ^ 2 + (4 * γ / (1 - γ)) * ((C + Chat) / ρ)

/-- Definitional expansion of `vfrbsM`. -/
theorem vfrbsM_def (γ ρ C Chat : ℝ) :
    vfrbsM γ ρ C Chat = 4 * γ ^ 2 + (4 * γ / (1 - γ)) * ((C + Chat) / ρ) := by rfl

/-- Constant $\delta := \frac{\gamma(2\gamma - 1)}{(3\gamma - 1)\sqrt{M}}$
in `eq:VROG4NI_const`. -/
noncomputable def vfrbsDelta (γ ρ C Chat : ℝ) : ℝ :=
  γ * (2 * γ - 1) / ((3 * γ - 1) * Real.sqrt (vfrbsM γ ρ C Chat))

/-- Definitional expansion of `vfrbsDelta`. -/
theorem vfrbsDelta_def (γ ρ C Chat : ℝ) :
    vfrbsDelta γ ρ C Chat = γ * (2 * γ - 1) / ((3 * γ - 1) * Real.sqrt (vfrbsM γ ρ C Chat)) := by
  rfl

/-- Constant $\hat{\Theta}_1 := \frac{(3\gamma - 1)\eta}{(1 - \gamma)[\gamma(2\gamma - 1)\eta -
(3\gamma - 1)\kappa]}$ in Theorem 4.1 (`main_paper.tex:696`). -/
noncomputable def vfrbsTheta1 (γ κ η : ℝ) : ℝ :=
  (3 * γ - 1) * η / ((1 - γ) * (γ * (2 * γ - 1) * η - (3 * γ - 1) * κ))

/-- Definitional expansion of `vfrbsTheta1`. -/
theorem vfrbsTheta1_def (γ κ η : ℝ) :
    vfrbsTheta1 γ κ η =
      (3 * γ - 1) * η / ((1 - γ) * (γ * (2 * γ - 1) * η - (3 * γ - 1) * κ)) := by rfl

/-- Repaired constant $\hat{\Theta}_2 := \frac{4(3\gamma - 1)}{(1 - \gamma)(1 - M L^2 \eta^2)}$
in Theorem 4.1 (correcting the extraneous $\hat{R}_0^2$ factor in `main_paper.tex:697`). -/
noncomputable def vfrbsTheta2 (γ M L η : ℝ) : ℝ :=
  4 * (3 * γ - 1) / ((1 - γ) * (1 - M * L ^ 2 * η ^ 2))

/-- Definitional expansion of `vfrbsTheta2`. -/
theorem vfrbsTheta2_def (γ M L η : ℝ) :
    vfrbsTheta2 γ M L η = 4 * (3 * γ - 1) / ((1 - γ) * (1 - M * L ^ 2 * η ^ 2)) := by rfl

/-- Positivity of `vfrM` for $\gamma > 1/2$, $\rho > 0$, $C, \hat{C} \ge 0$. -/
theorem vfrM_pos {γ ρ C Chat : ℝ} (hγ : 1 / 2 < γ) (hρ : 0 < ρ) (hC : 0 ≤ C) (hChat : 0 ≤ Chat) :
    0 < vfrM γ ρ C Chat := by
  rw [vfrM_def]
  have h1 : 0 < 2 * γ - 1 := by linarith
  have h2 : 0 < γ := by linarith
  have h3 : 0 < 1 + 5 * γ := by linarith
  have h4 : 0 < 1 + 6 * γ := by linarith
  have h5 : 0 ≤ (1 + 6 * γ) / (3 * (2 * γ - 1)) * ((C + Chat) / ρ) := by positivity
  have h6 : 0 < γ * (1 + 5 * γ) / (3 * (2 * γ - 1)) := by positivity
  linarith

/-- Positivity of `vfrbsM` for $\gamma \in (1/2, 1)$, $\rho > 0$, $C, \hat{C} \ge 0$. -/
theorem vfrbsM_pos {γ ρ C Chat : ℝ} (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1)
    (hρ : 0 < ρ) (hC : 0 ≤ C) (hChat : 0 ≤ Chat) :
    0 < vfrbsM γ ρ C Chat := by
  rw [vfrbsM_def]
  have h1 : 0 < 1 - γ := by linarith
  have h2 : 0 < γ := by linarith
  have h3 : 0 ≤ (4 * γ / (1 - γ)) * ((C + Chat) / ρ) := by positivity
  have h4 : 0 < 4 * γ ^ 2 := by positivity
  linarith

end AlgorithmsAndConstants

/-! ### Reusable Hilbert-Space and Conditional-Expectation Helpers -/

section Helpers

variable {Ω H : Type*}

/-- Young's inequality in a real inner product space:
$\|a + b\|^2 \le (1 + c)\|a\|^2 + \frac{1 + c}{c}\|b\|^2$ for any $c > 0$. -/
theorem norm_add_sq_le_young [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) {c : ℝ} (hc : 0 < c) :
    ‖a + b‖ ^ 2 ≤ (1 + c) * ‖a‖ ^ 2 + ((1 + c) / c) * ‖b‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hcs : ⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := real_inner_le_norm a b
  have hsq : 0 ≤ (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2 := sq_nonneg _
  have hsq_exp : (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2 =
      c * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + c⁻¹ * ‖b‖ ^ 2 := by
    have hsc : Real.sqrt c ≠ 0 := (Real.sqrt_pos.mpr hc).ne'
    have hsc2 : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    calc (Real.sqrt c * ‖a‖ - (Real.sqrt c)⁻¹ * ‖b‖) ^ 2
        = Real.sqrt c ^ 2 * ‖a‖ ^ 2 -
            2 * (Real.sqrt c * (Real.sqrt c)⁻¹) * (‖a‖ * ‖b‖) +
            (Real.sqrt c ^ 2)⁻¹ * ‖b‖ ^ 2 := by ring
      _ = c * ‖a‖ ^ 2 - 2 * (‖a‖ * ‖b‖) + c⁻¹ * ‖b‖ ^ 2 := by
            rw [hsc2, mul_inv_cancel₀ hsc, mul_one]
  have h2ab : 2 * ⟪a, b⟫_ℝ ≤ c * ‖a‖ ^ 2 + c⁻¹ * ‖b‖ ^ 2 := by linarith
  have hdiv : (1 + c) / c = 1 + c⁻¹ := by
    field_simp [hc.ne']
    ring
  rw [hdiv]
  linarith

/-- Sum-of-two-vectors squared norm bound: $\|a + b\|^2 \le 2\|a\|^2 + 2\|b\|^2$. -/
theorem norm_add_sq_le_two_mul [NormedAddCommGroup H] [InnerProductSpace ℝ H] (a b : H) :
    ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
  have h := norm_add_sq_le_young a b (c := 1) one_pos
  norm_num at h
  linarith

/-- Lower bound $\|a + b\|^2 \ge \frac{1}{2}\|a\|^2 - \|b\|^2$ used in Lemma D.1
(`supp_docs.tex:783`). -/
theorem half_norm_sq_sub_le_norm_add_sq [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (a b : H) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  rw [norm_add_sq_real]
  have hcs : -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := by
    simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-a) b
  have hsq : 0 ≤ (‖a‖ - 2 * ‖b‖) ^ 2 := sq_nonneg _
  nlinarith

/-- If `X` is `m`-strongly measurable and in $L^2(\mu)$, `Y` is in $L^2(\mu)$ with
$\mu[Y \mid m] = 0$ a.s., then $\mu[\langle Y, X \rangle \mid m] = 0$ a.s. -/
theorem condExp_inner_eq_zero_of_condExp_zero {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : Ω → H} (hX_sm : StronglyMeasurable[m] X)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hY_zero : μ[Y | m] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪Y ω, X ω⟫_ℝ | m] =ᵐ[μ] 0 := by
  have hint_XY : Integrable (fun ω ↦ ⟪X ω, Y ω⟫_ℝ) μ :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hX_L2 hY_L2)
  have hpull : μ[fun ω ↦ ⟪X ω, Y ω⟫_ℝ | m] =ᵐ[μ] fun ω ↦ ⟪X ω, μ[Y | m] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hX_sm hint_XY (hY_L2.integrable one_le_two)
  have hcomm : (fun ω ↦ ⟪Y ω, X ω⟫_ℝ) = fun ω ↦ ⟪X ω, Y ω⟫_ℝ :=
    funext fun ω ↦ real_inner_comm (X ω) (Y ω)
  rw [hcomm]
  filter_upwards [hpull, hY_zero] with ω hp hz
  rw [Pi.zero_apply, hp, hz, Pi.zero_apply, inner_zero_right]

/-- Total-expectation corollary of `condExp_inner_eq_zero_of_condExp_zero`:
$\int \langle Y, X \rangle \, d\mu = 0$ whenever $X$ is $m$-measurable, $X, Y \in L^2(\mu)$,
and $\mu[Y \mid m] = 0$ a.s. -/
theorem integral_inner_eq_zero_of_condExp_zero {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X Y : Ω → H} (hX_sm : StronglyMeasurable[m] X)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hY_zero : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, ⟪Y ω, X ω⟫_ℝ ∂μ = 0 := by
  have hcond := condExp_inner_eq_zero_of_condExp_zero hX_sm hX_L2 hY_L2 hY_zero
  calc ∫ ω, ⟪Y ω, X ω⟫_ℝ ∂μ
      = ∫ ω, μ[fun ω ↦ ⟪Y ω, X ω⟫_ℝ | m] ω ∂μ := (integral_condExp hm).symm
    _ = ∫ ω, (0 : ℝ) ∂μ := integral_congr_ae hcond
    _ = 0 := integral_zero _ _

/-- Total-expectation Pythagorean identity: if $X$ is $m$-measurable, $X, Y \in L^2(\mu)$, and
$\mu[Y \mid m] = 0$ a.s., then
$\int \|X + Y\|^2 \, d\mu = \int \|X\|^2 \, d\mu + \int \|Y\|^2 \, d\mu$. -/
theorem integral_norm_add_sq_of_condExp_zero {m mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {μ : Measure Ω} [IsFiniteMeasure μ] (hm : m ≤ mΩ)
    {X Y : Ω → H} (hX_sm : StronglyMeasurable[m] X)
    (hX_L2 : MemLp X 2 μ) (hY_L2 : MemLp Y 2 μ)
    (hY_zero : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, ‖X ω + Y ω‖ ^ 2 ∂μ = (∫ ω, ‖X ω‖ ^ 2 ∂μ) + ∫ ω, ‖Y ω‖ ^ 2 ∂μ := by
  have h1 : ∀ ω, ‖X ω + Y ω‖ ^ 2 = ‖X ω‖ ^ 2 + 2 * ⟪Y ω, X ω⟫_ℝ + ‖Y ω‖ ^ 2 := fun ω ↦ by
    rw [norm_add_sq_real, real_inner_comm (X ω) (Y ω)]
  simp_rw [h1]
  have hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ := hX_L2.norm.integrable_sq
  have hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ := hY_L2.norm.integrable_sq
  have hXY : Integrable (fun ω ↦ 2 * ⟪Y ω, X ω⟫_ℝ) μ := by
    have h := memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hY_L2 hX_L2)
    exact h.const_mul 2
  have hX2Y : Integrable (fun ω ↦ ‖X ω‖ ^ 2 + 2 * ⟪Y ω, X ω⟫_ℝ) μ := hX2.add hXY
  rw [integral_add hX2Y hY2, integral_add hX2 hXY, integral_const_mul,
    integral_inner_eq_zero_of_condExp_zero hm hX_sm hX_L2 hY_L2 hY_zero]
  ring

end Helpers

end Papers.arxiv_2406_00937

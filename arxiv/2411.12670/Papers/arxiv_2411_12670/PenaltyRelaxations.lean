module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Victor Bailey, Ilya
   Krishtal, Brendan Miller, Armenak Petrosyan, "Reconstructing Graph Signals from Noisy
   Dynamical Samples", arXiv:2411.12670 (v1), https://arxiv.org/abs/2411.12670v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Papers.arxiv_2411_12670.GreedySampling

/-!
# Penalty Relaxations, DC/CCCP Majorization, Fractional Programs, and Exponential Penalties

Sections 3.2.2 and 3.2.3 of Aldroubi, Bailey, Krishtal, Miller, and Petrosyan, *Reconstructing
Graph Signals from Noisy Dynamical Samples* (`arXiv:2411.12670v1`), formalized on canonical
`PiLp 1`, `EuclideanSpace ℝ V`, and `ConvexOn` carriers: additive $\ell^1 - \ell^2^2$ norm penalty
with difference-of-convex (DC) splitting and CCCP descent, parameter-free multiplicative and
reciprocal Shen-Yu fractional programs, $\ell^2$-constrained multiplicative penalty, convex
exponential penalty, and a joint non-degenerate verification on $K_2$.

## Main declarations

* `Papers.arxiv_2411_12670.normPenaltyObjective`, `Papers.arxiv_2411_12670.dcFirstComponent`,
  `Papers.arxiv_2411_12670.dcSecondComponent`: Additive $\ell^1 - \ell^2^2$ penalty and its
  difference-of-convex decomposition.
* `Papers.arxiv_2411_12670.cccpFullObjective`, `Papers.arxiv_2411_12670.cccpReducedObjective`,
  `Papers.arxiv_2411_12670.cccpMajorant`,
  `Papers.arxiv_2411_12670.normPenaltyObjective_cccp_step_le`:
  Convex CCCP subproblem, tangent majorization, and monotonic descent.
* `Papers.arxiv_2411_12670.multPenaltyObjective`,
  `Papers.arxiv_2411_12670.reciprocalMultPenaltyObjective`,
  `Papers.arxiv_2411_12670.shenYuLambda`, `Papers.arxiv_2411_12670.l2PenaltyObjective`:
  Multiplicative penalty $G_1$, reciprocal fractional objective $G_2$, Shen-Yu step multiplier
  $\lambda_n$ with monotonic improvement, and $\ell^2$-constrained specialization $H_2$.
* `Papers.arxiv_2411_12670.expPenaltyTerm`, `Papers.arxiv_2411_12670.expPenaltyObjective`,
  `Papers.arxiv_2411_12670.convexOn_relaxedFeasibleSet_posDef_expPenaltyObjective`,
  `Papers.arxiv_2411_12670.exists_k2_penaltyRelaxations_witness`: Exponential penalty, joint
  convexity, and $K_2$ witness.

## Source correspondence

* Section 3.2.2, Eqs. (12)–(13) (`\label{add_pen_problem}`, lines 590–617):
  `normPenaltyObjective`, `extNormPenaltyObjective`,
  `normPenaltyObjective_eq_traceInvObjective_of_binary`,
  `iInf_extNormPenaltyObjective_binaryFeasibleSet`,
  `sInf_normPenaltyObjective_binaryFeasibleSet_posDef`, `dcFirstComponent`, `dcSecondComponent`,
  `convexOn_dcFirstComponent`, `convexOn_dcSecondComponent`, `normPenaltyObjective_eq_dc_sub`,
  `cccpFullObjective`, `cccpReducedObjective`, `convexOn_cccpReducedObjective`,
  `normPenaltyObjective_le_cccpMajorant_of_relaxed`, `normPenaltyObjective_cccp_step_le`.
* Section 3.2.2, Remarks 2 & 3, Eqs. (14)–(16) (`\label{SY-remark}`, lines 618–649):
  `multPenaltyObjective`, `reciprocalMultPenaltyObjective`,
  `multPenaltyObjective_eq_traceInvObjective_of_binary`, `reciprocalMultPenaltyObjective_eq_inv`,
  `multPenaltyObjective_le_iff_reciprocalMultPenaltyObjective_le`, `shenYuLambda`,
  `shenYuObjective_eq_cccpReducedObjective`, `reciprocalMultPenaltyObjective_shenYu_step_le`,
  `multPenaltyObjective_shenYu_step_le`, `l2PenaltyObjective`,
  `multPenaltyObjective_eq_l2PenaltyObjective_of_mem_l2ConstrainedFeasibleSet`,
  `not_convex_l2ConstrainedFeasibleSet_fin2`, `exists_k2_not_convexOn_multPenaltyObjective`.
* Section 3.2.3, Eq. (17) (`\label{EP_problem}`, lines 650–659): `expPenaltyTerm`,
  `expPenaltyObjective`, `expPenaltyTerm_eq_of_mem_binaryFeasibleSet`,
  `expPenaltyObjective_le_iff_traceInvObjective_le_of_binary`, `convexOn_expPenaltyTerm`,
  `convexOn_expPenaltyObjective`, `convexOn_relaxedFeasibleSet_posDef_expPenaltyObjective`.

## Formalization Notes

None.
-/

public section
namespace Papers.arxiv_2411_12670
open Finset Matrix SimpleGraph
open scoped ComplexOrder ENNReal InnerProductSpace

/-! ## Section 1: Additive Norm Penalty, DC Convexity Split, and CCCP Descent -/

section NormPenaltyCCCP
variable {V : Type*} [Fintype V]

private lemma sq_norm_toLp_two_sub (x y : V → ℝ) :
    ‖WithLp.toLp 2 (x - y)‖ ^ 2 =
      ‖WithLp.toLp 2 x‖ ^ 2 - 2 * ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ + ‖WithLp.toLp 2 y‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply, Pi.sub_apply, Real.norm_eq_abs, sq_abs,
    RCLike.inner_apply, conj_trivial, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ ↦ by ring

private lemma inner_toLp_two_self (x : V → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 x⟫_ℝ = ‖WithLp.toLp 2 x‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun v _ ↦ by simp [sq]

variable [DecidableEq V]

/-- Additive $\ell^1 - \ell^2^2$ norm penalty objective
$G_\lambda(x) = \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}) + \lambda (\|x\|_1 - \|x\|_2^2)$. -/
noncomputable def normPenaltyObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x + lam * (‖WithLp.toLp 1 x‖ - ‖WithLp.toLp 2 x‖ ^ 2)
theorem normPenaltyObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) :
    normPenaltyObjective A ιW L lam x =
      traceInvObjective A ιW L x + lam * (‖WithLp.toLp 1 x‖ - ‖WithLp.toLp 2 x‖ ^ 2) := by rfl

/-- First convex component $F(x) + \lambda \|x\|_1$ of the DC decomposition of $G_\lambda$. -/
noncomputable def dcFirstComponent {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x + lam * ‖WithLp.toLp 1 x‖
theorem dcFirstComponent_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) :
    dcFirstComponent A ιW L lam x = traceInvObjective A ιW L x + lam * ‖WithLp.toLp 1 x‖ := by rfl

omit [DecidableEq V] in
/-- Second convex component $\lambda \|x\|_2^2$ of the DC decomposition of $G_\lambda$. -/
noncomputable def dcSecondComponent (lam : ℝ) (x : V → ℝ) : ℝ :=
  lam * ‖WithLp.toLp 2 x‖ ^ 2
omit [DecidableEq V] in
theorem dcSecondComponent_def (lam : ℝ) (x : V → ℝ) :
    dcSecondComponent lam x = lam * ‖WithLp.toLp 2 x‖ ^ 2 := by rfl

/-- Exact difference-of-convex identity $G_\lambda(x) = \mathrm{dcFirstComponent}(x) -
\mathrm{dcSecondComponent}(x)$. -/
theorem normPenaltyObjective_eq_dc_sub {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) :
    normPenaltyObjective A ιW L lam x =
      dcFirstComponent A ιW L lam x - dcSecondComponent lam x := by
  rw [normPenaltyObjective_def, dcFirstComponent_def, dcSecondComponent_def]; ring

/-- For $\lambda \ge 0$, `dcFirstComponent A ιW L lam` is convex on $\{x \mid C_W(x) \succ 0\}$. -/
theorem convexOn_dcFirstComponent {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ {x : V → ℝ | (weightedFrameOperator A ιW L x).PosDef}
      (dcFirstComponent A ιW L lam) := by
  have hl1 : ConvexOn ℝ Set.univ (fun x : V → ℝ ↦ lam * ‖WithLp.toLp 1 x‖) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
    simp only [smul_eq_mul]
    calc lam * ‖WithLp.toLp 1 (a • x + b • y)‖
        ≤ lam * (a * ‖WithLp.toLp 1 x‖ + b * ‖WithLp.toLp 1 y‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hlam
          calc ‖WithLp.toLp 1 (a • x + b • y)‖
              = ‖a • WithLp.toLp 1 x + b • WithLp.toLp 1 y‖ := rfl
            _ ≤ ‖a • WithLp.toLp 1 x‖ + ‖b • WithLp.toLp 1 y‖ := norm_add_le _ _
            _ = a * ‖WithLp.toLp 1 x‖ + b * ‖WithLp.toLp 1 y‖ := by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
      _ = a * (lam * ‖WithLp.toLp 1 x‖) + b * (lam * ‖WithLp.toLp 1 y‖) := by ring
  exact (convexOn_traceInvObjective A ιW L).add
    (hl1.subset (Set.subset_univ _) (convex_posDef_weightedFrameOperator A ιW L))

/-- Convexity of $x \mapsto F(x) + \lambda \sum_v x_v$ on the positive-definite slice of
`RelaxedFeasibleSet s` for $\lambda \ge 0$. -/
theorem convexOn_relaxedFeasibleSet_posDef_add_sum {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ {x ∈ RelaxedFeasibleSet (V := V) s | (weightedFrameOperator A ιW L x).PosDef}
      (fun x ↦ traceInvObjective A ιW L x + lam * ∑ v : V, x v) := by
  have hbase : ConvexOn ℝ
      {x ∈ RelaxedFeasibleSet (V := V) s | (weightedFrameOperator A ιW L x).PosDef}
      (dcFirstComponent A ιW L lam) :=
    (convexOn_dcFirstComponent A ιW L hlam).subset (fun _ hx ↦ hx.2)
      ((convex_relaxedFeasibleSet s).inter (convex_posDef_weightedFrameOperator A ιW L))
  refine ⟨hbase.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hmem := hbase.1 hx hy ha hb hab
  have heq (z : V → ℝ) (hz : z ∈ RelaxedFeasibleSet (V := V) s) :
      traceInvObjective A ιW L z + lam * ∑ v : V, z v = dcFirstComponent A ιW L lam z := by
    rw [dcFirstComponent_def,
      norm_toLp_one_eq_sum_of_mem_Icc ((mem_relaxedFeasibleSet_iff s z).mp hz).1]
  simp only [smul_eq_mul]; rw [heq _ hmem.1, heq _ hx.1, heq _ hy.1]
  exact hbase.2 hx hy ha hb hab

omit [DecidableEq V] in
/-- For $\lambda \ge 0$, `dcSecondComponent lam` ($x \mapsto \lambda \|x\|_2^2$) is convex on
$\mathbb{R}^V$. -/
theorem convexOn_dcSecondComponent {lam : ℝ} (hlam : 0 ≤ lam) :
    ConvexOn ℝ Set.univ (dcSecondComponent (V := V) lam) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [dcSecondComponent_def, PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs, smul_eq_mul]
  have hsum : ∑ v : V, (a * x v + b * y v) ^ 2 ≤
      a * ∑ v : V, (x v) ^ 2 + b * ∑ v : V, (y v) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun v _ ↦ ?_
    have hdiff : a * (x v) ^ 2 + b * (y v) ^ 2 - (a * x v + b * y v) ^ 2 =
        a * b * (x v - y v) ^ 2 := by
      have hb1 : b = 1 - a := by linarith
      subst hb1; ring
    have hnn : 0 ≤ a * b * (x v - y v) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
    linarith
  calc lam * ∑ v : V, ((a • x + b • y) v) ^ 2
      = lam * ∑ v : V, (a * x v + b * y v) ^ 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    _ ≤ lam * (a * ∑ v : V, (x v) ^ 2 + b * ∑ v : V, (y v) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hlam
    _ = a * (lam * ∑ v : V, (x v) ^ 2) + b * (lam * ∑ v : V, (y v) ^ 2) := by ring

/-- On `BinaryFeasibleSet s`, `normPenaltyObjective` coincides with `traceInvObjective`. -/
theorem normPenaltyObjective_eq_traceInvObjective_of_binary {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) {s : ℕ} {x : V → ℝ}
    (hx : x ∈ BinaryFeasibleSet s) :
    normPenaltyObjective A ιW L lam x = traceInvObjective A ιW L x := by
  rw [normPenaltyObjective_def,
    sq_norm_toLp_two_eq_norm_toLp_one_of_binary ((mem_binaryFeasibleSet_iff s x).mp hx).1,
    sub_self, mul_zero, add_zero]

/-- Extended-real guarded additive norm penalty objective taking value `⊤` outside $C_W(x) \succ 0$.
-/
noncomputable def extNormPenaltyObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) : ℝ≥0∞ :=
  by classical exact
    if (weightedFrameOperator A ιW L x).PosDef then
      ENNReal.ofReal (normPenaltyObjective A ιW L lam x)
    else ⊤

theorem extNormPenaltyObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x : V → ℝ) :
    extNormPenaltyObjective A ιW L lam x =
      by classical exact
        if (weightedFrameOperator A ιW L x).PosDef then
          ENNReal.ofReal (normPenaltyObjective A ιW L lam x)
        else ⊤ := by rfl

/-- On `BinaryFeasibleSet s`, `extNormPenaltyObjective` coincides with `extTraceInvObjective`. -/
theorem extNormPenaltyObjective_eq_extTraceInvObjective_of_binary {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) {s : ℕ} {x : V → ℝ}
    (hx : x ∈ BinaryFeasibleSet s) :
    extNormPenaltyObjective A ιW L lam x = extTraceInvObjective A ιW L x := by
  rw [extNormPenaltyObjective_def, extTraceInvObjective_def,
    normPenaltyObjective_eq_traceInvObjective_of_binary A ιW L lam hx]

/-- Optimal-value equivalence of the guarded extended-real binary trace-inverse and additive norm
penalty problems in `ℝ≥0∞` (taking value `⊤` outside `BinaryFeasibleSet s` and outside
$C_W(x) \succ 0$). -/
theorem iInf_extNormPenaltyObjective_binaryFeasibleSet {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) :
    (⨅ x ∈ BinaryFeasibleSet s, extNormPenaltyObjective A ιW L lam x) =
      ⨅ x ∈ BinaryFeasibleSet s, extTraceInvObjective A ιW L x :=
  iInf_congr fun _ ↦ iInf_congr fun hx ↦
    extNormPenaltyObjective_eq_extTraceInvObjective_of_binary A ιW L lam hx

/-- Guarded optimal-value equivalence on positive-definite points of `BinaryFeasibleSet s`. -/
theorem sInf_normPenaltyObjective_binaryFeasibleSet_posDef {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) :
    sInf (normPenaltyObjective A ιW L lam ''
        {x ∈ BinaryFeasibleSet s | (weightedFrameOperator A ιW L x).PosDef}) =
      sInf (traceInvObjective A ιW L ''
        {x ∈ BinaryFeasibleSet s | (weightedFrameOperator A ιW L x).PosDef}) := by
  congr 1; ext val; simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact exists_congr fun x ↦ and_congr_right fun hx ↦ by
    rw [normPenaltyObjective_eq_traceInvObjective_of_binary A ιW L lam hx.1]

/-- For $\lambda \ge 0$ and $x \in \mathrm{RelaxedFeasibleSet}(s)$, $F(x) \le G_\lambda(x)$. -/
theorem traceInvObjective_le_normPenaltyObjective_of_relaxed {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    {s : ℕ} {x : V → ℝ} (hx : x ∈ RelaxedFeasibleSet s) :
    traceInvObjective A ιW L x ≤ normPenaltyObjective A ιW L lam x := by
  rw [normPenaltyObjective_def, le_add_iff_nonneg_right]
  exact mul_nonneg hlam (sub_nonneg.mpr
    (sq_norm_toLp_two_le_norm_toLp_one_of_mem_Icc ((mem_relaxedFeasibleSet_iff s x).mp hx).1))

/-- For $\lambda > 0$ and $x \in \mathrm{RelaxedFeasibleSet}(s)$, $G_\lambda(x) = F(x)$ iff
$x \in \mathrm{BinaryFeasibleSet}(s)$. -/
theorem normPenaltyObjective_eq_traceInvObjective_iff_mem_binaryFeasibleSet {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {lam : ℝ}
    (hlam : 0 < lam) {s : ℕ} {x : V → ℝ} (hx : x ∈ RelaxedFeasibleSet s) :
    normPenaltyObjective A ιW L lam x = traceInvObjective A ιW L x ↔
      x ∈ BinaryFeasibleSet s := by
  rcases (mem_relaxedFeasibleSet_iff s x).mp hx with ⟨hx1, hx2⟩
  rw [normPenaltyObjective_def, add_eq_left, mul_eq_zero, or_iff_right hlam.ne', sub_eq_zero,
    eq_comm, sq_norm_toLp_two_eq_norm_toLp_one_iff_binary hx1, mem_binaryFeasibleSet_iff,
    and_iff_left hx2]

/-- Full CCCP linearized objective
$\mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}) + \lambda (s - 2 \langle x, x_n \rangle_{\ell^2})$. -/
noncomputable def cccpFullObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) (x_n x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x + lam * ((s : ℝ) - 2 * ⟪WithLp.toLp 2 x, WithLp.toLp 2 x_n⟫_ℝ)
theorem cccpFullObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) (x_n x : V → ℝ) :
    cccpFullObjective A ιW L lam s x_n x =
      traceInvObjective A ιW L x +
        lam * ((s : ℝ) - 2 * ⟪WithLp.toLp 2 x, WithLp.toLp 2 x_n⟫_ℝ) := by rfl

/-- Reduced CCCP linearized objective
$\mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}) - 2 \lambda \langle x, x_n \rangle_{\ell^2}$. -/
noncomputable def cccpReducedObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x_n x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x - 2 * lam * ⟪WithLp.toLp 2 x, WithLp.toLp 2 x_n⟫_ℝ
theorem cccpReducedObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x_n x : V → ℝ) :
    cccpReducedObjective A ιW L lam x_n x =
      traceInvObjective A ιW L x - 2 * lam * ⟪WithLp.toLp 2 x, WithLp.toLp 2 x_n⟫_ℝ := by rfl

/-- Exact DC tangent majorant
$\mathrm{cccpFullObjective}(x) + \lambda \|x_n\|_2^2$ touching $G_\lambda$ at $x_n$. -/
noncomputable def cccpMajorant {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) (x_n x : V → ℝ) : ℝ :=
  cccpFullObjective A ιW L lam s x_n x + lam * ‖WithLp.toLp 2 x_n‖ ^ 2
theorem cccpMajorant_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) (x_n x : V → ℝ) :
    cccpMajorant A ιW L lam s x_n x =
      cccpFullObjective A ιW L lam s x_n x + lam * ‖WithLp.toLp 2 x_n‖ ^ 2 := by rfl

/-- `cccpFullObjective` differs from `cccpReducedObjective` by the constant $\lambda s$. -/
theorem cccpFullObjective_eq_cccpReducedObjective_add_const {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) (x_n x : V → ℝ) :
    cccpFullObjective A ιW L lam s x_n x =
      cccpReducedObjective A ιW L lam x_n x + lam * (s : ℝ) := by
  rw [cccpFullObjective_def, cccpReducedObjective_def]; ring

/-- `cccpFullObjective` and `cccpReducedObjective` induce the same minimization ordering. -/
theorem cccpFullObjective_le_iff_cccpReducedObjective_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (s : ℕ) (x_n x y : V → ℝ) :
    cccpFullObjective A ιW L lam s x_n x ≤ cccpFullObjective A ιW L lam s x_n y ↔
      cccpReducedObjective A ιW L lam x_n x ≤ cccpReducedObjective A ιW L lam x_n y := by
  rw [cccpFullObjective_eq_cccpReducedObjective_add_const,
    cccpFullObjective_eq_cccpReducedObjective_add_const, add_le_add_iff_right]

/-- Convexity of `cccpReducedObjective` on $\{x : V \to \mathbb{R} \mid C_W(x) \succ 0\}$. -/
theorem convexOn_cccpReducedObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) (x_n : V → ℝ) :
    ConvexOn ℝ {x : V → ℝ | (weightedFrameOperator A ιW L x).PosDef}
      (cccpReducedObjective A ιW L lam x_n) := by
  have htr := convexOn_traceInvObjective A ιW L
  refine ⟨htr.1, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hbase := htr.2 hx hy ha hb hab
  have hlin : ⟪WithLp.toLp 2 (a • x + b • y), WithLp.toLp 2 x_n⟫_ℝ =
      a * ⟪WithLp.toLp 2 x, WithLp.toLp 2 x_n⟫_ℝ +
        b * ⟪WithLp.toLp 2 y, WithLp.toLp 2 x_n⟫_ℝ := by
    change ⟪a • WithLp.toLp 2 x + b • WithLp.toLp 2 y, WithLp.toLp 2 x_n⟫_ℝ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
  simp only [cccpReducedObjective_def, smul_eq_mul] at hbase ⊢
  rw [hlin]; linarith

/-- Convexity of `cccpReducedObjective` on the positive-definite slice of `RelaxedFeasibleSet s`. -/
theorem convexOn_relaxedFeasibleSet_posDef_cccpReducedObjective {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) (lam : ℝ)
    (x_n : V → ℝ) :
    ConvexOn ℝ {x ∈ RelaxedFeasibleSet (V := V) s | (weightedFrameOperator A ιW L x).PosDef}
      (cccpReducedObjective A ιW L lam x_n) :=
  (convexOn_cccpReducedObjective A ιW L lam x_n).subset (fun _ hx ↦ hx.2)
    ((convex_relaxedFeasibleSet s).inter (convex_posDef_weightedFrameOperator A ιW L))

/-- Exact quadratic-gap identity on `RelaxedFeasibleSet s`:
$\mathrm{cccpMajorant}(x) - G_\lambda(x) = \lambda \|x - x_n\|_2^2$. -/
theorem cccpMajorant_sub_normPenaltyObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) {s : ℕ} (x_n : V → ℝ)
    {x : V → ℝ} (hx : x ∈ RelaxedFeasibleSet s) :
    cccpMajorant A ιW L lam s x_n x - normPenaltyObjective A ιW L lam x =
      lam * ‖WithLp.toLp 2 (x - x_n)‖ ^ 2 := by
  rw [cccpMajorant_def, cccpFullObjective_def, normPenaltyObjective_def,
    ((mem_relaxedFeasibleSet_iff s x).mp hx).2, sq_norm_toLp_two_sub]
  ring

/-- DC tangent majorization bound $G_\lambda(x) \le \mathrm{cccpMajorant}(x)$ for $\lambda \ge 0$
and $x \in \mathrm{RelaxedFeasibleSet}(s)$. -/
theorem normPenaltyObjective_le_cccpMajorant_of_relaxed {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℕ}
    (x_n : V → ℝ) {x : V → ℝ} (hx : x ∈ RelaxedFeasibleSet s) :
    normPenaltyObjective A ιW L lam x ≤ cccpMajorant A ιW L lam s x_n x := by
  have hnn : 0 ≤ lam * ‖WithLp.toLp 2 (x - x_n)‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
  linarith [cccpMajorant_sub_normPenaltyObjective A ιW L lam x_n hx]

/-- Tight contact $\mathrm{cccpMajorant}(x_n) = G_\lambda(x_n)$ at $x_n \in
\mathrm{RelaxedFeasibleSet}(s)$. -/
theorem normPenaltyObjective_eq_cccpMajorant_self {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (lam : ℝ) {s : ℕ} {x_n : V → ℝ}
    (hx_n : x_n ∈ RelaxedFeasibleSet s) :
    normPenaltyObjective A ιW L lam x_n = cccpMajorant A ιW L lam s x_n x_n := by
  have h := cccpMajorant_sub_normPenaltyObjective A ιW L lam x_n hx_n
  simp only [sub_self, WithLp.toLp_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_eq_zero] at h
  exact h.symm

/-- Monotonic descent of CCCP with explicit $\lambda \|x_{n+1} - x_n\|_2^2$ improvement gap. -/
theorem normPenaltyObjective_cccp_step_add_sq_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {lam : ℝ} {s : ℕ} {x_n x_n1 : V → ℝ}
    (hx_n : x_n ∈ RelaxedFeasibleSet s) (hx_n1 : x_n1 ∈ RelaxedFeasibleSet s)
    (hstep : cccpReducedObjective A ιW L lam x_n x_n1 ≤ cccpReducedObjective A ιW L lam x_n x_n) :
    normPenaltyObjective A ιW L lam x_n1 + lam * ‖WithLp.toLp 2 (x_n1 - x_n)‖ ^ 2 ≤
      normPenaltyObjective A ιW L lam x_n := by
  have hfull : cccpFullObjective A ιW L lam s x_n x_n1 ≤ cccpFullObjective A ιW L lam s x_n x_n :=
    (cccpFullObjective_le_iff_cccpReducedObjective_le A ιW L lam s x_n x_n1 x_n).mpr hstep
  have hmaj : cccpMajorant A ιW L lam s x_n x_n1 ≤ cccpMajorant A ιW L lam s x_n x_n := by
    rw [cccpMajorant_def, cccpMajorant_def]; linarith
  linarith [cccpMajorant_sub_normPenaltyObjective A ιW L lam x_n hx_n1,
    normPenaltyObjective_eq_cccpMajorant_self A ιW L lam hx_n]

/-- Monotonic descent $G_\lambda(x_{n+1}) \le G_\lambda(x_n)$ of any CCCP step for
$\lambda \ge 0$. -/
theorem normPenaltyObjective_cccp_step_le {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) {s : ℕ}
    {x_n x_n1 : V → ℝ} (hx_n : x_n ∈ RelaxedFeasibleSet s) (hx_n1 : x_n1 ∈ RelaxedFeasibleSet s)
    (hstep : cccpReducedObjective A ιW L lam x_n x_n1 ≤ cccpReducedObjective A ιW L lam x_n x_n) :
    normPenaltyObjective A ιW L lam x_n1 ≤ normPenaltyObjective A ιW L lam x_n := by
  have hnn : 0 ≤ lam * ‖WithLp.toLp 2 (x_n1 - x_n)‖ ^ 2 := mul_nonneg hlam (sq_nonneg _)
  linarith [normPenaltyObjective_cccp_step_add_sq_le A ιW L hx_n hx_n1 hstep]
end NormPenaltyCCCP

/-! ## Section 2: Multiplicative Penalty, Shen-Yu Program, and $\ell^2$-Constrained Penalty -/

section MultPenalty
variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- For $s > 0$ and $x \in \mathrm{RelaxedFeasibleSet}(s)$, `0 < ‖WithLp.toLp 2 x‖ ^ 2`. -/
theorem sq_norm_toLp_two_pos_of_mem_relaxedFeasibleSet {s : ℕ} (hs : 0 < s) {x : V → ℝ}
    (hx : x ∈ RelaxedFeasibleSet s) : 0 < ‖WithLp.toLp 2 x‖ ^ 2 := by
  have hne : x ≠ 0 := by
    intro h0; subst h0; have h := ((mem_relaxedFeasibleSet_iff s 0).mp hx).2
    simp only [WithLp.toLp_zero, norm_zero] at h
    exact (Nat.cast_pos.mpr hs).ne h
  have hpos : 0 < ‖WithLp.toLp 2 x‖ := by
    rw [norm_pos_iff, Ne, WithLp.toLp_eq_zero]; exact hne
  exact sq_pos_of_pos hpos

/-- Parameter-free multiplicative penalty objective
$G_1(x) = \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}) \cdot (\|x\|_1 / \|x\|_2^2)$. -/
noncomputable def multPenaltyObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x * (‖WithLp.toLp 1 x‖ / ‖WithLp.toLp 2 x‖ ^ 2)
theorem multPenaltyObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) :
    multPenaltyObjective A ιW L x =
      traceInvObjective A ιW L x * (‖WithLp.toLp 1 x‖ / ‖WithLp.toLp 2 x‖ ^ 2) := by rfl

/-- Reciprocal fractional objective
$G_2(x) = \|x\|_2^2 / (\|x\|_1 \cdot \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}))$. -/
noncomputable def reciprocalMultPenaltyObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖ ^ 2 / (‖WithLp.toLp 1 x‖ * traceInvObjective A ιW L x)
theorem reciprocalMultPenaltyObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) :
    reciprocalMultPenaltyObjective A ιW L x =
      ‖WithLp.toLp 2 x‖ ^ 2 / (‖WithLp.toLp 1 x‖ * traceInvObjective A ιW L x) := by rfl

/-- On `BinaryFeasibleSet s` with $s > 0$, `multPenaltyObjective` equals `traceInvObjective`. -/
theorem multPenaltyObjective_eq_traceInvObjective_of_binary {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {s : ℕ} (hs : 0 < s) {x : V → ℝ}
    (hx : x ∈ BinaryFeasibleSet s) :
    multPenaltyObjective A ιW L x = traceInvObjective A ιW L x := by
  rcases (mem_binaryFeasibleSet_iff s x).mp hx with ⟨hx1, hx2⟩
  rw [multPenaltyObjective_def, sq_norm_toLp_two_eq_norm_toLp_one_of_binary hx1, hx2,
    div_self (Nat.cast_ne_zero.mpr hs.ne'), mul_one]

/-- On `RelaxedFeasibleSet s` ($s > 0$) with $C_W(x) \succ 0$, $F(x) \le G_1(x)$. -/
theorem traceInvObjective_le_multPenaltyObjective_of_relaxed {m : Type*} [Fintype m]
    [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {s : ℕ} (hs : 0 < s)
    {x : V → ℝ} (hx : x ∈ RelaxedFeasibleSet s) (hpos : (weightedFrameOperator A ιW L x).PosDef) :
    traceInvObjective A ιW L x ≤ multPenaltyObjective A ιW L x := by
  rw [multPenaltyObjective_def]
  exact le_mul_of_one_le_right (traceInvObjective_nonneg hpos)
    ((one_le_div (sq_norm_toLp_two_pos_of_mem_relaxedFeasibleSet hs hx)).mpr
      (sq_norm_toLp_two_le_norm_toLp_one_of_mem_Icc ((mem_relaxedFeasibleSet_iff s x).mp hx).1))

/-- Positivity of `multPenaltyObjective` on the positive-definite slice of `RelaxedFeasibleSet s`
($s > 0$, `[Nonempty m]`). -/
theorem multPenaltyObjective_pos {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {L : ℕ} {s : ℕ} (hs : 0 < s) {x : V → ℝ}
    (hx : x ∈ RelaxedFeasibleSet s) (hpos : (weightedFrameOperator A ιW L x).PosDef) :
    0 < multPenaltyObjective A ιW L x := by
  rw [multPenaltyObjective_def, ((mem_relaxedFeasibleSet_iff s x).mp hx).2]
  exact mul_pos (traceInvObjective_pos hpos)
    (div_pos (Nat.cast_pos.mpr hs) (sq_norm_toLp_two_pos_of_mem_relaxedFeasibleSet hs hx))

/-- Reciprocal identity $G_2(x) = G_1(x)^{-1}$. -/
theorem reciprocalMultPenaltyObjective_eq_inv {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x : V → ℝ) :
    reciprocalMultPenaltyObjective A ιW L x = (multPenaltyObjective A ιW L x)⁻¹ := by
  rw [reciprocalMultPenaltyObjective_def, multPenaltyObjective_def, ← mul_div_assoc, inv_div,
    mul_comm (traceInvObjective A ιW L x)]

/-- Guarded order-reversing equivalence $G_1(x) \le G_1(y) \iff G_2(y) \le G_2(x)$ on the
positive-definite slice of `RelaxedFeasibleSet s` ($s > 0$, `[Nonempty m]`). -/
theorem multPenaltyObjective_le_iff_reciprocalMultPenaltyObjective_le {m : Type*} [Fintype m]
    [DecidableEq m] [Nonempty m] {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {L : ℕ} {s : ℕ}
    (hs : 0 < s) {x y : V → ℝ} (hx : x ∈ RelaxedFeasibleSet s) (hy : y ∈ RelaxedFeasibleSet s)
    (hpx : (weightedFrameOperator A ιW L x).PosDef)
    (hpy : (weightedFrameOperator A ιW L y).PosDef) :
    multPenaltyObjective A ιW L x ≤ multPenaltyObjective A ιW L y ↔
      reciprocalMultPenaltyObjective A ιW L y ≤ reciprocalMultPenaltyObjective A ιW L x := by
  rw [reciprocalMultPenaltyObjective_eq_inv, reciprocalMultPenaltyObjective_eq_inv]
  exact (inv_le_inv₀ (multPenaltyObjective_pos hs hy hpy) (multPenaltyObjective_pos hs hx hpx)).symm

/-- Shen-Yu fractional step multiplier $\lambda_n = F(x_n) / \|x_n\|_2^2$. -/
noncomputable def shenYuLambda {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x_n : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x_n / ‖WithLp.toLp 2 x_n‖ ^ 2
theorem shenYuLambda_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x_n : V → ℝ) :
    shenYuLambda A ιW L x_n = traceInvObjective A ιW L x_n / ‖WithLp.toLp 2 x_n‖ ^ 2 := by rfl

/-- The Shen-Yu subproblem objective coincides with `cccpReducedObjective` at
$\lambda = \lambda_n$. -/
theorem shenYuObjective_eq_cccpReducedObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (x_n x : V → ℝ) :
    traceInvObjective A ιW L x -
        2 * shenYuLambda A ιW L x_n * ⟪WithLp.toLp 2 x, WithLp.toLp 2 x_n⟫_ℝ =
      cccpReducedObjective A ιW L (shenYuLambda A ιW L x_n) x_n x := by rfl

/-- Monotonic ascent $G_2(x_n) \le G_2(x_{n+1})$ of the Shen-Yu quadratic-fractional iteration on
the positive-definite slice of `RelaxedFeasibleSet s` ($s > 0$, `[Nonempty m]`). -/
theorem reciprocalMultPenaltyObjective_shenYu_step_le {m : Type*} [Fintype m] [DecidableEq m]
    [Nonempty m] {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {L : ℕ} {s : ℕ} (hs : 0 < s)
    {x_n x_n1 : V → ℝ} (hx_n : x_n ∈ RelaxedFeasibleSet s) (hx_n1 : x_n1 ∈ RelaxedFeasibleSet s)
    (hpos_n : (weightedFrameOperator A ιW L x_n).PosDef)
    (hpos_n1 : (weightedFrameOperator A ιW L x_n1).PosDef)
    (hstep : cccpReducedObjective A ιW L (shenYuLambda A ιW L x_n) x_n x_n1 ≤
      cccpReducedObjective A ιW L (shenYuLambda A ιW L x_n) x_n x_n) :
    reciprocalMultPenaltyObjective A ιW L x_n ≤ reciprocalMultPenaltyObjective A ιW L x_n1 := by
  have hFn : 0 < traceInvObjective A ιW L x_n := traceInvObjective_pos hpos_n
  have hFn1 : 0 < traceInvObjective A ιW L x_n1 := traceInvObjective_pos hpos_n1
  have hsq_n : 0 < ‖WithLp.toLp 2 x_n‖ ^ 2 := sq_norm_toLp_two_pos_of_mem_relaxedFeasibleSet hs hx_n
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  let lam_n := shenYuLambda A ιW L x_n
  have hlam_pos : 0 < lam_n := div_pos hFn hsq_n
  have hlam_mul : lam_n * ‖WithLp.toLp 2 x_n‖ ^ 2 = traceInvObjective A ιW L x_n :=
    div_mul_cancel₀ _ hsq_n.ne'
  rw [cccpReducedObjective_def, cccpReducedObjective_def, inner_toLp_two_self] at hstep
  have htang : 2 * ⟪WithLp.toLp 2 x_n1, WithLp.toLp 2 x_n⟫_ℝ - ‖WithLp.toLp 2 x_n‖ ^ 2 ≤
      ‖WithLp.toLp 2 x_n1‖ ^ 2 := by
    have hdiff := sq_nonneg ‖WithLp.toLp 2 (x_n1 - x_n)‖
    rw [sq_norm_toLp_two_sub] at hdiff; linarith
  have hF_bound : traceInvObjective A ιW L x_n1 ≤ lam_n * ‖WithLp.toLp 2 x_n1‖ ^ 2 := by
    have h1 : traceInvObjective A ιW L x_n1 ≤
        lam_n * (2 * ⟪WithLp.toLp 2 x_n1, WithLp.toLp 2 x_n⟫_ℝ - ‖WithLp.toLp 2 x_n‖ ^ 2) := by
      linarith [hstep, hlam_mul]
    exact h1.trans (mul_le_mul_of_nonneg_left htang hlam_pos.le)
  have hcross : ‖WithLp.toLp 2 x_n‖ ^ 2 * ((s : ℝ) * traceInvObjective A ιW L x_n1) ≤
      ‖WithLp.toLp 2 x_n1‖ ^ 2 * ((s : ℝ) * traceInvObjective A ιW L x_n) := by
    have hmul := mul_le_mul_of_nonneg_left hF_bound (mul_nonneg hsR.le hsq_n.le)
    have hrhs : (s : ℝ) * ‖WithLp.toLp 2 x_n‖ ^ 2 * (lam_n * ‖WithLp.toLp 2 x_n1‖ ^ 2) =
        ‖WithLp.toLp 2 x_n1‖ ^ 2 * ((s : ℝ) * traceInvObjective A ιW L x_n) := by
      calc (s : ℝ) * ‖WithLp.toLp 2 x_n‖ ^ 2 * (lam_n * ‖WithLp.toLp 2 x_n1‖ ^ 2)
          = ‖WithLp.toLp 2 x_n1‖ ^ 2 * ((s : ℝ) * (lam_n * ‖WithLp.toLp 2 x_n‖ ^ 2)) := by ring
        _ = _ := by rw [hlam_mul]
    linarith
  rw [reciprocalMultPenaltyObjective_def, reciprocalMultPenaltyObjective_def,
    ((mem_relaxedFeasibleSet_iff s x_n).mp hx_n).2,
    ((mem_relaxedFeasibleSet_iff s x_n1).mp hx_n1).2,
    div_le_div_iff₀ (mul_pos hsR hFn) (mul_pos hsR hFn1)]
  exact hcross

/-- Monotonic descent $G_1(x_{n+1}) \le G_1(x_n)$ of the Shen-Yu iteration on the
positive-definite slice of `RelaxedFeasibleSet s` ($s > 0$, `[Nonempty m]`). -/
theorem multPenaltyObjective_shenYu_step_le {m : Type*} [Fintype m] [DecidableEq m] [Nonempty m]
    {A : Matrix V V ℂ} {ιW : Matrix V m ℂ} {L : ℕ} {s : ℕ} (hs : 0 < s) {x_n x_n1 : V → ℝ}
    (hx_n : x_n ∈ RelaxedFeasibleSet s) (hx_n1 : x_n1 ∈ RelaxedFeasibleSet s)
    (hpos_n : (weightedFrameOperator A ιW L x_n).PosDef)
    (hpos_n1 : (weightedFrameOperator A ιW L x_n1).PosDef)
    (hstep : cccpReducedObjective A ιW L (shenYuLambda A ιW L x_n) x_n x_n1 ≤
      cccpReducedObjective A ιW L (shenYuLambda A ιW L x_n) x_n x_n) :
    multPenaltyObjective A ιW L x_n1 ≤ multPenaltyObjective A ιW L x_n :=
  (multPenaltyObjective_le_iff_reciprocalMultPenaltyObjective_le hs hx_n1 hx_n hpos_n1 hpos_n).mpr
    (reciprocalMultPenaltyObjective_shenYu_step_le hs hx_n hx_n1 hpos_n hpos_n1 hstep)

/-- $\ell^2$-constrained multiplicative penalty objective
$H_2(x) = \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}) \cdot (\|x\|_1 / s)$. -/
noncomputable def l2PenaltyObjective {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) (x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x * (‖WithLp.toLp 1 x‖ / (s : ℝ))
theorem l2PenaltyObjective_def {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) (x : V → ℝ) :
    l2PenaltyObjective A ιW L s x =
      traceInvObjective A ιW L x * (‖WithLp.toLp 1 x‖ / (s : ℝ)) := by rfl

/-- On `L2ConstrainedFeasibleSet s`, `multPenaltyObjective` reduces to `l2PenaltyObjective`. -/
theorem multPenaltyObjective_eq_l2PenaltyObjective_of_mem_l2ConstrainedFeasibleSet {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {s : ℕ}
    {x : V → ℝ} (hx : x ∈ L2ConstrainedFeasibleSet s) :
    multPenaltyObjective A ιW L x = l2PenaltyObjective A ιW L s x := by
  rw [multPenaltyObjective_def, l2PenaltyObjective_def,
    ((mem_l2ConstrainedFeasibleSet_iff s x).mp hx).2]

/-- On `BinaryFeasibleSet s` ($s > 0$), `l2PenaltyObjective` equals `traceInvObjective`. -/
theorem l2PenaltyObjective_eq_traceInvObjective_of_binary {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) {s : ℕ} (hs : 0 < s) {x : V → ℝ}
    (hx : x ∈ BinaryFeasibleSet s) :
    l2PenaltyObjective A ιW L s x = traceInvObjective A ιW L x := by
  rw [l2PenaltyObjective_def, ((mem_binaryFeasibleSet_iff s x).mp hx).2,
    div_self (Nat.cast_ne_zero.mpr hs.ne'), mul_one]
end MultPenalty

/-! ## Section 3: Exponential Penalty and Joint $K_2$ Verification -/

section ExpPenalty
variable {V : Type*} [Fintype V]

/-- Exponential penalty term $\sum_{v \in V} e^{-x_v / \delta}$. -/
noncomputable def expPenaltyTerm (δ : ℝ) (x : V → ℝ) : ℝ := ∑ v : V, Real.exp (-x v / δ)
theorem expPenaltyTerm_def (δ : ℝ) (x : V → ℝ) :
    expPenaltyTerm δ x = ∑ v : V, Real.exp (-x v / δ) := by rfl

/-- Exponential penalty objective
$G_\delta(x) = \mathrm{Re}\,\mathrm{tr}(C_W(x)^{-1}) + \sum_{v \in V} e^{-x_v / \delta}$. -/
noncomputable def expPenaltyObjective [DecidableEq V] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (δ : ℝ) (x : V → ℝ) : ℝ :=
  traceInvObjective A ιW L x + expPenaltyTerm δ x
theorem expPenaltyObjective_def [DecidableEq V] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (δ : ℝ) (x : V → ℝ) :
    expPenaltyObjective A ιW L δ x = traceInvObjective A ιW L x + expPenaltyTerm δ x := by rfl

/-- On `indicatorWeight Ω`, `expPenaltyTerm` equals $|\Omega| e^{-1/\delta} + (|V| - |\Omega|)$. -/
theorem expPenaltyTerm_indicatorWeight [DecidableEq V] (δ : ℝ) (Ω : Finset V) :
    expPenaltyTerm δ (indicatorWeight Ω) =
      (Ω.card : ℝ) * Real.exp (-1 / δ) + ((Fintype.card V - Ω.card : ℕ) : ℝ) := by
  rw [expPenaltyTerm_def, ← Finset.sum_sdiff (Finset.subset_univ Ω), add_comm]
  have h1 : (∑ v ∈ Ω, Real.exp (-indicatorWeight Ω v / δ)) =
      (Ω.card : ℝ) * Real.exp (-1 / δ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ Real.exp (-1 / δ)) fun v hv ↦ by simp [hv],
      Finset.sum_const, nsmul_eq_mul]
  have h2 : (∑ v ∈ Finset.univ \ Ω, Real.exp (-indicatorWeight Ω v / δ)) =
      ((Fintype.card V - Ω.card : ℕ) : ℝ) := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun v hv ↦ by simp [(Finset.mem_sdiff.mp hv).2],
      Finset.sum_const, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, nsmul_eq_mul,
      mul_one]
  rw [h1, h2]

/-- On `BinaryFeasibleSet s`, `expPenaltyTerm δ x` takes the constant value
$s e^{-1/\delta} + (|V| - s)$. -/
theorem expPenaltyTerm_eq_of_mem_binaryFeasibleSet (δ : ℝ) {s : ℕ} {x : V → ℝ}
    (hx : x ∈ BinaryFeasibleSet s) :
    expPenaltyTerm δ x = (s : ℝ) * Real.exp (-1 / δ) + ((Fintype.card V - s : ℕ) : ℝ) := by
  classical
  rcases (mem_binaryFeasibleSet_iff_exists_finset s x).mp hx with ⟨Ω, rfl, rfl⟩
  exact expPenaltyTerm_indicatorWeight δ Ω

/-- On `BinaryFeasibleSet s`, `expPenaltyObjective` induces the same ordering as
`traceInvObjective`. -/
theorem expPenaltyObjective_le_iff_traceInvObjective_le_of_binary [DecidableEq V] {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (δ : ℝ)
    {s : ℕ} {x y : V → ℝ} (hx : x ∈ BinaryFeasibleSet s) (hy : y ∈ BinaryFeasibleSet s) :
    expPenaltyObjective A ιW L δ x ≤ expPenaltyObjective A ιW L δ y ↔
      traceInvObjective A ιW L x ≤ traceInvObjective A ιW L y := by
  rw [expPenaltyObjective_def, expPenaltyObjective_def,
    expPenaltyTerm_eq_of_mem_binaryFeasibleSet δ hx,
    expPenaltyTerm_eq_of_mem_binaryFeasibleSet δ hy, add_le_add_iff_right]

/-- Positivity of `expPenaltyTerm` when `V` is nonempty. -/
theorem expPenaltyTerm_pos [Nonempty V] (δ : ℝ) (x : V → ℝ) : 0 < expPenaltyTerm δ x :=
  Finset.sum_pos (fun v _ ↦ Real.exp_pos (-x v / δ)) Finset.univ_nonempty
/-- Antitone property of `expPenaltyTerm` for $\delta > 0$. -/
theorem expPenaltyTerm_anti_of_pos {δ : ℝ} (hδ : 0 < δ) {x y : V → ℝ}
    (hxy : ∀ v : V, x v ≤ y v) : expPenaltyTerm δ y ≤ expPenaltyTerm δ x := by
  rw [expPenaltyTerm_def, expPenaltyTerm_def]
  exact Finset.sum_le_sum fun v _ ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (hxy v)) hδ.le)

/-- Convexity of `expPenaltyTerm δ` on $\mathbb{R}^V$. -/
theorem convexOn_expPenaltyTerm (δ : ℝ) : ConvexOn ℝ Set.univ (expPenaltyTerm (V := V) δ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [expPenaltyTerm_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun v _ ↦ ?_
  have hlin : -((a • x + b • y) v) / δ = a * (-x v / δ) + b * (-y v / δ) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hlin]; exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab

/-- Joint convexity of `expPenaltyObjective` on $\{x : V \to \mathbb{R} \mid C_W(x) \succ 0\}$. -/
theorem convexOn_expPenaltyObjective [DecidableEq V] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (δ : ℝ) :
    ConvexOn ℝ {x : V → ℝ | (weightedFrameOperator A ιW L x).PosDef}
      (expPenaltyObjective A ιW L δ) :=
  (convexOn_traceInvObjective A ιW L).add
    ((convexOn_expPenaltyTerm δ).subset (Set.subset_univ _)
      (convex_posDef_weightedFrameOperator A ιW L))

/-- Joint convexity of `expPenaltyObjective` on the positive-definite slice of
`RelaxedFeasibleSet s`. -/
theorem convexOn_relaxedFeasibleSet_posDef_expPenaltyObjective [DecidableEq V] {m : Type*}
    [Fintype m] [DecidableEq m] (A : Matrix V V ℂ) (ιW : Matrix V m ℂ) (L : ℕ) (s : ℕ) (δ : ℝ) :
    ConvexOn ℝ {x ∈ RelaxedFeasibleSet (V := V) s | (weightedFrameOperator A ιW L x).PosDef}
      (expPenaltyObjective A ιW L δ) :=
  (convexOn_expPenaltyObjective A ιW L δ).subset (fun _ hx ↦ hx.2)
    ((convex_relaxedFeasibleSet s).inter (convex_posDef_weightedFrameOperator A ιW L))
end ExpPenalty

/-- Joint non-vacuity witness on $K_2$ (`V = Fin 2`, `m = Fin 1`, `s = 1`, `L = 2`) exhibiting a
graph operator $A$, isometric inclusion $\iota_W$, strictly interior weight $x_0 = (1/2, 1/2)$,
and binary weight $x_1 = \mathbf{1}_{\{0\}}$ in the positive-definite slice of
`RelaxedFeasibleSet 1` with strict interior penalty gap and exact binary agreement. -/
theorem exists_k2_penaltyRelaxations_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (ιW : Matrix (Fin 2) (Fin 1) ℂ)
      (x₀ x₁ : Fin 2 → ℝ),
      IsGraphOperator (⊤ : SimpleGraph (Fin 2)) A ∧ ιWᴴ * ιW = 1 ∧
      x₀ ∈ RelaxedFeasibleSet 1 ∧ x₀ ∉ BinaryFeasibleSet 1 ∧
      x₁ ∈ BinaryFeasibleSet 1 ∧
      (weightedFrameOperator A ιW 2 x₀).PosDef ∧
      (weightedFrameOperator A ιW 2 x₁).PosDef ∧
      traceInvObjective A ιW 2 x₀ < normPenaltyObjective A ιW 2 1 x₀ ∧
      normPenaltyObjective A ιW 2 1 x₁ = traceInvObjective A ιW 2 x₁ ∧
      multPenaltyObjective A ιW 2 x₁ = traceInvObjective A ιW 2 x₁ := by
  obtain ⟨A, ιW, hGraph, hι, _, hC, _, _⟩ := exists_k2_optimalSampling_witness
  let x₀ : Fin 2 → ℝ := fun _ ↦ 1 / 2
  let x₁ : Fin 2 → ℝ := indicatorWeight ({0} : Finset (Fin 2))
  have hx₀_rel : x₀ ∈ RelaxedFeasibleSet 1 := by
    rw [mem_relaxedFeasibleSet_iff_sum]
    exact ⟨fun _ ↦ ⟨by norm_num [x₀], by norm_num [x₀]⟩, by simp [x₀]⟩
  have hx₀_nbin : x₀ ∉ BinaryFeasibleSet 1 := by
    intro h; rw [mem_binaryFeasibleSet_iff] at h
    rcases h.1 0 with h0 | h0 <;> norm_num [x₀] at h0
  have hx₁_bin : x₁ ∈ BinaryFeasibleSet 1 := by
    rw [indicatorWeight_mem_binaryFeasibleSet_iff]; rfl
  have hCW : (subspaceFrameOperator A ιW ({0} : Finset (Fin 2)) 2).PosDef :=
    posDef_subspaceFrameOperator_of_posDef_frameOperator hC hι
  have hx₁_pos : (weightedFrameOperator A ιW 2 x₁).PosDef := by
    rwa [weightedFrameOperator_indicatorWeight]
  have hx₀_pos : (weightedFrameOperator A ιW 2 x₀).PosDef := by
    have hhalf : (weightedFrameOperator A ιW 2 ((1 / 2 : ℝ) • x₁)).PosDef := by
      rw [weightedFrameOperator_smul]
      have hsmul : ((1 / 2 : ℝ) : ℂ) • weightedFrameOperator A ιW 2 x₁ =
          (1 / 2 : ℝ) • weightedFrameOperator A ιW 2 x₁ := by ext; simp [Complex.real_smul]
      rw [hsmul]; exact hx₁_pos.smul (by norm_num)
    refine posDef_weightedFrameOperator_of_le hhalf fun v ↦ ?_
    fin_cases v <;> simp [x₀, x₁]
  have hstrict : traceInvObjective A ιW 2 x₀ < normPenaltyObjective A ιW 2 1 x₀ := by
    have hle := traceInvObjective_le_normPenaltyObjective_of_relaxed A ιW 2 zero_le_one hx₀_rel
    refine lt_of_le_of_ne hle fun heq ↦ hx₀_nbin ?_
    exact (normPenaltyObjective_eq_traceInvObjective_iff_mem_binaryFeasibleSet A ιW 2 zero_lt_one
      hx₀_rel).mp heq.symm
  exact ⟨A, ιW, x₀, x₁, hGraph, hι, hx₀_rel, hx₀_nbin, hx₁_bin, hx₀_pos, hx₁_pos, hstrict,
    normPenaltyObjective_eq_traceInvObjective_of_binary A ιW 2 1 hx₁_bin,
    multPenaltyObjective_eq_traceInvObjective_of_binary A ιW 2 Nat.one_pos hx₁_bin⟩

/-- The $\ell^2$-constrained feasible set $\{x \in [0, 1]^V \mid \|x\|_2^2 = 1\}$ from Remark 3
(Eq. (16)) is nonconvex on `Fin 2`. -/
theorem not_convex_l2ConstrainedFeasibleSet_fin2 :
    ¬ Convex ℝ (L2ConstrainedFeasibleSet (V := Fin 2) 1) := by
  intro hconv
  let x₁ : Fin 2 → ℝ := indicatorWeight ({0} : Finset (Fin 2))
  let x₂ : Fin 2 → ℝ := indicatorWeight ({1} : Finset (Fin 2))
  have hx₁ : x₁ ∈ L2ConstrainedFeasibleSet (V := Fin 2) 1 := by
    rw [mem_l2ConstrainedFeasibleSet_iff]
    exact ⟨indicatorWeight_mem_Icc _, by simp [x₁]⟩
  have hx₂ : x₂ ∈ L2ConstrainedFeasibleSet (V := Fin 2) 1 := by
    rw [mem_l2ConstrainedFeasibleSet_iff]
    exact ⟨indicatorWeight_mem_Icc _, by simp [x₂]⟩
  have hmid := hconv hx₁ hx₂ (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (by norm_num)
  have h1 := ((mem_l2ConstrainedFeasibleSet_iff 1 _).mp hmid).2
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at h1
  simp [x₁, x₂] at h1
  norm_num at h1

/-- Nonconvexity of the multiplicative objective $H_2(x) = \mathrm{tr}(C_W(x)^{-1})
(\|x\|_1 / \|x\|_2^2)$ (Remark 3, Eq. (16), `main.tex` line 648) on the positive-definite slice
of `RelaxedFeasibleSet 1` for a genuine graph operator on $K_2$. -/
theorem exists_k2_not_convexOn_multPenaltyObjective :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℂ) (ιW : Matrix (Fin 2) (Fin 1) ℂ),
      IsGraphOperator (⊤ : SimpleGraph (Fin 2)) A ∧ ιWᴴ * ιW = 1 ∧
      ¬ ConvexOn ℝ
        {x ∈ RelaxedFeasibleSet (V := Fin 2) 1 | (weightedFrameOperator A ιW 2 x).PosDef}
        (multPenaltyObjective A ιW 2) := by
  let B : Matrix (Fin 2) (Fin 2) ℂ := (Real.sqrt 2 : ℂ)⁻¹ • !![(1 : ℂ), 1; 1, -1]
  have hsq : ((Real.sqrt 2 : ℂ) ^ 2) = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hB : B ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [B, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Fin.sum_univ_two] <;>
      ring_nf <;> simp [hsq]
  have hlap : (⊤ : SimpleGraph (Fin 2)).lapMatrix ℂ = spectralMatrix B ![0, 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix, SimpleGraph.adjMatrix,
        spectralMatrix_apply, B, Fin.sum_univ_two] <;> ring_nf <;> simp [hsq]
  let dA : Fin 2 → ℝ := ![3 / 4, 1 / 4]
  let A : Matrix (Fin 2) (Fin 2) ℂ := spectralMatrix B dA
  let ιW : Matrix (Fin 2) (Fin 1) ℂ := eigenbasisInclusion B (fun _ ↦ 0)
  have hGraph : IsGraphOperator (⊤ : SimpleGraph (Fin 2)) A := by
    rw [isGraphOperator_def]
    exact ⟨B, ![0, 2], dA, (isGraphOperatorWithBasis_def _ _ _ _ _).mpr
      ⟨hB, hlap, rfl, fun i ↦ by fin_cases i <;> norm_num [dA]⟩⟩
  have hι : ιWᴴ * ιW = 1 :=
    conjTranspose_mul_eigenbasisInclusion hB (Function.injective_of_subsingleton _)
  have hA : A = !![(1 / 2 : ℂ), 1 / 4; 1 / 4, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, dA, spectralMatrix_apply, B, Fin.sum_univ_two] <;>
      ring_nf <;> simp [hsq] <;> norm_num
  have hsym : subspaceFrameOperator A ιW ({0} : Finset (Fin 2)) 2 =
      subspaceFrameOperator A ιW ({1} : Finset (Fin 2)) 2 := by
    ext i j; fin_cases i; fin_cases j
    simp only [ιW, A, subspaceFrameOperator_eigenbasisInclusion, Matrix.submatrix_apply,
      mul_frameOperator_spectralMatrix_mul_conjTranspose_apply hB dA]
    simp [B]
  have hC0_pos : (subspaceFrameOperator A ιW ({0} : Finset (Fin 2)) 2).PosDef := by
    refine posDef_subspaceFrameOperator_of_posDef_frameOperator ?_ hι
    rw [posDef_frameOperator_iff_injective, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx
    have h0 := congr_fun (congr_arg WithLp.ofLp hx) ((0 : Fin 2), (0 : Fin 2))
    have h1 := congr_fun (congr_arg WithLp.ofLp hx) ((1 : Fin 2), (0 : Fin 2))
    simp only [WithLp.ofLp_zero, Pi.zero_apply, Matrix.toLpLin_apply,
      dynamicalSamplingMatrix_mulVec, Fin.val_zero, pow_zero, one_mulVec, Fin.val_one, pow_one,
      subSamplingMatrix_mulVec, Finset.mem_singleton, ↓reduceIte] at h0 h1
    have hx1 : x.ofLp 1 = 0 := by
      rw [hA] at h1; simpa [mulVec, dotProduct, Fin.sum_univ_two, h0] using h1
    exact WithLp.ofLp_injective 2 (by ext i; fin_cases i <;> simp [h0, hx1])
  refine ⟨A, ιW, hGraph, hι, fun hconv ↦ ?_⟩
  let x₁ : Fin 2 → ℝ := indicatorWeight ({0} : Finset (Fin 2))
  let x₂ : Fin 2 → ℝ := indicatorWeight ({1} : Finset (Fin 2))
  let x₀ : Fin 2 → ℝ := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • x₂
  have hx₁_bin : x₁ ∈ BinaryFeasibleSet 1 := (indicatorWeight_mem_binaryFeasibleSet_iff _ 1).mpr rfl
  have hx₂_bin : x₂ ∈ BinaryFeasibleSet 1 := (indicatorWeight_mem_binaryFeasibleSet_iff _ 1).mpr rfl
  have hW_eq (x : Fin 2 → ℝ) (hx : x ∈ RelaxedFeasibleSet 1) :
      weightedFrameOperator A ιW 2 x = subspaceFrameOperator A ιW ({0} : Finset (Fin 2)) 2 := by
    have hsum : x 0 + x 1 = 1 := by
      have hs := ((mem_relaxedFeasibleSet_iff_sum 1 x).mp hx).2
      simpa [Fin.sum_univ_two] using hs
    rw [weightedFrameOperator_def, Fin.sum_univ_two, ← hsym, ← add_smul, ← Complex.ofReal_add,
      hsum, Complex.ofReal_one, one_smul]
  have hx₁_mem : x₁ ∈ {x ∈ RelaxedFeasibleSet (V := Fin 2) 1 |
      (weightedFrameOperator A ιW 2 x).PosDef} :=
    ⟨binaryFeasibleSet_subset_relaxedFeasibleSet 1 hx₁_bin,
      by rw [hW_eq x₁ (binaryFeasibleSet_subset_relaxedFeasibleSet 1 hx₁_bin)]; exact hC0_pos⟩
  have hx₂_mem : x₂ ∈ {x ∈ RelaxedFeasibleSet (V := Fin 2) 1 |
      (weightedFrameOperator A ιW 2 x).PosDef} :=
    ⟨binaryFeasibleSet_subset_relaxedFeasibleSet 1 hx₂_bin,
      by rw [hW_eq x₂ (binaryFeasibleSet_subset_relaxedFeasibleSet 1 hx₂_bin)]; exact hC0_pos⟩
  have hx₀_rel : x₀ ∈ RelaxedFeasibleSet 1 :=
    (convex_relaxedFeasibleSet 1) hx₁_mem.1 hx₂_mem.1 (by norm_num) (by norm_num) (by norm_num)
  have hineq := hconv.2 hx₁_mem hx₂_mem (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have htr_eq (x : Fin 2 → ℝ) (hx : x ∈ RelaxedFeasibleSet 1) :
      traceInvObjective A ιW 2 x = traceInvObjective A ιW 2 x₁ := by
    rw [traceInvObjective_def, traceInvObjective_def, hW_eq x hx, hW_eq x₁ hx₁_mem.1]
  have hc_pos : 0 < traceInvObjective A ιW 2 x₁ := traceInvObjective_pos hx₁_mem.2
  have hm₁ : multPenaltyObjective A ιW 2 x₁ = traceInvObjective A ιW 2 x₁ :=
    multPenaltyObjective_eq_traceInvObjective_of_binary A ιW 2 Nat.one_pos hx₁_bin
  have hm₂ : multPenaltyObjective A ιW 2 x₂ = traceInvObjective A ιW 2 x₁ := by
    rw [multPenaltyObjective_eq_traceInvObjective_of_binary A ιW 2 Nat.one_pos hx₂_bin,
      htr_eq x₂ hx₂_mem.1]
  have hm₀ : multPenaltyObjective A ιW 2 x₀ = 2 * traceInvObjective A ιW 2 x₁ := by
    rw [multPenaltyObjective_def, htr_eq x₀ hx₀_rel,
      ((mem_relaxedFeasibleSet_iff 1 x₀).mp hx₀_rel).2]
    have hsq0 : ‖WithLp.toLp 2 x₀‖ ^ 2 = (1 / 2 : ℝ) := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [x₀, x₁, x₂]; norm_num
    rw [hsq0]; ring
  simp only [smul_eq_mul] at hineq
  change multPenaltyObjective A ιW 2 x₀ ≤
    (1 / 2 : ℝ) * multPenaltyObjective A ιW 2 x₁ +
      (1 / 2 : ℝ) * multPenaltyObjective A ιW 2 x₂ at hineq
  rw [hm₀, hm₁, hm₂] at hineq
  linarith

end Papers.arxiv_2411_12670

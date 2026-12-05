module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxence Lamarque, Luke Bhan, Yuanyuan Shi,
   Miroslav Krstic, "Adaptive Neural-Operator Backstepping Control of a Benchmark Hyperbolic
   PDE", arXiv:2401.07862 (v1), https://arxiv.org/abs/2401.07862v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07862.KernelRegularity
public import PaperLib.NumericalAnalysis.DeepOperator.UniversalApproximation
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Neural Operator Approximation of the Adaptive Backstepping Kernel and Parameter Projection

This module formalizes Section 3 (Theorems 2–3), Section 6 (Theorem 5), and the pointwise
parameter projection operator (`eq:proj_def`, `eq:tau_square_ppty`, `eq-proj-invariance`,
`eq:tau_proj_inequality`) of Lamarque–Bhan–Shi–Krstic (`arXiv:2401.07862v1`):

1. **Compact input space $H_{M, K}$ and Volterra operator continuity**:
   `lipBoundedSet01`, `isCompact_lipBoundedSet01`, `isCompact_lipBoundedSet01_prod` (via
   Arzelà–Ascoli), canonical Euclidean/zero extensions `toEuclid1` and `extend01`, and continuity
   of `exactKernelMap` and `kernelDerivMap` on $C([0, 1], \mathbb{R})$.
2. **DeepONet universal approximation of the backstepping kernel**:
   `exists_deeponet_approx_lipBoundedSet01` (`\label{theorem:DeepOnet}` specialized to $H_{M, K}$),
   `exists_deeponet_approx_exactKernelOp`, and
   `exists_deeponet_pair_approx_kernel_and_deriv`.
3. **Pointwise parameter projection operator**:
   `projOp` and its three adaptive-control invariants `projOp_sq_le`, `neg_sub_mul_projOp_le`, and
   `abs_le_of_hasDerivAt_projOp`.

## Main declarations

- `Papers.arxiv_2401_07862.lipBoundedSet01`,
  `Papers.arxiv_2401_07862.isCompact_lipBoundedSet01`,
  `Papers.arxiv_2401_07862.isCompact_lipBoundedSet01_prod`
- `Papers.arxiv_2401_07862.toEuclid1`, `Papers.arxiv_2401_07862.extend01`,
  `Papers.arxiv_2401_07862.exactKernelMap`, `Papers.arxiv_2401_07862.kernelDerivMap`,
  `Papers.arxiv_2401_07862.continuous_exactKernelMap`,
  `Papers.arxiv_2401_07862.continuous_kernelDerivMap`
- `Papers.arxiv_2401_07862.exists_deeponet_approx_lipBoundedSet01`,
  `Papers.arxiv_2401_07862.exists_deeponet_approx_exactKernelOp`,
  `Papers.arxiv_2401_07862.exists_deeponet_pair_approx_kernel_and_deriv`
- `Papers.arxiv_2401_07862.projOp`, `Papers.arxiv_2401_07862.projOp_eq_of_abs_le`,
  `Papers.arxiv_2401_07862.projOp_sq_le`, `Papers.arxiv_2401_07862.neg_sub_mul_projOp_le`,
  `Papers.arxiv_2401_07862.abs_le_of_hasDerivAt_projOp`

## Source correspondence

- Section 3, lines 386–395: `lipBoundedSet01`, `isCompact_lipBoundedSet01`,
  `isCompact_lipBoundedSet01_prod`, `exactKernelMap`, `kernelDerivMap`,
  `continuous_exactKernelMap`, `continuous_kernelDerivMap`.
- `\label{theorem:DeepOnet}` (line 341): `exists_deeponet_approx_lipBoundedSet01`.
- `\label{theorem:NO_k_identifier}` (line 922): `exists_deeponet_approx_exactKernelOp`.
- `\label{theorem:NO_k}` / `\label{eq:khat_property}` (lines 397–405):
  `exists_deeponet_pair_approx_kernel_and_deriv`.
- `\label{eq:proj_def}`,
  `\label{eq:tau_proj_inequality}` (lines 233–238, 519–530):
  `projOp`, `projOp_eq_of_abs_le`, `projOp_sq_le`, `neg_sub_mul_projOp_le`,
  `abs_le_of_hasDerivAt_projOp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07862

open MeasureTheory Set Filter Topology intervalIntegral BoundedContinuousFunction
open scoped ContDiff Nat

/-! ### 1. Compact Input Space $H_{M, K}$ and Continuity of Backstepping Kernel Operators -/

section CompactInputAndContinuity

/-- Compact parameter input space $H_{M, K} \subseteq C([0, 1], \mathbb{R})$ of functions bounded
by $M$ in supremum norm and $K$-Lipschitz on $[0, 1]$ (Section 3, lines 386–393). -/
def lipBoundedSet01 (M K : ℝ) : Set C(Set.Icc (0 : ℝ) 1, ℝ) :=
  {α | (∀ x, |α x| ≤ M) ∧ ∀ x y, |α x - α y| ≤ K * |x.1 - y.1|}

/-- Definitional equation for `lipBoundedSet01`. -/
theorem lipBoundedSet01_def (M K : ℝ) :
    lipBoundedSet01 M K =
      {α | (∀ x, |α x| ≤ M) ∧ ∀ x y, |α x - α y| ≤ K * |x.1 - y.1|} := by
  rfl

/-- Membership characterization for `lipBoundedSet01`. -/
@[simp]
theorem mem_lipBoundedSet01_iff {M K : ℝ} {α : C(Set.Icc (0 : ℝ) 1, ℝ)} :
    α ∈ lipBoundedSet01 M K ↔
      (∀ x, |α x| ≤ M) ∧ ∀ x y, |α x - α y| ≤ K * |x.1 - y.1| := by
  rfl

private lemma isClosed_lipBoundedSet01 (M K : ℝ) : IsClosed (lipBoundedSet01 M K) := by
  have h1 : IsClosed {α : C(Icc (0 : ℝ) 1, ℝ) | ∀ x, |α x| ≤ M} := by
    have heq : {α : C(Icc (0 : ℝ) 1, ℝ) | ∀ x, |α x| ≤ M} =
        ⋂ x : Icc (0 : ℝ) 1, {α | |α x| ≤ M} := by
      ext α; simp only [Set.mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_le (continuous_abs.comp (continuous_eval_const x))
      continuous_const
  have h2 : IsClosed {α : C(Icc (0 : ℝ) 1, ℝ) | ∀ x y, |α x - α y| ≤ K * |x.1 - y.1|} := by
    have heq : {α : C(Icc (0 : ℝ) 1, ℝ) | ∀ x y, |α x - α y| ≤ K * |x.1 - y.1|} =
        ⋂ x : Icc (0 : ℝ) 1, ⋂ y : Icc (0 : ℝ) 1, {α | |α x - α y| ≤ K * |x.1 - y.1|} := by
      ext α; simp only [Set.mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦
      isClosed_le (continuous_abs.comp ((continuous_eval_const x).sub (continuous_eval_const y)))
        continuous_const
  exact h1.inter h2

/-- Compactness of $H_{M, K} \subseteq C([0, 1], \mathbb{R})$ via the Arzelà–Ascoli theorem
(Section 3, line 393). -/
theorem isCompact_lipBoundedSet01 (M K : ℝ) : IsCompact (lipBoundedSet01 M K) := by
  let e := ContinuousMap.isometryEquivBoundedOfCompact (Icc (0 : ℝ) 1) ℝ
  let A : Set (Icc (0 : ℝ) 1 →ᵇ ℝ) := e.symm ⁻¹' lipBoundedSet01 M K
  have hA_closed : IsClosed A := (isClosed_lipBoundedSet01 M K).preimage e.symm.continuous
  have hin : ∀ (f : Icc (0 : ℝ) 1 →ᵇ ℝ) (x : Icc (0 : ℝ) 1), f ∈ A → f x ∈ Icc (-M) M := by
    intro f x hf
    exact abs_le.mp (hf.1 x)
  have hequi : Equicontinuous ((↑) : A → Icc (0 : ℝ) 1 → ℝ) := by
    intro x₀
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    let L : ℝ := max K 0 + 1
    have hL : 0 < L := by positivity
    refine Metric.mem_nhds_iff.mpr ⟨ε / L, div_pos hε hL, fun x hx ⟨f, hf⟩ ↦ ?_⟩
    have hKL : K ≤ L := (le_max_left K 0).trans (le_add_of_nonneg_right zero_le_one)
    have hdist : |x.1 - x₀.1| = dist x x₀ := by rw [Subtype.dist_eq, Real.dist_eq]
    calc dist (f x₀) (f x)
        = |e.symm f x - e.symm f x₀| := by rw [dist_comm, Real.dist_eq]; rfl
      _ ≤ K * |x.1 - x₀.1| := hf.2 x x₀
      _ ≤ L * |x.1 - x₀.1| := mul_le_mul_of_nonneg_right hKL (abs_nonneg _)
      _ = L * dist x x₀ := by rw [hdist]
      _ < L * (ε / L) := mul_lt_mul_of_pos_left hx hL
      _ = ε := mul_div_cancel₀ ε hL.ne'
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ (Icc (-M) M) isCompact_Icc A hA_closed hin hequi
  have himg : e.symm '' A = lipBoundedSet01 M K := e.symm.surjective.image_preimage _
  rw [← himg]
  exact hA_comp.image e.symm.continuous

/-- Compactness of the product space $H_{M, K} \times H_{M, K}$ (Section 3, line 393). -/
theorem isCompact_lipBoundedSet01_prod (M K : ℝ) :
    IsCompact (lipBoundedSet01 M K ×ˢ lipBoundedSet01 M K) :=
  (isCompact_lipBoundedSet01 M K).prod (isCompact_lipBoundedSet01 M K)

/-- Canonical embedding of $\mathbb{R}$ into one-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 1)`. -/
def toEuclid1 (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 (fun _ ↦ x)

/-- Definitional equation for `toEuclid1`. -/
theorem toEuclid1_def (x : ℝ) : toEuclid1 x = WithLp.toLp 2 (fun _ ↦ x) := by rfl

@[simp]
theorem toEuclid1_apply (x : ℝ) (i : Fin 1) : toEuclid1 x i = x := by rfl

/-- Continuity of `toEuclid1`. -/
theorem continuous_toEuclid1 : Continuous toEuclid1 :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun _ ↦ continuous_id)

/-- Canonical zero-extension of $\alpha \in C([0, 1], \mathbb{R})$ to $\mathbb{R}$. -/
noncomputable def extend01 (α : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Icc (0 : ℝ) 1 then α ⟨x, hx⟩ else 0

/-- Definitional equation for `extend01`. -/
theorem extend01_def (α : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : ℝ) :
    extend01 α x = if hx : x ∈ Set.Icc (0 : ℝ) 1 then α ⟨x, hx⟩ else 0 := by rfl

@[simp]
theorem extend01_of_mem (α : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    extend01 α x = α ⟨x, hx⟩ := by
  simp [extend01_def, hx]

/-- Outside `[0, 1]`, `extend01 α` vanishes. -/
theorem extend01_of_notMem (α : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    extend01 α x = 0 := by
  simp [extend01_def, hx]

/-- Evaluating `extend01 α` at `x.1` for `x : Set.Icc 0 1` recovers `α x`. -/
theorem extend01_coe (α : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    extend01 α x.1 = α x := by
  simp [x.2]

/-- Continuity of `extend01 α` on `[0, 1]`. -/
theorem continuousOn_extend01 (α : C(Set.Icc (0 : ℝ) 1, ℝ)) :
    ContinuousOn (extend01 α) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have h : (Set.Icc (0 : ℝ) 1).domRestrict (extend01 α) = ⇑α := by
    ext x; simp [Set.domRestrict]
  rw [h]
  exact α.continuous

private lemma abs_extend01_le_norm (α : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |extend01 α x| ≤ ‖α‖ := by
  rw [extend01_of_mem α hx, ← Real.norm_eq_abs]
  exact ContinuousMap.norm_coe_le_norm α ⟨x, hx⟩

private lemma abs_extend01_sub_le_dist (α β : C(Set.Icc (0 : ℝ) 1, ℝ)) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) 1) : |extend01 α x - extend01 β x| ≤ dist α β := by
  rw [extend01_of_mem α hx, extend01_of_mem β hx, ← Real.dist_eq]
  exact ContinuousMap.dist_apply_le_dist (⟨x, hx⟩ : Set.Icc (0 : ℝ) 1)

/-- Bundled exact backstepping kernel operator $\mathcal{K} : C([0, 1], \mathbb{R}) \to
C([0, 1], \mathbb{R})$ (`\label{eq:op_def}`, line 359). -/
noncomputable def exactKernelMap (α : C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := exactKernelOp (extend01 α) x.1
  continuous_toFun :=
    (continuousOn_exactKernelOp (continuousOn_extend01 α)).comp_continuous
      continuous_subtype_val fun x ↦ x.2

@[simp]
theorem exactKernelMap_apply (α : C(Set.Icc (0 : ℝ) 1, ℝ)) (x : Set.Icc (0 : ℝ) 1) :
    exactKernelMap α x = exactKernelOp (extend01 α) x.1 := by rfl

/-- Continuity of the exact backstepping kernel operator $\alpha \mapsto \mathcal{K}(\alpha)$ on
$C([0, 1], \mathbb{R})$ (Section 3, line 395). -/
theorem continuous_exactKernelMap : Continuous exactKernelMap := by
  rw [Metric.continuous_iff]
  intro α₀ ε hε
  let B : ℝ := ‖α₀‖ + 1
  have hB : 0 ≤ B := by positivity
  let L : ℝ := (1 + B * Real.exp B) * Real.exp B
  have hL : 0 < L := by positivity
  let δ : ℝ := min 1 (ε / (2 * L))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun α hdist ↦ ?_⟩
  have hnorm_α : ‖α‖ ≤ B := by
    have h1 : ‖α - α₀‖ < 1 := (dist_eq_norm α α₀ ▸ hdist).trans_le (min_le_left _ _)
    linarith [norm_sub_norm_le α α₀]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  rw [Real.dist_eq, exactKernelMap_apply, exactKernelMap_apply]
  have hpt := abs_exactKernelOp_sub_le (continuousOn_extend01 α) (continuousOn_extend01 α₀) hB
    (fun z hz ↦ (abs_extend01_le_norm α hz).trans hnorm_α)
    (fun z hz ↦ (abs_extend01_le_norm α₀ hz).trans (by dsimp [B]; linarith))
    (fun z hz ↦ abs_extend01_sub_le_dist α α₀ hz) x.2
  have hδ2 : dist α α₀ ≤ ε / (2 * L) := hdist.le.trans (min_le_right _ _)
  have hle : dist α α₀ * L ≤ ε / 2 := by
    calc dist α α₀ * L ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_right hδ2 hL.le
      _ = ε / 2 := by field_simp [hL.ne']
  exact hpt.trans (by simpa [L, mul_assoc] using hle)

/-- Bundled kernel derivative operator $\mathcal{K}_1 : C([0, 1], \mathbb{R}) \times
C([0, 1], \mathbb{R}) \to C([0, 1], \mathbb{R})$ (Section 3, eq. 384). -/
noncomputable def kernelDerivMap
    (p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ)) : C(Set.Icc (0 : ℝ) 1, ℝ) where
  toFun x := kernelDerivOp (extend01 p.1) (extend01 p.2) x.1
  continuous_toFun :=
    (continuousOn_kernelDerivOp (continuousOn_extend01 p.1)
      (continuousOn_extend01 p.2)).comp_continuous continuous_subtype_val fun x ↦ x.2

@[simp]
theorem kernelDerivMap_apply (p : C(Set.Icc (0 : ℝ) 1, ℝ) × C(Set.Icc (0 : ℝ) 1, ℝ))
    (x : Set.Icc (0 : ℝ) 1) :
    kernelDerivMap p x = kernelDerivOp (extend01 p.1) (extend01 p.2) x.1 := by rfl

/-- Continuity of $(\alpha, \alpha_1) \mapsto \mathcal{K}_1(\alpha, \alpha_1)$ on
$C([0, 1], \mathbb{R}) \times C([0, 1], \mathbb{R})$ (Section 3, line 395). -/
theorem continuous_kernelDerivMap : Continuous kernelDerivMap := by
  rw [Metric.continuous_iff]
  rintro ⟨α₀, β₀⟩ ε hε
  let B : ℝ := max ‖α₀‖ ‖β₀‖ + 1
  have hB : 0 ≤ B := by positivity
  let L : ℝ := (1 + B * Real.exp B) ^ 2 * (1 + 2 * B * Real.exp B)
  have hL : 0 < L := by positivity
  let δ : ℝ := min 1 (ε / (2 * L))
  have hδ_pos : 0 < δ := lt_min one_pos (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨α, β⟩ hdist ↦ ?_⟩
  have hd1 : dist α α₀ < δ := (le_max_left _ _).trans_lt hdist
  have hd2 : dist β β₀ < δ := (le_max_right _ _).trans_lt hdist
  have hnorm_α : ‖α‖ ≤ B := by
    have h1 : ‖α - α₀‖ < 1 := (dist_eq_norm α α₀ ▸ hd1).trans_le (min_le_left _ _)
    linarith [norm_sub_norm_le α α₀, le_max_left ‖α₀‖ ‖β₀‖]
  have hnorm_β : ‖β‖ ≤ B := by
    have h1 : ‖β - β₀‖ < 1 := (dist_eq_norm β β₀ ▸ hd2).trans_le (min_le_left _ _)
    linarith [norm_sub_norm_le β β₀, le_max_right ‖α₀‖ ‖β₀‖]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x ↦ ?_)
    (half_lt_self hε)
  rw [Real.dist_eq, kernelDerivMap_apply, kernelDerivMap_apply]
  let d : ℝ := dist (α, β) (α₀, β₀)
  have hpt := abs_kernelDerivOp_sub_le
    (continuousOn_extend01 α) (continuousOn_extend01 α₀)
    (continuousOn_extend01 β) (continuousOn_extend01 β₀) hB
    (fun z hz ↦ (abs_extend01_le_norm α hz).trans hnorm_α)
    (fun z hz ↦ (abs_extend01_le_norm α₀ hz).trans
      (by dsimp [B]; linarith [le_max_left ‖α₀‖ ‖β₀‖]))
    (fun z hz ↦ (abs_extend01_le_norm β hz).trans hnorm_β)
    (fun z hz ↦ (abs_extend01_le_norm β₀ hz).trans
      (by dsimp [B]; linarith [le_max_right ‖α₀‖ ‖β₀‖]))
    (fun z hz ↦ (abs_extend01_sub_le_dist α α₀ hz).trans (le_max_left (dist α α₀) (dist β β₀)))
    (fun z hz ↦ (abs_extend01_sub_le_dist β β₀ hz).trans (le_max_right (dist α α₀) (dist β β₀)))
    x.2
  have hd_le : d ≤ ε / (2 * L) := hdist.le.trans (min_le_right _ _)
  have hle : d * L ≤ ε / 2 := by
    calc d * L ≤ (ε / (2 * L)) * L := mul_le_mul_of_nonneg_right hd_le hL.le
      _ = ε / 2 := by field_simp [hL.ne']
  have hd_eq : max (dist α α₀) (dist β β₀) = d := rfl
  rw [hd_eq] at hpt
  exact (hpt.trans_eq (by dsimp [L]; ring)).trans hle

end CompactInputAndContinuity

/-! ### 2. DeepONet Universal Approximation of the Backstepping Kernel (Theorems 2, 3, and 5) -/

section DeepONetKernelApprox

private lemma mem_Icc_of_mem_image_toEuclid1 {z : EuclideanSpace ℝ (Fin 1)}
    (hz : z ∈ toEuclid1 '' Set.Icc (0 : ℝ) 1) : z 0 ∈ Set.Icc (0 : ℝ) 1 ∧ toEuclid1 (z 0) = z := by
  rcases hz with ⟨t, ht, rfl⟩
  refine ⟨ht, ?_⟩
  ext i; fin_cases i; rfl

/-- **Section 3 Theorem 2 (`\label{theorem:DeepOnet}`, line 341)** specialized to $H_{M, K}$:
every continuous operator $G : C(H_{M, K}, C([0, 1], \mathbb{R}))$ is uniformly approximated within
$\varepsilon > 0$ by a single-hidden-layer `Real.tanh` DeepONet (`branch.length = 2`,
`trunk.length = 2`) for all sufficiently large sensor counts $m \ge m^*$ and latent widths
$p \ge p^*$. -/
theorem exists_deeponet_approx_lipBoundedSet01 (M K : ℝ)
    (G : C(lipBoundedSet01 M K, C(Set.Icc (0 : ℝ) 1, ℝ))) {ε : ℝ} (hε : 0 < ε) :
    ∃ mStar pStar : ℕ, ∀ m p : ℕ, mStar ≤ m → pStar ≤ p →
      ∃ (sensors : Fin m → Set.Icc (0 : ℝ) 1)
        (D : DeepOperator.DeepONet m 1 1 p),
        D.branch.length = 2 ∧ D.trunk.length = 2 ∧
        ∀ (α : lipBoundedSet01 M K) (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1),
          |G α ⟨x, hx⟩ - D.evalScalar Real.tanh
            (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
              (fun z ↦ extend01 α.1 (z 0)))
            (toEuclid1 x)| < ε := by
  let X : Set (EuclideanSpace ℝ (Fin 1)) := toEuclid1 '' Icc (0 : ℝ) 1
  have hX : IsCompact X := isCompact_Icc.image continuous_toEuclid1
  have h0X : toEuclid1 0 ∈ X := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  have hX_ne : X.Nonempty := ⟨toEuclid1 0, h0X⟩
  let toIcc : C(X, Icc (0 : ℝ) 1) :=
    ⟨fun z ↦ ⟨z.1 0, (mem_Icc_of_mem_image_toEuclid1 z.2).1⟩,
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_subtype_val).subtype_mk _⟩
  let toX : C(Icc (0 : ℝ) 1, X) :=
    ⟨fun x ↦ ⟨toEuclid1 x.1, ⟨x.1, x.2, rfl⟩⟩,
      (continuous_toEuclid1.comp continuous_subtype_val).subtype_mk _⟩
  let pullX : C(C(Icc (0 : ℝ) 1, ℝ), C(X, ℝ)) :=
    ⟨fun f ↦ f.comp toIcc, ContinuousMap.continuous_precomp toIcc⟩
  let pushX : C(C(X, ℝ), C(Icc (0 : ℝ) 1, ℝ)) :=
    ⟨fun f ↦ f.comp toX, ContinuousMap.continuous_precomp toX⟩
  have hpush_pull : ∀ f : C(Icc (0 : ℝ) 1, ℝ), pushX (pullX f) = f := fun f ↦ by
    ext x; rfl
  let U : Set C(X, ℝ) := pullX '' lipBoundedSet01 M K
  have hU : IsCompact U := (isCompact_lipBoundedSet01 M K).image pullX.continuous
  have hmem_H : ∀ u : U, pushX u.1 ∈ lipBoundedSet01 M K := by
    rintro ⟨_, ⟨α, hα, rfl⟩⟩; rwa [hpush_pull]
  let backU : C(U, lipBoundedSet01 M K) :=
    ⟨fun u ↦ ⟨pushX u.1, hmem_H u⟩,
      (pushX.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let G_X : C(U, C(X, ℝ)) := (pullX.comp G).comp backU
  obtain ⟨mStar, pStar, happrox⟩ :=
    DeepOperator.exists_deepONet_scalar_approx_compact hX hX_ne hX hU G_X
      (NeuralNetwork.contDiff_tanh (k := 0)).continuous NeuralNetwork.not_isPolynomialFun_tanh hε
  refine ⟨mStar, pStar, fun m p hm hp ↦ ?_⟩
  obtain ⟨sensors_X, D, hsens, hbr, htr, hD⟩ := happrox m p hm hp
  let sensors : Fin m → Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨sensors_X j 0, (mem_Icc_of_mem_image_toEuclid1 (hsens j)).1⟩
  refine ⟨sensors, D, hbr, htr, fun α x hx ↦ ?_⟩
  let u : U := ⟨pullX α.1, ⟨α.1, α.2, rfl⟩⟩
  let y : X := ⟨toEuclid1 x, ⟨x, hx, rfl⟩⟩
  have hG_eq : G_X u y = G α ⟨x, hx⟩ := by
    have hback : backU u = α := Subtype.ext (hpush_pull α.1)
    simp [G_X, hback, pullX, toIcc, y]
  have henc_eq :
      DeepOperator.scalarSensorEncode sensors_X
        (fun z ↦ @dite _ (z ∈ X) (Classical.propDecidable _)
          (fun hz ↦ u.1 ⟨z, hz⟩) (fun _ ↦ 0)) =
      DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
        (fun z ↦ extend01 α.1 (z 0)) := by
    ext j
    have hmem_j : sensors_X j ∈ X := hsens j
    simp only [DeepOperator.scalarSensorEncode_apply, hmem_j, ↓reduceDIte, toEuclid1_apply,
      extend01_coe]
    rfl
  rw [← hG_eq, ← henc_eq]
  exact hD u y

/-- **Section 6 Theorem 5 (`\label{theorem:NO_k_identifier}`, line 922)**: for every $M, K$ and
$\varepsilon > 0$, there exists a single-hidden-layer `Real.tanh` DeepONet uniformly approximating
$\mathcal{K}$ on $H_{M, K} \times [0, 1]$ within $\varepsilon$. -/
theorem exists_deeponet_approx_exactKernelOp (M K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m p : ℕ) (sensors : Fin m → Set.Icc (0 : ℝ) 1)
      (D : DeepOperator.DeepONet m 1 1 p),
      D.branch.length = 2 ∧ D.trunk.length = 2 ∧
      ∀ ⦃α : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
        ∀ x ∈ Set.Icc (0 : ℝ) 1,
          |exactKernelOp (extend01 α) x - D.evalScalar Real.tanh
            (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors j).1)
              (fun z ↦ extend01 α (z 0)))
            (toEuclid1 x)| < ε := by
  let G : C(lipBoundedSet01 M K, C(Icc (0 : ℝ) 1, ℝ)) :=
    ⟨fun α ↦ exactKernelMap α.1, continuous_exactKernelMap.comp continuous_subtype_val⟩
  obtain ⟨mStar, pStar, happrox⟩ := exists_deeponet_approx_lipBoundedSet01 M K G hε
  obtain ⟨sensors, D, hbr, htr, hD⟩ := happrox mStar pStar le_rfl le_rfl
  exact ⟨mStar, pStar, sensors, D, hbr, htr, fun α hα x hx ↦ hD ⟨α, hα⟩ x hx⟩

/-- Canonical two-channel extension of a pair $(\alpha, \alpha_1) \in C([0, 1], \mathbb{R})^2$ to
$\mathbb{R}^1 \to \mathbb{R}^2$ for `DeepOperator.sensorEncode`. -/
noncomputable def pairExtend01 (α α₁ : C(Set.Icc (0 : ℝ) 1, ℝ))
    (z : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![extend01 α (z 0), extend01 α₁ (z 0)]

/-- Definitional equation for `pairExtend01`. -/
theorem pairExtend01_def (α α₁ : C(Set.Icc (0 : ℝ) 1, ℝ)) (z : EuclideanSpace ℝ (Fin 1)) :
    pairExtend01 α α₁ z = WithLp.toLp 2 ![extend01 α (z 0), extend01 α₁ (z 0)] := by rfl

/-- **Section 3 Theorem 3 (`\label{theorem:NO_k}`, lines 397–405)**:
for every $M, K$ and $\varepsilon > 0$, there exist single-hidden-layer `Real.tanh` DeepONets
$(D_K, D_{K_1})$ uniformly approximating $\mathcal{K}$ and $\mathcal{K}_1$ on
$H_{M, K} \times H_{M, K} \times [0, 1]$ with combined pointwise error $< \varepsilon$. -/
theorem exists_deeponet_pair_approx_kernel_and_deriv (M K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m₁ p₁ m₂ p₂ : ℕ)
      (sensors₁ : Fin m₁ → Set.Icc (0 : ℝ) 1) (sensors₂ : Fin m₂ → Set.Icc (0 : ℝ) 1)
      (D_K : DeepOperator.DeepONet m₁ 1 1 p₁)
      (D_K1 : DeepOperator.DeepONet (m₂ * 2) 1 1 p₂),
      D_K.branch.length = 2 ∧ D_K.trunk.length = 2 ∧
      D_K1.branch.length = 2 ∧ D_K1.trunk.length = 2 ∧
      ∀ ⦃α : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α ∈ lipBoundedSet01 M K →
        ∀ ⦃α₁ : C(Set.Icc (0 : ℝ) 1, ℝ)⦄, α₁ ∈ lipBoundedSet01 M K →
          ∀ x ∈ Set.Icc (0 : ℝ) 1,
            |exactKernelOp (extend01 α) x - D_K.evalScalar Real.tanh
              (DeepOperator.scalarSensorEncode (fun j ↦ toEuclid1 (sensors₁ j).1)
                (fun z ↦ extend01 α (z 0)))
              (toEuclid1 x)| +
            |kernelDerivOp (extend01 α) (extend01 α₁) x - D_K1.evalScalar Real.tanh
              (DeepOperator.sensorEncode (fun j ↦ toEuclid1 (sensors₂ j).1)
                (pairExtend01 α α₁))
              (toEuclid1 x)| < ε := by
  obtain ⟨m₁, p₁, sensors₁, D_K, hbr₁, htr₁, hDK⟩ :=
    exists_deeponet_approx_exactKernelOp M K (half_pos hε)
  let X : Set (EuclideanSpace ℝ (Fin 1)) := toEuclid1 '' Icc (0 : ℝ) 1
  have hX : IsCompact X := isCompact_Icc.image continuous_toEuclid1
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  have hX_ne : X.Nonempty := ⟨toEuclid1 0, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
  let toIcc : C(X, Icc (0 : ℝ) 1) :=
    ⟨fun z ↦ ⟨z.1 0, (mem_Icc_of_mem_image_toEuclid1 z.2).1⟩,
      (((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).comp
        continuous_subtype_val).subtype_mk _⟩
  let toX : C(Icc (0 : ℝ) 1, X) :=
    ⟨fun x ↦ ⟨toEuclid1 x.1, ⟨x.1, x.2, rfl⟩⟩,
      (continuous_toEuclid1.comp continuous_subtype_val).subtype_mk _⟩
  let pairToVec : C(ℝ × ℝ, EuclideanSpace ℝ (Fin 2)) :=
    ⟨fun q ↦ WithLp.toLp 2 ![q.1, q.2],
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by fin_cases i <;> fun_prop)⟩
  let vecToPair : C(EuclideanSpace ℝ (Fin 2), ℝ × ℝ) :=
    ⟨fun v ↦ (v 0, v 1),
      ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 _)).prodMk
        ((continuous_apply 1).comp (PiLp.continuous_ofLp 2 _))⟩
  let liftPair : C(C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ),
      C(X, EuclideanSpace ℝ (Fin 2))) :=
    ⟨fun p ↦ pairToVec.comp ((p.1.comp toIcc).prodMk (p.2.comp toIcc)),
      ContinuousMap.continuous_of_continuous_uncurry _
        (pairToVec.continuous.comp
          ((continuous_eval.comp
            ((continuous_fst.comp continuous_fst).prodMk
              (toIcc.continuous.comp continuous_snd))).prodMk
            (continuous_eval.comp
              ((continuous_snd.comp continuous_fst).prodMk
                (toIcc.continuous.comp continuous_snd)))))⟩
  let dropPair : C(C(X, EuclideanSpace ℝ (Fin 2)),
      C(Icc (0 : ℝ) 1, ℝ) × C(Icc (0 : ℝ) 1, ℝ)) :=
    ⟨fun u ↦ ((ContinuousMap.fst.comp (vecToPair.comp u)).comp toX,
        (ContinuousMap.snd.comp (vecToPair.comp u)).comp toX),
      ((ContinuousMap.continuous_precomp toX).comp
        ((ContinuousMap.continuous_postcomp ContinuousMap.fst).comp
          (ContinuousMap.continuous_postcomp vecToPair))).prodMk
        ((ContinuousMap.continuous_precomp toX).comp
          ((ContinuousMap.continuous_postcomp ContinuousMap.snd).comp
            (ContinuousMap.continuous_postcomp vecToPair)))⟩
  have hdrop_lift : ∀ p, dropPair (liftPair p) = p := fun ⟨α, α₁⟩ ↦ by
    ext x <;> rfl
  let U₂ : Set C(X, EuclideanSpace ℝ (Fin 2)) :=
    liftPair '' (lipBoundedSet01 M K ×ˢ lipBoundedSet01 M K)
  have hU₂ : IsCompact U₂ :=
    (isCompact_lipBoundedSet01_prod M K).image liftPair.continuous
  have hmem_H2 : ∀ u : U₂, dropPair u.1 ∈ lipBoundedSet01 M K ×ˢ lipBoundedSet01 M K := by
    rintro ⟨_, ⟨p, hp, rfl⟩⟩; rwa [hdrop_lift]
  let toEuclidCM : C(ℝ, EuclideanSpace ℝ (Fin 1)) := ⟨toEuclid1, continuous_toEuclid1⟩
  let toEuclidMap : C(C(Icc (0 : ℝ) 1, ℝ), C(X, EuclideanSpace ℝ (Fin 1))) :=
    ⟨fun f ↦ toEuclidCM.comp (f.comp toIcc),
      (ContinuousMap.continuous_postcomp toEuclidCM).comp
        (ContinuousMap.continuous_precomp toIcc)⟩
  let G₂ : C(U₂, C(X, EuclideanSpace ℝ (Fin 1))) :=
    ⟨fun u ↦ toEuclidMap (kernelDerivMap (dropPair u.1)),
      toEuclidMap.continuous.comp
        (continuous_kernelDerivMap.comp (dropPair.continuous.comp continuous_subtype_val))⟩
  obtain ⟨m₂, p₂, happrox₂⟩ :=
    DeepOperator.exists_deepONet_approx_compact hX hX_ne hX hU₂ G₂
      (NeuralNetwork.contDiff_tanh (k := 0)).continuous NeuralNetwork.not_isPolynomialFun_tanh
      (half_pos hε)
  obtain ⟨sensors₂_X, D_K1, hsens₂, hbr₂, htr₂, hDK1⟩ := happrox₂ m₂ p₂ le_rfl le_rfl
  let sensors₂ : Fin m₂ → Icc (0 : ℝ) 1 :=
    fun j ↦ ⟨sensors₂_X j 0, (mem_Icc_of_mem_image_toEuclid1 (hsens₂ j)).1⟩
  refine ⟨m₁, p₁, m₂, p₂, sensors₁, sensors₂, D_K, D_K1, hbr₁, htr₁, hbr₂, htr₂,
    fun α hα α₁ hα₁ x hx ↦ ?_⟩
  let u : U₂ := ⟨liftPair (α, α₁), ⟨(α, α₁), ⟨hα, hα₁⟩, rfl⟩⟩
  let y : X := ⟨toEuclid1 x, ⟨x, hx, rfl⟩⟩
  have hG₂_eq : (G₂ u y) 0 = kernelDerivOp (extend01 α) (extend01 α₁) x := by
    have hdr : dropPair u.1 = (α, α₁) := hdrop_lift (α, α₁)
    simp [G₂, hdr, toEuclidMap, toEuclidCM, toIcc, y]
  have henc₂_eq :
      DeepOperator.sensorEncode sensors₂_X
        (fun z ↦ @dite _ (z ∈ X) (Classical.propDecidable _)
          (fun hz ↦ u.1 ⟨z, hz⟩) (fun _ ↦ 0)) =
      DeepOperator.sensorEncode (fun j ↦ toEuclid1 (sensors₂ j).1) (pairExtend01 α α₁) := by
    ext q
    rcases finProdFinEquiv.surjective q with ⟨⟨j, r⟩, rfl⟩
    have hmem_j : sensors₂_X j ∈ X := hsens₂ j
    have heq_j : toEuclid1 (sensors₂ j).1 = sensors₂_X j :=
      (mem_Icc_of_mem_image_toEuclid1 hmem_j).2
    rw [DeepOperator.sensorEncode_finProdFinEquiv, DeepOperator.sensorEncode_finProdFinEquiv,
      heq_j]
    simp only [hmem_j, ↓reduceDIte, pairExtend01_def]
    fin_cases r <;>
      simp [u, liftPair, pairToVec, toIcc, sensors₂, extend01_of_mem _ (sensors₂ j).2]
  have herr₂ : |kernelDerivOp (extend01 α) (extend01 α₁) x - D_K1.evalScalar Real.tanh
      (DeepOperator.sensorEncode (fun j ↦ toEuclid1 (sensors₂ j).1) (pairExtend01 α α₁))
      (toEuclid1 x)| < ε / 2 := by
    rw [← hG₂_eq, ← henc₂_eq, DeepOperator.DeepONet.evalScalar_eq_eval_zero]
    exact (PiLp.norm_apply_le _ (0 : Fin 1)).trans_lt (hDK1 u y)
  exact (add_lt_add (hDK hα x hx) herr₂).trans_eq (add_halves ε)

end DeepONetKernelApprox

/-! ### 3. Pointwise Parameter Projection Operator (`eq:proj_def`, lines 233–238, 519–530) -/

section ParameterProjection

/-- Pointwise parameter projection operator (`\label{eq:proj_def}`, line 233;
Smyshlyaev–Krstic 2010, Lemma 8.2), extended outside $[-B, B]$ via the standard outer boundary
condition $B \le |b| \land a b > 0$. -/
noncomputable def projOp (B a b : ℝ) : ℝ :=
  if B ≤ |b| ∧ 0 < a * b then 0 else a

/-- Definitional equation for `projOp`. -/
theorem projOp_def (B a b : ℝ) :
    projOp B a b = if B ≤ |b| ∧ 0 < a * b then 0 else a := by rfl

/-- On $[-B, B]$, `projOp B a b` coincides identically with the boundary-equality formula
`if |b| = B ∧ 0 < a * b then 0 else a`. -/
theorem projOp_eq_of_abs_le {B : ℝ} (a : ℝ) {b : ℝ} (hb : |b| ≤ B) :
    projOp B a b = if |b| = B ∧ 0 < a * b then 0 else a := by
  have heq : (B ≤ |b|) ↔ (|b| = B) := ⟨fun h ↦ le_antisymm hb h, fun h ↦ h.symm.le⟩
  simp [projOp_def, heq]

/-- Absolute-value bound `|projOp B a b| ≤ |a|`. -/
theorem abs_projOp_le (B a b : ℝ) : |projOp B a b| ≤ |a| := by
  rw [projOp_def]
  split_ifs
  · simp
  · exact le_rfl

/-- Squared magnitude bound $(\mathrm{Proj}_B(a, b))^2 \le a^2$ (`\label{eq:tau_square_ppty}`,
line 520). -/
theorem projOp_sq_le (B a b : ℝ) : (projOp B a b) ^ 2 ≤ a ^ 2 := by
  rw [projOp_def]
  split_ifs
  · simpa using sq_nonneg a
  · exact le_rfl

/-- `AEStronglyMeasurable` preservation for `projOp B (τ x) (b x)` on `[0, 1]`. -/
theorem aestronglyMeasurable_projOp (B : ℝ) {τ b : ℝ → ℝ}
    (hτ : AEStronglyMeasurable τ (volume.restrict (Icc (0 : ℝ) 1)))
    (hb : AEStronglyMeasurable b (volume.restrict (Icc (0 : ℝ) 1))) :
    AEStronglyMeasurable (fun x ↦ projOp B (τ x) (b x))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
  let τ' := hτ.mk τ
  let b' := hb.mk b
  have hτ_m : Measurable τ' := hτ.stronglyMeasurable_mk.measurable
  have hb_m : Measurable b' := hb.stronglyMeasurable_mk.measurable
  have hS : MeasurableSet {x : ℝ | B ≤ |b' x| ∧ 0 < τ' x * b' x} :=
    (measurableSet_le measurable_const (continuous_abs.measurable.comp hb_m)).inter
      (measurableSet_lt measurable_const (hτ_m.mul hb_m))
  have hmeas : Measurable (fun x ↦ projOp B (τ' x) (b' x)) := by
    have heq : (fun x ↦ projOp B (τ' x) (b' x)) =
        {x : ℝ | B ≤ |b' x| ∧ 0 < τ' x * b' x}ᶜ.indicator τ' := by
      ext x; by_cases hx : B ≤ |b' x| ∧ 0 < τ' x * b' x <;> simp [projOp_def, hx]
    rw [heq]
    exact hτ_m.indicator hS.compl
  refine ⟨fun x ↦ projOp B (τ' x) (b' x), hmeas.stronglyMeasurable, ?_⟩
  filter_upwards [hτ.ae_eq_mk, hb.ae_eq_mk] with x hxτ hxb
  simp [τ', b', hxτ, hxb]

/-- Parameter-error inner-product inequality
$-(\beta - b)\,\mathrm{Proj}_B(a, b) \le -(\beta - b)\,a$ (`\label{eq:tau_proj_inequality}`,
line 527). -/
theorem neg_sub_mul_projOp_le {B β a b : ℝ} (hβ : |β| ≤ B) :
    -(β - b) * projOp B a b ≤ -(β - b) * a := by
  rw [projOp_def]
  split_ifs with h
  · rcases h with ⟨hB_le, hab⟩
    rw [mul_zero]
    rcases abs_le.mp hβ with ⟨hβ_lo, hβ_hi⟩
    rcases le_or_gt 0 b with hb0 | hb0
    · have hb_ge : B ≤ b := by rwa [abs_of_nonneg hb0] at hB_le
      have ha_pos : 0 < a := pos_of_mul_pos_left hab hb0
      nlinarith
    · have hb_le : b ≤ -B := by
        rw [abs_of_neg hb0] at hB_le; linarith
      have ha_neg : a < 0 := neg_of_mul_pos_left hab hb0.le
      nlinarith
  · exact le_rfl

private lemma le_of_hasDerivWithinAt_nonpos_above {B : ℝ} {f f' : ℝ → ℝ}
    (hf0 : f 0 ≤ B)
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt f (f' t) (Ici (0 : ℝ)) t)
    (hbarrier : ∀ t ≥ 0, B < f t → f' t ≤ 0)
    {t : ℝ} (ht : 0 ≤ t) : f t ≤ B := by
  by_contra! hgt
  have ht_pos : 0 < t := lt_of_le_of_ne ht fun h ↦ by subst h; linarith
  have hf_cont : ContinuousOn f (Icc 0 t) := fun s hs ↦
    (hderiv s hs.1).continuousWithinAt.mono Icc_subset_Ici_self
  let S : Set ℝ := {s ∈ Icc 0 t | f s ≤ B}
  have h0S : (0 : ℝ) ∈ S := ⟨⟨le_rfl, ht⟩, hf0⟩
  have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  let tStar : ℝ := sSup S
  have htStar_nonneg : 0 ≤ tStar := le_csSup hS_bdd h0S
  have htStar_le : tStar ≤ t := csSup_le ⟨0, h0S⟩ fun s hs ↦ hs.1.2
  have hftStar : f tStar ≤ B := by
    by_contra! hft_gt
    have hcont_at := Metric.continuousWithinAt_iff.mp
      (hf_cont tStar ⟨htStar_nonneg, htStar_le⟩) (f tStar - B) (sub_pos.mpr hft_gt)
    obtain ⟨δ, hδ, hball⟩ := hcont_at
    have hub : ∀ s ∈ S, s ≤ tStar - min (δ / 2) (tStar / 2) := by
      intro s hs
      by_contra! hslt
      have hs_le : s ≤ tStar := le_csSup hS_bdd hs
      have hdist : dist s tStar < δ := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs_le)]
        linarith [min_le_left (δ / 2) (tStar / 2)]
      have hf_near := hball hs.1 hdist
      rw [Real.dist_eq] at hf_near
      linarith [(abs_lt.mp hf_near).1, hs.2]
    have hle := csSup_le ⟨0, h0S⟩ hub
    have htStar_pos : 0 < tStar := lt_of_le_of_ne htStar_nonneg fun h ↦ by
      rw [← h] at hft_gt; linarith
    linarith [lt_min (half_pos hδ) (half_pos htStar_pos)]
  have htStar_lt : tStar < t := lt_of_le_of_ne htStar_le fun h ↦ by
    rw [h] at hftStar; linarith
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f f' htStar_lt
    (hf_cont.mono (Icc_subset_Icc_left htStar_nonneg))
    (fun s hs ↦ (hderiv s (htStar_nonneg.trans hs.1.le)).hasDerivAt
      (Ici_mem_nhds (lt_of_le_of_lt htStar_nonneg hs.1)))
  have hc_not_S : c ∉ S := fun hcS ↦ (le_csSup hS_bdd hcS).not_gt hc.1
  have hfc_gt : B < f c := by
    by_contra! hle
    exact hc_not_S ⟨⟨htStar_nonneg.trans hc.1.le, hc.2.le⟩, hle⟩
  have hfc_nonpos : f' c ≤ 0 := hbarrier c (htStar_nonneg.trans hc.1.le) hfc_gt
  have hslope_pos : 0 < (f t - f tStar) / (t - tStar) :=
    div_pos (by linarith) (sub_pos.mpr htStar_lt)
  linarith

/-- Forward invariance of $[-B, B]$ under the projected parameter update law
$\dot b(t) = \mathrm{Proj}_B(a(t), b(t))$ on $[0, \infty)$ (`\label{eq-proj-invariance}`,
line 524). -/
theorem abs_le_of_hasDerivWithinAt_projOp {B : ℝ} {a b : ℝ → ℝ}
    (hB : 0 < B) (hb0 : |b 0| ≤ B)
    (hderiv : ∀ t ≥ 0, HasDerivWithinAt b (projOp B (a t) (b t)) (Ici (0 : ℝ)) t) :
    ∀ t ≥ 0, |b t| ≤ B := by
  intro t ht
  rcases abs_le.mp hb0 with ⟨hb0_lo, hb0_hi⟩
  refine abs_le.mpr ⟨?_, ?_⟩
  · have hneg := le_of_hasDerivWithinAt_nonpos_above (B := B) (f := fun s ↦ -b s)
      (f' := fun s ↦ -projOp B (a s) (b s)) (by linarith)
      (fun s hs ↦ (hderiv s hs).neg)
      (fun s _ hbs ↦ by
        have hb_neg : b s < -B := by linarith
        have hB_abs : B ≤ |b s| := by rw [abs_of_neg (by linarith)]; linarith
        rw [projOp_def]
        split_ifs with h
        · simp
        · push Not at h
          have h1 := h hB_abs
          have ha_nonneg : 0 ≤ a s := by
            by_contra! ha_neg
            exact h1.not_gt (mul_pos_of_neg_of_neg ha_neg (by linarith))
          linarith)
      ht
    linarith
  · exact le_of_hasDerivWithinAt_nonpos_above hb0_hi hderiv
      (fun s _ hbs ↦ by
        have hB_abs : B ≤ |b s| := by rw [abs_of_pos (hB.trans hbs)]; exact hbs.le
        rw [projOp_def]
        split_ifs with h
        · exact le_rfl
        · push Not at h
          have h1 := h hB_abs
          by_contra! ha_pos
          exact h1.not_gt (mul_pos ha_pos (hB.trans hbs)))
      ht

/-- Two-sided `HasDerivAt` specialization of `abs_le_of_hasDerivWithinAt_projOp`. -/
theorem abs_le_of_hasDerivAt_projOp {B : ℝ} {a b : ℝ → ℝ}
    (hB : 0 < B) (hb0 : |b 0| ≤ B)
    (hderiv : ∀ t ≥ 0, HasDerivAt b (projOp B (a t) (b t)) t) :
    ∀ t ≥ 0, |b t| ≤ B :=
  abs_le_of_hasDerivWithinAt_projOp hB hb0 fun t ht ↦ (hderiv t ht).hasDerivWithinAt

/-- Explicit escape counterexample justifying the outer condition $B \le |b|$ in `projOp`:
if the boundary-only formula `if |b| = B ∧ 0 < a * b then 0 else a` were used on all of
$\mathbb{R}$, then $b(t) = B + t^2$ with $a(t) = 2t$ would satisfy the projected ODE for all
$t \ge 0$ with $|b(0)| = B$ yet escape $[-B, B]$ at $t = 1$. -/
theorem exists_escape_of_boundary_only_proj {B : ℝ} (hB : 0 < B) :
    ∃ a b : ℝ → ℝ, |b 0| ≤ B ∧
      (∀ t ≥ 0, HasDerivAt b (if |b t| = B ∧ 0 < a t * b t then 0 else a t) t) ∧
      B < |b 1| := by
  refine ⟨fun t ↦ 2 * t, fun t ↦ B + t ^ 2, ?_, fun t ht ↦ ?_, ?_⟩
  · simp [abs_of_pos hB]
  · have hd : HasDerivAt (fun s : ℝ ↦ B + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t).const_add B
    have hrhs : (if |B + t ^ 2| = B ∧ 0 < (2 * t) * (B + t ^ 2) then 0 else 2 * t) = 2 * t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · simp
      · have hgt : B < |B + t ^ 2| := by
          rw [abs_of_pos (by positivity)]
          nlinarith [sq_pos_of_pos ht_pos]
        simp [hgt.ne']
    rwa [hrhs]
  · rw [abs_of_pos (by positivity)]
    linarith

end ParameterProjection

end Papers.arxiv_2401_07862

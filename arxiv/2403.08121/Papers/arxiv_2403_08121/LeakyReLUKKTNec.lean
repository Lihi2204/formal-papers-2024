module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Early
   Directional Convergence in Deep Homogeneous Neural Networks for Small Initializations",
   arXiv:2403.08121 (v3), https://arxiv.org/abs/2403.08121. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08121.LeakyReLUKKTNecTwo

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# General-Depth Off-Hyperplane Necessity Reduction for Leaky ReLU KKT (Theorem 3)

Off-hyperplane necessity reduction showing that for a non-zero rank-one Clarke KKT point of
`ffNCF (leakyReLU α)` in any depth `L = m + 2 ≥ 2`, the input row direction satisfies the reduced
NCF Clarke KKT subgradient inclusion away from sample kink hyperplanes, supporting Theorem 3 of
Akshay Kumar and Jarvis Haupt, *"Early Directional Convergence in Deep Homogeneous Neural Networks
for Small Initializations"*, `arXiv:2403.08121v3` (2025).

## Main declarations

- `off_hyperplane_row_mem_clarkeGradSubdiff`

## Source correspondence

- Necessity direction of Theorem 3(i) (`\label{L_layer_relu_ncf}`,
  `main.tex`, lines 285–301 and 1372–1435).

## Formalization Notes

None for the off-hyperplane reduction lemma in this module.
-/

public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Papers.arxiv_2403_08121

private abbrev ES (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Layer-0 Subdifferential Helpers and Piecewise-Linear Derivatives -/

private noncomputable def dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] : (H →L[ℝ] ℝ) →ₗ[ℝ] H :=
  (InnerProductSpace.toDual ℝ H).symm.toLinearMap

@[simp]
private lemma innerSL_dualSymm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (ξ : H →L[ℝ] ℝ) :
    innerSL ℝ (dualSymm ξ) = ξ := by
  ext w; exact InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (E := H) (y := ξ) (x := w)

private lemma dualSymm_innerSL_gen {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (G : H) : dualSymm (innerSL ℝ G) = G := ext_inner_right ℝ fun w ↦ by
  change innerSL ℝ (dualSymm (innerSL ℝ G)) w = ⟪G, w⟫_ℝ; rw [innerSL_dualSymm]; rfl

private lemma mat_add {L : ℕ} {dims : Fin (L + 1) → ℕ} (W₁ W₂ : FFWeights dims) (l : Fin L) :
    (W₁ + W₂).mat l = W₁.mat l + W₂.mat l := by ext r c; simp

private lemma mat_smul {L : ℕ} {dims : Fin (L + 1) → ℕ} (t : ℝ) (W : FFWeights dims) (l : Fin L) :
    (t • W).mat l = t • W.mat l := by ext r c; simp

private lemma mat_neg {L : ℕ} {dims : Fin (L + 1) → ℕ} (W : FFWeights dims) (l : Fin L) :
    (-W).mat l = -W.mat l := by ext r c; simp

private lemma leakyReLU_of_nonneg {α x : ℝ} (hx : 0 ≤ x) : leakyReLU α x = max 1 α * x := by
  rw [leakyReLU_apply, mul_comm]; simpa [mul_comm] using (mul_max_of_nonneg (1 : ℝ) α hx).symm

private lemma leakyReLU_of_nonpos {α x : ℝ} (hx : x ≤ 0) : leakyReLU α x = min 1 α * x := by
  rw [leakyReLU_apply, show max x (α * x) = -min (-x * 1) (-x * α) by
    simp [min_neg_neg, mul_comm], ← mul_min_of_nonneg (1 : ℝ) α (neg_nonneg.mpr hx)]; ring

private lemma iterate_leakyReLU_zero (α : ℝ) (q : ℕ) : (leakyReLU α)^[q] 0 = 0 := by
  induction q with
  | zero => rfl
  | succ q ih => rw [Function.iterate_succ_apply', ih, leakyReLU_zero_right]

private lemma continuous_ffWeights_mat {L : ℕ} {dims : Fin (L + 1) → ℕ} (l : Fin L)
    (r : Fin (dims l.succ)) (c : Fin (dims l.castSucc)) :
    Continuous (fun W : FFWeights dims ↦ W.mat l r c) := by
  let cleW := PiLp.continuousLinearEquiv 2 ℝ
    (fun l' : Fin L ↦ EuclideanSpace ℝ (Fin (dims l'.succ) × Fin (dims l'.castSucc)))
  let cleM := PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin (dims l.succ) × Fin (dims l.castSucc) ↦ ℝ)
  let clm : FFWeights dims →L[ℝ] ℝ := (ContinuousLinearMap.proj (r, c)).comp
    (cleM.toContinuousLinearMap.comp
      ((ContinuousLinearMap.proj l).comp cleW.toContinuousLinearMap))
  exact (show (fun W : FFWeights dims ↦ W.mat l r c) = clm from
    funext fun W ↦ FFWeights.mat_apply W l r c) ▸ clm.continuous

private lemma clarkeGradSubdiff_leakyReLU_bound (α z d : ℝ)
    (hd : d ∈ VariationalAnalysis.clarkeGradSubdiff (leakyReLU α) z) : |d| ≤ max 1 |α| := by
  have hlip : VariationalAnalysis.IsLocallyLipschitzWithAt (max 1 |α|) (leakyReLU α) z := by
    rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
    refine ⟨by positivity, Set.univ, Filter.univ_mem, fun x _ y _ ↦ ?_⟩
    rw [leakyReLU_apply, leakyReLU_apply]
    calc |max x (α * x) - max y (α * y)|
        ≤ max |x - y| |α * x - α * y| := abs_max_sub_max_le_max x (α * x) y (α * y)
      _ = max 1 |α| * |x - y| := by
          rw [← mul_sub, abs_mul, max_mul_of_nonneg 1 |α| (abs_nonneg _), one_mul]
      _ = max 1 |α| * ‖x - y‖ := by rw [Real.norm_eq_abs]
  simpa [Real.norm_eq_abs] using hlip.norm_le_of_mem_clarkeGradSubdiff hd

private lemma clarkeGradSubdiff_leakyReLU_pos {α z : ℝ} (hz : 0 < z) :
    VariationalAnalysis.clarkeGradSubdiff (leakyReLU α) z = {max 1 α} := by
  have hdiff : ∀ᶠ y in 𝓝 z, HasFDerivAt (leakyReLU α) (innerSL ℝ (max 1 α)) y := by
    filter_upwards [Ioi_mem_nhds hz] with y hy
    have hev : leakyReLU α =ᶠ[𝓝 y] fun t ↦ max 1 α * t :=
      Eventually.mono (Ioi_mem_nhds hy) fun t ht ↦ leakyReLU_of_nonneg ht.le
    exact ((((hasDerivAt_id y).const_mul (max 1 α)).hasFDerivAt).congr_fderiv
      (by ext; simp [mul_comm])).congr_of_eventuallyEq hev
  exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hdiff continuousAt_const

private lemma clarkeGradSubdiff_leakyReLU_neg {α z : ℝ} (hz : z < 0) :
    VariationalAnalysis.clarkeGradSubdiff (leakyReLU α) z = {min 1 α} := by
  have hdiff : ∀ᶠ y in 𝓝 z, HasFDerivAt (leakyReLU α) (innerSL ℝ (min 1 α)) y := by
    filter_upwards [Iio_mem_nhds hz] with y hy
    have hev : leakyReLU α =ᶠ[𝓝 y] fun t ↦ min 1 α * t :=
      Eventually.mono (Iio_mem_nhds hy) fun t ht ↦ leakyReLU_of_nonpos ht.le
    exact ((((hasDerivAt_id y).const_mul (min 1 α)).hasFDerivAt).congr_fderiv
      (by ext; simp [mul_comm])).congr_of_eventuallyEq hev
  exact HasFDerivAt.clarkeGradSubdiff_eq_singleton_of_continuousAt hdiff continuousAt_const

private noncomputable def rowExtractCLM {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) :
    (FFWeights dims →L[ℝ] ℝ) →L[ℝ] ES (dims 0) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦ WithLp.toLp 2 fun c : Fin (dims 0) ↦
        (dualSymm ξ).mat (0 : Fin (m + 1)).castSucc r₀
          (Fin.cast (congrArg dims (by simp)) c)
      map_add' := fun ξ₁ ξ₂ ↦ by
        ext c; change ((dualSymm (ξ₁ + ξ₂)).mat (0 : Fin (m + 1)).castSucc) r₀ _ = _
        rw [map_add, mat_add]; rfl
      map_smul' := fun r ξ ↦ by
        ext c; change ((dualSymm (r • ξ)).mat (0 : Fin (m + 1)).castSucc) r₀ _ = _
        rw [map_smul, mat_smul]; rfl }

private lemma rowExtractCLM_apply {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) (ξ : FFWeights dims →L[ℝ] ℝ)
    (c : Fin (dims 0)) : (rowExtractCLM r₀ ξ).ofLp c =
      (dualSymm ξ).mat (0 : Fin (m + 1)).castSucc r₀ (Fin.cast (congrArg dims (by simp)) c) :=
  rfl

private lemma rowExtractCLM_innerSL {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) (G : FFWeights dims) :
    rowExtractCLM r₀ (innerSL ℝ G) = WithLp.toLp 2 fun c : Fin (dims 0) ↦
      G.mat (0 : Fin (m + 1)).castSucc r₀ (Fin.cast (congrArg dims (by simp)) c) := by
  ext c; rw [rowExtractCLM_apply, dualSymm_innerSL_gen]

private lemma rowExtractCLM_fderiv {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → ES (dims 0)) (y : ES n) {W : FFWeights dims}
    (hW : DifferentiableAt ℝ (ffNCF σ X y) W)
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) :
    rowExtractCLM r₀ (fderiv ℝ (ffNCF σ X y) W) = WithLp.toLp 2 fun c : Fin (dims 0) ↦
      (gradient (ffNCF σ X y) W).mat (0 : Fin (m + 1)).castSucc r₀
        (Fin.cast (congrArg dims (by simp)) c) := by
  have hg : fderiv ℝ (ffNCF σ X y) W = innerSL ℝ (gradient (ffNCF σ X y) W) := by
    ext v; exact DFunLike.congr_fun (hasGradientAt_iff_hasFDerivAt.1 hW.hasGradientAt).fderiv v
  rw [hg, rowExtractCLM_innerSL]

private lemma differentiableAt_leakyReLU_ne_zero (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    DifferentiableAt ℝ (leakyReLU α) z := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact (((hasDerivAt_id z).const_mul (min 1 α)).congr_of_eventuallyEq
      (Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦
        leakyReLU_of_nonpos hs.le)).differentiableAt
  · exact (((hasDerivAt_id z).const_mul (max 1 α)).congr_of_eventuallyEq
      (Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦
        leakyReLU_of_nonneg hs.le)).differentiableAt

private lemma deriv_leakyReLU_ne_zero_val (α : ℝ) {z : ℝ} (hz : z ≠ 0) :
    deriv (leakyReLU α) z = if 0 < z then max 1 α else min 1 α := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · have hev : leakyReLU α =ᶠ[𝓝 z] fun s ↦ min 1 α * s :=
      Eventually.mono (Iio_mem_nhds hlt) fun s hs ↦ leakyReLU_of_nonpos hs.le
    have hd : HasDerivAt (fun s : ℝ ↦ min 1 α * s) (min 1 α) z := by
      simpa [mul_comm] using (hasDerivAt_id z).const_mul (min 1 α)
    rw [hev.deriv_eq, hd.deriv, ite_eq_right (not_lt.2 hlt.le)]
  · have hev : leakyReLU α =ᶠ[𝓝 z] fun s ↦ max 1 α * s :=
      Eventually.mono (Ioi_mem_nhds hgt) fun s hs ↦ leakyReLU_of_nonneg hs.le
    have hd : HasDerivAt (fun s : ℝ ↦ max 1 α * s) (max 1 α) z := by
      simpa [mul_comm] using (hasDerivAt_id z).const_mul (max 1 α)
    rw [hev.deriv_eq, hd.deriv, ite_eq_left hgt]

private lemma deriv_leakyReLU_pos_mul {α z : ℝ} (hz : z ≠ 0) {c : ℝ} (hc : 0 < c) :
    deriv (leakyReLU α) (c * z) = deriv (leakyReLU α) z := by
  rw [deriv_leakyReLU_ne_zero_val α (mul_ne_zero hc.ne' hz), deriv_leakyReLU_ne_zero_val α hz]
  simp [mul_pos_iff_of_pos_left hc]

private lemma iterate_leakyReLU_ne_zero_nec (α : ℝ) (q : ℕ) {s : ℝ} (hs : s ≠ 0)
    (hnot : ¬(α = 0 ∧ s < 0)) : (leakyReLU α)^[q] s ≠ 0 := by
  induction q generalizing s with
  | zero => simpa using hs
  | succ q ih =>
      rw [Function.iterate_succ_apply]
      have hs1 : leakyReLU α s ≠ 0 := by
        rcases lt_or_gt_of_ne hs with hlt | hgt
        · rw [leakyReLU_of_nonpos hlt.le]
          have hα : α ≠ 0 := fun h0 ↦ hnot ⟨h0, hlt⟩
          have hm : min 1 α ≠ 0 := fun hm0 ↦ by
            rcases min_cases (1 : ℝ) α with ⟨h, _⟩ | ⟨h, _⟩
            · linarith
            · exact hα (h.symm.trans hm0)
          exact mul_ne_zero hm hlt.ne
        · rw [leakyReLU_of_nonneg hgt.le]
          exact mul_ne_zero (lt_of_lt_of_le zero_lt_one (le_max_left 1 α)).ne' hgt.ne'
      have hnot1 : ¬(α = 0 ∧ leakyReLU α s < 0) := fun ⟨hα, hlt⟩ ↦ by
        rcases lt_or_gt_of_ne hs with hslt | hsgt
        · exact hnot ⟨hα, hslt⟩
        · rw [leakyReLU_of_nonneg hsgt.le, hα, max_eq_left zero_le_one, one_mul] at hlt; linarith
      exact ih hs1 hnot1

private lemma differentiableAt_iterate_leakyReLU_nec (α : ℝ) (k : ℕ) {t : ℝ} (ht : t ≠ 0)
    (hnt : ¬(α = 0 ∧ t < 0)) : DifferentiableAt ℝ ((leakyReLU α)^[k]) t := by
  induction k generalizing t with
  | zero => exact differentiableAt_id
  | succ k ihk =>
      have ht1 : leakyReLU α t ≠ 0 := by
        simpa using iterate_leakyReLU_ne_zero_nec α 1 ht hnt
      have hnt1 : ¬(α = 0 ∧ leakyReLU α t < 0) := fun ⟨hα, hlt⟩ ↦ by
        rcases lt_or_gt_of_ne ht with h1 | h2
        · exact hnt ⟨hα, h1⟩
        · rw [leakyReLU_of_nonneg h2.le, hα, max_eq_left zero_le_one, one_mul] at hlt; linarith
      rw [show (leakyReLU α)^[k + 1] = (leakyReLU α)^[k] ∘ leakyReLU α from
        funext fun u ↦ Function.iterate_succ_apply _ k u]
      exact (ihk ht1 hnt1).comp t (differentiableAt_leakyReLU_ne_zero α ht)

private lemma deriv_iterate_leakyReLU_succ_nec (α : ℝ) (q : ℕ) {s : ℝ} (hs : s ≠ 0)
    (hnot : ¬(α = 0 ∧ s < 0)) :
    deriv ((leakyReLU α)^[q]) (leakyReLU α s) * deriv (leakyReLU α) s =
      deriv ((leakyReLU α)^[q + 1]) s := by
  have hs1 : leakyReLU α s ≠ 0 := by simpa using iterate_leakyReLU_ne_zero_nec α 1 hs hnot
  have hnt1 : ¬(α = 0 ∧ leakyReLU α s < 0) := fun ⟨hα, hlt⟩ ↦ by
    rcases lt_or_gt_of_ne hs with h1 | h2
    · exact hnot ⟨hα, h1⟩
    · rw [leakyReLU_of_nonneg h2.le, hα, max_eq_left zero_le_one, one_mul] at hlt; linarith
  have h1 := (differentiableAt_leakyReLU_ne_zero α hs).hasDerivAt
  have hq := (differentiableAt_iterate_leakyReLU_nec α q hs1 hnt1).hasDerivAt
  have hcomp := hq.comp s h1
  rw [show (leakyReLU α)^[q] ∘ leakyReLU α = (leakyReLU α)^[q + 1] from
    funext fun u ↦ (Function.iterate_succ_apply _ q u).symm] at hcomp
  exact hcomp.deriv.symm

private lemma deriv_iterate_leakyReLU_mul_pos_nec (α : ℝ) (q : ℕ) {g s : ℝ} (hg : 0 < g)
    (hs : s ≠ 0) (hnot : ¬(α = 0 ∧ s < 0)) :
    deriv ((leakyReLU α)^[q]) (g * s) = deriv ((leakyReLU α)^[q]) s := by
  induction q generalizing s with
  | zero => simp
  | succ q ih =>
      have hsm : leakyReLU α (g * s) = g * leakyReLU α s := by
        rw [leakyReLU_apply, leakyReLU_apply, show α * (g * s) = g * (α * s) by ring,
          ← mul_max_of_nonneg s (α * s) hg.le]
      have hs1 : leakyReLU α s ≠ 0 := by simpa using iterate_leakyReLU_ne_zero_nec α 1 hs hnot
      have hnt1 : ¬(α = 0 ∧ leakyReLU α s < 0) := fun ⟨hα, hlt⟩ ↦ by
        rcases lt_or_gt_of_ne hs with h1 | h2
        · exact hnot ⟨hα, h1⟩
        · rw [leakyReLU_of_nonneg h2.le, hα, max_eq_left zero_le_one, one_mul] at hlt; linarith
      have hnotg : ¬(α = 0 ∧ g * s < 0) := fun ⟨hα, hlt⟩ ↦
        hnot ⟨hα, neg_of_mul_neg_right hlt hg.le⟩
      rw [← deriv_iterate_leakyReLU_succ_nec α q (mul_ne_zero hg.ne' hs) hnotg,
        ← deriv_iterate_leakyReLU_succ_nec α q hs hnot, hsm,
        ih hs1 hnt1, deriv_leakyReLU_pos_mul hs hg]

private lemma differentiableAt_reducedNCF_of_off_hyperplane {d n : ℕ} (α : ℝ) (numIter : ℕ)
    (X : Fin n → ES d) (y : ES n) {v : ES d} (hv : ∀ i : Fin n, X i ≠ 0 → ⟪v, X i⟫_ℝ ≠ 0) :
    DifferentiableAt ℝ (reducedNCF (leakyReLU α) numIter X y) v ∧
      ∀ c₀ : Fin d, (gradient (reducedNCF (leakyReLU α) numIter X y) v).ofLp c₀ =
        ∑ i : Fin n, y.ofLp i * deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ * (X i).ofLp c₀ := by
  let gVec : ES d := WithLp.toLp 2 fun c₀ ↦
    ∑ i : Fin n, y.ofLp i * deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ * (X i).ofLp c₀
  have hfd : HasFDerivAt (reducedNCF (leakyReLU α) numIter X y) (innerSL ℝ gVec) v := by
    rw [reducedNCF_def]
    have hsum : HasFDerivAt
        (fun u : ES d ↦ ∑ i : Fin n, y.ofLp i * (leakyReLU α)^[numIter] ⟪X i, u⟫_ℝ)
        (∑ i : Fin n,
          (y.ofLp i * deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ) • innerSL ℝ (X i)) v := by
      refine HasFDerivAt.fun_sum fun i _ ↦ ?_
      by_cases hXi : X i = 0
      · have h0 : (fun u : ES d ↦ (leakyReLU α)^[numIter] ⟪X i, u⟫_ℝ) = fun _ ↦ (0 : ℝ) := by
          ext u; simp [hXi, iterate_leakyReLU_zero]
        have hd0 : HasFDerivAt (fun u : ES d ↦ (leakyReLU α)^[numIter] ⟪X i, u⟫_ℝ)
            (0 : ES d →L[ℝ] ℝ) v := by rw [h0]; exact hasFDerivAt_const (0 : ℝ) v
        simpa [hXi] using hd0.const_mul (y.ofLp i)
      · have hiv : ⟪X i, v⟫_ℝ ≠ 0 := by rw [real_inner_comm]; exact hv i hXi
        have hd1 : HasDerivAt ((leakyReLU α)^[numIter])
            (deriv ((leakyReLU α)^[numIter]) ⟪X i, v⟫_ℝ) ⟪X i, v⟫_ℝ := by
          by_cases hnot : α = 0 ∧ ⟪X i, v⟫_ℝ < 0
          · rcases hnot with ⟨rfl, hlt⟩
            rcases numIter with _ | q
            · exact differentiableAt_id.hasDerivAt
            · have hev : (leakyReLU 0)^[q + 1] =ᶠ[𝓝 ⟪X i, v⟫_ℝ] fun _ ↦ (0 : ℝ) := by
                filter_upwards [Iio_mem_nhds hlt] with t ht
                rw [Function.iterate_succ_apply, leakyReLU_of_nonpos ht.le,
                  min_eq_right zero_le_one, zero_mul, iterate_leakyReLU_zero]
              rw [hev.deriv_eq, deriv_const]
              exact (hasDerivAt_const ⟪X i, v⟫_ℝ (0 : ℝ)).congr_of_eventuallyEq hev
          · exact (differentiableAt_iterate_leakyReLU_nec α numIter hiv hnot).hasDerivAt
        simpa [mul_smul] using
          (hd1.comp_hasFDerivAt v (innerSL ℝ (X i)).hasFDerivAt).const_mul (y.ofLp i)
    refine hsum.congr_fderiv ?_
    ext u
    simp only [sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, gVec]
    have hswap : (∑ c₀ : Fin d, u.ofLp c₀ *
          ∑ i : Fin n, y.ofLp i *
            deriv ((leakyReLU α)^[numIter]) (∑ c₁, v.ofLp c₁ * (X i).ofLp c₁) *
            (X i).ofLp c₀) =
        ∑ i : Fin n,
          y.ofLp i * deriv ((leakyReLU α)^[numIter]) (∑ c₁, v.ofLp c₁ * (X i).ofLp c₁) *
            ∑ c₀ : Fin d, u.ofLp c₀ * (X i).ofLp c₀ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun c₀ _ ↦ ?_; ring
    exact hswap.symm
  exact ⟨hfd.differentiableAt, fun c₀ ↦ by rw [(hasGradientAt_iff_hasFDerivAt.2 hfd).gradient]⟩

private noncomputable def layer0RowExtract {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) :
    Matrix (Fin (dims (0 : Fin (m + 1)).castSucc.succ))
      (Fin (dims (0 : Fin (m + 1)).castSucc.castSucc)) ℝ →ₗ[ℝ] ES (dims 0) where
  toFun M := WithLp.toLp 2 fun c ↦ M r₀ (Fin.cast (congrArg dims (by simp)) c)
  map_add' _ _ := by ext c; rfl
  map_smul' _ _ := by ext c; rfl

private lemma layer0RowExtract_vecOuter {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ))
    (u : ES (dims (0 : Fin (m + 1)).castSucc.succ))
    (v : ES (dims (0 : Fin (m + 1)).castSucc.castSucc)) (x : ES (dims 0))
    (hx : ∀ c : Fin (dims 0), v.ofLp (Fin.cast (congrArg dims (by simp)) c) = x.ofLp c) :
    layer0RowExtract r₀ (vecOuter u v) = u.ofLp r₀ • x := by
  ext c
  rw [show (layer0RowExtract r₀ (vecOuter u v)).ofLp c =
      vecOuter u v r₀ (Fin.cast (congrArg dims (by simp)) c) from rfl,
    vecOuter_apply, hx c, PiLp.smul_apply, smul_eq_mul]

private lemma fin_rev_ind {m : ℕ} (P : Fin (m + 2) → Prop)
    (hlast : P (Fin.last (m + 1))) (hstep : ∀ l : Fin (m + 1), P l.succ → P l.castSucc) :
    ∀ l : Fin (m + 2), P l := fun l ↦ by
  have hrec : ∀ k : ℕ, ∀ l' : Fin (m + 2), m + 1 - l'.1 = k → P l' := fun k ↦ by
    induction k with
    | zero =>
        intro l' hk
        have hl' : l' = Fin.last (m + 1) := Fin.ext (by have := l'.2; simp; omega)
        rw [hl']; exact hlast
    | succ k ih =>
        intro l' hk; have hl' : l'.1 < m + 1 := by omega
        have heq : l' = (⟨l'.1, hl'⟩ : Fin (m + 1)).castSucc := Fin.ext rfl
        rw [heq]; exact hstep ⟨l'.1, hl'⟩ (ih ⟨l'.1 + 1, by omega⟩ (by simp; omega))
  exact hrec (m + 1 - l.1) l rfl

private lemma hasDerivAt_comp_eq_inner_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {γ : ℝ → E} {v : E} {t₀ : ℝ}
    (hf : DifferentiableAt ℝ f (γ t₀)) (hγ : HasDerivAt γ v t₀) :
    HasDerivAt (fun t ↦ f (γ t)) ⟪gradient f (γ t₀), v⟫_ℝ t₀ :=
  ((hasGradientAt_iff_hasFDerivAt.mp hf.hasGradientAt).comp_hasDerivAt t₀ hγ).congr_deriv
    (by simp)

private noncomputable def embLayer0 {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ} :
    EuclideanSpace ℝ (Fin (dims (0 : Fin (m + 2)).succ) ×
        Fin (dims (0 : Fin (m + 2)).castSucc)) →L[ℝ] FFWeights dims :=
  LinearMap.toContinuousLinearMap
    { toFun := fun U ↦ FFWeights.ofMat fun s ↦ Matrix.of fun r c ↦
        if hs : s = 0 then
          U.ofLp (Fin.cast (congrArg (fun x : Fin (m + 2) ↦ dims x.succ) hs) r,
            Fin.cast (congrArg (fun x : Fin (m + 2) ↦ dims x.castSucc) hs) c)
        else 0
      map_add' := fun _ _ ↦ FFWeights.ext_mat fun _ ↦ by
        ext r c
        rw [mat_add, Matrix.add_apply, FFWeights.mat_ofMat, FFWeights.mat_ofMat,
          FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, Matrix.of_apply]
        split_ifs
        · rfl
        · simp
      map_smul' := fun _ _ ↦ FFWeights.ext_mat fun _ ↦ by
        ext r c
        rw [RingHom.id_apply, mat_smul, Matrix.smul_apply, FFWeights.mat_ofMat,
          FFWeights.mat_ofMat, Matrix.of_apply, Matrix.of_apply, smul_eq_mul]
        split_ifs
        · rfl
        · simp }

private lemma embLayer0_ofLp_zero {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (U : EuclideanSpace ℝ (Fin (dims (0 : Fin (m + 2)).succ) ×
      Fin (dims (0 : Fin (m + 2)).castSucc))) : (embLayer0 U).ofLp 0 = U := by
  ext ⟨r, c⟩; rw [← FFWeights.mat_apply]
  change (FFWeights.ofMat _).mat 0 r c = U.ofLp (r, c)
  rw [FFWeights.mat_ofMat, Matrix.of_apply, dite_eq_left rfl]; rfl

private lemma embLayer0_ofLp_ne {m : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (U : EuclideanSpace ℝ (Fin (dims (0 : Fin (m + 2)).succ) ×
      Fin (dims (0 : Fin (m + 2)).castSucc))) {s : Fin (m + 2)} (hs : s ≠ 0) :
    (embLayer0 U).ofLp s = 0 := by
  ext ⟨r, c⟩; rw [← FFWeights.mat_apply]; change (FFWeights.ofMat _).mat s r c = 0
  rw [FFWeights.mat_ofMat, Matrix.of_apply, dite_eq_right (fun h ↦ (hs h).elim)]

private lemma differentiableAt_layerSubdiff0 {m n : ℕ} (σ : ℝ → ℝ)
    {dims : Fin (m + 2 + 1) → ℕ} (X : Fin n → ES (dims 0)) (y : ES n)
    {W : FFWeights dims} (hW : DifferentiableAt ℝ (ffNCF σ X y) W) :
    DifferentiableAt ℝ (layerSubdiffMap σ X y W 0) (W.ofLp 0) := by
  have hmap_eq : layerSubdiffMap σ X y W 0 =
      fun U ↦ ffNCF σ X y (W + (embLayer0 U - embLayer0 (W.ofLp 0))) := by
    funext U; rw [layerSubdiffMap_apply]; congr 1; refine PiLp.ext fun s ↦ ?_
    change Function.update W.ofLp 0 U s =
      W.ofLp s + ((embLayer0 U).ofLp s - (embLayer0 (W.ofLp 0)).ofLp s)
    by_cases hs : s = 0
    · subst hs; rw [Function.update_self, embLayer0_ofLp_zero, embLayer0_ofLp_zero]; abel
    · rw [Function.update_of_ne hs, embLayer0_ofLp_ne U hs, embLayer0_ofLp_ne _ hs, sub_self,
        add_zero]
  rw [hmap_eq]
  have hW' : DifferentiableAt ℝ (ffNCF σ X y)
      (W + (embLayer0 (W.ofLp 0) - embLayer0 (W.ofLp 0))) := by simpa using hW
  exact hW'.comp (W.ofLp 0)
    ((differentiableAt_const _).add (embLayer0.differentiableAt.sub (differentiableAt_const _)))

private lemma grad_layerSubdiff0_eq_grad {m n : ℕ} (σ : ℝ → ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → ES (dims 0)) (y : ES n) {W : FFWeights dims}
    (hW : DifferentiableAt ℝ (ffNCF σ X y) W)
    (r₀ : Fin (dims (0 : Fin (m + 2)).succ)) (c : Fin (dims (0 : Fin (m + 2)).castSucc)) :
    (gradient (ffNCF σ X y) W).mat 0 r₀ c =
      (gradient (layerSubdiffMap σ X y W 0) (W.ofLp 0)).ofLp (r₀, c) := by
  let E0 : EuclideanSpace ℝ (Fin (dims (0 : Fin (m + 2)).succ) ×
      Fin (dims (0 : Fin (m + 2)).castSucc)) :=
    WithLp.toLp 2 fun rc ↦ if rc = (r₀, c) then (1 : ℝ) else 0
  let E_W : FFWeights dims := embLayer0 E0
  have hcurve (t : ℝ) : W + t • E_W =
      WithLp.toLp 2 (Function.update W.ofLp 0 (W.ofLp 0 + t • E0)) := by
    refine PiLp.ext fun s ↦ ?_
    change W.ofLp s + t • (embLayer0 E0).ofLp s = Function.update W.ofLp 0 (W.ofLp 0 + t • E0) s
    by_cases hs : s = 0
    · subst hs; rw [Function.update_self, embLayer0_ofLp_zero]
    · rw [Function.update_of_ne hs, embLayer0_ofLp_ne E0 hs, smul_zero, add_zero]
  have hderiv1 : HasDerivAt (fun t : ℝ ↦ ffNCF σ X y (W + t • E_W))
      ((gradient (ffNCF σ X y) W).mat 0 r₀ c) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ W + t • E_W) E_W 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const E_W).const_add W).congr_deriv (one_smul ℝ E_W)
    have hW0 : DifferentiableAt ℝ (ffNCF σ X y) (W + (0 : ℝ) • E_W) := by
      rw [zero_smul, add_zero]; exact hW
    refine (hasDerivAt_comp_eq_inner_gradient hW0 hline).congr_deriv ?_
    rw [PiLp.inner_apply, Finset.sum_eq_single (0 : Fin (m + 2))
      (fun s _ hs ↦ by rw [show E_W.ofLp s = 0 from embLayer0_ofLp_ne E0 hs, inner_zero_right])
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [show E_W.ofLp 0 = E0 from embLayer0_ofLp_zero E0,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (r₀, c)
        (fun rc _ hrc ↦ by
          change E0.ofLp rc * _ = 0; dsimp only [E0]; rw [WithLp.ofLp_toLp, ite_eq_right hrc]; simp)
        (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [zero_smul, add_zero]
    change E0.ofLp (r₀, c) * star ((gradient (ffNCF σ X y) W).ofLp 0).ofLp (r₀, c) = _
    dsimp only [E0]
    rw [WithLp.ofLp_toLp, ite_eq_left rfl, one_mul, star_trivial, FFWeights.mat_apply]
  have hderiv2 : HasDerivAt (fun t : ℝ ↦ ffNCF σ X y (W + t • E_W))
      ((gradient (layerSubdiffMap σ X y W 0) (W.ofLp 0)).ofLp (r₀, c)) 0 := by
    rw [show (fun t : ℝ ↦ ffNCF σ X y (W + t • E_W)) =
        fun t ↦ layerSubdiffMap σ X y W 0 (W.ofLp 0 + t • E0) from
      funext fun t ↦ by rw [hcurve t, layerSubdiffMap_apply]]
    have hline : HasDerivAt (fun t : ℝ ↦ W.ofLp 0 + t • E0) E0 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const E0).const_add (W.ofLp 0)).congr_deriv (one_smul ℝ E0)
    have hW0 : DifferentiableAt ℝ (layerSubdiffMap σ X y W 0) (W.ofLp 0 + (0 : ℝ) • E0) := by
      rw [zero_smul, add_zero]; exact differentiableAt_layerSubdiff0 σ X y hW
    refine (hasDerivAt_comp_eq_inner_gradient hW0 hline).congr_deriv ?_
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Finset.sum_eq_single (r₀, c)
      (fun rc _ hrc ↦ by
        change E0.ofLp rc * _ = 0; dsimp only [E0]; rw [WithLp.ofLp_toLp, ite_eq_right hrc]; simp)
      (fun h ↦ (h (Finset.mem_univ _)).elim)]
    rw [zero_smul, add_zero]; change E0.ofLp (r₀, c) * _ = _
    dsimp only [E0]; rw [WithLp.ofLp_toLp, ite_eq_left rfl, one_mul, star_trivial]
  exact hderiv1.unique hderiv2

/-! ### 2. Backward Sensitivity Limit and General-Depth Off-Hyperplane Reduction -/

private noncomputable def eStar {m n : ℕ} (α : ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (X : Fin n → ES (dims 0)) (y : ES n) (i : Fin n) :
    ∀ l : Fin (m + 2), ES (dims l.succ)
  | l =>
    if hl : l.1 < m + 1 then
      let l₀ : Fin (m + 1) := ⟨l.1, hl⟩
      let b0 : ES (dims 0) := b 0
      WithLp.toLp 2 fun r ↦
        if (a l₀).ofLp r = 0 then 0
        else deriv (leakyReLU α) (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b0, X i⟫_ℝ) *
          ∑ r' : Fin (dims l₀.succ.succ),
            (rankOneWeights a b wBar).mat l₀.succ r' r * (eStar α a b wBar X y i l₀.succ).ofLp r'
    else
      WithLp.toLp 2 fun _ ↦ y.ofLp i
termination_by l => m + 1 - l.1
decreasing_by change m + 1 - (l.1 + 1) < m + 1 - l.1; omega

private lemma eStar_last {m n : ℕ} (α : ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (X : Fin n → ES (dims 0)) (y : ES n) (i : Fin n) :
    eStar α a b wBar X y i (Fin.last (m + 1)) = WithLp.toLp 2 fun _ ↦ y.ofLp i := by
  rw [eStar]; simp

private lemma eStar_castSucc {m n : ℕ} (α : ℝ) {dims : Fin (m + 2 + 1) → ℕ}
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (X : Fin n → ES (dims 0)) (y : ES n) (i : Fin n)
    (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)) :
    (eStar α a b wBar X y i l.castSucc).ofLp r =
      let b0 : ES (dims 0) := b 0
      if (a l).ofLp r = 0 then 0
      else deriv (leakyReLU α) (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b0, X i⟫_ℝ) *
        ∑ r' : Fin (dims l.succ.succ),
          (rankOneWeights a b wBar).mat l.succ r' r *
            (eStar α a b wBar X y i l.succ).ofLp r' := by
  conv_lhs => rw [eStar]
  simp only [Fin.val_castSucc, Fin.isLt, ↓reduceDIte, WithLp.ofLp_toLp]

private lemma eStar_formula_aux {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ)
    (X : Fin n → ES (dims 0)) (y : ES n)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (hgam_pos : ∀ j : Fin m, 0 < gammaBar 1 a b wBar j.castSucc)
    (hls_pos : ∀ l : Fin (m + 1), 0 < lowerScale 1 a b wBar l)
    (hoff : ∀ i : Fin n, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0)
    (i : Fin n) (hXi : X i ≠ 0) (hnot : ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0)) :
    ∀ l : Fin (m + 1), ∀ r : Fin (dims l.castSucc.succ),
      (a l).ofLp r ≠ 0 →
      (eStar α a b wBar X y i l.castSucc).ofLp r =
        y.ofLp i * upperScale 1 a b wBar l *
          deriv ((leakyReLU α)^[m - l.1])
            (gammaBar 1 a b wBar l *
              leakyReLU α (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ)) *
          deriv (leakyReLU α) (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ) *
          (nextVec b wBar l).ofLp r := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  let P : Fin (m + 2) → Prop := fun l ↦
    ∀ l₀ : Fin (m + 1), l = l₀.castSucc → ∀ r : Fin (dims l₀.castSucc.succ),
      (a l₀).ofLp r ≠ 0 →
      (eStar α a b wBar X y i l₀.castSucc).ofLp r =
        y.ofLp i * upperScale 1 a b wBar l₀ *
          deriv ((leakyReLU α)^[m - l₀.1])
            (gammaBar 1 a b wBar l₀ *
              leakyReLU α (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ)) *
          deriv (leakyReLU α)
            (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ) *
          (nextVec b wBar l₀).ofLp r
  have hP : ∀ l : Fin (m + 2), P l := fin_rev_ind P
    (fun l₀ hl₀ ↦ by
      exfalso
      have := congrArg Fin.val hl₀
      simp only [Fin.val_last, Fin.val_castSucc] at this
      omega)
    fun l₀ ih l₁ hl₁ r har ↦ by
      have hl_eq : l₁ = l₀ := Fin.ext (by
        have := congrArg Fin.val hl₁
        simpa only [Fin.val_castSucc] using this.symm)
      subst hl_eq
      rw [eStar_castSucc α a b wBar X y i l₁ r]
      dsimp only
      rw [ite_eq_right har]
      refine l₁.lastCases (motive := fun l' ↦ ∀ ih' : P l'.succ,
          ∀ r' : Fin (dims l'.castSucc.succ), (a l').ofLp r' ≠ 0 →
          deriv (leakyReLU α) (lowerScale 1 a b wBar l' * (leakyReLU α)^[l'.1] ⟪b 0, X i⟫_ℝ) *
            (∑ r'' : Fin (dims l'.succ.succ),
              (rankOneWeights a b wBar).mat l'.succ r'' r' *
                (eStar α a b wBar X y i l'.succ).ofLp r'') =
          y.ofLp i * upperScale 1 a b wBar l' *
            deriv ((leakyReLU α)^[m - l'.1])
              (gammaBar 1 a b wBar l' *
                leakyReLU α (lowerScale 1 a b wBar l' * (leakyReLU α)^[l'.1] ⟪b 0, X i⟫_ℝ)) *
            deriv (leakyReLU α) (lowerScale 1 a b wBar l' * (leakyReLU α)^[l'.1] ⟪b 0, X i⟫_ℝ) *
            (nextVec b wBar l').ofLp r')
        (fun _ r' hr' ↦ by
          have hsum : (∑ r'' : Fin (dims (Fin.last m).succ.succ),
              (rankOneWeights a b wBar).mat (Fin.last m).succ r'' r' *
                (eStar α a b wBar X y i (Fin.last m).succ).ofLp r'') =
              wBar.ofLp r' * y.ofLp i := by
            have huniq : (Finset.univ : Finset (Fin (dims (Fin.last m).succ.succ))) =
                {⟨0, by simp [hOut]⟩} := by
              ext s; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              exact Fin.ext (Nat.lt_one_iff.1 (lt_of_lt_of_eq s.2 (by simpa using hOut)))
            rw [huniq, Finset.sum_singleton]
            change W₀.mat (Fin.last (m + 1)) ⟨0, by simp [hOut]⟩ r' *
                (eStar α a b wBar X y i (Fin.last (m + 1))).ofLp ⟨0, by simp [hOut]⟩ = _
            rw [eStar_last, show W₀ = rankOneWeights a b wBar from rfl,
              rankOneWeights_mat_last, Matrix.of_apply]
          rw [hsum, upperScale_last, Fin.val_last, Nat.sub_self, Function.iterate_zero,
            deriv_id, nextVec_last]; ring)
        (fun j ih' r' hr' ↦ by
          have hsum : (∑ r'' : Fin (dims j.castSucc.succ.succ),
              (rankOneWeights a b wBar).mat j.castSucc.succ r'' r' *
                (eStar α a b wBar X y i j.castSucc.succ).ofLp r'') =
              (b j.succ).ofLp r' *
                (y.ofLp i * upperScale 1 a b wBar j.succ *
                  deriv ((leakyReLU α)^[m - (j.succ).1])
                    (gammaBar 1 a b wBar j.succ *
                      leakyReLU α (lowerScale 1 a b wBar j.succ *
                        (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ)) *
                  deriv (leakyReLU α) (lowerScale 1 a b wBar j.succ *
                    (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ) *
                  gammaBar 1 a b wBar j.succ) := by
            have hterm (r'' : Fin (dims j.succ.castSucc.succ)) :
                (rankOneWeights a b wBar).mat j.succ.castSucc r'' r' *
                    (eStar α a b wBar X y i j.succ.castSucc).ofLp r'' =
                  (b j.succ).ofLp r' *
                    (y.ofLp i * upperScale 1 a b wBar j.succ *
                      deriv ((leakyReLU α)^[m - (j.succ).1])
                        (gammaBar 1 a b wBar j.succ *
                          leakyReLU α (lowerScale 1 a b wBar j.succ *
                            (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ)) *
                      deriv (leakyReLU α) (lowerScale 1 a b wBar j.succ *
                        (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ)) *
                    ((nextVec b wBar j.succ).ofLp r'' * (a j.succ).ofLp r'') := by
              rw [rankOneWeights_mat_castSucc, vecOuter_apply]
              by_cases har'' : (a j.succ).ofLp r'' = 0
              · rw [eStar_castSucc α a b wBar X y i j.succ r'']
                dsimp only
                rw [ite_eq_left har'', har'']; ring
              · have hj_eq : j.castSucc.succ = j.succ.castSucc := Fin.ext (by simp)
                rw [ih' j.succ hj_eq r'' har'']; ring
            change (∑ r'' : Fin (dims j.succ.castSucc.succ),
                (rankOneWeights a b wBar).mat j.succ.castSucc r'' r' *
                  (eStar α a b wBar X y i j.succ.castSucc).ofLp r'') = _
            simp_rw [hterm, ← Finset.mul_sum]
            have hgam_eq : (∑ r'' : Fin (dims j.succ.castSucc.succ),
                (nextVec b wBar j.succ).ofLp r'' * (a j.succ).ofLp r'') =
                gammaBar 1 a b wBar j.succ := by
              rw [gammaBar_def, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              refine Finset.sum_congr rfl fun r'' _ ↦ ?_
              simp [vecPow_ofLp, mul_comm]
            rw [hgam_eq]; ring
          rw [hsum, nextVec_castSucc, upperScale_castSucc]
          have hz_j1 : (leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ ≠ 0 :=
            iterate_leakyReLU_ne_zero_nec α (j.1 + 1) (hoff i hXi) hnot
          have hnot_j1 : ¬(α = 0 ∧ (leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ < 0) :=
            fun ⟨hα0, hlt⟩ ↦ by
              have hpos : 0 < ⟪b 0, X i⟫_ℝ :=
                (lt_or_gt_of_ne (hoff i hXi)).resolve_left fun h ↦ hnot ⟨hα0, h⟩
              have h0 : (leakyReLU 0)^[j.1 + 1] ⟪b 0, X i⟫_ℝ = ⟪b 0, X i⟫_ℝ := by
                induction j.1 + 1 with
                | zero => rfl
                | succ k ihk =>
                    rw [Function.iterate_succ_apply', ihk, leakyReLU_of_nonneg hpos.le,
                      max_eq_left zero_le_one, one_mul]
              rw [hα0] at hlt; linarith
          have hd_lhs : deriv (leakyReLU α)
                (lowerScale 1 a b wBar j.succ * (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ) =
              deriv (leakyReLU α) ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ) := by
            simpa [Fin.val_succ] using
              deriv_leakyReLU_pos_mul hz_j1 (hls_pos j.succ)
          have hd_mid : deriv ((leakyReLU α)^[m - (j.succ).1])
                (gammaBar 1 a b wBar j.succ *
                  leakyReLU α (lowerScale 1 a b wBar j.succ *
                    (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ)) *
              deriv (leakyReLU α)
                (lowerScale 1 a b wBar j.succ * (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ) =
              deriv ((leakyReLU α)^[m - j.castSucc.1])
                (gammaBar 1 a b wBar j.castSucc *
                  leakyReLU α (lowerScale 1 a b wBar j.castSucc *
                    (leakyReLU α)^[j.castSucc.1] ⟪b 0, X i⟫_ℝ)) := by
            have hls_out : leakyReLU α (lowerScale 1 a b wBar j.succ *
                  (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ) =
                lowerScale 1 a b wBar j.succ *
                  leakyReLU α ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ) := by
              rw [leakyReLU_apply, leakyReLU_apply,
                show α * (lowerScale 1 a b wBar j.succ *
                    (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ) =
                  lowerScale 1 a b wBar j.succ *
                    (α * (leakyReLU α)^[(j.succ).1] ⟪b 0, X i⟫_ℝ) by ring,
                ← mul_max_of_nonneg _ _ (hls_pos j.succ).le]
              simp [Fin.val_succ]
            have hs1 : leakyReLU α ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ) ≠ 0 := by
              simpa using iterate_leakyReLU_ne_zero_nec α 1 hz_j1 hnot_j1
            have hnot_next :
                ¬(α = 0 ∧ leakyReLU α ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ) < 0) :=
              fun ⟨hα0, hlt⟩ ↦ by
                have hpos : 0 < (leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ :=
                  (lt_or_gt_of_ne hz_j1).resolve_left fun h ↦ hnot_j1 ⟨hα0, h⟩
                subst hα0
                rw [leakyReLU_of_nonneg hpos.le, max_eq_left zero_le_one, one_mul] at hlt
                linarith
            have hr_eq : gammaBar 1 a b wBar j.castSucc *
                  leakyReLU α (lowerScale 1 a b wBar j.castSucc *
                    (leakyReLU α)^[j.castSucc.1] ⟪b 0, X i⟫_ℝ) =
                (gammaBar 1 a b wBar j.castSucc * lowerScale 1 a b wBar j.castSucc) *
                  ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ) := by
              rw [leakyReLU_apply,
                show α * (lowerScale 1 a b wBar j.castSucc *
                    (leakyReLU α)^[j.castSucc.1] ⟪b 0, X i⟫_ℝ) =
                  lowerScale 1 a b wBar j.castSucc *
                    (α * (leakyReLU α)^[j.castSucc.1] ⟪b 0, X i⟫_ℝ) by ring,
                ← mul_max_of_nonneg _ _ (hls_pos j.castSucc).le,
                show max ((leakyReLU α)^[j.castSucc.1] ⟪b 0, X i⟫_ℝ)
                    (α * (leakyReLU α)^[j.castSucc.1] ⟪b 0, X i⟫_ℝ) =
                  (leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ by
                    rw [← leakyReLU_apply, Fin.val_castSucc, Function.iterate_succ_apply']]
              ring
            rw [hls_out, ← mul_assoc, hr_eq,
              deriv_iterate_leakyReLU_mul_pos_nec α (m - j.castSucc.1)
                (mul_pos (hgam_pos j) (hls_pos j.castSucc)) hz_j1 hnot_j1]
            refine j.succ.lastCases (motive := fun l' ↦
                ∀ h_eq : l' = j.succ,
                deriv ((leakyReLU α)^[m - l'.1])
                  ((gammaBar 1 a b wBar l' * lowerScale 1 a b wBar l') *
                    leakyReLU α ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ)) *
                  deriv (leakyReLU α)
                    (lowerScale 1 a b wBar l' * (leakyReLU α)^[l'.1] ⟪b 0, X i⟫_ℝ) =
                deriv ((leakyReLU α)^[m - j.castSucc.1])
                  ((leakyReLU α)^[j.1 + 1] ⟪b 0, X i⟫_ℝ))
              (fun hlast ↦ by
                have hjm : j.1 + 1 = m := by
                  have := congrArg Fin.val hlast
                  simpa [Fin.val_last, Fin.val_succ] using this.symm
                have hm1 : m - (Fin.last m).1 = 0 := by simp
                have hm2 : m - j.castSucc.1 = 1 := by simp [Fin.val_castSucc]; omega
                rw [hm1, hm2, Function.iterate_zero, deriv_id, one_mul,
                  Function.iterate_one, hlast, hd_lhs])
              (fun k hk ↦ by
                have hk_pos : 0 < gammaBar 1 a b wBar k.castSucc *
                    lowerScale 1 a b wBar k.castSucc :=
                  mul_pos (hgam_pos k) (hls_pos k.castSucc)
                rw [deriv_iterate_leakyReLU_mul_pos_nec α (m - k.castSucc.1) hk_pos
                    hs1 hnot_next, hk, hd_lhs,
                  deriv_iterate_leakyReLU_succ_nec α (m - (j.succ).1) hz_j1 hnot_j1,
                  show m - (j.succ).1 + 1 = m - j.castSucc.1 by
                    simp only [Fin.val_succ, Fin.val_castSucc]; have := j.2; omega])
              rfl
          simp only [Fin.val_castSucc] at hd_mid ⊢
          linear_combination deriv (leakyReLU α)
              (lowerScale 1 a b wBar j.castSucc * (leakyReLU α)^[j.1] ⟪b 0, X i⟫_ℝ) *
            (y.ofLp i * upperScale 1 a b wBar j.succ * gammaBar 1 a b wBar j.succ *
              (b j.succ).ofLp r' * hd_mid))
        ih r har
  exact fun l r har ↦ hP l.castSucc l rfl r har

private lemma backprop_tendsto_eStar {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (X : Fin n → ES (dims 0)) (y : ES n)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l))
    (ha_norm : ∀ l : Fin (m + 1), 0 < ‖a l‖ ^ 2)
    (hls_pos : ∀ l : Fin (m + 1), 0 < lowerScale 1 a b wBar l)
    (hoff : ∀ i : Fin n, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0)
    (Wk : ℕ → FFWeights dims) (hWk_lim : Tendsto Wk atTop (𝓝 (rankOneWeights a b wBar)))
    (hpre_W₀ : ∀ (i : Fin n) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)),
      (ffPreAct (leakyReLU α) (rankOneWeights a b wBar) (X i) l.castSucc).ofLp r =
        (a l).ofLp r * (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ))
    (hcol_W₀_zero : ∀ (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)),
      (a l).ofLp r = 0 → ∀ (r' : Fin (dims l.succ.succ)),
        (rankOneWeights a b wBar).mat l.succ r' r = 0)
    (i : Fin n) (hXi : X i ≠ 0) (hnot : ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0)) :
    ∀ (l : Fin (m + 2)) (ε : ℝ), 0 < ε →
      ∀ᶠ k in atTop, ∀ e ∈ backpropVecSet (leakyReLU α) (Wk k) X y i l,
        ‖e - eStar α a b wBar X y i l‖ < ε := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  refine fin_rev_ind
    (fun l ↦ ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      ∀ e ∈ backpropVecSet (leakyReLU α) (Wk k) X y i l,
        ‖e - eStar α a b wBar X y i l‖ < ε)
    (fun ε hε ↦ by
      refine .of_forall fun k e he ↦ ?_
      rw [backpropVecSet_last, mem_singleton_iff] at he
      rw [he, eStar_last, sub_self, norm_zero]
      exact hε)
    (fun l₀ ih ε hε ↦ by
      let dStar : Fin (dims l₀.castSucc.succ) → ℝ := fun r ↦
        if (a l₀).ofLp r = 0 then 0
        else deriv (leakyReLU α)
          (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ)
      let K_d : ℝ := max 1 |α|
      have hK_d : 0 < K_d := lt_of_lt_of_le zero_lt_one (le_max_left 1 |α|)
      let N_r : ℕ := dims l₀.castSucc.succ
      let N_r' : ℕ := dims l₀.succ.succ
      let c_norm_star : ℝ := ‖eStar α a b wBar X y i l₀.succ‖ + 1
      have hc_pos : 0 < c_norm_star := by positivity
      let M_w : ℝ := (∑ r : Fin N_r, ∑ r' : Fin N_r', |W₀.mat l₀.succ r' r|) + 1
      let δ_e : ℝ := ε / (4 * (N_r + 1 : ℝ) * K_d * (M_w + 1))
      have hδ_e : 0 < δ_e := by positivity
      let δ_w : ℝ := ε / (4 * (N_r + 1 : ℝ) * (N_r' + 1 : ℝ) * K_d * c_norm_star)
      have hδ_w : 0 < δ_w := by positivity
      have hev_ih := ih (min δ_e 1) (lt_min hδ_e zero_lt_one)
      have hev_w : ∀ᶠ k in atTop, ∀ (r : Fin N_r) (r' : Fin N_r'),
          |(Wk k).mat l₀.succ r' r - W₀.mat l₀.succ r' r| < δ_w := by
        rw [eventually_all]; intro r
        rw [eventually_all]; intro r'
        have hlim := ((continuous_ffWeights_mat l₀.succ r' r).tendsto W₀).comp hWk_lim
        simpa [Real.dist_eq] using Metric.tendsto_atTop.1 hlim δ_w hδ_w
      have hev_d : ∀ᶠ k in atTop, ∀ r : Fin N_r, (a l₀).ofLp r ≠ 0 →
          ∀ d ∈ VariationalAnalysis.clarkeGradSubdiff (leakyReLU α)
            ((ffPreAct (leakyReLU α) (Wk k) (X i) l₀.castSucc).ofLp r),
            d = dStar r := by
        rw [eventually_all]; intro r
        by_cases har : (a l₀).ofLp r = 0
        · exact .of_forall fun _ h ↦ (h har).elim
        · have har_pos : 0 < (a l₀).ofLp r := lt_of_le_of_ne (vecNonneg_iff.1 (ha_nn l₀) r)
            (Ne.symm har)
          have hz_ne :
              lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ ≠ 0 :=
            mul_ne_zero (hls_pos l₀).ne'
              (iterate_leakyReLU_ne_zero_nec α l₀.1 (hoff i hXi) hnot)
          have hpre_ne : (ffPreAct (leakyReLU α) W₀ (X i) l₀.castSucc).ofLp r ≠ 0 := by
            rw [hpre_W₀ i l₀ r]; exact mul_ne_zero har_pos.ne' hz_ne
          have hcont : Continuous (fun W : FFWeights dims ↦
              (ffPreAct (leakyReLU α) W (X i) l₀.castSucc).ofLp r) :=
            (continuous_apply r).comp ((PiLp.continuous_ofLp 2 _).comp
              (locallyLipschitz_ffPreAct (locallyLipschitz_leakyReLU α) (X i)
                l₀.castSucc).continuous)
          have hlim := (hcont.tendsto W₀).comp hWk_lim
          rcases lt_or_gt_of_ne hpre_ne with hlt | hgt
          · have hev_lt : ∀ᶠ k in atTop,
                (ffPreAct (leakyReLU α) (Wk k) (X i) l₀.castSucc).ofLp r < 0 :=
              hlim.eventually (Iio_mem_nhds hlt)
            filter_upwards [hev_lt] with k hk _ d hd
            rw [clarkeGradSubdiff_leakyReLU_neg hk, mem_singleton_iff] at hd
            have hz_lt :
                lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ < 0 := by
              rw [hpre_W₀ i l₀ r] at hlt; exact neg_of_mul_neg_right hlt har_pos.le
            dsimp only [dStar]; rw [ite_eq_right har, deriv_leakyReLU_ne_zero_val α hz_ne,
              ite_eq_right (not_lt.2 hz_lt.le), hd]
          · have hev_gt : ∀ᶠ k in atTop,
                0 < (ffPreAct (leakyReLU α) (Wk k) (X i) l₀.castSucc).ofLp r :=
              hlim.eventually (Ioi_mem_nhds hgt)
            filter_upwards [hev_gt] with k hk _ d hd
            rw [clarkeGradSubdiff_leakyReLU_pos hk, mem_singleton_iff] at hd
            have hz_gt :
                0 < lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ := by
              rw [hpre_W₀ i l₀ r] at hgt; exact pos_of_mul_pos_right hgt har_pos.le
            dsimp only [dStar]; rw [ite_eq_right har, deriv_leakyReLU_ne_zero_val α hz_ne,
              ite_eq_left hz_gt, hd]
      filter_upwards [hev_ih, hev_w, hev_d] with k hk_ih hk_w hk_d e he
      rw [backpropVecSet_castSucc] at he
      obtain ⟨A, hA, eNext, heNext, rfl⟩ := he
      rw [mem_actDiagSet_iff] at hA
      obtain ⟨d, hd_mem, rfl⟩ := hA
      have heNext_bd := hk_ih eNext heNext
      have heNext_norm : ‖eNext‖ ≤ c_norm_star := by
        have := norm_sub_norm_le eNext (eStar α a b wBar X y i l₀.succ)
        linarith [le_of_lt (lt_of_lt_of_le heNext_bd (min_le_right δ_e 1))]
      have hcoord (r : Fin N_r) :
          |(matVec (Matrix.diagonal d) (matVec ((Wk k).mat l₀.succ)ᵀ eNext)).ofLp r -
            (eStar α a b wBar X y i l₀.castSucc).ofLp r| < ε / (N_r + 1 : ℝ) := by
        rw [matVec_ofLp, Matrix.mulVec_diagonal, matVec_ofLp, Matrix.mulVec, dotProduct,
          eStar_castSucc α a b wBar X y i l₀ r]
        dsimp only
        have hcol_diff :
            |(∑ r' : Fin N_r', (Wk k).mat l₀.succ r' r * eNext.ofLp r') -
              (∑ r' : Fin N_r', W₀.mat l₀.succ r' r *
                (eStar α a b wBar X y i l₀.succ).ofLp r')| ≤
              (∑ r' : Fin N_r', |(Wk k).mat l₀.succ r' r - W₀.mat l₀.succ r' r| *
                |eNext.ofLp r'|) +
              (∑ r' : Fin N_r', |W₀.mat l₀.succ r' r| *
                |eNext.ofLp r' - (eStar α a b wBar X y i l₀.succ).ofLp r'|) := by
          rw [← Finset.sum_sub_distrib]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun r' _ ↦ ?_
          change |(Wk k).mat l₀.succ r' r * eNext.ofLp r' -
              W₀.mat l₀.succ r' r * (eStar α a b wBar X y i l₀.succ).ofLp r'| ≤ _
          calc |(Wk k).mat l₀.succ r' r * eNext.ofLp r' -
                  W₀.mat l₀.succ r' r * (eStar α a b wBar X y i l₀.succ).ofLp r'|
              = |((Wk k).mat l₀.succ r' r - W₀.mat l₀.succ r' r) * eNext.ofLp r' +
                  W₀.mat l₀.succ r' r *
                    (eNext.ofLp r' - (eStar α a b wBar X y i l₀.succ).ofLp r')| := by
                  congr 1; ring
            _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
        have hterm1 : (∑ r' : Fin N_r', |(Wk k).mat l₀.succ r' r - W₀.mat l₀.succ r' r| *
            |eNext.ofLp r'|) ≤ (N_r' : ℝ) * (δ_w * c_norm_star) := by
          calc ∑ r' : Fin N_r', |(Wk k).mat l₀.succ r' r - W₀.mat l₀.succ r' r| *
                |eNext.ofLp r'|
              ≤ ∑ _r' : Fin N_r', δ_w * c_norm_star := Finset.sum_le_sum fun r' _ ↦
                  mul_le_mul (hk_w r r').le
                    (by simpa [Real.norm_eq_abs] using
                      (PiLp.norm_apply_le eNext r').trans heNext_norm)
                    (abs_nonneg _) hδ_w.le
            _ = (N_r' : ℝ) * (δ_w * c_norm_star) := by simp [N_r']
        have hterm2 : (∑ r' : Fin N_r', |W₀.mat l₀.succ r' r| *
            |eNext.ofLp r' - (eStar α a b wBar X y i l₀.succ).ofLp r'|) ≤
            (∑ r' : Fin N_r', |W₀.mat l₀.succ r' r|) * δ_e := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun r' _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using
            (PiLp.norm_apply_le (eNext - eStar α a b wBar X y i l₀.succ) r').trans
              (lt_of_lt_of_le heNext_bd (min_le_left δ_e 1)).le
        have h_w_sum_le : (∑ r' : Fin N_r', |W₀.mat l₀.succ r' r|) ≤ M_w := by
          have h1 : (∑ r' : Fin N_r', |W₀.mat l₀.succ r' r|) ≤
              ∑ r'' : Fin N_r, ∑ r' : Fin N_r', |W₀.mat l₀.succ r' r''| :=
            Finset.single_le_sum
              (f := fun r'' : Fin N_r ↦ ∑ r' : Fin N_r', |W₀.mat l₀.succ r' r''|)
              (fun r'' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ r)
          linarith
        have hsum_bd : |(∑ r' : Fin N_r', (Wk k).mat l₀.succ r' r * eNext.ofLp r') -
            (∑ r' : Fin N_r', W₀.mat l₀.succ r' r *
              (eStar α a b wBar X y i l₀.succ).ofLp r')| < ε / (2 * (N_r + 1 : ℝ) * K_d) := by
          have h1 : (N_r' : ℝ) * (δ_w * c_norm_star) <
              ε / (2 * (N_r + 1 : ℝ) * K_d) * (1 / 2) := by
            have hc1 : (N_r' : ℝ) < (N_r' + 1 : ℝ) := by linarith
            have hp1 : 0 < δ_w * c_norm_star := mul_pos hδ_w hc_pos
            have heq1 : (N_r' + 1 : ℝ) * (δ_w * c_norm_star) =
                ε / (2 * (N_r + 1 : ℝ) * K_d) * (1 / 2) := by
              dsimp only [δ_w]
              have hne1 : (N_r + 1 : ℝ) ≠ 0 := by positivity
              have hne2 : (N_r' + 1 : ℝ) ≠ 0 := by positivity
              rw [show 4 * (N_r + 1 : ℝ) * (N_r' + 1 : ℝ) * K_d * c_norm_star =
                  (N_r' + 1 : ℝ) * c_norm_star * ((2 * (N_r + 1 : ℝ) * K_d) * 2) by ring]
              field_simp [hne1, hne2, hK_d.ne', hc_pos.ne']
            exact (mul_lt_mul_of_pos_right hc1 hp1).trans_eq heq1
          have h2 : M_w * δ_e < ε / (2 * (N_r + 1 : ℝ) * K_d) * (1 / 2) := by
            have hM1 : M_w < M_w + 1 := by linarith
            have hMp : (0 : ℝ) < M_w + 1 := by
              have : 0 ≤ M_w := by dsimp only [M_w]; positivity
              linarith
            have heq2 : (M_w + 1) * δ_e = ε / (2 * (N_r + 1 : ℝ) * K_d) * (1 / 2) := by
              dsimp only [δ_e]
              have hne1 : (N_r + 1 : ℝ) ≠ 0 := by positivity
              rw [show 4 * (N_r + 1 : ℝ) * K_d * (M_w + 1) =
                  (M_w + 1) * ((2 * (N_r + 1 : ℝ) * K_d) * 2) by ring]
              field_simp [hne1, hK_d.ne', hMp.ne']
            exact (mul_lt_mul_of_pos_right hM1 hδ_e).trans_eq heq2
          have h2' : (∑ r' : Fin N_r', |W₀.mat l₀.succ r' r|) * δ_e ≤ M_w * δ_e :=
            mul_le_mul_of_nonneg_right h_w_sum_le hδ_e.le
          linarith [hcol_diff, hterm1, hterm2, h2']
        have hd_bd : |d r| ≤ K_d := clarkeGradSubdiff_leakyReLU_bound α _ _ (hd_mem r)
        by_cases har : (a l₀).ofLp r = 0
        · rw [ite_eq_left har, sub_zero, abs_mul]
          have h0_sum : (∑ r' : Fin N_r', W₀.mat l₀.succ r' r *
              (eStar α a b wBar X y i l₀.succ).ofLp r') = 0 :=
            Finset.sum_eq_zero fun r' _ ↦ by rw [hcol_W₀_zero l₀ r har r', zero_mul]
          rw [h0_sum, sub_zero] at hsum_bd
          calc |d r| * |∑ r' : Fin N_r', (Wk k).mat l₀.succ r' r * eNext.ofLp r'|
              ≤ K_d * (ε / (2 * (N_r + 1 : ℝ) * K_d)) :=
                mul_le_mul hd_bd hsum_bd.le (abs_nonneg _) hK_d.le
            _ = ε / (2 * (N_r + 1 : ℝ)) := by field_simp [hK_d.ne']
            _ < ε / (N_r + 1 : ℝ) := by
                rw [div_lt_div_iff_of_pos_left hε (by positivity) (by positivity)]; linarith
        · rw [ite_eq_right har, hk_d r har (d r) (hd_mem r)]
          dsimp only [dStar]; rw [ite_eq_right har]
          change |deriv (leakyReLU α)
                (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ) *
              (∑ r' : Fin N_r', ((Wk k).mat l₀.succ)ᵀ r r' * eNext.ofLp r') -
              deriv (leakyReLU α)
                (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ) *
                (∑ r' : Fin N_r', W₀.mat l₀.succ r' r *
                  (eStar α a b wBar X y i l₀.succ).ofLp r')| < _
          rw [← mul_sub, abs_mul]
          have hd_star_bd : |deriv (leakyReLU α)
                (lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ)| ≤ K_d := by
            have hz_ne : lowerScale 1 a b wBar l₀ * (leakyReLU α)^[l₀.1] ⟪b 0, X i⟫_ℝ ≠ 0 :=
              mul_ne_zero (hls_pos l₀).ne'
                (iterate_leakyReLU_ne_zero_nec α l₀.1 (hoff i hXi) hnot)
            rw [deriv_leakyReLU_ne_zero_val α hz_ne]
            split_ifs
            · rcases max_choice (1 : ℝ) α with h | h <;> rw [h]
              · simp [K_d]
              · simp [K_d]
            · rcases min_choice (1 : ℝ) α with h | h <;> rw [h]
              · simp [K_d]
              · simp [K_d]
          calc |deriv (leakyReLU α) _| *
                |(∑ r' : Fin N_r', (Wk k).mat l₀.succ r' r * eNext.ofLp r') -
                  (∑ r' : Fin N_r', W₀.mat l₀.succ r' r *
                    (eStar α a b wBar X y i l₀.succ).ofLp r')|
              ≤ K_d * (ε / (2 * (N_r + 1 : ℝ) * K_d)) :=
                mul_le_mul hd_star_bd hsum_bd.le (abs_nonneg _) hK_d.le
            _ = ε / (2 * (N_r + 1 : ℝ)) := by field_simp [hK_d.ne']
            _ < ε / (N_r + 1 : ℝ) := by
                rw [div_lt_div_iff_of_pos_left hε (by positivity) (by positivity)]; linarith
      calc ‖matVec (Matrix.diagonal d) (matVec ((Wk k).mat l₀.succ)ᵀ eNext) -
              eStar α a b wBar X y i l₀.castSucc‖
          ≤ ∑ r : Fin N_r,
              |(matVec (Matrix.diagonal d) (matVec ((Wk k).mat l₀.succ)ᵀ eNext)).ofLp r -
                (eStar α a b wBar X y i l₀.castSucc).ofLp r| := by
            have hdec : matVec (Matrix.diagonal d) (matVec ((Wk k).mat l₀.succ)ᵀ eNext) -
                  eStar α a b wBar X y i l₀.castSucc =
                ∑ r : Fin N_r,
                  ((matVec (Matrix.diagonal d) (matVec ((Wk k).mat l₀.succ)ᵀ eNext)).ofLp r -
                    (eStar α a b wBar X y i l₀.castSucc).ofLp r) •
                    EuclideanSpace.single r (1 : ℝ) := by
              ext r; simp [Pi.single_apply]
            rw [hdec]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
            rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
        _ < ∑ _r : Fin N_r, ε / (N_r + 1 : ℝ) := by
            rcases Nat.eq_zero_or_pos N_r with h0 | hpos
            · exfalso
              have := ha_norm l₀
              have h_zero : a l₀ = 0 := by
                ext r; exact absurd (h0 ▸ r.2 : r.1 < 0) (Nat.not_lt_zero _)
              rw [h_zero, norm_zero, zero_pow two_ne_zero] at this
              exact lt_irrefl 0 this
            · exact Finset.sum_lt_sum (fun r _ ↦ (hcoord r).le)
                ⟨⟨0, hpos⟩, Finset.mem_univ _, hcoord _⟩
        _ = (N_r : ℝ) * (ε / (N_r + 1 : ℝ)) := by simp [N_r]
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            linarith)

private lemma target_eq_eStar_sum {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (X : Fin n → ES (dims 0)) (y : ES n)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) (hr₀_pos : 0 < (a 0).ofLp r₀)
    (hgam_pos : ∀ j : Fin m, 0 < gammaBar 1 a b wBar j.castSucc)
    (hoff : ∀ i : Fin n, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0)
    (heStar_formula : ∀ (i : Fin n), X i ≠ 0 → ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0) →
      ∀ (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)), (a l).ofLp r ≠ 0 →
        (eStar α a b wBar X y i l.castSucc).ofLp r =
          y.ofLp i * upperScale 1 a b wBar l *
            deriv ((leakyReLU α)^[m - l.1])
              (gammaBar 1 a b wBar l *
                leakyReLU α (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ)) *
            deriv (leakyReLU α)
              (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ) *
            (nextVec b wBar l).ofLp r)
    (hgrad_b0 : ∀ c₀ : Fin (dims 0),
      (gradient (reducedNCF (leakyReLU α) (m + 1) X y) (b 0)).ofLp c₀ =
        ∑ i : Fin n, y.ofLp i * deriv ((leakyReLU α)^[m + 1]) ⟪X i, b 0⟫_ℝ * (X i).ofLp c₀) :
    (upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r₀) •
        gradient (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) =
      ∑ i : Fin n,
        if X i = 0 then (0 : ES (dims 0))
        else if α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0 then (0 : ES (dims 0))
        else (eStar α a b wBar X y i 0).ofLp r₀ • X i := by
  let C₀ : ℝ := upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r₀
  let b0 : ES (dims 0) := b 0
  ext c₀
  change C₀ * (gradient (reducedNCF (leakyReLU α) (m + 1) X y) b0).ofLp c₀ =
    (∑ i : Fin n, if X i = 0 then (0 : ES (dims 0))
      else if α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0 then (0 : ES (dims 0))
      else (eStar α a b wBar X y i 0).ofLp r₀ • X i).ofLp c₀
  rw [hgrad_b0 c₀, Finset.mul_sum]
  have hsum_ofLp : ∀ (s : Finset (Fin n)) (f : Fin n → ES (dims 0)),
      (∑ i ∈ s, f i).ofLp c₀ = ∑ i ∈ s, (f i).ofLp c₀ := fun s f ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  rw [hsum_ofLp Finset.univ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hXi : X i = 0
  · simp [hXi]
  · by_cases hnot : α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0
    · rcases hnot with ⟨rfl, hlt⟩
      rw [ite_eq_right hXi, ite_eq_left ⟨rfl, hlt⟩, PiLp.zero_apply]
      have hxi_lt : ⟪X i, b0⟫_ℝ < 0 := by rw [real_inner_comm]; exact hlt
      have hev_0 : (leakyReLU 0)^[m + 1] =ᶠ[𝓝 ⟪X i, b0⟫_ℝ] fun _ ↦ (0 : ℝ) := by
        filter_upwards [Iio_mem_nhds hxi_lt] with t ht
        rw [Function.iterate_succ_apply, leakyReLU_of_nonpos ht.le,
          min_eq_right zero_le_one, zero_mul, iterate_leakyReLU_zero]
      rw [hev_0.deriv_eq, deriv_const]; ring
    · rw [ite_eq_right hXi, ite_eq_right hnot, PiLp.smul_apply, smul_eq_mul]
      change _ = (eStar α a b wBar X y i (0 : Fin (m + 1)).castSucc).ofLp r₀ * (X i).ofLp c₀
      rw [heStar_formula i hXi hnot 0 r₀ hr₀_pos.ne', lowerScale_zero, Fin.val_zero,
        Nat.sub_zero, Function.iterate_zero, id_eq, one_mul]
      have hmid : deriv ((leakyReLU α)^[m]) (gammaBar 1 a b wBar 0 * leakyReLU α ⟪b 0, X i⟫_ℝ) *
          deriv (leakyReLU α) ⟪b 0, X i⟫_ℝ = deriv ((leakyReLU α)^[m + 1]) ⟪X i, b0⟫_ℝ := by
        have hcomm : ⟪b 0, X i⟫_ℝ = ⟪X i, b0⟫_ℝ := real_inner_comm (X i) b0
        rcases eq_or_ne m 0 with rfl | hm
        · simp [hcomm]
        · let j0 : Fin m := ⟨0, Nat.pos_of_ne_zero hm⟩
          have hs1 : leakyReLU α ⟪b 0, X i⟫_ℝ ≠ 0 := by
            simpa using iterate_leakyReLU_ne_zero_nec α 1 (hoff i hXi) hnot
          have hnt1 : ¬(α = 0 ∧ leakyReLU α ⟪b 0, X i⟫_ℝ < 0) := fun ⟨hα0, hlt⟩ ↦ by
            have hpos : 0 < ⟪b 0, X i⟫_ℝ :=
              (lt_or_gt_of_ne (hoff i hXi)).resolve_left fun h ↦ hnot ⟨hα0, h⟩
            rw [hα0, leakyReLU_of_nonneg hpos.le, max_eq_left zero_le_one, one_mul] at hlt
            linarith
          have hgam0_eq : gammaBar 1 a b wBar 0 = gammaBar 1 a b wBar j0.castSucc :=
            congrArg (gammaBar 1 a b wBar) (Fin.ext rfl)
          rw [hgam0_eq, deriv_iterate_leakyReLU_mul_pos_nec α m (hgam_pos j0) hs1 hnt1,
            deriv_iterate_leakyReLU_succ_nec α m (hoff i hXi) hnot]
          exact congrArg (deriv ((leakyReLU α)^[m + 1])) hcomm
      change C₀ * (y.ofLp i * deriv ((leakyReLU α)^[m + 1]) ⟪X i, b0⟫_ℝ * (X i).ofLp c₀) =
        y.ofLp i * upperScale 1 a b wBar 0 *
          deriv ((leakyReLU α)^[m]) (gammaBar 1 a b wBar 0 * leakyReLU α ⟪b 0, X i⟫_ℝ) *
          deriv (leakyReLU α) ⟪b 0, X i⟫_ℝ * (nextVec b wBar 0).ofLp r₀ * (X i).ofLp c₀
      rw [← hmid]; dsimp only [C₀]; ring

private lemma rowExtract_mem_convexHull {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (X : Fin n → ES (dims 0)) (y : ES n) (W : FFWeights dims)
    (hW : DifferentiableAt ℝ (ffNCF (leakyReLU α) X y) W)
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) :
    rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) W) ∈
      convexHull ℝ {v : ES (dims 0) | ∃ e : Fin n → ES (dims (0 : Fin (m + 1)).castSucc.succ),
        (∀ i : Fin n, e i ∈ backpropVecSet (leakyReLU α) W X y i (0 : Fin (m + 1)).castSucc) ∧
        v = ∑ i : Fin n, (e i).ofLp r₀ • X i} := by
  let l0 : Fin (m + 2) := (0 : Fin (m + 1)).castSucc
  have hlayer_mem : gradient (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0) ∈
      VariationalAnalysis.clarkeGradSubdiff
        (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0) := by
    have hdiff0 : DifferentiableAt ℝ (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0) :=
      differentiableAt_layerSubdiff0 (leakyReLU α) X y hW
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
    have hfd0 : innerSL ℝ (gradient (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0)) =
        fderiv ℝ (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0) := by
      ext v; exact (DFunLike.congr_fun
        (hasGradientAt_iff_hasFDerivAt.1 hdiff0.hasGradientAt).fderiv v).symm
    rw [hfd0]
    exact VariationalAnalysis.bouligandJacobian_subset_clarkeSubdiff _ _
      (VariationalAnalysis.fderiv_mem_bouligandJacobian hdiff0)
  have hsub_ch :=
    lemma_gd_nn_convexHull (locallyLipschitz_leakyReLU α) X y W l0 ⟨_, hlayer_mem, rfl⟩
  have hrow_eq_grad : rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) W) =
      layer0RowExtract r₀
        (layerToMat (gradient (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0))) := by
    rw [rowExtractCLM_fderiv (leakyReLU α) X y hW r₀]
    refine PiLp.ext fun c ↦ ?_
    let c' : Fin (dims (0 : Fin (m + 2)).castSucc) := Fin.cast (congrArg dims (by simp)) c
    exact (grad_layerSubdiff0_eq_grad (leakyReLU α) X y hW r₀ c').trans
      (layerToMat_apply _ r₀ c').symm
  rw [hrow_eq_grad]
  have himg : layer0RowExtract r₀
        (layerToMat (gradient (layerSubdiffMap (leakyReLU α) X y W l0) (W.ofLp l0))) ∈
      layer0RowExtract r₀ '' convexHull ℝ
        {G : Matrix (Fin (dims l0.succ)) (Fin (dims l0.castSucc)) ℝ |
          ∃ e : Fin n → ES (dims l0.succ),
            (∀ i : Fin n, e i ∈ backpropVecSet (leakyReLU α) W X y i l0) ∧
            G = ∑ i : Fin n, vecOuter (e i) (ffHiddenAct (leakyReLU α) W (X i) l0.castSucc)} :=
    ⟨_, hsub_ch, rfl⟩
  rw [LinearMap.image_convexHull] at himg
  refine convexHull_mono ?_ himg
  rintro _ ⟨G, ⟨e, he, rfl⟩, rfl⟩
  refine ⟨e, he, ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ layer0RowExtract_vecOuter r₀ (e i) _ (X i) fun c ↦ ?_
  have h0eq : (0 : Fin (m + 1)).castSucc.castSucc = (0 : Fin (m + 2 + 1)) := Fin.ext rfl
  have hact0 : ffHiddenAct (leakyReLU α) W (X i) 0 = X i := ffHiddenAct_zero _ _ _
  have : ∀ (k : Fin (m + 2 + 1)) (hk : k = 0) (c' : Fin (dims k)) (hc : c'.1 = c.1),
      (ffHiddenAct (leakyReLU α) W (X i) k).ofLp c' = (X i).ofLp c := by
    rintro _ rfl c' hc; rw [hact0]; exact congrArg (X i).ofLp (Fin.ext hc)
  exact this (0 : Fin (m + 1)).castSucc.castSucc h0eq _ rfl

private noncomputable def sampleLimitVec {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (X : Fin n → ES (dims 0)) (y : ES n)
    (r₀ : Fin (dims (0 : Fin (m + 2)).succ)) (i : Fin n) : ES (dims 0) :=
  if X i = 0 then 0
  else if α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0 then 0
  else (eStar α a b wBar X y i 0).ofLp r₀ • X i

private lemma rowExtract_sample_bound_dead {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (X : Fin n → ES (dims 0)) (y : ES n)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (r₀ : Fin (dims (0 : Fin (m + 2)).succ)) (hr₀_pos : 0 < (a 0).ofLp r₀)
    (Wk : ℕ → FFWeights dims) (hWk_lim : Tendsto Wk atTop (𝓝 (rankOneWeights a b wBar)))
    (hpre_W₀ : ∀ (i : Fin n) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)),
      (ffPreAct (leakyReLU 0) (rankOneWeights a b wBar) (X i) l.castSucc).ofLp r =
        (a l).ofLp r * (lowerScale 1 a b wBar l * (leakyReLU 0)^[l.1] ⟪b 0, X i⟫_ℝ))
    {i : Fin n} (hXi : X i ≠ 0) (hlt : ⟪b 0, X i⟫_ℝ < 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ e ∈ backpropVecSet (leakyReLU 0) (Wk k) X y i 0,
      ‖e.ofLp r₀ • X i - sampleLimitVec 0 a b wBar X y r₀ i‖ < ε / (n + 1 : ℝ) := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  have hcont : Continuous (fun W : FFWeights dims ↦
      (ffPreAct (leakyReLU 0) W (X i) (0 : Fin (m + 1)).castSucc).ofLp r₀) :=
    (continuous_apply r₀).comp ((PiLp.continuous_ofLp 2 _).comp
      (locallyLipschitz_ffPreAct (locallyLipschitz_leakyReLU 0) (X i)
        (0 : Fin (m + 1)).castSucc).continuous)
  have hW₀_lt :
      (ffPreAct (leakyReLU 0) W₀ (X i) (0 : Fin (m + 1)).castSucc).ofLp r₀ < 0 := by
    rw [hpre_W₀ i 0 r₀, lowerScale_zero, Fin.val_zero, Function.iterate_zero, id_eq, one_mul]
    exact mul_neg_of_pos_of_neg hr₀_pos hlt
  filter_upwards [((hcont.tendsto W₀).comp hWk_lim).eventually (Iio_mem_nhds hW₀_lt)]
    with k hk e he
  change e ∈ backpropVecSet (leakyReLU 0) (Wk k) X y i (0 : Fin (m + 1)).castSucc at he
  rw [backpropVecSet_castSucc] at he
  obtain ⟨A, hA, eNext, _, rfl⟩ := he
  rw [mem_actDiagSet_iff] at hA
  obtain ⟨d, hd_mem, rfl⟩ := hA
  let r₀' : Fin (dims (0 : Fin (m + 1)).castSucc.succ) := r₀
  have hd0 : d r₀' = 0 := by
    have hdr := hd_mem r₀'
    have hlt_k : (ffPreAct (leakyReLU 0) (Wk k) (X i)
        (0 : Fin (m + 1)).castSucc).ofLp r₀' < 0 := hk
    rw [clarkeGradSubdiff_leakyReLU_neg hlt_k, mem_singleton_iff] at hdr
    simpa using hdr
  have hzero_coord :
      (matVec (Matrix.diagonal d) (matVec ((Wk k).mat (0 : Fin (m + 1)).succ)ᵀ eNext)).ofLp
        r₀ = 0 := by
    change (matVec (Matrix.diagonal d)
      (matVec ((Wk k).mat (0 : Fin (m + 1)).succ)ᵀ eNext)).ofLp r₀' = 0
    rw [matVec_ofLp, Matrix.mulVec_diagonal, hd0, zero_mul]
  rw [sampleLimitVec, ite_eq_right hXi, ite_eq_left ⟨rfl, hlt⟩, hzero_coord, zero_smul,
    sub_self, norm_zero]
  positivity

private lemma rowExtract_sample_bound {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (X : Fin n → ES (dims 0)) (y : ES n)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (r₀ : Fin (dims (0 : Fin (m + 2)).succ)) (hr₀_pos : 0 < (a 0).ofLp r₀)
    (Wk : ℕ → FFWeights dims) (hWk_lim : Tendsto Wk atTop (𝓝 (rankOneWeights a b wBar)))
    (hpre_W₀ : ∀ (i : Fin n) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)),
      (ffPreAct (leakyReLU α) (rankOneWeights a b wBar) (X i) l.castSucc).ofLp r =
        (a l).ofLp r * (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ))
    (hback_conv : ∀ (i : Fin n), X i ≠ 0 → ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0) →
      ∀ (l : Fin (m + 2)) (ε : ℝ), 0 < ε →
        ∀ᶠ k in atTop, ∀ e ∈ backpropVecSet (leakyReLU α) (Wk k) X y i l,
          ‖e - eStar α a b wBar X y i l‖ < ε)
    {ε : ℝ} (hε : 0 < ε) (i : Fin n) :
    ∀ᶠ k in atTop, ∀ e ∈ backpropVecSet (leakyReLU α) (Wk k) X y i 0,
      ‖e.ofLp r₀ • X i - sampleLimitVec α a b wBar X y r₀ i‖ < ε / (n + 1 : ℝ) := by
  by_cases hXi : X i = 0
  · refine .of_forall fun k e _ ↦ ?_
    rw [sampleLimitVec, ite_eq_left hXi, hXi, smul_zero, sub_self, norm_zero]; positivity
  · by_cases hnot : α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0
    · rcases hnot with ⟨rfl, hlt⟩
      exact rowExtract_sample_bound_dead X y a b wBar r₀ hr₀_pos Wk hWk_lim hpre_W₀ hXi hlt hε
    · have hev := hback_conv i hXi hnot (0 : Fin (m + 2))
        (ε / ((n + 1 : ℝ) * (‖X i‖ + 1))) (by positivity)
      filter_upwards [hev] with k hk e he
      rw [sampleLimitVec, ite_eq_right hXi, ite_eq_right hnot, ← sub_smul, norm_smul,
        Real.norm_eq_abs]
      have hbd : |e.ofLp r₀ - (eStar α a b wBar X y i 0).ofLp r₀| <
          ε / ((n + 1 : ℝ) * (‖X i‖ + 1)) := by
        change ‖(e - eStar α a b wBar X y i 0).ofLp r₀‖ < _
        exact (PiLp.norm_apply_le (e - eStar α a b wBar X y i 0) r₀).trans_lt (hk e he)
      calc |e.ofLp r₀ - (eStar α a b wBar X y i 0).ofLp r₀| * ‖X i‖
          ≤ |e.ofLp r₀ - (eStar α a b wBar X y i 0).ofLp r₀| * (‖X i‖ + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
        _ < (ε / ((n + 1 : ℝ) * (‖X i‖ + 1))) * (‖X i‖ + 1) :=
            mul_lt_mul_of_pos_right hbd (by positivity)
        _ = ε / (n + 1 : ℝ) := by field_simp [show ‖X i‖ + 1 ≠ 0 by positivity]

private lemma norm_sum_rowExtract_lt {d n : ℕ} {e_r : Fin n → ℝ} {X : Fin n → ES d}
    {limVec : Fin n → ES d} {ε : ℝ} (hε : 0 < ε)
    (hbd : ∀ i : Fin n, ‖e_r i • X i - limVec i‖ < ε / (n + 1 : ℝ)) :
    ‖∑ i : Fin n, e_r i • X i - ∑ i : Fin n, limVec i‖ < ε := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans_lt ?_
  calc ∑ i : Fin n, ‖e_r i • X i - limVec i‖
      ≤ ∑ _i : Fin n, ε / (n + 1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hbd i).le
    _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
    _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; linarith

private lemma eventually_all_fin_sample {n : ℕ} (P : Fin n → ℕ → Prop)
    (hP : ∀ i : Fin n, ∀ᶠ k in atTop, P i k) :
    ∀ᶠ k in atTop, ∀ i : Fin n, P i k := by
  choose N hN using fun i ↦ eventually_atTop.1 (hP i)
  refine eventually_atTop.2 ⟨Finset.univ.sup N, fun k hk i ↦ hN i k ?_⟩
  exact (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hk

private lemma rowExtract_fderiv_tendsto_target {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ} (α : ℝ)
    (X : Fin n → ES (dims 0)) (y : ES n)
    (a : ∀ l : Fin (m + 1), ES (dims l.castSucc.succ))
    (b : ∀ l : Fin (m + 1), ES (dims l.castSucc.castSucc))
    (wBar : ES (dims (Fin.last m).castSucc.succ))
    (r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ)) (hr₀_pos : 0 < (a 0).ofLp r₀)
    (hgam_pos : ∀ j : Fin m, 0 < gammaBar 1 a b wBar j.castSucc)
    (hoff : ∀ i : Fin n, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0)
    (Wk : ℕ → FFWeights dims) (hWk_lim : Tendsto Wk atTop (𝓝 (rankOneWeights a b wBar)))
    (hWk_diff : ∀ k : ℕ, DifferentiableAt ℝ (ffNCF (leakyReLU α) X y) (Wk k))
    (hpre_W₀ : ∀ (i : Fin n) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)),
      (ffPreAct (leakyReLU α) (rankOneWeights a b wBar) (X i) l.castSucc).ofLp r =
        (a l).ofLp r * (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ))
    (heStar_formula : ∀ (i : Fin n), X i ≠ 0 → ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0) →
      ∀ (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)), (a l).ofLp r ≠ 0 →
        (eStar α a b wBar X y i l.castSucc).ofLp r =
          y.ofLp i * upperScale 1 a b wBar l *
            deriv ((leakyReLU α)^[m - l.1])
              (gammaBar 1 a b wBar l *
                leakyReLU α (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ)) *
            deriv (leakyReLU α)
              (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ) *
            (nextVec b wBar l).ofLp r)
    (hback_conv : ∀ (i : Fin n), X i ≠ 0 → ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0) →
      ∀ (l : Fin (m + 2)) (ε : ℝ), 0 < ε →
        ∀ᶠ k in atTop, ∀ e ∈ backpropVecSet (leakyReLU α) (Wk k) X y i l,
          ‖e - eStar α a b wBar X y i l‖ < ε)
    (hgrad_b0 : ∀ c₀ : Fin (dims 0),
      (gradient (reducedNCF (leakyReLU α) (m + 1) X y) (b 0)).ofLp c₀ =
        ∑ i : Fin n, y.ofLp i * deriv ((leakyReLU α)^[m + 1]) ⟪X i, b 0⟫_ℝ * (X i).ofLp c₀) :
    Tendsto (fun k ↦ rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) (Wk k))) atTop
      (𝓝 ((upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r₀) •
        gradient (reducedNCF (leakyReLU α) (m + 1) X y) (b 0))) := by
  let limVec : Fin n → ES (dims 0) := sampleLimitVec α a b wBar X y r₀
  let limSum : ES (dims 0) := ∑ i : Fin n, limVec i
  have htarg : (upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r₀) •
      gradient (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) = limSum :=
    target_eq_eStar_sum α X y a b wBar r₀ hr₀_pos hgam_pos hoff heStar_formula hgrad_b0
  suffices hlim : Tendsto
      (fun k ↦ rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) (Wk k))) atTop (𝓝 limSum) by
    exact htarg ▸ hlim
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_all : ∀ᶠ k in atTop, ∀ i : Fin n,
      ∀ e ∈ backpropVecSet (leakyReLU α) (Wk k) X y i (0 : Fin (m + 1)).castSucc,
        ‖e.ofLp r₀ • X i - limVec i‖ < ε / (n + 1 : ℝ) :=
    eventually_all_fin_sample _ fun i ↦
      rowExtract_sample_bound α X y a b wBar r₀ hr₀_pos Wk hWk_lim hpre_W₀ hback_conv hε i
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev_all
  refine ⟨N, fun k hk ↦ ?_⟩
  have hmem := rowExtract_mem_convexHull α X y (Wk k) (hWk_diff k) r₀
  have hball : rowExtractCLM r₀ (fderiv ℝ (ffNCF (leakyReLU α) X y) (Wk k)) ∈
      Metric.ball limSum ε := by
    refine convexHull_min ?_ (convex_ball limSum ε) hmem
    rintro v ⟨e, he, rfl⟩
    rw [Metric.mem_ball, dist_eq_norm]
    exact norm_sum_rowExtract_lt hε fun i ↦ hN k hk i (e i) (he i)
  exact Metric.mem_ball.1 hball

/-- General-depth off-hyperplane rank-one necessity reduction (`L = m + 2 ≥ 2`): if
`rankOneWeights a b wBar` is a rank-one Clarke KKT point with multiplier `lam`, aligned factors
`a, b` (`‖a l‖^2 > 0`, `wBar = cLast • a (Fin.last m)` with `cLast ≠ 0`), and `b 0` lies off all
nonzero sample kink hyperplanes (`hoff`), then `-(lamStar • b 0) ∈ ∂ reducedNCF`. -/
theorem off_hyperplane_row_mem_clarkeGradSubdiff {m n : ℕ} {dims : Fin (m + 2 + 1) → ℕ}
    (hOut : dims (Fin.last (m + 2)) = 1) (α : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin (dims 0)))
    (y : EuclideanSpace ℝ (Fin n))
    (a : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.succ)))
    (b : ∀ l : Fin (m + 1), EuclideanSpace ℝ (Fin (dims l.castSucc.castSucc)))
    (wBar : EuclideanSpace ℝ (Fin (dims (Fin.last m).castSucc.succ)))
    (ha_nn : ∀ l : Fin (m + 1), VecNonneg (a l)) (ha_norm : ∀ l : Fin (m + 1), 0 < ‖a l‖ ^ 2)
    (hb_align : ∀ j : Fin m, b j.succ = a j.castSucc)
    {cLast : ℝ} (hcLast : cLast ≠ 0) (hw_align : wBar = cLast • a (Fin.last m))
    (hoff : ∀ i : Fin n, X i ≠ 0 → ⟪b 0, X i⟫_ℝ ≠ 0) (lam : ℝ)
    (hG : -(lam • rankOneWeights a b wBar) ∈
      VariationalAnalysis.clarkeGradSubdiff (ffNCF (leakyReLU α) X y) (rankOneWeights a b wBar)) :
    ∃ lamStar : ℝ, -(lamStar • b 0) ∈
      VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) (m + 1) X y) (b 0) := by
  let W₀ : FFWeights dims := rankOneWeights a b wBar
  have hfac : HasRankOneFactorization α a b :=
    (hasRankOneFactorization_iff α a b).2 (Or.inr ⟨ha_nn, fun j ↦ hb_align j ▸ ha_nn j.castSucc⟩)
  have hσ : polyLeakyReLU α 1 = leakyReLU α := funext (polyLeakyReLU_one_exp α)
  have hr₀_ex : ∃ r₀ : Fin (dims (0 : Fin (m + 1)).castSucc.succ), 0 < (a 0).ofLp r₀ := by
    by_contra! hle
    have ha0 : a 0 = 0 := by ext r; exact le_antisymm (hle r) (vecNonneg_iff.1 (ha_nn 0) r)
    have h0 := ha_norm 0; rw [ha0, norm_zero, zero_pow two_ne_zero] at h0; exact lt_irrefl 0 h0
  obtain ⟨r₀, hr₀_pos⟩ := hr₀_ex
  have hgam_pos (j : Fin m) : 0 < gammaBar 1 a b wBar j.castSucc := by
    rw [gammaBar_def, nextVec_castSucc, hb_align j,
      show vecPow 1 (a j.castSucc) = a j.castSucc by ext r; simp, real_inner_self_eq_norm_sq]
    exact ha_norm j.castSucc
  have hgam_ne (l : Fin (m + 1)) : gammaBar 1 a b wBar l ≠ 0 := by
    refine l.lastCases ?_ (fun j ↦ (hgam_pos j).ne')
    rw [gammaBar_def, nextVec_last, hw_align,
      show vecPow 1 (a (Fin.last m)) = a (Fin.last m) by ext r; simp,
      real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact mul_ne_zero hcLast (ha_norm (Fin.last m)).ne'
  have hls_pos : ∀ l : Fin (m + 1), 0 < lowerScale 1 a b wBar l :=
    Fin.induction (by simp [lowerScale_zero]) fun j ih ↦ by
      rw [lowerScale_succ, pow_one]; exact mul_pos ih (hgam_pos j)
  have hup_ne' : ∀ (d : ℕ) (l : Fin (m + 1)), m - l.1 = d → upperScale 1 a b wBar l ≠ 0 := by
    intro d; induction d with
    | zero =>
        intro l hd; have hl : l = Fin.last m := Fin.ext (by have := l.2; simp; omega)
        rw [hl, upperScale_last]; exact one_ne_zero
    | succ d ih =>
        intro l hd; refine l.lastCases (fun h0 ↦ by simp at h0) (fun j hj ↦ ?_) hd
        rw [upperScale_castSucc]
        have hsub : m - (j.succ).1 = d := by
          simp only [Fin.val_castSucc, Fin.val_succ] at hj ⊢; omega
        exact mul_ne_zero (ih j.succ hsub) (pow_ne_zero _ (hgam_ne j.succ))
  have hup0_ne : upperScale 1 a b wBar 0 ≠ 0 := hup_ne' (m - 0) 0 rfl
  have hnext0_ne : (nextVec b wBar 0).ofLp r₀ ≠ 0 := by
    rcases eq_or_ne m 0 with rfl | hm
    · change (nextVec b wBar (Fin.last 0)).ofLp r₀ ≠ 0
      rw [nextVec_last, hw_align, PiLp.smul_apply, smul_eq_mul]
      exact mul_ne_zero hcLast hr₀_pos.ne'
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let j0 : Fin m := ⟨0, hm_pos⟩
      have hnv_r : ∀ (k : Fin (m + 1)) (hk : k = j0.castSucc)
          (r : Fin (dims k.castSucc.succ)), (nextVec b wBar k).ofLp r = (a k).ofLp r := by
        rintro _ rfl r; rw [nextVec_castSucc, hb_align j0]
      rw [hnv_r 0 (Fin.ext rfl) r₀]; exact hr₀_pos.ne'
  let C₀ : ℝ := upperScale 1 a b wBar 0 * (nextVec b wBar 0).ofLp r₀
  have hC₀_ne : C₀ ≠ 0 := mul_ne_zero hup0_ne hnext0_ne
  let b0 : ES (dims 0) := b 0
  obtain ⟨hdiff_b0, hgrad_b0⟩ :=
    differentiableAt_reducedNCF_of_off_hyperplane α (m + 1) X y (v := b0) hoff
  let target : ES (dims 0) := C₀ • gradient (reducedNCF (leakyReLU α) (m + 1) X y) b0
  have hlipW : VariationalAnalysis.IsLocallyLipschitzAt (ffNCF (leakyReLU α) X y) W₀ :=
    VariationalAnalysis.locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
      (locallyLipschitz_ffNCF (locallyLipschitz_leakyReLU α) X y) W₀
  have hcj : innerSL ℝ (-(lam • W₀)) ∈
      convexHull ℝ (VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU α) X y) W₀) := by
    rw [← VariationalAnalysis.clarkeJacobian_def,
      VariationalAnalysis.clarkeJacobian_eq_clarkeSubdiff hlipW]
    exact VariationalAnalysis.mem_clarkeGradSubdiff_iff.1 hG
  have hact_rank (i : Fin n) (l : Fin (m + 1)) :
      ffHiddenAct (leakyReLU α) W₀ (X i) l.castSucc.succ =
        (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1 + 1] ⟪b 0, X i⟫_ℝ) • a l := by
    have h1 := ffHiddenAct_rankOne (p := 1) wBar hfac (X i) l; rw [hσ] at h1
    change ffHiddenAct (leakyReLU α) (rankOneWeights a b wBar) (X i) l.castSucc.succ = _
    rw [h1]; congr 1; ext r; simp [vecPow_ofLp]
  have hpre_W₀ (i : Fin n) (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ)) :
      (ffPreAct (leakyReLU α) W₀ (X i) l.castSucc).ofLp r =
        (a l).ofLp r * (lowerScale 1 a b wBar l * (leakyReLU α)^[l.1] ⟪b 0, X i⟫_ℝ) := by
    rw [ffPreAct_def, show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc,
      matVec_vecOuter, PiLp.smul_apply, smul_eq_mul]
    refine l.cases (motive := fun l' ↦ ∀ r' : Fin (dims l'.castSucc.succ),
        ⟪b l', ffHiddenAct (leakyReLU α) (rankOneWeights a b wBar) (X i)
          l'.castSucc.castSucc⟫_ℝ * (a l').ofLp r' =
        (a l').ofLp r' * (lowerScale 1 a b wBar l' * (leakyReLU α)^[l'.1] ⟪b 0, X i⟫_ℝ))
      (fun r' ↦ by
        change ⟪b 0, ffHiddenAct (leakyReLU α) W₀ (X i) 0⟫_ℝ * (a 0).ofLp r' = _
        rw [ffHiddenAct_zero, lowerScale_zero, Fin.val_zero, Function.iterate_zero, id_eq,
          one_mul, mul_comm])
      (fun j r' ↦ by
        change ⟪b j.succ, ffHiddenAct (leakyReLU α) W₀ (X i) j.castSucc.castSucc.succ⟫_ℝ *
          (a j.succ).ofLp r' = _
        rw [hact_rank i j.castSucc, hb_align j, real_inner_smul_right,
          real_inner_self_eq_norm_sq, lowerScale_succ, pow_one, gammaBar_def, nextVec_castSucc,
          hb_align j, show vecPow 1 (a j.castSucc) = a j.castSucc by ext s; simp,
          real_inner_self_eq_norm_sq]
        simp only [Fin.val_castSucc, Fin.val_succ]; ring) r
  have hcol_W₀_zero (l : Fin (m + 1)) (r : Fin (dims l.castSucc.succ))
      (hr0 : (a l).ofLp r = 0) (r' : Fin (dims l.succ.succ)) : W₀.mat l.succ r' r = 0 :=
    l.lastCases (motive := fun l' ↦ ∀ r' : Fin (dims l'.castSucc.succ),
        (a l').ofLp r' = 0 → ∀ r'' : Fin (dims l'.succ.succ), W₀.mat l'.succ r'' r' = 0)
      (fun r' hr' r'' ↦ by
        change W₀.mat (Fin.last (m + 1)) r'' r' = 0
        rw [show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_last,
          Matrix.of_apply, hw_align, PiLp.smul_apply, smul_eq_mul, hr', mul_zero])
      (fun j r' hr' r'' ↦ by
        change W₀.mat j.succ.castSucc r'' r' = 0
        rw [show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc,
          vecOuter_apply, hb_align j, hr', mul_zero]) r hr0 r'
  have heStar_formula (i : Fin n) (hXi : X i ≠ 0) (hnot : ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0)) :=
    eStar_formula_aux hOut α X y a b wBar hgam_pos hls_pos hoff i hXi hnot
  have hB : rowExtractCLM r₀ ''
        VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU α) X y) W₀ ⊆ {target} := by
    rintro _ ⟨M, ⟨Wk, hWk_lim, hWk_diff, hWk_fd⟩, rfl⟩
    have hback_conv (i : Fin n) (hXi : X i ≠ 0) (hnot : ¬(α = 0 ∧ ⟪b 0, X i⟫_ℝ < 0)) :=
      backprop_tendsto_eStar α X y a b wBar ha_nn ha_norm hls_pos hoff Wk hWk_lim
        hpre_W₀ hcol_W₀_zero i hXi hnot
    have hrow_conv := rowExtract_fderiv_tendsto_target α X y a b wBar r₀ hr₀_pos hgam_pos
      hoff Wk hWk_lim hWk_diff hpre_W₀ heStar_formula hback_conv hgrad_b0
    exact mem_singleton_iff.2 (tendsto_nhds_unique
      ((rowExtractCLM r₀).continuous.tendsto M |>.comp hWk_fd) hrow_conv)
  have himg : (rowExtractCLM r₀ : (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ES (dims 0))
        (innerSL ℝ (-(lam • W₀))) ∈
      (rowExtractCLM r₀ : (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ES (dims 0)) ''
        convexHull ℝ (VariationalAnalysis.bouligandJacobian (ffNCF (leakyReLU α) X y) W₀) :=
    ⟨innerSL ℝ (-(lam • W₀)), hcj, rfl⟩
  rw [LinearMap.image_convexHull] at himg
  have hmem_t := mem_singleton_iff.1 (convexHull_min hB (convex_singleton target) himg)
  have hLHS : (rowExtractCLM r₀ : (FFWeights dims →L[ℝ] ℝ) →ₗ[ℝ] ES (dims 0))
        (innerSL ℝ (-(lam • W₀))) = -((lam * (a 0).ofLp r₀) • b 0) := by
    change rowExtractCLM r₀ (innerSL ℝ (-(lam • W₀))) = _
    rw [rowExtractCLM_innerSL]
    ext c
    let c' : Fin (dims (0 : Fin (m + 1)).castSucc.castSucc) :=
      Fin.cast (congrArg dims (by simp)) c
    change (-(lam • W₀)).mat (0 : Fin (m + 1)).castSucc r₀ c' =
      -((lam * (a 0).ofLp r₀) * b0.ofLp c)
    rw [mat_neg, mat_smul, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      show W₀ = rankOneWeights a b wBar from rfl, rankOneWeights_mat_castSucc, vecOuter_apply]
    have hb0_eq : ∀ (k : Fin (m + 2 + 1)) (hk : k = 0) (j : Fin (dims k)) (hj : j.1 = c.1),
        (b 0).ofLp (Fin.cast (congrArg dims hk) j) = b0.ofLp c := by
      rintro _ rfl j hj; exact congrArg b0.ofLp (Fin.ext hj)
    have hc'_eq : (b 0).ofLp c' = b0.ofLp c :=
      hb0_eq (0 : Fin (m + 1)).castSucc.castSucc (Fin.ext rfl) c' rfl
    rw [hc'_eq]; ring
  let lamStar : ℝ := (lam * (a 0).ofLp r₀) / C₀
  have hgrad_eq : -(lamStar • b 0) = gradient (reducedNCF (leakyReLU α) (m + 1) X y) b0 :=
    smul_right_injective (ES (dims 0)) hC₀_ne ((by
      rw [smul_neg, smul_smul]; congr 2; dsimp only [lamStar]; field_simp [hC₀_ne] :
      C₀ • -(lamStar • b 0) = -((lam * (a 0).ofLp r₀) • b 0)).trans (hLHS.symm.trans hmem_t))
  refine ⟨lamStar, ?_⟩
  have hmem_red : gradient (reducedNCF (leakyReLU α) (m + 1) X y) b0 ∈
      VariationalAnalysis.clarkeGradSubdiff (reducedNCF (leakyReLU α) (m + 1) X y) b0 := by
    rw [VariationalAnalysis.mem_clarkeGradSubdiff_iff]
    have hfd_red : innerSL ℝ (gradient (reducedNCF (leakyReLU α) (m + 1) X y) b0) =
        fderiv ℝ (reducedNCF (leakyReLU α) (m + 1) X y) b0 := by
      ext v; exact (DFunLike.congr_fun
        (hasGradientAt_iff_hasFDerivAt.1 hdiff_b0.hasGradientAt).fderiv v).symm
    rw [hfd_red]
    exact VariationalAnalysis.bouligandJacobian_subset_clarkeSubdiff _ _
      (VariationalAnalysis.fderiv_mem_bouligandJacobian hdiff_b0)
  rw [← hgrad_eq] at hmem_red; exact hmem_red

end Papers.arxiv_2403_08121

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Braun, Jannis Halbey, Sebastian
   Pokutta, Zev Woodstock, "Flexible block-iterative analysis for the Frank-Wolfe algorithm",
   arXiv:2409.06931 (v3), https://arxiv.org/abs/2409.06931. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06931.GenericProgress

import PaperLib.Optimization.FirstOrder.HuberRecurrence
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Short-Step Block-Coordinate Frank–Wolfe on Convex Smooth Objectives

Single-gradient-per-step oracle localization, `K`-window Huber progress bounds, multi-window
convergence rates with reactivation gaps, and a multi-block `q`-lazy intersection witness for
short-step block-coordinate Frank–Wolfe (BCFW) on convex smooth objectives under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2409_06931.coordShortStep_congr_grad`,
  `Papers.arxiv_2409_06931.shortStepNext_congr_grad`,
  `Papers.arxiv_2409_06931.shortStepNext_eq_const_grad`,
  `Papers.arxiv_2409_06931.shortStepBCFWIter_congr_grad`,
  `Papers.arxiv_2409_06931.exists_grad_eval_finset_shortStepBCFWIter`: gradient localization.
* `Papers.arxiv_2409_06931.exists_isMinOn_prodSet`,
  `Papers.arxiv_2409_06931.progressP_le_sub_shortStepBCFWIter_of_convexOn`,
  `Papers.arxiv_2409_06931.huberPerspective_fwGap_le_sub_shortStepBCFWIter_of_convexOn`,
  `Papers.arxiv_2409_06931.huberPerspective_sub_le_sub_shortStepBCFWIter`,
  `Papers.arxiv_2409_06931.shortStepBCFWIter_sub_le_at_one`,
  `Papers.arxiv_2409_06931.shortStepBCFWIter_sub_le_of_two_le`,
  `Papers.arxiv_2409_06931.shortStepBCFWIter_sub_le`: convex short-step BCFW convergence rates.
* `Papers.arxiv_2409_06931.intervalLMO`, `Papers.arxiv_2409_06931.isCoordLMO_intervalLMO`,
  `Papers.arxiv_2409_06931.convexIntersection_shortStep_witness`: interval LMO and two-block
  convex intersection witness.

## Source correspondence

Sections 2.2 (`\label{sec:convss}`, Algorithm 3 `\label{a:bcg}`, Corollary 2.2 `\label{c:sc}`,
`\eqref{e:sc}`) and 4.1 of Gábor Braun, Jannis Halbey, Sebastian Pokutta,
and Zev Woodstock, *Flexible block-iterative analysis for the Frank-Wolfe algorithm*,
`arXiv:2409.06931v3` (`block-arxiv3.tex`, lines 1634–1726 and
2059–2089).
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_06931

section GradEvalComplexity
variable {I : Type*} {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]

/-- Coordinate short-step coefficients depend on the gradient oracle `g` solely at `x`. -/
theorem coordShortStep_congr_grad (lmo : ∀ i, H i → H i) {g₁ g₂ : PiLp 2 H → PiLp 2 H} (M : ℝ)
    {x : PiLp 2 H} (hg : g₁ x = g₂ x) :
    coordShortStep lmo g₁ M x = coordShortStep lmo g₂ M x := by
  ext i; simp [coordShortStep_def, hg]

/-- A single short-step BCFW update depends on the gradient oracle `g` solely at `x`. -/
theorem shortStepNext_congr_grad (lmo : ∀ i, H i → H i) {g₁ g₂ : PiLp 2 H → PiLp 2 H}
    (J : Finset I) (M : ℝ) {x : PiLp 2 H} (hg : g₁ x = g₂ x) :
    shortStepNext lmo g₁ J M x = shortStepNext lmo g₂ J M x := by
  classical
  ext i; rw [shortStepNext_apply, shortStepNext_apply, coordShortStep_congr_grad lmo M hg, hg]

/-- A single short-step BCFW update coincides with evaluating a constant oracle fixed at `g x`. -/
theorem shortStepNext_eq_const_grad (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H)
    (J : Finset I) (M : ℝ) (x : PiLp 2 H) :
    shortStepNext lmo g J M x = shortStepNext lmo (Function.const _ (g x)) J M x := by
  exact shortStepNext_congr_grad lmo J M rfl

/-- Over `t` iterations, `shortStepBCFWIter` depends on `g` only at `x 0, …, x (t - 1)`. -/
theorem shortStepBCFWIter_congr_grad (lmo : ∀ i, H i → H i) {g₁ g₂ : PiLp 2 H → PiLp 2 H}
    (blocks : ℕ → Finset I) (L : ℝ) (x₀ : PiLp 2 H) {t : ℕ}
    (hg : ∀ k < t, g₁ (shortStepBCFWIter lmo g₁ blocks L x₀ k) =
      g₂ (shortStepBCFWIter lmo g₁ blocks L x₀ k)) :
    shortStepBCFWIter lmo g₁ blocks L x₀ t = shortStepBCFWIter lmo g₂ blocks L x₀ t := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [shortStepBCFWIter_succ, shortStepBCFWIter_succ,
      ← ih fun k hk ↦ hg k (Nat.lt_succ_of_lt hk)]
    exact shortStepNext_congr_grad lmo (blocks m) L (hg m (Nat.lt_succ_self m))

/-- Over its first `t` iterations, `shortStepBCFWIter` depends on the gradient oracle `g` on a
finite set `S : Finset (PiLp 2 H)` of at most `t` points (namely `{x_0, …, x_{t - 1}}`): any
oracle `g'` agreeing with `g` on `S` produces the identical trajectory through iteration `t`. -/
theorem exists_grad_eval_finset_shortStepBCFWIter
    (lmo : ∀ i, H i → H i) (g : PiLp 2 H → PiLp 2 H) (blocks : ℕ → Finset I) (L : ℝ)
    (x₀ : PiLp 2 H) (t : ℕ) :
    ∃ S : Finset (PiLp 2 H), S.card ≤ t ∧
      ∀ g' : PiLp 2 H → PiLp 2 H, (∀ z ∈ S, g' z = g z) → ∀ k ≤ t,
        shortStepBCFWIter lmo g' blocks L x₀ k = shortStepBCFWIter lmo g blocks L x₀ k := by
  classical
  refine ⟨(Finset.range t).image (fun k ↦ shortStepBCFWIter lmo g blocks L x₀ k),
    Finset.card_image_le.trans (by simp), fun g' hg' k hk ↦ (shortStepBCFWIter_congr_grad lmo
      blocks L x₀ fun m hm ↦ (hg' _ (Finset.mem_image.2
        ⟨m, Finset.mem_range.2 (lt_of_lt_of_le hm hk), rfl⟩)).symm).symm⟩
end GradEvalComplexity

section ConvexShortStep
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
  {blocks : ℕ → Finset I} {K : ℕ} {L : ℝ} {x₀ xStar : PiLp 2 H}

omit [∀ i, InnerProductSpace ℝ (H i)] in
private lemma eq_of_fullDiam_eq_zero (hC_bdd : ∀ i, Bornology.IsBounded (C i))
    (hD0 : fullDiam C = 0) {x y : PiLp 2 H} (hx : x ∈ prodSet C) (hy : y ∈ prodSet C) :
    x = y := by
  exact sub_eq_zero.1 <| norm_eq_zero.1 <| le_antisymm
    ((norm_sub_le_fullDiam hC_bdd hx hy).trans hD0.le) (norm_nonneg _)

private lemma partialFWGap_eq_zero_of_fullDiam_eq_zero (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hD0 : fullDiam C = 0) (g : PiLp 2 H → PiLp 2 H)
    (J : Finset I) {z : PiLp 2 H} (hz : z ∈ prodSet C) : partialFWGap C g J z = 0 := by
  refine le_antisymm ((partialFWGap_le_iff (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) g z).2
    fun v hv ↦ ?_) (partialFWGap_nonneg (fun i _ ↦ hC_bdd i) g hz)
  have hdiff : blockProj J z - v = 0 := norm_eq_zero.1 <| le_antisymm
    ((norm_sub_le_fullDiam_of_mem_partialProdSet hC_ne hC_bdd
      (blockProj_mem_partialProdSet J hz) hv).trans hD0.le) (norm_nonneg _)
  rw [hdiff, inner_zero_right]

private lemma extraGap_eq_zero_of_fullDiam_eq_zero (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hD0 : fullDiam C = 0) (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (K : ℕ) {x : ℕ → PiLp 2 H} {t : ℕ}
    (hx : ∀ k < K, x (t + k) ∈ prodSet C) : extraGap C g blocks K x t = 0 := by
  classical rw [extraGap_def]
  exact Finset.sum_eq_zero fun k hk ↦ partialFWGap_eq_zero_of_fullDiam_eq_zero hC_ne hC_bdd
    hD0 g _ (hx k (Finset.mem_Ico.1 hk).2)

private lemma sum_range_sub_shift (φ : ℕ → ℝ) (t K : ℕ) :
    ∑ k ∈ Finset.range K, (φ (t + k) - φ (t + k + 1)) = φ t - φ (t + K) := by
  induction K with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, show t + (m + 1) = t + m + 1 by omega]; ring

private lemma sum_Icc_const_mul_fullDiam_sq (hK : 0 < K) (L D2 : ℝ) :
    (∑ _k ∈ Finset.Icc 1 K, L * D2) = (K : ℝ) * L * D2 := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show K + 1 - 1 = K by omega, mul_assoc]

omit [Fintype I] [∀ i, InnerProductSpace ℝ (H i)] in
/-- Attainment of the minimum of a continuous objective `f` on compact `prodSet C`. -/
theorem exists_isMinOn_prodSet (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hf : ContinuousOn f (prodSet C)) :
    ∃ xStar ∈ prodSet C, IsMinOn f (prodSet C) xStar ∧ f xStar = sInf (f '' prodSet C) := by
  obtain ⟨xStar, hxStar, hmin⟩ := (isCompact_prodSet hC_comp).exists_isMinOn
    (prodSet_nonempty_iff.2 hC_ne) hf
  have hmem : f xStar ∈ f '' prodSet C := mem_image_of_mem f hxStar
  have hlb : ∀ r ∈ f '' prodSet C, f xStar ≤ r := by
    rintro _ ⟨x, hx, rfl⟩; exact isMinOn_iff.1 hmin x hx
  exact ⟨xStar, hxStar, hmin,
    le_antisymm (le_csInf ⟨f xStar, hmem⟩ hlb) (csInf_le ⟨f xStar, hlb⟩ hmem)⟩

/-- **Single-step convex short-step progress:** `progressP` bounds `f (x t) - f (x (t + 1))`. -/
theorem progressP_le_sub_shortStepBCFWIter_of_convexOn (blocks : ℕ → Finset I) (hL : 0 < L)
    (hf_conv : ConvexOn ℝ univ f) (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (t : ℕ) :
    progressP g blocks (fun _ ↦ L) (shortStepBCFWIter lmo g blocks L x₀) t ≤
      f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + 1)) := by
  classical
  set x := shortStepBCFWIter lmo g blocks L x₀
  set I_t := blocks t; set v := x t - x (t + 1); set u := blockProj I_t (g (x t) - g (x (t + 1)))
  have hbreg := norm_grad_sub_sq_div_two_le_bregman hL hf_conv hg hsm (x t) (x (t + 1))
  have hv_proj : blockProj I_t v = v := by
    dsimp [v, x]; rw [shortStepBCFWIter_succ]; exact blockProj_sub_shortStepNext lmo g I_t L (x t)
  have hinn_u : ⟪g (x t), v⟫ - ⟪g (x (t + 1)), v⟫ = ⟪u, v⟫ := by
    rw [← inner_sub_left, ← hv_proj, inner_blockProj_right, ← inner_blockProj_left, hv_proj]
  have hyoung : ⟪u, v⟫ - L * ‖v‖ ^ 2 / 2 ≤ ‖u‖ ^ 2 / (2 * L) := by
    have hnn : 0 ≤ ‖u - L • v‖ ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) (by positivity)
    have hexp : ‖u - L • v‖ ^ 2 / (2 * L) = ‖u‖ ^ 2 / (2 * L) - ⟪u, v⟫ + L * ‖v‖ ^ 2 / 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hL.le, mul_pow]
      field_simp [hL.ne']
    linarith
  have hpyth : ‖g (x t) - g (x (t + 1))‖ ^ 2 / (2 * L) = ‖u‖ ^ 2 / (2 * L) +
      ‖blockProj (Finset.univ \ I_t) (g (x t) - g (x (t + 1)))‖ ^ 2 / (2 * L) := by
    rw [← add_div, ← norm_sq_eq_norm_blockProj_sq_add_compl I_t (g (x t) - g (x (t + 1)))]
  rw [progressP_def]; linarith

/-- **`K`-window full-gap Huber progress** for short-step BCFW on convex `L`-smooth `f`. -/
theorem huberPerspective_fwGap_le_sub_shortStepBCFWIter_of_convexOn
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    Optimization.huberPerspective
        (fwGap C g (shortStepBCFWIter lmo g blocks L x₀ t) +
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) t)
        ((K : ℝ) * L * fullDiam C ^ 2) ≤
      f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + K)) := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  have hwin := huberPerspective_fwGap_le_sum_progressP (M := fun _ ↦ L) (x := x) (t := t) hbi
    (fun _ _ ↦ hL) (fun k _ ↦ shortStepBCFWIter_succ lmo g blocks L x₀ (t + k)) hC_ne
    (fun i ↦ (hC_comp i).isBounded) hC_conv hlmo
    (shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ t)
  rw [sum_Icc_const_mul_fullDiam_sq hbi.pos] at hwin
  exact hwin.trans ((Finset.sum_le_sum fun k _ ↦
    progressP_le_sub_shortStepBCFWIter_of_convexOn blocks hL hf_conv hg hsm (t + k)).trans_eq
      (sum_range_sub_shift (fun m ↦ f (x m)) t K))

/-- **`K`-window primal-gap Huber progress** for short-step BCFW on convex `L`-smooth `f`. -/
theorem huberPerspective_sub_le_sub_shortStepBCFWIter
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (hx₀ : x₀ ∈ prodSet C)
    (hxStar_mem : xStar ∈ prodSet C) (hxStar_min : IsMinOn f (prodSet C) xStar) (t : ℕ) :
    Optimization.huberPerspective
        (f (shortStepBCFWIter lmo g blocks L x₀ t) - f xStar +
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) t)
        ((K : ℝ) * L * fullDiam C ^ 2) ≤
      f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + K)) := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  have hC_bdd : ∀ i, Bornology.IsBounded (C i) := fun i ↦ (hC_comp i).isBounded
  have hxt_mem : x t ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ t
  have hprimal_nn : 0 ≤ f (x t) - f xStar := sub_nonneg.2 (isMinOn_iff.1 hxStar_min (x t) hxt_mem)
  have hextra_nn : 0 ≤ extraGap C g blocks K x t :=
    extraGap_nonneg hC_bdd fun k _ ↦ shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ (t + k)
  have hgap_le : f (x t) - f xStar ≤ fwGap C g (x t) := sub_le_fwGap hC_bdd
    (hf_conv.subset (subset_univ _) (convex_prodSet hC_conv)) (hg.hasGradOn _) hxt_mem hxStar_mem
  exact (Optimization.huberPerspective_mono_left (add_nonneg hprimal_nn hextra_nn)
    (add_le_add hgap_le le_rfl)).trans
    (huberPerspective_fwGap_le_sub_shortStepBCFWIter_of_convexOn hC_ne hC_comp hC_conv hlmo hbi
      hL hf_conv hg hsm hx₀ t)

/-- **Convex short-step BCFW initial-window bound (`n = 1`)** after `K` steps. -/
theorem shortStepBCFWIter_sub_le_at_one
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (hx₀ : x₀ ∈ prodSet C)
    (hxStar_mem : xStar ∈ prodSet C) (hxStar_min : IsMinOn f (prodSet C) xStar) :
    f (shortStepBCFWIter lmo g blocks L x₀ K) - f xStar ≤ (K : ℝ) * L * fullDiam C ^ 2 / 2 -
      extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) 0 := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · have hxK_eq : x K = xStar := eq_of_fullDiam_eq_zero (fun i ↦ (hC_comp i).isBounded) hD0.symm
      (shortStepBCFWIter_mem_prodSet (g := g) (blocks := blocks) hC_conv hlmo hL hx₀ K) hxStar_mem
    have hA0 := extraGap_eq_zero_of_fullDiam_eq_zero hC_ne (fun i ↦ (hC_comp i).isBounded)
      hD0.symm g blocks K (x := x) fun k _ ↦
        shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ (0 + k)
    simp [hxK_eq, ← hD0, hA0]
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
    have hb_pos : 0 < (K : ℝ) * L * fullDiam C ^ 2 := by positivity
    have hrec : ∀ m, Optimization.huberPerspective
        ((f (x (m * K)) - f xStar) + extraGap C g blocks K x (m * K))
        ((K : ℝ) * L * fullDiam C ^ 2) ≤
        (f (x (m * K)) - f xStar) - (f (x ((m + 1) * K)) - f xStar) := fun m ↦ by
      have h := huberPerspective_sub_le_sub_shortStepBCFWIter hC_ne hC_comp hC_conv hlmo hbi hL
        hf_conv hg hsm hx₀ hxStar_mem hxStar_min (m * K)
      rw [show m * K + K = (m + 1) * K by ring] at h; linarith
    simpa using Optimization.apply_one_le_of_huberPerspective_le_sub hb_pos hrec

/-- **Convex short-step BCFW multi-window convergence rate (`2 ≤ n`)** with reactivation gaps. -/
theorem shortStepBCFWIter_sub_le_of_two_le
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (hx₀ : x₀ ∈ prodSet C)
    (hxStar_mem : xStar ∈ prodSet C) (hxStar_min : IsMinOn f (prodSet C) xStar)
    {n : ℕ} (hn : 2 ≤ n) :
    f (shortStepBCFWIter lmo g blocks L x₀ (n * K)) - f xStar ≤
      2 * (K : ℝ) * L * fullDiam C ^ 2 / ((n - 1 : ℝ) + ∑ p ∈ Finset.Icc 1 n,
        (2 * extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K) /
            (f (shortStepBCFWIter lmo g blocks L x₀ 1) - f xStar) +
          (extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K) /
            (f (shortStepBCFWIter lmo g blocks L x₀ 1) - f xStar)) ^ 2)) := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  have hx_mem : ∀ t, x t ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · have hxnK_eq : x (n * K) = xStar := eq_of_fullDiam_eq_zero (fun i ↦ (hC_comp i).isBounded)
      hD0.symm (hx_mem (n * K)) hxStar_mem
    simp [hxnK_eq, ← hD0]
  · have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
    have hb_pos : 0 < (K : ℝ) * L * fullDiam C ^ 2 := by positivity
    have hh : ∀ m, 0 ≤ f (x (m * K)) - f xStar :=
      fun m ↦ sub_nonneg.2 (isMinOn_iff.1 hxStar_min (x (m * K)) (hx_mem (m * K)))
    have ha : ∀ m, 0 ≤ extraGap C g blocks K x (m * K) :=
      fun m ↦ extraGap_nonneg (fun i ↦ (hC_comp i).isBounded) fun k _ ↦ hx_mem (m * K + k)
    have hrec : ∀ m, Optimization.huberPerspective
        ((f (x (m * K)) - f xStar) + extraGap C g blocks K x (m * K))
        ((K : ℝ) * L * fullDiam C ^ 2) ≤
        (f (x (m * K)) - f xStar) - (f (x ((m + 1) * K)) - f xStar) := fun m ↦ by
      have h := huberPerspective_sub_le_sub_shortStepBCFWIter hC_ne hC_comp hC_conv hlmo hbi hL
        hf_conv hg hsm hx₀ hxStar_mem hxStar_min (m * K)
      rw [show m * K + K = (m + 1) * K by ring] at h; linarith
    have hant_step : Antitone (fun t ↦ f (x t)) := antitone_nat_of_succ_le fun t ↦ by
      have h0 := progressP_nonneg (M := fun _ ↦ L) (x := x)
        (shortStepBCFWIter_succ lmo g blocks L x₀ t) hL hlmo (hx_mem t)
      linarith [progressP_le_sub_shortStepBCFWIter_of_convexOn (lmo := lmo) (x₀ := x₀) blocks hL
        hf_conv hg hsm t]
    have hH : f (x (1 * K)) - f xStar ≤ f (x 1) - f xStar := by
      rw [one_mul]; linarith [hant_step hbi.pos]
    have hbd := Optimization.apply_le_of_huberPerspective_le_sub_Icc_one hh ha hb_pos hrec hH hn
    rwa [show 2 * ((K : ℝ) * L * fullDiam C ^ 2) = 2 * (K : ℝ) * L * fullDiam C ^ 2 by ring]
      at hbd

/-- **Unified convex short-step BCFW convergence bound** across all `1 ≤ n`. -/
theorem shortStepBCFWIter_sub_le
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_conv : ConvexOn ℝ univ f)
    (hg : HasGrad f g) (hsm : IsSmoothOn L f g univ) (hx₀ : x₀ ∈ prodSet C)
    (hxStar_mem : xStar ∈ prodSet C) (hxStar_min : IsMinOn f (prodSet C) xStar)
    {n : ℕ} (hn : 1 ≤ n) :
    f (shortStepBCFWIter lmo g blocks L x₀ (n * K)) - f xStar ≤
      if n = 1 then (K : ℝ) * L * fullDiam C ^ 2 / 2 -
        extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) 0
      else 2 * (K : ℝ) * L * fullDiam C ^ 2 / ((n - 1 : ℝ) + ∑ p ∈ Finset.Icc 1 n,
        (2 * extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K) /
            (f (shortStepBCFWIter lmo g blocks L x₀ 1) - f xStar) +
          (extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K) /
            (f (shortStepBCFWIter lmo g blocks L x₀ 1) - f xStar)) ^ 2)) := by
  split_ifs with h1
  · subst h1; rw [one_mul]
    exact shortStepBCFWIter_sub_le_at_one hC_ne hC_comp hC_conv hlmo hbi hL hf_conv hg hsm hx₀
      hxStar_mem hxStar_min
  · exact shortStepBCFWIter_sub_le_of_two_le hC_ne hC_comp hC_conv hlmo hbi hL hf_conv hg hsm hx₀
      hxStar_mem hxStar_min (by omega)
end ConvexShortStep

section ConvexWitness

/-- Endpoint linear minimization oracle on `Icc a b ⊆ ℝ`. -/
def intervalLMO (a b c : ℝ) : ℝ := if 0 ≤ c then a else b
/-- Defining formula for `intervalLMO`. -/
theorem intervalLMO_def : intervalLMO = fun a b c ↦ if 0 ≤ c then a else b := by rfl
/-- Evaluation of `intervalLMO`. -/
@[simp, grind =] theorem intervalLMO_apply (a b c : ℝ) :
    intervalLMO a b c = if 0 ≤ c then a else b := by rfl

/-- `intervalLMO a b` is a valid coordinate LMO on `Icc a b` whenever `a ≤ b`. -/
theorem isCoordLMO_intervalLMO {a b : ℝ} (hab : a ≤ b) :
    IsCoordLMO (Icc a b) (intervalLMO a b) := by
  refine isCoordLMO_iff.2 fun c ↦ ?_; rw [intervalLMO_apply]; split_ifs with hc
  · exact ⟨⟨le_rfl, hab⟩, fun v hv ↦ by change v * c ≥ a * c; nlinarith [hv.1]⟩
  · push Not at hc; exact ⟨⟨hab, le_rfl⟩, fun v hv ↦ by change v * c ≥ b * c; nlinarith [hv.2]⟩

/-- Two-block constraint family `[-1, 0] × [0, 1]` for the convex intersection witness. -/
def convexInterC (i : Fin 2) : Set ℝ := if i = 0 then Icc (-1) 0 else Icc 0 1
/-- Defining formula for `convexInterC`. -/
theorem convexInterC_def : convexInterC = fun i ↦ if i = 0 then Icc (-1) 0 else Icc 0 1 := by rfl
/-- Coordinate evaluation of `convexInterC`. -/
@[simp, grind =] theorem convexInterC_apply (i : Fin 2) :
    convexInterC i = if i = 0 then Icc (-1 : ℝ) 0 else Icc 0 1 := by rfl

/-- Coordinate LMOs for `convexInterC`. -/
def convexInterLMO (i : Fin 2) : ℝ → ℝ := if i = 0 then intervalLMO (-1) 0 else intervalLMO 0 1
/-- Defining formula for `convexInterLMO`. -/
theorem convexInterLMO_def :
    convexInterLMO = fun i ↦ if i = 0 then intervalLMO (-1) 0 else intervalLMO 0 1 := by rfl
/-- Coordinate evaluation of `convexInterLMO`. -/
@[simp, grind =] theorem convexInterLMO_apply (i : Fin 2) :
    convexInterLMO i = if i = 0 then intervalLMO (-1) 0 else intervalLMO 0 1 := by rfl

/-- Convex two-block squared-distance objective `f(x) = (x 0 - x 1) ^ 2 / 2`. -/
def convexInterObj (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : ℝ := (x 0 - x 1) ^ 2 / 2
/-- Defining formula for `convexInterObj`. -/
theorem convexInterObj_def :
    convexInterObj = fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ (x 0 - x 1) ^ 2 / 2 := by rfl
/-- Evaluation of `convexInterObj`. -/
@[simp, grind =] theorem convexInterObj_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    convexInterObj x = (x 0 - x 1) ^ 2 / 2 := by rfl

/-- Riesz gradient `g(x) = (x 0 - x 1, x 1 - x 0)` of `convexInterObj`. -/
def convexInterGrad (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then x 0 - x 1 else x 1 - x 0)
/-- Defining formula for `convexInterGrad`. -/
theorem convexInterGrad_def : convexInterGrad = fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦
    WithLp.toLp 2 (fun i ↦ if i = 0 then x 0 - x 1 else x 1 - x 0) := by rfl
/-- Coordinate evaluation of `convexInterGrad`. -/
@[simp, grind =] theorem convexInterGrad_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    convexInterGrad x i = if i = 0 then x 0 - x 1 else x 1 - x 0 := by rfl

/-- **Intended-domain convex short-step BCFW witness:** two-block intersection objective
`f(x) = (x 0 - x 1) ^ 2 / 2` (`L = 2`) on `[-1, 0] × [0, 1]` under `qLazyBlocks 3` (`K = 3`). -/
theorem convexIntersection_shortStep_witness :
    let x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![-1, (1 / 4 : ℝ)]
    let x := shortStepBCFWIter convexInterLMO convexInterGrad (qLazyBlocks 3) 2 x₀
    0 < fullDiam convexInterC ∧ IsBlockIterative 3 (qLazyBlocks 3) ∧
      ConvexOn ℝ univ convexInterObj ∧ HasGrad convexInterObj convexInterGrad ∧
      IsSmoothOn 2 convexInterObj convexInterGrad univ ∧ x₀ ∈ prodSet convexInterC ∧
      (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∈ prodSet convexInterC ∧
      IsMinOn convexInterObj (prodSet convexInterC) 0 ∧
      0 < extraGap convexInterC convexInterGrad (qLazyBlocks 3) 3 x 0 ∧
      convexInterObj (x 3) - convexInterObj 0 ≤ 3 * 2 * fullDiam convexInterC ^ 2 / 2 -
        extraGap convexInterC convexInterGrad (qLazyBlocks 3) 3 x 0 ∧
      ∀ n : ℕ, 2 ≤ n → convexInterObj (x (n * 3)) - convexInterObj 0 ≤
        2 * 3 * 2 * fullDiam convexInterC ^ 2 / ((n - 1 : ℝ) + ∑ p ∈ Finset.Icc 1 n,
          (2 * extraGap convexInterC convexInterGrad (qLazyBlocks 3) 3 x (p * 3) /
              (convexInterObj (x 1) - convexInterObj 0) +
            (extraGap convexInterC convexInterGrad (qLazyBlocks 3) 3 x (p * 3) /
              (convexInterObj (x 1) - convexInterObj 0)) ^ 2)) := by
  intro x₀ x
  have hC_ne : ∀ i, (convexInterC i).Nonempty := fun i ↦ by fin_cases i <;> simp
  have hC_comp : ∀ i, IsCompact (convexInterC i) := fun i ↦ by
    fin_cases i <;> simpa using isCompact_Icc
  have hC_conv : ∀ i, Convex ℝ (convexInterC i) := fun i ↦ by
    fin_cases i <;> simpa using convex_Icc _ _
  have hlmo : ∀ i, IsCoordLMO (convexInterC i) (convexInterLMO i) := fun i ↦ by
    fin_cases i
    · simpa using isCoordLMO_intervalLMO (a := -1) (b := 0) (by norm_num)
    · simpa using isCoordLMO_intervalLMO (a := 0) (b := 1) (by norm_num)
  have hbi : IsBlockIterative 3 (qLazyBlocks 3) := isBlockIterative_qLazyBlocks (by norm_num)
  have hD_sq : fullDiam convexInterC ^ 2 = 2 := by
    rw [fullDiam_sq_eq_sum hC_ne (fun i ↦ (hC_comp i).isBounded), Fin.sum_univ_two]
    simp [Real.diam_Icc (by norm_num : (-1 : ℝ) ≤ 0), Real.diam_Icc (by norm_num : (0 : ℝ) ≤ 1)]
    norm_num
  have hD_pos : 0 < fullDiam convexInterC := by nlinarith [fullDiam_nonneg convexInterC, hD_sq]
  let w : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, -1]
  have hw_inner : ∀ y : PiLp 2 (fun _ : Fin 2 ↦ ℝ), ⟪w, y⟫ = y 0 - y 1 := fun y ↦ by
    simp [PiLp.inner_apply, Fin.sum_univ_two, w]; ring
  have hw_norm_sq : ‖w‖ ^ 2 = 2 := by simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, w]; norm_num
  have hgrad : HasGrad convexInterObj convexInterGrad := hasGrad_iff.2 fun y ↦ by
    have hmul := (((innerSL ℝ w).hasFDerivAt (x := y)).mul
      ((innerSL ℝ w).hasFDerivAt (x := y))).const_mul (1 / 2 : ℝ)
    have hfn : (fun z ↦ (1 / 2 : ℝ) * ((⇑(innerSL ℝ w) * ⇑(innerSL ℝ w)) z)) =
        convexInterObj := by ext z; simp [hw_inner]; ring
    have hclm : (1 / 2 : ℝ) • ((innerSL ℝ w y) • innerSL ℝ w + (innerSL ℝ w y) • innerSL ℝ w) =
        innerSL ℝ (convexInterGrad y) := by
      ext z; simp [PiLp.inner_apply, Fin.sum_univ_two, hw_inner]; ring
    rwa [hfn, hclm] at hmul
  have hf_conv : ConvexOn ℝ univ convexInterObj :=
    (convexOn_iff_inner_grad_le_sub convex_univ (hgrad.hasGradOn univ)).2 fun u _ v _ ↦ by
      have hid : (convexInterObj v - convexInterObj u) - ⟪convexInterGrad u, v - u⟫ =
          ((v 0 - v 1) - (u 0 - u 1)) ^ 2 / 2 := by
        simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
      linarith [sq_nonneg ((v 0 - v 1) - (u 0 - u 1))]
  have hsm : IsSmoothOn 2 convexInterObj convexInterGrad univ := isSmoothOn_iff.2 fun u _ v _ ↦ by
    have hid : (convexInterObj v - convexInterObj u) - ⟪convexInterGrad u, v - u⟫ =
        ⟪w, v - u⟫ ^ 2 / 2 := by simp [PiLp.inner_apply, Fin.sum_univ_two, w]; ring
    have hcs := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm w (v - u)) 2
    rw [sq_abs, mul_pow, hw_norm_sq] at hcs; linarith
  have hx₀_mem : x₀ ∈ prodSet convexInterC := mem_prodSet_iff.2 fun i ↦ by
    fin_cases i <;> simp [x₀]; norm_num
  have hxStar_mem : (0 : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) ∈ prodSet convexInterC :=
    mem_prodSet_iff.2 fun i ↦ by fin_cases i <;> simp
  have hxStar_min : IsMinOn convexInterObj (prodSet convexInterC) 0 := isMinOn_iff.2 fun y _ ↦ by
    rw [convexInterObj_apply, convexInterObj_apply]; norm_num; positivity
  have hx1_eq : x 1 = shortStepNext convexInterLMO convexInterGrad (qLazyBlocks 3 0) 2 x₀ := by
    simp [x]
  have hx1_0 : x 1 0 = -3 / 8 := by
    rw [hx1_eq, qLazyBlocks_of_mod_eq_zero (by norm_num),
      shortStepNext_apply_of_mem _ _ (Finset.mem_univ 0)]
    have hgx₀0 : convexInterGrad x₀ 0 = -5 / 4 := by simp [x₀]; norm_num
    have hlmo0 : convexInterLMO 0 (convexInterGrad x₀ 0) = 0 := by rw [hgx₀0]; simp; norm_num
    have hne : x₀ 0 ≠ convexInterLMO 0 (convexInterGrad x₀ 0) := by rw [hlmo0]; simp [x₀]
    rw [coordShortStep_of_ne_inner _ _ _ hne, hlmo0, hgx₀0]; simp [x₀]; norm_num
  have hx1_1 : x 1 1 = 0 := by
    rw [hx1_eq, qLazyBlocks_of_mod_eq_zero (by norm_num),
      shortStepNext_apply_of_mem _ _ (Finset.mem_univ 1)]
    have hgx₀1 : convexInterGrad x₀ 1 = 5 / 4 := by simp [x₀]; norm_num
    have hlmo1 : convexInterLMO 1 (convexInterGrad x₀ 1) = 0 := by rw [hgx₀1]; simp; norm_num
    have hne : x₀ 1 ≠ convexInterLMO 1 (convexInterGrad x₀ 1) := by rw [hlmo1]; simp [x₀]
    rw [coordShortStep_of_ne_inner _ _ _ hne, hlmo1, hgx₀1]; simp [x₀]; norm_num
  have hextra_pos : 0 < extraGap convexInterC convexInterGrad (qLazyBlocks 3) 3 x 0 := by
    rw [extraGap_def]
    have hx1_mem : x 1 ∈ prodSet convexInterC :=
      shortStepBCFWIter_mem_prodSet hC_conv hlmo (by norm_num) hx₀_mem 1
    have hx2_mem : x 2 ∈ prodSet convexInterC :=
      shortStepBCFWIter_mem_prodSet hC_conv hlmo (by norm_num) hx₀_mem 2
    rw [show Finset.Ico 1 3 = {1, 2} by decide, Finset.sum_pair (by decide)]
    have h2_nn : 0 ≤ partialFWGap convexInterC convexInterGrad
        (qLazyBlocks 3 (0 + 2 - 1) ∩ (Finset.Ico 2 3).biUnion (fun j ↦ qLazyBlocks 3 (0 + j)))
        (x (0 + 2)) := partialFWGap_nonneg (fun i _ ↦ (hC_comp i).isBounded) _ hx2_mem
    have h0_sub : ({0} : Finset (Fin 2)) ⊆
        qLazyBlocks 3 (0 + 1 - 1) ∩ (Finset.Ico 1 3).biUnion (fun j ↦ qLazyBlocks 3 (0 + j)) := by
      intro i hi; rw [Finset.mem_singleton.1 hi, Finset.mem_inter]
      exact ⟨by simp, Finset.mem_biUnion.2 ⟨1, by decide, by simp⟩⟩
    have h1_mono :=
      partialFWGap_mono (fun i ↦ (hC_comp i).isBounded) convexInterGrad hx1_mem h0_sub
    have h1_val : partialFWGap convexInterC convexInterGrad {0} (x 1) = 9 / 64 := by
      rw [partialFWGap_singleton_eq_inner_coordLMO (hlmo 0)]
      have hgx1 : convexInterGrad (x 1) 0 = -3 / 8 := by simp [hx1_0, hx1_1]
      have hlmo_x1 : convexInterLMO 0 (-3 / 8) = 0 := by simp; norm_num
      rw [hgx1, hlmo_x1, hx1_0]; norm_num
    simp only [zero_add] at h1_mono h2_nn ⊢; linarith
  refine ⟨hD_pos, hbi, hf_conv, hgrad, hsm, hx₀_mem, hxStar_mem, hxStar_min, hextra_pos, ?_, ?_⟩
  · have h1 := shortStepBCFWIter_sub_le_at_one hC_ne hC_comp hC_conv hlmo hbi (by norm_num)
      hf_conv hgrad hsm hx₀_mem hxStar_mem hxStar_min
    push_cast at h1; exact h1
  · intro n hn
    have h2 := shortStepBCFWIter_sub_le_of_two_le hC_ne hC_comp hC_conv hlmo hbi (by norm_num)
      hf_conv hgrad hsm hx₀_mem hxStar_mem hxStar_min hn
    push_cast at h2; exact h2
end ConvexWitness

end Papers.arxiv_2409_06931
end
end

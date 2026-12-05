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

public import Papers.arxiv_2409_06931.ConvexShortStep

import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Short-Step Block-Coordinate Frank–Wolfe on Nonconvex Smooth Objectives

Blockwise descent, single-step and `K`-window Huber perspective progress bounds, finite-horizon
minimum/average Frank–Wolfe gap convergence rates across linear and sublinear regimes, asymptotic
subsequential stationarity of accumulation points, and a two-block indefinite difference-of-
quadratics `q`-lazy witness for short-step block-coordinate Frank–Wolfe (BCFW) on nonconvex
objectives with Lipschitz-continuous gradients under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2409_06931.mul_norm_sub_shortStepBCFWIter_sq_le_inner`,
  `Papers.arxiv_2409_06931.shortStepBCFWIter_descent_bounds`,
  `Papers.arxiv_2409_06931.mul_norm_sub_shortStepBCFWIter_sq_div_two_le_sub`,
  `Papers.arxiv_2409_06931.antitone_f_shortStepBCFWIter`: blockwise descent and antitonicity.
* `Papers.arxiv_2409_06931.progressP_le_two_mul_sub_shortStepBCFWIter`,
  `Papers.arxiv_2409_06931.huberPerspective_div_two_le_sub_shortStepBCFWIter`: single-step and
  `K`-window nonconvex Huber progress bounds.
* `Papers.arxiv_2409_06931.sum_fwGap_add_extraGap_le_nonconvex`,
  `Papers.arxiv_2409_06931.avg_fwGap_le_nonconvex`,
  `Papers.arxiv_2409_06931.nonconvex_shortStepBCFWIter_rate`,
  `Papers.arxiv_2409_06931.avg_fwGap_le_nonconvex_of_fullDiam_pos`: finite-horizon Frank–Wolfe
  gap convergence bounds.
* `Papers.arxiv_2409_06931.exists_ge_fwGap_lt_shortStepBCFWIter`,
  `Papers.arxiv_2409_06931.exists_subseq_fwGap_tendsto_zero_and_stationary`: tail gap vanishing
  and stationarity of accumulation points.
* `Papers.arxiv_2409_06931.nonconvexDiffQuad_shortStep_witness`: two-block indefinite
  difference-of-quadratics `q`-lazy short-step BCFW witness.

## Source correspondence

Sections 3 (`\label{sec:ss}`, Lemmas 3.1 `\label{l:d}` and 3.2 `\label{lem:batch-progress}`,
Theorem 3.1 `\label{t:ncv-conv}`, `\eqref{e:ncv-conv2}`) and 4.2 of Gábor
Braun, Jannis Halbey, Sebastian Pokutta, and Zev Woodstock, *Flexible block-iterative analysis for
the Frank-Wolfe algorithm*, `arXiv:2409.06931v3`
(`block-arxiv3.tex`, lines 1731–1949 and 2602–2654).
-/

public section
noncomputable section
open Filter Metric Set Topology
open scoped BigOperators RealInnerProductSpace

namespace Papers.arxiv_2409_06931

section NonconvexShortStep
variable {I : Type*} [Fintype I] {H : I → Type*}
  [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℝ (H i)]
  {C : ∀ i, Set (H i)} {lmo : ∀ i, H i → H i} {f : PiLp 2 H → ℝ} {g : PiLp 2 H → PiLp 2 H}
  {blocks : ℕ → Finset I} {K : ℕ} {L : ℝ} {x₀ : PiLp 2 H}

private lemma partialFWGap_eq_zero_of_fullDiam_eq_zero (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hD0 : fullDiam C = 0) (g : PiLp 2 H → PiLp 2 H)
    (J : Finset I) {z : PiLp 2 H} (hz : z ∈ prodSet C) : partialFWGap C g J z = 0 := by
  refine le_antisymm ((partialFWGap_le_iff (fun i _ ↦ hC_ne i) (fun i _ ↦ hC_bdd i) g z).2
    fun v hv ↦ ?_) (partialFWGap_nonneg (fun i _ ↦ hC_bdd i) g hz)
  have hdiff : blockProj J z - v = 0 := norm_eq_zero.1 <| le_antisymm
    ((norm_sub_le_fullDiam_of_mem_partialProdSet hC_ne hC_bdd
      (blockProj_mem_partialProdSet J hz) hv).trans hD0.le) (norm_nonneg _)
  rw [hdiff, inner_zero_right]

private lemma fwGap_eq_zero_of_fullDiam_eq_zero (hC_ne : ∀ i, (C i).Nonempty)
    (hC_bdd : ∀ i, Bornology.IsBounded (C i)) (hD0 : fullDiam C = 0) (g : PiLp 2 H → PiLp 2 H)
    {z : PiLp 2 H} (hz : z ∈ prodSet C) : fwGap C g z = 0 := by
  rw [← partialFWGap_univ]
  exact partialFWGap_eq_zero_of_fullDiam_eq_zero hC_ne hC_bdd hD0 g Finset.univ hz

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

private lemma sum_range_sub_mul (φ : ℕ → ℝ) (n K : ℕ) :
    ∑ p ∈ Finset.range n, (φ (p * K) - φ ((p + 1) * K)) = φ 0 - φ (n * K) := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; ring

private lemma sum_Icc_const_mul_fullDiam_sq (hK : 0 < K) (L D2 : ℝ) :
    (∑ _k ∈ Finset.Icc 1 K, L * D2) = (K : ℝ) * L * D2 := by
  rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, show K + 1 - 1 = K by omega, mul_assoc]

/-- **Short-step directional curvature dominance** along `shortStepBCFWIter` without convexity. -/
theorem mul_norm_sub_shortStepBCFWIter_sq_le_inner (g : PiLp 2 H → PiLp 2 H)
    (blocks : ℕ → Finset I) (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hL : 0 < L) (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    L * ‖shortStepBCFWIter lmo g blocks L x₀ t -
        shortStepBCFWIter lmo g blocks L x₀ (t + 1)‖ ^ 2 ≤
      ⟪g (shortStepBCFWIter lmo g blocks L x₀ t),
        shortStepBCFWIter lmo g blocks L x₀ t - shortStepBCFWIter lmo g blocks L x₀ (t + 1)⟫ := by
  rw [shortStepBCFWIter_succ]
  exact mul_norm_sub_shortStepNext_sq_le (fun i _ ↦ hlmo i)
    (shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ t) hL

/-- **Nonconvex blockwise descent bounds** for `L`-smooth `f` on `prodSet C`. -/
theorem shortStepBCFWIter_descent_bounds (blocks : ℕ → Finset I)
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hsm : IsSmoothOn L f g (prodSet C)) (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    L * ‖shortStepBCFWIter lmo g blocks L x₀ t -
        shortStepBCFWIter lmo g blocks L x₀ (t + 1)‖ ^ 2 / 2 ≤
      ⟪g (shortStepBCFWIter lmo g blocks L x₀ t),
        shortStepBCFWIter lmo g blocks L x₀ t -
          shortStepBCFWIter lmo g blocks L x₀ (t + 1)⟫ / 2 ∧
      ⟪g (shortStepBCFWIter lmo g blocks L x₀ t),
        shortStepBCFWIter lmo g blocks L x₀ t -
          shortStepBCFWIter lmo g blocks L x₀ (t + 1)⟫ / 2 ≤
      f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + 1)) := by
  have hcurv := mul_norm_sub_shortStepBCFWIter_sq_le_inner g blocks hC_conv hlmo hL hx₀ t
  have hquad := hsm.le_sub
    (shortStepBCFWIter_mem_prodSet (g := g) (blocks := blocks) hC_conv hlmo hL hx₀ t)
    (shortStepBCFWIter_mem_prodSet (g := g) (blocks := blocks) hC_conv hlmo hL hx₀ (t + 1))
  exact ⟨by linarith, by linarith⟩

/-- Squared-displacement descent `L * ‖x t - x (t + 1)‖ ^ 2 / 2 ≤ f (x t) - f (x (t + 1))`. -/
theorem mul_norm_sub_shortStepBCFWIter_sq_div_two_le_sub (blocks : ℕ → Finset I)
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hsm : IsSmoothOn L f g (prodSet C)) (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    L * ‖shortStepBCFWIter lmo g blocks L x₀ t -
        shortStepBCFWIter lmo g blocks L x₀ (t + 1)‖ ^ 2 / 2 ≤
      f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + 1)) := by
  obtain ⟨h1, h2⟩ := shortStepBCFWIter_descent_bounds blocks hC_conv hlmo hL hsm hx₀ t
  exact h1.trans h2

/-- **Objective antitonicity of short-step BCFW** for `L`-smooth `f` on `prodSet C`. -/
theorem antitone_f_shortStepBCFWIter (blocks : ℕ → Finset I)
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hsm : IsSmoothOn L f g (prodSet C)) (hx₀ : x₀ ∈ prodSet C) :
    Antitone (fun t ↦ f (shortStepBCFWIter lmo g blocks L x₀ t)) := by
  refine antitone_nat_of_succ_le fun t ↦ ?_
  have h := mul_norm_sub_shortStepBCFWIter_sq_div_two_le_sub blocks hC_conv hlmo hL hsm hx₀ t
  have hnn : 0 ≤ L * ‖shortStepBCFWIter lmo g blocks L x₀ t -
      shortStepBCFWIter lmo g blocks L x₀ (t + 1)‖ ^ 2 / 2 := by positivity
  linarith

/-- **Single-step nonconvex composite progress** for `L`-Lipschitz gradient on `prodSet C`. -/
theorem progressP_le_two_mul_sub_shortStepBCFWIter (blocks : ℕ → Finset I)
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    progressP g blocks (fun _ ↦ L) (shortStepBCFWIter lmo g blocks L x₀) t ≤
      2 * (f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + 1))) := by
  classical
  set x := shortStepBCFWIter lmo g blocks L x₀
  have hsm := isSmoothOn_of_lipschitzGradOn (convex_prodSet hC_conv) hf_grad hg_lip
  have hxt : x t ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ t
  have hxt1 : x (t + 1) ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ (t + 1)
  have h5 : ⟪g (x t), x t - x (t + 1)⟫ - L * ‖x t - x (t + 1)‖ ^ 2 / 2 ≤
      f (x t) - f (x (t + 1)) := by linarith [hsm.le_sub hxt hxt1]
  have hcompl_sq : ‖blockProj (Finset.univ \ blocks t) (g (x t) - g (x (t + 1)))‖ ^ 2 /
      (2 * L) ≤ L * ‖x t - x (t + 1)‖ ^ 2 / 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _)
      ((norm_blockProj_le (Finset.univ \ blocks t) (g (x t) - g (x (t + 1)))).trans
        (hg_lip (x t) hxt (x (t + 1)) hxt1)) 2
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans_eq
      (by rw [mul_pow]; field_simp [hL.ne'])
  have h6 := hcompl_sq.trans
    (mul_norm_sub_shortStepBCFWIter_sq_div_two_le_sub blocks hC_conv hlmo hL hsm hx₀ t)
  rw [progressP_def]; linarith

/-- **`K`-window nonconvex Huber progress bound** for `L`-Lipschitz gradient on `prodSet C`. -/
theorem huberPerspective_div_two_le_sub_shortStepBCFWIter
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    Optimization.huberPerspective
        (fwGap C g (shortStepBCFWIter lmo g blocks L x₀ t) +
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) t)
        ((K : ℝ) * L * fullDiam C ^ 2) / 2 ≤
      f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + K)) := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  have hwin := huberPerspective_fwGap_le_sum_progressP (M := fun _ ↦ L) (x := x) (t := t) hbi
    (fun _ _ ↦ hL) (fun k _ ↦ shortStepBCFWIter_succ lmo g blocks L x₀ (t + k)) hC_ne
    (fun i ↦ (hC_comp i).isBounded) hC_conv hlmo
    (shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ t)
  rw [sum_Icc_const_mul_fullDiam_sq hbi.pos] at hwin
  have hsum : ∑ k ∈ Finset.range K, progressP g blocks (fun _ ↦ L) x (t + k) ≤
      2 * (f (x t) - f (x (t + K))) := (Finset.sum_le_sum fun k _ ↦
    progressP_le_two_mul_sub_shortStepBCFWIter blocks hC_conv hlmo hL hf_grad hg_lip hx₀
      (t + k)).trans_eq (by rw [← Finset.mul_sum, sum_range_sub_shift (fun m ↦ f (x m)) t K])
  linarith

private lemma four_mul_progressP_le_seven_mul_sub (blocks : ℕ → Finset I)
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    4 * progressP g blocks (fun _ ↦ L) (shortStepBCFWIter lmo g blocks L x₀) t ≤
      7 * (f (shortStepBCFWIter lmo g blocks L x₀ t) -
        f (shortStepBCFWIter lmo g blocks L x₀ (t + 1))) := by
  classical
  set x := shortStepBCFWIter lmo g blocks L x₀; set I_t := blocks t; set Δ := x t - x (t + 1)
  set z : PiLp 2 H := (1 / 2 : ℝ) • x t + (1 / 2 : ℝ) • x (t + 1)
  have hsm := isSmoothOn_of_lipschitzGradOn (convex_prodSet hC_conv) hf_grad hg_lip
  have hxt : x t ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ t
  have hxt1 : x (t + 1) ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ (t + 1)
  have hz : z ∈ prodSet C :=
    (convex_prodSet hC_conv) hxt hxt1 (by norm_num) (by norm_num) (by norm_num)
  have hxz : x t - z = (1 / 2 : ℝ) • Δ := by simp [z, Δ]; module
  have hzy : z - x (t + 1) = (1 / 2 : ℝ) • Δ := by simp [z, Δ]; module
  have hnxz : ‖x t - z‖ = (1 / 2 : ℝ) * ‖Δ‖ := by
    rw [hxz, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hnzy : ‖z - x (t + 1)‖ = (1 / 2 : ℝ) * ‖Δ‖ := by
    rw [hzy, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hsm1 := hsm.le_sub hxt hz; have hsm2 := hsm.le_sub hz hxt1
  rw [hxz, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hsm1
  rw [hzy, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (by norm_num)] at hsm2
  set u := g (x t) - g z; set v := g z - g (x (t + 1))
  set p := ‖blockProj I_t u‖; set q := ‖blockProj (Finset.univ \ I_t) u‖
  have hΔ_proj : blockProj I_t Δ = Δ := by
    dsimp [Δ, x]; rw [shortStepBCFWIter_succ]; exact blockProj_sub_shortStepNext lmo g I_t L (x t)
  have huΔ : ⟪u, Δ⟫ ≤ p * ‖Δ‖ := by
    nth_rw 1 [← hΔ_proj]; rw [inner_blockProj_right, ← inner_blockProj_left]
    exact real_inner_le_norm (blockProj I_t u) Δ
  have hmid_sub : ⟪g (x t), Δ⟫ - (1 / 2 : ℝ) * p * ‖Δ‖ - (L / 4) * ‖Δ‖ ^ 2 ≤
      f (x t) - f (x (t + 1)) := by
    have hsplit : (1 / 2 : ℝ) * ⟪g (x t), Δ⟫ + (1 / 2 : ℝ) * ⟪g z, Δ⟫ =
        ⟪g (x t), Δ⟫ - (1 / 2 : ℝ) * ⟪u, Δ⟫ := by dsimp [u]; rw [inner_sub_left]; ring
    nlinarith [hsm1, hsm2, hsplit, mul_le_mul_of_nonneg_right huΔ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  have hu_norm : ‖u‖ ≤ (L / 2) * ‖Δ‖ := by
    have h := hg_lip (x t) hxt z hz; rw [hnxz] at h; linarith
  have hv_norm : ‖v‖ ≤ (L / 2) * ‖Δ‖ := by
    have h := hg_lip z hz (x (t + 1)) hxt1; rw [hnzy] at h; linarith
  have hpq_sq : p ^ 2 + q ^ 2 ≤ (L * ‖Δ‖) ^ 2 / 4 := by
    have hpyth := norm_sq_eq_norm_blockProj_sq_add_compl I_t u
    linarith [pow_le_pow_left₀ (norm_nonneg u) hu_norm 2,
      show ((L / 2) * ‖Δ‖) ^ 2 = (L * ‖Δ‖) ^ 2 / 4 by ring]
  have hcompl_le : ‖blockProj (Finset.univ \ I_t) (g (x t) - g (x (t + 1)))‖ ≤
      q + (L / 2) * ‖Δ‖ := by
    rw [show g (x t) - g (x (t + 1)) = u + v by simp [u, v], blockProj_add]
    exact (norm_add_le _ _).trans
      (add_le_add le_rfl ((norm_blockProj_le (Finset.univ \ I_t) v).trans hv_norm))
  have hcompl_sq : ‖blockProj (Finset.univ \ I_t) (g (x t) - g (x (t + 1)))‖ ^ 2 / (2 * L) ≤
      (q + (L / 2) * ‖Δ‖) ^ 2 / (2 * L) :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hcompl_le 2) (by positivity)
  have hP_le : L * progressP g blocks (fun _ ↦ L) x t ≤ L * ⟪g (x t), Δ⟫ -
      (1 / 2 : ℝ) * (L * ‖Δ‖) ^ 2 + (1 / 2 : ℝ) * (q + (1 / 2 : ℝ) * (L * ‖Δ‖)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcompl_sq hL.le
    have hrhs : L * ((q + (L / 2) * ‖Δ‖) ^ 2 / (2 * L)) =
        (1 / 2 : ℝ) * (q + (1 / 2 : ℝ) * (L * ‖Δ‖)) ^ 2 := by field_simp [hL.ne']
    rw [progressP_def]
    linarith [mul_le_mul_of_nonneg_left (le_refl (⟪g (x t), Δ⟫ - L * ‖Δ‖ ^ 2 / 2)) hL.le, hmul,
      hrhs, show L * (⟪g (x t), Δ⟫ - L * ‖Δ‖ ^ 2 / 2) =
        L * ⟪g (x t), Δ⟫ - (1 / 2 : ℝ) * (L * ‖Δ‖) ^ 2 by ring]
  have hcurv : (L * ‖Δ‖) ^ 2 ≤ L * ⟪g (x t), Δ⟫ := by
    have h := mul_le_mul_of_nonneg_left
      (mul_norm_sub_shortStepBCFWIter_sq_le_inner g blocks hC_conv hlmo hL hx₀ t) hL.le
    linarith [show L * (L * ‖Δ‖ ^ 2) = (L * ‖Δ‖) ^ 2 by ring]
  have hf_le : L * ⟪g (x t), Δ⟫ - (1 / 2 : ℝ) * p * (L * ‖Δ‖) - (1 / 4 : ℝ) * (L * ‖Δ‖) ^ 2 ≤
      L * (f (x t) - f (x (t + 1))) := by
    have h := mul_le_mul_of_nonneg_left hmid_sub hL.le
    linarith [show L * (⟪g (x t), Δ⟫ - (1 / 2 : ℝ) * p * ‖Δ‖ - (L / 4) * ‖Δ‖ ^ 2) =
      L * ⟪g (x t), Δ⟫ - (1 / 2 : ℝ) * p * (L * ‖Δ‖) - (1 / 4 : ℝ) * (L * ‖Δ‖) ^ 2 by ring]
  set DΔ := L * ‖Δ‖; set AΔ := L * ⟪g (x t), Δ⟫
  have hsos : 0 ≤ 7 * (AΔ - (1 / 2 : ℝ) * p * DΔ - (1 / 4 : ℝ) * DΔ ^ 2) -
      4 * (AΔ - (1 / 2 : ℝ) * DΔ ^ 2 + (1 / 2 : ℝ) * (q + (1 / 2 : ℝ) * DΔ) ^ 2) := by
    have hid : 7 * (AΔ - (1 / 2 : ℝ) * p * DΔ - (1 / 4 : ℝ) * DΔ ^ 2) -
        4 * (AΔ - (1 / 2 : ℝ) * DΔ ^ 2 + (1 / 2 : ℝ) * (q + (1 / 2 : ℝ) * DΔ) ^ 2) =
        3 * (AΔ - DΔ ^ 2) + 5 * (DΔ ^ 2 / 4 - p ^ 2 - q ^ 2) +
          5 * (p - (7 / 20 : ℝ) * DΔ) ^ 2 + 3 * (q - (1 / 3 : ℝ) * DΔ) ^ 2 +
          (133 / 240 : ℝ) * DΔ ^ 2 := by ring
    rw [hid]; nlinarith [sq_nonneg (p - (7 / 20 : ℝ) * DΔ), sq_nonneg (q - (1 / 3 : ℝ) * DΔ),
      sq_nonneg DΔ, hcurv, hpq_sq]
  have hL_ineq : L * (4 * progressP g blocks (fun _ ↦ L) x t) ≤
      L * (7 * (f (x t) - f (x (t + 1)))) := by linarith
  exact le_of_mul_le_mul_left hL_ineq hL

/-- Boundedness below of `f '' prodSet C` for compact factor sets and differentiable `f`. -/
theorem bddBelow_image_prodSet (hC_comp : ∀ i, IsCompact (C i))
    (hf_grad : HasGradOn f g (prodSet C)) : BddBelow (f '' prodSet C) := by
  exact ((isCompact_prodSet hC_comp).image_of_continuousOn hf_grad.continuousOn).bddBelow

/-- Nonnegativity of `f z - sInf (f '' prodSet C)` for any feasible point `z ∈ prodSet C`. -/
theorem sub_sInf_image_prodSet_nonneg (hC_comp : ∀ i, IsCompact (C i))
    (hf_grad : HasGradOn f g (prodSet C)) {z : PiLp 2 H} (hz : z ∈ prodSet C) :
    0 ≤ f z - sInf (f '' prodSet C) := by
  exact sub_nonneg.2 (csInf_le (bddBelow_image_prodSet hC_comp hf_grad) (mem_image_of_mem f hz))

/-- Telescoping progress `f x₀ - f (x t)` is bounded above by `f x₀ - sInf (f '' prodSet C)`. -/
theorem sub_shortStepBCFWIter_le_sub_sInf (blocks : ℕ → Finset I) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i)) (hL : 0 < L)
    (hf_grad : HasGradOn f g (prodSet C)) (hx₀ : x₀ ∈ prodSet C) (t : ℕ) :
    f x₀ - f (shortStepBCFWIter lmo g blocks L x₀ t) ≤ f x₀ - sInf (f '' prodSet C) := by
  have hmem := shortStepBCFWIter_mem_prodSet (g := g) (blocks := blocks) hC_conv hlmo hL hx₀ t
  linarith [sub_sInf_image_prodSet_nonneg hC_comp hf_grad hmem]

/-- Minimum-to-average inequality over `p ∈ Finset.range n` (`1 ≤ n`). -/
theorem inf'_fwGap_le_avg_fwGap (C : ∀ i, Set (H i)) (g : PiLp 2 H → PiLp 2 H)
    (x : ℕ → PiLp 2 H) (K : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.range n).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun p ↦ fwGap C g (x (p * K))) ≤
      (1 / (n : ℝ)) * ∑ p ∈ Finset.range n, fwGap C g (x (p * K)) := by
  set m := (Finset.range n).inf' (Finset.nonempty_range_iff.2 (by omega))
    (fun p ↦ fwGap C g (x (p * K)))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hsum : (n : ℝ) * m ≤ ∑ p ∈ Finset.range n, fwGap C g (x (p * K)) := by
    simpa using Finset.sum_le_sum (f := fun _ ↦ m) fun p hp ↦
      Finset.inf'_le (fun q ↦ fwGap C g (x (q * K))) hp
  exact ((le_div_iff₀' hn_pos).2 hsum).trans_eq (one_div_mul_eq_div _ _).symm

/-- **Finite-horizon cumulative Frank–Wolfe + reactivation gap bound** for nonconvex BCFW. -/
theorem sum_fwGap_add_extraGap_le_nonconvex
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) {n : ℕ} (hn : 1 ≤ n) :
    (∑ p ∈ Finset.range n, (fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K)) +
        extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K))) ≤
      if (n : ℝ) * ((K : ℝ) * L * fullDiam C ^ 2) ≤ 2 * (f x₀ - sInf (f '' prodSet C)) then
        2 * (f x₀ - sInf (f '' prodSet C)) + (n : ℝ) * ((K : ℝ) * L * fullDiam C ^ 2) / 2
      else
        2 * fullDiam C * Real.sqrt ((f x₀ - sInf (f '' prodSet C)) * (n : ℝ) * (K : ℝ) * L) := by
  set x := shortStepBCFWIter lmo g blocks L x₀; set H₀ := f x₀ - sInf (f '' prodSet C)
  have hC_bdd : ∀ i, Bornology.IsBounded (C i) := fun i ↦ (hC_comp i).isBounded
  have hx_mem : ∀ t, x t ∈ prodSet C := shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀
  have hH₀_nn : 0 ≤ H₀ := sub_sInf_image_prodSet_nonneg hC_comp hf_grad hx₀
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · have hsum0 : ∑ p ∈ Finset.range n, (fwGap C g (x (p * K)) + extraGap C g blocks K x (p * K)) =
        0 := Finset.sum_eq_zero fun p _ ↦ by
      rw [fwGap_eq_zero_of_fullDiam_eq_zero hC_ne hC_bdd hD0.symm g (hx_mem (p * K)),
        extraGap_eq_zero_of_fullDiam_eq_zero hC_ne hC_bdd hD0.symm g blocks K
          fun k _ ↦ hx_mem (p * K + k), add_zero]
    rw [hsum0, ← hD0]; simp [hH₀_nn]
  · set b₁ := (K : ℝ) * L * fullDiam C ^ 2; set B := (n : ℝ) * b₁
    set S := ∑ p ∈ Finset.range n, (fwGap C g (x (p * K)) + extraGap C g blocks K x (p * K))
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
    have hb₁_pos : 0 < b₁ := by positivity
    have hB_pos : 0 < B := mul_pos hn_pos hb₁_pos
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun p _ ↦ add_nonneg
      (fwGap_nonneg hC_bdd g (hx_mem (p * K)))
      (extraGap_nonneg hC_bdd fun k _ ↦ hx_mem (p * K + k))
    have hsubadd : Optimization.huberPerspective S B ≤ ∑ p ∈ Finset.range n,
        Optimization.huberPerspective (fwGap C g (x (p * K)) + extraGap C g blocks K x (p * K))
          b₁ := by
      rw [show B = ∑ _p ∈ Finset.range n, b₁ by simp [B]]
      exact Optimization.huberPerspective_sum_le_of_pos (Finset.range n) _ _ fun _ _ ↦ hb₁_pos
    have htel_H₀ : f (x 0) - f (x (n * K)) ≤ H₀ := by
      dsimp only [x]; rw [shortStepBCFWIter_zero]
      exact sub_shortStepBCFWIter_le_sub_sInf blocks hC_comp hC_conv hlmo hL hf_grad hx₀ (n * K)
    have hstep2 : ∀ p, Optimization.huberPerspective
        (fwGap C g (x (p * K)) + extraGap C g blocks K x (p * K)) b₁ ≤
        2 * (f (x (p * K)) - f (x ((p + 1) * K))) := fun p ↦ by
      have h := huberPerspective_div_two_le_sub_shortStepBCFWIter hC_ne hC_comp hC_conv hlmo
        hbi hL hf_grad hg_lip hx₀ (p * K)
      rw [show p * K + K = (p + 1) * K by ring] at h; linarith
    have hpersp_2H₀ : Optimization.huberPerspective S B ≤ 2 * H₀ := by
      refine hsubadd.trans ((Finset.sum_le_sum fun p _ ↦ hstep2 p).trans ?_)
      rw [← Finset.mul_sum, sum_range_sub_mul (fun m ↦ f (x m)) n K]; linarith
    split_ifs with hcond
    · exact (Optimization.huberPerspective_le_iff_of_half_le hB_pos hS_nn (by linarith)).1
        hpersp_2H₀
    · push Not at hcond
      have hpersp_74 : Optimization.huberPerspective S B ≤ (7 / 4 : ℝ) * H₀ := by
        have hstep_74 : ∀ p, Optimization.huberPerspective
            (fwGap C g (x (p * K)) + extraGap C g blocks K x (p * K)) b₁ ≤
            (7 / 4 : ℝ) * (f (x (p * K)) - f (x ((p + 1) * K))) := fun p ↦ by
          have hwin := huberPerspective_fwGap_le_sum_progressP (M := fun _ ↦ L) (x := x)
            (t := p * K) hbi (fun _ _ ↦ hL)
            (fun k _ ↦ shortStepBCFWIter_succ lmo g blocks L x₀ (p * K + k)) hC_ne
            hC_bdd hC_conv hlmo (hx_mem (p * K))
          rw [sum_Icc_const_mul_fullDiam_sq hbi.pos] at hwin
          have h4 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range K) ↦
            four_mul_progressP_le_seven_mul_sub blocks hC_conv hlmo hL hf_grad hg_lip hx₀
              (p * K + k)
          rw [← Finset.mul_sum, ← Finset.mul_sum,
            sum_range_sub_shift (fun m ↦ f (x m)) (p * K) K,
            show p * K + K = (p + 1) * K by ring] at h4
          exact hwin.trans (by linarith)
        refine hsubadd.trans ((Finset.sum_le_sum fun p _ ↦ hstep_74 p).trans ?_)
        rw [← Finset.mul_sum, sum_range_sub_mul (fun m ↦ f (x m)) n K]; linarith
      have hS_le_sqrt : S ≤ Real.sqrt (4 * B * H₀) := by
        rcases le_or_gt ((7 / 4 : ℝ) * H₀) (B / 2) with hle | hgt
        · exact ((Optimization.huberPerspective_le_iff_of_le_half hB_pos hS_nn
            (by positivity) hle).1 hpersp_74).trans
            (Real.sqrt_le_sqrt (by nlinarith [hB_pos.le, hH₀_nn]))
        · refine ((Optimization.huberPerspective_le_iff_of_half_le hB_pos hS_nn hgt.le).1
            hpersp_74).trans (Real.le_sqrt_of_sq_le ?_)
          have hid : 4 * B * H₀ - ((7 / 4 : ℝ) * H₀ + B / 2) ^ 2 =
              (49 / 16 : ℝ) * (H₀ - (2 / 7 : ℝ) * B) * ((1 / 2 : ℝ) * B - H₀) +
                (B / 32) * (6 * B - 5 * H₀) := by ring
          have hnn : 0 ≤ 4 * B * H₀ - ((7 / 4 : ℝ) * H₀ + B / 2) ^ 2 := by
            rw [hid]; exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith))
              (by linarith)) (mul_nonneg (by positivity) (by linarith))
          linarith
      refine hS_le_sqrt.trans_eq ?_
      rw [show 4 * B * H₀ = (2 * fullDiam C) ^ 2 * (H₀ * (n : ℝ) * (K : ℝ) * L) by
        dsimp [B, b₁]; ring, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]

/-- **Average Frank–Wolfe gap bound for nonconvex short-step BCFW** over `n ≥ 1` windows. -/
theorem avg_fwGap_le_nonconvex
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * ∑ p ∈ Finset.range n,
        fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K)) ≤
      if (n : ℝ) * ((K : ℝ) * L * fullDiam C ^ 2) ≤ 2 * (f x₀ - sInf (f '' prodSet C)) then
        (2 * (f x₀ - sInf (f '' prodSet C)) - ∑ p ∈ Finset.range n,
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K)) / (n : ℝ) +
          (K : ℝ) * L * fullDiam C ^ 2 / 2
      else 2 * fullDiam C * Real.sqrt ((f x₀ - sInf (f '' prodSet C)) * (K : ℝ) * L / (n : ℝ)) -
        (∑ p ∈ Finset.range n,
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K)) / (n : ℝ) := by
  set x := shortStepBCFWIter lmo g blocks L x₀; set H₀ := f x₀ - sInf (f '' prodSet C)
  set S_G := ∑ p ∈ Finset.range n, fwGap C g (x (p * K))
  set S_A := ∑ p ∈ Finset.range n, extraGap C g blocks K x (p * K)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (by omega)
  have hH₀_nn : 0 ≤ H₀ := sub_sInf_image_prodSet_nonneg hC_comp hf_grad hx₀
  have hcum := sum_fwGap_add_extraGap_le_nonconvex hC_ne hC_comp hC_conv hlmo hbi hL hf_grad
    hg_lip hx₀ hn
  rw [Finset.sum_add_distrib] at hcum; change S_G + S_A ≤ _ at hcum
  split_ifs at hcum ⊢ with hcond
  · have hdiv := div_le_div_of_nonneg_right (le_sub_iff_add_le.2 hcum) hn_pos.le
    refine (one_div_mul_eq_div (n : ℝ) S_G).trans_le (hdiv.trans_eq ?_)
    field_simp [hn_pos.ne']; ring
  · have hdiv := div_le_div_of_nonneg_right (le_sub_iff_add_le.2 hcum) hn_pos.le
    have hsqrt_div : Real.sqrt (H₀ * (n : ℝ) * (K : ℝ) * L) / (n : ℝ) =
        Real.sqrt (H₀ * (K : ℝ) * L / (n : ℝ)) := by
      have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
      have harg : H₀ * (n : ℝ) * (K : ℝ) * L =
          (H₀ * (K : ℝ) * L / (n : ℝ)) * (n : ℝ) ^ 2 := by field_simp [hn_pos.ne']
      rw [harg, Real.sqrt_mul (by positivity), Real.sqrt_sq hn_pos.le,
        mul_div_cancel_right₀ _ hn_pos.ne']
    refine (one_div_mul_eq_div (n : ℝ) S_G).trans_le (hdiv.trans_eq ?_)
    rw [sub_div, mul_div_assoc, hsqrt_div]

/-- **Full finite-horizon nonconvex BCFW convergence guarantee** over `n ≥ 1` windows. -/
theorem nonconvex_shortStepBCFWIter_rate
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) {n : ℕ} (hn : 1 ≤ n) :
    (Finset.range n).inf' (Finset.nonempty_range_iff.2 (by omega))
        (fun p ↦ fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K))) ≤
      (1 / (n : ℝ)) * ∑ p ∈ Finset.range n,
        fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K)) ∧
    (1 / (n : ℝ)) * ∑ p ∈ Finset.range n,
        fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K)) ≤
      if (n : ℝ) * ((K : ℝ) * L * fullDiam C ^ 2) ≤ 2 * (f x₀ - sInf (f '' prodSet C)) then
        (2 * (f x₀ - sInf (f '' prodSet C)) - ∑ p ∈ Finset.range n,
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K)) / (n : ℝ) +
          (K : ℝ) * L * fullDiam C ^ 2 / 2
      else 2 * fullDiam C * Real.sqrt ((f x₀ - sInf (f '' prodSet C)) * (K : ℝ) * L / (n : ℝ)) -
        (∑ p ∈ Finset.range n,
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K)) / (n : ℝ) := by
  exact ⟨inf'_fwGap_le_avg_fwGap C g _ K hn,
    avg_fwGap_le_nonconvex hC_ne hC_comp hC_conv hlmo hbi hL hf_grad hg_lip hx₀ hn⟩

omit [∀ i, InnerProductSpace ℝ (H i)] in
/-- Equivalence between product and quotient regime thresholds when `0 < fullDiam C`. -/
theorem nonconvex_regime_iff_of_fullDiam_pos {H₀ : ℝ}
    (hK : 0 < K) (hL : 0 < L) (hD : 0 < fullDiam C) (n : ℕ) :
    (n : ℝ) * ((K : ℝ) * L * fullDiam C ^ 2) ≤ 2 * H₀ ↔
      (n : ℝ) ≤ 2 * H₀ / ((K : ℝ) * L * fullDiam C ^ 2) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hK
  exact (le_div_iff₀ (by positivity : 0 < (K : ℝ) * L * fullDiam C ^ 2)).symm

/-- Quotient-threshold form of the nonconvex average gap bound when `0 < fullDiam C`. -/
theorem avg_fwGap_le_nonconvex_of_fullDiam_pos
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hD : 0 < fullDiam C)
    (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) {n : ℕ} (hn : 1 ≤ n) :
    (1 / (n : ℝ)) * ∑ p ∈ Finset.range n,
        fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K)) ≤
      if (n : ℝ) ≤ 2 * (f x₀ - sInf (f '' prodSet C)) / ((K : ℝ) * L * fullDiam C ^ 2) then
        (2 * (f x₀ - sInf (f '' prodSet C)) - ∑ p ∈ Finset.range n,
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K)) / (n : ℝ) +
          (K : ℝ) * L * fullDiam C ^ 2 / 2
      else 2 * fullDiam C * Real.sqrt ((f x₀ - sInf (f '' prodSet C)) * (K : ℝ) * L / (n : ℝ)) -
        (∑ p ∈ Finset.range n,
          extraGap C g blocks K (shortStepBCFWIter lmo g blocks L x₀) (p * K)) / (n : ℝ) := by
  have h := avg_fwGap_le_nonconvex hC_ne hC_comp hC_conv hlmo hbi hL hf_grad hg_lip hx₀ hn
  rwa [if_congr (nonconvex_regime_iff_of_fullDiam_pos hbi.pos hL hD n) rfl rfl] at h

/-- **Tail vanishing of window Frank–Wolfe gaps:** for every `m` and `ε > 0`, some `p ≥ m`
satisfies `fwGap C g (x (p * K)) < ε`. -/
theorem exists_ge_fwGap_lt_shortStepBCFWIter
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ p ≥ m, fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (p * K)) < ε := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  rcases eq_or_lt_of_le (fullDiam_nonneg C) with hD0 | hD_pos
  · refine ⟨m, le_rfl, ?_⟩
    rw [fwGap_eq_zero_of_fullDiam_eq_zero hC_ne (fun i ↦ (hC_comp i).isBounded) hD0.symm g
      (shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ (m * K))]
    exact hε
  · by_contra! hall
    set b := (K : ℝ) * L * fullDiam C ^ 2; set δ := Optimization.huberPerspective ε b
    have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.2 hbi.pos
    have hb_pos : 0 < b := by positivity
    have hδ_pos : 0 < δ := (Optimization.huberPerspective_pos_iff hb_pos).2 hε.ne'
    set H₀ := f x₀ - sInf (f '' prodSet C); obtain ⟨N, hN⟩ := exists_nat_gt (2 * H₀ / δ)
    have hstep_δ : ∀ q ∈ Finset.range N,
        δ ≤ 2 * (f (x ((m + q) * K)) - f (x ((m + q + 1) * K))) := fun q _ ↦ by
      have hextra_nn : 0 ≤ extraGap C g blocks K x ((m + q) * K) :=
        extraGap_nonneg (fun i ↦ (hC_comp i).isBounded) fun k _ ↦
          shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ ((m + q) * K + k)
      have hmono := Optimization.huberPerspective_mono_left (b := b) hε.le
        (by linarith [hall (m + q) (Nat.le_add_right m q)] :
          ε ≤ fwGap C g (x ((m + q) * K)) + extraGap C g blocks K x ((m + q) * K))
      have hbatch := huberPerspective_div_two_le_sub_shortStepBCFWIter hC_ne hC_comp hC_conv hlmo
        hbi hL hf_grad hg_lip hx₀ ((m + q) * K)
      rw [show (m + q) * K + K = (m + q + 1) * K by ring] at hbatch; linarith
    have hsum := Finset.sum_le_sum hstep_δ
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      sum_range_sub_shift (fun r ↦ f (x (r * K))) m N] at hsum
    have hsm := isSmoothOn_of_lipschitzGradOn (convex_prodSet hC_conv) hf_grad hg_lip
    have hfm_le : f (x (m * K)) ≤ f x₀ := by
      have h0 := antitone_f_shortStepBCFWIter blocks hC_conv hlmo hL hsm hx₀ (Nat.zero_le (m * K))
      dsimp only at h0; rwa [shortStepBCFWIter_zero] at h0
    have htail_le : f (x (m * K)) - f (x ((m + N) * K)) ≤ H₀ := by
      linarith [hfm_le, sub_shortStepBCFWIter_le_sub_sInf blocks hC_comp hC_conv hlmo hL hf_grad
        hx₀ ((m + N) * K)]
    linarith [(div_lt_iff₀ hδ_pos).1 hN]

/-- **Subsequential Frank–Wolfe gap vanishing and stationarity of accumulation points** for
nonconvex short-step BCFW. -/
theorem exists_subseq_fwGap_tendsto_zero_and_stationary
    (hC_ne : ∀ i, (C i).Nonempty) (hC_comp : ∀ i, IsCompact (C i))
    (hC_conv : ∀ i, Convex ℝ (C i)) (hlmo : ∀ i, IsCoordLMO (C i) (lmo i))
    (hbi : IsBlockIterative K blocks) (hL : 0 < L) (hf_grad : HasGradOn f g (prodSet C))
    (hg_lip : ∀ u ∈ prodSet C, ∀ v ∈ prodSet C, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hx₀ : x₀ ∈ prodSet C) :
    ∃ nSub : ℕ → ℕ, StrictMono nSub ∧
      Tendsto (fun k ↦ fwGap C g (shortStepBCFWIter lmo g blocks L x₀ (nSub k * K)))
        atTop (𝓝 0) ∧
      (∃ xBar, MapClusterPt xBar atTop
        (fun k ↦ shortStepBCFWIter lmo g blocks L x₀ (nSub k * K))) ∧
      ∀ xBar, MapClusterPt xBar atTop
        (fun k ↦ shortStepBCFWIter lmo g blocks L x₀ (nSub k * K)) →
          IsStationaryOn C g xBar := by
  set x := shortStepBCFWIter lmo g blocks L x₀
  have htail : ∀ m k : ℕ, ∃ p ≥ m, fwGap C g (x (p * K)) < 1 / (k + 1 : ℝ) :=
    fun m k ↦ exists_ge_fwGap_lt_shortStepBCFWIter hC_ne hC_comp hC_conv hlmo hbi hL hf_grad
      hg_lip hx₀ m (by positivity)
  let nSub : ℕ → ℕ := fun k ↦ Nat.rec (htail 0 0).choose
    (fun j prev ↦ (htail (prev + 1) (j + 1)).choose) k
  have hnSub_mono : StrictMono nSub := strictMono_nat_of_lt_succ fun j ↦
    (htail (nSub j + 1) (j + 1)).choose_spec.1
  have hnSub_gap : ∀ k : ℕ, fwGap C g (x (nSub k * K)) ≤ 1 / (k + 1 : ℝ) := fun k ↦ by
    cases k with
    | zero => exact (htail 0 0).choose_spec.2.le
    | succ j => exact (htail (nSub j + 1) (j + 1)).choose_spec.2.le
  set u : ℕ → PiLp 2 H := fun k ↦ x (nSub k * K)
  have hu_mem : ∀ k : ℕ, u k ∈ prodSet C :=
    fun k ↦ shortStepBCFWIter_mem_prodSet hC_conv hlmo hL hx₀ (nSub k * K)
  have hgap_lim : Tendsto (fun k ↦ fwGap C g (u k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ fwGap_nonneg (fun i ↦ (hC_comp i).isBounded) g (hu_mem k))
      hnSub_gap tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨xBar₀, _, hxBar₀_cl⟩ := (isCompact_prodSet hC_comp).exists_mapClusterPt
    (f := atTop) (Filter.tendsto_principal.2 (Filter.Eventually.of_forall hu_mem))
  have hg_cont : ContinuousOn g (prodSet C) := fun y hy ↦
    Metric.continuousWithinAt_iff.2 fun ε hε ↦ ⟨ε / L, div_pos hε hL, fun z hz hdist ↦ by
      rw [dist_eq_norm] at hdist ⊢
      exact (hg_lip z hz y hy).trans_lt ((lt_div_iff₀' hL).1 hdist)⟩
  refine ⟨nSub, hnSub_mono, hgap_lim, ⟨xBar₀, hxBar₀_cl⟩, fun xBar hpt ↦ ?_⟩
  obtain ⟨θ, hθ_mono, hθ_lim⟩ := Filter.subseq_tendsto_of_neBot (mapClusterPt_def.1 hpt)
  exact isStationaryOn_of_tendsto hC_comp hg_cont (fun k ↦ hu_mem (θ k)) hθ_lim
    (hgap_lim.comp hθ_mono.tendsto_atTop)
end NonconvexShortStep

section NonconvexWitness

/-- Two-block hypercube `[-1, 1] × [-1, 1]` for the nonconvex difference-of-quadratics witness. -/
def diffQuadC : Fin 2 → Set ℝ := fun _ ↦ Icc (-1) 1
/-- Defining formula for `diffQuadC`. -/
theorem diffQuadC_def : diffQuadC = fun _ : Fin 2 ↦ Icc (-1) 1 := by rfl
/-- Coordinate evaluation of `diffQuadC`. -/
@[simp, grind =] theorem diffQuadC_apply (i : Fin 2) : diffQuadC i = Icc (-1 : ℝ) 1 := by rfl

/-- Coordinate LMOs for `diffQuadC`. -/
def diffQuadLMO : ∀ _ : Fin 2, ℝ → ℝ := fun _ ↦ intervalLMO (-1) 1
/-- Defining formula for `diffQuadLMO`. -/
theorem diffQuadLMO_def : diffQuadLMO = fun _ : Fin 2 ↦ intervalLMO (-1) 1 := by rfl
/-- Coordinate evaluation of `diffQuadLMO`. -/
@[simp, grind =] theorem diffQuadLMO_apply (i : Fin 2) :
    diffQuadLMO i = intervalLMO (-1) 1 := by rfl

/-- Indefinite difference-of-quadratics objective `f(x) = (x 0 ^ 2 - x 1 ^ 2) / 2`. -/
def diffQuadObj (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : ℝ := (x 0 ^ 2 - x 1 ^ 2) / 2
/-- Defining formula for `diffQuadObj`. -/
theorem diffQuadObj_def :
    diffQuadObj = fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦ (x 0 ^ 2 - x 1 ^ 2) / 2 := by rfl
/-- Evaluation of `diffQuadObj`. -/
@[simp, grind =] theorem diffQuadObj_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) :
    diffQuadObj x = (x 0 ^ 2 - x 1 ^ 2) / 2 := by rfl

/-- Riesz gradient `g(x) = (x 0, -x 1)` of `diffQuadObj`. -/
def diffQuadGrad (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) : PiLp 2 (fun _ : Fin 2 ↦ ℝ) :=
  WithLp.toLp 2 (fun i ↦ if i = 0 then x 0 else -x 1)
/-- Defining formula for `diffQuadGrad`. -/
theorem diffQuadGrad_def : diffQuadGrad = fun x : PiLp 2 (fun _ : Fin 2 ↦ ℝ) ↦
    WithLp.toLp 2 (fun i ↦ if i = 0 then x 0 else -x 1) := by rfl
/-- Coordinate evaluation of `diffQuadGrad`. -/
@[simp, grind =] theorem diffQuadGrad_apply (x : PiLp 2 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    diffQuadGrad x i = if i = 0 then x 0 else -x 1 := by rfl

/-- **Intended-domain nonconvex short-step BCFW witness:** indefinite difference-of-quadratics
objective `f(x) = (x 0 ^ 2 - x 1 ^ 2) / 2` on `[-1, 1] × [-1, 1]` under `qLazyBlocks 3`. -/
theorem nonconvexDiffQuad_shortStep_witness :
    let x₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, 0]
    let x := shortStepBCFWIter diffQuadLMO diffQuadGrad (qLazyBlocks 3) 1 x₀
    0 < fullDiam diffQuadC ∧ IsBlockIterative 3 (qLazyBlocks 3) ∧
      HasGradOn diffQuadObj diffQuadGrad (prodSet diffQuadC) ∧
      (∀ u ∈ prodSet diffQuadC, ∀ v ∈ prodSet diffQuadC,
        ‖diffQuadGrad u - diffQuadGrad v‖ ≤ 1 * ‖u - v‖) ∧
      ¬ ConvexOn ℝ (prodSet diffQuadC) diffQuadObj ∧
      ¬ ConcaveOn ℝ (prodSet diffQuadC) diffQuadObj ∧
      (∀ (n : ℕ) (hn : 1 ≤ n),
        (Finset.range n).inf' (Finset.nonempty_range_iff.2 (by omega))
            (fun p ↦ fwGap diffQuadC diffQuadGrad (x (p * 3))) ≤
          (1 / (n : ℝ)) * ∑ p ∈ Finset.range n, fwGap diffQuadC diffQuadGrad (x (p * 3)) ∧
        (1 / (n : ℝ)) * ∑ p ∈ Finset.range n, fwGap diffQuadC diffQuadGrad (x (p * 3)) ≤
          if (n : ℝ) * (3 * 1 * fullDiam diffQuadC ^ 2) ≤
              2 * (diffQuadObj x₀ - sInf (diffQuadObj '' prodSet diffQuadC)) then
            (2 * (diffQuadObj x₀ - sInf (diffQuadObj '' prodSet diffQuadC)) -
              ∑ p ∈ Finset.range n,
                extraGap diffQuadC diffQuadGrad (qLazyBlocks 3) 3 x (p * 3)) / (n : ℝ) +
              3 * 1 * fullDiam diffQuadC ^ 2 / 2
          else 2 * fullDiam diffQuadC * Real.sqrt
              ((diffQuadObj x₀ - sInf (diffQuadObj '' prodSet diffQuadC)) * 3 * 1 / (n : ℝ)) -
            (∑ p ∈ Finset.range n,
              extraGap diffQuadC diffQuadGrad (qLazyBlocks 3) 3 x (p * 3)) / (n : ℝ)) ∧
      ∃ nSub : ℕ → ℕ, StrictMono nSub ∧
        Tendsto (fun k ↦ fwGap diffQuadC diffQuadGrad (x (nSub k * 3))) atTop (𝓝 0) ∧
        (∃ xBar, MapClusterPt xBar atTop (fun k ↦ x (nSub k * 3))) ∧
        ∀ xBar, MapClusterPt xBar atTop (fun k ↦ x (nSub k * 3)) →
          IsStationaryOn diffQuadC diffQuadGrad xBar := by
  intro x₀ x
  have hC_ne : ∀ i, (diffQuadC i).Nonempty := fun _ ↦ ⟨0, by simp⟩
  have hC_comp : ∀ i, IsCompact (diffQuadC i) := fun _ ↦ isCompact_Icc
  have hC_conv : ∀ i, Convex ℝ (diffQuadC i) := fun _ ↦ convex_Icc _ _
  have hlmo : ∀ i, IsCoordLMO (diffQuadC i) (diffQuadLMO i) := fun _ ↦ by
    simpa using isCoordLMO_intervalLMO (a := -1) (b := 1) (by norm_num)
  have hbi : IsBlockIterative 3 (qLazyBlocks 3) := isBlockIterative_qLazyBlocks (by norm_num)
  have hD_sq : fullDiam diffQuadC ^ 2 = 8 := by
    rw [fullDiam_sq_eq_sum hC_ne (fun i ↦ (hC_comp i).isBounded), Fin.sum_univ_two]
    simp [Real.diam_Icc (by norm_num : (-1 : ℝ) ≤ 1)]; norm_num
  have hD_pos : 0 < fullDiam diffQuadC := by nlinarith [fullDiam_nonneg diffQuadC, hD_sq]
  let e₀ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := singleBlock 0 1
  let e₁ : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := singleBlock 1 1
  have hgrad_all : HasGrad diffQuadObj diffQuadGrad := hasGrad_iff.2 fun y ↦ by
    have hd0 := ((innerSL ℝ e₀).hasFDerivAt (x := y)).mul ((innerSL ℝ e₀).hasFDerivAt (x := y))
    have hd1 := ((innerSL ℝ e₁).hasFDerivAt (x := y)).mul ((innerSL ℝ e₁).hasFDerivAt (x := y))
    have hsub := (hd0.sub hd1).const_mul (1 / 2 : ℝ)
    have hfn : (fun z ↦ (1 / 2 : ℝ) *
        ((⇑(innerSL ℝ e₀) * ⇑(innerSL ℝ e₀) - ⇑(innerSL ℝ e₁) * ⇑(innerSL ℝ e₁)) z)) =
        diffQuadObj := by ext z; simp [e₀, e₁]; ring
    have hclm : (1 / 2 : ℝ) • ((innerSL ℝ e₀ y • innerSL ℝ e₀ + innerSL ℝ e₀ y • innerSL ℝ e₀) -
        (innerSL ℝ e₁ y • innerSL ℝ e₁ + innerSL ℝ e₁ y • innerSL ℝ e₁)) =
        innerSL ℝ (diffQuadGrad y) := by
      ext z; simp [PiLp.inner_apply, Fin.sum_univ_two, e₀, e₁]; ring
    rwa [hfn, hclm] at hsub
  have hf_grad : HasGradOn diffQuadObj diffQuadGrad (prodSet diffQuadC) :=
    hgrad_all.hasGradOn (prodSet diffQuadC)
  have hg_lip : ∀ u ∈ prodSet diffQuadC, ∀ v ∈ prodSet diffQuadC,
      ‖diffQuadGrad u - diffQuadGrad v‖ ≤ 1 * ‖u - v‖ := fun u _ v _ ↦ by
    rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    simp [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; ring_nf; rfl
  have hnot_conv : ¬ ConvexOn ℝ (prodSet diffQuadC) diffQuadObj := fun hc ↦ by
    let u : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![0, -1]
    let v : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![0, 1]
    have hu : u ∈ prodSet diffQuadC := mem_prodSet_iff.2 fun i ↦ by fin_cases i <;> simp [u]
    have hv : v ∈ prodSet diffQuadC := mem_prodSet_iff.2 fun i ↦ by fin_cases i <;> simp [v]
    have hmid := hc.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by ext i; fin_cases i <;> simp [u, v]
    rw [hcomb] at hmid; simp [u, v] at hmid; norm_num at hmid
  have hnot_conc : ¬ ConcaveOn ℝ (prodSet diffQuadC) diffQuadObj := fun hc ↦ by
    let u : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![-1, 0]
    let v : PiLp 2 (fun _ : Fin 2 ↦ ℝ) := WithLp.toLp 2 ![1, 0]
    have hu : u ∈ prodSet diffQuadC := mem_prodSet_iff.2 fun i ↦ by fin_cases i <;> simp [u]
    have hv : v ∈ prodSet diffQuadC := mem_prodSet_iff.2 fun i ↦ by fin_cases i <;> simp [v]
    have hmid := hc.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have hcomb : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v = 0 := by ext i; fin_cases i <;> simp [u, v]
    rw [hcomb] at hmid; simp [u, v] at hmid; norm_num at hmid
  have hx₀_mem : x₀ ∈ prodSet diffQuadC :=
    mem_prodSet_iff.2 fun i ↦ by fin_cases i <;> simp [x₀]
  refine ⟨hD_pos, hbi, hf_grad, hg_lip, hnot_conv, hnot_conc,
    fun n hn ↦ ?_, exists_subseq_fwGap_tendsto_zero_and_stationary hC_ne hC_comp hC_conv hlmo hbi
      (by norm_num) hf_grad hg_lip hx₀_mem⟩
  have hrate := nonconvex_shortStepBCFWIter_rate hC_ne hC_comp hC_conv hlmo hbi (by norm_num)
    hf_grad hg_lip hx₀_mem hn
  push_cast at hrate; exact hrate
end NonconvexWitness

end Papers.arxiv_2409_06931
end
end

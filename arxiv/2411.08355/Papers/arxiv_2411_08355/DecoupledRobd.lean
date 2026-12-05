module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v1),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.Algorithm

/-!
# Decoupled ROBD Competitive Ratio and Bias-Free Midpoint Elimination

This module formalizes the potential-function competitive analysis of multi-agent decoupled
regularized online balanced descent (ROBD) with heterogeneous agent strong-convexity parameters
`μ_i` and local switching weights `λ_1^i`, together with the bias-free edge-midpoint elimination
identifying global minimizers of the decoupled ACORD objective `decoupledF` with global minimizers
of the coupled ROBD surrogate `coupledF`, from:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **Multi-agent ROBD Lyapunov potential**: `robdPotential`, `robdPotential_def`,
  `robdPotential_nonneg`, `robdPotential_self`, `robdPotential_comm`,
  `sum_robdPotential_sub_prevAction_nonneg`.
* **Strong convexity and nonsmooth optimality gap of `coupledF`**: `strongConvexOn_coupledF`,
  `coupledF_ge_add_robdPotential_of_isMinOn`, `eq_of_isMinOn_coupledF`.
* **General-`λ` potential bound, minimax hyperparameter optimality, and optimal CR of decoupled
  ROBD**: `robd_round_potential_le`, `robdGeneralCr`, `robd_round_cost_le_robdGeneralCr`,
  `totalCost_le_robdGeneralCr_mul_totalCost`, `totalCost_le_robdGeneralCr_mul_optTotalCost`,
  `crStar_le_max_one_div_add_div`, `max_one_div_add_div_robdLambda`,
  `crStar_minMu_le_robdGeneralCr`, `robdGeneralCr_robdLambda`,
  `general_lam_unscaled_cr_counterexample`,
  `totalCost_le_crStar_mul_totalCost_of_isDecoupledRobdSeq`,
  `totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq`, `hasAsymptoticCR_decoupledRobd`.
* **Exact edge-midpoint elimination and bias-free decoupled objective**: `edgeMidpoint`,
  `decoupledF_eq_coupledF_add`, `decoupledF_eq_coupledF_add_of_orientation`,
  `decoupledF_edgeMidpoint_eq_coupledF`, `decoupledF_toLp_edgeMidpoint_eq_coupledF`,
  `coupledF_le_decoupledF`, `isMinOn_snd_decoupledF_edgeMidpoint`,
  `eq_edgeMidpoint_of_isMinOn_snd_decoupledF`, `isMinOn_snd_decoupledF_iff`,
  `IsAcordRoundIteratesFrom.zSeq_succ_eq_edgeMidpoint`,
  `isMinOn_coupledF_of_isMinOn_decoupledF`, `decoupledF_eq_coupledF_of_isMinOn`,
  `isMinOn_decoupledF_edgeMidpoint_of_isMinOn_coupledF`,
  `isMinOn_decoupledF_iff_isMinOn_coupledF`, `isDecoupledRobdSeq_of_isMinOn_decoupledF`,
  `no_bias_competitive_ratio_of_decoupledF`, `eq_of_isDecoupledRobdSeq_of_isMinOn_decoupledF`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):

* Section `\ref{sec: tech_challenges}`, Theorem `\ref{main_thm:no_bias_CR}`
  (`\eqref{eqn: decentralized_robd_obj}`, `\eqref{eqn: z-block_obj}`, `main.tex:666-728`) and
  Appendix `\ref{appendix_ssec: 3.1 proof}` (`main.tex:939-981`): `edgeMidpoint`,
  `decoupledF_eq_coupledF_add`, `isMinOn_snd_decoupledF_iff`,
  `isMinOn_decoupledF_iff_isMinOn_coupledF`, `no_bias_competitive_ratio_of_decoupledF`.
* Appendix `\ref{appendix_sec: decoup_robd}`, Lemma
  `\ref{lemma: decoupled-robd-strong-convexity_appendix}` (`main.tex:805-845`):
  `strongConvexOn_coupledF`, `coupledF_ge_add_robdPotential_of_isMinOn` (proved directly for
  possibly nonsmooth strongly convex hitting costs without differentiability assumptions).
* Appendix `\ref{appendix_sec: decoup_robd}`, Theorem `\ref{main_thm: decoup_robd}`
  (`\eqref{eqn: potential_fn}`, `\eqref{eqn:potential_eqn}`, `main.tex:847-936`):
  `robdPotential`, `robd_round_potential_le`, `robdGeneralCr`,
  `totalCost_le_robdGeneralCr_mul_optTotalCost`, `crStar_minMu_le_robdGeneralCr`,
  `robdGeneralCr_robdLambda`, `totalCost_le_crStar_mul_totalCost_of_isDecoupledRobdSeq`,
  `totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq`, `hasAsymptoticCR_decoupledRobd`.
* Appendix `\ref{appendix_sec: approx_robd}` (`main.tex:1652-1670`): `coupledF_le_decoupledF`,
  `decoupledF_eq_coupledF_of_isMinOn`.

## Formalization Notes

* In the intermediate algebra of the proof of Theorem `\ref{main_thm: decoup_robd}`
  (`main.tex:912, 916, 920, 924`), dividing `main.tex:908` by `min_i λ_1^i` omits the
  denominator `min_i λ_1^i` (resp. `λ_1^i`) in the second branch of `max`, writing
  `max_i { λ_1^i (1 + λ_1^i / μ_i) }` instead of
  `(max_i { λ_1^i (1 + λ_1^i / μ_i) }) / min_i λ_1^i`. For `N = 1`, `μ = 1`, `λ_1 = 4 / 5`, the
  unscaled expression equals `36 / 25 < crStar 1` and is exceeded on a two-round `1`-strongly
  convex quadratic instance (`general_lam_unscaled_cr_counterexample`). Carrying the division
  through yields `robdGeneralCr`, which satisfies `crStar (minMu μ) ≤ robdGeneralCr μ lam` for
  all `lam > 0` and evaluates at `λ_1^i = robdLambda (μ_i)` (where
  `λ_1^i (1 + λ_1^i / μ_i) = 1`) to `1 / min_i λ_1^i = crStar (minMu μ)`, so Theorem
  `\ref{main_thm: decoup_robd}` itself holds verbatim without modification.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Multi-Agent ROBD Potential Function -/

section Potential

/-- Multi-agent ROBD Lyapunov potential `∑ i, ((μ i + lam i) / 2) * ‖xStar i - x i‖ ^ 2`. -/
def robdPotential {N d : ℕ} (μ lam : Fin N → ℝ)
    (x xStar : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin N, ((μ i + lam i) / 2) * ‖xStar i - x i‖ ^ 2

/-- Definitional unfolding of `robdPotential`. -/
theorem robdPotential_def {N d : ℕ} (μ lam : Fin N → ℝ)
    (x xStar : Fin N → EuclideanSpace ℝ (Fin d)) :
    robdPotential μ lam x xStar =
      ∑ i : Fin N, ((μ i + lam i) / 2) * ‖xStar i - x i‖ ^ 2 := by rfl

/-- Nonnegativity of `robdPotential` when `0 ≤ μ i + lam i` for every agent `i`. -/
theorem robdPotential_nonneg {N d : ℕ} {μ lam : Fin N → ℝ} (h : ∀ i, 0 ≤ μ i + lam i)
    (x xStar : Fin N → EuclideanSpace ℝ (Fin d)) : 0 ≤ robdPotential μ lam x xStar :=
  Finset.sum_nonneg fun i _ ↦ mul_nonneg (div_nonneg (h i) (by norm_num)) (sq_nonneg _)

/-- Vanishing of `robdPotential` along matching joint actions `x = xStar`. -/
@[simp]
theorem robdPotential_self {N d : ℕ} (μ lam : Fin N → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : robdPotential μ lam x x = 0 := by
  simp only [robdPotential_def, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Finset.sum_const_zero]

/-- Symmetry of `robdPotential` in its two action arguments. -/
theorem robdPotential_comm {N d : ℕ} (μ lam : Fin N → ℝ)
    (x y : Fin N → EuclideanSpace ℝ (Fin d)) :
    robdPotential μ lam x y = robdPotential μ lam y x := by
  simp only [robdPotential_def, norm_sub_rev]

/-- Telescoping nonnegativity of per-round potential differences initialized at `x0` when
`0 ≤ μ i + lam i` for all `i`. -/
theorem sum_robdPotential_sub_prevAction_nonneg {T N d : ℕ} {μ lam : Fin N → ℝ}
    (h : ∀ i, 0 ≤ μ i + lam i) (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    (x xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    0 ≤ ∑ t : Fin T, (robdPotential μ lam (x t) (xStar t) -
      robdPotential μ lam (prevAction x x0 t) (prevAction xStar x0 t)) := by
  let g : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else if hk : k - 1 < T then robdPotential μ lam (x ⟨k - 1, hk⟩) (xStar ⟨k - 1, hk⟩)
    else 0
  have hterm : ∀ t : Fin T,
      robdPotential μ lam (x t) (xStar t) -
        robdPotential μ lam (prevAction x x0 t) (prevAction xStar x0 t) =
        g (t.val + 1) - g t.val := fun t ↦ by
    have hsucc : g (t.val + 1) = robdPotential μ lam (x t) (xStar t) := by
      simp only [g, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, t.isLt, dite_true, Fin.eta]
    have hcur : g t.val = robdPotential μ lam (prevAction x x0 t) (prevAction xStar x0 t) := by
      by_cases ht0 : t.val = 0
      · simp only [g, prevAction_def, ht0, ↓reduceIte, robdPotential_self]
      · have hlt : t.val - 1 < T := Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt
        simp only [g, prevAction_def, ht0, ↓reduceIte, hlt, dite_true]
    rw [hsucc, hcur]
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ g (k + 1) - g k) T, Finset.sum_range_sub g T]
  have hg0 : g 0 = 0 := rfl
  rw [hg0, sub_zero]
  by_cases hT0 : T = 0
  · simp only [g, hT0, ↓reduceIte, le_refl]
  · have hlt : T - 1 < T := Nat.sub_lt (Nat.pos_of_ne_zero hT0) zero_lt_one
    simp only [g, hT0, ↓reduceIte, hlt, dite_true]
    exact robdPotential_nonneg h _ _

end Potential

/-! ### 2. Strong Convexity and Nonsmooth First-Order Optimality Gap of `coupledF` -/

section CoupledStrongConvexity

private lemma norm_affine_comb_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p q : F) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab
  ring

private lemma norm_sub_center_comb_sq {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (x y v : F) {a b : ℝ} (hab : a + b = 1) :
    ‖(a • x + b • y) - v‖ ^ 2 =
      a * ‖x - v‖ ^ 2 + b * ‖y - v‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
  have h1 : (a • x + b • y) - v = a • (x - v) + b • (y - v) := by
    calc
      (a • x + b • y) - v = a • x + b • y - (a + b) • v := by rw [hab, one_smul]
      _ = a • (x - v) + b • (y - v) := by rw [add_smul]; module
  have h2 : x - y = (x - v) - (y - v) := by module
  rw [h1, h2]
  exact norm_affine_comb_sq (x - v) (y - v) hab

variable {N d r : ℕ} {E : Type*} [Fintype E]

private lemma roundDissimCost_comb_le (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    {β : ℝ} (hβ : 0 ≤ β) (x y : Fin N → EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    roundDissimCost A src tgt β (fun i ↦ a • x i + b • y i) ≤
      a * roundDissimCost A src tgt β x + b * roundDissimCost A src tgt β y := by
  rw [roundDissimCost_def, roundDissimCost_def, roundDissimCost_def]
  have hedge : ∀ e : E,
      ‖(A e).toEuclideanLin (a • x (src e) + b • y (src e)) -
          (A e).toEuclideanLin (a • x (tgt e) + b • y (tgt e))‖ ^ 2 ≤
        a * ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))‖ ^ 2 +
          b * ‖(A e).toEuclideanLin (y (src e)) - (A e).toEuclideanLin (y (tgt e))‖ ^ 2 :=
    fun e ↦ by
      have hlin : (A e).toEuclideanLin (a • x (src e) + b • y (src e)) -
          (A e).toEuclideanLin (a • x (tgt e) + b • y (tgt e)) =
          a • ((A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))) +
            b • ((A e).toEuclideanLin (y (src e)) - (A e).toEuclideanLin (y (tgt e))) := by
        simp only [map_add, map_smul]; module
      rw [hlin, norm_affine_comb_sq _ _ hab]
      exact sub_le_self _ (mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  calc
    (β / 2) * ∑ e : E,
        ‖(A e).toEuclideanLin (a • x (src e) + b • y (src e)) -
            (A e).toEuclideanLin (a • x (tgt e) + b • y (tgt e))‖ ^ 2
      ≤ (β / 2) * ∑ e : E,
          (a * ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))‖ ^ 2 +
            b * ‖(A e).toEuclideanLin (y (src e)) - (A e).toEuclideanLin (y (tgt e))‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ hedge e)
          (div_nonneg hβ (by norm_num))
    _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

private lemma coupledF_comb_le {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (lam : Fin N → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev x y : Fin N → EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    coupledF f lam β A src tgt xPrev (fun i ↦ a • x i + b • y i) ≤
      a * coupledF f lam β A src tgt xPrev x + b * coupledF f lam β A src tgt xPrev y -
        a * b * robdPotential μ lam x y := by
  simp only [coupledF_def, robdPotential_comm μ lam x y, robdPotential_def,
    Finset.sum_add_distrib]
  have hf_le : ∀ i : Fin N,
      f i (a • x i + b • y i) + (lam i / 2) * ‖(a • x i + b • y i) - xPrev i‖ ^ 2 ≤
        a * (f i (x i) + (lam i / 2) * ‖x i - xPrev i‖ ^ 2) +
          b * (f i (y i) + (lam i / 2) * ‖y i - xPrev i‖ ^ 2) -
          a * b * (((μ i + lam i) / 2) * ‖x i - y i‖ ^ 2) := fun i ↦ by
    have hsc := (hf i).2 (mem_univ (x i)) (mem_univ (y i)) ha hb hab
    simp only [smul_eq_mul] at hsc
    have hsw : (lam i / 2) * ‖(a • x i + b • y i) - xPrev i‖ ^ 2 =
        a * ((lam i / 2) * ‖x i - xPrev i‖ ^ 2) + b * ((lam i / 2) * ‖y i - xPrev i‖ ^ 2) -
          a * b * ((lam i / 2) * ‖x i - y i‖ ^ 2) := by
      rw [norm_sub_center_comb_sq (x i) (y i) (xPrev i) hab]; ring
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hf_le i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  linarith [roundDissimCost_comb_le A src tgt hβ x y ha hb hab]

/-- Strong convexity of `coupledF` on `AgentSpace N d` with modulus `c` whenever each `f i` is
`(μ i)`-strongly convex, `0 ≤ β`, and `c ≤ μ i + lam i` for all `i`. -/
theorem strongConvexOn_coupledF {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ}
    {c β : ℝ} (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (hc : ∀ i, c ≤ μ i + lam i) (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ c
      (fun x : AgentSpace N d ↦ coupledF f lam β A src tgt xPrev (fun i ↦ x i)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hcomb : coupledF f lam β A src tgt xPrev (fun i ↦ (a • x + b • y) i) ≤
      a * coupledF f lam β A src tgt xPrev (fun i ↦ x i) +
        b * coupledF f lam β A src tgt xPrev (fun i ↦ y i) -
        a * b * robdPotential μ lam (fun i ↦ x i) (fun i ↦ y i) :=
    coupledF_comb_le hf lam hβ A src tgt xPrev (fun i ↦ x i) (fun i ↦ y i) ha hb hab
  have hpot : c / 2 * ‖x - y‖ ^ 2 ≤ robdPotential μ lam (fun i ↦ x i) (fun i ↦ y i) := by
    rw [robdPotential_comm, robdPotential_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hle : (c / 2) * ‖x i - y i‖ ^ 2 ≤ ((μ i + lam i) / 2) * ‖x i - y i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith [hc i]) (sq_nonneg _)
    simpa only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs] using hle
  linarith [mul_le_mul_of_nonneg_left hpot (mul_nonneg ha hb)]

/-- Anisotropic quadratic growth of `coupledF` around any global minimizer `xR`, proved for
possibly nonsmooth `(μ i)`-strongly convex hitting costs without differentiability assumptions. -/
theorem coupledF_ge_add_robdPotential_of_isMinOn
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev xR : Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (hmin : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ xR)
    (xStar : Fin N → EuclideanSpace ℝ (Fin d)) :
    coupledF f lam β A src tgt xPrev xR + robdPotential μ lam xR xStar ≤
      coupledF f lam β A src tgt xPrev xStar := by
  set FR := coupledF f lam β A src tgt xPrev xR
  set FS := coupledF f lam β A src tgt xPrev xStar
  set P := robdPotential μ lam xR xStar
  have h_all : ∀ t : ℝ, 0 < t → t ≤ 1 → FR + (1 - t) * P ≤ FS := fun t ht0 ht1 ↦ by
    have hxt : FR ≤ coupledF f lam β A src tgt xPrev (fun i ↦ (1 - t) • xR i + t • xStar i) :=
      hmin (mem_univ _)
    have hcomb := coupledF_comb_le hf lam hβ A src tgt xPrev xR xStar
      (sub_nonneg.2 ht1) ht0.le (sub_add_cancel 1 t)
    exact le_of_mul_le_mul_left (a := t) (by nlinarith [hxt, hcomb]) ht0
  have hFS_ge : FR ≤ FS := by linarith [h_all 1 zero_lt_one le_rfl]
  by_contra! hlt
  have hP_pos : 0 < P := by linarith
  set δ : ℝ := FR + P - FS
  have hδ_pos : 0 < δ := sub_pos.2 hlt
  set t : ℝ := min (1 / 2) (δ / (2 * P))
  have ht0 : 0 < t := lt_min (by norm_num) (div_pos hδ_pos (by positivity))
  have ht1 : t ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have htP : t * P ≤ δ / 2 := calc
    t * P ≤ (δ / (2 * P)) * P := mul_le_mul_of_nonneg_right (min_le_right _ _) hP_pos.le
    _ = δ / 2 := by field_simp [hP_pos.ne']
  linarith [h_all t ht0 ht1]

/-- Uniqueness of the global minimizer of `coupledF` when `0 < μ i + lam i` for all `i`. -/
theorem eq_of_isMinOn_coupledF {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ}
    {β : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev x₁ x₂ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hcurv : ∀ i, 0 < μ i + lam i)
    (hβ : 0 ≤ β) (h₁ : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ x₁)
    (h₂ : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ x₂) :
    x₁ = x₂ := by
  have hge := coupledF_ge_add_robdPotential_of_isMinOn hf hβ h₁ x₂
  have hle : coupledF f lam β A src tgt xPrev x₂ ≤ coupledF f lam β A src tgt xPrev x₁ :=
    h₂ (mem_univ x₁)
  have hpot_eq : robdPotential μ lam x₁ x₂ = 0 :=
    le_antisymm (by linarith) (robdPotential_nonneg (fun i ↦ (hcurv i).le) x₁ x₂)
  rw [robdPotential_def, Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_nonneg (div_nonneg (hcurv i).le (by norm_num)) (sq_nonneg _))] at hpot_eq
  funext i
  have hc_ne : (μ i + lam i) / 2 ≠ 0 := (div_pos (hcurv i) (by norm_num)).ne'
  have hsq : ‖x₂ i - x₁ i‖ ^ 2 = 0 :=
    (mul_eq_zero.1 (hpot_eq i (Finset.mem_univ i))).resolve_left hc_ne
  exact (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hsq))).symm

end CoupledStrongConvexity

/-! ### 3. General-`λ` Potential Analysis and Optimal Competitive Ratio of Decoupled ROBD -/

section DecoupledRobdCR

private lemma cross_switching_potential_le {d : ℕ} {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 ≤ lam)
    (xPrev xStarPrev xStar : EuclideanSpace ℝ (Fin d)) :
    (lam / 2) * ‖xStar - xPrev‖ ^ 2 - ((μ + lam) / 2) * ‖xStarPrev - xPrev‖ ^ 2 ≤
      lam * (1 + lam / μ) * ((1 / 2) * ‖xStar - xStarPrev‖ ^ 2) := by
  set u := xStar - xStarPrev
  set v := xStarPrev - xPrev
  have huv : xStar - xPrev = u + v := by simp only [u, v]; abel
  have hmul_tri : (lam / 2) * ‖u + v‖ ^ 2 ≤ (lam / 2) * (‖u‖ + ‖v‖) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le u v) 2)
      (div_nonneg hlam (by norm_num))
  have hsq_nonneg : 0 ≤ (lam * ‖u‖ - μ * ‖v‖) ^ 2 / (2 * μ) :=
    div_nonneg (sq_nonneg _) (by positivity)
  have halg : lam * (1 + lam / μ) * ((1 / 2) * ‖u‖ ^ 2) -
      ((lam / 2) * (‖u‖ + ‖v‖) ^ 2 - ((μ + lam) / 2) * ‖v‖ ^ 2) =
      (lam * ‖u‖ - μ * ‖v‖) ^ 2 / (2 * μ) := by field_simp [hμ.ne']; ring
  rw [huv]; linarith

/-- Per-round potential inequality for decoupled ROBD with general positive switching weights
`lam`. -/
theorem robd_round_potential_le {N d r : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev xR : Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hlam : ∀ i, 0 < lam i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hβ : 0 ≤ β) (hmin : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ xR)
    (xStarPrev xStar : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundHittingPlusDissim f A src tgt β xR +
        (∑ i : Fin N, lam i * ((1 / 2) * ‖xR i - xPrev i‖ ^ 2)) +
        (robdPotential μ lam xR xStar - robdPotential μ lam xPrev xStarPrev) ≤
      roundHittingPlusDissim f A src tgt β xStar +
        ∑ i : Fin N, lam i * (1 + lam i / μ i) * ((1 / 2) * ‖xStar i - xStarPrev i‖ ^ 2) := by
  have hgap := coupledF_ge_add_robdPotential_of_isMinOn hf hβ hmin xStar
  rw [coupledF_eq_roundHittingPlusDissim_add, coupledF_eq_roundHittingPlusDissim_add] at hgap
  have hswR : (∑ i : Fin N, (lam i / 2) * ‖xR i - xPrev i‖ ^ 2) =
      ∑ i : Fin N, lam i * ((1 / 2) * ‖xR i - xPrev i‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦ by ring
  have hcross : (∑ i : Fin N, (lam i / 2) * ‖xStar i - xPrev i‖ ^ 2) -
        robdPotential μ lam xPrev xStarPrev ≤
      ∑ i : Fin N, lam i * (1 + lam i / μ i) * ((1 / 2) * ‖xStar i - xStarPrev i‖ ^ 2) := by
    rw [robdPotential_def, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun i _ ↦
      cross_switching_potential_le (hμ i) (hlam i).le (xPrev i) (xStarPrev i) (xStar i)
  linarith

/-- General-`λ` competitive ratio upper-bound expression
`max (1 / min_i λ_i) ((max_i (λ_i * (1 + λ_i / μ_i))) / min_i λ_i)`. -/
def robdGeneralCr {N : ℕ} [NeZero N] (μ lam : Fin N → ℝ) : ℝ :=
  max (1 / Finset.univ.inf' Finset.univ_nonempty lam)
    (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lam i * (1 + lam i / μ i)) /
      Finset.univ.inf' Finset.univ_nonempty lam)

/-- Definitional unfolding of `robdGeneralCr`. -/
theorem robdGeneralCr_def {N : ℕ} [NeZero N] (μ lam : Fin N → ℝ) :
    robdGeneralCr μ lam =
      max (1 / Finset.univ.inf' Finset.univ_nonempty lam)
        (Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lam i * (1 + lam i / μ i)) /
          Finset.univ.inf' Finset.univ_nonempty lam) := by rfl

/-- Positivity of `robdGeneralCr` when `lam i > 0` for all `i`. -/
theorem robdGeneralCr_pos {N : ℕ} [NeZero N] (μ : Fin N → ℝ) {lam : Fin N → ℝ}
    (hlam : ∀ i, 0 < lam i) : 0 < robdGeneralCr μ lam := by
  rw [robdGeneralCr_def]
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty lam :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hlam i
  exact lt_of_lt_of_le (one_div_pos.2 hmin_pos) (le_max_left _ _)

/-- Per-round amortized cost bound under `robdGeneralCr` for switching weights
`lam i ∈ (0, 1]`. -/
theorem robd_round_cost_le_robdGeneralCr {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev xR : Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hf_nn : ∀ i y, 0 ≤ f i y)
    (hβ : 0 ≤ β) (hmin : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ xR)
    (xStarPrev xStar : Fin N → EuclideanSpace ℝ (Fin d)) :
    roundHittingPlusDissim f A src tgt β xR + roundSwitchingCost xPrev xR +
        (robdPotential μ lam xR xStar - robdPotential μ lam xPrev xStarPrev) /
          Finset.univ.inf' Finset.univ_nonempty lam ≤
      robdGeneralCr μ lam *
        (roundHittingPlusDissim f A src tgt β xStar + roundSwitchingCost xStarPrev xStar) := by
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  set cMax := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lam i * (1 + lam i / μ i))
  have hmin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ (hlam i).1
  have hmin_le_one : lamMin ≤ 1 :=
    (Finset.inf'_le lam (Finset.mem_univ (0 : Fin N))).trans (hlam 0).2
  have hHR_nn : 0 ≤ roundHittingPlusDissim f A src tgt β xR :=
    roundHittingPlusDissim_nonneg hf_nn hβ xR
  have hHR_scale : lamMin * roundHittingPlusDissim f A src tgt β xR ≤
      roundHittingPlusDissim f A src tgt β xR := by nlinarith
  have hMR_scale : lamMin * roundSwitchingCost xPrev xR ≤
      ∑ i : Fin N, lam i * ((1 / 2) * ‖xR i - xPrev i‖ ^ 2) := by
    rw [roundSwitchingCost_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.inf'_le lam (Finset.mem_univ i)) (mul_nonneg (by norm_num) (sq_nonneg _))
  have hMS_scale : (∑ i : Fin N, lam i * (1 + lam i / μ i) *
        ((1 / 2) * ‖xStar i - xStarPrev i‖ ^ 2)) ≤
      cMax * roundSwitchingCost xStarPrev xStar := by
    rw [roundSwitchingCost_def, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (fun j ↦ lam j * (1 + lam j / μ j)) (Finset.mem_univ i))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  have hpot := robd_round_potential_le hμ (fun i ↦ (hlam i).1) hf hβ hmin xStarPrev xStar
  have hcomb : lamMin * (roundHittingPlusDissim f A src tgt β xR + roundSwitchingCost xPrev xR) +
        (robdPotential μ lam xR xStar - robdPotential μ lam xPrev xStarPrev) ≤
      roundHittingPlusDissim f A src tgt β xStar + cMax * roundSwitchingCost xStarPrev xStar := by
    linarith
  have hdiv : roundHittingPlusDissim f A src tgt β xR + roundSwitchingCost xPrev xR +
        (robdPotential μ lam xR xStar - robdPotential μ lam xPrev xStarPrev) / lamMin ≤
      (1 / lamMin) * roundHittingPlusDissim f A src tgt β xStar +
        (cMax / lamMin) * roundSwitchingCost xStarPrev xStar := by
    rw [← sub_nonneg] at hcomb ⊢
    have hq : (1 / lamMin) * roundHittingPlusDissim f A src tgt β xStar +
          (cMax / lamMin) * roundSwitchingCost xStarPrev xStar -
          (roundHittingPlusDissim f A src tgt β xR + roundSwitchingCost xPrev xR +
            (robdPotential μ lam xR xStar - robdPotential μ lam xPrev xStarPrev) / lamMin) =
        (roundHittingPlusDissim f A src tgt β xStar + cMax * roundSwitchingCost xStarPrev xStar -
          (lamMin * (roundHittingPlusDissim f A src tgt β xR + roundSwitchingCost xPrev xR) +
            (robdPotential μ lam xR xStar - robdPotential μ lam xPrev xStarPrev))) / lamMin := by
      field_simp [hmin_pos.ne']
    rw [hq]; exact div_nonneg hcomb hmin_pos.le
  have h1 : (1 / lamMin) * roundHittingPlusDissim f A src tgt β xStar ≤
      robdGeneralCr μ lam * roundHittingPlusDissim f A src tgt β xStar :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (roundHittingPlusDissim_nonneg hf_nn hβ xStar)
  have h2 : (cMax / lamMin) * roundSwitchingCost xStarPrev xStar ≤
      robdGeneralCr μ lam * roundSwitchingCost xStarPrev xStar :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (roundSwitchingCost_nonneg xStarPrev xStar)
  linarith

section HorizonCR

variable {T N d : ℕ} [NeZero N] {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]

/-- General-`λ` cumulative cost bound against any comparator trajectory `xStar` when
`lam i ∈ (0, 1]`. -/
theorem totalCost_le_robdGeneralCr_mul_totalCost
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hf_nn : ∀ t i y, 0 ≤ f t i y)
    (hβ : 0 ≤ β)
    (hmin : ∀ t : Fin T,
      IsMinOn (coupledF (f t) lam β (A t) (src t) (tgt t) (prevAction xR x0 t)) Set.univ (xR t))
    (xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 xR ≤ robdGeneralCr μ lam * totalCost f A src tgt β x0 xStar := by
  have hmin_pos : 0 < Finset.univ.inf' Finset.univ_nonempty lam :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ (hlam i).1
  have hsum := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦
    robd_round_cost_le_robdGeneralCr hμ hlam (hf t) (hf_nn t) hβ (hmin t)
      (prevAction xStar x0 t) (xStar t)
  simp only [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum
  have htel_nn : 0 ≤ (∑ t : Fin T,
      (robdPotential μ lam (xR t) (xStar t) -
        robdPotential μ lam (prevAction xR x0 t) (prevAction xStar x0 t))) /
      Finset.univ.inf' Finset.univ_nonempty lam :=
    div_nonneg (sum_robdPotential_sub_prevAction_nonneg
      (fun i ↦ (add_pos (hμ i) (hlam i).1).le) x0 xR xStar) hmin_pos.le
  rw [totalCost_def, totalCost_def, Finset.sum_add_distrib, Finset.sum_add_distrib]
  linarith

/-- General-`λ` cumulative cost bound against the hindsight optimal cost `optTotalCost`. -/
theorem totalCost_le_robdGeneralCr_mul_optTotalCost
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hlam : ∀ i, 0 < lam i ∧ lam i ≤ 1)
    (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hf_nn : ∀ t i y, 0 ≤ f t i y)
    (hβ : 0 ≤ β)
    (hmin : ∀ t : Fin T,
      IsMinOn (coupledF (f t) lam β (A t) (src t) (tgt t) (prevAction xR x0 t)) Set.univ (xR t)) :
    totalCost f A src tgt β x0 xR ≤ robdGeneralCr μ lam * optTotalCost f A src tgt β x0 := by
  have h := le_mul_optTotalCost_add_of_forall (err := 0)
    (robdGeneralCr_pos μ (fun i ↦ (hlam i).1)).le fun xStar ↦ by
      rw [add_zero]
      exact totalCost_le_robdGeneralCr_mul_totalCost hμ hlam hf hf_nn hβ hmin xStar
  simpa only [add_zero] using h

end HorizonCR

/-- Scalar minimax optimality of `robdLambda μ`: for all `μ > 0` and `lam > 0`,
`crStar μ ≤ max (1 / lam) (1 + lam / μ)`. -/
theorem crStar_le_max_one_div_add_div {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    crStar μ ≤ max (1 / lam) (1 + lam / μ) := by
  rcases le_or_gt lam (robdLambda μ) with hle | hgt
  · calc
      crStar μ = 1 / robdLambda μ := (one_div_robdLambda_eq_crStar hμ).symm
      _ ≤ 1 / lam := one_div_le_one_div_of_le hlam hle
      _ ≤ max (1 / lam) (1 + lam / μ) := le_max_left _ _
  · have hlam_pos := robdLambda_pos hμ
    have heq : 1 + robdLambda μ / μ = crStar μ := by
      rw [← one_div_robdLambda_eq_crStar hμ]
      field_simp [hlam_pos.ne']
      linear_combination add_robdLambda_mul_robdLambda hμ
    have hlt : 1 + robdLambda μ / μ < 1 + lam / μ := by
      linarith [div_lt_div_of_pos_right hgt hμ]
    exact (heq ▸ hlt.le).trans (le_max_right _ _)

/-- Attainment of the scalar minimax competitive ratio at `lam = robdLambda μ`. -/
theorem max_one_div_add_div_robdLambda {μ : ℝ} (hμ : 0 < μ) :
    max (1 / robdLambda μ) (1 + robdLambda μ / μ) = crStar μ := by
  have hlam_pos := robdLambda_pos hμ
  have heq : 1 + robdLambda μ / μ = 1 / robdLambda μ := by
    field_simp [hlam_pos.ne']
    linear_combination add_robdLambda_mul_robdLambda hμ
  rw [heq, max_self, one_div_robdLambda_eq_crStar hμ]

/-- Multi-agent minimax optimality: for all positive `μ` and `lam`,
`crStar (minMu μ) ≤ robdGeneralCr μ lam`. -/
theorem crStar_minMu_le_robdGeneralCr {N : ℕ} [NeZero N] {μ lam : Fin N → ℝ}
    (hμ : ∀ i, 0 < μ i) (hlam : ∀ i, 0 < lam i) :
    crStar (minMu μ) ≤ robdGeneralCr μ lam := by
  obtain ⟨i₀, hi₀⟩ := exists_eq_minMu μ
  set lamMin := Finset.univ.inf' Finset.univ_nonempty lam
  have hmin_pos : 0 < lamMin :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).2 fun i _ ↦ hlam i
  have hmin_le : lamMin ≤ lam i₀ := Finset.inf'_le lam (Finset.mem_univ i₀)
  have hleft : 1 / lam i₀ ≤ 1 / lamMin := one_div_le_one_div_of_le hmin_pos hmin_le
  have hsup_ge : lam i₀ * (1 + lam i₀ / μ i₀) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lam i * (1 + lam i / μ i)) :=
    Finset.le_sup' (fun i ↦ lam i * (1 + lam i / μ i)) (Finset.mem_univ i₀)
  have hterm_pos : 0 < lam i₀ * (1 + lam i₀ / μ i₀) := by
    have := hμ i₀; have := hlam i₀; positivity
  have hright : 1 + lam i₀ / μ i₀ ≤
      Finset.univ.sup' Finset.univ_nonempty (fun i ↦ lam i * (1 + lam i / μ i)) / lamMin := calc
    1 + lam i₀ / μ i₀ = (lam i₀ * (1 + lam i₀ / μ i₀)) / lam i₀ := by
      field_simp [(hlam i₀).ne']
    _ ≤ (lam i₀ * (1 + lam i₀ / μ i₀)) / lamMin :=
      div_le_div_of_nonneg_left hterm_pos.le hmin_pos hmin_le
    _ ≤ _ := div_le_div_of_nonneg_right hsup_ge hmin_pos.le
  rw [← hi₀, robdGeneralCr_def]
  exact (crStar_le_max_one_div_add_div (hμ i₀) (hlam i₀)).trans (max_le_max hleft hright)

/-- Exact evaluation `robdGeneralCr μ (fun i ↦ robdLambda (μ i)) = crStar (minMu μ)`. -/
theorem robdGeneralCr_robdLambda {N : ℕ} [NeZero N] {μ : Fin N → ℝ} (hμ : ∀ i, 0 < μ i) :
    robdGeneralCr μ (fun i ↦ robdLambda (μ i)) = crStar (minMu μ) := by
  rw [robdGeneralCr_def, ← minRobdLambda_def μ]
  have hsup : Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ robdLambda (μ i) * (1 + robdLambda (μ i) / μ i)) = 1 := by
    have hfun : (fun i ↦ robdLambda (μ i) * (1 + robdLambda (μ i) / μ i)) = fun _ ↦ (1 : ℝ) := by
      ext i; exact robdLambda_mul_add_div (hμ i)
    simp only [hfun, Finset.sup'_const]
  rw [hsup, max_self, one_div_minRobdLambda_eq_crStar_minMu hμ]

/-- Counterexample to the unscaled intermediate ratio `max (1 / λ) (λ * (1 + λ / μ))`:
at `N = 1`, `d = 1`, `T = 2`, `μ = 1`, `λ = 4 / 5 ∈ (0, 1]`, the unscaled ratio equals
`36 / 25 < crStar 1`, and on a two-round `1`-strongly convex nonnegative quadratic instance the
exact `λ`-ROBD trajectory `xR` strictly exceeds `(36 / 25) * optTotalCost`. -/
theorem general_lam_unscaled_cr_counterexample :
    let μ : Fin 1 → ℝ := fun _ ↦ 1
    let lam : Fin 1 → ℝ := fun _ ↦ 4 / 5
    let e₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let f : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      ![fun _ x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2, fun _ x ↦ 50 * ‖x - e₀‖ ^ 2]
    let A : ∀ _ : Fin 2, Fin 0 → Matrix (Fin 1) (Fin 1) ℝ := fun _ e ↦ Fin.elim0 e
    let src : ∀ _ : Fin 2, Fin 0 → Fin 1 := fun _ e ↦ Fin.elim0 e
    let tgt : ∀ _ : Fin 2, Fin 0 → Fin 1 := fun _ e ↦ Fin.elim0 e
    let x0 : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    let xR : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
      ![fun _ ↦ 0, fun _ ↦ (125 / 126 : ℝ) • e₀]
    max (1 / (4 / 5 : ℝ)) ((4 / 5 : ℝ) * (1 + (4 / 5 : ℝ) / 1)) < crStar 1 ∧
      (∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) ∧
      (∀ t i y, 0 ≤ f t i y) ∧
      (∀ t : Fin 2,
        IsMinOn (coupledF (f t) lam 0 (A t) (src t) (tgt t) (prevAction xR x0 t))
          Set.univ (xR t)) ∧
      max (1 / (4 / 5 : ℝ)) ((4 / 5 : ℝ) * (1 + (4 / 5 : ℝ) / 1)) *
        optTotalCost f A src tgt 0 x0 < totalCost f A src tgt 0 x0 xR := by
  intro μ lam e₀ f A src tgt x0 xR
  have hnorm1 : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (x 0) ^ 2 := fun x ↦ by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
  have hmax_eq : max (1 / (4 / 5 : ℝ)) ((4 / 5 : ℝ) * (1 + (4 / 5 : ℝ) / 1)) = 36 / 25 := by
    norm_num
  have hcr_gt : (36 / 25 : ℝ) < crStar 1 := by
    rw [crStar_def]
    have hsq : ((47 / 25 : ℝ)) < Real.sqrt (1 + 4 / 1) := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hsc_quad : ∀ (c : ℝ) (v : EuclideanSpace ℝ (Fin 1)), 1 / 2 ≤ c →
      StrongConvexOn Set.univ 1 (fun x : EuclideanSpace ℝ (Fin 1) ↦ c * ‖x - v‖ ^ 2) :=
    fun c v hc ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [smul_eq_mul]
      rw [norm_sub_center_comb_sq x y v hab]
      have hle : a * b * (1 / 2 * ‖x - y‖ ^ 2) ≤ a * b * (c * ‖x - y‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (mul_nonneg ha hb)
      linarith⟩
  have hf_sc : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i) := fun t _ ↦ by
    fin_cases t
    · change StrongConvexOn Set.univ 1 (fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2)
      simpa only [sub_zero] using hsc_quad (1 / 2) 0 le_rfl
    · change StrongConvexOn Set.univ 1 (fun x ↦ 50 * ‖x - e₀‖ ^ 2)
      exact hsc_quad 50 e₀ (by norm_num)
  have hf_nn : ∀ t i y, 0 ≤ f t i y := fun t _ y ↦ by
    fin_cases t
    · change 0 ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2; positivity
    · change 0 ≤ 50 * ‖y - e₀‖ ^ 2; positivity
  have hmin : ∀ t : Fin 2,
      IsMinOn (coupledF (f t) lam 0 (A t) (src t) (tgt t) (prevAction xR x0 t))
        Set.univ (xR t) := fun t y _ ↦ by
    fin_cases t
    · change coupledF (f 0) lam 0 (A 0) (src 0) (tgt 0) (prevAction xR x0 0) (xR 0) ≤
        coupledF (f 0) lam 0 (A 0) (src 0) (tgt 0) (prevAction xR x0 0) y
      rw [prevAction_zero]
      simp only [coupledF_def, roundDissimCost_def, Fin.sum_univ_one, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, add_zero, f, xR, x0, lam, Matrix.cons_val_zero, sub_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · change coupledF (f 1) lam 0 (A 1) (src 1) (tgt 1)
          (prevAction xR x0 (0 : Fin 1).succ) (xR 1) ≤
        coupledF (f 1) lam 0 (A 1) (src 1) (tgt 1) (prevAction xR x0 (0 : Fin 1).succ) y
      rw [prevAction_succ]
      simp only [coupledF_def, roundDissimCost_def, Fin.sum_univ_one, Finset.univ_eq_empty,
        Finset.sum_empty, mul_zero, add_zero, Fin.castSucc_zero, f, xR, lam, Matrix.cons_val_zero,
        Matrix.cons_val_one, sub_zero]
      rw [hnorm1, hnorm1, hnorm1, hnorm1]
      have he0 : e₀ 0 = 1 := rfl
      have hsub1 : ((125 / 126 : ℝ) • e₀ - e₀) 0 = 125 / 126 - 1 := by simp [he0]
      have hsm1 : ((125 / 126 : ℝ) • e₀) 0 = 125 / 126 := by simp [he0]
      have hsuby : (y 0 - e₀) 0 = y 0 0 - 1 := by simp [he0]
      rw [hsub1, hsm1, hsuby]
      have hsq : 50 * (y 0 0 - 1) ^ 2 + (4 / 5 : ℝ) / 2 * (y 0 0) ^ 2 -
          (50 * ((125 / 126 : ℝ) - 1) ^ 2 + (4 / 5 : ℝ) / 2 * (125 / 126 : ℝ) ^ 2) =
          (252 / 5 : ℝ) * (y 0 0 - 125 / 126) ^ 2 := by ring
      linarith [sq_nonneg (y 0 0 - 125 / 126)]
  have he0 : e₀ 0 = 1 := rfl
  have hcostR : totalCost f A src tgt 0 x0 xR = 15725 / 31752 := by
    rw [totalCost_def, Fin.sum_univ_two]
    change (roundHittingPlusDissim (f 0) (A 0) (src 0) (tgt 0) 0 (xR 0) +
        roundSwitchingCost (prevAction xR x0 0) (xR 0)) +
      (roundHittingPlusDissim (f 1) (A 1) (src 1) (tgt 1) 0 (xR 1) +
        roundSwitchingCost (prevAction xR x0 (0 : Fin 1).succ) (xR 1)) = _
    rw [prevAction_zero, prevAction_succ]
    simp only [roundHittingPlusDissim_def, roundDissimCost_def, roundSwitchingCost_def,
      Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
      Fin.castSucc_zero, f, xR, x0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      norm_zero]
    rw [hnorm1, hnorm1]
    have h1 : ((125 / 126 : ℝ) • e₀ - e₀) 0 = 125 / 126 - 1 := by simp [he0]
    have h2 : ((125 / 126 : ℝ) • e₀) 0 = 125 / 126 := by simp [he0]
    rw [h1, h2]; norm_num
  let xCand : Fin 2 → Fin 1 → EuclideanSpace ℝ (Fin 1) :=
    ![fun _ ↦ (1 / 3 : ℝ) • e₀, fun _ ↦ e₀]
  have hcostCand : totalCost f A src tgt 0 x0 xCand = 1 / 3 := by
    rw [totalCost_def, Fin.sum_univ_two]
    change (roundHittingPlusDissim (f 0) (A 0) (src 0) (tgt 0) 0 (xCand 0) +
        roundSwitchingCost (prevAction xCand x0 0) (xCand 0)) +
      (roundHittingPlusDissim (f 1) (A 1) (src 1) (tgt 1) 0 (xCand 1) +
        roundSwitchingCost (prevAction xCand x0 (0 : Fin 1).succ) (xCand 1)) = _
    rw [prevAction_zero, prevAction_succ]
    simp only [roundHittingPlusDissim_def, roundDissimCost_def, roundSwitchingCost_def,
      Fin.sum_univ_one, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero,
      Fin.castSucc_zero, f, xCand, x0, Matrix.cons_val_zero, Matrix.cons_val_one, sub_zero,
      sub_self, norm_zero]
    rw [hnorm1, hnorm1]
    have h1 : ((1 / 3 : ℝ) • e₀) 0 = 1 / 3 := by simp [he0]
    have h2 : (e₀ - (1 / 3 : ℝ) • e₀) 0 = 1 - 1 / 3 := by simp [he0]
    rw [h1, h2]; norm_num
  have hopt_le : optTotalCost f A src tgt 0 x0 ≤ 1 / 3 :=
    hcostCand ▸
      optTotalCost_le_totalCost (bddBelow_range_totalCost hf_nn A src tgt le_rfl x0) xCand
  refine ⟨hmax_eq.symm ▸ hcr_gt, hf_sc, hf_nn, hmin, ?_⟩
  rw [hmax_eq, hcostR]; linarith

/-- Optimal competitive ratio of decoupled ROBD against every comparator trajectory `xStar`. -/
theorem totalCost_le_crStar_mul_totalCost_of_isDecoupledRobdSeq {T N d : ℕ} [NeZero N]
    {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 ≤ β) (hseq : IsDecoupledRobdSeq f μ β A src tgt x0 xR)
    (xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 xR ≤ crStar (minMu μ) * totalCost f A src tgt β x0 xStar := by
  rw [← robdGeneralCr_robdLambda hμ]
  exact totalCost_le_robdGeneralCr_mul_totalCost hμ
    (fun i ↦ ⟨robdLambda_pos (hμ i), robdLambda_le_one (hμ i)⟩) hf hf_nn hβ hseq.isMinOn xStar

/-- Optimal competitive ratio `crStar (minMu μ)` of decoupled ROBD against `optTotalCost`. -/
theorem totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq {T N d : ℕ} [NeZero N]
    {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 ≤ β)
    (hseq : IsDecoupledRobdSeq f μ β A src tgt x0 xR) :
    totalCost f A src tgt β x0 xR ≤ crStar (minMu μ) * optTotalCost f A src tgt β x0 := by
  rw [← robdGeneralCr_robdLambda hμ]
  exact totalCost_le_robdGeneralCr_mul_optTotalCost hμ
    (fun i ↦ ⟨robdLambda_pos (hμ i), robdLambda_le_one (hμ i)⟩) hf hf_nn hβ hseq.isMinOn

/-- Instance-independent asymptotic competitive ratio `crStar (minMu μ)` (with zero additive
error) for any horizon-indexed family of decoupled ROBD trajectories. -/
theorem hasAsymptoticCR_decoupledRobd {N d : ℕ} [NeZero N] {ι : ℕ → Type*}
    {r : ∀ T : ℕ, ι T → Fin T → ℕ} {E : ∀ T : ℕ, ι T → Fin T → Type*}
    [∀ T inst t, Fintype (E T inst t)]
    {f : ∀ T : ℕ, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ (T : ℕ) (inst : ι T) (t : Fin T), E T inst t → Matrix (Fin (r T inst t)) (Fin d) ℝ}
    {src tgt : ∀ (T : ℕ) (inst : ι T) (t : Fin T), E T inst t → Fin N}
    {x0 : ∀ T : ℕ, ι T → Fin N → EuclideanSpace ℝ (Fin d)}
    {xR : ∀ T : ℕ, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 ≤ β)
    (hf : ∀ T (inst : ι T) t i, StrongConvexOn Set.univ (μ i) (f T inst t i))
    (hf_nn : ∀ T (inst : ι T) t i y, 0 ≤ f T inst t i y)
    (hseq : ∀ T (inst : ι T),
      IsDecoupledRobdSeq (f T inst) μ β (A T inst) (src T inst) (tgt T inst)
        (x0 T inst) (xR T inst)) :
    HasAsymptoticCR
      (fun T inst ↦ totalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β
        (x0 T inst) (xR T inst))
      (fun T inst ↦ optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst))
      (crStar (minMu μ)) := by
  rw [hasAsymptoticCR_iff]
  refine ⟨fun _ ↦ 0, tendsto_const_nhds, fun T _ inst ↦ ?_⟩
  simpa only [add_zero] using
    totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq hμ (hf T inst) (hf_nn T inst)
      hβ (hseq T inst)

end DecoupledRobdCR

/-! ### 4. Exact Midpoint Elimination and Bias-Free Decoupled Objective -/

section MidpointElimination

/-- Auxiliary edge-midpoint vector `z_e = (1 / 2) • (x (src e) + x (tgt e))` in
`EdgeSpace E d`. -/
def edgeMidpoint {N d : ℕ} {E : Type*} (src tgt : E → Fin N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EdgeSpace E d :=
  WithLp.toLp 2 (fun e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e)))

/-- Definitional unfolding of `edgeMidpoint`. -/
theorem edgeMidpoint_def {N d : ℕ} {E : Type*} (src tgt : E → Fin N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    edgeMidpoint src tgt x =
      WithLp.toLp 2 (fun e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e))) := by rfl

/-- Coordinatewise evaluation of `edgeMidpoint`. -/
@[simp]
theorem edgeMidpoint_apply {N d : ℕ} {E : Type*} (src tgt : E → Fin N)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (e : E) :
    edgeMidpoint src tgt x e = (1 / 2 : ℝ) • (x (src e) + x (tgt e)) := by rfl

private lemma norm_sub_sq_add_norm_sub_sq_midpoint {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (u v c : F) :
    ‖u - c‖ ^ 2 + ‖v - c‖ ^ 2 =
      (1 / 2 : ℝ) * ‖u - v‖ ^ 2 + 2 * ‖c - (1 / 2 : ℝ) • (u + v)‖ ^ 2 := by
  set p : F := c - (1 / 2 : ℝ) • (u + v)
  set q : F := (1 / 2 : ℝ) • (u - v)
  have hu : u - c = q - p := by simp only [p, q]; module
  have hv : v - c = -(q + p) := by simp only [p, q]; module
  have hq : ‖q‖ ^ 2 = (1 / 4 : ℝ) * ‖u - v‖ ^ 2 := by
    simp only [q, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; norm_num
  rw [hu, hv, norm_neg, norm_sub_sq_real, norm_add_sq_real, hq]; ring

section RoundMidpoint

variable {N d r : ℕ} {E : Type*} [Fintype E]

/-- Exact parallelogram decomposition of `decoupledF` into `coupledF` plus `2 * β` times the
edge-midpoint residual energy whenever every edge has distinct endpoints. -/
theorem decoupledF_eq_coupledF_add (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ)
    (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) (z : EdgeSpace E d) :
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)) =
      coupledF f lam β A src tgt xPrev (fun i ↦ x i) +
        2 * β * ∑ e : E,
          ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 := by
  rw [decoupledF_eq_sum_edges f lam β A hne xPrev (WithLp.toLp 2 (x, z)), coupledF_def,
    roundDissimCost_def]
  have hedge : ∀ e : E,
      ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (z e)‖ ^ 2 +
          ‖(A e).toEuclideanLin (x (tgt e)) - (A e).toEuclideanLin (z e)‖ ^ 2 =
        (1 / 2 : ℝ) * ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))‖ ^ 2 +
          2 * ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 :=
    fun e ↦ by rw [norm_sub_sq_add_norm_sub_sq_midpoint, map_sub, map_smul, map_add]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  simp_rw [hedge, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- Orientation-indexed form of `decoupledF_eq_coupledF_add`. -/
theorem decoupledF_eq_coupledF_add_of_orientation {G : SimpleGraph (Fin N)} {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) (z : EdgeSpace E d) :
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)) =
      coupledF f lam β A src tgt xPrev (fun i ↦ x i) +
        2 * β * ∑ e : E,
          ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 :=
  decoupledF_eq_coupledF_add f lam β A horient.src_ne_tgt xPrev x z

/-- Evaluating `decoupledF` at `(x, edgeMidpoint src tgt x)` recovers `coupledF` on `x`. -/
theorem decoupledF_edgeMidpoint_eq_coupledF (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) {src tgt : E → Fin N}
    (hne : ∀ e, src e ≠ tgt e) (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) :
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, edgeMidpoint src tgt (fun i ↦ x i))) =
      coupledF f lam β A src tgt xPrev (fun i ↦ x i) := by
  rw [decoupledF_eq_coupledF_add f lam β A hne xPrev x]
  simp only [edgeMidpoint_apply, sub_self, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero, add_zero]

/-- Function-space variant of `decoupledF_edgeMidpoint_eq_coupledF`. -/
theorem decoupledF_toLp_edgeMidpoint_eq_coupledF (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) {src tgt : E → Fin N}
    (hne : ∀ e, src e ≠ tgt e) (xPrev x : Fin N → EuclideanSpace ℝ (Fin d)) :
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (WithLp.toLp 2 x, edgeMidpoint src tgt x)) =
      coupledF f lam β A src tgt xPrev x :=
  decoupledF_edgeMidpoint_eq_coupledF f lam β A hne xPrev (WithLp.toLp 2 x)

/-- Lower bound `coupledF ... (fun i ↦ w.fst i) ≤ decoupledF ... w` for all `w` and `0 ≤ β`. -/
theorem coupledF_le_decoupledF (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) :
    coupledF f lam β A src tgt xPrev (fun i ↦ w.fst i) ≤
      decoupledF f lam β A src tgt xPrev w := by
  rw [coupledF_def, roundDissimCost_def, decoupledF_def]
  simp_rw [localAgentObj_def]
  conv_rhs => rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdis : (β / 2) * ∑ e : E,
        ‖(A e).toEuclideanLin (w.fst (src e)) - (A e).toEuclideanLin (w.fst (tgt e))‖ ^ 2 ≤
      β * ∑ i : Fin N, ∑ e ∈ Finset.univ.filter (fun e ↦ i = src e ∨ i = tgt e),
        ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    have hedge : ∀ e : E,
        (1 / 2 : ℝ) *
            ‖(A e).toEuclideanLin (w.fst (src e)) - (A e).toEuclideanLin (w.fst (tgt e))‖ ^ 2 ≤
          ∑ i : Fin N,
            if i = src e ∨ i = tgt e then
              ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2
            else 0 := fun e ↦ by
      by_cases heq : src e = tgt e
      · rw [heq, sub_self, norm_zero]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
        exact Finset.sum_nonneg fun i _ ↦ by split_ifs <;> positivity
      · have hsplit : ∀ i : Fin N,
            (if i = src e ∨ i = tgt e then
              ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 else 0) =
              (if i = src e then
                ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 else 0) +
              (if i = tgt e then
                ‖(A e).toEuclideanLin (w.fst i) - (A e).toEuclideanLin (w.snd e)‖ ^ 2 else 0) :=
          fun i ↦ by
            by_cases hs : i = src e
            · subst hs; simp only [true_or, ↓reduceIte, heq, add_zero]
            · by_cases ht : i = tgt e
              · subst ht; simp only [or_true, ↓reduceIte, Ne.symm heq, zero_add]
              · simp only [hs, ht, or_self, ↓reduceIte, add_zero]
        simp_rw [hsplit]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte]
        rw [norm_sub_sq_add_norm_sub_sq_midpoint]
        linarith [sq_nonneg ‖(A e).toEuclideanLin (w.snd e) -
          (1 / 2 : ℝ) • ((A e).toEuclideanLin (w.fst (src e)) +
            (A e).toEuclideanLin (w.fst (tgt e)))‖]
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) ↦ hedge e) hβ
    rw [← Finset.mul_sum] at hsum
    linarith
  linarith

/-- For any fixed agent vector `x`, `edgeMidpoint src tgt (fun i ↦ x i)` globally minimizes the
`z`-block of `decoupledF` whenever `0 ≤ β` and every edge has distinct endpoints. -/
theorem isMinOn_snd_decoupledF_edgeMidpoint (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) {β : ℝ} (hβ : 0 ≤ β) (A : E → Matrix (Fin r) (Fin d) ℝ)
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e) (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (x : AgentSpace N d) :
    IsMinOn (fun z : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)))
      Set.univ (edgeMidpoint src tgt (fun i ↦ x i)) := fun z _ ↦ by
  change decoupledF f lam β A src tgt xPrev
      (WithLp.toLp 2 (x, edgeMidpoint src tgt (fun i ↦ x i))) ≤
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z))
  rw [decoupledF_edgeMidpoint_eq_coupledF f lam β A hne xPrev x,
    decoupledF_eq_coupledF_add f lam β A hne xPrev x z]
  exact le_add_of_nonneg_right
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Uniqueness of the `z`-block minimizer `edgeMidpoint` when `0 < β` and every `A e` satisfies
`IsDissimilarityMatrix m l (A e)`. -/
theorem eq_edgeMidpoint_of_isMinOn_snd_decoupledF
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β m l : ℝ} (hβ : 0 < β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)} {x : AgentSpace N d} {z : EdgeSpace E d}
    (hz : IsMinOn
      (fun z' : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z')))
      Set.univ z) :
    z = edgeMidpoint src tgt (fun i ↦ x i) := by
  have hle : decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)) ≤
      decoupledF f lam β A src tgt xPrev
        (WithLp.toLp 2 (x, edgeMidpoint src tgt (fun i ↦ x i))) := hz (mem_univ _)
  rw [decoupledF_eq_coupledF_add f lam β A hne xPrev x z,
    decoupledF_edgeMidpoint_eq_coupledF f lam β A hne xPrev x] at hle
  have hmul_le : 2 * β * ∑ e : E,
      ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 ≤ 0 := by linarith
  have hsum_eq : ∑ e : E,
      ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right hmul_le (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
  ext e j
  have he := sq_eq_zero_iff.1 (hsum_eq e (Finset.mem_univ e))
  have hmap : (A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e))) =
      (A e).toEuclideanLin 0 := by rw [map_zero]; exact norm_eq_zero.1 he
  exact congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ v j) (sub_eq_zero.1 ((hA e).injective hmap))

/-- Exact characterization of the `z`-block minimizer of `decoupledF` as `edgeMidpoint`. -/
theorem isMinOn_snd_decoupledF_iff
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β m l : ℝ} (hβ : 0 < β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)} (x : AgentSpace N d) (z : EdgeSpace E d) :
    IsMinOn (fun z' : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z')))
        Set.univ z ↔ z = edgeMidpoint src tgt (fun i ↦ x i) :=
  ⟨eq_edgeMidpoint_of_isMinOn_snd_decoupledF hβ hA hne,
    fun h ↦ h ▸ isMinOn_snd_decoupledF_edgeMidpoint f lam hβ.le A hne xPrev x⟩

/-- In every ACORD inner alternating-minimization step with `0 < β` and full-rank dissimilarity
matrices, `zSeq (k + 1)` equals the exact edge midpoint of `xSeq (k + 1)`. -/
theorem IsAcordRoundIteratesFrom.zSeq_succ_eq_edgeMidpoint
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)} {xInit : AgentSpace N d} {zInit : EdgeSpace E d}
    {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d}
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (hβ : 0 < β) (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (hne : ∀ e, src e ≠ tgt e)
    (k : ℕ) : zSeq (k + 1) = edgeMidpoint src tgt (fun i ↦ xSeq (k + 1) i) :=
  eq_edgeMidpoint_of_isMinOn_snd_decoupledF hβ hA hne
    ((isAcordRoundIteratesFrom_iff.1 hiter).2.2.isMinOn_snd k)

/-- Projection of any global minimizer `wStar` of `decoupledF` to a global minimizer of
`coupledF`. -/
theorem isMinOn_coupledF_of_isMinOn_decoupledF
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
    {wStar : WithLp 2 (AgentSpace N d × EdgeSpace E d)}
    (hw : IsMinOn (decoupledF f lam β A src tgt xPrev) Set.univ wStar) :
    IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ (fun i ↦ wStar.fst i) := fun x _ ↦ calc
  coupledF f lam β A src tgt xPrev (fun i ↦ wStar.fst i)
    ≤ decoupledF f lam β A src tgt xPrev wStar :=
      coupledF_le_decoupledF f lam hβ A src tgt xPrev wStar
  _ ≤ decoupledF f lam β A src tgt xPrev
        (WithLp.toLp 2 (WithLp.toLp 2 x, edgeMidpoint src tgt x)) := hw (mem_univ _)
  _ = coupledF f lam β A src tgt xPrev x :=
      decoupledF_toLp_edgeMidpoint_eq_coupledF f lam β A hne xPrev x

/-- Coincidence of optimal values `decoupledF ... wStar = coupledF ... (fun i ↦ wStar.fst i)` at
any global minimizer `wStar` of `decoupledF`. -/
theorem decoupledF_eq_coupledF_of_isMinOn
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
    {wStar : WithLp 2 (AgentSpace N d × EdgeSpace E d)}
    (hw : IsMinOn (decoupledF f lam β A src tgt xPrev) Set.univ wStar) :
    decoupledF f lam β A src tgt xPrev wStar =
      coupledF f lam β A src tgt xPrev (fun i ↦ wStar.fst i) :=
  le_antisymm
    ((hw (mem_univ
        (WithLp.toLp 2 (wStar.fst, edgeMidpoint src tgt (fun i ↦ wStar.fst i))))).trans_eq
      (decoupledF_edgeMidpoint_eq_coupledF f lam β A hne xPrev wStar.fst))
    (coupledF_le_decoupledF f lam hβ A src tgt xPrev wStar)

/-- Lifting any global minimizer `xStar` of `coupledF` to a global minimizer
`(xStar, edgeMidpoint src tgt xStar)` of `decoupledF`. -/
theorem isMinOn_decoupledF_edgeMidpoint_of_isMinOn_coupledF
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β : ℝ} (hβ : 0 ≤ β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {xPrev xStar : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ xStar) :
    IsMinOn (decoupledF f lam β A src tgt xPrev) Set.univ
      (WithLp.toLp 2 (WithLp.toLp 2 xStar, edgeMidpoint src tgt xStar)) := fun w _ ↦ calc
  decoupledF f lam β A src tgt xPrev
      (WithLp.toLp 2 (WithLp.toLp 2 xStar, edgeMidpoint src tgt xStar))
    = coupledF f lam β A src tgt xPrev xStar :=
      decoupledF_toLp_edgeMidpoint_eq_coupledF f lam β A hne xPrev xStar
  _ ≤ coupledF f lam β A src tgt xPrev (fun i ↦ w.fst i) := hx (mem_univ _)
  _ ≤ decoupledF f lam β A src tgt xPrev w := coupledF_le_decoupledF f lam hβ A src tgt xPrev w

/-- Complete equivalence between global minimizers of `decoupledF` and global minimizers of
`coupledF` paired with `edgeMidpoint` when `0 < β` and every `A e` is a dissimilarity matrix. -/
theorem isMinOn_decoupledF_iff_isMinOn_coupledF
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β m l : ℝ} (hβ : 0 < β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
    (wStar : WithLp 2 (AgentSpace N d × EdgeSpace E d)) :
    IsMinOn (decoupledF f lam β A src tgt xPrev) Set.univ wStar ↔
      IsMinOn (coupledF f lam β A src tgt xPrev) Set.univ (fun i ↦ wStar.fst i) ∧
        wStar.snd = edgeMidpoint src tgt (fun i ↦ wStar.fst i) := by
  constructor
  · intro hw
    have hsnd : IsMinOn
        (fun z' : EdgeSpace E d ↦
          decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (wStar.fst, z')))
        Set.univ wStar.snd := fun z _ ↦ hw (mem_univ (WithLp.toLp 2 (wStar.fst, z)))
    exact ⟨isMinOn_coupledF_of_isMinOn_decoupledF hβ.le hne hw,
      eq_edgeMidpoint_of_isMinOn_snd_decoupledF hβ hA hne hsnd⟩
  · rintro ⟨hx, hz⟩
    have hw_eq : wStar = WithLp.toLp 2
        (WithLp.toLp 2 (fun i ↦ wStar.fst i), edgeMidpoint src tgt (fun i ↦ wStar.fst i)) := by
      rw [← hz]; rfl
    rw [hw_eq]
    exact isMinOn_decoupledF_edgeMidpoint_of_isMinOn_coupledF hβ.le hne hx

end RoundMidpoint

section HorizonNoBias

variable {T N d : ℕ} {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]

/-- Any online trajectory `xTil` obtained by per-round joint minimization of `decoupledF` with
local weights `robdLambda (μ i)` satisfies `IsDecoupledRobdSeq`. -/
theorem isDecoupledRobdSeq_of_isMinOn_decoupledF
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} (hne : ∀ (t : Fin T) (e : E t), src t e ≠ tgt t e)
    (hβ : 0 ≤ β) {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xTil : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (zStar : ∀ t : Fin T, EdgeSpace (E t) d)
    (hmin : ∀ t : Fin T,
      IsMinOn (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
        (prevAction xTil x0 t)) Set.univ
        (WithLp.toLp 2 (WithLp.toLp 2 (xTil t), zStar t))) :
    IsDecoupledRobdSeq f μ β A src tgt x0 xTil :=
  isDecoupledRobdSeq_iff.2 fun t ↦ isMinOn_coupledF_of_isMinOn_decoupledF hβ (hne t) (hmin t)

/-- Bias-free competitive ratio of the decoupled ACORD objective: solving `decoupledF` jointly at
each round yields a trajectory satisfying `IsDecoupledRobdSeq` and achieving the optimal
competitive ratio `crStar (minMu μ)`. -/
theorem no_bias_competitive_ratio_of_decoupledF [NeZero N]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} (hne : ∀ (t : Fin T) (e : E t), src t e ≠ tgt t e)
    {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xTil : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (zStar : ∀ t : Fin T, EdgeSpace (E t) d)
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 ≤ β)
    (hmin : ∀ t : Fin T,
      IsMinOn (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
        (prevAction xTil x0 t)) Set.univ
        (WithLp.toLp 2 (WithLp.toLp 2 (xTil t), zStar t))) :
    IsDecoupledRobdSeq f μ β A src tgt x0 xTil ∧
      totalCost f A src tgt β x0 xTil ≤ crStar (minMu μ) * optTotalCost f A src tgt β x0 := by
  have hseq := isDecoupledRobdSeq_of_isMinOn_decoupledF hne hβ zStar hmin
  exact ⟨hseq, totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq hμ hf hf_nn hβ hseq⟩

/-- Exact trajectory coincidence `xTil = xR`: any per-round joint minimizer trajectory `xTil` of
`decoupledF` coincides identically with any `IsDecoupledRobdSeq` trajectory `xR`. -/
theorem eq_of_isDecoupledRobdSeq_of_isMinOn_decoupledF
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {src tgt : ∀ t : Fin T, E t → Fin N} (hne : ∀ (t : Fin T) (e : E t), src t e ≠ tgt t e)
    {x0 : Fin N → EuclideanSpace ℝ (Fin d)}
    {xTil xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (zStar : ∀ t : Fin T, EdgeSpace (E t) d)
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hβ : 0 ≤ β)
    (hseq : IsDecoupledRobdSeq f μ β A src tgt x0 xR)
    (hmin : ∀ t : Fin T,
      IsMinOn (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
        (prevAction xTil x0 t)) Set.univ
        (WithLp.toLp 2 (WithLp.toLp 2 (xTil t), zStar t))) :
    xTil = xR := by
  have htil := isDecoupledRobdSeq_of_isMinOn_decoupledF hne hβ zStar hmin
  have hcurv : ∀ i, 0 < μ i + robdLambda (μ i) := fun i ↦ add_pos (hμ i) (robdLambda_pos (hμ i))
  have hind : ∀ (k : ℕ) (hk : k < T), xTil ⟨k, hk⟩ = xR ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk
        have hp1 : prevAction xTil x0 ⟨0, hk⟩ = x0 := by simp only [prevAction_def, ↓reduceIte]
        have hp2 : prevAction xR x0 ⟨0, hk⟩ = x0 := by simp only [prevAction_def, ↓reduceIte]
        have hm1 := htil.isMinOn ⟨0, hk⟩
        have hm2 := hseq.isMinOn ⟨0, hk⟩
        rw [hp1] at hm1; rw [hp2] at hm2
        exact eq_of_isMinOn_coupledF (hf ⟨0, hk⟩) hcurv hβ hm1 hm2
    | succ m ih =>
        intro hk
        have hprev_eq : prevAction xTil x0 ⟨m + 1, hk⟩ = prevAction xR x0 ⟨m + 1, hk⟩ := by
          rw [prevAction_mk_succ xTil x0 hk, prevAction_mk_succ xR x0 hk,
            ih (Nat.lt_of_succ_lt hk)]
        have hm1 := htil.isMinOn ⟨m + 1, hk⟩
        rw [hprev_eq] at hm1
        exact eq_of_isMinOn_coupledF (hf ⟨m + 1, hk⟩) hcurv hβ hm1 (hseq.isMinOn ⟨m + 1, hk⟩)
  funext t
  exact hind t.val t.isLt

end HorizonNoBias

end MidpointElimination

end Papers.arxiv_2411_08355

end

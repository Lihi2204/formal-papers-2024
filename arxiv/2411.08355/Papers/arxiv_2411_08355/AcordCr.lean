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

public import Papers.arxiv_2411_08355.AltMinAcord
public import Papers.arxiv_2411_08355.ApproxFramework
public import Papers.arxiv_2411_08355.DecoupledRobd

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-Iteration Competitive Ratio and Asymptotic Optimality of ACORD

This module formalizes per-round alternating-minimization accuracy, finite-horizon and
instance-independent asymptotic competitive ratios (bounded, unbounded, and Network Crawl),
logarithmic `ε`-scaling, and `K_t → ∞` trajectory convergence to decoupled ROBD from:
Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
Convex Optimization*, arXiv:2411.08355v1.

## Source correspondence (`main.tex`, `arXiv:2411.08355v1`)

* Section `\ref{subsec:acord}`, Theorem `\ref{main_thm:CR}` (`\eqref{eqn:Kt_value}`,
  `main.tex:205-216`) and Appendix `\ref{appendix_ssec: ACORD_CR}` (`\eqref{eqn12}`,
  `main.tex:1606-1686`): `acordCrFactor`, `acordCrFactor_le_two_mul_add_one`,
  `tendsto_acordCrFactor`, `acord_round_accuracy`, `totalCost_acord_bounded_le_optTotalCost`,
  `hasAsymptoticCR_acord_bounded`.
* Section `\ref{subsec:acord}`, Remark `\ref{remark: error_term_decay}` (`main.tex:217-222`):
  `acordCrEpsDelta`, `acordCrEpsKt`, `acordCrEpsSteps`, `acordCrEpsKt_bigO_log_inv_eps`,
  `acord_cr_within_eps_of_steps`.
* Section `\ref{sec: main_results}`, Corollary `\ref{corr: acord_asym_opt}` (`main.tex:243-247`):
  `robdPotential_coupledF_min_le`, `norm_coupledF_min_sub_le`, `existsUnique_isDecoupledRobdSeq`,
  `tendsto_acord_trajectory_of_tendsto_K`, `tendsto_totalCost_acord_of_tendsto_K`.
* Section `\ref{sec: main_results}` ("Handling Unbounded Costs and Space",
  `\eqref{eqn: K_t_value_unbounded}`, Sub-routine `\ref{alg:consensus}`, `main.tex:267-295`):
  `totalCost_acord_unbounded_le_optTotalCost`, `totalCost_acord_networkCrawl_le_optTotalCost`,
  `hasAsymptoticCR_acord_unbounded`.

## Formalization Notes

* In `\eqref{eqn: K_t_value_unbounded}` (`main.tex:272`), `\max_i (\mu_i + \lambda_1^i)` is
  omitted from the numerator, while Sub-routine `\ref{alg:consensus}` (`main.tex:288`) uses `32`
  instead of `128`; `acordKtUnbounded_paper_typo_counterexample` shows both strictly
  underestimate `acordKt` at `F_0 = N (M_f + M_s^2 / 2)`. Using `acordKtUnboundedSteps` restores
  the Theorem `\ref{main_thm:CR}` guarantee.
-/

public section

noncomputable section

open Filter Set TauCeti Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Strict Curvature-Smoothness Separation and Per-Round ACORD Accuracy -/

section RoundAccuracy

/-- On any graph with `[Nonempty E]`, `acordMaxDegSigma G μ β m < 4 * β * m`. -/
theorem acordMaxDegSigma_lt_four_mul_of_nonempty {N : ℕ} [NeZero N] {E : Type*} [Nonempty E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) (μ : Fin N → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    acordMaxDegSigma G μ β m < 4 * β * m := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hdeg_pos : 0 < G.degree (src e₀) := G.card_neighborFinset_eq_degree (src e₀) ▸
    Finset.card_pos.2 ⟨tgt e₀, (G.mem_neighborFinset _ _).2 (horient.adj e₀)⟩
  have hmax_pos : (0 : ℝ) < (G.maxDegree : ℝ) :=
    Nat.cast_pos.2 (lt_of_lt_of_le hdeg_pos (G.degree_le_maxDegree (src e₀)))
  refine lt_of_le_of_ne (acordMaxDegSigma_le_four_mul G μ β m) fun heq ↦ ?_
  have hdet := Real.sub_diagQuadMinEig_mul_sub
    (a := minMuPlusRobdLambda μ + 2 * β * m * (G.maxDegree : ℝ))
    (c := -2 * β * m) (d := 4 * β * m) (w := 2 * (G.maxDegree : ℝ)) (by positivity)
  rw [← acordMaxDegSigma_def, heq, sub_self, mul_zero] at hdet
  linarith [show 0 < (-2 * β * m) ^ 2 * (2 * (G.maxDegree : ℝ)) by positivity]

/-- On any graph with `[Nonempty E]`, `acordSigma G μ β m < 4 * β * m`. -/
theorem acordSigma_lt_four_mul_of_nonempty {N : ℕ} [NeZero N] {E : Type*} [Nonempty E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) (μ : Fin N → ℝ) {β m : ℝ} (hβ : 0 < β) (hm : 0 < m) :
    acordSigma G μ β m < 4 * β * m := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  let u : Fin N → ℝ := fun _ ↦ 1
  have hadj : G.Adj (src e₀) (tgt e₀) := horient.adj e₀
  have hquad : (2 : ℝ) ≤ u ⬝ᵥ (G.signlessLapMatrix ℝ *ᵥ u) := by
    rw [G.dotProduct_signlessLapMatrix_mulVec u]
    have hinner : (4 : ℝ) ≤ ∑ j : Fin N, if G.Adj (src e₀) j then (u (src e₀) + u j) ^ 2 else 0 :=
      calc (4 : ℝ) = if G.Adj (src e₀) (tgt e₀) then (u (src e₀) + u (tgt e₀)) ^ 2 else 0 := by
            simp only [hadj, ↓reduceIte, u]; norm_num
        _ ≤ _ := Finset.single_le_sum
            (f := fun j ↦ if G.Adj (src e₀) j then (u (src e₀) + u j) ^ 2 else 0)
            (fun _ _ ↦ by split_ifs <;> positivity) (Finset.mem_univ (tgt e₀))
    have houter := hinner.trans <| Finset.single_le_sum
      (f := fun i ↦ ∑ j : Fin N, if G.Adj i j then (u i + u j) ^ 2 else 0)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity)
      (Finset.mem_univ (src e₀))
    exact (le_div_iff₀ (by norm_num)).2 (by linarith)
  have hray := G.signlessLapSpectralRadius_dotProduct_mulVec_le u
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 (NeZero.pos N)
  have huu : u ⬝ᵥ u = (N : ℝ) := by
    simp only [dotProduct, u, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have hq_pos : 0 < G.signlessLapSpectralRadius :=
    pos_of_mul_pos_left (by linarith) (huu ▸ hN_pos.le)
  refine lt_of_le_of_ne (acordSigma_le_four_mul G μ β m) fun heq ↦ ?_
  have hdet := Real.sub_diagQuadMinEig_mul_sub
    (a := Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ)))
    (c := -2 * β * m) (d := 4 * β * m) (w := G.signlessLapSpectralRadius) hq_pos.le
  rw [← acordSigma_def, heq, sub_self, mul_zero] at hdet
  linarith [show 0 < (-2 * β * m) ^ 2 * G.signlessLapSpectralRadius by positivity]

private lemma sep_acordMaxDegSigma {N : ℕ} [NeZero N] {E : Type*} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    (μ : Fin N → ℝ) {β m l : ℝ} (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) :
    IsEmpty E ∨ acordMaxDegSigma G μ β m < 4 * β * l := by
  rcases isEmpty_or_nonempty E with hE | _
  · exact Or.inl hE
  · exact Or.inr
      ((acordMaxDegSigma_lt_four_mul_of_nonempty horient μ hβ hm).trans_le (by nlinarith))

private lemma sep_acordSigma {N : ℕ} [NeZero N] {E : Type*} {G : SimpleGraph (Fin N)}
    [DecidableRel G.Adj] {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    (μ : Fin N → ℝ) {β m l : ℝ} (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) :
    IsEmpty E ∨ acordSigma G μ β m < 4 * β * l := by
  rcases isEmpty_or_nonempty E with hE | _
  · exact Or.inl hE
  · exact Or.inr ((acordSigma_lt_four_mul_of_nonempty horient μ hβ hm).trans_le (by nlinarith))

private lemma pow_pred_mul_le_of_delta {N : ℕ} [NeZero N] {μ : Fin N → ℝ} {β l σ F0 Δ0 δ : ℝ}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hl : 0 < l) (hσ : 0 < σ) (hσ_lt : σ < 4 * β * l)
    (hδ : 0 < δ) (hΔ0_nn : 0 ≤ Δ0) (hΔ0_le : Δ0 ≤ F0) {k : ℕ}
    (hk : 1 + Nat.ceil (Real.log (32 * β * l * F0 * maxMuPlusRobdLambda μ /
        (δ ^ 2 * (σ * minRobdLambda μ) ^ 2)) / Real.log (4 * β * l / (4 * β * l - σ))) ≤ k) :
    (1 - σ / (4 * β * l)) ^ (k - 1) * Δ0 ≤
      (δ ^ 2 * (σ * minRobdLambda μ) ^ 2) / (32 * β * l * maxMuPlusRobdLambda μ) := by
  have h4βl : 0 < 4 * β * l := by positivity
  have hsub : 0 < 4 * β * l - σ := sub_pos.2 hσ_lt
  have hlam := minRobdLambda_pos hμ; have hmax := maxMuPlusRobdLambda_pos hμ
  set D := 32 * β * l * maxMuPlusRobdLambda μ; have hD_pos : 0 < D := by positivity
  set num := δ ^ 2 * (σ * minRobdLambda μ) ^ 2; have hnum_pos : 0 < num := by positivity
  have hq_nn : 0 ≤ 1 - σ / (4 * β * l) := sub_nonneg.2 ((div_le_one h4βl).2 hσ_lt.le)
  have hq_le : 1 - σ / (4 * β * l) ≤ 1 := sub_le_self 1 (div_nonneg hσ.le h4βl.le)
  set R := 32 * β * l * F0 * maxMuPlusRobdLambda μ / num
  have hR_eq : R = D * F0 / num := by dsimp only [R, D]; ring
  rcases le_or_gt R 1 with hR_le | hR_gt
  · have hDF0 : D * F0 ≤ num := (div_le_one hnum_pos).1 (hR_eq ▸ hR_le)
    calc (1 - σ / (4 * β * l)) ^ (k - 1) * Δ0 ≤ 1 * F0 :=
          mul_le_mul (pow_le_one₀ hq_nn hq_le) hΔ0_le hΔ0_nn zero_le_one
      _ ≤ num / D := (le_div_iff₀ hD_pos).2 (by linarith)
  · have hDF0_pos : 0 < D * F0 := by have := (one_lt_div hnum_pos).1 (hR_eq ▸ hR_gt); linarith
    have hF0_pos : 0 < F0 := pos_of_mul_pos_right hDF0_pos hD_pos.le
    set r := 4 * β * l / (4 * β * l - σ)
    have hr_gt : 1 < r := (one_lt_div hsub).2 (by linarith)
    have hk1 : 1 ≤ k := by omega
    have hcast : ((1 + Nat.ceil (Real.log R / Real.log r) : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 hk
    rw [Nat.cast_add, Nat.cast_one] at hcast
    have hk1_ge : Real.log R / Real.log r ≤ ((k - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk1, Nat.cast_one]; linarith [Nat.le_ceil (Real.log R / Real.log r)]
    have hR_le_pow : R ≤ r ^ (k - 1) := calc
      R = Real.exp (Real.log R) := (Real.exp_log (zero_lt_one.trans hR_gt)).symm
      _ ≤ Real.exp (((k - 1 : ℕ) : ℝ) * Real.log r) :=
          Real.exp_le_exp.2 ((div_le_iff₀ (Real.log_pos hr_gt)).1 hk1_ge)
      _ = r ^ (k - 1) := by rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans hr_gt)]
    have hq_inv : 1 - σ / (4 * β * l) = r⁻¹ := by dsimp only [r]; field_simp [h4βl.ne', hsub.ne']
    calc (1 - σ / (4 * β * l)) ^ (k - 1) * Δ0 ≤ R⁻¹ * F0 :=
          mul_le_mul
            (by rw [hq_inv, inv_pow]; exact inv_anti₀ (zero_lt_one.trans hR_gt) hR_le_pow)
            hΔ0_le hΔ0_nn (inv_nonneg.2 (zero_lt_one.trans hR_gt).le)
      _ = num / D := by rw [hR_eq, inv_div]; field_simp [hD_pos.ne', hF0_pos.ne']

section RoundDefs

variable {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E] {G : SimpleGraph (Fin N)}
  {src tgt : E → Fin N} {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
  {β m l F0 : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ} {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
  {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d}
  {wStar : WithLp 2 (AgentSpace N d × EdgeSpace E d)}

private lemma acord_round_accuracy_of_delta (horient : G.IsGraphOrientation src tgt)
    {σ δ : ℝ} (hμ : ∀ i, 0 < μ i) (hf_nn : ∀ i y, 0 ≤ f i y) (hβ : 0 < β) (hm : 0 < m)
    (hml : m ≤ l) (hδ : 0 < δ) (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (hσ : 0 < σ)
    (hσ_m : σ ≤ 4 * β * m) (hσ_sep : IsEmpty E ∨ σ < 4 * β * l)
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hF0 : decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev 0 ≤ F0)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar)
    (hiter : IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq) {k : ℕ}
    (hk : 1 + Nat.ceil (Real.log (32 * β * l * F0 * maxMuPlusRobdLambda μ /
        (δ ^ 2 * (σ * minRobdLambda μ) ^ 2)) / Real.log (4 * β * l / (4 * β * l - σ))) ≤ k) :
    ‖xSeq k - wStar.fst‖ ≤
        (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) * δ ∧
      coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ xSeq k i) -
          coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ wStar.fst i) ≤
        2 * β * (m ^ 2 / l) *
          (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) ^ 2 * δ ^ 2 := by
  have hk1 : 1 ≤ k := by omega
  have hl : 0 < l := hm.trans_le hml
  have hlam := minRobdLambda_pos hμ; have hmax := maxMuPlusRobdLambda_pos hμ
  have hiter0 := isAcordRoundIteratesFrom_iff.2 (isAcordRoundIterates_iff.1 hiter)
  rcases isEmpty_or_nonempty E with hE | hne
  · have : Subsingleton (EdgeSpace E d) :=
      (WithLp.equiv 2 (E → EuclideanSpace ℝ (Fin d))).subsingleton
    obtain ⟨_, _, hseq⟩ := isAcordRoundIterates_iff.1 hiter
    have hfull := hseq.full_eq_of_subsingleton_of_strongConvexOn hσ hconv hstar hk1
    have hfst : xSeq k = wStar.fst :=
      (Optimization.fst_blockAltMinFull xSeq zSeq k).symm.trans (congrArg WithLp.fst hfull)
    refine ⟨by rw [hfst, sub_self, norm_zero]; positivity, ?_⟩
    have hfn : (fun i ↦ xSeq k i) = fun i ↦ wStar.fst i := by rw [hfst]
    rw [hfn, sub_self]; positivity
  · have hσ_lt : σ < 4 * β * l := hσ_sep.resolve_left (not_isEmpty_iff.2 hne)
    set Ψ := decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev
    have h0_eq : WithLp.toLp 2 ((0 : AgentSpace N d), (0 : EdgeSpace E d)) = 0 := rfl
    have hcoup_eq := decoupledF_eq_coupledF_of_isMinOn hβ.le horient.src_ne_tgt hstar
    have hΨstar_nn : 0 ≤ Ψ wStar := by
      dsimp only [Ψ]; rw [hcoup_eq, coupledF_eq_roundHittingPlusDissim_add]
      exact add_nonneg (roundHittingPlusDissim_nonneg hf_nn hβ.le _) (Finset.sum_nonneg fun i _ ↦
        mul_nonneg (div_nonneg (robdLambda_pos (hμ i)).le (by norm_num)) (sq_nonneg _))
    have hdecay := pow_pred_mul_le_of_delta hμ hβ hl hσ hσ_lt hδ
      (sub_nonneg.2 (hstar (mem_univ 0))) ((sub_le_self (Ψ 0) hΨstar_nn).trans hF0) hk
    have hsq_sqrt : (Real.sqrt (maxMuPlusRobdLambda μ)) ^ 2 = maxMuPlusRobdLambda μ :=
      Real.sq_sqrt hmax.le
    constructor
    · have hdist := norm_acord_fst_sub_le horient hσ hσ_lt.le hβ hA hconv hiter0 hstar hk1
      rw [h0_eq] at hdist
      have hmul : 8 * β * l * (1 - σ / (4 * β * l)) ^ (k - 1) * (Ψ 0 - Ψ wStar) ≤
          (σ * (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) * δ) ^ 2 := calc
        _ ≤ 8 * β * l * ((δ ^ 2 * (σ * minRobdLambda μ) ^ 2) /
              (32 * β * l * maxMuPlusRobdLambda μ)) := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hdecay (by positivity)
        _ = _ := by
            field_simp [hβ.ne', hl.ne', hmax.ne', (Real.sqrt_pos.2 hmax).ne']
            rw [hsq_sqrt]; ring
      have hsqrt_le := (Real.sqrt_le_sqrt hmul).trans_eq (Real.sqrt_sq (by positivity))
      exact hdist.trans ((div_le_iff₀ hσ).2 (by linarith))
    · have hval :=
        decoupledF_acord_sub_le_pow_pred horient wStar hσ hσ_lt.le hβ hA hconv hiter0 hk1
      rw [h0_eq] at hval
      have hcoup_le := coupledF_le_decoupledF f (fun i ↦ robdLambda (μ i)) hβ.le A src tgt
        xPrev (WithLp.toLp 2 (xSeq k, zSeq k))
      have hσ_sq : σ ^ 2 ≤ 16 * β ^ 2 * m ^ 2 := by
        have := pow_le_pow_left₀ hσ.le hσ_m 2; linarith
      have hstep1 : (δ ^ 2 * (σ * minRobdLambda μ) ^ 2) / (32 * β * l * maxMuPlusRobdLambda μ) ≤
          2 * β * (m ^ 2 / l) *
            (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) ^ 2 * δ ^ 2 := calc
        _ ≤ (δ ^ 2 * ((16 * β ^ 2 * m ^ 2) * (minRobdLambda μ) ^ 2)) /
              (32 * β * l * maxMuPlusRobdLambda μ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            rw [mul_pow]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hσ_sq (sq_nonneg _)) (sq_nonneg _)
        _ = _ := by
            field_simp [hβ.ne', hl.ne', hmax.ne', (Real.sqrt_pos.2 hmax).ne']
            rw [hsq_sqrt]; ring
      change coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ xSeq k i) ≤
        decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (WithLp.toLp 2 (xSeq k, zSeq k))
        at hcoup_le
      linarith

/-- Per-round ACORD action-distance and objective-gap accuracy for `k ≥ acordKtUnboundedSteps`. -/
theorem acord_round_accuracy (horient : G.IsGraphOrientation src tgt) {T : ℕ} {σ : ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf_nn : ∀ i y, 0 ≤ f i y) (hβ : 0 < β) (hm : 0 < m)
    (hml : m ≤ l) (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (hσ : 0 < σ) (hσ_m : σ ≤ 4 * β * m)
    (hσ_sep : IsEmpty E ∨ σ < 4 * β * l)
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hF0 : decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev 0 ≤ F0)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar)
    (hiter : IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq)
    {k : ℕ} (hk : acordKtUnboundedSteps T μ β l σ F0 ≤ k) :
    ‖xSeq k - wStar.fst‖ ≤
        (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) * (1 / (2 * (T : ℝ) ^ 2)) ∧
      coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ xSeq k i) -
          coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ wStar.fst i) ≤
        2 * β * (m ^ 2 / l) *
          (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) ^ 2 *
          (1 / (4 * (T : ℝ) ^ 4)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le zero_lt_one hT)
  have harg : 32 * β * l * F0 * maxMuPlusRobdLambda μ /
      ((1 / (2 * (T : ℝ) ^ 2)) ^ 2 * (σ * minRobdLambda μ) ^ 2) =
      (T : ℝ) ^ 4 * 128 * β * l * F0 * maxMuPlusRobdLambda μ / (σ * minRobdLambda μ) ^ 2 := by
    by_cases hden : (σ * minRobdLambda μ) ^ 2 = 0
    · simp only [hden, mul_zero, div_zero]
    · field_simp [hT_pos.ne', hden]; ring
  have hk' : 1 + Nat.ceil (Real.log (32 * β * l * F0 * maxMuPlusRobdLambda μ /
        ((1 / (2 * (T : ℝ) ^ 2)) ^ 2 * (σ * minRobdLambda μ) ^ 2)) /
      Real.log (4 * β * l / (4 * β * l - σ))) ≤ k := by
    rwa [harg, ← acordKtUnbounded_def, ← acordKtUnboundedSteps_def]
  have hsq : (1 / (2 * (T : ℝ) ^ 2)) ^ 2 = 1 / (4 * (T : ℝ) ^ 4) := by ring
  simpa only [hsq] using acord_round_accuracy_of_delta horient hμ hf_nn hβ hm hml (by positivity)
    hA hσ hσ_m hσ_sep hconv hF0 hstar hiter hk'

/-- Unconditional per-round ACORD accuracy on any finite simple graph `G` with
`acordMaxDegSigma G μ β m`. -/
theorem acord_round_accuracy_maxDeg [DecidableRel G.Adj]
    (horient : G.IsGraphOrientation src tgt) {T : ℕ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hf_nn : ∀ i y, 0 ≤ f i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hF0 : decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev 0 ≤ F0)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar)
    (hiter : IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq)
    {k : ℕ} (hk : acordKtUnboundedSteps T μ β l (acordMaxDegSigma G μ β m) F0 ≤ k) :
    ‖xSeq k - wStar.fst‖ ≤
        (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) * (1 / (2 * (T : ℝ) ^ 2)) ∧
      coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ xSeq k i) -
          coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ wStar.fst i) ≤
        2 * β * (m ^ 2 / l) *
          (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) ^ 2 *
          (1 / (4 * (T : ℝ) ^ 4)) :=
  acord_round_accuracy horient hT hμ hf_nn hβ hm hml hA (acordMaxDegSigma_pos G hμ hβ hm)
    (acordMaxDegSigma_le_four_mul G μ β m) (sep_acordMaxDegSigma horient μ hβ hm hml)
    (strongConvexOn_decoupledF_acordMaxDegSigma horient hf hμ hβ hm hA xPrev) hF0 hstar hiter hk

/-- Per-round ACORD accuracy with signless-Laplacian curvature `acordSigma G μ β m` when
positive. -/
theorem acord_round_accuracy_acordSigma [DecidableRel G.Adj]
    (horient : G.IsGraphOrientation src tgt) {T : ℕ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hf_nn : ∀ i y, 0 ≤ f i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (hσ : 0 < acordSigma G μ β m)
    (hF0 : decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev 0 ≤ F0)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar)
    (hiter : IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq)
    {k : ℕ} (hk : acordKtUnboundedSteps T μ β l (acordSigma G μ β m) F0 ≤ k) :
    ‖xSeq k - wStar.fst‖ ≤
        (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) * (1 / (2 * (T : ℝ) ^ 2)) ∧
      coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ xSeq k i) -
          coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (fun i ↦ wStar.fst i) ≤
        2 * β * (m ^ 2 / l) *
          (minRobdLambda μ / (2 * Real.sqrt (maxMuPlusRobdLambda μ))) ^ 2 *
          (1 / (4 * (T : ℝ) ^ 4)) :=
  acord_round_accuracy horient hT hμ hf_nn hβ hm hml hA hσ (acordSigma_le_four_mul G μ β m)
    (sep_acordSigma horient μ hβ hm hml)
    (strongConvexOn_decoupledF_acordSigma horient hf hβ.le hA xPrev) hF0 hstar hiter hk

end RoundDefs

end RoundAccuracy

/-! ### 2. Finite-Horizon and Asymptotic Competitive Ratio of ACORD -/

section CompetitiveRatio

/-- Finite-horizon ACORD competitive factor `(cr + 1 / (2 * T ^ 2)) / (1 - 1 / (2 * T ^ 2))`. -/
def acordCrFactor (cr : ℝ) (T : ℕ) : ℝ :=
  (cr + 1 / (2 * (T : ℝ) ^ 2)) / (1 - 1 / (2 * (T : ℝ) ^ 2))

/-- Definitional unfolding of `acordCrFactor`. -/
theorem acordCrFactor_def (cr : ℝ) (T : ℕ) :
    acordCrFactor cr T = (cr + 1 / (2 * (T : ℝ) ^ 2)) / (1 - 1 / (2 * (T : ℝ) ^ 2)) := by rfl

private lemma one_div_two_mul_sq_le_half {T : ℕ} (hT : 1 ≤ T) :
    1 / (2 * (T : ℝ) ^ 2) ≤ 1 / 2 := by
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

private lemma tendsto_one_div_two_mul_sq :
    Tendsto (fun T : ℕ ↦ 1 / (2 * (T : ℝ) ^ 2)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun T : ℕ ↦ 2 * (T : ℝ) ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num)
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  exact (tendsto_inv_atTop_zero.comp hpow).congr fun _ ↦ inv_eq_one_div _

/-- Uniform upper bound `acordCrFactor cr T ≤ 2 * cr + 1` for `1 ≤ T` and `0 ≤ cr`. -/
theorem acordCrFactor_le_two_mul_add_one {cr : ℝ} {T : ℕ} (hcr : 0 ≤ cr) (hT : 1 ≤ T) :
    acordCrFactor cr T ≤ 2 * cr + 1 := by
  rw [acordCrFactor_def]; have hu := one_div_two_mul_sq_le_half hT
  exact (div_le_iff₀ (by linarith)).2 (by nlinarith)

/-- Horizon convergence `acordCrFactor cr T → cr` as `T → ∞`. -/
theorem tendsto_acordCrFactor (cr : ℝ) : Tendsto (acordCrFactor cr) atTop (𝓝 cr) := by
  have hnum : Tendsto (fun T : ℕ ↦ cr + 1 / (2 * (T : ℝ) ^ 2)) atTop (𝓝 cr) := by
    simpa only [add_zero] using tendsto_const_nhds.add tendsto_one_div_two_mul_sq
  have hden : Tendsto (fun T : ℕ ↦ 1 - 1 / (2 * (T : ℝ) ^ 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_one_div_two_mul_sq
  have hdiv := hnum.div hden one_ne_zero; rw [div_one] at hdiv
  exact hdiv.congr fun T ↦ (acordCrFactor_def cr T).symm

/-- Upper bound `decoupledF ... 0 ≤ N * (Mf + Ms ^ 2 / 2)` under bounded origin costs and
previous actions. -/
theorem decoupledF_zero_le_of_bounded {N d r : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β Mf Ms : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hf0 : ∀ i, f i 0 ≤ Mf) (hxPrev : ∀ i, ‖xPrev i‖ ≤ Ms) :
    decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev 0 ≤
      (N : ℝ) * (Mf + Ms ^ 2 / 2) := by
  rw [decoupledF_zero]
  calc ∑ i : Fin N, (f i 0 + (robdLambda (μ i) / 2) * ‖xPrev i‖ ^ 2)
      ≤ ∑ _i : Fin N, (Mf + Ms ^ 2 / 2) := Finset.sum_le_sum fun i _ ↦ by
        have hlam1 := robdLambda_le_one (hμ i)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hxPrev i) 2
        have hlam_pos := (robdLambda_pos (hμ i)).le; nlinarith [hf0 i]
    _ = (N : ℝ) * (Mf + Ms ^ 2 / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

section HorizonBounds

variable {T N d : ℕ} [NeZero N] {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]
  {G : Fin T → SimpleGraph (Fin N)} {src tgt : ∀ t : Fin T, E t → Fin N}
  {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l : ℝ}
  {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
  {x0 : Fin N → EuclideanSpace ℝ (Fin d)} {K : Fin T → ℕ}
  {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}

private lemma totalCost_acord_of_delta (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    {δ : ℝ} {σ F0 : Fin T → ℝ}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < σ t) (hσ_m : ∀ t, σ t ≤ 4 * β * m)
    (hσ_sep : ∀ t, IsEmpty (E t) ∨ σ t < 4 * β * l)
    (hconv : ∀ t, StrongConvexOn Set.univ (σ t)
      (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)))
    (hF0 : ∀ t, decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t) 0 ≤ F0 t)
    (hK : ∀ t, 1 + Nat.ceil (Real.log (32 * β * l * F0 t * maxMuPlusRobdLambda μ /
        (δ ^ 2 * (σ t * minRobdLambda μ) ^ 2)) /
      Real.log (4 * β * l / (4 * β * l - σ t))) ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x)
    (xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 x ≤
      ((crStar (minMu μ) + δ) / (1 - δ)) * totalCost f A src tgt β x0 xStar +
        (1 + β * (m ^ 2 / l)) * (δ / 2) * (T : ℝ) := by
  have hl : 0 < l := hm.trans_le hml
  set S := Real.sqrt (maxMuPlusRobdLambda μ); set lamMin := minRobdLambda μ
  have hmax_pos := maxMuPlusRobdLambda_pos hμ
  have hS_pos : 0 < S := Real.sqrt_pos.2 hmax_pos
  have hlam_pos : 0 < lamMin := minRobdLambda_pos hμ
  set ε₂ := (lamMin / (2 * S)) * δ
  set ε₁ := 2 * β * (m ^ 2 / l) * (lamMin / (2 * S)) ^ 2 * δ ^ 2
  have hu_eq : 2 * ε₂ * S / lamMin = δ := by
    dsimp only [ε₂]; field_simp [hS_pos.ne', hlam_pos.ne']
  have hu_lt : 2 * ε₂ * S / lamMin < 1 := by rw [hu_eq]; linarith
  have hex_w : ∀ t : Fin T, ∃ wStar, IsMinOn (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t)
      (src t) (tgt t) (prevAction x x0 t)) Set.univ wStar :=
    fun t ↦ (existsUnique_isMinOn_decoupledF (hσ t) (hconv t)).exists
  let wStar : ∀ t : Fin T, WithLp 2 (AgentSpace N d × EdgeSpace (E t) d) :=
    fun t ↦ Classical.choose (hex_w t)
  have hwStar : ∀ t, IsMinOn (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t)) Set.univ (wStar t) := fun t ↦ Classical.choose_spec (hex_w t)
  let xTil : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun t i ↦ (wStar t).fst i
  have hmin : ∀ t, IsMinOn (coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t)) Set.univ (xTil t) :=
    fun t ↦ isMinOn_coupledF_of_isMinOn_decoupledF hβ.le (horient t).src_ne_tgt (hwStar t)
  have hacc : ∀ t, ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xTil t)‖ ≤ ε₂ ∧
      coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)
        (x t) - coupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
        (prevAction x x0 t) (xTil t) ≤ ε₁ := fun t ↦ by
    obtain ⟨xSeq, zSeq, hiter, hxt⟩ := (isAcordSeq_iff.1 hacord) t
    obtain ⟨hd, hg⟩ := acord_round_accuracy_of_delta (horient t) hμ (hf_nn t) hβ hm hml hδ (hA t)
      (hσ t) (hσ_m t) (hσ_sep t) (hconv t) (hF0 t) (hwStar t) hiter (hK t)
    have htoLp : WithLp.toLp 2 (x t) - WithLp.toLp 2 (xTil t) = xSeq (K t) - (wStar t).fst := by
      rw [hxt]
    exact ⟨htoLp ▸ hd, hxt ▸ hg⟩
  have happrox := totalCost_approx_coupledF_le_totalCost hμ hβ.le hu_lt hf hf_nn hmin
    (fun t ↦ (hacc t).2) (fun t ↦ (hacc t).1) xStar
  have herr_le : (((ε₂ * S / (2 * lamMin) + ε₁ / lamMin)) / (1 - 2 * ε₂ * S / lamMin)) * (T : ℝ) ≤
      (1 + β * (m ^ 2 / l)) * (δ / 2) * (T : ℝ) := by
    rw [hu_eq]
    have hS2 : S ^ 2 = maxMuPlusRobdLambda μ := Real.sq_sqrt hmax_pos.le
    have ht1 : ε₂ * S / (2 * lamMin) = δ / 4 := by
      dsimp only [ε₂]; field_simp [hS_pos.ne', hlam_pos.ne']; ring
    have ht2 : ε₁ / lamMin = (lamMin / maxMuPlusRobdLambda μ) * (β * (m ^ 2 / l) * (δ ^ 2 / 2)) :=
      by dsimp only [ε₁]; field_simp [hS_pos.ne', hlam_pos.ne', hmax_pos.ne']; rw [hS2]
    rw [ht1, ht2]
    have hrat_le := (div_le_one hmax_pos).2 (minRobdLambda_le_maxMuPlusRobdLambda hμ)
    have hnum_le : δ / 4 + (lamMin / maxMuPlusRobdLambda μ) * (β * (m ^ 2 / l) * (δ ^ 2 / 2)) ≤
        (1 + β * (m ^ 2 / l)) * (δ / 4) := by
      have h1 := mul_le_of_le_one_left (by positivity : 0 ≤ β * (m ^ 2 / l) * (δ ^ 2 / 2)) hrat_le
      have h2 := mul_le_mul_of_nonneg_left (by nlinarith : δ ^ 2 / 2 ≤ δ / 4)
        (by positivity : 0 ≤ β * (m ^ 2 / l))
      linarith
    have hdiv_le : (δ / 4 + (lamMin / maxMuPlusRobdLambda μ) * (β * (m ^ 2 / l) * (δ ^ 2 / 2))) /
        (1 - δ) ≤ (1 + β * (m ^ 2 / l)) * (δ / 2) := by
      have h1 := div_le_div_of_nonneg_right hnum_le (by linarith : 0 ≤ 1 - δ)
      have h2 := div_le_div_of_nonneg_left (by positivity : 0 ≤ (1 + β * (m ^ 2 / l)) * (δ / 4))
        (by norm_num : (0 : ℝ) < 1 / 2) (by linarith : 1 / 2 ≤ 1 - δ)
      have h3 : (1 + β * (m ^ 2 / l)) * (δ / 4) / (1 / 2) = (1 + β * (m ^ 2 / l)) * (δ / 2) := by
        ring
      linarith
    exact mul_le_mul_of_nonneg_right hdiv_le (Nat.cast_nonneg T)
  dsimp only [S, lamMin] at hu_eq herr_le; rw [hu_eq] at happrox herr_le; linarith

/-- Unbounded-cost ACORD finite-horizon cumulative cost bound against any comparator `xStar`. -/
theorem totalCost_acord_unbounded_le_totalCost
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t)) {σ F0 : Fin T → ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < σ t) (hσ_m : ∀ t, σ t ≤ 4 * β * m)
    (hσ_sep : ∀ t, IsEmpty (E t) ∨ σ t < 4 * β * l)
    (hconv : ∀ t, StrongConvexOn Set.univ (σ t)
      (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)))
    (hF0 : ∀ t, decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t) 0 ≤ F0 t)
    (hK : ∀ t, acordKtUnboundedSteps T μ β l (σ t) (F0 t) ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x)
    (xStar : Fin T → Fin N → EuclideanSpace ℝ (Fin d)) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * totalCost f A src tgt β x0 xStar +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) := by
  have hT_pos : (0 : ℝ) < (T : ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.2 hT)
  set δ : ℝ := 1 / (2 * (T : ℝ) ^ 2)
  have hK' : ∀ t, 1 + Nat.ceil (Real.log (32 * β * l * F0 t * maxMuPlusRobdLambda μ /
        (δ ^ 2 * (σ t * minRobdLambda μ) ^ 2)) /
      Real.log (4 * β * l / (4 * β * l - σ t))) ≤ K t := fun t ↦ by
    have hden : (σ t * minRobdLambda μ) ^ 2 ≠ 0 := by
      have := hσ t; have := minRobdLambda_pos hμ; positivity
    have harg : 32 * β * l * F0 t * maxMuPlusRobdLambda μ /
        (δ ^ 2 * (σ t * minRobdLambda μ) ^ 2) =
        (T : ℝ) ^ 4 * 128 * β * l * F0 t * maxMuPlusRobdLambda μ /
          (σ t * minRobdLambda μ) ^ 2 := by dsimp only [δ]; field_simp [hT_pos.ne', hden]; ring
    simpa only [harg, ← acordKtUnbounded_def, ← acordKtUnboundedSteps_def] using hK t
  have h := totalCost_acord_of_delta horient hμ hf hf_nn hβ hm hml (by positivity)
    (one_div_two_mul_sq_le_half hT) hA hσ hσ_m hσ_sep hconv hF0 hK' hacord xStar
  have herr_eq : (1 + β * (m ^ 2 / l)) * (δ / 2) * (T : ℝ) =
      (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) := by dsimp only [δ]; field_simp [hT_pos.ne']; ring
  simpa only [acordCrFactor_def, δ, herr_eq] using h

/-- Unbounded-cost ACORD finite-horizon competitive bound against `optTotalCost`. -/
theorem totalCost_acord_unbounded_le_optTotalCost
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t)) {σ F0 : Fin T → ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < σ t) (hσ_m : ∀ t, σ t ≤ 4 * β * m)
    (hσ_sep : ∀ t, IsEmpty (E t) ∨ σ t < 4 * β * l)
    (hconv : ∀ t, StrongConvexOn Set.univ (σ t)
      (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)))
    (hF0 : ∀ t, decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t) 0 ≤ F0 t)
    (hK : ∀ t, acordKtUnboundedSteps T μ β l (σ t) (F0 t) ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) := by
  have hu := one_div_two_mul_sq_le_half hT
  have hcr_nn : 0 ≤ acordCrFactor (crStar (minMu μ)) T := by
    rw [acordCrFactor_def]
    exact div_nonneg (add_nonneg (crStar_pos (minMu_pos hμ)).le (by positivity)) (by linarith)
  exact le_mul_optTotalCost_add_of_forall hcr_nn
    (totalCost_acord_unbounded_le_totalCost horient hT hμ hf hf_nn hβ hm hml hA hσ hσ_m hσ_sep
      hconv hF0 hK hacord)

/-- Unconditional unbounded-cost ACORD competitive bound with `acordMaxDegSigma (G t) μ β m`. -/
theorem totalCost_acord_unbounded_maxDeg_le_optTotalCost [∀ t, DecidableRel (G t).Adj]
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t)) {F0 : Fin T → ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hF0 : ∀ t, decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t) 0 ≤ F0 t)
    (hK : ∀ t, acordKtUnboundedSteps T μ β l (acordMaxDegSigma (G t) μ β m) (F0 t) ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) :=
  totalCost_acord_unbounded_le_optTotalCost horient hT hμ hf hf_nn hβ hm hml hA
    (fun t ↦ acordMaxDegSigma_pos (G t) hμ hβ hm)
    (fun t ↦ acordMaxDegSigma_le_four_mul (G t) μ β m)
    (fun t ↦ sep_acordMaxDegSigma (horient t) μ hβ hm hml)
    (fun t ↦ strongConvexOn_decoupledF_acordMaxDegSigma (horient t) (hf t) hμ hβ hm (hA t) _)
    hF0 hK hacord

/-- Unbounded-cost ACORD competitive bound with positive `acordSigma (G t) μ β m`. -/
theorem totalCost_acord_unbounded_acordSigma_le_optTotalCost [∀ t, DecidableRel (G t).Adj]
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t)) {F0 : Fin T → ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e)) (hσ : ∀ t, 0 < acordSigma (G t) μ β m)
    (hF0 : ∀ t, decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t) 0 ≤ F0 t)
    (hK : ∀ t, acordKtUnboundedSteps T μ β l (acordSigma (G t) μ β m) (F0 t) ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) :=
  totalCost_acord_unbounded_le_optTotalCost horient hT hμ hf hf_nn hβ hm hml hA hσ
    (fun t ↦ acordSigma_le_four_mul (G t) μ β m) (fun t ↦ sep_acordSigma (horient t) μ hβ hm hml)
    (fun t ↦ strongConvexOn_decoupledF_acordSigma (horient t) (hf t) hβ.le (hA t) _) hF0 hK hacord

/-- Decentralized Network Crawl consensus and competitive bound on connected graphs `G t` of
diameter at most `D t`. -/
theorem totalCost_acord_networkCrawl_le_optTotalCost [∀ t, DecidableRel (G t).Adj] {D : Fin T → ℕ}
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    (hdiam : ∀ t (i j : Fin N), (G t).Reachable i j ∧ (G t).dist i j ≤ D t) {σ : Fin T → ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < σ t) (hσ_m : ∀ t, σ t ≤ 4 * β * m)
    (hσ_sep : ∀ t, IsEmpty (E t) ∨ σ t < 4 * β * l)
    (hconv : ∀ t, StrongConvexOn Set.univ (σ t)
      (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)))
    (hK_crawl : ∃ i₀ : Fin N, ∀ t, K t = acordKtUnboundedSteps T μ β l (σ t)
      (∑ j : Fin N, networkCrawlVec (G t)
        (fun j ↦ f t j 0 + (robdLambda (μ j) / 2) * ‖prevAction x x0 t j‖ ^ 2) (D t) i₀ j))
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    (∀ (t : Fin T) (i : Fin N), K t = acordKtUnboundedSteps T μ β l (σ t)
      (∑ j : Fin N, networkCrawlVec (G t)
        (fun j ↦ f t j 0 + (robdLambda (μ j) / 2) * ‖prevAction x x0 t j‖ ^ 2) (D t) i j)) ∧
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) := by
  obtain ⟨i₀, hi₀⟩ := hK_crawl
  have hsum_eq : ∀ t (i : Fin N),
      (∑ j : Fin N, networkCrawlVec (G t)
        (fun j ↦ f t j 0 + (robdLambda (μ j) / 2) * ‖prevAction x x0 t j‖ ^ 2) (D t) i j) =
      decoupledF (f t) (fun j ↦ robdLambda (μ j)) β (A t) (src t) (tgt t) (prevAction x x0 t) 0 :=
    fun t i ↦ sum_networkCrawlVec_eq_decoupledF_zero (G t) (D t) (hdiam t) (f t) μ β (A t)
      (src t) (tgt t) (prevAction x x0 t) i
  refine ⟨fun t i ↦ by rw [hi₀ t, hsum_eq t i₀, hsum_eq t i], ?_⟩
  exact totalCost_acord_unbounded_le_optTotalCost horient hT hμ hf hf_nn hβ hm hml hA hσ hσ_m
    hσ_sep hconv (fun _ ↦ le_rfl) (fun t ↦ by rw [hi₀ t, hsum_eq t i₀]) hacord

/-- Bounded-cost/space ACORD finite-horizon competitive bound against `optTotalCost`. -/
theorem totalCost_acord_bounded_le_optTotalCost {Mf Ms : ℝ}
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t)) {σ : Fin T → ℝ}
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hf0 : ∀ t i, f t i 0 ≤ Mf)
    (hx0 : ∀ i, ‖x0 i‖ ≤ Ms) (hx : ∀ t i, ‖x t i‖ ≤ Ms)
    (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < σ t) (hσ_m : ∀ t, σ t ≤ 4 * β * m)
    (hσ_sep : ∀ t, IsEmpty (E t) ∨ σ t < 4 * β * l)
    (hconv : ∀ t, StrongConvexOn Set.univ (σ t)
      (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)))
    (hK : ∀ t, acordKtSteps N T μ β l (σ t) Mf Ms ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) := by
  have hprev_Ms : ∀ t i, ‖prevAction x x0 t i‖ ≤ Ms := fun t i ↦ by
    rw [prevAction_def]; by_cases ht0 : t.val = 0 <;> simp only [ht0, ↓reduceIte]
    · exact hx0 i
    · exact hx _ i
  have hsteps_eq : ∀ t, acordKtSteps N T μ β l (σ t) Mf Ms =
      acordKtUnboundedSteps T μ β l (σ t) ((N : ℝ) * (Mf + Ms ^ 2 / 2)) := fun t ↦ by
    rw [acordKtSteps_def, acordKtUnboundedSteps_def, acordKt_eq_acordKtUnbounded]
  exact totalCost_acord_unbounded_le_optTotalCost horient hT hμ hf hf_nn hβ hm hml hA hσ hσ_m
    hσ_sep hconv (fun t ↦ decoupledF_zero_le_of_bounded hμ (hf0 t) (hprev_Ms t))
    (fun t ↦ hsteps_eq t ▸ hK t) hacord

/-- Bounded-cost/space ACORD competitive bound with `acordMaxDegSigma (G t) μ β m`. -/
theorem totalCost_acord_bounded_maxDeg_le_optTotalCost [∀ t, DecidableRel (G t).Adj] {Mf Ms : ℝ}
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hf0 : ∀ t i, f t i 0 ≤ Mf)
    (hx0 : ∀ i, ‖x0 i‖ ≤ Ms) (hx : ∀ t i, ‖x t i‖ ≤ Ms)
    (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hK : ∀ t, acordKtSteps N T μ β l (acordMaxDegSigma (G t) μ β m) Mf Ms ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) :=
  totalCost_acord_bounded_le_optTotalCost horient hT hμ hf hf_nn hf0 hx0 hx hβ hm hml hA
    (fun t ↦ acordMaxDegSigma_pos (G t) hμ hβ hm)
    (fun t ↦ acordMaxDegSigma_le_four_mul (G t) μ β m)
    (fun t ↦ sep_acordMaxDegSigma (horient t) μ hβ hm hml)
    (fun t ↦ strongConvexOn_decoupledF_acordMaxDegSigma (horient t) (hf t) hμ hβ hm (hA t) _)
    hK hacord

/-- Bounded-cost/space ACORD competitive bound with positive `acordSigma (G t) μ β m`. -/
theorem totalCost_acord_bounded_acordSigma_le_optTotalCost [∀ t, DecidableRel (G t).Adj]
    {Mf Ms : ℝ} (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    (hT : 1 ≤ T) (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hf0 : ∀ t i, f t i 0 ≤ Mf)
    (hx0 : ∀ i, ‖x0 i‖ ≤ Ms) (hx : ∀ t i, ‖x t i‖ ≤ Ms)
    (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < acordSigma (G t) μ β m)
    (hK : ∀ t, acordKtSteps N T μ β l (acordSigma (G t) μ β m) Mf Ms ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      acordCrFactor (crStar (minMu μ)) T * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) :=
  totalCost_acord_bounded_le_optTotalCost horient hT hμ hf hf_nn hf0 hx0 hx hβ hm hml hA hσ
    (fun t ↦ acordSigma_le_four_mul (G t) μ β m) (fun t ↦ sep_acordSigma (horient t) μ hβ hm hml)
    (fun t ↦ strongConvexOn_decoupledF_acordSigma (horient t) (hf t) hβ.le (hA t) _) hK hacord

end HorizonBounds

private lemma hasAsymptoticCR_of_acord_bound {N d : ℕ} [NeZero N] {ι : ℕ → Type*}
    {r : ∀ T, ι T → Fin T → ℕ} {E : ∀ T, ι T → Fin T → Type*} [∀ T inst t, Fintype (E T inst t)]
    {f : ∀ T, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {A : ∀ T (inst : ι T) (t : Fin T), E T inst t → Matrix (Fin (r T inst t)) (Fin d) ℝ}
    {src tgt : ∀ T (inst : ι T) (t : Fin T), E T inst t → Fin N}
    {x0 : ∀ T, ι T → Fin N → EuclideanSpace ℝ (Fin d)}
    {x : ∀ T, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)} {μ : Fin N → ℝ} {β m l Mf Ms : ℝ}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β)
    (hf_nn : ∀ T, 1 ≤ T → ∀ inst t i y, 0 ≤ f T inst t i y)
    (hf0 : ∀ T, 1 ≤ T → ∀ inst t i, f T inst t i 0 ≤ Mf)
    (hx0 : ∀ T, 1 ≤ T → ∀ inst i, ‖x0 T inst i‖ ≤ Ms)
    (hbound : ∀ T, 1 ≤ T → ∀ inst,
      totalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst) (x T inst) ≤
        acordCrFactor (crStar (minMu μ)) T *
          optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst) +
        (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ))) :
    HasAsymptoticCR
      (fun T inst ↦ totalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β
        (x0 T inst) (x T inst))
      (fun T inst ↦ optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst))
      (crStar (minMu μ)) := by
  let C0 := (N : ℝ) * Mf + (N : ℝ) * (Ms ^ 2 / 2)
  let err : ℕ → ℝ := fun T ↦ if T = 0 then 0
    else (acordCrFactor (crStar (minMu μ)) T - crStar (minMu μ)) * ((T : ℝ) * C0) +
      (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ))
  rw [hasAsymptoticCR_iff]; refine ⟨err, ?_, fun T hT inst ↦ ?_⟩
  · have hinvT : Tendsto (fun T : ℕ ↦ ((T : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hdiff_mul : Tendsto (fun T : ℕ ↦
        (acordCrFactor (crStar (minMu μ)) T - crStar (minMu μ)) * ((T : ℝ) * C0))
        atTop (𝓝 0) := by
      have hnum : Tendsto (fun T : ℕ ↦ ((crStar (minMu μ) + 1) * C0 / 2) * ((T : ℝ))⁻¹)
          atTop (𝓝 0) := by simpa only [mul_zero] using hinvT.const_mul _
      have hden : Tendsto (fun T : ℕ ↦ 1 - 1 / (2 * (T : ℝ) ^ 2)) atTop (𝓝 1) := by
        simpa only [sub_zero] using tendsto_const_nhds.sub tendsto_one_div_two_mul_sq
      have hdiv := hnum.div hden one_ne_zero; rw [zero_div] at hdiv
      refine hdiv.congr' ?_; filter_upwards [eventually_ge_atTop 1] with T hT
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_iff_ne_zero.1 hT)
      have hd1 : 1 - 1 / (2 * (T : ℝ) ^ 2) ≠ 0 := by linarith [one_div_two_mul_sq_le_half hT]
      change (((crStar (minMu μ) + 1) * C0 / 2) * ((T : ℝ))⁻¹) / (1 - 1 / (2 * (T : ℝ) ^ 2)) =
        (acordCrFactor (crStar (minMu μ)) T - crStar (minMu μ)) * ((T : ℝ) * C0)
      rw [acordCrFactor_def, div_eq_iff hd1]
      have hmul : ∀ a b : ℝ, (a / (1 - 1 / (2 * (T : ℝ) ^ 2)) - b) * ((T : ℝ) * C0) *
          (1 - 1 / (2 * (T : ℝ) ^ 2)) =
          (a - b * (1 - 1 / (2 * (T : ℝ) ^ 2))) * ((T : ℝ) * C0) := fun a b ↦ by
        rw [mul_right_comm, sub_mul, div_mul_cancel₀ _ hd1]
      rw [hmul]; field_simp [hT_ne]; ring
    have hadd_term : Tendsto (fun T : ℕ ↦ (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ))) atTop (𝓝 0) := by
      have h := hinvT.const_mul ((1 + β * (m ^ 2 / l)) / 4); rw [mul_zero] at h
      exact h.congr fun _ ↦ by ring
    have hsum : Tendsto (fun T : ℕ ↦ (acordCrFactor (crStar (minMu μ)) T - crStar (minMu μ)) *
        ((T : ℝ) * C0) + (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ))) atTop (𝓝 0) := by
      simpa only [add_zero] using hdiff_mul.add hadd_term
    refine hsum.congr' ?_; filter_upwards [eventually_ge_atTop 1] with T hT
    simp only [err, Nat.pos_iff_ne_zero.1 hT, ↓reduceIte]
  · have hne : T ≠ 0 := Nat.pos_iff_ne_zero.1 hT; have : NeZero T := ⟨hne⟩
    have hT1 : (1 : ℝ) ≤ (T : ℝ) := Nat.one_le_cast.2 hT
    have hopt_le : optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst) ≤
        (T : ℝ) * C0 := by
      refine (optTotalCost_le_totalCost (bddBelow_range_totalCost (hf_nn T hT inst) (A T inst)
        (src T inst) (tgt T inst) hβ.le (x0 T inst)) (fun _ _ ↦ 0)).trans ?_
      rw [totalCost_def, Finset.sum_add_distrib]
      have hhit : ∑ t : Fin T, roundHittingPlusDissim (f T inst t) (A T inst t) (src T inst t)
          (tgt T inst t) β (fun _ ↦ 0) ≤ (T : ℝ) * ((N : ℝ) * Mf) := by
        refine (Finset.sum_le_sum (g := fun _ : Fin T ↦ (N : ℝ) * Mf) fun t _ ↦ ?_).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        rw [roundHittingPlusDissim_def, roundDissimCost_const, add_zero]
        exact (Finset.sum_le_sum (g := fun _ : Fin N ↦ Mf) fun i _ ↦ hf0 T hT inst t i).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
      have hsw : ∑ t : Fin T, roundSwitchingCost
          (prevAction (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (x0 T inst) t) (fun _ ↦ 0) ≤
          (N : ℝ) * (Ms ^ 2 / 2) := by
        have hsp : ∀ t : Fin T, roundSwitchingCost
            (prevAction (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (x0 T inst) t) (fun _ ↦ 0) =
            if t = 0 then roundSwitchingCost (x0 T inst) (fun _ ↦ 0) else 0 := fun t ↦ by
          by_cases ht0 : t = 0
          · subst ht0; simp only [prevAction_zero, ↓reduceIte]
          · simp only [prevAction_def, show t.val ≠ 0 from fun hv ↦ ht0 (Fin.ext hv),
              ↓reduceIte, ht0, roundSwitchingCost_self]
        simp_rw [hsp]; simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          roundSwitchingCost_def]
        refine (Finset.sum_le_sum (g := fun _ : Fin N ↦ Ms ^ 2 / 2) fun i _ ↦ ?_).trans_eq
          (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])
        rw [zero_sub, norm_neg]; linarith [pow_le_pow_left₀ (norm_nonneg _) (hx0 T hT inst i) 2]
      dsimp only [C0]; nlinarith [(by positivity : 0 ≤ (N : ℝ) * (Ms ^ 2 / 2))]
    have hu := one_div_two_mul_sq_le_half hT
    have hdiff_nn : 0 ≤ acordCrFactor (crStar (minMu μ)) T - crStar (minMu μ) := by
      rw [acordCrFactor_def, sub_nonneg, le_div_iff₀ (by linarith)]
      nlinarith [(crStar_pos (minMu_pos hμ)).le, (by positivity : 0 ≤ 1 / (2 * (T : ℝ) ^ 2))]
    have herr_eq : err T =
        (acordCrFactor (crStar (minMu μ)) T - crStar (minMu μ)) * ((T : ℝ) * C0) +
          (1 + β * (m ^ 2 / l)) / (4 * (T : ℝ)) := by simp only [err, hne, ↓reduceIte]
    linarith [hbound T hT inst, mul_le_mul_of_nonneg_left hopt_le hdiff_nn]

section AsymptoticBounds

variable {N d : ℕ} [NeZero N] {ι : ℕ → Type*}
  {r : ∀ T, ι T → Fin T → ℕ} {E : ∀ T, ι T → Fin T → Type*} [∀ T inst t, Fintype (E T inst t)]
  {G : ∀ T, ι T → Fin T → SimpleGraph (Fin N)} [∀ T inst t, DecidableRel (G T inst t).Adj]
  {src tgt : ∀ T (inst : ι T) (t : Fin T), E T inst t → Fin N}
  {f : ∀ T, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
  {A : ∀ T (inst : ι T) (t : Fin T), E T inst t → Matrix (Fin (r T inst t)) (Fin d) ℝ}
  {x0 : ∀ T, ι T → Fin N → EuclideanSpace ℝ (Fin d)} {K : ∀ T, ι T → Fin T → ℕ}
  {x : ∀ T, ι T → Fin T → Fin N → EuclideanSpace ℝ (Fin d)} {μ : Fin N → ℝ} {β m l Mf Ms : ℝ}

/-- Instance-independent asymptotic competitive ratio `crStar (minMu μ)` for bounded-cost/space
ACORD trajectories using `acordKtSteps`. -/
theorem hasAsymptoticCR_acord_bounded
    (horient : ∀ T, 1 ≤ T → ∀ inst t,
      (G T inst t).IsGraphOrientation (src T inst t) (tgt T inst t))
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hf : ∀ T, 1 ≤ T → ∀ inst t i, StrongConvexOn Set.univ (μ i) (f T inst t i))
    (hf_nn : ∀ T, 1 ≤ T → ∀ inst t i y, 0 ≤ f T inst t i y)
    (hf0 : ∀ T, 1 ≤ T → ∀ inst t i, f T inst t i 0 ≤ Mf)
    (hx0 : ∀ T, 1 ≤ T → ∀ inst i, ‖x0 T inst i‖ ≤ Ms)
    (hx : ∀ T, 1 ≤ T → ∀ inst t i, ‖x T inst t i‖ ≤ Ms)
    (hA : ∀ T, 1 ≤ T → ∀ inst t e, IsDissimilarityMatrix m l (A T inst t e))
    (hK : ∀ T, 1 ≤ T → ∀ inst t,
      acordKtSteps N T μ β l (acordMaxDegSigma (G T inst t) μ β m) Mf Ms ≤ K T inst t)
    (hacord : ∀ T, 1 ≤ T → ∀ inst, IsAcordSeq (f T inst) μ β (A T inst) (src T inst) (tgt T inst)
      (x0 T inst) (K T inst) (x T inst)) :
    HasAsymptoticCR
      (fun T inst ↦ totalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β
        (x0 T inst) (x T inst))
      (fun T inst ↦ optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst))
      (crStar (minMu μ)) :=
  hasAsymptoticCR_of_acord_bound hμ hβ hf_nn hf0 hx0 fun T hT inst ↦
    totalCost_acord_bounded_maxDeg_le_optTotalCost (horient T hT inst) hT hμ (hf T hT inst)
      (hf_nn T hT inst) (hf0 T hT inst) (hx0 T hT inst) (hx T hT inst) hβ hm hml
      (hA T hT inst) (hK T hT inst) (hacord T hT inst)

/-- Instance-independent asymptotic competitive ratio `crStar (minMu μ)` for unbounded-space
ACORD trajectories using `acordKtUnboundedSteps`. -/
theorem hasAsymptoticCR_acord_unbounded {F0 : ∀ T, ι T → Fin T → ℝ}
    (horient : ∀ T, 1 ≤ T → ∀ inst t,
      (G T inst t).IsGraphOrientation (src T inst t) (tgt T inst t))
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hf : ∀ T, 1 ≤ T → ∀ inst t i, StrongConvexOn Set.univ (μ i) (f T inst t i))
    (hf_nn : ∀ T, 1 ≤ T → ∀ inst t i y, 0 ≤ f T inst t i y)
    (hf0 : ∀ T, 1 ≤ T → ∀ inst t i, f T inst t i 0 ≤ Mf)
    (hx0 : ∀ T, 1 ≤ T → ∀ inst i, ‖x0 T inst i‖ ≤ Ms)
    (hA : ∀ T, 1 ≤ T → ∀ inst t e, IsDissimilarityMatrix m l (A T inst t e))
    (hF0 : ∀ T, 1 ≤ T → ∀ inst t,
      decoupledF (f T inst t) (fun i ↦ robdLambda (μ i)) β (A T inst t) (src T inst t)
        (tgt T inst t) (prevAction (x T inst) (x0 T inst) t) 0 ≤ F0 T inst t)
    (hK : ∀ T, 1 ≤ T → ∀ inst t,
      acordKtUnboundedSteps T μ β l (acordMaxDegSigma (G T inst t) μ β m) (F0 T inst t) ≤
        K T inst t)
    (hacord : ∀ T, 1 ≤ T → ∀ inst, IsAcordSeq (f T inst) μ β (A T inst) (src T inst) (tgt T inst)
      (x0 T inst) (K T inst) (x T inst)) :
    HasAsymptoticCR
      (fun T inst ↦ totalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β
        (x0 T inst) (x T inst))
      (fun T inst ↦ optTotalCost (f T inst) (A T inst) (src T inst) (tgt T inst) β (x0 T inst))
      (crStar (minMu μ)) :=
  hasAsymptoticCR_of_acord_bound hμ hβ hf_nn hf0 hx0 fun T hT inst ↦
    totalCost_acord_unbounded_maxDeg_le_optTotalCost (horient T hT inst) hT hμ (hf T hT inst)
      (hf_nn T hT inst) hβ hm hml (hA T hT inst) (hF0 T hT inst) (hK T hT inst) (hacord T hT inst)

end AsymptoticBounds

/-- Concrete witness (`N = 1, T = 2, μ = ![4], β = 1, l = 2, σ = 1, Mf = 1, Ms = 0`) showing
omitting `maxMuPlusRobdLambda μ` or replacing `128` by `32` underestimates `acordKt`. -/
theorem acordKtUnbounded_paper_typo_counterexample :
    let μ : Fin 1 → ℝ := ![4]; let T : ℕ := 2; let β : ℝ := 1; let l : ℝ := 2
    let σ : ℝ := 1; let Mf : ℝ := 1; let Ms : ℝ := 0
    let F0 : ℝ := ((1 : ℕ) : ℝ) * (Mf + Ms ^ 2 / 2)
    Real.log ((T : ℝ) ^ 4 * 128 * β * l * F0 / (σ * minRobdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - σ)) < acordKt 1 T μ β l σ Mf Ms ∧
    Real.log ((T : ℝ) ^ 4 * 32 * β * l * F0 * maxMuPlusRobdLambda μ /
        (σ * minRobdLambda μ) ^ 2) /
        Real.log (4 * β * l / (4 * β * l - σ)) < acordKt 1 T μ β l σ Mf Ms ∧
    acordKtUnbounded T μ β l σ F0 = acordKt 1 T μ β l σ Mf Ms := by
  intro μ T β l σ Mf Ms F0
  have hμ : ∀ i : Fin 1, 0 < μ i := fun i ↦ by fin_cases i; norm_num [μ]
  have hlam : 0 < minRobdLambda μ := minRobdLambda_pos hμ
  have hmax_gt : 1 < maxMuPlusRobdLambda μ := by
    have := le_maxMuPlusRobdLambda μ 0; have := robdLambda_pos (hμ 0)
    have : μ 0 = 4 := rfl; linarith
  have hmax_pos : 0 < maxMuPlusRobdLambda μ := zero_lt_one.trans hmax_gt
  have hlog_den : 0 < Real.log (4 * β * l / (4 * β * l - σ)) :=
    Real.log_pos (by norm_num [β, l, σ])
  set base : ℝ := (T : ℝ) ^ 4 * 128 * β * l * F0 / (σ * minRobdLambda μ) ^ 2
  have hbase_pos : 0 < base := by dsimp only [base, T, β, l, σ, F0, Mf, Ms]; positivity
  have hkt_eq : acordKt 1 T μ β l σ Mf Ms =
      Real.log (base * maxMuPlusRobdLambda μ) / Real.log (4 * β * l / (4 * β * l - σ)) := by
    rw [acordKt_def]
    exact congrArg (· / _) (congrArg Real.log (by dsimp only [base, F0]; norm_num; ring))
  refine ⟨?_, ?_, (acordKt_eq_acordKtUnbounded 1 T μ β l σ Mf Ms).symm⟩
  · rw [hkt_eq]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log hbase_pos (lt_mul_of_one_lt_right hbase_pos hmax_gt)) hlog_den
  · have h32 : (T : ℝ) ^ 4 * 32 * β * l * F0 * maxMuPlusRobdLambda μ /
        (σ * minRobdLambda μ) ^ 2 = (base * maxMuPlusRobdLambda μ) / 4 := by
      dsimp only [base]; ring
    rw [hkt_eq, h32]
    exact div_lt_div_of_pos_right
      (Real.log_lt_log (by positivity) (by linarith [mul_pos hbase_pos hmax_pos])) hlog_den

end CompetitiveRatio

/-! ### 3. Exponential Error Decay and `K_t → ∞` Trajectory Optimality -/

section ExponentialDecayAndOptimality

section EpsScaling

variable {N : ℕ} [NeZero N]

/-- Perturbation tolerance `min (1 / 2) (ε / (2 * (crStar (minMu μ) + 1)))`. -/
def acordCrEpsDelta (μ : Fin N → ℝ) (ε : ℝ) : ℝ :=
  min (1 / 2) (ε / (2 * (crStar (minMu μ) + 1)))

/-- Definitional unfolding of `acordCrEpsDelta`. -/
theorem acordCrEpsDelta_def (μ : Fin N → ℝ) (ε : ℝ) :
    acordCrEpsDelta μ ε = min (1 / 2) (ε / (2 * (crStar (minMu μ) + 1))) := by rfl

/-- Real-valued ACORD inner-loop iteration formula for `ε`-accurate competitive factor. -/
def acordCrEpsKt (μ : Fin N → ℝ) (β l σ F0 ε : ℝ) : ℝ :=
  Real.log (32 * β * l * F0 * maxMuPlusRobdLambda μ /
      ((acordCrEpsDelta μ ε) ^ 2 * (σ * minRobdLambda μ) ^ 2)) /
    Real.log (4 * β * l / (4 * β * l - σ))

/-- Definitional unfolding of `acordCrEpsKt`. -/
theorem acordCrEpsKt_def (μ : Fin N → ℝ) (β l σ F0 ε : ℝ) :
    acordCrEpsKt μ β l σ F0 ε =
      Real.log (32 * β * l * F0 * maxMuPlusRobdLambda μ /
          ((acordCrEpsDelta μ ε) ^ 2 * (σ * minRobdLambda μ) ^ 2)) /
        Real.log (4 * β * l / (4 * β * l - σ)) := by rfl

/-- Integer ACORD inner-loop step count `1 + ⌈acordCrEpsKt μ β l σ F0 ε⌉₊`. -/
def acordCrEpsSteps (μ : Fin N → ℝ) (β l σ F0 ε : ℝ) : ℕ :=
  1 + Nat.ceil (acordCrEpsKt μ β l σ F0 ε)

/-- Definitional unfolding of `acordCrEpsSteps`. -/
theorem acordCrEpsSteps_def (μ : Fin N → ℝ) (β l σ F0 ε : ℝ) :
    acordCrEpsSteps μ β l σ F0 ε = 1 + Nat.ceil (acordCrEpsKt μ β l σ F0 ε) := by rfl

/-- Logarithmic iteration scaling `acordCrEpsKt μ β l σ F0 ε = O(log (1 / ε))` on `(0, 1 / 2)`. -/
theorem acordCrEpsKt_bigO_log_inv_eps {μ : Fin N → ℝ} {β l σ F0 : ℝ}
    (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hl : 0 < l) (hσ : 0 < σ) (hσ_lt : σ < 4 * β * l)
    (hF0 : 0 ≤ F0) :
    ∃ C₀ C₁ : ℝ, 0 < C₁ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) (1 / 2), acordCrEpsKt μ β l σ F0 ε ≤ C₀ + C₁ * Real.log (1 / ε) := by
  have hsub : 0 < 4 * β * l - σ := sub_pos.2 hσ_lt
  set r : ℝ := 4 * β * l / (4 * β * l - σ)
  have hlog_pos : 0 < Real.log r := Real.log_pos ((one_lt_div hsub).2 (by linarith))
  rcases hF0.eq_or_lt with rfl | hF0_pos
  · refine ⟨0, 2 / Real.log r, by positivity, fun ε hε ↦ ?_⟩
    rw [acordCrEpsKt_def, mul_zero, zero_mul, zero_div, Real.log_zero, zero_div, zero_add]
    exact mul_nonneg (by positivity)
      (Real.log_pos ((one_lt_div hε.1).2 (hε.2.trans (by norm_num)))).le
  · have hcr_pos := crStar_pos (minMu_pos hμ)
    have hlam_pos := minRobdLambda_pos hμ; have hmax_pos := maxMuPlusRobdLambda_pos hμ
    set A : ℝ := 32 * β * l * F0 * maxMuPlusRobdLambda μ *
      (2 * (crStar (minMu μ) + 1)) ^ 2 / (σ * minRobdLambda μ) ^ 2
    have hA_pos : 0 < A := by positivity
    refine ⟨Real.log A / Real.log r, 2 / Real.log r, by positivity, fun ε hε ↦ ?_⟩
    have hδ_eq : acordCrEpsDelta μ ε = ε / (2 * (crStar (minMu μ) + 1)) := by
      rw [acordCrEpsDelta_def, min_eq_right_iff]
      exact (div_le_iff₀ (by positivity)).2 (by linarith [hε.2])
    have harg_eq : 32 * β * l * F0 * maxMuPlusRobdLambda μ /
        ((acordCrEpsDelta μ ε) ^ 2 * (σ * minRobdLambda μ) ^ 2) = A * (1 / ε) ^ 2 := by
      rw [hδ_eq]; dsimp only [A]
      have hc_ne : 2 * (crStar (minMu μ) + 1) ≠ 0 := by positivity
      field_simp [hε.1.ne', hc_ne, hσ.ne', hlam_pos.ne']
    rw [acordCrEpsKt_def, harg_eq, Real.log_mul hA_pos.ne' (pow_ne_zero 2 (div_ne_zero one_ne_zero
      hε.1.ne')), Real.log_pow, Nat.cast_ofNat]
    dsimp only [r]; nlinarith [show (Real.log A + 2 * Real.log (1 / ε)) /
      Real.log (4 * β * l / (4 * β * l - σ)) = Real.log A / Real.log (4 * β * l / (4 * β * l - σ))
        + 2 / Real.log (4 * β * l / (4 * β * l - σ)) * Real.log (1 / ε) by ring]

end EpsScaling

/-- Running `K t ≥ acordCrEpsSteps μ β l (σ t) (F0 t) ε` inner iterations per round guarantees
multiplicative competitive factor at most `crStar (minMu μ) + ε` for every `0 < ε`. -/
theorem acord_cr_within_eps_of_steps {T N d : ℕ} [NeZero N] {r : Fin T → ℕ}
    {E : Fin T → Type*} [∀ t, Fintype (E t)] {G : Fin T → SimpleGraph (Fin N)}
    {src tgt : ∀ t : Fin T, E t → Fin N} (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l ε : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
    {x0 : Fin N → EuclideanSpace ℝ (Fin d)} {σ F0 : Fin T → ℝ} {K : Fin T → ℕ}
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hε : 0 < ε)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hσ : ∀ t, 0 < σ t) (hσ_m : ∀ t, σ t ≤ 4 * β * m)
    (hσ_sep : ∀ t, IsEmpty (E t) ∨ σ t < 4 * β * l)
    (hconv : ∀ t, StrongConvexOn Set.univ (σ t)
      (decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t) (prevAction x x0 t)))
    (hF0 : ∀ t, decoupledF (f t) (fun i ↦ robdLambda (μ i)) β (A t) (src t) (tgt t)
      (prevAction x x0 t) 0 ≤ F0 t)
    (hK : ∀ t, acordCrEpsSteps μ β l (σ t) (F0 t) ε ≤ K t)
    (hacord : IsAcordSeq f μ β A src tgt x0 K x) :
    totalCost f A src tgt β x0 x ≤
      (crStar (minMu μ) + ε) * optTotalCost f A src tgt β x0 +
        (1 + β * (m ^ 2 / l)) * (acordCrEpsDelta μ ε / 2) * (T : ℝ) := by
  have hcr_pos : 0 < crStar (minMu μ) := crStar_pos (minMu_pos hμ)
  set δ : ℝ := acordCrEpsDelta μ ε
  have hδ_pos : 0 < δ := by
    dsimp only [δ]; rw [acordCrEpsDelta_def]; exact lt_min (by norm_num) (by positivity)
  have hδ_half : δ ≤ 1 / 2 := by dsimp only [δ]; rw [acordCrEpsDelta_def]; exact min_le_left _ _
  have hcr_le : (crStar (minMu μ) + δ) / (1 - δ) ≤ crStar (minMu μ) + ε := by
    have hδ_eps : δ ≤ ε / (2 * (crStar (minMu μ) + 1)) := by
      dsimp only [δ]; rw [acordCrEpsDelta_def]; exact min_le_right _ _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [(le_div_iff₀ (by positivity : 0 < 2 * (crStar (minMu μ) + 1))).1 hδ_eps]
  have hK' : ∀ t, 1 + Nat.ceil (Real.log (32 * β * l * F0 t * maxMuPlusRobdLambda μ /
        (δ ^ 2 * (σ t * minRobdLambda μ) ^ 2)) /
      Real.log (4 * β * l / (4 * β * l - σ t))) ≤ K t := fun t ↦ by
    simpa only [δ, ← acordCrEpsKt_def, ← acordCrEpsSteps_def] using hK t
  refine le_mul_optTotalCost_add_of_forall (by positivity) fun xStar ↦ ?_
  linarith [totalCost_acord_of_delta horient hμ hf hf_nn hβ hm hml hδ_pos hδ_half hA hσ hσ_m
    hσ_sep hconv hF0 hK' hacord xStar,
    mul_le_mul_of_nonneg_right hcr_le (totalCost_nonneg hf_nn A src tgt hβ.le x0 xStar)]

/-- Nonexpansiveness of the exact `coupledF` minimization step in `robdPotential μ lam`. -/
theorem robdPotential_coupledF_min_le {N d r : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {p₁ p₂ x₁ x₂ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 ≤ μ i) (hlam : ∀ i, 0 ≤ lam i)
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (h₁ : IsMinOn (coupledF f lam β A src tgt p₁) Set.univ x₁)
    (h₂ : IsMinOn (coupledF f lam β A src tgt p₂) Set.univ x₂) :
    robdPotential μ lam x₁ x₂ ≤ robdPotential μ lam p₁ p₂ := by
  have hg₁ := coupledF_ge_add_robdPotential_of_isMinOn hf hβ h₁ x₂
  have hg₂ := coupledF_ge_add_robdPotential_of_isMinOn hf hβ h₂ x₁
  rw [robdPotential_comm μ lam x₂ x₁] at hg₂
  rw [coupledF_eq_roundHittingPlusDissim_add, coupledF_eq_roundHittingPlusDissim_add] at hg₁ hg₂
  have hsum_sw : 2 * robdPotential μ lam x₁ x₂ ≤
      ∑ i : Fin N, ((lam i / 2) * ‖x₂ i - p₁ i‖ ^ 2 - (lam i / 2) * ‖x₁ i - p₁ i‖ ^ 2 +
        (lam i / 2) * ‖x₁ i - p₂ i‖ ^ 2 - (lam i / 2) * ‖x₂ i - p₂ i‖ ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib]; linarith
  have hpt : ∀ i : Fin N,
      (lam i / 2) * ‖x₂ i - p₁ i‖ ^ 2 - (lam i / 2) * ‖x₁ i - p₁ i‖ ^ 2 +
          (lam i / 2) * ‖x₁ i - p₂ i‖ ^ 2 - (lam i / 2) * ‖x₂ i - p₂ i‖ ^ 2 ≤
        ((μ i + lam i) / 2) * ‖x₂ i - x₁ i‖ ^ 2 +
          ((μ i + lam i) / 2) * ‖p₂ i - p₁ i‖ ^ 2 := fun i ↦ by
    let a := x₁ i - p₁ i; let u := x₁ i - x₂ i; let v := p₁ i - p₂ i
    have hquad : ‖x₂ i - p₁ i‖ ^ 2 - ‖x₁ i - p₁ i‖ ^ 2 +
        ‖x₁ i - p₂ i‖ ^ 2 - ‖x₂ i - p₂ i‖ ^ 2 = 2 * ⟪v, u⟫_ℝ := by
      have h1 : x₂ i - p₁ i = a - u := by dsimp only [a, u]; abel
      have h2 : x₁ i - p₂ i = a + v := by dsimp only [a, v]; abel
      have h3 : x₂ i - p₂ i = (a + v) - u := by dsimp only [a, u, v]; abel
      change ‖x₂ i - p₁ i‖ ^ 2 - ‖a‖ ^ 2 + ‖x₁ i - p₂ i‖ ^ 2 - ‖x₂ i - p₂ i‖ ^ 2 = 2 * ⟪v, u⟫_ℝ
      rw [h1, h2, h3, norm_sub_sq_real a u, norm_sub_sq_real (a + v) u, inner_add_left]; ring
    have hl_le : lam i * (‖v‖ * ‖u‖) ≤ (μ i + lam i) * (‖v‖ * ‖u‖) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hμ i)) (by positivity)
    have hyoung : (μ i + lam i) * (‖v‖ * ‖u‖) ≤
        ((μ i + lam i) / 2) * ‖u‖ ^ 2 + ((μ i + lam i) / 2) * ‖v‖ ^ 2 := by
      have hnn : 0 ≤ ((μ i + lam i) / 2) * (‖v‖ - ‖u‖) ^ 2 :=
        mul_nonneg (div_nonneg (add_nonneg (hμ i) (hlam i)) (by norm_num)) (sq_nonneg _)
      linarith [show ((μ i + lam i) / 2) * ‖u‖ ^ 2 + ((μ i + lam i) / 2) * ‖v‖ ^ 2 -
        (μ i + lam i) * (‖v‖ * ‖u‖) = ((μ i + lam i) / 2) * (‖v‖ - ‖u‖) ^ 2 by ring]
    have hlhs : (lam i / 2) * ‖x₂ i - p₁ i‖ ^ 2 - (lam i / 2) * ‖x₁ i - p₁ i‖ ^ 2 +
        (lam i / 2) * ‖x₁ i - p₂ i‖ ^ 2 - (lam i / 2) * ‖x₂ i - p₂ i‖ ^ 2 =
        lam i * ⟪v, u⟫_ℝ := by linear_combination (lam i / 2) * hquad
    rw [hlhs, ← norm_sub_rev (x₁ i) (x₂ i), ← norm_sub_rev (p₁ i) (p₂ i)]
    linarith [mul_le_mul_of_nonneg_left (real_inner_le_norm v u) (hlam i)]
  have hsum_pt := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hpt i
  rw [Finset.sum_add_distrib, ← robdPotential_def, ← robdPotential_def] at hsum_pt; linarith

/-- Global Lipschitz stability of the `coupledF` minimizer with respect to `p` in `AgentSpace`. -/
theorem norm_coupledF_min_sub_le {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {p₁ p₂ x₁ x₂ : Fin N → EuclideanSpace ℝ (Fin d)}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (h₁ : IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt p₁) Set.univ x₁)
    (h₂ : IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt p₂) Set.univ x₂) :
    ‖WithLp.toLp 2 x₁ - WithLp.toLp 2 x₂‖ ≤
      Real.sqrt (maxMuPlusRobdLambda μ / minMuPlusRobdLambda μ) *
        ‖WithLp.toLp 2 p₁ - WithLp.toLp 2 p₂‖ := by
  have hmin_pos : 0 < minMuPlusRobdLambda μ := minMuPlusRobdLambda_pos hμ
  have hmax_pos : 0 < maxMuPlusRobdLambda μ := maxMuPlusRobdLambda_pos hμ
  have hpot := robdPotential_coupledF_min_le (fun i ↦ (hμ i).le)
    (fun i ↦ (robdLambda_pos (hμ i)).le) hf hβ h₁ h₂
  have hlow : (minMuPlusRobdLambda μ / 2) * ‖WithLp.toLp 2 x₁ - WithLp.toLp 2 x₂‖ ^ 2 ≤
      robdPotential μ (fun i ↦ robdLambda (μ i)) x₁ x₂ := by
    rw [robdPotential_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
      norm_sub_rev (x₁ i) (x₂ i)] using mul_le_mul_of_nonneg_right
        (by linarith [minMuPlusRobdLambda_le μ i] :
          minMuPlusRobdLambda μ / 2 ≤ (μ i + robdLambda (μ i)) / 2) (sq_nonneg _)
  have hhigh : robdPotential μ (fun i ↦ robdLambda (μ i)) p₁ p₂ ≤
      (maxMuPlusRobdLambda μ / 2) * ‖WithLp.toLp 2 p₁ - WithLp.toLp 2 p₂‖ ^ 2 := by
    rw [robdPotential_def, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    simpa only [PiLp.sub_apply, WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs,
      norm_sub_rev (p₁ i) (p₂ i)] using mul_le_mul_of_nonneg_right
        (by linarith [le_maxMuPlusRobdLambda μ i] :
          (μ i + robdLambda (μ i)) / 2 ≤ maxMuPlusRobdLambda μ / 2) (sq_nonneg _)
  have hsq : ‖WithLp.toLp 2 x₁ - WithLp.toLp 2 x₂‖ ^ 2 ≤
      (Real.sqrt (maxMuPlusRobdLambda μ / minMuPlusRobdLambda μ) *
        ‖WithLp.toLp 2 p₁ - WithLp.toLp 2 p₂‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hmin_pos]
    linarith [hlow.trans (hpot.trans hhigh)]
  simpa only [Real.sqrt_sq (norm_nonneg _)] using
    (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))

private lemma existsUnique_isMinOn_coupledF {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃! xR : Fin N → EuclideanSpace ℝ (Fin d),
      IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ xR := by
  have : FiniteDimensional ℝ (AgentSpace N d) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  have hsc := strongConvexOn_coupledF hf hβ (minMuPlusRobdLambda_le μ) A src tgt xPrev
  obtain ⟨y, hy, _⟩ := PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn
    (minMuPlusRobdLambda_pos hμ) hsc
  have hmin : IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ
      (fun i ↦ y i) := fun z _ ↦ hy (mem_univ (WithLp.toLp 2 z))
  exact ⟨fun i ↦ y i, hmin, fun z hz ↦ eq_of_isMinOn_coupledF hf
    (fun i ↦ add_pos (hμ i) (robdLambda_pos (hμ i))) hβ hz hmin⟩

/-- Existence and uniqueness of the online-optimal decoupled ROBD trajectory `xR`. -/
theorem existsUnique_isDecoupledRobdSeq {T N d : ℕ} [NeZero N] {r : Fin T → ℕ}
    {E : Fin T → Type*} [∀ t, Fintype (E t)]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ} {src tgt : ∀ t : Fin T, E t → Fin N}
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i)) (hβ : 0 ≤ β)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d)) :
    ∃! xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d),
      IsDecoupledRobdSeq f μ β A src tgt x0 xR := by
  have hex : ∃ xR, IsDecoupledRobdSeq f μ β A src tgt x0 xR := by
    induction T with
    | zero => exact ⟨fun t ↦ t.elim0, isDecoupledRobdSeq_iff.2 fun t ↦ t.elim0⟩
    | succ k ih =>
        obtain ⟨xInit, hxInit⟩ := ih (r := fun s ↦ r s.castSucc) (E := fun s ↦ E s.castSucc)
          (f := fun s ↦ f s.castSucc) (A := fun s ↦ A s.castSucc)
          (src := fun s ↦ src s.castSucc) (tgt := fun s ↦ tgt s.castSucc) (fun s ↦ hf s.castSucc)
        let pLast := if hk0 : k = 0 then x0
          else xInit ⟨k - 1, Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one⟩
        obtain ⟨xLast, hxLast, _⟩ := existsUnique_isMinOn_coupledF (A := A (Fin.last k))
          (src := src (Fin.last k)) (tgt := tgt (Fin.last k)) hμ (hf (Fin.last k)) hβ pLast
        let xR : Fin (k + 1) → Fin N → EuclideanSpace ℝ (Fin d) :=
          fun t ↦ if ht : t.val < k then xInit ⟨t.val, ht⟩ else xLast
        have hxR_lt : ∀ (a : ℕ) (ha : a < k), xR ⟨a, Nat.lt_succ_of_lt ha⟩ = xInit ⟨a, ha⟩ :=
          fun _ ha ↦ by simp only [xR, ha, ↓reduceDIte]
        refine ⟨xR, isDecoupledRobdSeq_iff.2 fun t ↦ Fin.lastCases ?_ (fun s ↦ ?_) t⟩
        · have hp : prevAction xR x0 (Fin.last k) = pLast := by
            by_cases hk0 : k = 0
            · subst hk0; simp only [Fin.last_zero, prevAction_zero, pLast, ↓reduceDIte]
            · simp only [prevAction_def, Fin.val_last, hk0, ↓reduceIte, pLast, ↓reduceDIte]
              exact hxR_lt (k - 1) (Nat.sub_lt (Nat.pos_of_ne_zero hk0) zero_lt_one)
          have hlast : xR (Fin.last k) = xLast := by
            simp only [xR, Fin.val_last, Nat.lt_irrefl, ↓reduceDIte]
          simpa only [hlast, hp] using hxLast
        · have hp : prevAction xR x0 s.castSucc = prevAction xInit x0 s := by
            by_cases hs0 : s.val = 0
            · simp only [prevAction_def, Fin.val_castSucc, hs0, ↓reduceIte]
            · simp only [prevAction_def, Fin.val_castSucc, hs0, ↓reduceIte]
              exact hxR_lt (s.val - 1) (Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt)
          have hcast : xR s.castSucc = xInit s := by
            simp only [xR, Fin.val_castSucc, s.isLt, ↓reduceDIte, Fin.eta]
          simpa only [hcast, hp] using (isDecoupledRobdSeq_iff.1 hxInit) s
  obtain ⟨xR, hxR⟩ := hex; refine ⟨xR, hxR, fun y hy ↦ funext fun t ↦ ?_⟩
  have hcurv : ∀ i, 0 < μ i + robdLambda (μ i) := fun i ↦ add_pos (hμ i) (robdLambda_pos (hμ i))
  have hind : ∀ (k : ℕ) (hk : k < T), y ⟨k, hk⟩ = xR ⟨k, hk⟩ := fun k ↦ by
    induction k with
    | zero =>
        intro hk; have hm1 := hy.isMinOn ⟨0, hk⟩; have hm2 := hxR.isMinOn ⟨0, hk⟩
        simp only [prevAction_def, ↓reduceIte] at hm1 hm2
        exact eq_of_isMinOn_coupledF (hf ⟨0, hk⟩) hcurv hβ hm1 hm2
    | succ k' ih =>
        intro hk; have hm1 := hy.isMinOn ⟨k' + 1, hk⟩
        rw [prevAction_mk_succ y x0 hk, ih (Nat.lt_of_succ_lt hk),
          ← prevAction_mk_succ xR x0 hk] at hm1
        exact eq_of_isMinOn_coupledF (hf ⟨k' + 1, hk⟩) hcurv hβ hm1 (hxR.isMinOn ⟨k' + 1, hk⟩)
  exact hind t.val t.isLt

private lemma continuous_sum_univ {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {g : ι → X → ℝ} (hg : ∀ i, Continuous (g i)) : Continuous (fun x ↦ ∑ i : ι, g i x) := by
  classical
  suffices ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, g i x) from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuous_const
  | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, g i x) = fun x ↦ g a x + ∑ i ∈ s, g i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]; exact (hg a).add ih

private lemma tendsto_sum_univ {α ι : Type*} [Fintype ι] {flt : Filter α}
    {g : ι → α → ℝ} {L : ι → ℝ} (hg : ∀ i, Tendsto (g i) flt (𝓝 (L i))) :
    Tendsto (fun n ↦ ∑ i : ι, g i n) flt (𝓝 (∑ i : ι, L i)) := by
  classical
  suffices ∀ s : Finset ι, Tendsto (fun n ↦ ∑ i ∈ s, g i n) flt (𝓝 (∑ i ∈ s, L i)) from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]; exact ((hg a).add ih).congr fun _ ↦ (Finset.sum_insert ha).symm

private lemma tendsto_norm_toLp_sub_zero {N d : ℕ}
    {p : ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {pR : Fin N → EuclideanSpace ℝ (Fin d)}
    (hp : Tendsto p atTop (𝓝 pR)) :
    Tendsto (fun n ↦ ‖WithLp.toLp 2 (p n) - WithLp.toLp 2 pR‖) atTop (𝓝 0) := by
  have hsq : Tendsto (fun n ↦ ∑ i : Fin N, ‖p n i - pR i‖ ^ 2) atTop
      (𝓝 (∑ _i : Fin N, (0 : ℝ))) :=
    tendsto_sum_univ fun i ↦ by
      have hi := tendsto_iff_norm_sub_tendsto_zero.1 ((tendsto_pi_nhds.1 hp) i)
      simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using hi.pow 2
  rw [Finset.sum_const_zero] at hsq
  have hsqrt : Tendsto (fun n ↦ ‖WithLp.toLp 2 (p n) - WithLp.toLp 2 pR‖) atTop
      (𝓝 (Real.sqrt 0)) :=
    ((Real.continuous_sqrt.tendsto 0).comp hsq).congr fun n ↦ by
      dsimp only [Function.comp]
      have hlp : ‖WithLp.toLp 2 (p n) - WithLp.toLp 2 pR‖ ^ 2 =
          ∑ i : Fin N, ‖p n i - pR i‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
          (WithLp.toLp 2 (p n) - WithLp.toLp 2 pR)
      rw [← hlp, Real.sqrt_sq (norm_nonneg _)]
  rwa [Real.sqrt_zero] at hsqrt

private lemma tendsto_of_tendsto_norm_toLp_sub_zero {N d : ℕ}
    {p : ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {pR : Fin N → EuclideanSpace ℝ (Fin d)}
    (h : Tendsto (fun n ↦ ‖WithLp.toLp 2 (p n) - WithLp.toLp 2 pR‖) atTop (𝓝 0)) :
    Tendsto p atTop (𝓝 pR) := by
  refine tendsto_pi_nhds.2 fun i ↦ tendsto_iff_norm_sub_tendsto_zero.2
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ norm_nonneg _)
      fun n ↦ ?_)
  have hle : ‖p n i - pR i‖ ^ 2 ≤ ‖WithLp.toLp 2 (p n) - WithLp.toLp 2 pR‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d))
      (WithLp.toLp 2 (p n) - WithLp.toLp 2 pR)]
    exact Finset.single_le_sum (f := fun j ↦ ‖p n j - pR j‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hle

private lemma continuous_of_strongConvexOn_euc {d : ℕ} {μ : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : StrongConvexOn Set.univ μ g) : Continuous g := by
  have hconv := (strongConvexOn_iff_convex.1 hg).continuousOn isOpen_univ
  have heq : g = fun x ↦ (g x - μ / 2 * ‖x‖ ^ 2) + μ / 2 * ‖x‖ ^ 2 := by ext x; ring
  rw [heq]; exact (continuousOn_univ.1 hconv).add (continuous_const.mul (continuous_norm.pow 2))

private lemma continuous_roundHittingPlusDissim {N d r : ℕ} {E : Type*} [Fintype E]
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N) (β : ℝ) :
    Continuous (roundHittingPlusDissim f A src tgt β) := by
  have hhit : Continuous (fun x : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ i : Fin N, f i (x i)) :=
    continuous_sum_univ fun i ↦
      (continuous_of_strongConvexOn_euc (hf i)).comp (continuous_apply i)
  have hdis : Continuous (roundDissimCost A src tgt β) := by
    have hdis_eq : roundDissimCost A src tgt β = fun x ↦ (β / 2) * ∑ e : E,
        ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin (x (tgt e))‖ ^ 2 := by
      ext x; rw [roundDissimCost_def]
    rw [hdis_eq]
    refine continuous_const.mul (continuous_sum_univ fun e ↦ ?_)
    have hAe := (A e).toEuclideanLin.continuous_of_finiteDimensional
    exact ((hAe.comp (continuous_apply (src e))).sub
      (hAe.comp (continuous_apply (tgt e)))).norm.pow 2
  have heq : roundHittingPlusDissim f A src tgt β =
      fun x ↦ (∑ i : Fin N, f i (x i)) + roundDissimCost A src tgt β x := by
    ext x; rw [roundHittingPlusDissim_def]
  rw [heq]; exact hhit.add hdis

private lemma tendsto_acord_round_of_tendsto_prev {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ}
    {p x_t : ℕ → Fin N → EuclideanSpace ℝ (Fin d)} {pR xR_t : Fin N → EuclideanSpace ℝ (Fin d)}
    {K_t : ℕ → ℕ} (hμ : ∀ i, 0 < μ i) (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hp : Tendsto p atTop (𝓝 pR))
    (hminR : IsMinOn (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt pR) Set.univ xR_t)
    (hKt : Tendsto K_t atTop atTop)
    (hiter_n : ∀ n, ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d),
      IsAcordRoundIterates f μ β A src tgt (p n) xSeq zSeq ∧ x_t n = fun i ↦ xSeq (K_t n) i) :
    Tendsto x_t atTop (𝓝 xR_t) := by
  classical
  set σ : ℝ := acordMaxDegSigma G μ β m; have hσ := acordMaxDegSigma_pos G hμ hβ hm
  have hconv : ∀ n, StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n)) :=
    fun n ↦ strongConvexOn_decoupledF_acordMaxDegSigma horient hf hμ hβ hm hA (p n)
  have hex_w : ∀ n, ∃ wStar,
      IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n)) Set.univ wStar :=
    fun n ↦ (existsUnique_isMinOn_decoupledF hσ (hconv n)).exists
  let wStar := fun n ↦ Classical.choose (hex_w n)
  have hwStar := fun n ↦ Classical.choose_spec (hex_w n)
  let xTil : ℕ → Fin N → EuclideanSpace ℝ (Fin d) := fun n i ↦ (wStar n).fst i
  have hxTil_norm : Tendsto (fun n ↦ ‖WithLp.toLp 2 (xTil n) - WithLp.toLp 2 xR_t‖)
      atTop (𝓝 0) := by
    set C := Real.sqrt (maxMuPlusRobdLambda μ / minMuPlusRobdLambda μ)
    have hub : Tendsto (fun n ↦ C * ‖WithLp.toLp 2 (p n) - WithLp.toLp 2 pR‖) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_norm_toLp_sub_zero hp).const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ ↦ norm_nonneg _) fun n ↦ norm_coupledF_min_sub_le hμ hf hβ.le
        (isMinOn_coupledF_of_isMinOn_decoupledF hβ.le horient.src_ne_tgt (hwStar n)) hminR
  have hxTil := tendsto_of_tendsto_norm_toLp_sub_zero hxTil_norm
  have hinner_norm : Tendsto (fun n ↦ ‖WithLp.toLp 2 (x_t n) - (wStar n).fst‖) atTop (𝓝 0) := by
    rcases isEmpty_or_nonempty E with hE | hne
    · have : Subsingleton (EdgeSpace E d) :=
        (WithLp.equiv 2 (E → EuclideanSpace ℝ (Fin d))).subsingleton
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hKt.eventually (eventually_ge_atTop 1)] with n hk1
      obtain ⟨xSeq, zSeq, hiter, hxn⟩ := hiter_n n
      obtain ⟨_, _, hseq⟩ := isAcordRoundIterates_iff.1 hiter
      have hfst : xSeq (K_t n) = (wStar n).fst :=
        (Optimization.fst_blockAltMinFull xSeq zSeq (K_t n)).symm.trans (congrArg WithLp.fst
          (hseq.full_eq_of_subsingleton_of_strongConvexOn hσ (hconv n) (hwStar n) hk1))
      have htoLp : WithLp.toLp 2 (x_t n) = xSeq (K_t n) := by rw [hxn]
      rw [htoLp, hfst, sub_self, norm_zero]
    · have hl := hm.trans_le hml
      have hσ_lt : σ < 4 * β * l :=
        (acordMaxDegSigma_lt_four_mul_of_nonempty horient μ hβ hm).trans_le (by nlinarith)
      set q := 1 - σ / (4 * β * l); have h4βl : 0 < 4 * β * l := by positivity
      have hq_nn : 0 ≤ q := sub_nonneg.2 ((div_le_one h4βl).2 hσ_lt.le)
      have hKt_pred : Tendsto (fun n ↦ K_t n - 1) atTop atTop := tendsto_atTop.2 fun b ↦ by
        filter_upwards [hKt.eventually (eventually_ge_atTop (b + 1))] with n hn; omega
      have hq_pow : Tendsto (fun n ↦ (2 / σ) * q ^ (K_t n - 1)) atTop (𝓝 0) := by
        have h := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn
          (sub_lt_self 1 (by positivity))).comp hKt_pred).const_mul (2 / σ)
        rw [mul_zero] at h; exact h.congr fun _ ↦ rfl
      have hF0_lim : Tendsto
          (fun n ↦ decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n) 0) atTop
          (𝓝 (∑ i : Fin N, (f i 0 + (robdLambda (μ i) / 2) * ‖pR i‖ ^ 2))) := by
        have hcont : Continuous (fun z : Fin N → EuclideanSpace ℝ (Fin d) ↦
            ∑ i : Fin N, (f i 0 + (robdLambda (μ i) / 2) * ‖z i‖ ^ 2)) :=
          continuous_sum_univ fun i ↦
            continuous_const.add (continuous_const.mul (((continuous_apply i).norm).pow 2))
        exact ((hcont.tendsto pR).comp hp).congr fun _ ↦ (decoupledF_zero _ _ _ _ _ _ _).symm
      have hFstar_lim : Tendsto
          (fun n ↦ decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n) (wStar n)) atTop
          (𝓝 (coupledF f (fun i ↦ robdLambda (μ i)) β A src tgt pR xR_t)) := by
        have hHD := ((continuous_roundHittingPlusDissim hf A src tgt β).tendsto xR_t).comp hxTil
        have hSW : Tendsto
            (fun n ↦ ∑ i : Fin N, (robdLambda (μ i) / 2) * ‖xTil n i - p n i‖ ^ 2) atTop
            (𝓝 (∑ i : Fin N, (robdLambda (μ i) / 2) * ‖xR_t i - pR i‖ ^ 2)) :=
          tendsto_sum_univ fun i ↦ (((((continuous_apply i).tendsto xR_t).comp
            hxTil).sub (((continuous_apply i).tendsto pR).comp hp)).norm.pow 2).const_mul _
        have hsum := hHD.add hSW; rw [← coupledF_eq_roundHittingPlusDissim_add] at hsum
        refine hsum.congr fun n ↦ ?_
        dsimp only [Function.comp]; rw [← coupledF_eq_roundHittingPlusDissim_add]
        exact (decoupledF_eq_coupledF_of_isMinOn hβ.le horient.src_ne_tgt (hwStar n)).symm
      have hprod : Tendsto (fun n ↦ (2 / σ) * q ^ (K_t n - 1) *
          (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n) 0 -
            decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n) (wStar n)))
          atTop (𝓝 0) := by simpa only [zero_mul] using hq_pow.mul (hF0_lim.sub hFstar_lim)
      have hsqrt_lim : Tendsto (fun n ↦ Real.sqrt ((2 / σ) * q ^ (K_t n - 1) *
          (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n) 0 -
            decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt (p n) (wStar n))))
          atTop (𝓝 0) := by
        have h := (Real.continuous_sqrt.tendsto 0).comp hprod
        rw [Real.sqrt_zero] at h; exact h.congr fun _ ↦ rfl
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsqrt_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      filter_upwards [hKt.eventually (eventually_ge_atTop 1)] with n hk1
      obtain ⟨xSeq, zSeq, hiter, hxn⟩ := hiter_n n
      have hsq := norm_acord_fst_sub_sq_le horient hσ hσ_lt.le hβ hA (hconv n)
        (isAcordRoundIteratesFrom_iff.2 (isAcordRoundIterates_iff.1 hiter)) (hwStar n) hk1
      have h0_eq : WithLp.toLp 2 ((0 : AgentSpace N d), (0 : EdgeSpace E d)) = 0 := rfl
      have htoLp : WithLp.toLp 2 (x_t n) = xSeq (K_t n) := by rw [hxn]
      rw [h0_eq, ← htoLp] at hsq
      simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have htot_norm :
      Tendsto (fun n ↦ ‖WithLp.toLp 2 (x_t n) - WithLp.toLp 2 xR_t‖) atTop (𝓝 0) := by
    have hsum : Tendsto (fun n ↦ ‖WithLp.toLp 2 (x_t n) - (wStar n).fst‖ +
        ‖WithLp.toLp 2 (xTil n) - WithLp.toLp 2 xR_t‖) atTop (𝓝 0) := by
      simpa only [add_zero] using hinner_norm.add hxTil_norm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hsplit : WithLp.toLp 2 (x_t n) - WithLp.toLp 2 xR_t =
        (WithLp.toLp 2 (x_t n) - (wStar n).fst) + ((wStar n).fst - WithLp.toLp 2 xR_t) := by abel
    simpa only [hsplit] using norm_add_le (WithLp.toLp 2 (x_t n) - (wStar n).fst)
      (WithLp.toLp 2 (xTil n) - WithLp.toLp 2 xR_t)
  exact tendsto_of_tendsto_norm_toLp_sub_zero htot_norm

section AsymptoticOptimality

variable {T N d : ℕ} [NeZero N] {r : Fin T → ℕ} {E : Fin T → Type*} [∀ t, Fintype (E t)]
  {G : Fin T → SimpleGraph (Fin N)} {src tgt : ∀ t : Fin T, E t → Fin N}
  {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l : ℝ}
  {A : ∀ t : Fin T, E t → Matrix (Fin (r t)) (Fin d) ℝ}
  {x0 : Fin N → EuclideanSpace ℝ (Fin d)} {K : ℕ → Fin T → ℕ}
  {x : ℕ → Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
  {xR : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}

/-- Trajectory convergence as `K_t → ∞`: any ACORD sequence with `K n t → ∞` converges
round-by-round to the online-optimal decoupled ROBD trajectory `xR`. -/
theorem tendsto_acord_trajectory_of_tendsto_K
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l) (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hxR : IsDecoupledRobdSeq f μ β A src tgt x0 xR)
    (hacord : ∀ n, IsAcordSeq f μ β A src tgt x0 (K n) (x n))
    (hK : ∀ t, Tendsto (fun n ↦ K n t) atTop atTop) :
    Tendsto x atTop (𝓝 xR) := by
  have hind : ∀ (k : ℕ) (hk : k < T), Tendsto (fun n ↦ x n ⟨k, hk⟩) atTop (𝓝 (xR ⟨k, hk⟩)) :=
    fun k ↦ by
      induction k with
      | zero =>
          intro hk; let t0 : Fin T := ⟨0, hk⟩
          have hp_eq : (fun n ↦ prevAction (x n) x0 t0) = fun _ ↦ x0 := by
            funext n; simp only [t0, prevAction_def, ↓reduceIte]
          have hmin0 := hxR.isMinOn t0
          simp only [t0, prevAction_def, ↓reduceIte] at hmin0
          exact tendsto_acord_round_of_tendsto_prev (horient t0)
            (p := fun n ↦ prevAction (x n) x0 t0) hμ (hf t0) hβ hm hml (hA t0)
            (by rw [hp_eq]; exact tendsto_const_nhds) hmin0 (hK t0)
            (fun n ↦ (isAcordSeq_iff.1 (hacord n)) t0)
      | succ k' ih =>
          intro hk; let ts : Fin T := ⟨k' + 1, hk⟩
          have hp_eq : (fun n ↦ prevAction (x n) x0 ts) =
              fun n ↦ x n ⟨k', Nat.lt_of_succ_lt hk⟩ := by
            funext n; exact prevAction_mk_succ (x n) x0 hk
          have hmins := hxR.isMinOn ts; rw [prevAction_mk_succ xR x0 hk] at hmins
          exact tendsto_acord_round_of_tendsto_prev (horient ts)
            (p := fun n ↦ prevAction (x n) x0 ts) hμ (hf ts) hβ hm hml (hA ts)
            (by rw [hp_eq]; exact ih (Nat.lt_of_succ_lt hk)) hmins (hK ts)
            (fun n ↦ (isAcordSeq_iff.1 (hacord n)) ts)
  exact tendsto_pi_nhds.2 fun t ↦ hind t.val t.isLt

/-- Cumulative-cost convergence and asymptotic competitive optimality `crStar (minMu μ)` as
`K_t → ∞`. -/
theorem tendsto_totalCost_acord_of_tendsto_K
    (horient : ∀ t, (G t).IsGraphOrientation (src t) (tgt t))
    (hμ : ∀ i, 0 < μ i) (hf : ∀ t i, StrongConvexOn Set.univ (μ i) (f t i))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 < β) (hm : 0 < m) (hml : m ≤ l)
    (hA : ∀ t e, IsDissimilarityMatrix m l (A t e))
    (hxR : IsDecoupledRobdSeq f μ β A src tgt x0 xR)
    (hacord : ∀ n, IsAcordSeq f μ β A src tgt x0 (K n) (x n))
    (hK : ∀ t, Tendsto (fun n ↦ K n t) atTop atTop) :
    Tendsto (fun n ↦ totalCost f A src tgt β x0 (x n)) atTop
        (𝓝 (totalCost f A src tgt β x0 xR)) ∧
      totalCost f A src tgt β x0 xR ≤ crStar (minMu μ) * optTotalCost f A src tgt β x0 := by
  have htraj := tendsto_acord_trajectory_of_tendsto_K horient hμ hf hβ hm hml hA hxR hacord hK
  refine ⟨?_, totalCost_le_crStar_mul_optTotalCost_of_isDecoupledRobdSeq hμ hf hf_nn hβ.le hxR⟩
  have hcont_tot : Continuous (totalCost f A src tgt β x0) := by
    have heq : totalCost f A src tgt β x0 = fun z ↦
        ∑ t : Fin T, (roundHittingPlusDissim (f t) (A t) (src t) (tgt t) β (z t) +
          roundSwitchingCost (prevAction z x0 t) (z t)) := by ext z; rw [totalCost_def]
    rw [heq]
    refine continuous_sum_univ fun t ↦ ?_
    have hproj_t : Continuous (fun z : Fin T → Fin N → EuclideanSpace ℝ (Fin d) ↦ z t) :=
      continuous_apply t
    have h1 := (continuous_roundHittingPlusDissim (hf t) (A t) (src t) (tgt t) β).comp hproj_t
    have hprev : Continuous (fun z : Fin T → Fin N → EuclideanSpace ℝ (Fin d) ↦
        prevAction z x0 t) := by
      by_cases ht0 : t.val = 0
      · have hconst : (fun z : Fin T → Fin N → EuclideanSpace ℝ (Fin d) ↦ prevAction z x0 t) =
            fun _ ↦ x0 := by funext z; simp only [prevAction_def, ht0, ↓reduceIte]
        rw [hconst]; exact continuous_const
      · have hproj : (fun z : Fin T → Fin N → EuclideanSpace ℝ (Fin d) ↦ prevAction z x0 t) =
            fun z ↦ z ⟨t.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) t.isLt⟩ := by
          funext z; simp only [prevAction_def, ht0, ↓reduceIte]
        rw [hproj]; exact continuous_apply _
    have hsw : Continuous (fun z : Fin T → Fin N → EuclideanSpace ℝ (Fin d) ↦
        roundSwitchingCost (prevAction z x0 t) (z t)) := by
      have hsweq : (fun z : Fin T → Fin N → EuclideanSpace ℝ (Fin d) ↦
          roundSwitchingCost (prevAction z x0 t) (z t)) = fun z ↦
          ∑ i : Fin N, (1 / 2 : ℝ) * ‖z t i - prevAction z x0 t i‖ ^ 2 := by
        ext z; rw [roundSwitchingCost_def]
      rw [hsweq]
      exact continuous_sum_univ fun i ↦ continuous_const.mul
        (((((continuous_apply i).comp hproj_t).sub
          ((continuous_apply i).comp hprev)).norm).pow 2)
    exact h1.add hsw
  exact (hcont_tot.tendsto xR).comp htraj

end AsymptoticOptimality

end ExponentialDecayAndOptimality

end Papers.arxiv_2411_08355

end

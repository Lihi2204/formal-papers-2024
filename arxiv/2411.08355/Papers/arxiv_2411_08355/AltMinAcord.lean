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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Papers.arxiv_2411_08355.Algorithm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Alternating Minimization Theory and Per-Round Geometric Convergence for ACORD

This module formalizes the per-round block-alternating minimization analysis for ACORD on the
edge-decoupled objective `decoupledF` without smoothness assumptions on the hitting costs `f i`,
from Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed
Online Convex Optimization*, arXiv:2411.08355v1.

## Main declarations

* **Joint strong convexity of `decoupledF`**: `strongConvexOn_decoupledF_acordSigma`,
  `strongConvexOn_decoupledF_acordMaxDegSigma`, `acordSigma_le_four_mul_of_le`, and
  `acordMaxDegSigma_le_four_mul_of_le`.
* **Second-block `4 * β * l`-smoothness in `z`**: `decoupledFGradZ`, `decoupledFGradZ_def`,
  `decoupledFGradZ_apply`, `hasLipschitzGrad_snd_decoupledF_of_norm_sq_le`,
  `hasLipschitzGrad_snd_decoupledF`, `hasLipschitzGrad_snd_decoupledF_of_nonempty`, and
  `sigma_le_four_mul_of_nonempty`.
* **Separable agent update and closed-form edge midpoint update**:
  `isMinOn_fst_decoupledF_iff_forall_localAgentObj`,
  `isMinOn_localAgentObj_of_isAcordRoundIteratesFrom`, `decoupledF_sub_midpoint_eq`,
  `isMinOn_snd_decoupledF_midpoint`, `isMinOn_snd_decoupledF_iff_eq_midpoint`, and
  `snd_eq_midpoint_of_isAcordRoundIteratesFrom`.
* **Existence, geometric contraction, action error bounds, convergence, and witness**:
  `existsUnique_isMinOn_decoupledF`, `exists_isAcordRoundIteratesFrom`,
  `exists_isAcordRoundIterates`, `exists_isAcordRoundIteratesFrom_maxDeg`,
  `decoupledF_acord_sub_le_pow`, `decoupledF_acord_sub_le_pow_pred`,
  `norm_acord_fst_sub_sq_le`, `norm_acord_fst_sub_le`, `tendsto_acord_fst`, `tendsto_acord_snd`,
  and `acord_altMin_nonsmooth_p3_witness`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v1`):
* Section `\ref{subsec:acord}` (`\eqref{eqn20}`–`\eqref{eqn23}`, `\eqref{eqn: z-block_obj}`,
  `main.tex:709-729`): `isMinOn_fst_decoupledF_iff_forall_localAgentObj`,
  `decoupledF_sub_midpoint_eq`, `isMinOn_snd_decoupledF_iff_eq_midpoint`,
  `snd_eq_midpoint_of_isAcordRoundIteratesFrom`.
* Proposition `\ref{prop: alt_min_covergence}` (`main.tex:734-746`), Proposition
  `\ref{thm: alt_min_conv_l2}` (`\eqref{eqn: exponential_convergence}`, `main.tex:1124-1179`), and
  Appendix `\ref{appendix_sec: approx_robd}` (`\eqref{eqn12}`, `main.tex:1635-1647`):
  `existsUnique_isMinOn_decoupledF`, `exists_isAcordRoundIteratesFrom`,
  `decoupledF_acord_sub_le_pow_pred`, `norm_acord_fst_sub_le`, `tendsto_acord_fst`.
* Lemma `\ref{main_lemma: smoothness}` (`main.tex:748-750`) and Lemma `\ref{lemma: smoothness}`
  (`main.tex:1105-1122`): `decoupledFGradZ`, `hasLipschitzGrad_snd_decoupledF`.
* Lemma `\ref{lemma: strong-convexity}` (`main.tex:985-1103`):
  `strongConvexOn_decoupledF_acordSigma`, `strongConvexOn_decoupledF_acordMaxDegSigma`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set TauCeti Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Joint Strong Convexity of `decoupledF` -/

section JointStrongConvexity

private lemma norm_smul_add_smul_sq_aux {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (p q : F) {a b : ℝ} (hab : a + b = 1) :
    ‖a • p + b • q‖ ^ 2 = a * ‖p‖ ^ 2 + b * ‖q‖ ^ 2 - a * b * ‖p - q‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right]
  simp only [mul_pow, Real.norm_eq_abs, sq_abs]
  obtain rfl := eq_sub_of_add_eq hab; ring

private lemma strongConvexOn_decoupledF_of_quad_le {N d r : ℕ} {E : Type*} [Fintype E]
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ lam : Fin N → ℝ} {β m l σ : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i))
    (hβ : 0 ≤ β) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hcoer : ∀ (u : Fin N → EuclideanSpace ℝ (Fin d)) (v : E → EuclideanSpace ℝ (Fin d)),
      σ * (∑ i : Fin N, ‖u i‖ ^ 2 + ∑ e : E, ‖v e‖ ^ 2) ≤
        ∑ i : Fin N, (μ i + lam i) * ‖u i‖ ^ 2 +
          2 * β * m * ∑ e : E, (‖u (src e) - v e‖ ^ 2 + ‖u (tgt e) - v e‖ ^ 2))
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ σ (decoupledF f lam β A src tgt xPrev) := by
  refine ⟨convex_univ, fun w₁ _ w₂ _ a b ha hb hab ↦ ?_⟩
  simp_rw [decoupledF_eq_sum_edges f lam β A hne xPrev]
  let u : Fin N → EuclideanSpace ℝ (Fin d) := fun i ↦ w₁.fst i - w₂.fst i
  let v : E → EuclideanSpace ℝ (Fin d) := fun e ↦ w₁.snd e - w₂.snd e
  have hi : ∀ i : Fin N, f i ((a • w₁ + b • w₂).fst i) ≤
      a * f i (w₁.fst i) + b * f i (w₂.fst i) - a * b * ((μ i / 2) * ‖u i‖ ^ 2) := fun i ↦ by
    have hsc := (hf i).2 (mem_univ (w₁.fst i)) (mem_univ (w₂.fst i)) ha hb hab
    simp only [smul_eq_mul] at hsc; exact hsc
  have hf_le := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) fun i _ ↦ hi i
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hf_le
  have hsw : ∀ i : Fin N, (lam i / 2) * ‖(a • w₁ + b • w₂).fst i - xPrev i‖ ^ 2 =
      a * ((lam i / 2) * ‖w₁.fst i - xPrev i‖ ^ 2) +
        b * ((lam i / 2) * ‖w₂.fst i - xPrev i‖ ^ 2) - a * b * ((lam i / 2) * ‖u i‖ ^ 2) :=
    fun i ↦ by
      have h1 : (a • w₁ + b • w₂).fst i - xPrev i =
          a • (w₁.fst i - xPrev i) + b • (w₂.fst i - xPrev i) := by
        change a • w₁.fst i + b • w₂.fst i - xPrev i = _
        calc a • w₁.fst i + b • w₂.fst i - xPrev i
            = a • w₁.fst i + b • w₂.fst i - (a + b) • xPrev i := by rw [hab, one_smul]
          _ = _ := by rw [add_smul]; module
      have h2 : (w₁.fst i - xPrev i) - (w₂.fst i - xPrev i) = u i := by dsimp only [u]; abel
      rw [h1, norm_smul_add_smul_sq_aux _ _ hab, h2]; ring
  have hedge : ∀ (ep : E → Fin N) (e : E),
      ‖(A e).toEuclideanLin ((a • w₁ + b • w₂).fst (ep e)) -
          (A e).toEuclideanLin ((a • w₁ + b • w₂).snd e)‖ ^ 2 =
        a * ‖(A e).toEuclideanLin (w₁.fst (ep e)) - (A e).toEuclideanLin (w₁.snd e)‖ ^ 2 +
          b * ‖(A e).toEuclideanLin (w₂.fst (ep e)) - (A e).toEuclideanLin (w₂.snd e)‖ ^ 2 -
          a * b * ‖(A e).toEuclideanLin (u (ep e) - v e)‖ ^ 2 := fun ep e ↦ by
    let T := (A e).toEuclideanLin
    have h1 : T ((a • w₁ + b • w₂).fst (ep e)) - T ((a • w₁ + b • w₂).snd e) =
        a • (T (w₁.fst (ep e)) - T (w₁.snd e)) + b • (T (w₂.fst (ep e)) - T (w₂.snd e)) := by
      change T (a • w₁.fst (ep e) + b • w₂.fst (ep e)) - T (a • w₁.snd e + b • w₂.snd e) = _
      simp only [map_add, map_smul]; module
    have h2 : (T (w₁.fst (ep e)) - T (w₁.snd e)) - (T (w₂.fst (ep e)) - T (w₂.snd e)) =
        T (u (ep e) - v e) := by dsimp only [u, v]; simp only [map_sub]; module
    rw [h1, norm_smul_add_smul_sq_aux _ _ hab, h2]
  have hm_le : β * m * ∑ e : E, (‖u (src e) - v e‖ ^ 2 + ‖u (tgt e) - v e‖ ^ 2) ≤
      β * ∑ e : E, (‖(A e).toEuclideanLin (u (src e) - v e)‖ ^ 2 +
        ‖(A e).toEuclideanLin (u (tgt e) - v e)‖ ^ 2) := by
    rw [mul_assoc, Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ ↦ ?_) hβ
    rw [mul_add]; exact add_le_add ((hA e).norm_sq_ge _) ((hA e).norm_sq_ge _)
  have hnorm : ‖w₁ - w₂‖ ^ 2 = ∑ i : Fin N, ‖u i‖ ^ 2 + ∑ e : E, ‖v e‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; rfl
  have hdiv : ∑ i : Fin N, ((μ i / 2) * ‖u i‖ ^ 2 + (lam i / 2) * ‖u i‖ ^ 2) =
      (1 / 2 : ℝ) * ∑ i : Fin N, (μ i + lam i) * ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hquad : σ / 2 * ‖w₁ - w₂‖ ^ 2 ≤
      ∑ i : Fin N, ((μ i / 2) * ‖u i‖ ^ 2 + (lam i / 2) * ‖u i‖ ^ 2) +
        β * ∑ e : E, (‖(A e).toEuclideanLin (u (src e) - v e)‖ ^ 2 +
          ‖(A e).toEuclideanLin (u (tgt e) - v e)‖ ^ 2) := by
    rw [hnorm, hdiv]; linarith [hcoer u v]
  have hcurv := mul_le_mul_of_nonneg_left hquad (mul_nonneg ha hb)
  simp_rw [hsw, hedge src, hedge tgt]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, smul_eq_mul,
    mul_add, mul_sub] at hcurv ⊢
  linarith

/-- Signless-Laplacian spectral joint strong convexity of `decoupledF` with parameter
`acordSigma G μ β m`. -/
theorem strongConvexOn_decoupledF_acordSigma {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin N → ℝ} {β m l : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hβ : 0 ≤ β)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ (acordSigma G μ β m)
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) := by
  refine strongConvexOn_decoupledF_of_quad_le horient.src_ne_tgt hf hβ hA (fun u v ↦ ?_) xPrev
  set a : ℝ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ μ i + robdLambda (μ i) + 2 * β * m * (G.degree i : ℝ))
  have hspec := horient.diagQuadMinEig_signlessLapSpectralRadius_mul_sum_le
    a (-2 * β * m) (4 * β * m) u v
  have ha_le : a * ∑ i : Fin N, ‖u i‖ ^ 2 ≤ ∑ i : Fin N, (μ i + robdLambda (μ i)) * ‖u i‖ ^ 2 +
      2 * β * m * ∑ i : Fin N, (G.degree i : ℝ) * ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hinf := Finset.inf'_le (fun j ↦ μ j + robdLambda (μ j) + 2 * β * m * (G.degree j : ℝ))
      (Finset.mem_univ i)
    linarith [mul_le_mul_of_nonneg_right hinf (sq_nonneg ‖u i‖)]
  have hedge_id : 2 * β * m * ∑ e : E, (‖u (src e) - v e‖ ^ 2 + ‖u (tgt e) - v e‖ ^ 2) =
      2 * β * m * ∑ i : Fin N, (G.degree i : ℝ) * ‖u i‖ ^ 2 +
        2 * (-2 * β * m) * ∑ e : E,
          ⟪SimpleGraph.signlessBlockIncidenceTranspose src tgt u e, v e⟫_ℝ +
        (4 * β * m) * ∑ e : E, ‖v e‖ ^ 2 := by
    linear_combination (β * m) * horient.sum_neighborFinset_norm_sub_edge_sq u v
  rw [acordSigma_def]; linarith

private lemma neg_mul_norm_sq_add_div_mul_norm_sq_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {δ : ℝ} (hδ : 0 < δ) (x z : H) :
    -δ * ‖x‖ ^ 2 + (δ / (1 + δ)) * ‖z‖ ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have h1δ : 0 < 1 + δ := by linarith
  have hnn : 0 ≤ ‖(1 + δ) • x - z‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg h1δ.le, real_inner_smul_left] at hnn
  have hexp : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, z⟫_ℝ + ‖z‖ ^ 2 := norm_sub_sq_real x z
  have hmul : (1 + δ) * (-δ * ‖x‖ ^ 2 + (δ / (1 + δ)) * ‖z‖ ^ 2) =
      -(δ * (1 + δ) * ‖x‖ ^ 2) + δ * ‖z‖ ^ 2 := by field_simp [h1δ.ne']
  exact le_of_mul_le_mul_left (by nlinarith) h1δ

/-- Unconditional joint strong convexity of `decoupledF` with strictly positive parameter
`acordMaxDegSigma G μ β m` on **every** finite simple graph `G` (without regularity or
spectral-gap assumptions). -/
theorem strongConvexOn_decoupledF_acordMaxDegSigma {N d r : ℕ} [NeZero N] {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} [DecidableRel G.Adj] {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ : Fin N → ℝ} {β m l : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ}
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hμ : ∀ i, 0 < μ i) (hβ : 0 < β) (hm : 0 < m)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) :
    StrongConvexOn Set.univ (acordMaxDegSigma G μ β m)
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) := by
  refine strongConvexOn_decoupledF_of_quad_le horient.src_ne_tgt hf hβ.le hA (fun u v ↦ ?_) xPrev
  set s : ℝ := minMuPlusRobdLambda μ
  set D : ℝ := (G.maxDegree : ℝ)
  set lam : ℝ := acordMaxDegSigma G μ β m
  have hs_le : s * ∑ i : Fin N, ‖u i‖ ^ 2 ≤
      ∑ i : Fin N, (μ i + robdLambda (μ i)) * ‖u i‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (minMuPlusRobdLambda_le μ i) (sq_nonneg _)
  rcases Nat.eq_zero_or_pos G.maxDegree with hD0 | hD_nat
  · have hempty : ∀ e : E, False := fun e ↦ by
      have hpos : 0 < G.degree (src e) := G.card_neighborFinset_eq_degree (src e) ▸
        Finset.card_pos.2 ⟨tgt e, (G.mem_neighborFinset _ _).2 (horient.adj e)⟩
      have hle := G.degree_le_maxDegree (src e); omega
    have hv0 : ∑ e : E, ‖v e‖ ^ 2 = 0 := Finset.sum_eq_zero fun e _ ↦ (hempty e).elim
    have he0 : ∑ e : E, (‖u (src e) - v e‖ ^ 2 + ‖u (tgt e) - v e‖ ^ 2) = 0 :=
      Finset.sum_eq_zero fun e _ ↦ (hempty e).elim
    have hlam_le : lam ≤ s := by
      have hleft : lam ≤ s + 2 * β * m * D := by
        rw [show lam = acordMaxDegSigma G μ β m from rfl, acordMaxDegSigma_def]
        exact Real.diagQuadMinEig_le_left (by positivity)
      have hD_zero : D = 0 := by simp only [D, hD0, Nat.cast_zero]
      rwa [hD_zero, mul_zero, add_zero] at hleft
    rw [hv0, he0, add_zero, mul_zero, add_zero]
    exact (mul_le_mul_of_nonneg_right hlam_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      hs_le
  · have hD : 0 < D := Nat.cast_pos.2 hD_nat
    have hlam_pos : 0 < lam := acordMaxDegSigma_pos G hμ hβ hm
    have hdet : (s + 2 * β * m * D - lam) * (4 * β * m - lam) = 8 * β ^ 2 * m ^ 2 * D := by
      have h := Real.sub_diagQuadMinEig_mul_sub (a := s + 2 * β * m * D) (c := -2 * β * m)
        (d := 4 * β * m) (w := 2 * D) (by positivity)
      rw [← acordMaxDegSigma_def] at h; linear_combination h
    have h4_ge : 0 ≤ 4 * β * m - lam := sub_nonneg.2 (acordMaxDegSigma_le_four_mul G μ β m)
    have hsub_ne : 4 * β * m - lam ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at hdet; linarith [show 0 < 8 * β ^ 2 * m ^ 2 * D by positivity]
    have hsub_pos : 0 < 4 * β * m - lam := lt_of_le_of_ne h4_ge hsub_ne.symm
    set δ : ℝ := lam / (4 * β * m - lam)
    have hδ_pos : 0 < δ := div_pos hlam_pos hsub_pos
    have h4βm_ne : 4 * β * m ≠ 0 := by positivity
    have hid_v : 4 * β * m * (δ / (1 + δ)) = lam := by
      have h1 : 1 + δ = 4 * β * m / (4 * β * m - lam) := by
        dsimp only [δ]; field_simp [hsub_pos.ne']; ring
      rw [h1]; dsimp only [δ]; field_simp [hsub_pos.ne', h4βm_ne]
    have hid_u : s - 2 * β * m * D * δ = lam := by
      have hprod : (s - lam) * (4 * β * m - lam) = 2 * β * m * D * lam := by
        linear_combination hdet
      have hdiv : s - lam = 2 * β * m * D * δ := by
        dsimp only [δ]; rw [mul_div_assoc', eq_div_iff hsub_pos.ne']; exact hprod
      linarith
    have hsum_edge := Finset.sum_le_sum (s := (Finset.univ : Finset E)) fun e _ ↦
      add_le_add (neg_mul_norm_sq_add_div_mul_norm_sq_le hδ_pos (u (src e)) (v e))
        (neg_mul_norm_sq_add_div_mul_norm_sq_le hδ_pos (u (tgt e)) (v e))
    have hlhs : (∑ e : E, ((-δ * ‖u (src e)‖ ^ 2 + δ / (1 + δ) * ‖v e‖ ^ 2) +
        (-δ * ‖u (tgt e)‖ ^ 2 + δ / (1 + δ) * ‖v e‖ ^ 2))) =
        -δ * ∑ i : Fin N, (G.degree i : ℝ) * ‖u i‖ ^ 2 +
          2 * (δ / (1 + δ)) * ∑ e : E, ‖v e‖ ^ 2 := by
      rw [← horient.sum_norm_sq_endpoints_eq_sum_degree_mul u, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun e _ ↦ by ring
    rw [hlhs] at hsum_edge
    have hdeg_le : ∑ i : Fin N, (G.degree i : ℝ) * ‖u i‖ ^ 2 ≤ D * ∑ i : Fin N, ‖u i‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (Nat.cast_le.2 (G.degree_le_maxDegree i)) (sq_nonneg _)
    have hneg_deg := mul_le_mul_of_nonpos_left hdeg_le (by linarith : -δ ≤ 0)
    have hcomb : -δ * D * ∑ i : Fin N, ‖u i‖ ^ 2 + 2 * (δ / (1 + δ)) * ∑ e : E, ‖v e‖ ^ 2 ≤
        ∑ e : E, (‖u (src e) - v e‖ ^ 2 + ‖u (tgt e) - v e‖ ^ 2) := by linarith
    have hscaled := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ 2 * β * m)
    calc lam * (∑ i : Fin N, ‖u i‖ ^ 2 + ∑ e : E, ‖v e‖ ^ 2)
        = (s - 2 * β * m * D * δ) * ∑ i : Fin N, ‖u i‖ ^ 2 +
            (4 * β * m * (δ / (1 + δ))) * ∑ e : E, ‖v e‖ ^ 2 := by rw [hid_u, hid_v]; ring
      _ = s * ∑ i : Fin N, ‖u i‖ ^ 2 + (2 * β * m) * (-δ * D * ∑ i : Fin N, ‖u i‖ ^ 2 +
            2 * (δ / (1 + δ)) * ∑ e : E, ‖v e‖ ^ 2) := by ring
      _ ≤ ∑ i : Fin N, (μ i + robdLambda (μ i)) * ‖u i‖ ^ 2 +
            2 * β * m * ∑ e : E, (‖u (src e) - v e‖ ^ 2 + ‖u (tgt e) - v e‖ ^ 2) := by
          linarith [hscaled, hs_le]

/-- Parameter bound `acordSigma G μ β m ≤ 4 * β * l` when `0 ≤ β` and `m ≤ l`. -/
theorem acordSigma_le_four_mul_of_le {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (μ : Fin N → ℝ) {β m l : ℝ} (hβ : 0 ≤ β) (hml : m ≤ l) :
    acordSigma G μ β m ≤ 4 * β * l :=
  (acordSigma_le_four_mul G μ β m).trans (by nlinarith)

/-- Parameter bound `acordMaxDegSigma G μ β m ≤ 4 * β * l` when `0 ≤ β` and `m ≤ l`. -/
theorem acordMaxDegSigma_le_four_mul_of_le {N : ℕ} [NeZero N] (G : SimpleGraph (Fin N))
    [DecidableRel G.Adj] (μ : Fin N → ℝ) {β m l : ℝ} (hβ : 0 ≤ β) (hml : m ≤ l) :
    acordMaxDegSigma G μ β m ≤ 4 * β * l :=
  (acordMaxDegSigma_le_four_mul G μ β m).trans (by nlinarith)

end JointStrongConvexity

/-! ### 2. Partial Gradient `decoupledFGradZ` and `4 * β * l`-Smoothness in `z` -/

section SecondBlockSmoothness

/-- Explicit partial gradient of `decoupledF` with respect to `z : EdgeSpace E d` at fixed `x`. -/
def decoupledFGradZ {N d r : ℕ} {E : Type*} (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ)
    (src tgt : E → Fin N) (x : AgentSpace N d) (z : EdgeSpace E d) : EdgeSpace E d :=
  WithLp.toLp 2 (fun e ↦ (2 * β) • LinearMap.adjoint (A e).toEuclideanLin
    ((A e).toEuclideanLin (2 • z e - (x (src e) + x (tgt e)))))

/-- Definitional unfolding of `decoupledFGradZ`. -/
theorem decoupledFGradZ_def {N d r : ℕ} {E : Type*} (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ)
    (src tgt : E → Fin N) (x : AgentSpace N d) (z : EdgeSpace E d) :
    decoupledFGradZ β A src tgt x z = WithLp.toLp 2 (fun e ↦
      (2 * β) • LinearMap.adjoint (A e).toEuclideanLin
        ((A e).toEuclideanLin (2 • z e - (x (src e) + x (tgt e))))) := by rfl

/-- Coordinatewise evaluation of `decoupledFGradZ` on edge `e : E`. -/
@[simp, grind =]
theorem decoupledFGradZ_apply {N d r : ℕ} {E : Type*} (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ)
    (src tgt : E → Fin N) (x : AgentSpace N d) (z : EdgeSpace E d) (e : E) :
    decoupledFGradZ β A src tgt x z e = (2 * β) • LinearMap.adjoint (A e).toEuclideanLin
      ((A e).toEuclideanLin (2 • z e - (x (src e) + x (tgt e)))) := by rfl

private lemma hasFDerivAt_edge_pair_sq {d r : ℕ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (u₁ u₂ z : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun y ↦ ‖T u₁ - T y‖ ^ 2 + ‖T u₂ - T y‖ ^ 2)
      (innerSL ℝ (2 • LinearMap.adjoint T (T (2 • z - (u₁ + u₂))))) z := by
  let L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r) := T.toContinuousLinearMap
  have hterm : ∀ u : EuclideanSpace ℝ (Fin d), HasFDerivAt (fun y ↦ ‖T u - T y‖ ^ 2)
      (innerSL ℝ (2 • LinearMap.adjoint T (T z - T u))) z := fun u ↦ by
    refine ((hasFDerivAt_const (T u) z).fun_sub L.hasFDerivAt).norm_sq.congr_fderiv ?_
    ext v; simp only [smul_apply, ContinuousLinearMap.comp_apply, zero_sub, neg_apply,
      innerSL_apply_apply, L, LinearMap.coe_toContinuousLinearMap']
    rw [two_nsmul, two_smul, inner_add_left, LinearMap.adjoint_inner_left, inner_neg_right,
      inner_sub_left, inner_sub_left]; ring
  refine ((hterm u₁).fun_add (hterm u₂)).congr_fderiv ?_
  ext v
  have hvec : 2 • LinearMap.adjoint T (T z - T u₁) + 2 • LinearMap.adjoint T (T z - T u₂) =
      2 • LinearMap.adjoint T (T (2 • z - (u₁ + u₂))) := by
    rw [← smul_add, ← map_add, ← map_sub, ← map_sub, ← map_add]
    exact congrArg (fun w ↦ 2 • LinearMap.adjoint T (T w)) (by module)
  simp only [add_apply, innerSL_apply_apply, ← inner_add_left, hvec]

private lemma norm_adjoint_comp_self_le {d r : ℕ} {l : ℝ}
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r)) (hl : 0 ≤ l)
    (hT : ∀ u, ‖T u‖ ^ 2 ≤ l * ‖u‖ ^ 2) (y : EuclideanSpace ℝ (Fin d)) :
    ‖LinearMap.adjoint T (T y)‖ ≤ l * ‖y‖ := by
  set w : EuclideanSpace ℝ (Fin d) := LinearMap.adjoint T (T y)
  by_cases hw0 : ‖w‖ = 0
  · rw [hw0]; exact mul_nonneg hl (norm_nonneg y)
  · have hin : ‖w‖ ^ 2 ≤ ‖T y‖ * ‖T w‖ :=
      (real_inner_self_eq_norm_sq w).symm.trans_le
        ((LinearMap.adjoint_inner_left T w (T y)).trans_le (real_inner_le_norm (T y) (T w)))
    have hpow : (‖w‖ ^ 2) * (‖w‖ ^ 2) ≤ (l * ‖y‖) ^ 2 * (‖w‖ ^ 2) :=
      calc (‖w‖ ^ 2) * (‖w‖ ^ 2) = (‖w‖ ^ 2) ^ 2 := (sq _).symm
        _ ≤ (‖T y‖ * ‖T w‖) ^ 2 := pow_le_pow_left₀ (sq_nonneg ‖w‖) hin 2
        _ = ‖T y‖ ^ 2 * ‖T w‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (l * ‖y‖ ^ 2) * (l * ‖w‖ ^ 2) :=
            mul_le_mul (hT y) (hT w) (sq_nonneg _) (mul_nonneg hl (sq_nonneg _))
        _ = (l * ‖y‖) ^ 2 * (‖w‖ ^ 2) := by ring
    exact (sq_le_sq₀ (norm_nonneg w) (mul_nonneg hl (norm_nonneg y))).1
      (le_of_mul_le_mul_right hpow (sq_pos_of_ne_zero hw0))

/-- General `4 * β * l`-smoothness of `z ↦ decoupledF ... (WithLp.toLp 2 (x, z))` whenever edges
have distinct endpoints, `0 ≤ β`, `0 ≤ l`, and `‖(A e).toEuclideanLin u‖ ^ 2 ≤ l * ‖u‖ ^ 2`. -/
theorem hasLipschitzGrad_snd_decoupledF_of_norm_sq_le {N d r : ℕ} {E : Type*} [Fintype E]
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) {β l : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (hA : ∀ (e : E) (u : EuclideanSpace ℝ (Fin d)), ‖(A e).toEuclideanLin u‖ ^ 2 ≤ l * ‖u‖ ^ 2)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) :
    HasLipschitzGrad (4 * β * l)
      (fun z : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)))
      (decoupledFGradZ β A src tgt x) := by
  refine ⟨by positivity, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
  · let C : ℝ := ∑ i : Fin N, (f i (x i) + (lam i / 2) * ‖x i - xPrev i‖ ^ 2)
    let φ : E → EuclideanSpace ℝ (Fin d) → ℝ := fun e y ↦
      ‖(A e).toEuclideanLin (x (src e)) - (A e).toEuclideanLin y‖ ^ 2 +
        ‖(A e).toEuclideanLin (x (tgt e)) - (A e).toEuclideanLin y‖ ^ 2
    let g_e : E → EuclideanSpace ℝ (Fin d) := fun e ↦
      2 • LinearMap.adjoint (A e).toEuclideanLin
        ((A e).toEuclideanLin (2 • z e - (x (src e) + x (tgt e))))
    have hcoord := fun e : E ↦
      (hasFDerivAt_edge_pair_sq (A e).toEuclideanLin (x (src e)) (x (tgt e)) (z e) :
        HasFDerivAt (φ e) (innerSL ℝ (g_e e)) (z e)).comp z
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : E ↦ EuclideanSpace ℝ (Fin d)) e).hasFDerivAt
    have hscaled := (hasFDerivAt_const C z).fun_add
      ((HasFDerivAt.fun_sum (u := (Finset.univ : Finset E)) fun e _ ↦ hcoord e).const_mul β)
    have hfn : (fun z' : EdgeSpace E d ↦ C + β * ∑ e ∈ (Finset.univ : Finset E),
          (φ e ∘ ⇑(PiLp.proj (𝕜 := ℝ) 2 (fun _ : E ↦ EuclideanSpace ℝ (Fin d)) e)) z') =
        fun z' : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z')) := by
      ext z'; rw [decoupledF_eq_sum_edges f lam β A hne xPrev (WithLp.toLp 2 (x, z'))]; rfl
    rw [hfn] at hscaled
    refine hscaled.congr_fderiv ?_
    ext v; rw [innerSL_apply_apply, PiLp.inner_apply]
    simp only [zero_add, smul_apply, sum_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
      innerSL_apply_apply, decoupledFGradZ_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [two_nsmul, inner_add_left, real_inner_smul_left]; ring
  · refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).1 ?_
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ ↦ ?_
    have hdiff : decoupledFGradZ β A src tgt x z₁ e - decoupledFGradZ β A src tgt x z₂ e =
        (4 * β) • LinearMap.adjoint (A e).toEuclideanLin
          ((A e).toEuclideanLin (z₁ e - z₂ e)) := by
      simp only [decoupledFGradZ_apply]; rw [← smul_sub, ← map_sub, ← map_sub]
      have harg : (2 • z₁ e - (x (src e) + x (tgt e))) - (2 • z₂ e - (x (src e) + x (tgt e))) =
          (2 : ℝ) • (z₁ e - z₂ e) := by rw [two_smul, two_smul]; module
      rw [harg, map_smul, map_smul, smul_smul]; exact congrArg (· • _) (by ring)
    have hle : ‖(decoupledFGradZ β A src tgt x z₁ - decoupledFGradZ β A src tgt x z₂) e‖ ≤
        (4 * β * l) * ‖(z₁ - z₂) e‖ := by
      change ‖decoupledFGradZ β A src tgt x z₁ e - decoupledFGradZ β A src tgt x z₂ e‖ ≤
        ((4 * β) * l) * ‖z₁ e - z₂ e‖
      rw [hdiff, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 4 * β), mul_assoc (4 * β) l]
      exact mul_le_mul_of_nonneg_left
        (norm_adjoint_comp_self_le (A e).toEuclideanLin hl (hA e) (z₁ e - z₂ e)) (by positivity)
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) (norm_nonneg _))).2 hle

/-- Orientation-indexed `4 * β * l`-smoothness of `decoupledF` in `z` under
`IsDissimilarityMatrix m l (A e)`. -/
theorem hasLipschitzGrad_snd_decoupledF {N d r : ℕ} {E : Type*} [Fintype E]
    {G : SimpleGraph (Fin N)} {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) {β m l : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) :
    HasLipschitzGrad (4 * β * l)
      (fun z : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)))
      (decoupledFGradZ β A src tgt x) :=
  hasLipschitzGrad_snd_decoupledF_of_norm_sq_le f lam horient.src_ne_tgt hβ hl
    (fun e u ↦ (hA e).norm_sq_le u) xPrev x

/-- On any graph with `[Nonempty E]`, `0 ≤ l` is automatic from `IsDissimilarityMatrix`, giving
`HasLipschitzGrad (4 * β * l)` without an explicit `0 ≤ l` hypothesis. -/
theorem hasLipschitzGrad_snd_decoupledF_of_nonempty {N d r : ℕ} {E : Type*} [Fintype E]
    [Nonempty E] {G : SimpleGraph (Fin N)} {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) {β m l : ℝ} {A : E → Matrix (Fin r) (Fin d) ℝ} (hβ : 0 ≤ β)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (x : AgentSpace N d) :
    HasLipschitzGrad (4 * β * l)
      (fun z : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)))
      (decoupledFGradZ β A src tgt x) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  exact hasLipschitzGrad_snd_decoupledF horient f lam hβ (hA e₀).l_pos.le hA xPrev x

/-- Whenever `E` is nonempty and `0 < d`, any joint strong-convexity constant `σ` of `decoupledF`
satisfies `σ ≤ 4 * β * l`. -/
theorem sigma_le_four_mul_of_nonempty {N d r : ℕ} [NeZero d] {E : Type*} [Fintype E] [Nonempty E]
    {G : SimpleGraph (Fin N)} {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {lam : Fin N → ℝ} {β m l σ : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
    (hβ : 0 ≤ β) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ (decoupledF f lam β A src tgt xPrev)) :
    σ ≤ 4 * β * l := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have : Nontrivial (EdgeSpace E d) := ⟨0, WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 (fun _ ↦ 1)), by
    intro h; have heval := congrArg (fun z : EdgeSpace E d ↦ z e₀ 0) h; norm_num at heval⟩
  exact Optimization.sigma_le_lip_of_nontrivial hconv
    (hasLipschitzGrad_snd_decoupledF_of_nonempty horient f lam hβ hA xPrev 0)

end SecondBlockSmoothness

/-! ### 3. Separable Agent Update and Closed-Form Edge Midpoint Update -/

section BlockUpdates

variable {N d r : ℕ} {E : Type*} [Fintype E]

/-- Separability of the `x`-block minimization: `xNext` globally minimizes `decoupledF` at fixed
`z` if and only if each coordinate `xNext i` globally minimizes `localAgentObj`. -/
theorem isMinOn_fst_decoupledF_iff_forall_localAgentObj
    (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ) (β : ℝ)
    (A : E → Matrix (Fin r) (Fin d) ℝ) (src tgt : E → Fin N)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (z : EdgeSpace E d) (xNext : AgentSpace N d) :
    IsMinOn (fun x : AgentSpace N d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)))
        Set.univ xNext ↔
      ∀ i : Fin N,
        IsMinOn (localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) i) Set.univ (xNext i) := by
  constructor
  · intro hmin i y _
    change localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) i (xNext i) ≤
      localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) i y
    let x' : AgentSpace N d := WithLp.toLp 2 (Function.update xNext.ofLp i y)
    have hle : decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (xNext, z)) ≤
        decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x', z)) := hmin (mem_univ x')
    simp only [decoupledF_toLp] at hle
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase (Finset.univ : Finset (Fin N))
        (fun j ↦ localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) j (x' j))
        (Finset.mem_univ i)] at hle
    have hrest : ∑ j ∈ Finset.univ.erase i,
        localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) j (x' j) =
      ∑ j ∈ Finset.univ.erase i,
        localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) j (xNext j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        change localAgentObj f lam β A src tgt xPrev (fun e ↦ z e) j
          (Function.update xNext.ofLp i y j) = _
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    have hi : x' i = y := Function.update_self i y xNext.ofLp
    rw [hrest, hi] at hle; linarith
  · intro hmin x _
    change decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (xNext, z)) ≤
      decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z))
    simp only [decoupledF_toLp]; exact Finset.sum_le_sum fun i _ ↦ hmin i (mem_univ (x i))

/-- Along `IsAcordRoundIteratesFrom`, at step `k` every agent `i` locally minimizes
`localAgentObj` given `zSeq k`. -/
theorem isMinOn_localAgentObj_of_isAcordRoundIteratesFrom
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β : ℝ}
    {A : E → Matrix (Fin r) (Fin d) ℝ} {src tgt : E → Fin N}
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)} {xInit : AgentSpace N d} {zInit : EdgeSpace E d}
    {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d}
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (k : ℕ) (i : Fin N) :
    IsMinOn (localAgentObj f (fun j ↦ robdLambda (μ j)) β A src tgt xPrev (fun e ↦ zSeq k e) i)
      Set.univ (xSeq (k + 1) i) :=
  (isMinOn_fst_decoupledF_iff_forall_localAgentObj f (fun j ↦ robdLambda (μ j)) β A src tgt
    xPrev (zSeq k) (xSeq (k + 1))).1 ((isAcordRoundIteratesFrom_iff.1 hiter).2.2.isMinOn_fst k) i

private lemma parallelogram_midpoint_lin_sq
    (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r))
    (u v z : EuclideanSpace ℝ (Fin d)) :
    ‖T u - T z‖ ^ 2 + ‖T v - T z‖ ^ 2 =
      (‖T u - T ((1 / 2 : ℝ) • (u + v))‖ ^ 2 + ‖T v - T ((1 / 2 : ℝ) • (u + v))‖ ^ 2) +
        2 * ‖T (z - (1 / 2 : ℝ) • (u + v))‖ ^ 2 := by
  let p : EuclideanSpace ℝ (Fin r) := (1 / 2 : ℝ) • (T u - T v)
  let q : EuclideanSpace ℝ (Fin r) := T ((1 / 2 : ℝ) • (u + v) - z)
  have hu : T u - T z = p + q := by simp only [p, q, map_sub, map_smul, map_add]; module
  have hv : T v - T z = q - p := by simp only [p, q, map_sub, map_smul, map_add]; module
  have hum : T u - T ((1 / 2 : ℝ) • (u + v)) = p := by simp only [p, map_smul, map_add]; module
  have hvm : T v - T ((1 / 2 : ℝ) • (u + v)) = -p := by simp only [p, map_smul, map_add]; module
  have hq : ‖q‖ = ‖T (z - (1 / 2 : ℝ) • (u + v))‖ := by
    dsimp only [q]
    rw [show (1 / 2 : ℝ) • (u + v) - z = -(z - (1 / 2 : ℝ) • (u + v)) by abel, map_neg, norm_neg]
  rw [hu, hv, hum, hvm, norm_neg, ← hq, norm_add_sq_real, norm_sub_sq_real, real_inner_comm p q]
  ring

/-- Exact quadratic excess identity for the `z`-slice of `decoupledF` around the edgewise midpoint
`e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e))`. -/
theorem decoupledF_sub_midpoint_eq (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ) (lam : Fin N → ℝ)
    (β : ℝ) (A : E → Matrix (Fin r) (Fin d) ℝ) {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) (z : EdgeSpace E d) :
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)) -
      decoupledF f lam β A src tgt xPrev
        (WithLp.toLp 2 (x, WithLp.toLp 2 (fun e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e))))) =
      2 * β * ∑ e : E,
        ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 := by
  rw [decoupledF_eq_sum_edges f lam β A hne xPrev (WithLp.toLp 2 (x, z)),
    decoupledF_eq_sum_edges f lam β A hne xPrev]
  simp only [WithLp.toLp_fst, WithLp.toLp_snd]
  simp_rw [parallelogram_midpoint_lin_sq (A _).toEuclideanLin (x (src _)) (x (tgt _)) (z _)]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- For `0 ≤ β`, the edgewise midpoint globally minimizes
`z ↦ decoupledF ... (WithLp.toLp 2 (x, z))`. -/
theorem isMinOn_snd_decoupledF_midpoint (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) {β : ℝ} (hβ : 0 ≤ β) (A : E → Matrix (Fin r) (Fin d) ℝ)
    {src tgt : E → Fin N} (hne : ∀ e, src e ≠ tgt e)
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (x : AgentSpace N d) :
    IsMinOn (fun z : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)))
      Set.univ (WithLp.toLp 2 (fun e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e)))) := by
  intro z _
  change decoupledF f lam β A src tgt xPrev
      (WithLp.toLp 2 (x, WithLp.toLp 2 (fun e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e))))) ≤
    decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z))
  have hsub := decoupledF_sub_midpoint_eq f lam β A hne xPrev x z
  have hnn : 0 ≤ 2 * β * ∑ e : E,
      ‖(A e).toEuclideanLin (z e - (1 / 2 : ℝ) • (x (src e) + x (tgt e)))‖ ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  linarith

/-- Under `0 < β` and `IsDissimilarityMatrix`, `z` minimizes the `z`-block of `decoupledF` at `x`
if and only if `z e = (1 / 2 : ℝ) • (x (src e) + x (tgt e))` for every edge `e : E`. -/
theorem isMinOn_snd_decoupledF_iff_eq_midpoint {G : SimpleGraph (Fin N)} {src tgt : E → Fin N}
    (horient : G.IsGraphOrientation src tgt) (f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ)
    (lam : Fin N → ℝ) {β m l : ℝ} (hβ : 0 < β) {A : E → Matrix (Fin r) (Fin d) ℝ}
    (hA : ∀ e, IsDissimilarityMatrix m l (A e)) (xPrev : Fin N → EuclideanSpace ℝ (Fin d))
    (x : AgentSpace N d) (z : EdgeSpace E d) :
    IsMinOn (fun z' : EdgeSpace E d ↦ decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z')))
        Set.univ z ↔
      ∀ e : E, z e = (1 / 2 : ℝ) • (x (src e) + x (tgt e)) := by
  let zMid : EdgeSpace E d := WithLp.toLp 2 (fun e ↦ (1 / 2 : ℝ) • (x (src e) + x (tgt e)))
  constructor
  · intro hmin e
    have hle : decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, z)) ≤
        decoupledF f lam β A src tgt xPrev (WithLp.toLp 2 (x, zMid)) := hmin (mem_univ zMid)
    have hsub := decoupledF_sub_midpoint_eq f lam β A horient.src_ne_tgt xPrev x z
    have hsum_zero : ∑ e' : E,
        ‖(A e').toEuclideanLin (z e' - (1 / 2 : ℝ) • (x (src e') + x (tgt e')))‖ ^ 2 = 0 :=
      le_antisymm (le_of_mul_le_mul_left (a := 2 * β) (by linarith) (by positivity))
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum_zero e
      (Finset.mem_univ e)
    exact sub_eq_zero.1 ((hA e).injective
      ((norm_eq_zero.1 (sq_eq_zero_iff.1 hterm)).trans (map_zero _).symm))
  · intro hz
    rw [show z = zMid from WithLp.ofLp_injective 2 (funext hz)]
    exact isMinOn_snd_decoupledF_midpoint f lam hβ.le A horient.src_ne_tgt xPrev x

/-- Along `IsAcordRoundIteratesFrom` with `0 < β` and `IsDissimilarityMatrix`, `zSeq (k + 1) e` is
the exact edge midpoint `(1 / 2 : ℝ) • (xSeq (k + 1) (src e) + xSeq (k + 1) (tgt e))`. -/
theorem snd_eq_midpoint_of_isAcordRoundIteratesFrom {G : SimpleGraph (Fin N)}
    {src tgt : E → Fin N} (horient : G.IsGraphOrientation src tgt)
    {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l : ℝ} (hβ : 0 < β)
    {A : E → Matrix (Fin r) (Fin d) ℝ} (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {xPrev : Fin N → EuclideanSpace ℝ (Fin d)} {xInit : AgentSpace N d} {zInit : EdgeSpace E d}
    {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d}
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (k : ℕ) (e : E) :
    zSeq (k + 1) e = (1 / 2 : ℝ) • (xSeq (k + 1) (src e) + xSeq (k + 1) (tgt e)) :=
  (isMinOn_snd_decoupledF_iff_eq_midpoint horient f (fun i ↦ robdLambda (μ i)) hβ hA xPrev
    (xSeq (k + 1)) (zSeq (k + 1))).1 ((isAcordRoundIteratesFrom_iff.1 hiter).2.2.isMinOn_snd k) e

end BlockUpdates

/-! ### 4. Geometric Objective Contraction, Action Error Bounds, and Convergence of ACORD -/

section GeometricConvergence

variable {N d r : ℕ} {E : Type*} [Fintype E] {G : SimpleGraph (Fin N)} {src tgt : E → Fin N}
  {f : Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ : Fin N → ℝ} {β m l σ : ℝ}
  {A : E → Matrix (Fin r) (Fin d) ℝ} {xPrev : Fin N → EuclideanSpace ℝ (Fin d)}
  {xInit : AgentSpace N d} {zInit : EdgeSpace E d}
  {xSeq : ℕ → AgentSpace N d} {zSeq : ℕ → EdgeSpace E d}
  {wStar : WithLp 2 (AgentSpace N d × EdgeSpace E d)}

/-- Existence and uniqueness of the global joint minimizer `wStar` of `decoupledF` whenever
`decoupledF` is `σ`-strongly convex with `0 < σ`. -/
theorem existsUnique_isMinOn_decoupledF {lam : Fin N → ℝ} (hσ : 0 < σ)
    (hconv : StrongConvexOn Set.univ σ (decoupledF f lam β A src tgt xPrev)) :
    ∃! wStar : WithLp 2 (AgentSpace N d × EdgeSpace E d),
      IsMinOn (decoupledF f lam β A src tgt xPrev) Set.univ wStar := by
  have : FiniteDimensional ℝ (AgentSpace N d) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  have : FiniteDimensional ℝ (EdgeSpace E d) :=
    (WithLp.linearEquiv 2 ℝ (E → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  exact Optimization.existsUnique_isMinOn_prod_of_strongConvexOn hσ hconv

/-- Existence of per-round ACORD alternating-minimization iterates from any `(xInit, zInit)`
whenever `decoupledF` is `σ`-strongly convex with `0 < σ`. -/
theorem exists_isAcordRoundIteratesFrom (hσ : 0 < σ)
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (xInit : AgentSpace N d) (zInit : EdgeSpace E d) :
    ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d),
      IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq := by
  have : FiniteDimensional ℝ (AgentSpace N d) :=
    (WithLp.linearEquiv 2 ℝ (Fin N → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  have : FiniteDimensional ℝ (EdgeSpace E d) :=
    (WithLp.linearEquiv 2 ℝ (E → EuclideanSpace ℝ (Fin d))).symm.finiteDimensional
  obtain ⟨xSeq, zSeq, h⟩ :=
    Optimization.exists_isBlockAltMinSeq_of_strongConvexOn hσ hconv xInit zInit
  exact ⟨xSeq, zSeq, isAcordRoundIteratesFrom_iff.2 h⟩

/-- Existence of `(0, 0)`-initialized ACORD alternating-minimization iterates whenever
`decoupledF` is `σ`-strongly convex with `0 < σ`. -/
theorem exists_isAcordRoundIterates (hσ : 0 < σ)
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev)) :
    ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d),
      IsAcordRoundIterates f μ β A src tgt xPrev xSeq zSeq := by
  obtain ⟨xSeq, zSeq, h⟩ := exists_isAcordRoundIteratesFrom hσ hconv 0 0
  exact ⟨xSeq, zSeq, isAcordRoundIterates_iff.2 (isAcordRoundIteratesFrom_iff.1 h)⟩

/-- Unconditional existence of ACORD alternating-minimization iterates from any `(xInit, zInit)`
on **every** finite simple graph `G` without regularity or spectral-gap assumptions. -/
theorem exists_isAcordRoundIteratesFrom_maxDeg [NeZero N] (horient : G.IsGraphOrientation src tgt)
    (hf : ∀ i, StrongConvexOn Set.univ (μ i) (f i)) (hμ : ∀ i, 0 < μ i) (hβ : 0 < β)
    (hm : 0 < m) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (xPrev : Fin N → EuclideanSpace ℝ (Fin d)) (xInit : AgentSpace N d) (zInit : EdgeSpace E d) :
    ∃ (xSeq : ℕ → AgentSpace N d) (zSeq : ℕ → EdgeSpace E d),
      IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq := by
  classical
  exact exists_isAcordRoundIteratesFrom (acordMaxDegSigma_pos G hμ hβ hm)
    (strongConvexOn_decoupledF_acordMaxDegSigma horient hf hμ hβ hm hA xPrev) xInit zInit

private lemma l_pos_of_sigma_le_four_mul (hσ : 0 < σ) (hσL : σ ≤ 4 * β * l) (hβ : 0 < β) :
    0 < l := pos_of_mul_pos_right (show 0 < (4 * β) * l by linarith) (by positivity)

/-- Geometric objective contraction with exponent `k` for all `k : ℕ` along ACORD alternating
minimization with nonsmooth hitting costs. -/
theorem decoupledF_acord_sub_le_pow (horient : G.IsGraphOrientation src tgt)
    (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) (hσ : 0 < σ) (hσL : σ ≤ 4 * β * l)
    (hβ : 0 < β) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq) (k : ℕ) :
    decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (WithLp.toLp 2 (xSeq k, zSeq k)) -
      decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev w ≤
      (1 - σ / (4 * β * l)) ^ k *
        (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev
            (WithLp.toLp 2 (xInit, zInit)) -
          decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev w) := by
  have hl : 0 ≤ l := (l_pos_of_sigma_le_four_mul hσ hσL hβ).le
  obtain ⟨hx0, hz0, hseq⟩ := isAcordRoundIteratesFrom_iff.1 hiter
  simpa only [Optimization.blockAltMinFull_apply, hx0, hz0] using hseq.sub_full_le_pow_mul w hσ
    hσL hconv (hasLipschitzGrad_snd_decoupledF horient f (fun i ↦ robdLambda (μ i)) hβ.le hl hA
      xPrev) k

/-- Geometric objective contraction `(1 - σ / (4 * β * l)) ^ (k - 1)` for `1 ≤ k` along ACORD
alternating minimization with nonsmooth hitting costs. -/
theorem decoupledF_acord_sub_le_pow_pred (horient : G.IsGraphOrientation src tgt)
    (w : WithLp 2 (AgentSpace N d × EdgeSpace E d)) (hσ : 0 < σ) (hσL : σ ≤ 4 * β * l)
    (hβ : 0 < β) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    {k : ℕ} (hk : 1 ≤ k) :
    decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (WithLp.toLp 2 (xSeq k, zSeq k)) -
      decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev w ≤
      (1 - σ / (4 * β * l)) ^ (k - 1) *
        (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev
            (WithLp.toLp 2 (xInit, zInit)) -
          decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev w) := by
  have hl : 0 ≤ l := (l_pos_of_sigma_le_four_mul hσ hσL hβ).le
  obtain ⟨hx0, hz0, hseq⟩ := isAcordRoundIteratesFrom_iff.1 hiter
  simpa only [Optimization.blockAltMinFull_apply, hx0, hz0] using hseq.sub_full_le_pow_pred_mul w
    hσ hσL hconv (hasLipschitzGrad_snd_decoupledF horient f (fun i ↦ robdLambda (μ i)) hβ.le hl hA
      xPrev) hk

/-- Squared action-space distance decay `(2 / σ) * (1 - σ / (4 * β * l)) ^ (k - 1) * Δ₀` for
`1 ≤ k` along ACORD alternating minimization. -/
theorem norm_acord_fst_sub_sq_le (horient : G.IsGraphOrientation src tgt) (hσ : 0 < σ)
    (hσL : σ ≤ 4 * β * l) (hβ : 0 < β) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖xSeq k - wStar.fst‖ ^ 2 ≤ (2 / σ) * (1 - σ / (4 * β * l)) ^ (k - 1) *
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (WithLp.toLp 2 (xInit, zInit)) -
        decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev wStar) := by
  have hl : 0 ≤ l := (l_pos_of_sigma_le_four_mul hσ hσL hβ).le
  obtain ⟨hx0, hz0, hseq⟩ := isAcordRoundIteratesFrom_iff.1 hiter
  have hle := hseq.norm_fst_sub_sq_le_pow_pred_mul hσ hσL hconv
    (hasLipschitzGrad_snd_decoupledF horient f (fun i ↦ robdLambda (μ i)) hβ.le hl hA xPrev)
    hstar hk
  simpa only [Optimization.blockAltMinFull_apply, hx0, hz0] using hle

/-- Gradient-based action distance error bound for `1 ≤ k`:
`‖xSeq k - wStar.fst‖ ≤ √(8 * β * l * (1 - σ / (4 * β * l)) ^ (k - 1) * Δ₀) / σ`. -/
theorem norm_acord_fst_sub_le (horient : G.IsGraphOrientation src tgt) (hσ : 0 < σ)
    (hσL : σ ≤ 4 * β * l) (hβ : 0 < β) (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖xSeq k - wStar.fst‖ ≤ Real.sqrt (8 * β * l * (1 - σ / (4 * β * l)) ^ (k - 1) *
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev (WithLp.toLp 2 (xInit, zInit)) -
        decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev wStar)) / σ := by
  have hl : 0 ≤ l := (l_pos_of_sigma_le_four_mul hσ hσL hβ).le
  obtain ⟨hx0, hz0, hseq⟩ := isAcordRoundIteratesFrom_iff.1 hiter
  have hle := hseq.norm_fst_sub_le_sqrt_div hσ hσL hconv
    (hasLipschitzGrad_snd_decoupledF horient f (fun i ↦ robdLambda (μ i)) hβ.le hl hA xPrev)
    hstar hk
  rw [Optimization.blockAltMinFull_apply, hx0, hz0] at hle
  rwa [show 2 * (4 * β * l) = 8 * β * l by ring] at hle

private lemma exists_hasLipschitzGrad_snd_decoupledF (horient : G.IsGraphOrientation src tgt)
    (hβ : 0 ≤ β) (hA : ∀ e, IsDissimilarityMatrix m l (A e)) :
    ∃ L : ℝ, ∀ x : AgentSpace N d, HasLipschitzGrad L
      (fun z : EdgeSpace E d ↦ decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev
        (WithLp.toLp 2 (x, z)))
      (decoupledFGradZ β A src tgt x) := by
  rcases isEmpty_or_nonempty E with hE | hne
  · refine ⟨4 * β * 0, fun x ↦ hasLipschitzGrad_snd_decoupledF_of_norm_sq_le f
      (fun i ↦ robdLambda (μ i)) horient.src_ne_tgt hβ le_rfl (fun e ↦ hE.elim e) xPrev x⟩
  · obtain ⟨e₀⟩ := hne
    exact ⟨4 * β * l, hasLipschitzGrad_snd_decoupledF horient f (fun i ↦ robdLambda (μ i)) hβ
      (hA e₀).l_pos.le hA xPrev⟩

/-- Unconditional asymptotic convergence `xSeq k → wStar.fst` as `k → ∞` for any `0 < σ` and
`StrongConvexOn Set.univ σ (decoupledF ...)` (covering both empty and nonempty edge sets). -/
theorem tendsto_acord_fst (horient : G.IsGraphOrientation src tgt) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar) :
    Tendsto xSeq atTop (𝓝 wStar.fst) := by
  obtain ⟨L, hL⟩ := exists_hasLipschitzGrad_snd_decoupledF (f := f) (μ := μ) (xPrev := xPrev)
    horient hβ hA
  exact (isAcordRoundIteratesFrom_iff.1 hiter).2.2.tendsto_fst hσ hconv hL hstar

/-- Unconditional asymptotic convergence `zSeq k → wStar.snd` as `k → ∞` for any `0 < σ` and
`StrongConvexOn Set.univ σ (decoupledF ...)`. -/
theorem tendsto_acord_snd (horient : G.IsGraphOrientation src tgt) (hσ : 0 < σ) (hβ : 0 ≤ β)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    (hconv : StrongConvexOn Set.univ σ
      (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev))
    (hiter : IsAcordRoundIteratesFrom f μ β A src tgt xPrev xInit zInit xSeq zSeq)
    (hstar : IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) β A src tgt xPrev) Set.univ wStar) :
    Tendsto zSeq atTop (𝓝 wStar.snd) := by
  obtain ⟨L, hL⟩ := exists_hasLipschitzGrad_snd_decoupledF (f := f) (μ := μ) (xPrev := xPrev)
    horient hβ hA
  exact (isAcordRoundIteratesFrom_iff.1 hiter).2.2.tendsto_snd hσ hconv hL hstar

end GeometricConvergence

/-! ### 5. Nonsmooth Irregular-Graph Witness on the Path Graph `P₃` -/

section NonVacuityWitness

private def pathThreeGraph : SimpleGraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide⟩
  loopless := ⟨fun u ↦ by fin_cases u <;> decide⟩

private instance : DecidableRel pathThreeGraph.Adj := fun u v ↦ by
  unfold pathThreeGraph; infer_instance

private lemma isGraphOrientation_pathThreeGraph :
    pathThreeGraph.IsGraphOrientation (![0, 1] : Fin 2 → Fin 3) (![1, 2] : Fin 2 → Fin 3) := by
  refine ⟨fun e ↦ by fin_cases e <;> decide,
    fun e₁ e₂ he ↦ by fin_cases e₁ <;> fin_cases e₂ <;> revert he <;> decide, fun u v huv ↦ ?_⟩
  fin_cases u <;> fin_cases v <;> first
    | exact absurd huv (by decide)
    | exact ⟨0, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨0, Or.inr ⟨rfl, rfl⟩⟩
    | exact ⟨1, Or.inl ⟨rfl, rfl⟩⟩
    | exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩

private lemma not_differentiableAt_norm_fin2_zero :
    ¬ DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖) 0 := by
  intro hd
  let L : ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun t ↦ WithLp.toLp 2 ![t, 0]
      map_add' := fun a b ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> simp)
      map_smul' := fun c a ↦ WithLp.ofLp_injective 2 (funext fun i ↦ by fin_cases i <;> simp) }
  have h0 : L.toContinuousLinearMap 0 = 0 := map_zero _
  have hpath : DifferentiableAt ℝ (fun t : ℝ ↦ ‖WithLp.toLp 2 (![t, 0] : Fin 2 → ℝ)‖) 0 :=
    (h0 ▸ hd).comp 0 L.toContinuousLinearMap.differentiableAt
  have habs : (fun t : ℝ ↦ ‖WithLp.toLp 2 (![t, 0] : Fin 2 → ℝ)‖) = fun t : ℝ ↦ |t| := by
    ext t
    have hsq : ‖WithLp.toLp 2 (![t, 0] : Fin 2 → ℝ)‖ ^ 2 = t ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  rw [habs] at hpath
  have h1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|)) (𝓝[>] 0) (𝓝 1) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
      simp only [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_of_pos ht, inv_mul_cancel₀ ht.ne']
  have hneg1 : Tendsto (fun t : ℝ ↦ t⁻¹ • (|(0 : ℝ) + t| - |(0 : ℝ)|)) (𝓝[<] 0) (𝓝 (-1)) :=
    tendsto_const_nhds.congr' <| by
      filter_upwards [self_mem_nhdsWithin] with t (ht : t < 0)
      simp only [zero_add, abs_zero, sub_zero, smul_eq_mul, abs_of_neg ht, mul_neg,
        inv_mul_cancel₀ ht.ne]
  linarith [tendsto_nhds_unique hpath.hasDerivAt.tendsto_slope_zero_right h1,
    tendsto_nhds_unique hpath.hasDerivAt.tendsto_slope_zero_left hneg1]

/-- Non-vacuity witness on the irregular `3`-vertex path graph `P₃` (`d_0 = 1 ≠ 2 = d_1`) with
**nonsmooth** hitting costs `f i y = ‖y‖ + (μ i / 2) * ‖y - v i‖ ^ 2`, heterogeneous curvatures
`μ = ![1, 2, 4]`, and rectangular `3 × 2` dissimilarity matrices (`m = 1, l = 4`). -/
theorem acord_altMin_nonsmooth_p3_witness :
    let src : Fin 2 → Fin 3 := ![0, 1]
    let tgt : Fin 2 → Fin 3 := ![1, 2]
    let μ : Fin 3 → ℝ := ![1, 2, 4]
    let A : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ :=
      fun _ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]]
    let f : Fin 3 → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun i y ↦ ‖y‖ + (μ i / 2) * ‖y - WithLp.toLp 2 ![(i.val : ℝ), 1]‖ ^ 2
    let xPrev : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    ∃ (G : SimpleGraph (Fin 3)) (_ : DecidableRel G.Adj),
      G.IsGraphOrientation src tgt ∧ (¬ ∃ D : ℕ, G.IsRegularOfDegree D) ∧
      ¬ DifferentiableAt ℝ (f 0) 0 ∧ 0 < acordMaxDegSigma G μ 1 1 ∧
      acordMaxDegSigma G μ 1 1 ≤ 16 ∧
      StrongConvexOn Set.univ (acordMaxDegSigma G μ 1 1)
        (decoupledF f (fun i ↦ robdLambda (μ i)) 1 A src tgt xPrev) ∧
      (∀ x : AgentSpace 3 2, HasLipschitzGrad 16
        (fun z : EdgeSpace (Fin 2) 2 ↦
          decoupledF f (fun i ↦ robdLambda (μ i)) 1 A src tgt xPrev (WithLp.toLp 2 (x, z)))
        (decoupledFGradZ 1 A src tgt x)) ∧
      ∃ (wStar : WithLp 2 (AgentSpace 3 2 × EdgeSpace (Fin 2) 2))
        (xSeq : ℕ → AgentSpace 3 2) (zSeq : ℕ → EdgeSpace (Fin 2) 2),
        IsMinOn (decoupledF f (fun i ↦ robdLambda (μ i)) 1 A src tgt xPrev) Set.univ wStar ∧
        IsAcordRoundIterates f μ 1 A src tgt xPrev xSeq zSeq ∧
        (∀ (k : ℕ) (e : Fin 2),
          zSeq (k + 1) e = (1 / 2 : ℝ) • (xSeq (k + 1) (src e) + xSeq (k + 1) (tgt e))) ∧
        Tendsto xSeq atTop (𝓝 wStar.fst) := by
  intro src tgt μ A f xPrev
  refine ⟨pathThreeGraph, inferInstance, isGraphOrientation_pathThreeGraph, ?_, ?_, ?_⟩
  · rintro ⟨D, hD⟩
    have h0 : pathThreeGraph.degree 0 = 1 := by decide
    have h1 : pathThreeGraph.degree 1 = 2 := by decide
    have := (hD 0).symm.trans h0; have := (hD 1).symm.trans h1; omega
  · intro hd
    let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![((0 : Fin 3).val : ℝ), 1]
    have hq : DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (μ 0 / 2) * ‖y - v₀‖ ^ 2) 0 :=
      (((differentiableAt_id.sub (differentiableAt_const v₀)).norm_sq ℝ).const_mul (μ 0 / 2))
    have hsub := hd.fun_sub hq
    have hnorm_eq : (fun y : EuclideanSpace ℝ (Fin 2) ↦
        f 0 y - (μ 0 / 2) * ‖y - v₀‖ ^ 2) = fun y ↦ ‖y‖ := by ext y; dsimp only [f, v₀]; ring
    rw [hnorm_eq] at hsub; exact not_differentiableAt_norm_fin2_zero hsub
  · have horient := isGraphOrientation_pathThreeGraph
    have hμ : ∀ i : Fin 3, 0 < μ i := fun i ↦ by fin_cases i <;> norm_num [μ]
    have hf_sc : ∀ i : Fin 3, StrongConvexOn Set.univ (μ i) (f i) := fun i ↦ by
      refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      dsimp only [f]
      let c := WithLp.toLp 2 ![(i.val : ℝ), 1]
      have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := (norm_add_le _ _).trans
        (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])
      have h1 : a • x + b • y - c = a • (x - c) + b • (y - c) := by
        calc a • x + b • y - c = a • x + b • y - (a + b) • c := by rw [hab, one_smul]
          _ = a • (x - c) + b • (y - c) := by rw [add_smul]; module
      have h2 : (x - c) - (y - c) = x - y := by abel
      simp only [smul_eq_mul]
      rw [h1, norm_smul_add_smul_sq_aux (x - c) (y - c) hab, h2]; linarith
    have hA : ∀ e : Fin 2, IsDissimilarityMatrix 1 4 (A e) :=
      fun _ ↦ isDissimilarityMatrix_rect_witness
    have hσ : 0 < acordMaxDegSigma pathThreeGraph μ 1 1 :=
      acordMaxDegSigma_pos pathThreeGraph hμ zero_lt_one zero_lt_one
    have hσ16 : acordMaxDegSigma pathThreeGraph μ 1 1 ≤ 16 := by
      linarith [acordMaxDegSigma_le_four_mul_of_le pathThreeGraph μ zero_le_one
        (by norm_num : (1 : ℝ) ≤ 4)]
    have hconv := strongConvexOn_decoupledF_acordMaxDegSigma horient hf_sc hμ zero_lt_one
      zero_lt_one hA xPrev
    have hsmooth : ∀ x : AgentSpace 3 2, HasLipschitzGrad 16
        (fun z : EdgeSpace (Fin 2) 2 ↦
          decoupledF f (fun i ↦ robdLambda (μ i)) 1 A src tgt xPrev (WithLp.toLp 2 (x, z)))
        (decoupledFGradZ 1 A src tgt x) := fun x ↦ by
      have hs := hasLipschitzGrad_snd_decoupledF_of_nonempty horient f (fun i ↦ robdLambda (μ i))
        zero_le_one hA xPrev x
      rwa [show (4 : ℝ) * 1 * 4 = 16 by norm_num] at hs
    obtain ⟨wStar, hstar, _⟩ := existsUnique_isMinOn_decoupledF hσ hconv
    obtain ⟨xSeq, zSeq, hiter⟩ := exists_isAcordRoundIterates hσ hconv
    have hiter0 : IsAcordRoundIteratesFrom f μ 1 A src tgt xPrev 0 0 xSeq zSeq :=
      isAcordRoundIteratesFrom_iff.2 (isAcordRoundIterates_iff.1 hiter)
    exact ⟨hσ, hσ16, hconv, hsmooth, wStar, xSeq, zSeq, hstar, hiter,
      snd_eq_midpoint_of_isAcordRoundIteratesFrom horient zero_lt_one hA hiter0,
      tendsto_acord_fst horient hσ zero_le_one hA hconv hiter0 hstar⟩

end NonVacuityWitness

end Papers.arxiv_2411_08355

end

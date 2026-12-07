module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neelkamal Bhuyan, Debankur Mukherjee, Adam
   Wierman, "Optimal Decentralized Smoothed Online Convex Optimization", arXiv:2411.08355 (v2),
   https://arxiv.org/abs/2411.08355. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08355.MpcDescent

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Uniform-in-Horizon MPC Perturbation Decay and Suboptimality of LPC (Corollary 3.7)

This module formalizes the discrete maximum principle and uniform-in-horizon perturbation-decay
bound for full-component Model Predictive Control `MPC(k)`, and Corollary 3.7 of Lin et al.
(2022) as cited in Section 4 of:

* Neelkamal Bhuyan, Debankur Mukherjee, and Adam Wierman, *Optimal Decentralized Smoothed Online
  Convex Optimization*, arXiv:2411.08355v2.

## Main declarations

* `norm_mpcWindow_min_sub_opt_step`, `sq_contraction_add_le`: single-step discrete maximum
  principle bound for `mpcWindowObj` minimizers and quadratic contraction inequality.
* `mpcCrCoeff`, `mpcCrCoeff_def`, `mpcCrCoeff_nonneg`, `mpcCrCoeff_pos`: prefactor in the
  uniform-in-`T` `MPC(k)` competitive-ratio upper bound.
* `mpc_uniform_cr_le`: uniform-in-`T` competitive-ratio upper bound
  `1 + mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k)` for `MPC(k)` (`1 ≤ k`) on
  `μ`-strongly convex `L_f`-smooth instances.
* `corr_lpc_sub_opt`: faithful uniform-in-horizon Corollary 3.7 comparison (`∃ K₀ R₀`
  independent of `T`, `Δ = G.maxDegree`, `2 ≤ Δ`, `HasLipschitzGrad Lf`) proved strictly under
  standard Lean axioms.
* `corr_lpc_sub_opt_hyp_witness`: joint non-vacuity witness instantiating the graph and
  rectangular dissimilarity hypotheses on `cycleGraph 3`.

## Source correspondence

From `main.tex` (`arXiv:2411.08355v2`):

* Section 4 (`main.tex:300, 308-310`, Corollary 4.1):
  `mpc_uniform_cr_le`, `corr_lpc_sub_opt`.

## Formalization Notes

* `corr_lpc_sub_opt` formalizes the literal fixed-graph asymptotic comparison quoted in
  Corollary 4.1 (`main.tex:308-310`, stationary graph `G` fixed), choosing
  `R₀` large enough so `r ≥ N` collapses `LPC(k, r)` to `MPC(k)` via
  `isLpcSeq_iff_isMpcSeq_of_le`. Genuine `N`-independent exponential spatial decay in `r` for the
  strict sub-diameter regime `r < diam(G)` is proved separately in
  `Papers.arxiv_2411_08355.LpcSpatialDecay`.
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2411_08355

/-! ### 1. Discrete Maximum Principle and Uniform-in-`T` Perturbation Decay -/

section PerturbationDecay

private lemma discrete_max_principle {m : ℕ} (hm : 1 ≤ m) {μ dPrev s : ℝ} (hμ : 0 < μ)
    (hdPrev : 0 ≤ dPrev) (hs : 0 ≤ s) (d : ℕ → ℝ) (hd0 : d 0 ≤ dPrev)
    (hint : ∀ i : ℕ, 1 ≤ i → i < m → (robdQ μ + (robdQ μ)⁻¹) * d i ≤ d (i + 1) + d (i - 1))
    (hbdr : (1 + μ) * d m - d (m - 1) ≤ s) :
    d 1 ≤ (1 / (1 + μ)) * dPrev + (1 + robdQ μ) * (robdQ μ) ^ m * s := by
  set q : ℝ := robdQ μ
  have hq0 : 0 < q := robdQ_pos hμ
  have hq1 : q < 1 := robdQ_lt_one hμ
  have h1q_pos : 0 < 1 - q := sub_pos.2 hq1
  have hden_pos : 0 < 1 + q ^ (2 * m + 1) := by positivity
  have hq_id : q + q⁻¹ = 2 + μ := by linarith [robdQ_add_inv_eq hμ]
  have h1mu_id : 1 + μ = q⁻¹ + q - 1 := by linarith
  let u : ℕ → ℝ := fun i ↦ (dPrev / (1 + q ^ (2 * m + 1))) * (q ^ i + q ^ (2 * m + 1 - i))
  let v : ℕ → ℝ := fun i ↦ (s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) *
    (q ^ (m - i) - q ^ (m + i))
  let B : ℕ → ℝ := fun i ↦ u i + v i
  have hu_int : ∀ i : ℕ, 1 ≤ i → i < m → (q + q⁻¹) * u i = u (i + 1) + u (i - 1) := by
    intro i hi1 him
    have hi_le : i ≤ 2 * m + 1 := by omega
    have hsub1 : 2 * m + 1 - (i - 1) = (2 * m + 1 - i) + 1 := by omega
    have hsub2 : 2 * m + 1 - i = (2 * m + 1 - (i + 1)) + 1 := by omega
    dsimp only [u]
    have hp1 : q ^ i * q = q ^ (i + 1) := (pow_succ q i).symm
    have hp2 : q ^ i * q⁻¹ = q ^ (i - 1) := by
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    have hp3 : q ^ (2 * m + 1 - i) * q = q ^ (2 * m + 1 - (i - 1)) := by
      rw [hsub1, pow_succ]
    have hp4 : q ^ (2 * m + 1 - i) * q⁻¹ = q ^ (2 * m + 1 - (i + 1)) := by
      rw [hsub2, pow_succ, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    calc
      (q + q⁻¹) * ((dPrev / (1 + q ^ (2 * m + 1))) * (q ^ i + q ^ (2 * m + 1 - i)))
          = (dPrev / (1 + q ^ (2 * m + 1))) *
              ((q ^ i * q + q ^ (2 * m + 1 - i) * q⁻¹) +
               (q ^ i * q⁻¹ + q ^ (2 * m + 1 - i) * q)) := by ring
      _ = u (i + 1) + u (i - 1) := by
          dsimp only [u]; rw [hp1, hp2, hp3, hp4]; ring
  have hv_int : ∀ i : ℕ, 1 ≤ i → i < m → (q + q⁻¹) * v i = v (i + 1) + v (i - 1) := by
    intro i hi1 him
    have hsub1 : m - (i - 1) = (m - i) + 1 := by omega
    have hsub2 : m - i = (m - (i + 1)) + 1 := by omega
    dsimp only [v]
    have hp1 : q ^ (m - i) * q = q ^ (m - (i - 1)) := by rw [hsub1, pow_succ]
    have hp2 : q ^ (m - i) * q⁻¹ = q ^ (m - (i + 1)) := by
      rw [hsub2, pow_succ, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    have hp3 : q ^ (m + i) * q = q ^ (m + (i + 1)) := by
      rw [show m + (i + 1) = (m + i) + 1 by omega, pow_succ]
    have hp4 : q ^ (m + i) * q⁻¹ = q ^ (m + (i - 1)) := by
      rw [show m + i = (m + (i - 1)) + 1 by omega, pow_succ, mul_assoc,
        mul_inv_cancel₀ hq0.ne', mul_one]
    calc
      (q + q⁻¹) * ((s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) * (q ^ (m - i) - q ^ (m + i)))
          = (s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) *
              ((q ^ (m - i) * q⁻¹ - q ^ (m + i) * q) +
               (q ^ (m - i) * q - q ^ (m + i) * q⁻¹)) := by ring
      _ = v (i + 1) + v (i - 1) := by
          dsimp only [v]; rw [hp1, hp2, hp3, hp4]; ring
  have hu_bdr : (1 + μ) * u m - u (m - 1) = 0 := by
    dsimp only [u]
    have hsubm : 2 * m + 1 - m = m + 1 := by omega
    have hsubm1 : 2 * m + 1 - (m - 1) = m + 2 := by omega
    rw [hsubm, hsubm1, h1mu_id]
    have hp1 : q ^ m * q⁻¹ = q ^ (m - 1) := by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    have hp2 : q ^ (m + 1) * q⁻¹ = q ^ m := by
      rw [pow_succ, mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    have hp3 : q ^ m * q = q ^ (m + 1) := (pow_succ q m).symm
    have hp4 : q ^ (m + 1) * q = q ^ (m + 2) := (pow_succ q (m + 1)).symm
    calc
      (q⁻¹ + q - 1) * ((dPrev / (1 + q ^ (2 * m + 1))) * (q ^ m + q ^ (m + 1))) -
          (dPrev / (1 + q ^ (2 * m + 1))) * (q ^ (m - 1) + q ^ (m + 2))
          = (dPrev / (1 + q ^ (2 * m + 1))) *
              ((q ^ m * q⁻¹ + q ^ (m + 1) * q⁻¹ + q ^ m * q + q ^ (m + 1) * q -
                q ^ m - q ^ (m + 1)) - (q ^ (m - 1) + q ^ (m + 2))) := by ring
      _ = 0 := by rw [hp1, hp2, hp3, hp4]; ring
  have hv_bdr : (1 + μ) * v m - v (m - 1) = s := by
    dsimp only [v]
    rw [Nat.sub_self, pow_zero, show m + m = 2 * m by omega, show m - (m - 1) = 1 by omega,
      show m + (m - 1) = 2 * m - 1 by omega, h1mu_id]
    have hp1 : q ^ (2 * m) * q⁻¹ = q ^ (2 * m - 1) := by
      conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ]
      rw [mul_assoc, mul_inv_cancel₀ hq0.ne', mul_one]
    have hp2 : q ^ (2 * m) * q = q ^ (2 * m + 1) := (pow_succ q (2 * m)).symm
    have hdiff : (q⁻¹ + q - 1) * (1 - q ^ (2 * m)) - (q ^ 1 - q ^ (2 * m - 1)) =
        ((1 - q) / q) * (1 + q ^ (2 * m + 1)) := by
      calc
        (q⁻¹ + q - 1) * (1 - q ^ (2 * m)) - (q ^ 1 - q ^ (2 * m - 1))
            = q⁻¹ - q ^ (2 * m) * q⁻¹ + q - q ^ (2 * m) * q - 1 + q ^ (2 * m) -
                q + q ^ (2 * m - 1) := by rw [pow_one]; ring
        _ = q⁻¹ - 1 + q ^ (2 * m) - q ^ (2 * m + 1) := by rw [hp1, hp2]; ring
        _ = ((1 - q) / q) * (1 + q ^ (2 * m + 1)) := by
            rw [pow_succ]; field_simp [hq0.ne']; ring
    calc
      (q⁻¹ + q - 1) * ((s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) * (1 - q ^ (2 * m))) -
          (s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) * (q ^ 1 - q ^ (2 * m - 1))
          = (s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) *
              ((q⁻¹ + q - 1) * (1 - q ^ (2 * m)) - (q ^ 1 - q ^ (2 * m - 1))) := by ring
      _ = (s * q / ((1 - q) * (1 + q ^ (2 * m + 1)))) *
            (((1 - q) / q) * (1 + q ^ (2 * m + 1))) := by rw [hdiff]
      _ = s := by field_simp [hq0.ne', h1q_pos.ne', hden_pos.ne']
  have hB0 : B 0 = dPrev := by
    dsimp only [B, u, v]
    simp only [pow_zero, Nat.sub_zero, add_zero, sub_self, mul_zero]
    field_simp [hden_pos.ne']
  let e : Fin (m + 1) → ℝ := fun i ↦ d i.val - B i.val
  have he_nonpos : ∀ i : Fin (m + 1), e i ≤ 0 := by
    by_contra! hpos
    obtain ⟨i0, hi0_pos⟩ := hpos
    let M := Finset.univ.sup' Finset.univ_nonempty e
    obtain ⟨im, _, him_eq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty e
    have hM_eq : e im = M := him_eq.symm
    have hM_pos : 0 < M := lt_of_lt_of_le hi0_pos (Finset.le_sup' e (Finset.mem_univ i0))
    have he_le_M : ∀ j : Fin (m + 1), e j ≤ M := fun j ↦ Finset.le_sup' e (Finset.mem_univ j)
    have him_ne0 : im.val ≠ 0 := by
      intro h0
      have he0 : e im ≤ 0 := by dsimp only [e]; rw [h0, hB0]; linarith
      linarith
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 im.isLt) with him_lt | him_eq_m
    · have him1 : 1 ≤ im.val := Nat.pos_of_ne_zero him_ne0
      have hint_e : (q + q⁻¹) * e im ≤
          e ⟨im.val + 1, by omega⟩ + e ⟨im.val - 1, by omega⟩ := by
        have h1 := hint im.val him1 him_lt
        have hu1 := hu_int im.val him1 him_lt
        have hv1 := hv_int im.val him1 him_lt
        dsimp only [e, B] at *; linarith
      have hle_2M : e ⟨im.val + 1, by omega⟩ + e ⟨im.val - 1, by omega⟩ ≤ 2 * M := by
        linarith [he_le_M ⟨im.val + 1, by omega⟩, he_le_M ⟨im.val - 1, by omega⟩]
      rw [hM_eq, hq_id] at hint_e
      linarith [mul_lt_mul_of_pos_right (by linarith : (2 : ℝ) < 2 + μ) hM_pos]
    · have hbdr_e : (1 + μ) * e im - e ⟨m - 1, by omega⟩ ≤ 0 := by
        dsimp only [e, B]; rw [him_eq_m]; linarith
      have hle_M : e ⟨m - 1, by omega⟩ ≤ M := he_le_M ⟨m - 1, by omega⟩
      rw [hM_eq] at hbdr_e
      linarith [mul_lt_mul_of_pos_right (by linarith : (1 : ℝ) < 1 + μ) hM_pos]
  have hd1_le : d 1 ≤ B 1 := sub_nonpos.1 (he_nonpos ⟨1, by omega⟩)
  have hu1_le : u 1 ≤ (1 / (1 + μ)) * dPrev := by
    have hden2 : 0 < 1 - q + q ^ 2 := by nlinarith [sq_nonneg q]
    have h1mu_frac : 1 / (1 + μ) = q / (1 - q + q ^ 2) := by
      rw [h1mu_id, div_eq_div_iff (by linarith [h1mu_id] : q⁻¹ + q - 1 ≠ 0) hden2.ne']
      field_simp [hq0.ne']; ring
    have hratio : (q ^ 1 + q ^ (2 * m + 1 - 1)) / (1 + q ^ (2 * m + 1)) ≤
        q / (1 - q + q ^ 2) := by
      rw [div_le_div_iff₀ hden_pos hden2]
      have h2m : 2 * m + 1 - 1 = 2 * m := by omega
      have hq2m : q ^ (2 * m) = q ^ 2 * q ^ (2 * (m - 1)) := by
        rw [← pow_add]; congr 1; omega
      have hdiff_r : q * (1 + q ^ (2 * m + 1)) -
          (q ^ 1 + q ^ (2 * m + 1 - 1)) * (1 - q + q ^ 2) =
          (1 - q) * q ^ 2 * (1 - q ^ (2 * (m - 1))) := by
        rw [h2m, hq2m, pow_one, show 2 * m + 1 = 2 * (m - 1) + 3 by omega, pow_add]; ring
      have hpow_le : q ^ (2 * (m - 1)) ≤ 1 := pow_le_one₀ hq0.le hq1.le
      have hnn : 0 ≤ (1 - q) * q ^ 2 * (1 - q ^ (2 * (m - 1))) :=
        mul_nonneg (mul_nonneg h1q_pos.le (sq_nonneg q)) (sub_nonneg.2 hpow_le)
      linarith
    have hu1_eq : u 1 = dPrev * ((q ^ 1 + q ^ (2 * m + 1 - 1)) / (1 + q ^ (2 * m + 1))) := by
      dsimp only [u]; ring
    rw [hu1_eq, h1mu_frac, mul_comm (q / (1 - q + q ^ 2)) dPrev]
    exact mul_le_mul_of_nonneg_left hratio hdPrev
  have hv1_le : v 1 ≤ (1 + q) * q ^ m * s := by
    have hv1_eq : v 1 = s * (q ^ m * (1 + q) / (1 + q ^ (2 * m + 1))) := by
      dsimp only [v]
      have hm_sub : q ^ (m - 1) - q ^ (m + 1) = q ^ (m - 1) * (1 - q ^ 2) := by
        rw [show m + 1 = (m - 1) + 2 by omega, pow_add]; ring
      have hqm : q * q ^ (m - 1) = q ^ m := by
        rw [← pow_succ', show (m - 1) + 1 = m by omega]
      have hsq : 1 - q ^ 2 = (1 - q) * (1 + q) := by ring
      rw [hm_sub, hsq, ← hqm]
      field_simp [h1q_pos.ne', hden_pos.ne']
    have hfrac : q ^ m * (1 + q) / (1 + q ^ (2 * m + 1)) ≤ (1 + q) * q ^ m := by
      rw [div_le_iff₀ hden_pos]
      have h1 : 1 ≤ 1 + q ^ (2 * m + 1) := by linarith [pow_nonneg hq0.le (2 * m + 1)]
      nlinarith [mul_nonneg (by positivity : 0 ≤ 1 + q) (pow_nonneg hq0.le m)]
    rw [hv1_eq, mul_comm ((1 + q) * q ^ m) s]
    exact mul_le_mul_of_nonneg_left hfrac hs
  have hB1 : B 1 = u 1 + v 1 := rfl
  linarith

/-- Single-step discrete maximum principle bound for the initial step of an `MPC(k)` window
minimizer `yStar` relative to the offline optimum `xOpt`. -/
theorem norm_mpcWindow_min_sub_opt_step {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hμ : 0 < μ) (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) (hβ : 0 ≤ β)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {xOpt x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hxOpt : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0) Set.univ xOpt)
    {k : ℕ} (hk : 1 ≤ k) (t : Fin T)
    {yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)}
    (hyMin : IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x x0 t)) Set.univ yStar) :
    let s : ℝ := if htk : t.val + k < T then
      ‖WithLp.toLp 2 (xOpt ⟨t.val + k, htk⟩) - WithLp.toLp 2 (xOpt ⟨t.val + k - 1, by omega⟩)‖
      else 0
    ‖WithLp.toLp 2 (yStar ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩) - WithLp.toLp 2 (xOpt t)‖ ≤
      (1 / (1 + μ)) * ‖WithLp.toLp 2 (prevAction x x0 t) -
          WithLp.toLp 2 (prevAction xOpt x0 t)‖ +
        (1 + robdQ μ) * (robdQ μ) ^ k * s := by
  intro s
  let m : ℕ := min k (T - t.val)
  have hm : 1 ≤ m := le_min hk (Nat.sub_pos_of_lt t.isLt)
  let δ : ℕ → AgentSpace N d := fun i ↦
    if i = 0 then
      WithLp.toLp 2 (prevAction x x0 t) - WithLp.toLp 2 (prevAction xOpt x0 t)
    else if hi : i - 1 < m then
      WithLp.toLp 2 (yStar ⟨i - 1, hi⟩) - WithLp.toLp 2 (xOpt ⟨t.val + (i - 1), by omega⟩)
    else 0
  let dSeq : ℕ → ℝ := fun i ↦ ‖δ i‖
  have hd0 : dSeq 0 ≤ ‖WithLp.toLp 2 (prevAction x x0 t) -
      WithLp.toLp 2 (prevAction xOpt x0 t)‖ := by simp [dSeq, δ]
  let fWin : Fin m → Fin N → EuclideanSpace ℝ (Fin d) → ℝ := fun τ ↦ f ⟨t.val + τ.val, by omega⟩
  have hfWin_sm : ∀ τ i, TauCeti.HasLipschitzGrad Lf (fWin τ i) (gradient (fWin τ i)) :=
    fun τ i ↦ hf_sm ⟨t.val + τ.val, by omega⟩ i
  have hyMin' : IsMinOn (totalCost fWin (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β
      (prevAction x x0 t)) Set.univ yStar := by
    have hfn : totalCost fWin (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β (prevAction x x0 t) =
        mpcWindowObj f A src tgt β t k (prevAction x x0 t) := by
      funext z; simp only [totalCost_def, mpcWindowObj_def, fWin]; rfl
    rwa [hfn]
  have hprev_eq : ∀ j : ℕ, (hj : j < m) →
      WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩) -
          WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩) = δ j := fun j hj ↦ by
    by_cases hj0 : j = 0
    · subst hj0
      by_cases ht0 : t.val = 0
      · simp [δ, prevAction_def, ht0]
      · simp [δ, prevAction_def, ht0]
    · have hp1 : prevAction yStar (prevAction x x0 t) ⟨j, hj⟩ = yStar ⟨j - 1, by omega⟩ := by
        simp [prevAction_def, hj0]
      have hp2 : prevAction xOpt x0 ⟨t.val + j, by omega⟩ = xOpt ⟨t.val + (j - 1), by omega⟩ := by
        have hpos : t.val + j ≠ 0 := by omega
        simp only [prevAction_def, hpos, ↓reduceIte]
        congr 1; ext; dsimp; omega
      simp [δ, hj0, show j - 1 < m by omega, hp1, hp2]
  have hint : ∀ i : ℕ, 1 ≤ i → i < m →
      (robdQ μ + (robdQ μ)⁻¹) * dSeq i ≤ dSeq (i + 1) + dSeq (i - 1) := fun i hi1 him ↦ by
    set j : ℕ := i - 1
    have hj : j < m := by omega
    have hj1 : j + 1 < m := by omega
    have hjt1 : t.val + j + 1 < T := by omega
    have hEL_y := euler_lagrange_totalCost_interior hfWin_sm A src tgt β (prevAction x x0 t)
      hyMin' ⟨j, hj⟩ hj1
    have hEL_x := euler_lagrange_totalCost_interior hf_sm A src tgt β x0 hxOpt
      ⟨t.val + j, by omega⟩ hjt1
    have hδ_cur : δ i = WithLp.toLp 2 (yStar ⟨j, hj⟩) -
        WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩) := by
      simp [δ, show i ≠ 0 by omega, hj, j]
    have hδ_next : δ (i + 1) = WithLp.toLp 2 (yStar ⟨j + 1, hj1⟩) -
        WithLp.toLp 2 (xOpt ⟨t.val + j + 1, hjt1⟩) := by
      simp [δ, show i + 1 - 1 = j + 1 by omega, hj1, add_assoc]
    have hδ_prev : δ (i - 1) = WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩) -
        WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩) := by
      rw [show i - 1 = j by omega]; exact (hprev_eq j hj).symm
    have hdiff_EL : gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) -
        gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
        (2 : ℝ) • δ i = δ (i + 1) + δ (i - 1) := by
      have hsub := congrArg₂ (· - ·) hEL_y hEL_x
      rw [sub_zero] at hsub
      change gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) +
          (WithLp.toLp 2 (yStar ⟨j, hj⟩) -
            WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩)) -
          (WithLp.toLp 2 (yStar ⟨j + 1, hj1⟩) - WithLp.toLp 2 (yStar ⟨j, hj⟩)) -
          (gradH (f ⟨t.val + j, by omega⟩) A src tgt β
              (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
            (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩) -
              WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩)) -
            (WithLp.toLp 2 (xOpt ⟨t.val + j + 1, hjt1⟩) -
              WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩))) = 0 at hsub
      rw [hδ_cur, hδ_next, hδ_prev]
      have hcomb : gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) -
          gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
          (2 : ℝ) • (WithLp.toLp 2 (yStar ⟨j, hj⟩) - WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) -
          ((WithLp.toLp 2 (yStar ⟨j + 1, hj1⟩) - WithLp.toLp 2 (xOpt ⟨t.val + j + 1, hjt1⟩)) +
            (WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩) -
              WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩))) = 0 := by
        rw [← hsub]; simp only [two_smul]; abel
      exact eq_of_sub_eq_zero hcomb
    have hsc := mul_norm_sq_le_inner_gradH (hf_sc ⟨t.val + j, by omega⟩)
      (hf_sm ⟨t.val + j, by omega⟩) hβ A src tgt
      (WithLp.toLp 2 (yStar ⟨j, hj⟩)) (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩))
    rw [← hδ_cur] at hsc
    have hin : (2 + μ) * dSeq i ^ 2 ≤ ⟪δ (i + 1) + δ (i - 1), δ i⟫_ℝ := by
      have h_eq := congrArg (⟪·, δ i⟫_ℝ) hdiff_EL
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at h_eq
      dsimp only [dSeq]
      linarith
    have hcs : ⟪δ (i + 1) + δ (i - 1), δ i⟫_ℝ ≤ (dSeq (i + 1) + dSeq (i - 1)) * dSeq i :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (norm_add_le _ _) (norm_nonneg _))
    rw [robdQ_add_inv_eq hμ]
    rcases (norm_nonneg (δ i)).eq_or_lt with h0 | hpos
    · have hd0' : dSeq i = 0 := h0.symm
      rw [hd0', mul_zero]; exact add_nonneg (norm_nonneg _) (norm_nonneg _)
    · have hmul : (μ + 2) * dSeq i * dSeq i ≤ (dSeq (i + 1) + dSeq (i - 1)) * dSeq i := by
        linarith [hcs, hin, show dSeq i ^ 2 = dSeq i * dSeq i from sq (dSeq i)]
      exact le_of_mul_le_mul_right hmul hpos
  have hbdr : (1 + μ) * dSeq m - dSeq (m - 1) ≤ s := by
    set j : ℕ := m - 1
    have hj : j < m := by omega
    have hj1 : ¬ j + 1 < m := by omega
    have hEL_y := euler_lagrange_totalCost_last hfWin_sm A src tgt β (prevAction x x0 t)
      hyMin' ⟨j, hj⟩ hj1
    have hδ_cur : δ m = WithLp.toLp 2 (yStar ⟨j, hj⟩) -
        WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩) := by
      simp [δ, show m ≠ 0 by omega, hj, j]
    have hδ_prev : δ (m - 1) = WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩) -
        WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩) :=
      (hprev_eq j hj).symm
    by_cases htk : t.val + k < T
    · have hm_eq : m = k := min_eq_left (by omega)
      have hjt1 : t.val + j + 1 < T := by omega
      have hEL_x := euler_lagrange_totalCost_interior hf_sm A src tgt β x0 hxOpt
        ⟨t.val + j, by omega⟩ hjt1
      let stepVec : AgentSpace N d :=
        WithLp.toLp 2 (xOpt ⟨t.val + k, htk⟩) - WithLp.toLp 2 (xOpt ⟨t.val + k - 1, by omega⟩)
      have hidx1 : (⟨t.val + j + 1, hjt1⟩ : Fin T) = ⟨t.val + k, htk⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨t.val + j, by omega⟩ : Fin T) = ⟨t.val + k - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hstep_eq : WithLp.toLp 2 (xOpt ⟨t.val + j + 1, hjt1⟩) -
          WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩) = stepVec := by
        simp only [stepVec, hidx1, hidx2]
      have hsub := congrArg₂ (· - ·) hEL_y hEL_x
      rw [sub_zero] at hsub
      change gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) +
          (WithLp.toLp 2 (yStar ⟨j, hj⟩) -
            WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩)) -
          (gradH (f ⟨t.val + j, by omega⟩) A src tgt β
              (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
            (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩) -
              WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩)) -
            (WithLp.toLp 2 (xOpt ⟨t.val + j + 1, hjt1⟩) -
              WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩))) = 0 at hsub
      have hdiff_EL : gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) -
          gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
          δ m = δ (m - 1) - stepVec := by
        rw [hδ_cur, hδ_prev, ← hstep_eq]
        exact eq_of_sub_eq_zero (by rw [← hsub]; abel)
      have hsc := mul_norm_sq_le_inner_gradH (hf_sc ⟨t.val + j, by omega⟩)
        (hf_sm ⟨t.val + j, by omega⟩) hβ A src tgt
        (WithLp.toLp 2 (yStar ⟨j, hj⟩)) (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩))
      rw [← hδ_cur] at hsc
      have hin : (1 + μ) * dSeq m ^ 2 ≤ ⟪δ (m - 1) - stepVec, δ m⟫_ℝ := by
        have h_eq := congrArg (⟪·, δ m⟫_ℝ) hdiff_EL
        rw [inner_add_left, real_inner_self_eq_norm_sq] at h_eq
        dsimp only [dSeq]
        linarith
      have hcs : ⟪δ (m - 1) - stepVec, δ m⟫_ℝ ≤ (dSeq (m - 1) + s) * dSeq m := by
        have hs_eq : s = ‖stepVec‖ := by simp only [s, htk, ↓reduceDIte, stepVec]
        rw [hs_eq]
        exact (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
      rcases (norm_nonneg (δ m)).eq_or_lt with h0 | hpos
      · have hm0 : dSeq m = 0 := h0.symm
        rw [hm0, mul_zero, zero_sub]
        have hsnn : 0 ≤ s := by simp only [s, htk, ↓reduceDIte]; exact norm_nonneg _
        linarith [norm_nonneg (δ (m - 1))]
      · have hmul : (1 + μ) * dSeq m * dSeq m ≤ (dSeq (m - 1) + s) * dSeq m := by
          linarith [hcs, hin, show dSeq m ^ 2 = dSeq m * dSeq m from sq (dSeq m)]
        have hle := le_of_mul_le_mul_right hmul hpos
        linarith
    · have hjt1 : ¬ t.val + j + 1 < T := by omega
      have hEL_x := euler_lagrange_totalCost_last hf_sm A src tgt β x0 hxOpt
        ⟨t.val + j, by omega⟩ hjt1
      have hsub := congrArg₂ (· - ·) hEL_y hEL_x
      rw [sub_zero] at hsub
      change gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) +
          (WithLp.toLp 2 (yStar ⟨j, hj⟩) -
            WithLp.toLp 2 (prevAction yStar (prevAction x x0 t) ⟨j, hj⟩)) -
          (gradH (f ⟨t.val + j, by omega⟩) A src tgt β
              (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
            (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩) -
              WithLp.toLp 2 (prevAction xOpt x0 ⟨t.val + j, by omega⟩))) = 0 at hsub
      have hdiff_EL : gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (yStar ⟨j, hj⟩)) -
          gradH (f ⟨t.val + j, by omega⟩) A src tgt β (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩)) +
          δ m = δ (m - 1) := by
        rw [hδ_cur, hδ_prev]
        exact eq_of_sub_eq_zero (by rw [← hsub]; abel)
      have hsc := mul_norm_sq_le_inner_gradH (hf_sc ⟨t.val + j, by omega⟩)
        (hf_sm ⟨t.val + j, by omega⟩) hβ A src tgt
        (WithLp.toLp 2 (yStar ⟨j, hj⟩)) (WithLp.toLp 2 (xOpt ⟨t.val + j, by omega⟩))
      rw [← hδ_cur] at hsc
      have hin : (1 + μ) * dSeq m ^ 2 ≤ ⟪δ (m - 1), δ m⟫_ℝ := by
        have h_eq := congrArg (⟪·, δ m⟫_ℝ) hdiff_EL
        rw [inner_add_left, real_inner_self_eq_norm_sq] at h_eq
        dsimp only [dSeq]
        linarith
      have hcs : ⟪δ (m - 1), δ m⟫_ℝ ≤ dSeq (m - 1) * dSeq m := real_inner_le_norm _ _
      have hs0 : s = 0 := by simp [s, htk]
      rw [hs0]
      rcases (norm_nonneg (δ m)).eq_or_lt with h0 | hpos
      · have hm0 : dSeq m = 0 := h0.symm
        rw [hm0, mul_zero, zero_sub]; exact neg_nonpos.2 (norm_nonneg _)
      · have hmul : (1 + μ) * dSeq m * dSeq m ≤ dSeq (m - 1) * dSeq m := by
          linarith [hcs, hin, show dSeq m ^ 2 = dSeq m * dSeq m from sq (dSeq m)]
        have hle := le_of_mul_le_mul_right hmul hpos
        linarith
  have hs_nn : 0 ≤ s := by
    by_cases htk : t.val + k < T
    · simp only [s, htk, ↓reduceDIte]; exact norm_nonneg _
    · simp [s, htk]
  have hdmp := discrete_max_principle hm hμ (norm_nonneg _) hs_nn dSeq hd0 hint hbdr
  have hd1_eq :
      dSeq 1 = ‖WithLp.toLp 2 (yStar ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩) -
        WithLp.toLp 2 (xOpt t)‖ := by
    dsimp only [dSeq, δ]
    simp only [one_ne_zero, ↓reduceIte, Nat.sub_self, show 0 < m from by omega, ↓reduceDIte,
      add_zero]
  rw [hd1_eq] at hdmp
  by_cases htk : t.val + k < T
  · have hm_eq : m = k := min_eq_left (by omega)
    rwa [hm_eq] at hdmp
  · have hs0 : s = 0 := by simp [s, htk]
    simpa only [hs0, mul_zero] using hdmp

private lemma norm_sub_opt_step_of_mpc {T N d rDim : ℕ} {E : Type*} [Fintype E]
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hμ : 0 < μ) (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) (hβ : 0 ≤ β)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (x0 : Fin N → EuclideanSpace ℝ (Fin d))
    {xOpt x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hxOpt : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β x0) Set.univ xOpt)
    {k : ℕ} (hk : 1 ≤ k) (t : Fin T)
    {yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d)}
    (hyMin : IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x x0 t)) Set.univ yStar)
    (hxt : x t = yStar ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩) :
    let s : ℝ := if htk : t.val + k < T then
      ‖WithLp.toLp 2 (xOpt ⟨t.val + k, htk⟩) - WithLp.toLp 2 (xOpt ⟨t.val + k - 1, by omega⟩)‖
      else 0
    ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xOpt t)‖ ≤
      (1 / (1 + μ)) * ‖WithLp.toLp 2 (prevAction x x0 t) -
          WithLp.toLp 2 (prevAction xOpt x0 t)‖ +
        (1 + robdQ μ) * (robdQ μ) ^ k * s := by
  rw [hxt]
  exact norm_mpcWindow_min_sub_opt_step hμ hf_sc hf_sm hβ A src tgt x0 hxOpt hk t hyMin

/-- Cauchy-Schwarz / Young-type quadratic inequality preserving contraction under additive error:
`(γ * a + b) ^ 2 ≤ γ * a ^ 2 + b ^ 2 / (1 - γ)` for `0 ≤ γ < 1`. -/
theorem sq_contraction_add_le {γ a b : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (γ * a + b) ^ 2 ≤ γ * a ^ 2 + b ^ 2 / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hdiff : γ * a ^ 2 + b ^ 2 / (1 - γ) - (γ * a + b) ^ 2 =
      (γ / (1 - γ)) * ((1 - γ) * a - b) ^ 2 := by
    field_simp [h1γ.ne']; ring
  have hnn : 0 ≤ (γ / (1 - γ)) * ((1 - γ) * a - b) ^ 2 := by positivity
  linarith

end PerturbationDecay

/-! ### 2. Uniform-in-`T` MPC Upper Bound and Corollary 3.7 Comparison -/

section UniformBoundAndCorollary

/-- Prefactor `mpcCrCoeff μ Lf β l Δ` in the uniform-in-horizon `MPC(k)` competitive-ratio
upper bound `1 + mpcCrCoeff μ Lf β l Δ * (robdQ μ) ^ (2 * k)`. -/
def mpcCrCoeff (μ Lf β l : ℝ) (Δ : ℕ) : ℝ :=
  (Lf + 2 * β * l * (Δ : ℝ) + 4) * ((1 + μ) / μ) ^ 2 * (1 + robdQ μ) ^ 2

/-- Definitional unfolding of `mpcCrCoeff`. -/
theorem mpcCrCoeff_def (μ Lf β l : ℝ) (Δ : ℕ) :
    mpcCrCoeff μ Lf β l Δ =
      (Lf + 2 * β * l * (Δ : ℝ) + 4) * ((1 + μ) / μ) ^ 2 * (1 + robdQ μ) ^ 2 := by rfl

/-- Nonnegativity of `mpcCrCoeff` for `0 < μ`, `0 ≤ Lf`, `0 ≤ β`, and `0 ≤ l`. -/
theorem mpcCrCoeff_nonneg {μ Lf β l : ℝ} (hμ : 0 < μ) (hLf : 0 ≤ Lf) (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (Δ : ℕ) : 0 ≤ mpcCrCoeff μ Lf β l Δ := by
  rw [mpcCrCoeff_def]; positivity

/-- Strict positivity of `mpcCrCoeff` for `0 < μ`, `0 ≤ Lf`, `0 ≤ β`, and `0 ≤ l`. -/
theorem mpcCrCoeff_pos {μ Lf β l : ℝ} (hμ : 0 < μ) (hLf : 0 ≤ Lf) (hβ : 0 ≤ β) (hl : 0 ≤ l)
    (Δ : ℕ) : 0 < mpcCrCoeff μ Lf β l Δ := by
  have hq0 : 0 < robdQ μ := robdQ_pos hμ
  rw [mpcCrCoeff_def]; positivity

/-- Uniform-in-horizon `MPC(k)` upper bound: for every horizon `T : ℕ` (`1 ≤ k`), connected graph
`G`, orientation `hG`, dissimilarity matrices `hA`, `μ`-strongly convex `Lf`-smooth hitting costs
`0 ≤ f`, and every `IsMpcSeq G f A src tgt β k 0 x`,
`totalCost ... x ≤ (1 + mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k)) * optTotalCost`. -/
theorem mpc_uniform_cr_le {T N d rDim : ℕ} [NeZero N] {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hconn : G.Connected)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (hG : G.IsGraphOrientation src tgt) {m l : ℝ} (hl : 0 ≤ l)
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ} {μ Lf β : ℝ}
    (hμ : 0 < μ) (hLf : 0 ≤ Lf)
    (hf_sc : ∀ t i, StrongConvexOn Set.univ μ (f t i))
    (hf_sm : ∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i)))
    (hf_nn : ∀ t i y, 0 ≤ f t i y) (hβ : 0 ≤ β) {k : ℕ} (hk : 1 ≤ k)
    {x : Fin T → Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : IsMpcSeq G f A src tgt β k 0 x) :
    totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x ≤
      (1 + mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k)) *
        optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 := by
  have hsc_tot := strongConvexOn_totalCost hf_sc hβ A src tgt (0 : Fin N → EuclideanSpace ℝ (Fin d))
  obtain ⟨XOpt, hXOpt_min, _⟩ :=
    PaperLib.Optimization.FirstOrder.existsUnique_isMinOn_of_strongConvexOn hμ hsc_tot
  let xOpt : Fin T → Fin N → EuclideanSpace ℝ (Fin d) := fun t i ↦ XOpt t i
  have hxOpt_min : IsMinOn (totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0) Set.univ
      xOpt := fun z _ ↦ by
    simpa [xOpt] using hXOpt_min (mem_univ (WithLp.toLp 2 fun t ↦ WithLp.toLp 2 (z t)))
  have hopt_eq : optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 =
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    refine le_antisymm
      (optTotalCost_le_totalCost (bddBelow_range_totalCost hf_nn _ _ _ hβ 0) xOpt) ?_
    rw [optTotalCost_def]
    exact le_csInf (Set.range_nonempty _) (Set.forall_mem_range.2 fun z ↦ hxOpt_min (mem_univ z))
  have hdesc := totalCost_sub_opt_le hG hf_sm hβ hl hA 0 hxOpt_min (x := x)
  have hmpc_min : ∀ t : Fin T,
      ∃ yStar : Fin (min k (T - t.val)) → Fin N → EuclideanSpace ℝ (Fin d),
        IsMinOn (mpcWindowObj f A src tgt β t k (prevAction x 0 t)) Set.univ yStar ∧
          x t = yStar ⟨0, lt_min hk (Nat.sub_pos_of_lt t.isLt)⟩ := fun t ↦
    isMinOn_mpcWindowObj_of_isLpcSeq hconn hμ hf_sc hβ le_rfl hk (isMpcSeq_iff.1 hx) t
  let a : Fin T → ℝ := fun t ↦ ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xOpt t)‖
  let aPrev : Fin T → ℝ := fun t ↦
    ‖WithLp.toLp 2 (prevAction x 0 t) - WithLp.toLp 2 (prevAction xOpt 0 t)‖
  let s : Fin T → ℝ := fun t ↦
    if htk : t.val + k < T then
      ‖WithLp.toLp 2 (xOpt ⟨t.val + k, htk⟩) - WithLp.toLp 2 (xOpt ⟨t.val + k - 1, by omega⟩)‖
    else 0
  let γ : ℝ := 1 / (1 + μ)
  have hγ0 : 0 ≤ γ := by positivity
  have hγ1 : γ < 1 := by rw [div_lt_one (by linarith)]; linarith
  have h1γ : 1 - γ = μ / (1 + μ) := by
    dsimp only [γ]; field_simp [(by linarith : 1 + μ ≠ 0)]; ring
  have hstep_sq : ∀ t : Fin T,
      a t ^ 2 ≤ γ * aPrev t ^ 2 +
        ((1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * s t ^ 2) / (1 - γ) := fun t ↦ by
    obtain ⟨yStar, hy_min, hy_x⟩ := hmpc_min t
    have hstep := norm_sub_opt_step_of_mpc hμ hf_sc hf_sm hβ A src tgt 0 hxOpt_min hk t hy_min hy_x
    change a t ≤ γ * aPrev t + (1 + robdQ μ) * (robdQ μ) ^ k * s t at hstep
    have hsq1 : a t ^ 2 ≤ (γ * aPrev t + (1 + robdQ μ) * (robdQ μ) ^ k * s t) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hstep 2
    have hsq2 := sq_contraction_add_le hγ0 hγ1 (a := aPrev t)
      (b := (1 + robdQ μ) * (robdQ μ) ^ k * s t)
    have hpow : ((1 + robdQ μ) * (robdQ μ) ^ k * s t) ^ 2 =
        (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * s t ^ 2 := by
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2]
    rw [hpow] at hsq2
    exact hsq1.trans hsq2
  have hprev_sum : ∑ t : Fin T, aPrev t ^ 2 ≤ ∑ t : Fin T, a t ^ 2 := by
    have hprev_eq : ∀ t : Fin T, aPrev t ^ 2 =
        if t.val = 0 then (0 : ℝ) else a ⟨t.val - 1, by omega⟩ ^ 2 := fun t ↦ by
      by_cases ht0 : t.val = 0
      · simp [aPrev, prevAction_def, ht0]
      · simp [aPrev, a, prevAction_def, ht0]
    simp_rw [hprev_eq]
    exact sum_prevAction_shift_le (fun t ↦ a t ^ 2) fun _ ↦ sq_nonneg _
  have hsum_a : ∑ t : Fin T, a t ^ 2 ≤
      ((1 + μ) / μ) ^ 2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * ∑ t : Fin T, s t ^ 2 := by
    have hsum1 := Finset.sum_le_sum fun t (_ : t ∈ Finset.univ) ↦ hstep_sq t
    simp_rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum] at hsum1
    have hγ_mul := mul_le_mul_of_nonneg_left hprev_sum hγ0
    have h1γ_pos : 0 < 1 - γ := sub_pos.2 hγ1
    have hcomb : (1 - γ) * ∑ t : Fin T, a t ^ 2 ≤
        ((1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * ∑ t : Fin T, s t ^ 2) / (1 - γ) := by
      linarith
    have hdiv := (le_div_iff₀' h1γ_pos).2 hcomb
    have hid : ((1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) * ∑ t : Fin T, s t ^ 2) / (1 - γ) /
        (1 - γ) = ((1 + μ) / μ) ^ 2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) *
        ∑ t : Fin T, s t ^ 2 := by
      rw [h1γ]; field_simp [hμ.ne']
    exact hdiv.trans_eq hid
  have hsum_s : ∑ t : Fin T, s t ^ 2 ≤
      2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    let S : Finset (Fin T) := Finset.univ.filter fun t : Fin T ↦ t.val + k < T
    have hsplit : ∑ t : Fin T, s t ^ 2 = ∑ t ∈ S, s t ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun t : Fin T ↦ t.val + k < T)]
      have hz : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ ¬ t.val + k < T), s t ^ 2 = 0 :=
        Finset.sum_eq_zero fun t ht ↦ by
          have hnt : ¬ t.val + k < T := (Finset.mem_filter.1 ht).2
          simp [s, hnt]
      rw [hz, add_zero]
    let g : Fin T → ℝ := fun τ ↦ 2 * roundSwitchingCost (prevAction xOpt 0 τ) (xOpt τ)
    let φ : Fin T → Fin T := fun t ↦ if htk : t.val + k < T then ⟨t.val + k, htk⟩ else t
    have hst_eq : ∀ (t : Fin T) (ht : t ∈ S), s t ^ 2 = g (φ t) := by
      intro t ht
      have htk : t.val + k < T := (Finset.mem_filter.1 ht).2
      have hpos : t.val + k ≠ 0 := by omega
      have hprev : prevAction xOpt 0 ⟨t.val + k, htk⟩ = xOpt ⟨t.val + k - 1, by omega⟩ := by
        rw [prevAction_def]
        simp only [hpos, ↓reduceIte]
      have hs_sq : s t ^ 2 =
          ∑ i : Fin N, ‖xOpt ⟨t.val + k, htk⟩ i - xOpt ⟨t.val + k - 1, by omega⟩ i‖ ^ 2 := by
        dsimp only [s]
        simp only [htk, ↓reduceDIte]
        rw [PiLp.norm_sq_eq_of_L2]
        rfl
      have hφ : φ t = ⟨t.val + k, htk⟩ := by simp only [φ, htk, ↓reduceDIte]
      rw [hφ, hs_sq]
      dsimp only [g]
      rw [roundSwitchingCost_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hprev]
      ring
    have hinj : ∀ t₁ ∈ S, ∀ t₂ ∈ S, φ t₁ = φ t₂ → t₁ = t₂ := by
      intro t₁ ht₁ t₂ ht₂ heq
      have h1' := (Finset.mem_filter.1 ht₁).2
      have h2' := (Finset.mem_filter.1 ht₂).2
      have hval := congrArg Fin.val heq
      simp only [φ, h1', h2', ↓reduceDIte] at hval
      exact Fin.ext (by omega)
    have hsum_S : ∑ t ∈ S, s t ^ 2 ≤ ∑ τ : Fin T, g τ := by
      calc
        ∑ t ∈ S, s t ^ 2 = ∑ t ∈ S, g (φ t) := Finset.sum_congr rfl hst_eq
        _ = ∑ τ ∈ S.image φ, g τ := (Finset.sum_image hinj).symm
        _ ≤ ∑ τ : Fin T, g τ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun τ _ _ ↦ by dsimp only [g]; rw [roundSwitchingCost_def]; positivity
    have htot_ge : ∑ τ : Fin T, g τ ≤
        2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
      rw [totalCost_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun τ _ ↦ ?_
      dsimp only [g]
      linarith [roundHittingPlusDissim_nonneg (hf_nn τ) hβ (xOpt τ)
        (A := A) (src := src) (tgt := tgt)]
    linarith
  have ha_norm : ∑ t : Fin T, ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2 = ∑ t : Fin T, a t ^ 2 := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    change ∑ i : Fin N, ‖x t i - xOpt t i‖ ^ 2 =
      ‖WithLp.toLp 2 (x t) - WithLp.toLp 2 (xOpt t)‖ ^ 2
    rw [PiLp.norm_sq_eq_of_L2]; rfl
  have hq0 : 0 < robdQ μ := robdQ_pos hμ
  have hcomb_opt : ∑ t : Fin T, a t ^ 2 ≤
      ((1 + μ) / μ) ^ 2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) *
        (2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt) :=
    hsum_a.trans (mul_le_mul_of_nonneg_left hsum_s (by positivity))
  have hL_nn : 0 ≤ (Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2 := by positivity
  have hfin : totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x -
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt ≤
      mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k) *
        totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
    calc
      totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x -
          totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt
          ≤ ((Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2) * ∑ t : Fin T, a t ^ 2 := by
              rwa [← ha_norm]
      _ ≤ ((Lf + 2 * β * l * (G.maxDegree : ℝ) + 4) / 2) *
            (((1 + μ) / μ) ^ 2 * (1 + robdQ μ) ^ 2 * (robdQ μ) ^ (2 * k) *
              (2 * totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt)) :=
          mul_le_mul_of_nonneg_left hcomb_opt hL_nn
      _ = mpcCrCoeff μ Lf β l G.maxDegree * (robdQ μ) ^ (2 * k) *
            totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 xOpt := by
          rw [mpcCrCoeff_def]; ring
  rw [← hopt_eq] at hfin
  linarith

/-- Corollary 3.7 from Lin et al. (2022) (cited as Corollary 4.1): on any connected graph `G` with
`2 ≤ G.maxDegree` (`Δ = G.maxDegree`), full-rank dissimilarity matrices `IsDissimilarityMatrix m l`,
and `μ`-strongly convex `Lf`-smooth hitting costs (`0 < μ ≤ Lf`, `0 ≤ β`), there exist uniform
thresholds `K₀, R₀ ≥ 1` (independent of `alg`, horizon `T`, `f`, and `x`) such that for every
`kStar ≥ K₀`, `rStar ≥ R₀`, `k = ⌈(4 + δ₁) * kStar⌉₊`,
`r = ⌈(16 * Δ * log Δ + δ₂) * rStar⌉₊` (`δ₁, δ₂ ≥ 0`), and every `(kStar, rStar)`-localized
causal online algorithm `alg` achieving competitive ratio `c`:
1. `1 + smoothGlwLbCoeff μ * (robdQ μ) ^ (2 * kStar) ≤ c`;
2. Uniformly over **all** horizons `T : ℕ` and smooth strongly convex instances `f`, every
   `IsLpcSeq G f A src tgt β r k 0 x` trajectory achieves `totalCost ... x ≤ c * optTotalCost`. -/
theorem corr_lpc_sub_opt {N d rDim : ℕ} [NeZero N] [NeZero d] {E : Type*} [Fintype E]
    (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] (hconn : G.Connected)
    (hΔ : 2 ≤ G.maxDegree)
    (A : E → Matrix (Fin rDim) (Fin d) ℝ) (src tgt : E → Fin N)
    (hG : G.IsGraphOrientation src tgt) {m l : ℝ}
    (hA : ∀ e, IsDissimilarityMatrix m l (A e))
    {μ Lf β δ₁ δ₂ : ℝ} (hμ : 0 < μ) (hμL : μ ≤ Lf) (hβ : 0 ≤ β)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂) :
    ∃ K₀ R₀ : ℕ, 1 ≤ K₀ ∧ 1 ≤ R₀ ∧
      ∀ kStar rStar : ℕ, K₀ ≤ kStar → R₀ ≤ rStar →
        let k := ⌈(4 + δ₁) * (kStar : ℝ)⌉₊
        let r := ⌈(16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂) *
          (rStar : ℝ)⌉₊
        ∀ (alg : ∀ T : ℕ, (Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ) →
            (E → Matrix (Fin rDim) (Fin d) ℝ) → (E → Fin N) → (E → Fin N) →
            Fin T → Fin N → EuclideanSpace ℝ (Fin d)),
          IsKRLocalizedAlg G kStar rStar alg →
          ∀ c : ℝ,
            (∀ (T' : ℕ) (f : Fin T' → Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ t i, StrongConvexOn Set.univ μ (f t i)) →
              (∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) →
              (∀ t i y, 0 ≤ f t i y) →
              totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0
                (alg T' f A src tgt) ≤
                c * optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0) →
            1 + smoothGlwLbCoeff μ * (robdQ μ) ^ (2 * kStar) ≤ c ∧
            ∀ (T : ℕ) (f : Fin T → Fin N → EuclideanSpace ℝ (Fin d) → ℝ),
              (∀ t i, StrongConvexOn Set.univ μ (f t i)) →
              (∀ t i, TauCeti.HasLipschitzGrad Lf (f t i) (gradient (f t i))) →
              (∀ t i y, 0 ≤ f t i y) →
              ∀ x : Fin T → Fin N → EuclideanSpace ℝ (Fin d),
                IsLpcSeq G f A src tgt β r k 0 x →
                totalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 x ≤
                  c * optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 := by
  have hl_pos : 0 < l := by
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hcard_pos : 0 < (G.neighborFinset v).card := by
      rw [G.card_neighborFinset_eq_degree, ← hv]; omega
    obtain ⟨w, hw⟩ := Finset.card_pos.1 hcard_pos
    obtain ⟨e₀, _, _⟩ := hG.existsUnique_edge ((G.mem_neighborFinset v w).1 hw)
    exact (hA e₀).l_pos
  have hLf : 0 ≤ Lf := hμ.le.trans hμL
  have hq0 : 0 < robdQ μ := robdQ_pos hμ
  have hq1 : robdQ μ < 1 := robdQ_lt_one hμ
  have hq6_0 : 0 ≤ (robdQ μ) ^ 6 := pow_nonneg hq0.le 6
  have hq6_1 : (robdQ μ) ^ 6 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hlim_pow : Tendsto (fun n : ℕ ↦ ((robdQ μ) ^ 6) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq6_0 hq6_1
  let M : ℝ := mpcCrCoeff μ Lf β l G.maxDegree
  have hM_pos : 0 < M := mpcCrCoeff_pos hμ hLf hβ hl_pos.le G.maxDegree
  have hlim_M : Tendsto (fun n : ℕ ↦ M * ((robdQ μ) ^ 6) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hlim_pow.const_mul M
  have hs_pos : 0 < smoothGlwLbCoeff μ := smoothGlwLbCoeff_pos hμ
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.1 (hlim_M.eventually (gt_mem_nhds hs_pos))
  have hΔ_ge : (2 : ℝ) ≤ (G.maxDegree : ℝ) := by exact_mod_cast hΔ
  have hlog_pos : 0 < Real.log (G.maxDegree : ℝ) := Real.log_pos (by linarith)
  have hrad_pos : 0 < 16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂ := by positivity
  let R₀ : ℕ := max 1 ⌈(N : ℝ) / (16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂)⌉₊
  let K₀ : ℕ := max 1 K₁
  refine ⟨K₀, R₀, le_max_left _ _, le_max_left _ _,
    fun kStar rStar hk hr alg hloc c hc_bound ↦ ?_⟩
  have hk1 : 1 ≤ kStar := (le_max_left 1 K₁).trans hk
  have hkK₁ : K₁ ≤ kStar := (le_max_right 1 K₁).trans hk
  have hr_ge : ⌈(N : ℝ) / (16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂)⌉₊ ≤ rStar :=
    (le_max_right 1 _).trans hr
  have hlb := exists_kr_localized_smooth_cr_lb hk1 G A src tgt hμ hμL hβ alg hloc hc_bound
  refine ⟨hlb, fun T f hf_sc hf_sm hf_nn x hx ↦ ?_⟩
  have hr_ge_N :
      N ≤ ⌈(16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂) * (rStar : ℝ)⌉₊ := by
    have hN_div : (N : ℝ) / (16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂) ≤
        (rStar : ℝ) := Nat.ceil_le.1 hr_ge
    have hN_le : (N : ℝ) ≤
        (16 * (G.maxDegree : ℝ) * Real.log (G.maxDegree : ℝ) + δ₂) * (rStar : ℝ) :=
      (div_le_iff₀' hrad_pos).1 hN_div
    exact Nat.cast_le.1 (hN_le.trans (Nat.le_ceil _))
  have hk_ge : 4 * kStar ≤ ⌈(4 + δ₁) * (kStar : ℝ)⌉₊ := by
    have hk_r : ((4 * kStar : ℕ) : ℝ) ≤ (4 + δ₁) * (kStar : ℝ) := by
      push_cast; nlinarith [show (0 : ℝ) ≤ (kStar : ℝ) by positivity]
    exact Nat.cast_le.1 (hk_r.trans (Nat.le_ceil _))
  have hk_pos : 1 ≤ ⌈(4 + δ₁) * (kStar : ℝ)⌉₊ := by omega
  have hx_mpc : IsMpcSeq G f A src tgt β ⌈(4 + δ₁) * (kStar : ℝ)⌉₊ 0 x :=
    (isLpcSeq_iff_isMpcSeq_of_le f A src tgt β hr_ge_N _ 0 x).1 hx
  have hmpc := mpc_uniform_cr_le G hconn A src tgt hG hl_pos.le hA hμ hLf hf_sc hf_sm hf_nn hβ
    hk_pos hx_mpc
  have hpow_le : (robdQ μ) ^ (2 * ⌈(4 + δ₁) * (kStar : ℝ)⌉₊) ≤
      ((robdQ μ) ^ 6) ^ kStar * (robdQ μ) ^ (2 * kStar) := by
    have h8 : 8 * kStar ≤ 2 * ⌈(4 + δ₁) * (kStar : ℝ)⌉₊ := by omega
    have hpow1 := pow_le_pow_of_le_one hq0.le hq1.le h8
    have hpow2 : (robdQ μ) ^ (8 * kStar) = ((robdQ μ) ^ 6) ^ kStar * (robdQ μ) ^ (2 * kStar) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    exact hpow1.trans_eq hpow2
  have hM_le : M * (robdQ μ) ^ (2 * ⌈(4 + δ₁) * (kStar : ℝ)⌉₊) ≤
      smoothGlwLbCoeff μ * (robdQ μ) ^ (2 * kStar) := by
    have hK := (hK₁ kStar hkK₁).le
    have h1 : M * (robdQ μ) ^ (2 * ⌈(4 + δ₁) * (kStar : ℝ)⌉₊) ≤
        (M * ((robdQ μ) ^ 6) ^ kStar) * (robdQ μ) ^ (2 * kStar) := by
      have hmul := mul_le_mul_of_nonneg_left hpow_le hM_pos.le
      linarith
    exact h1.trans (mul_le_mul_of_nonneg_right hK (pow_nonneg hq0.le _))
  have hopt_nn : 0 ≤ optTotalCost f (fun _ ↦ A) (fun _ ↦ src) (fun _ ↦ tgt) β 0 :=
    optTotalCost_nonneg hf_nn _ _ _ hβ 0
  have hcr_le : 1 + M * (robdQ μ) ^ (2 * ⌈(4 + δ₁) * (kStar : ℝ)⌉₊) ≤ c := by linarith
  exact hmpc.trans (mul_le_mul_of_nonneg_right hcr_le hopt_nn)

/-- Joint non-vacuity witness showing that the coupled hypotheses of `corr_lpc_sub_opt` are
simultaneously inhabited on the connected `2`-regular cycle `cycleGraph 3` (`maxDegree = 2`) with
a `3 × 2` rectangular dissimilarity matrix. -/
theorem corr_lpc_sub_opt_hyp_witness :
    ∃ (src tgt : (SimpleGraph.cycleGraph 3).edgeFinset → Fin 3)
      (A : (SimpleGraph.cycleGraph 3).edgeFinset → Matrix (Fin 3) (Fin 2) ℝ),
      (SimpleGraph.cycleGraph 3).Connected ∧
      2 ≤ (SimpleGraph.cycleGraph 3).maxDegree ∧
      (SimpleGraph.cycleGraph 3).IsGraphOrientation src tgt ∧
      (∀ e, IsDissimilarityMatrix 1 4 (A e)) := by
  obtain ⟨src, tgt, hG⟩ := (SimpleGraph.cycleGraph 3).exists_isGraphOrientation
  refine ⟨src, tgt, fun _ ↦ Matrix.of ![![(2 : ℝ), 0], ![0, 1], ![0, 0]],
    SimpleGraph.connected_cycleGraph_add_one, ?_, hG, fun _ ↦ isDissimilarityMatrix_rect_witness⟩
  have hreg := isRegularOfDegree_cycleGraph (N := 3) (by omega)
  rw [hreg.maxDegree_eq]

end UniformBoundAndCorollary

end Papers.arxiv_2411_08355

end

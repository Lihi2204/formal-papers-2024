module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Curtis McDonald, Andrew R. Barron, "Rapid
   Bayesian Computation and Estimation for Neural Networks via Log-Concave Coupling",
   arXiv:2411.17667, https://arxiv.org/abs/2411.17667, DOI: https://doi.org/10.4171/MSL/59.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17667.MarginalCovariance
public import PaperLib.MeasureTheory.Integral.HomogeneousMoments

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Sym.Card

/-!
# Hölder Variance Bound and Directional Moments on `S^d_1` (Lemma 4 & Appendix Lemma 7)

Formalizes the reverse log-weight `h_ξ(w)`, prior-centered log-weight `h̃_ξ(w)`, prior CGF
`Γ_ξ(τ)`, **Lemma 4 (`\label{holder_main}`, Section 4.4 eq. 628)**, and **Appendix Lemma 7
(`\label{cont_dir_lemma}`, Appendix Section 7.3 eq. 1081)** of `arXiv:2411.17667`
(`McDonald_Barron_Log_Concave_arxiv_august_2026.tex`, lines 610--645 and 1076--1116).

## Main declarations

- `Papers.«arxiv-2411.17667».revLogWeight`,
  `Papers.«arxiv-2411.17667».centeredRevLogWeight`,
  `Papers.«arxiv-2411.17667».revCGF`.
- `Papers.«arxiv-2411.17667».variance_le_rpow_moment_mul_exp_revCGF`:
  **Lemma 4 (`\label{holder_main}`, eq. 628)**.
- `Papers.«arxiv-2411.17667».moment_inner_uniformUnitLpBall_le`:
  **Appendix Lemma 7 (`\label{cont_dir_lemma}`, eq. 1081)**.

## Source correspondence

- Equations (612)--(621), Lemma 4 (`\label{holder_main}`, eqs. 625--645), and Appendix Lemma 7
  (`\label{cont_dir_lemma}`, eqs. 1078--1116).
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal Nat NNReal Pointwise RealInnerProductSpace

namespace Papers.arxiv_2411_17667

/-! ### 1. Reverse Log-Weight, Cumulant Generating Function, and Lemma 4 (`\label{holder_main}`) -/

/-- Reverse log-weight `h_ξ(w) = -β ℓ(w) - (ρ/2) ‖ξ - X w‖^2 - Z(w)` (`eq. 612`). -/
def revLogWeight {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  -β * sqLoss x y c ψ w - (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w

theorem revLogWeight_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    revLogWeight x y c ψ β ρ δ ξ w =
      -β * sqLoss x y c ψ w - (ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 -
        logCouplingNormConst x ρ δ w := rfl

/-- Prior-centered reverse log-weight `h̃_ξ(w) = h_ξ(w) - E_{P₀}[h_ξ(w)]` (`eq. 616`). -/
def centeredRevLogWeight {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) : ℝ :=
  revLogWeight x y c ψ β ρ δ ξ w -
    ∫ w', revLogWeight x y c ψ β ρ δ ξ w' ∂continuousPriorMeasure K d

theorem centeredRevLogWeight_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (w : EuclideanSpace ℝ (Fin K × Fin d)) :
    centeredRevLogWeight x y c ψ β ρ δ ξ w =
      revLogWeight x y c ψ β ρ δ ξ w -
        ∫ w', revLogWeight x y c ψ β ρ δ ξ w' ∂continuousPriorMeasure K d := rfl

/-- Prior cumulant generating function `Γ_ξ(τ) = log E_{P₀}[exp(τ h̃_ξ(w))]` (`eq. 620`). -/
def revCGF {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (τ : ℝ) : ℝ :=
  Real.log (∫ w, Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w)
    ∂continuousPriorMeasure K d)

theorem revCGF_def {N K d : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (c : Fin K → ℝ) (ψ : ℝ → ℝ) (β ρ δ : ℝ)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K)) (τ : ℝ) :
    revCGF x y c ψ β ρ δ ξ τ =
      Real.log (∫ w, Real.exp (τ * centeredRevLogWeight x y c ψ β ρ δ ξ w)
        ∂continuousPriorMeasure K d) := rfl

theorem constrainedReverseMeasure_eq_tilted_centered {N K d : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β ρ δ : ℝ) (ξ : EuclideanSpace ℝ (Fin N × Fin K)) :
    constrainedReverseMeasure x y c ψ β ρ δ ξ =
      (continuousPriorMeasure K d).tilted (centeredRevLogWeight x y c ψ β ρ δ ξ) := by
  rw [constrainedReverseMeasure_def, posteriorMeasure_def,
    tilted_tilted (integrable_exp_neg_mul_sqLoss x y c hψ β)]
  have h1 : (fun w ↦ -β * sqLoss x y c ψ w) +
      (fun w ↦ -(ρ / 2) * ‖ξ - dataLinearMap x w‖ ^ 2 - logCouplingNormConst x ρ δ w) =
      revLogWeight x y c ψ β ρ δ ξ := by
    ext w; simp [revLogWeight_def]; ring
  rw [h1]
  have h2 : centeredRevLogWeight x y c ψ β ρ δ ξ =
      fun w ↦ (-(∫ w', revLogWeight x y c ψ β ρ δ ξ w' ∂continuousPriorMeasure K d)) +
        revLogWeight x y c ψ β ρ δ ξ w := by
    ext w; simp [centeredRevLogWeight_def]; ring
  rw [h2, Measure.tilted_const_add]

/-- **Lemma 4 (`\label{holder_main}`, eq. 628)**: For any integer `ℓ ≥ 2` and any continuous
real-valued functional `f(w)` on `(S^d_1)^K`,
`Var_{p*}(f(w) | ξ) ≤ (E_{P₀}[f(w)^(2ℓ)])^(1/ℓ) * exp(((ℓ-1)/ℓ) Γ_ξ(ℓ/(ℓ-1)) - Γ_ξ(1))`. -/
theorem variance_le_rpow_moment_mul_exp_revCGF {N K d ℓ : ℕ}
    (hN : 1 ≤ N) (hK : 1 ≤ K) (h₁ : 1 ≤ d) (hℓ : 2 ≤ ℓ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (c : Fin K → ℝ)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) (β : ℝ) {ρ δ : ℝ} (hρ : 0 < ρ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (ξ : EuclideanSpace ℝ (Fin N × Fin K))
    {f : EuclideanSpace ℝ (Fin K × Fin d) → ℝ} (hf : Continuous f) :
    variance f (constrainedReverseMeasure x y c ψ β ρ δ ξ) ≤
      (∫ w, f w ^ (2 * ℓ) ∂continuousPriorMeasure K d) ^ ((1 : ℝ) / (ℓ : ℝ)) *
        Real.exp ((((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
          revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
          revCGF x y c ψ β ρ δ ξ 1) := by
  let P₀ := continuousPriorMeasure K d
  let htilde := centeredRevLogWeight x y c ψ β ρ δ ξ
  have hZ_cont : Continuous (logCouplingNormConst x ρ δ) :=
    (contDiff_logCouplingNormConst hN hK h₁ x hρ hδ0 hδ1.le).continuous
  have htilde_cont : Continuous htilde := by
    dsimp only [htilde, centeredRevLogWeight, revLogWeight]
    have h1 : Continuous (fun w ↦ -β * sqLoss x y c ψ w) :=
      continuous_const.mul (continuous_sqLoss x y c hψ)
    have h3 : Continuous fun w ↦ ‖ξ - dataLinearMap x w‖ ^ 2 :=
      (continuous_const.sub (dataLinearMap x).continuous).norm.pow 2
    exact ((h1.sub (continuous_const.mul h3)).sub hZ_cont).sub continuous_const
  have hint_exp (τ : ℝ) : Integrable (fun w ↦ Real.exp (τ * htilde w)) P₀ := by
    obtain ⟨M, hM⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
      (Real.continuous_exp.comp (continuous_const.mul htilde_cont)).continuousOn
    refine Integrable.of_mem_Icc (-M) M
      (Real.continuous_exp.comp (continuous_const.mul htilde_cont)).measurable.aemeasurable ?_
    filter_upwards [ae_mem_productL1Ball_continuousPriorMeasure K d] with w hw
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using hM w hw)
  have hpos_exp (τ : ℝ) : 0 < ∫ w, Real.exp (τ * htilde w) ∂P₀ :=
    integral_exp_pos (hint_exp τ)
  have h1_int : Integrable (fun w ↦ Real.exp (htilde w)) P₀ := by
    simpa [one_mul] using hint_exp 1
  have hrev_eq := constrainedReverseMeasure_eq_tilted_centered x y c hψ β ρ δ ξ
  have hprob_rev : IsProbabilityMeasure (constrainedReverseMeasure x y c ψ β ρ δ ξ) := by
    rw [hrev_eq]; exact isProbabilityMeasure_tilted h1_int
  have h_ae : ∀ᵐ w ∂P₀, w ∈ productL1Ball K d := ae_mem_productL1Ball_continuousPriorMeasure K d
  have h_ae_rev : ∀ᵐ w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ, w ∈ productL1Ball K d := by
    rw [hrev_eq]; exact (tilted_absolutelyContinuous P₀ htilde).ae_le h_ae
  obtain ⟨M_f, hM_f⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn hf.continuousOn
  have hmem2 : MemLp f 2 (constrainedReverseMeasure x y c ψ β ρ δ ξ) :=
    MemLp.of_bound hf.aestronglyMeasurable M_f
      (h_ae_rev.mono fun w hw ↦ hM_f w hw)
  have hvar_le_sq : variance f (constrainedReverseMeasure x y c ψ β ρ δ ξ) ≤
      ∫ w, f w ^ 2 ∂constrainedReverseMeasure x y c ψ β ρ δ ξ := by
    rw [variance_eq_sub hmem2]
    simp only [Pi.pow_apply]
    linarith [sq_nonneg (∫ w, f w ∂constrainedReverseMeasure x y c ψ β ρ δ ξ)]
  have hsq_int_rev : Integrable (fun w ↦ f w ^ 2)
      (constrainedReverseMeasure x y c ψ β ρ δ ξ) := hmem2.integrable_sq
  have hsq_eq : ∫ w, f w ^ 2 ∂constrainedReverseMeasure x y c ψ β ρ δ ξ =
      ∫ w, f w ^ 2 * Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) ∂P₀ := by
    rw [hrev_eq, integral_tilted]
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    have h1_pos : 0 < ∫ w', Real.exp (htilde w') ∂P₀ := by simpa [one_mul] using hpos_exp 1
    dsimp only
    rw [smul_eq_mul, revCGF_def]
    simp_rw [one_mul]
    rw [Real.exp_sub, Real.exp_log h1_pos]
    ring
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hℓ_gt1 : (1 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 1 < ℓ)
  set p : ℝ := (ℓ : ℝ)
  set q : ℝ := (ℓ : ℝ) / ((ℓ : ℝ) - 1)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hℓ_gt1, ?_⟩
    dsimp only [p, q]
    have hsub_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hℓ_pos.ne', hsub_ne]
    ring
  have h_holder := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg (μ := P₀) hpq
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (by
      refine MemLp.of_bound (hf.pow 2).aestronglyMeasurable (M_f ^ 2) ?_
      filter_upwards [h_ae] with w hw
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have habs : |f w| ≤ M_f := by simpa [Real.norm_eq_abs] using hM_f w hw
      have hM_nn : 0 ≤ M_f := (abs_nonneg _).trans habs
      calc f w ^ 2 = |f w| ^ 2 := (sq_abs _).symm
        _ ≤ M_f ^ 2 := by gcongr)
    (by
      have hg_cont : Continuous fun w ↦ Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) :=
        Real.continuous_exp.comp (htilde_cont.sub continuous_const)
      obtain ⟨M_g, hM_g⟩ := (isCompact_productL1Ball K d).exists_bound_of_continuousOn
        hg_cont.continuousOn
      refine MemLp.of_bound hg_cont.aestronglyMeasurable M_g ?_
      filter_upwards [h_ae] with w hw
      exact hM_g w hw)
  have h_factor1 : (∫ w, (f w ^ 2) ^ p ∂P₀) ^ (1 / p) =
      (∫ w, f w ^ (2 * ℓ) ∂P₀) ^ ((1 : ℝ) / (ℓ : ℝ)) := by
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun w ↦ ?_)
    dsimp only [p]
    rw [Real.rpow_natCast, ← pow_mul, mul_comm]
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  have hq_inv : 1 / q = ((ℓ : ℝ) - 1) / (ℓ : ℝ) := by
    dsimp only [q]
    have hsub_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hℓ_pos.ne', hsub_ne]
  have h_factor2 : (∫ w, Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) ^ q ∂P₀) ^ (1 / q) =
      Real.exp ((((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
        revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
        revCGF x y c ψ β ρ δ ξ 1) := by
    have h_int_eq : (∫ w, Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) ^ q ∂P₀) =
        (∫ w, Real.exp (q * htilde w) ∂P₀) *
          Real.exp (-q * revCGF x y c ψ β ρ δ ξ 1) := by
      have h_fn : (fun w ↦ Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) ^ q) =
          fun w ↦ Real.exp (q * htilde w) * Real.exp (-q * revCGF x y c ψ β ρ δ ξ 1) := by
        ext w
        rw [← Real.exp_mul, ← Real.exp_add]
        congr 1; ring
      rw [h_fn, integral_mul_const]
    have hq_cgf : Real.log (∫ w, Real.exp (q * htilde w) ∂P₀) =
        revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) := by
      rw [revCGF_def]
    rw [h_int_eq, Real.mul_rpow (hpos_exp q).le (Real.exp_pos _).le,
      ← Real.exp_mul, ← Real.exp_log (hpos_exp q), hq_cgf, ← Real.exp_mul, ← Real.exp_add,
      hq_inv]
    congr 1
    dsimp only [q]
    have hsub_ne : (ℓ : ℝ) - 1 ≠ 0 := by linarith
    field_simp [hℓ_pos.ne', hsub_ne]
    ring
  calc variance f (constrainedReverseMeasure x y c ψ β ρ δ ξ)
      ≤ ∫ w, f w ^ 2 ∂constrainedReverseMeasure x y c ψ β ρ δ ξ := hvar_le_sq
    _ = ∫ w, f w ^ 2 * Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) ∂P₀ := hsq_eq
    _ ≤ (∫ w, (f w ^ 2) ^ p ∂P₀) ^ (1 / p) *
          (∫ w, Real.exp (htilde w - revCGF x y c ψ β ρ δ ξ 1) ^ q ∂P₀) ^ (1 / q) := h_holder
    _ = (∫ w, f w ^ (2 * ℓ) ∂P₀) ^ ((1 : ℝ) / (ℓ : ℝ)) *
          Real.exp ((((ℓ : ℝ) - 1) / (ℓ : ℝ)) *
            revCGF x y c ψ β ρ δ ξ ((ℓ : ℝ) / ((ℓ : ℝ) - 1)) -
            revCGF x y c ψ β ρ δ ξ 1) := by rw [h_factor1, h_factor2]

/-! ### 2. Appendix Lemma 7 (`\label{cont_dir_lemma}`): Directional Moments on `S^d_1` -/

private lemma multichoose_factorial_le (d ℓ : ℕ) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    (d + ℓ - 1)! * d * d ^ ℓ ≤ (d + 2 * ℓ)! := by
  induction ℓ, hℓ using Nat.le_induction with
  | base =>
    have h1 : d + 1 - 1 = d := Nat.add_sub_cancel d 1
    rw [h1, pow_one, mul_one]
    have hfact : (d + 2 * 1)! = (d + 2) * ((d + 1) * d !) := by
      rw [show d + 2 * 1 = (d + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
    rw [hfact]
    have hquad : d * d ≤ (d + 2) * (d + 1) := by nlinarith
    calc d ! * d * d = d ! * (d * d) := by ring
      _ ≤ d ! * ((d + 2) * (d + 1)) := Nat.mul_le_mul_left _ hquad
      _ = (d + 2) * ((d + 1) * d !) := by ring
  | succ k hk ih =>
    have h1 : d + (k + 1) - 1 = (d + k - 1) + 1 := by omega
    rw [h1, Nat.factorial_succ, pow_succ]
    have hdk : d + k - 1 + 1 = d + k := by omega
    rw [hdk]
    have hfact : (d + 2 * (k + 1))! = (d + 2 * k + 2) * ((d + 2 * k + 1) * (d + 2 * k)!) := by
      rw [show d + 2 * (k + 1) = (d + 2 * k + 1) + 1 by omega,
        Nat.factorial_succ, Nat.factorial_succ]
    rw [hfact]
    have hstep1 : d + k ≤ d + 2 * k + 1 := by omega
    have hstep2 : d ≤ d + 2 * k + 2 := by omega
    calc (d + k) * (d + k - 1)! * d * (d ^ k * d)
        = ((d + k) * d) * ((d + k - 1)! * d * d ^ k) := by ring
      _ ≤ ((d + 2 * k + 1) * (d + 2 * k + 2)) * (d + 2 * k)! :=
          Nat.mul_le_mul (Nat.mul_le_mul hstep1 hstep2) ih
      _ = (d + 2 * k + 2) * ((d + 2 * k + 1) * (d + 2 * k)!) := by ring

private lemma choose_factorial_le (d ℓ : ℕ) (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ) :
    (d + ℓ - 1).choose ℓ * d ! * d ^ ℓ * ℓ ! ≤ (d + 2 * ℓ)! := by
  have hle : ℓ ≤ d + ℓ - 1 := by omega
  have hsub : d + ℓ - 1 - ℓ = d - 1 := by omega
  have hchoose := Nat.choose_mul_factorial_mul_factorial hle
  rw [hsub] at hchoose
  have hdfact : d ! = d * (d - 1)! := by
    cases d with
    | zero => omega
    | succ m => simp [Nat.factorial_succ]
  calc (d + ℓ - 1).choose ℓ * d ! * d ^ ℓ * ℓ !
      = ((d + ℓ - 1).choose ℓ * ℓ ! * (d - 1)!) * d * d ^ ℓ := by
        rw [hdfact]; ring
    _ = (d + ℓ - 1)! * d * d ^ ℓ := by rw [hchoose]
    _ ≤ (d + 2 * ℓ)! := multichoose_factorial_le d ℓ hd hℓ

/-- **Appendix Lemma 7 (`\label{cont_dir_lemma}`, eq. 1081)**: For any `z ∈ [-1, 1]^d` and
`ℓ ≥ 1`, `E_{w ~ Unif(S^d_1)}[⟪z, w⟫^(2ℓ)] ≤ (1 / d^ℓ) * ((2ℓ)! / ℓ!)`. -/
theorem moment_inner_uniformUnitLpBall_le {d ℓ : ℕ} (hd : 1 ≤ d) (hℓ : 1 ≤ ℓ)
    {z : EuclideanSpace ℝ (Fin d)} (hz : ∀ j : Fin d, |z j| ≤ 1) :
    (∫ w, ⟪z, w⟫ ^ (2 * ℓ) ∂Convex.uniformBodyMeasure (unitLpBall d 1)) ≤
      (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) := by
  have hvol_pos : 0 < volume.real (unitLpBall d 1) := by
    rw [volume_real_unitLpBall d zero_lt_one]
    positivity
  have hvol_eq : volume.real (unitLpBall d 1) = (2 : ℝ) ^ d / (d ! : ℝ) := by
    rw [volume_real_unitLpBall d zero_lt_one]
    simp [Real.Gamma_nat_eq_factorial, add_comm, div_eq_mul_inv]
  rw [Convex.integral_uniformBodyMeasure_eq, smul_eq_mul]
  have hexpand : ∀ w : EuclideanSpace ℝ (Fin d),
      ⟪z, w⟫ ^ (2 * ℓ) =
        ∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (2 * ℓ),
          (Nat.multinomial Finset.univ r : ℝ) * (∏ j : Fin d, z j ^ r j) * monomialEval r w := by
    intro w
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, mul_comm (w _)]
    rw [Finset.sum_pow_eq_sum_piAntidiag]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp only [mul_pow, Finset.prod_mul_distrib, monomialEval_apply, mul_assoc]
  simp_rw [hexpand]
  have hint_r (r : Fin d → ℕ) : IntegrableOn
      (fun w ↦ (Nat.multinomial Finset.univ r : ℝ) * (∏ j : Fin d, z j ^ r j) *
        monomialEval r w) (unitLpBall d 1) :=
    ((continuous_const.mul (continuous_monomialEval r)).continuousOn.integrableOn_compact
      (isCompact_unitLpBall d zero_lt_one))
  rw [integral_finsetSum _ fun r _ ↦ hint_r r]
  simp_rw [integral_const_mul]
  let S_even : Finset (Fin d → ℕ) :=
    (Finset.piAntidiag (Finset.univ : Finset (Fin d)) ℓ).map
      ⟨(2 • ·), nsmul_right_injective two_ne_zero⟩
  have hS_sub : S_even ⊆ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (2 * ℓ) := by
    intro r hr
    rw [Finset.mem_map] at hr
    rcases hr with ⟨m, hm, rfl⟩
    rw [Finset.mem_piAntidiag] at hm ⊢
    refine ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩
    change ∑ j : Fin d, 2 * m j = 2 * ℓ
    rw [← Finset.mul_sum, show ∑ j : Fin d, m j = ℓ from hm.1]
  have hsum_even :
      (∑ r ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (2 * ℓ),
        (Nat.multinomial Finset.univ r : ℝ) * (∏ j : Fin d, z j ^ r j) *
          ∫ w in unitLpBall d 1, monomialEval r w) =
      ∑ r ∈ S_even,
        (Nat.multinomial Finset.univ r : ℝ) * (∏ j : Fin d, z j ^ r j) *
          ∫ w in unitLpBall d 1, monomialEval r w := by
    symm
    refine Finset.sum_subset hS_sub fun r hr hnot ↦ ?_
    have hnot_all_even : ¬ ∀ j : Fin d, Even (r j) := by
      intro hall
      apply hnot
      rw [Finset.mem_map]
      refine ⟨fun j ↦ r j / 2, Finset.mem_piAntidiag.mpr ⟨?_, fun _ _ ↦ Finset.mem_univ _⟩, ?_⟩
      · have hsum : 2 * ∑ j : Fin d, r j / 2 = 2 * ℓ := by
          rw [Finset.mul_sum, ← (Finset.mem_piAntidiag.mp hr).1]
          exact Finset.sum_congr rfl fun j _ ↦ by obtain ⟨a, ha⟩ := hall j; omega
        omega
      · ext j; obtain ⟨a, ha⟩ := hall j; simp [ha]; omega
    push Not at hnot_all_even
    rcases hnot_all_even with ⟨j, hj⟩
    rw [setIntegral_unitLpBall_monomialEval_eq_zero_of_odd zero_lt_one ⟨j, hj⟩, mul_zero]
  rw [hsum_even, Finset.sum_map]
  have hterm_le (m : Fin d → ℕ) (hm : m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) ℓ) :
      (volume.real (unitLpBall d 1))⁻¹ *
        ((Nat.multinomial Finset.univ (2 • m) : ℝ) * (∏ j : Fin d, z j ^ ((2 • m) j)) *
          ∫ w in unitLpBall d 1, monomialEval (2 • m) w) ≤
      (d ! : ℝ) * (((2 * ℓ)! : ℝ) / ((d + 2 * ℓ)! : ℝ)) := by
    rw [Finset.mem_piAntidiag] at hm
    have heven : ∀ j : Fin d, Even ((2 • m) j) := fun j ↦ even_two_mul (m j)
    have hsum_r : ∑ j : Fin d, (2 • m) j = 2 * ℓ := by
      change ∑ j : Fin d, 2 * m j = 2 * ℓ
      rw [← Finset.mul_sum, show ∑ j : Fin d, m j = ℓ from hm.1]
    have hmon := setIntegral_unitLpBall_monomialEval_eq_of_even (n := d) zero_lt_one heven
    rw [hsum_r, one_pow] at hmon
    simp only [div_one] at hmon
    have hgamma_den : Real.Gamma (1 + ((d : ℝ) + ((2 * ℓ : ℕ) : ℝ))) = ((d + 2 * ℓ)! : ℝ) := by
      have : 1 + ((d : ℝ) + ((2 * ℓ : ℕ) : ℝ)) = ((d + 2 * ℓ : ℕ) : ℝ) + 1 := by
        push_cast; ring
      rw [this, Real.Gamma_nat_eq_factorial]
    have hgamma_prod : (∏ j : Fin d, Real.Gamma (1 + (((2 • m) j : ℕ) : ℝ))) =
        ∏ j : Fin d, (((2 * m j)! : ℝ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have : 1 + (((2 • m) j : ℕ) : ℝ) = ((2 * m j : ℕ) : ℝ) + 1 := by
        change 1 + ((2 * m j : ℕ) : ℝ) = _; push_cast; ring
      rw [this, Real.Gamma_nat_eq_factorial]
    rw [hgamma_den, hgamma_prod] at hmon
    have hmult_spec : (Nat.multinomial Finset.univ (2 • m) : ℝ) *
        (∏ j : Fin d, (((2 * m j)! : ℝ))) = ((2 * ℓ)! : ℝ) := by
      have hnat := Nat.multinomial_spec Finset.univ (2 • m)
      rw [hsum_r, mul_comm] at hnat
      exact_mod_cast hnat
    have hz_prod : ∏ j : Fin d, z j ^ ((2 • m) j) ≤ 1 := by
      refine le_trans (Finset.prod_le_prod₀ (g := fun _ ↦ (1 : ℝ)) (fun j _ ↦ ?_)
        (fun j _ ↦ ?_)) (by simp)
      · simp only [Pi.smul_apply, smul_eq_mul, pow_mul]
        exact pow_nonneg (sq_nonneg _) _
      · simp only [Pi.smul_apply, smul_eq_mul, pow_mul]
        have hsq : z j ^ 2 ≤ 1 := by
          have := abs_le.mp (hz j)
          nlinarith
        exact pow_le_one₀ (sq_nonneg _) hsq
    rw [hvol_eq, hmon]
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hfac_ne : ((d + 2 * ℓ)! : ℝ) ≠ 0 := by positivity
    have hsimpl : ((2 : ℝ) ^ d / (d ! : ℝ))⁻¹ *
        ((Nat.multinomial Finset.univ (2 • m) : ℝ) * (∏ j : Fin d, z j ^ ((2 • m) j)) *
          ((2 : ℝ) ^ d * (((d + 2 * ℓ)! : ℝ))⁻¹ * ∏ j : Fin d, (((2 * m j)! : ℝ)))) =
        (∏ j : Fin d, z j ^ ((2 • m) j)) *
          ((d ! : ℝ) * (((2 * ℓ)! : ℝ) / ((d + 2 * ℓ)! : ℝ))) := by
      calc ((2 : ℝ) ^ d / (d ! : ℝ))⁻¹ *
            ((Nat.multinomial Finset.univ (2 • m) : ℝ) * (∏ j : Fin d, z j ^ ((2 • m) j)) *
              ((2 : ℝ) ^ d * (((d + 2 * ℓ)! : ℝ))⁻¹ * ∏ j : Fin d, (((2 * m j)! : ℝ))))
          = ((2 : ℝ) ^ d)⁻¹ * (2 : ℝ) ^ d * (∏ j : Fin d, z j ^ ((2 • m) j)) *
              ((d ! : ℝ) * ((Nat.multinomial Finset.univ (2 • m) : ℝ) *
                ∏ j : Fin d, (((2 * m j)! : ℝ))) * (((d + 2 * ℓ)! : ℝ))⁻¹) := by
            rw [inv_div]; ring
        _ = 1 * (∏ j : Fin d, z j ^ ((2 • m) j)) *
              ((d ! : ℝ) * ((2 * ℓ)! : ℝ) * (((d + 2 * ℓ)! : ℝ))⁻¹) := by
            rw [inv_mul_cancel₀ h2d_ne, hmult_spec]
        _ = (∏ j : Fin d, z j ^ ((2 • m) j)) *
              ((d ! : ℝ) * (((2 * ℓ)! : ℝ) / ((d + 2 * ℓ)! : ℝ))) := by
            rw [one_mul, div_eq_mul_inv]; ring
    rw [hsimpl]
    exact mul_le_of_le_one_left (by positivity) hz_prod
  have hcard : (Finset.piAntidiag (Finset.univ : Finset (Fin d)) ℓ).card =
      (d + ℓ - 1).choose ℓ := by
    rw [← Finset.map_sym_eq_piAntidiag Finset.univ ℓ, Finset.card_map, Finset.sym_univ,
      Finset.card_univ, Sym.card_sym_eq_choose, Fintype.card_fin]
  rw [Finset.mul_sum]
  calc ∑ m ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) ℓ,
        (volume.real (unitLpBall d 1))⁻¹ *
          ((Nat.multinomial Finset.univ (2 • m) : ℝ) * (∏ j : Fin d, z j ^ ((2 • m) j)) *
            ∫ w in unitLpBall d 1, monomialEval (2 • m) w)
      ≤ ∑ _ ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) ℓ,
          ((d ! : ℝ) * (((2 * ℓ)! : ℝ) / ((d + 2 * ℓ)! : ℝ))) :=
        Finset.sum_le_sum hterm_le
    _ = ((d + ℓ - 1).choose ℓ : ℝ) * ((d ! : ℝ) * (((2 * ℓ)! : ℝ) / ((d + 2 * ℓ)! : ℝ))) := by
        rw [Finset.sum_const, hcard, nsmul_eq_mul]
    _ ≤ (1 / (d : ℝ) ^ ℓ) * (((2 * ℓ)! : ℝ) / (ℓ ! : ℝ)) := by
        have hnat_bound : ((d + ℓ - 1).choose ℓ : ℝ) * (d ! : ℝ) * (d : ℝ) ^ ℓ * (ℓ ! : ℝ) ≤
            ((d + 2 * ℓ)! : ℝ) := by
          exact_mod_cast choose_factorial_le d ℓ hd hℓ
        have hd_pos : (0 : ℝ) < (d : ℝ) ^ ℓ := by
          have : (0 : ℝ) < d := Nat.cast_pos.mpr hd
          positivity
        have hfac1 : (0 : ℝ) < ((d + 2 * ℓ)! : ℝ) := by positivity
        have hfac2 : (0 : ℝ) < (ℓ ! : ℝ) := by positivity
        conv_lhs => rw [← mul_div_assoc, ← mul_div_assoc]
        conv_rhs => rw [div_mul_div_comm, one_mul]
        rw [div_le_div_iff₀ hfac1 (mul_pos hd_pos hfac2)]
        have h2ℓ_nn : (0 : ℝ) ≤ ((2 * ℓ)! : ℝ) := by positivity
        calc ((d + ℓ - 1).choose ℓ : ℝ) * ((d ! : ℝ) * ((2 * ℓ)! : ℝ)) *
              ((d : ℝ) ^ ℓ * (ℓ ! : ℝ))
            = (((d + ℓ - 1).choose ℓ : ℝ) * (d ! : ℝ) * (d : ℝ) ^ ℓ * (ℓ ! : ℝ)) *
                ((2 * ℓ)! : ℝ) := by ring
          _ ≤ ((d + 2 * ℓ)! : ℝ) * ((2 * ℓ)! : ℝ) :=
              mul_le_mul_of_nonneg_right hnat_bound h2ℓ_nn
          _ = ((2 * ℓ)! : ℝ) * ((d + 2 * ℓ)! : ℝ) := by ring


end Papers.arxiv_2411_17667

end

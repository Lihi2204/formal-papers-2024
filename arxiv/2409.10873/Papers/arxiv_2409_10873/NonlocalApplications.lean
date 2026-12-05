module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.NonlocalCommutators

import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Nonlocal Spectral Localization, Dispersive, Tail, and Strichartz Estimates

This module specializes the abstract spectral localization theory to multiplication reference
operators `M_φ` and distance functions `d_X` on `L²`, proving the general height-profile estimate
(`thmLocGen`, Theorem 4.1 / Eq. `(MVE0)`), the exterior distance localization estimate (`corMVE`,
Corollary 4.1 / Eq. `(MVE)`), their nonlocal Schur-operator realizations (`thmLocGen_nonlocal`,
`corMVE_nonlocal`), and the sharp `L²`-dispersive, probability-tail, and `L^p_t L²_x`
Strichartz-type tail bounds (`locEstL2_sharp`, `tailEst_sharp`, `strichartzTailEst_sharp`,
`strichartzTailEst_of_double_order`) from Sections 1 and 4 of Jingxuan Zhang, *"Spectral
localization estimates for abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean
with standard axioms.

## Main declarations

* **Section 4.1 (`Theorem 4.1` and `Corollary 4.1`):**
  `thmLocGen`, `thmLocGen_nonlocal`, `corMVE`, `corMVE_nonlocal`.
* **Section 1 dispersive, Markov tail, and Strichartz estimates:**
  `locEstL2_sharp`, `tailEst_sharp`, `strichartzTailEst_sharp`, `strichartzTailEst_of_double_order`.

## Source correspondence

* Section 1, Eqs. `(locEstL2)`, `(StrEst)`, and `(tailEst)` (`MVENonLoc7.tex`, lines 473–492).
  Under commutator order `n + 1`, `strichartzTailEst_sharp` establishes `(StrEst)` for all
  `p > 2 / n`; under doubled order `2n + 1`, `strichartzTailEst_of_double_order` establishes the
  full range `p > 1 / n`.
* Section 4.1, Theorem 4.1 (`thmLocGen`, Eq. `(MVE0)`, lines 1618–1626) and Corollary 4.1
  (Eq. `(MVE)`, lines 1658–1667).

## Formalization notes

* Section 1, Eqs. `(locEstL2)` (line 476) and `(tailEst)` (line 487) state `C ‖ψ₀‖_{L²}` linearly
  on the right-hand side instead of the sharp quadratic bound `C ‖ψ₀‖_{L²}²` proved in
  `locEstL2_sharp` and `tailEst_sharp` (see `ErrataWitnessesTail.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ENNReal NNReal ContDiff BigOperators Interval

/-! ### 1. General Height-Profile Localization (`thmLocGen`) and Distance-Cone Estimates -/

section NonlocalLocalization

private lemma re_inner_le_of_le' {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hpos
  linarith

/-- **Section 4.1, Theorem 4.1 (`thmLocGen`, Eq. `(MVE0)`):** for a self-adjoint Hamiltonian `H₀`
on `Lp ℂ 2 μ`, measurable real profile `φ` preserving `H₀.domain` under `(z - M_φ)⁻¹`, and
self-adjoint strongly continuous potential `V(t)` commuting with `M_φ` (`[V(t), M_φ] = 0`), any
solution `ψ_t = U(t, 0) ψ₀` obeys `∫_{φ > f(t)} ‖ψ_t‖² ≤ (1 + C(f(t) - c|t|)⁻¹) ∫_{φ > 0} ‖ψ₀‖²
+ C|t|(f(t) - c|t|)⁻⁽ⁿ⁺¹⁾ ‖ψ₀‖²` whenever `f(t) > c|t|` and `t ≠ 0`. -/
theorem thmLocGen {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {H₀ : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hH₀ : IsSelfAdjoint H₀)
    {φ : α → ℝ} (hφ : Measurable φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 →
      ∀ x ∈ H₀.domain, (mulRealLp μ φ).resolvent z x ∈ H₀.domain)
    {V : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hVs : ∀ z : Lp ℂ 2 μ, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM (mulRealLp μ φ) (V τ) 0)
    {B : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator (mulRealLp μ φ) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq (mulRealLp μ φ) B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (t : ℝ), t ≠ 0 → c * |t| < f t → ∀ ψ₀ : Lp ℂ 2 μ,
      ∫ x in φ ⁻¹' Set.Ioi (f t),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
            α → ℂ) x‖ ^ 2 ∂μ ≤
        (1 + C * (f t - c * |t|)⁻¹) *
            ∫ x in φ ⁻¹' Set.Ioi 0, ‖(ψ₀ : α → ℂ) x‖ ^ 2 ∂μ +
          C * |t| * ((f t - c * |t|)⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
  have hφ_sa : IsSelfAdjoint (mulRealLp μ φ) := isSelfAdjoint_mulRealLp μ φ hφ.aemeasurable
  have hme := thmME_interaction H₀ hH₀ hVs hVb hV_sa hn1 (C_V := 0)
    (G := fun _ ↦ (0 : ℝ)) le_rfl (fun _ ↦ le_rfl) (integrable_zero _ _ _) (by simp)
    (fun c' _ ↦ isDifferentialRME_of_commutators hH₀ hφ_sa hinv hVs hVb hV_sa hBV
      (BV := 0) (G := fun _ ↦ (0 : ℝ)) (fun _ ↦ by simp) hn1 hHB hB hκ)
    (fun c' _ ↦ isDifferentialRME_neg_of_commutators hH₀ hφ_sa hinv hVs hVb hV_sa hBV
      (BV := 0) (G := fun _ ↦ (0 : ℝ)) (fun _ ↦ by simp) hn1 hHB hB hκ)
  obtain ⟨C, hC, hbd⟩ := thmAP_general_height le_rfl hme hc
  refine ⟨C, hC, fun f t _ hft ψ₀ ↦ ?_⟩
  have hre := re_inner_le_of_le' (hbd f t hft) ψ₀
  simp only [Complex.ofReal_zero, zero_smul, add_zero, add_apply, inner_add_right,
    Complex.add_re, smul_apply, inner_smul_right, one_apply_eq_self, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, LinearPMap.heisenbergEvol_apply,
    ContinuousLinearMap.adjoint_inner_right] at hre
  rw [← norm_sq_spectralUpperProj_apply (mulRealLp μ φ) hφ_sa 0 ψ₀,
    ← norm_sq_spectralUpperProj_apply (mulRealLp μ φ) hφ_sa (f t),
    ← RCLike.re_to_complex, inner_self_eq_norm_sq,
    norm_sq_spectralUpperProj_mulRealLp μ φ hφ 0 ψ₀,
    norm_sq_spectralUpperProj_mulRealLp μ φ hφ (f t)] at hre
  nlinarith

/-- Nonlocal Schur specialization of `thmLocGen` (`Theorem 4.1`) for `H₀ = nonlocalPMap W₀ K`,
a real-valued `L∞` multiplication potential `V(t) = Lp.mulOp (W t)`, and an `L`-Lipschitz
profile `φ` obeying Schur moment bounds `(A_m, B_m)` up to order `n + 1`. -/
theorem thmLocGen_nonlocal {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    {μ : Measure α} [SFinite μ]
    {W₀ : Lp ℂ ∞ μ} (hW₀ : ∀ᵐ x ∂μ, (W₀ x).im = 0)
    {K : α → α → ℂ} (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℕ → ℝ≥0}
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A 0) (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B 0)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2))
    {W : ℝ → Lp ℂ ∞ μ} (hW_im : ∀ τ, ∀ᵐ x ∂μ, (W τ x).im = 0)
    (hW_cont : ∀ z : Lp ℂ 2 μ, Continuous (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ) z))
    (hW_bdd : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖W τ‖ ≤ M)
    {φ : α → ℝ} (hφ : Measurable φ) {L : ℝ} (hL : 0 ≤ L)
    (hφ_lip : ∀ x y, |φ y - φ x| ≤ L * dist x y)
    {n : ℕ} (hn1 : 1 ≤ n)
    (hA : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ A m)
    (hB : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ B m)
    {κ c : ℝ} (hκ : L * Real.sqrt ((A 1 : ℝ) * (B 1 : ℝ)) ≤ κ) (hc : κ < c) :
    let H₀ := nonlocalPMap W₀ K hK₀ hA₀ hB₀
    let hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_nonlocalPMap hW₀ hK₀ hA₀ hB₀ hK_sym
    let V : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun τ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ)
    let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M := fun a b ↦
      let ⟨M, hM⟩ := hW_bdd a b
      ⟨M, fun τ hτ ↦ (Lp.norm_mulOp_le (W τ)).trans (hM τ hτ)⟩
    ∃ C > 0, ∀ (f : ℝ → ℝ) (t : ℝ), t ≠ 0 → c * |t| < f t → ∀ ψ₀ : Lp ℂ 2 μ,
      ∫ x in φ ⁻¹' Set.Ioi (f t),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hW_cont hVb t 0 ψ₀ :
            α → ℂ) x‖ ^ 2 ∂μ ≤
        (1 + C * (f t - c * |t|)⁻¹) *
            ∫ x in φ ⁻¹' Set.Ioi 0, ‖(ψ₀ : α → ℂ) x‖ ^ 2 ∂μ +
          C * |t| * ((f t - c * |t|)⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
  intro H₀ hH₀ V hVb
  obtain ⟨B_op, hHB, hB_seq, hB_norm⟩ :=
    lemA1_lipschitz_schur hW₀ hK₀ hA₀ hB₀ hK_sym hφ hL hφ_lip n hA hB
  exact thmLocGen hH₀ hφ (resolvent_inv_nonlocalPMap W₀ K hK₀ hA₀ hB₀ _) hW_cont hVb
    (fun τ ↦ isSelfAdjoint_mulOp_of_ae_im_eq_zero (hW_im τ))
    (fun τ ↦ hasBoundedCommutatorCLM_mulOp (W τ) φ)
    hn1 hHB hB_seq ((hB_norm 1 le_rfl (Nat.succ_pos n)).trans (by simpa using hκ)) hc

/-- **Section 4.1, Corollary 4.1 (`(MVE)`):** exterior distance-profile localization for
`φ(x) = Metric.infDist x X` and arbitrary subset `X`, replacing `∫_{X_0^c} ‖ψ₀‖²` by the sharp
outer-domain norm `∫_{Xᶜ} ‖ψ₀‖²`. -/
theorem corMVE {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {H₀ : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hH₀ : IsSelfAdjoint H₀) (X : Set α)
    (hinv : ∀ z : ℂ, z.im ≠ 0 →
      ∀ x ∈ H₀.domain, (mulRealLp μ fun y ↦ Metric.infDist y X).resolvent z x ∈ H₀.domain)
    {V : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ}
    (hVs : ∀ z : Lp ℂ 2 μ, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM (mulRealLp μ fun y ↦ Metric.infDist y X)
      (V τ) 0)
    {B : ℕ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator (mulRealLp μ fun y ↦ Metric.infDist y X) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq (mulRealLp μ fun y ↦ Metric.infDist y X) B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (t : ℝ), t ≠ 0 → c * |t| < f t → ∀ ψ₀ : Lp ℂ 2 μ,
      ∫ x in exteriorSet X (f t),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
            α → ℂ) x‖ ^ 2 ∂μ ≤
        (1 + C * (f t - c * |t|)⁻¹) * ∫ x in Xᶜ, ‖(ψ₀ : α → ℂ) x‖ ^ 2 ∂μ +
          C * |t| * ((f t - c * |t|)⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
  have hd_meas : Measurable (fun y : α ↦ Metric.infDist y X) :=
    (Metric.continuous_infDist_pt X).measurable
  obtain ⟨C, hC, hbd⟩ := thmLocGen hH₀ hd_meas hinv hVs hVb hV_sa hBV hn1 hHB hB hκ hc
  refine ⟨C, hC, fun f t ht hft ψ₀ ↦ (hbd f t ht hft ψ₀).trans ?_⟩
  have hpref : 0 ≤ 1 + C * (f t - c * |t|)⁻¹ := by
    have : 0 < f t - c * |t| := sub_pos.mpr hft
    positivity
  have hcompl : ∫ x in exteriorSet X 0, ‖(ψ₀ : α → ℂ) x‖ ^ 2 ∂μ ≤
      ∫ x in Xᶜ, ‖(ψ₀ : α → ℂ) x‖ ^ 2 ∂μ := by
    rw [← norm_sq_spectralUpperProj_infDist_eq μ X 0 ψ₀]
    exact norm_sq_spectralUpperProj_infDist_zero_le_setIntegral μ X ψ₀
  have heq : (fun y : α ↦ Metric.infDist y X) ⁻¹' Set.Ioi (f t) = exteriorSet X (f t) := rfl
  have heq0 : (fun y : α ↦ Metric.infDist y X) ⁻¹' Set.Ioi 0 = exteriorSet X 0 := rfl
  rw [heq, heq0] at *
  gcongr

/-- Nonlocal Schur specialization of `corMVE` (`Corollary 4.1`) for `H₀ = nonlocalPMap W₀ K` and
`V(t) = Lp.mulOp (W t)`. -/
theorem corMVE_nonlocal {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] {μ : Measure α} [SFinite μ]
    {W₀ : Lp ℂ ∞ μ} (hW₀ : ∀ᵐ x ∂μ, (W₀ x).im = 0)
    {K : α → α → ℂ} (hK₀ : AEStronglyMeasurable (uncurry K) (μ.prod μ)) {A B : ℕ → ℝ≥0}
    (hA₀ : ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ ∂μ ≤ A 0) (hB₀ : ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ ∂μ ≤ B 0)
    (hK_sym : ∀ᵐ p ∂(μ.prod μ), K p.2 p.1 = starRingEnd ℂ (K p.1 p.2))
    {W : ℝ → Lp ℂ ∞ μ} (hW_im : ∀ τ, ∀ᵐ x ∂μ, (W τ x).im = 0)
    (hW_cont : ∀ z : Lp ℂ 2 μ, Continuous (fun τ : ℝ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ) z))
    (hW_bdd : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖W τ‖ ≤ M)
    (X : Set α) {n : ℕ} (hn1 : 1 ≤ n)
    (hA : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ x ∂μ, ∫⁻ y, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ A m)
    (hB : ∀ m ∈ Finset.Icc 1 (n + 1),
      ∀ᵐ y ∂μ, ∫⁻ x, ‖K x y‖ₑ * ENNReal.ofReal (dist x y ^ m) ∂μ ≤ B m)
    {κ c : ℝ} (hκ : Real.sqrt ((A 1 : ℝ) * (B 1 : ℝ)) ≤ κ) (hc : κ < c) :
    let H₀ := nonlocalPMap W₀ K hK₀ hA₀ hB₀
    let hH₀ : IsSelfAdjoint H₀ := isSelfAdjoint_nonlocalPMap hW₀ hK₀ hA₀ hB₀ hK_sym
    let V : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ := fun τ ↦ Lp.mulOp (E := ℂ) (p := 2) (W τ)
    let hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M := fun a b ↦
      let ⟨M, hM⟩ := hW_bdd a b
      ⟨M, fun τ hτ ↦ (Lp.norm_mulOp_le (W τ)).trans (hM τ hτ)⟩
    ∃ C > 0, ∀ (f : ℝ → ℝ) (t : ℝ), t ≠ 0 → c * |t| < f t → ∀ ψ₀ : Lp ℂ 2 μ,
      ∫ x in exteriorSet X (f t),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hW_cont hVb t 0 ψ₀ :
            α → ℂ) x‖ ^ 2 ∂μ ≤
        (1 + C * (f t - c * |t|)⁻¹) * ∫ x in Xᶜ, ‖(ψ₀ : α → ℂ) x‖ ^ 2 ∂μ +
          C * |t| * ((f t - c * |t|)⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
  intro H₀ hH₀ V hVb
  have hd_meas : Measurable (fun x : α ↦ Metric.infDist x X) :=
    (Metric.continuous_infDist_pt X).measurable
  have hd_lip : ∀ x y : α, |Metric.infDist y X - Metric.infDist x X| ≤ 1 * dist x y :=
    fun x y ↦ by
      rw [one_mul, ← Real.dist_eq, dist_comm x y]
      simpa using (Metric.lipschitz_infDist_pt X).dist_le_mul y x
  obtain ⟨B_op, hHB, hB_seq, hB_norm⟩ :=
    lemA1_lipschitz_schur hW₀ hK₀ hA₀ hB₀ hK_sym hd_meas zero_le_one hd_lip n hA hB
  exact corMVE hH₀ X (resolvent_inv_nonlocalPMap W₀ K hK₀ hA₀ hB₀ _) hW_cont hVb
    (fun τ ↦ isSelfAdjoint_mulOp_of_ae_im_eq_zero (hW_im τ))
    (fun τ ↦ hasBoundedCommutatorCLM_mulOp (W τ) (fun y ↦ Metric.infDist y X))
    hn1 hHB hB_seq ((hB_norm 1 le_rfl (Nat.succ_pos n)).trans (by simpa using hκ)) hc

end NonlocalLocalization

/-! ### 2. Sharp Dispersive `L²`, Probability-Tail, and Strichartz Estimates -/

section IntroductionEstimates

private lemma lowerSemicontinuous_norm_spectralUpperProj_infDist
    {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [OpensMeasurableSpace α]
    {μ : Measure α} {H₀ : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ} (hH₀ : IsSelfAdjoint H₀)
    {V : ℝ → Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ} (hVs : ∀ z, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (X : Set α) (c : ℝ) (ψ₀ : Lp ℂ 2 μ) :
    let hf : Measurable (fun y : α ↦ Metric.infDist y X) :=
      (Metric.continuous_infDist_pt X).measurable
    let hφ_sa : IsSelfAdjoint (mulRealLp μ fun y : α ↦ Metric.infDist y X) :=
      isSelfAdjoint_mulRealLp μ _ hf.aemeasurable
    LowerSemicontinuous fun t : ℝ ↦
      ‖spectralUpperProj (mulRealLp μ fun y : α ↦ Metric.infDist y X) hφ_sa (c * |t|)
        (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ := by
  intro hf hφ_sa t₀ r hr
  rcases lt_or_ge r 0 with hr_neg | hr_nn
  · exact Eventually.of_forall fun t ↦ hr_neg.trans_le (norm_nonneg _)
  · set φ_op := mulRealLp μ fun y : α ↦ Metric.infDist y X
    set U := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb
    set ψ_t₀ := U t₀ 0 ψ₀
    have hr_lt : r < ‖spectralUpperProj φ_op hφ_sa (c * |t₀|) ψ_t₀‖ := hr
    have hr_sq : r ^ 2 < ‖spectralUpperProj φ_op hφ_sa (c * |t₀|) ψ_t₀‖ ^ 2 := by
      nlinarith [norm_nonneg (spectralUpperProj φ_op hφ_sa (c * |t₀|) ψ_t₀)]
    let F_lim : α → ℝ := (exteriorSet X (c * |t₀|)).indicator fun y ↦ ‖(ψ_t₀ : α → ℂ) y‖ ^ 2
    let F_seq : ℕ → α → ℝ := fun m ↦
      (exteriorSet X (c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹)).indicator fun y ↦ ‖(ψ_t₀ : α → ℂ) y‖ ^ 2
    have hψ_sq : Integrable (fun y : α ↦ ‖(ψ_t₀ : α → ℂ) y‖ ^ 2) μ :=
      (Lp.memLp ψ_t₀).norm.integrable_sq
    have htend_int : Tendsto (fun m : ℕ ↦ ∫ y, F_seq m y ∂μ) atTop (𝓝 (∫ y, F_lim y ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun y ↦ ‖(ψ_t₀ : α → ℂ) y‖ ^ 2)
        (fun m ↦ hψ_sq.aestronglyMeasurable.indicator
          (measurableSet_exteriorSet X (c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹)))
        hψ_sq (fun m ↦ Eventually.of_forall fun y ↦ ?_) (Eventually.of_forall fun y ↦ ?_)
      · dsimp only [F_seq]
        by_cases h : y ∈ exteriorSet X (c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹)
        · rw [Set.indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
        · rw [Set.indicator_of_notMem h, norm_zero]
          exact sq_nonneg _
      · by_cases hy : y ∈ exteriorSet X (c * |t₀|)
        · have hpos : 0 < Metric.infDist y X - c * |t₀| := sub_pos.mpr hy
          obtain ⟨m₀, hm₀⟩ := exists_nat_one_div_lt hpos
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop m₀] with m hm
          have hlt : ((m + 1 : ℕ) : ℝ)⁻¹ < Metric.infDist y X - c * |t₀| := by
            have hle : ((m + 1 : ℕ) : ℝ)⁻¹ ≤ ((m₀ + 1 : ℕ) : ℝ)⁻¹ := by
              rw [inv_le_inv₀ (by positivity) (by positivity)]
              exact_mod_cast Nat.succ_le_succ hm
            exact hle.trans_lt (by simpa [one_div] using hm₀)
          have hym : y ∈ exteriorSet X (c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹) := by
            change c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹ < Metric.infDist y X
            linarith
          dsimp only [F_seq, F_lim]
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hym]
        · have hnot : ∀ m : ℕ, y ∉ exteriorSet X (c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹) := by
            intro m hm
            have h1 : 0 < ((m + 1 : ℕ) : ℝ)⁻¹ := by positivity
            exact hy (by change c * |t₀| < Metric.infDist y X; linarith [show
              c * |t₀| + ((m + 1 : ℕ) : ℝ)⁻¹ < Metric.infDist y X from hm])
          refine tendsto_const_nhds.congr fun m ↦ ?_
          dsimp only [F_seq, F_lim]
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem (hnot m)]
    have hlim_eq : ∫ y, F_lim y ∂μ = ‖spectralUpperProj φ_op hφ_sa (c * |t₀|) ψ_t₀‖ ^ 2 := by
      rw [integral_indicator (measurableSet_exteriorSet X (c * |t₀|)),
        norm_sq_spectralUpperProj_infDist_eq μ X (c * |t₀|) ψ_t₀]
    rw [hlim_eq] at htend_int
    obtain ⟨m, hm⟩ := (Filter.Tendsto.eventually htend_int (Ioi_mem_nhds hr_sq)).exists
    set ε : ℝ := ((m + 1 : ℕ) : ℝ)⁻¹
    have hε : 0 < ε := by positivity
    have hr_eps : r < ‖spectralUpperProj φ_op hφ_sa (c * |t₀| + ε) ψ_t₀‖ := by
      have hm' : r ^ 2 < ‖spectralUpperProj φ_op hφ_sa (c * |t₀| + ε) ψ_t₀‖ ^ 2 := by
        dsimp only [F_seq] at hm
        rwa [integral_indicator (measurableSet_exteriorSet X _),
          ← norm_sq_spectralUpperProj_infDist_eq μ X (c * |t₀| + ε) ψ_t₀] at hm
      exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hm'
    have hcont_proj : Continuous fun t : ℝ ↦
        ‖spectralUpperProj φ_op hφ_sa (c * |t₀| + ε) (U t 0 ψ₀)‖ :=
      ((spectralUpperProj φ_op hφ_sa (c * |t₀| + ε)).continuous.comp
        ((LinearPMap.continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb ψ₀).comp
          (continuous_id.prodMk continuous_const))).norm
    have hcont_rad : Continuous fun t : ℝ ↦ c * |t| := continuous_const.mul continuous_abs
    filter_upwards [(hcont_proj.continuousAt.tendsto.eventually (Ioi_mem_nhds hr_eps)),
      (hcont_rad.continuousAt.tendsto.eventually (Iic_mem_nhds (by linarith : c * |t₀| <
        c * |t₀| + ε)))] with t ht1 ht2
    have hproj_le : ‖spectralUpperProj φ_op hφ_sa (c * |t₀| + ε) (U t 0 ψ₀)‖ ^ 2 ≤
        ‖spectralUpperProj φ_op hφ_sa (c * |t|) (U t 0 ψ₀)‖ ^ 2 := by
      rw [norm_sq_spectralUpperProj_apply φ_op hφ_sa (c * |t₀| + ε),
        norm_sq_spectralUpperProj_apply φ_op hφ_sa (c * |t|)]
      exact re_inner_le_of_le' (spectralUpperProj_anti φ_op hφ_sa ht2) (U t 0 ψ₀)
    exact ht1.trans_le (le_of_sq_le_sq hproj_le (norm_nonneg _))

/-- **Section 1, Eq. `(locEstL2)` (sharp quadratic form):** under order `n + 1` commutators with
`d_X` and initial state `ψ₀` supported a.e. in `X`,
`∀ t ≠ 0, |t|^n ∫_{X_{c|t|}^c} ‖ψ_t(x)‖² dx ≤ C ‖ψ₀‖²`. -/
theorem locEstL2_sharp {d : ℕ}
    {H₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hH₀ : IsSelfAdjoint H₀) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hinv : ∀ z : ℂ, z.im ≠ 0 →
      ∀ x ∈ H₀.domain,
        (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X).resolvent z x ∈
          H₀.domain)
    {V : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hVs : ∀ z, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) (V τ) 0)
    {B : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0) →
      ∀ t : ℝ, t ≠ 0 →
        |t| ^ n * ∫ x in exteriorSet X (c * |t|),
            ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
              EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤
          C * ‖ψ₀‖ ^ 2 := by
  have hd_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) :=
    (Metric.continuous_infDist_pt X).measurable
  set c' : ℝ := (κ + c) / 2
  have hc' : κ < c' := by dsimp only [c']; linarith
  have hc'_lt : c' < c := by dsimp only [c']; linarith
  obtain ⟨C₁, hC₁, hloc⟩ := thmLocGen hH₀ hd_meas hinv hVs hVb hV_sa hBV hn1 hHB hB hκ hc'
  refine ⟨C₁ * ((c - c')⁻¹) ^ (n + 1), by positivity, fun ψ₀ hψ₀ t ht ↦ ?_⟩
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  have hft : c' * |t| < c * |t| := mul_lt_mul_of_pos_right hc'_lt ht_pos
  have hbd := hloc (fun τ ↦ c * |τ|) t ht hft ψ₀
  have hzero : ∫ x in (fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) ⁻¹' Set.Ioi 0,
      ‖(ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume = 0 := by
    refine integral_eq_zero_of_ae ?_
    change ∀ᵐ x ∂(volume.restrict (exteriorSet X 0)),
      ‖(ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 = 0
    rw [ae_restrict_iff' (measurableSet_exteriorSet X 0)]
    filter_upwards [hψ₀] with x hx hmem
    rw [hx (exteriorSet_subset_compl le_rfl hmem), norm_zero, sq, mul_zero]
  rw [hzero, mul_zero, zero_add] at hbd
  have hsub : c * |t| - c' * |t| = (c - c') * |t| := by ring
  have hbd' : ∫ x in exteriorSet X (c * |t|),
      ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
        EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤
      C₁ * |t| * (((c - c') * |t|)⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
    change ∫ x in (fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) ⁻¹' Set.Ioi (c * |t|),
      _ ≤ _
    simpa only [hsub] using hbd
  calc |t| ^ n * ∫ x in exteriorSet X (c * |t|),
        ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
          EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume
      ≤ |t| ^ n * (C₁ * |t| * (((c - c') * |t|)⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hbd' (pow_nonneg ht_pos.le n)
    _ = C₁ * ((c - c')⁻¹) ^ (n + 1) * (|t| * |t|⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
        rw [mul_inv, mul_pow, mul_pow]; ring
    _ = C₁ * ((c - c')⁻¹) ^ (n + 1) * ‖ψ₀‖ ^ 2 := by
        rw [mul_inv_cancel₀ ht_pos.ne', one_pow, mul_one]

/-- **Section 1, Eq. `(tailEst)` (sharp quadratic form):** by Markov's inequality and
`locEstL2_sharp`, `volume {x ∈ X_{c|t|}^c | |t|⁻ⁿ ≤ ‖ψ_t(x)‖²} ≤ ENNReal.ofReal (C ‖ψ₀‖²)`
(and hence `(volume ...).toReal ≤ C ‖ψ₀‖²`) for all `t ≠ 0` when `ψ₀` is supported in `X`. -/
theorem tailEst_sharp {d : ℕ}
    {H₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hH₀ : IsSelfAdjoint H₀) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hinv : ∀ z : ℂ, z.im ≠ 0 →
      ∀ x ∈ H₀.domain,
        (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X).resolvent z x ∈
          H₀.domain)
    {V : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hVs : ∀ z, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) (V τ) 0)
    {B : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) B n)
    {κ c : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) :
    ∃ C > 0, ∀ ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0) →
      ∀ t : ℝ, t ≠ 0 →
        volume {x ∈ exteriorSet X (c * |t|) |
            (|t|⁻¹) ^ n ≤
              ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
                EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2} ≤
          ENNReal.ofReal (C * ‖ψ₀‖ ^ 2) := by
  obtain ⟨C, hC, hloc⟩ := locEstL2_sharp hH₀ X hinv hVs hVb hV_sa hBV hn1 hHB hB hκ hc
  refine ⟨C, hC, fun ψ₀ hψ₀ t ht ↦ ?_⟩
  set ψ_t := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀
  set ε : ℝ := (|t|⁻¹) ^ n
  have hε_pos : 0 < ε := pow_pos (inv_pos.mpr (abs_pos.mpr ht)) n
  have hmeas_g : AEMeasurable
      (fun x : EuclideanSpace ℝ (Fin d) ↦ ENNReal.ofReal (‖(ψ_t : _ → ℂ) x‖ ^ 2))
      (volume.restrict (exteriorSet X (c * |t|))) :=
    (((Lp.aestronglyMeasurable ψ_t).norm.pow 2).aemeasurable.ennreal_ofReal).mono_measure
      Measure.restrict_le_self
  have hmarkov := meas_ge_le_lintegral_div hmeas_g (ENNReal.ofReal_pos.mpr hε_pos).ne'
    ENNReal.ofReal_ne_top
  have hset_eq : {x ∈ exteriorSet X (c * |t|) | ε ≤ ‖(ψ_t : _ → ℂ) x‖ ^ 2} =
      {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (‖(ψ_t : _ → ℂ) x‖ ^ 2)} ∩
        exteriorSet X (c * |t|) := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq,
      ENNReal.ofReal_le_ofReal_iff (sq_nonneg _), and_comm]
  have hmeas_eq : volume {x ∈ exteriorSet X (c * |t|) | ε ≤ ‖(ψ_t : _ → ℂ) x‖ ^ 2} =
      (volume.restrict (exteriorSet X (c * |t|)))
        {x | ENNReal.ofReal ε ≤ ENNReal.ofReal (‖(ψ_t : _ → ℂ) x‖ ^ 2)} := by
    rw [hset_eq, Measure.restrict_apply' (measurableSet_exteriorSet X _)]
  have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖(ψ_t : _ → ℂ) x‖ ^ 2)
      (volume.restrict (exteriorSet X (c * |t|))) :=
    (Lp.memLp ψ_t).norm.integrable_sq.integrableOn
  have hlin_eq : ∫⁻ x in exteriorSet X (c * |t|),
        ENNReal.ofReal (‖(ψ_t : _ → ℂ) x‖ ^ 2) ∂volume =
      ENNReal.ofReal (∫ x in exteriorSet X (c * |t|), ‖(ψ_t : _ → ℂ) x‖ ^ 2 ∂volume) :=
    (ofReal_integral_eq_lintegral_ofReal hint_sq (.of_forall fun _ ↦ sq_nonneg _)).symm
  rw [hmeas_eq]
  refine hmarkov.trans ?_
  rw [hlin_eq, ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hε_pos).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hinv_eq : |t| ^ n * ε = 1 := by
    dsimp only [ε]; rw [← mul_pow, mul_inv_cancel₀ (abs_pos.mpr ht).ne', one_pow]
  calc ∫ x in exteriorSet X (c * |t|), ‖(ψ_t : _ → ℂ) x‖ ^ 2 ∂volume
      = (|t| ^ n * ∫ x in exteriorSet X (c * |t|), ‖(ψ_t : _ → ℂ) x‖ ^ 2 ∂volume) * ε := by
        rw [mul_assoc, mul_comm _ ε, ← mul_assoc, hinv_eq, one_mul]
    _ ≤ (C * ‖ψ₀‖ ^ 2) * ε := mul_le_mul_of_nonneg_right (hloc ψ₀ hψ₀ t ht) hε_pos.le

/-- **Section 1, Eq. `(StrEst)` (sharp `L^p_t(L^2_x)` estimate for order `n + 1`):**
under iterated commutators up to order `n + 1` with `d_X` and `2 / n < p`, for any initial state
`ψ₀` supported a.e. in `X`, `t ↦ ‖1_{X_{c|t|}^c} ψ_t‖_{L^2_x} ^ p` is integrable on `ℝ` and
`(∫_ℝ ‖1_{X_{c|t|}^c} ψ_t‖_{L^2_x} ^ p dt) ^ (1 / p) ≤ C ‖ψ₀‖`. -/
theorem strichartzTailEst_sharp {d : ℕ}
    {H₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hH₀ : IsSelfAdjoint H₀) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hinv : ∀ z : ℂ, z.im ≠ 0 →
      ∀ x ∈ H₀.domain,
        (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X).resolvent z x ∈
          H₀.domain)
    {V : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hVs : ∀ z, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) (V τ) 0)
    {B : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) B n)
    {κ c p : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) (hp : 2 / (n : ℝ) < p) :
    ∃ C > 0, ∀ ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0) →
      Integrable (fun t : ℝ ↦
        (Real.sqrt (∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) ^ p) volume ∧
      (∫ t : ℝ,
        (Real.sqrt (∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) ^ p ∂volume) ^ (1 / p) ≤
        C * ‖ψ₀‖ := by
  have hd_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) :=
    (Metric.continuous_infDist_pt X).measurable
  let φ_op : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    mulRealLp (volume : Measure (EuclideanSpace ℝ (Fin d))) fun y ↦ Metric.infDist y X
  have hφ_sa : IsSelfAdjoint φ_op := isSelfAdjoint_mulRealLp volume _ hd_meas.aemeasurable
  obtain ⟨C₁, _, hloc⟩ := locEstL2_sharp hH₀ X hinv hVs hVb hV_sa hBV hn1 hHB hB hκ hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hp_pos : 0 < p := lt_trans (by positivity) hp
  have hr_gt : (Module.finrank ℝ ℝ : ℝ) < (n : ℝ) * p / 2 := by
    rw [Module.finrank_self, Nat.cast_one]
    have hmul : 2 < (n : ℝ) * p := (div_lt_iff₀' hn_pos).mp hp
    linarith
  have hbr_int : Integrable (fun t : ℝ ↦ (1 + ‖t‖ ^ 2) ^ (-((n : ℝ) * p / 2) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) hr_gt
  set K : ℝ := max C₁ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set A : ℝ := 2 ^ ((n : ℝ) / 2) * K
  have hA_pos : 0 < A := by positivity
  set I_np : ℝ := ∫ t : ℝ, (1 + ‖t‖ ^ 2) ^ (-((n : ℝ) * p / 2) / 2) ∂volume
  have hI_nn : 0 ≤ I_np := integral_nonneg fun t ↦ Real.rpow_nonneg (by positivity) _
  set C : ℝ := max ((A ^ (p / 2) * I_np) ^ (1 / p)) 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨C, hC_pos, fun ψ₀ hψ₀ ↦ ?_⟩
  let F : ℝ → ℝ := fun t ↦ Real.sqrt (∫ x in exteriorSet X (c * |t|),
    ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
      EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)
  have hF_eq : F = fun t ↦
      ‖spectralUpperProj φ_op hφ_sa (c * |t|)
        (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ := by
    ext t
    dsimp only [F]
    rw [← norm_sq_spectralUpperProj_infDist_eq volume X (c * |t|),
      Real.sqrt_sq (norm_nonneg _)]
  have hF_meas : Measurable F := by
    rw [hF_eq]
    exact (lowerSemicontinuous_norm_spectralUpperProj_infDist hH₀ hVs hVb X c ψ₀).measurable
  have hFp_meas : AEStronglyMeasurable (fun t : ℝ ↦ F t ^ p) volume :=
    (hF_meas.pow_const p).aestronglyMeasurable
  have hF_sq_bd : ∀ t : ℝ, F t ^ 2 ≤ A * ‖ψ₀‖ ^ 2 * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2) := by
    intro t
    set ψ_t := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀
    have hF_sq : F t ^ 2 = ∫ x in exteriorSet X (c * |t|),
        ‖(ψ_t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume := by
      have hnn : 0 ≤ ∫ x in exteriorSet X (c * |t|),
          ‖(ψ_t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume :=
        setIntegral_nonneg (measurableSet_exteriorSet X _) fun _ _ ↦ sq_nonneg _
      exact Real.sq_sqrt hnn
    rw [hF_sq]
    have hbr_pos : 0 < 1 + ‖t‖ ^ 2 := by positivity
    rcases le_or_gt |t| 1 with ht1 | ht1
    · have hnorm_sq : ∫ x in exteriorSet X (c * |t|),
          ‖(ψ_t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤ ‖ψ₀‖ ^ 2 := by
        rw [← norm_sq_spectralUpperProj_infDist_eq volume X (c * |t|) ψ_t]
        calc ‖spectralUpperProj φ_op hφ_sa (c * |t|) ψ_t‖ ^ 2
            ≤ (1 * ‖ψ_t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _)
              ((spectralUpperProj φ_op hφ_sa (c * |t|)).le_opNorm ψ_t |>.trans
                (mul_le_mul_of_nonneg_right (norm_spectralUpperProj_le_one φ_op hφ_sa (c * |t|))
                  (norm_nonneg _))) 2
          _ = ‖ψ₀‖ ^ 2 := by
              rw [one_mul, LinearPMap.norm_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb hV_sa]
      have h12 : 1 + ‖t‖ ^ 2 ≤ 2 := by
        rw [Real.norm_eq_abs]; nlinarith [abs_nonneg t]
      have hrpow_le : (1 + ‖t‖ ^ 2) ^ ((n : ℝ) / 2) ≤ 2 ^ ((n : ℝ) / 2) :=
        Real.rpow_le_rpow hbr_pos.le h12 (by positivity)
      have hinv_ge : (1 : ℝ) ≤ 2 ^ ((n : ℝ) / 2) * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2) := by
        have hr_pos : 0 < (1 + ‖t‖ ^ 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hbr_pos _
        rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hbr_pos.le,
          ← div_eq_mul_inv, one_le_div hr_pos]
        exact hrpow_le
      calc ∫ x in exteriorSet X (c * |t|), ‖(ψ_t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume
          ≤ 1 * ‖ψ₀‖ ^ 2 := by simpa using hnorm_sq
        _ ≤ K * ‖ψ₀‖ ^ 2 := by gcongr; exact le_max_right _ _
        _ = (K * ‖ψ₀‖ ^ 2) * 1 := (mul_one _).symm
        _ ≤ (K * ‖ψ₀‖ ^ 2) * (2 ^ ((n : ℝ) / 2) * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        _ = A * ‖ψ₀‖ ^ 2 * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2) := by simp only [A]; ring
    · have ht_ne : t ≠ 0 := by rintro rfl; norm_num at ht1
      have hbd := hloc ψ₀ hψ₀ t ht_ne
      have ht_pos : 0 < |t| := zero_lt_one.trans ht1
      have hloc_t : ∫ x in exteriorSet X (c * |t|),
            ‖(ψ_t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume ≤
          C₁ * ‖ψ₀‖ ^ 2 * (|t| ^ n)⁻¹ := by
        have hpos_pow : 0 < |t| ^ n := pow_pos ht_pos n
        rw [← div_eq_mul_inv, le_div_iff₀ hpos_pow, mul_comm _ (|t| ^ n)]
        exact hbd
      have h12t : 1 + ‖t‖ ^ 2 ≤ 2 * |t| ^ 2 := by
        rw [Real.norm_eq_abs]; nlinarith
      have hpow_le : (1 + ‖t‖ ^ 2) ^ ((n : ℝ) / 2) ≤ 2 ^ ((n : ℝ) / 2) * |t| ^ n := by
        calc (1 + ‖t‖ ^ 2) ^ ((n : ℝ) / 2)
            ≤ (2 * |t| ^ 2) ^ ((n : ℝ) / 2) :=
              Real.rpow_le_rpow hbr_pos.le h12t (by positivity)
          _ = 2 ^ ((n : ℝ) / 2) * (|t| ^ (2 : ℕ)) ^ ((n : ℝ) / 2) :=
              Real.mul_rpow (by norm_num) (sq_nonneg _)
          _ = 2 ^ ((n : ℝ) / 2) * |t| ^ n := by
              rw [← Real.rpow_natCast |t| 2, ← Real.rpow_mul (abs_nonneg t),
                show ((2 : ℕ) : ℝ) * ((n : ℝ) / 2) = (n : ℝ) by push_cast; ring,
                Real.rpow_natCast]
      have hinv_t : (|t| ^ n)⁻¹ ≤ 2 ^ ((n : ℝ) / 2) * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2) := by
        have hr_pos : 0 < (1 + ‖t‖ ^ 2) ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos hbr_pos _
        have hn_p : 0 < |t| ^ n := pow_pos ht_pos n
        rw [show -(n : ℝ) / 2 = -((n : ℝ) / 2) by ring, Real.rpow_neg hbr_pos.le,
          ← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hn_p hr_pos, one_mul]
        exact hpow_le
      calc ∫ x in exteriorSet X (c * |t|), ‖(ψ_t : EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume
          ≤ C₁ * ‖ψ₀‖ ^ 2 * (|t| ^ n)⁻¹ := hloc_t
        _ ≤ K * ‖ψ₀‖ ^ 2 * (|t| ^ n)⁻¹ := by gcongr; exact le_max_left _ _
        _ ≤ K * ‖ψ₀‖ ^ 2 * (2 ^ ((n : ℝ) / 2) * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hinv_t (by positivity)
        _ = A * ‖ψ₀‖ ^ 2 * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2) := by simp only [A]; ring
  have hFp_bd : ∀ t : ℝ,
      ‖F t ^ p‖ ≤ (A ^ (p / 2) * ‖ψ₀‖ ^ p) * (1 + ‖t‖ ^ 2) ^ (-((n : ℝ) * p / 2) / 2) := by
    intro t
    have hF_nn : 0 ≤ F t := Real.sqrt_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hF_nn p)]
    have hpow := Real.rpow_le_rpow (sq_nonneg (F t)) (hF_sq_bd t) (half_pos hp_pos).le
    have hlhs : (F t ^ 2) ^ (p / 2) = F t ^ p := by
      rw [← Real.rpow_natCast (F t) 2, ← Real.rpow_mul hF_nn]
      congr 1; push_cast; ring
    have hrhs1 : (A * ‖ψ₀‖ ^ 2 * (1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2)) ^ (p / 2) =
        A ^ (p / 2) * (‖ψ₀‖ ^ 2) ^ (p / 2) *
          ((1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2)) ^ (p / 2) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (by positivity) _),
        Real.mul_rpow hA_pos.le (sq_nonneg _)]
    have hrhs2 : (‖ψ₀‖ ^ 2) ^ (p / 2) = ‖ψ₀‖ ^ p := by
      rw [← Real.rpow_natCast ‖ψ₀‖ 2, ← Real.rpow_mul (norm_nonneg _)]
      congr 1; push_cast; ring
    have hrhs3 : ((1 + ‖t‖ ^ 2) ^ (-(n : ℝ) / 2)) ^ (p / 2) =
        (1 + ‖t‖ ^ 2) ^ (-((n : ℝ) * p / 2) / 2) := by
      rw [← Real.rpow_mul (by positivity)]
      congr 1; ring
    rw [hlhs, hrhs1, hrhs2, hrhs3] at hpow
    exact hpow
  have hFp_int : Integrable (fun t : ℝ ↦ F t ^ p) volume :=
    (hbr_int.const_mul (A ^ (p / 2) * ‖ψ₀‖ ^ p)).mono' hFp_meas (Eventually.of_forall hFp_bd)
  refine ⟨hFp_int, ?_⟩
  have hint_le : ∫ t : ℝ, F t ^ p ∂volume ≤ (A ^ (p / 2) * I_np) * ‖ψ₀‖ ^ p := by
    calc ∫ t : ℝ, F t ^ p ∂volume
        ≤ ∫ t : ℝ, (A ^ (p / 2) * ‖ψ₀‖ ^ p) *
            (1 + ‖t‖ ^ 2) ^ (-((n : ℝ) * p / 2) / 2) ∂volume := by
          refine integral_mono hFp_int (hbr_int.const_mul _) fun t ↦ ?_
          have hnonneg : 0 ≤ F t ^ p := Real.rpow_nonneg (Real.sqrt_nonneg _) p
          have hbd := hFp_bd t
          rwa [Real.norm_of_nonneg hnonneg] at hbd
      _ = (A ^ (p / 2) * ‖ψ₀‖ ^ p) * I_np := integral_const_mul _ _
      _ = (A ^ (p / 2) * I_np) * ‖ψ₀‖ ^ p := by ring
  have hint_nn : 0 ≤ ∫ t : ℝ, F t ^ p ∂volume :=
    integral_nonneg fun t ↦ Real.rpow_nonneg (Real.sqrt_nonneg _) p
  have hrpow := Real.rpow_le_rpow hint_nn hint_le (by positivity : 0 ≤ 1 / p)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (norm_nonneg _) p),
    one_div, Real.rpow_rpow_inv (norm_nonneg _) hp_pos.ne', ← one_div] at hrpow
  exact hrpow.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- **Section 1, Eq. `(StrEst)` (full exponent range `p > 1 / n` under doubled order `2n + 1`):**
when `H₀` satisfies bounded iterated commutators with `d_X` up to order `2n + 1`, the Strichartz
tail estimate holds for every `1 / n < p`. -/
theorem strichartzTailEst_of_double_order {d : ℕ}
    {H₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →ₗ.[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hH₀ : IsSelfAdjoint H₀) (X : Set (EuclideanSpace ℝ (Fin d)))
    (hinv : ∀ z : ℂ, z.im ≠ 0 →
      ∀ x ∈ H₀.domain,
        (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X).resolvent z x ∈
          H₀.domain)
    {V : ℝ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    (hVs : ∀ z, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) (V τ) 0)
    {B : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))}
    {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq
      (mulRealLp volume fun y : EuclideanSpace ℝ (Fin d) ↦ Metric.infDist y X) B (2 * n))
    {κ c p : ℝ} (hκ : ‖B 1‖ ≤ κ) (hc : κ < c) (hp : 1 / (n : ℝ) < p) :
    ∃ C > 0, ∀ ψ₀ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      (∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        x ∉ X → (ψ₀ : EuclideanSpace ℝ (Fin d) → ℂ) x = 0) →
      Integrable (fun t : ℝ ↦
        (Real.sqrt (∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) ^ p) volume ∧
      (∫ t : ℝ,
        (Real.sqrt (∫ x in exteriorSet X (c * |t|),
          ‖(LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀ :
            EuclideanSpace ℝ (Fin d) → ℂ) x‖ ^ 2 ∂volume)) ^ p ∂volume) ^ (1 / p) ≤
        C * ‖ψ₀‖ := by
  have hp2 : 2 / ((2 * n : ℕ) : ℝ) < p := by
    refine lt_of_eq_of_lt ?_ hp
    push_cast; ring
  exact strichartzTailEst_sharp hH₀ X hinv hVs hVb hV_sa hBV (by omega : 1 ≤ 2 * n)
    hHB hB hκ hc hp2

end IntroductionEstimates

end Papers.arxiv_2409_10873

end

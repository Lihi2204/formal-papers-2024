module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erhan Bayraktar, Ali D. Kara, "Learning
   with Linear Function Approximations in Mean-Field Control", arXiv:2408.00991,
   https://arxiv.org/abs/2408.00991. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_00991.ErgodicSGDPoisson

import PaperLib.Probability.StochasticApproximation.RobbinsSiegmund
import PaperLib.Probability.StochasticApproximation.StepSize
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Stochastic Gradient Descent Convergence under Uniform Geometric Ergodicity

Formalization of the repaired Markovian quadratic stochastic gradient descent convergence
theorems from Section 2.2 (`\label{sgd}`) and Appendix A (`\label{sgd_proof}`) of Erhan
Bayraktar and Ali D. Kara, *Learning with Linear Function Approximations in Mean-Field Control*,
`arXiv:2408.00991` (JMLR 26 (2025), 1--38).

## Main declarations

- `prop_sgd_convergence`: almost-sure convergence of `sgdPopLoss` and `sgdStepLoss` along
  quadratic SGD iterates under uniform geometric ergodicity, Robbins–Monro step sizes, and
  bounded step-size variation (`∑ t, |α (t + 1) - α t| < ∞`).
- `prop_sgd_convergence_of_posDef`: unique minimizer and almost-sure iterate convergence
  `v_t → vStar` when the stationary feature Gram matrix is coercive.
- `prop_sgd_convergence_of_antitone`, `prop_sgd_convergence_of_posDef_antitone`: corollaries of
  `prop_sgd_convergence` and `prop_sgd_convergence_of_posDef` for nonnegative antitone step
  sizes.

## Source correspondence

Corresponds to `decentralized_mean_field_JMLR_final.tex`:
- Section 2.2 (`\label{sgd}`) & Appendix A (`\label{sgd_proof}`): `prop_sgd_convergence`,
  `prop_sgd_convergence_of_posDef`, `prop_sgd_convergence_of_antitone`,
  `prop_sgd_convergence_of_posDef_antitone`.

## Formalization notes

- Appendix A line 1679 factors `E[‖k(s_t) - k(ŝ_t)‖ ‖v_t‖^2]` into
  `E[‖k(s_t) - k(ŝ_t)‖] E[‖v_t‖^2]` despite Markov dependence between `s_t` and `v_t`. Our
  repaired proof replaces this decoupling with the discrete Poisson equation and the
  Robbins–Siegmund almost-supermartingale convergence theorem under uniform geometric ergodicity
  and bounded-variation (or antitone) step sizes (see `prop_sgd_literal_counterexample` and
  `prop_sgd_random_alpha_counterexample` for why marginal convergence and predictable random step
  sizes fail).
-/

public section

namespace Papers.arxiv_2408_00991

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal InnerProductSpace Topology

section RepairedProp21Main

variable {S : Type*} [MeasurableSpace S] {d : ℕ}

private lemma condExp_sub_const_mul_ae_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ) {μ : @Measure Ω mΩ} [IsFiniteMeasure μ]
    (G F ψ pψ : Ω → ℝ) (a b c d : Ω → ℝ) (s : ℝ)
    (hF_eq : ∀ ω, F ω = (a ω + 1) - b ω + d ω)
    (hG : Integrable G μ) (hF_sm : StronglyMeasurable[m] F) (hF : Integrable F μ)
    (hψ : Integrable ψ μ) (hψ_ce : μ[ψ | m] =ᵐ[μ] pψ)
    (hc_eq : ∀ ω, c ω = a ω - s * pψ ω + 1)
    (hle : ∀ ω, G ω ≤ F ω - s * ψ ω) :
    μ[G | m] ≤ᵐ[μ] fun ω ↦ c ω - b ω + d ω := by
  have hsub_int : Integrable (F - s • ψ) μ := hF.sub (hψ.smul s)
  have hmono : μ[G | m] ≤ᵐ[μ] μ[F - s • ψ | m] :=
    condExp_mono hG hsub_int (Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hle ω)
  have hsub_ce := condExp_sub hF (hψ.smul s) m
  have hF_ce : μ[F | m] = F := condExp_of_stronglyMeasurable hm hF_sm hF
  have hsmul_ce := condExp_smul s ψ m (μ := μ)
  filter_upwards [hmono, hsub_ce, hsmul_ce, hψ_ce] with ω h1 h2 h3 h4
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h2 h3
  rw [h2, hF_ce, h3, h4] at h1
  exact h1.trans_eq (by rw [hF_eq ω, hc_eq ω]; ring)

private lemma half_le_sub_of_le {x p c m : ℝ} (hc0 : 0 ≤ c) (hc : c * m ≤ 1 / 2)
    (hp : |p| ≤ m * (x + 1)) (hx : 0 ≤ x) : (1 / 2 : ℝ) * (x + 1) ≤ x - c * p + 1 := by
  have ha : 0 ≤ x + 1 := add_nonneg hx zero_le_one
  have hp1 : c * p ≤ (c * m) * (x + 1) :=
    (le_abs_self (c * p)).trans <| by
      rw [abs_mul, abs_of_nonneg hc0]
      exact (mul_le_mul_of_nonneg_left hp hc0).trans_eq (mul_assoc c m (x + 1)).symm
  have hp2 : c * p ≤ (1 / 2 : ℝ) * (x + 1) := hp1.trans (mul_le_mul_of_nonneg_right hc ha)
  linarith only [hp2]

private lemma inner_sq_sub_inner_sq (u v₁ v₂ vStar : EuclideanSpace ℝ (Fin d)) :
    ⟪u, v₁ - vStar⟫_ℝ ^ 2 - ⟪u, v₂ - vStar⟫_ℝ ^ 2 =
      ⟪u, v₁ - v₂⟫_ℝ * (⟪u, v₁ - vStar⟫_ℝ + ⟪u, v₂ - vStar⟫_ℝ) := by
  simp only [inner_sub_right]; ring

private lemma asm_rhs_le {u d h a : ℝ} (hh : 0 ≤ h) (ha : (1 / 2 : ℝ) * a ≤ u) :
    u - d + h * a ≤ (1 + 2 * h) * u - d + 0 := by
  have ha2 : a ≤ 2 * u := by linarith only [ha]
  have hha : h * a ≤ 2 * h * u := (mul_le_mul_of_nonneg_left ha2 hh).trans_eq (by ring)
  linarith only [hha]

private lemma shifted_piLE_ae_summable_and_tendsto {Q : Measure (ℕ → S)} [IsProbabilityMeasure Q]
    (U A D_raw : ℕ → (ℕ → S) → ℝ) (η : ℕ → ℝ) (t₀ : ℕ)
    (hU_meas : ∀ t, StronglyMeasurable[Filtration.piLE t] (U t))
    (hD_meas : ∀ t, StronglyMeasurable[Filtration.piLE t] (D_raw t))
    (hU_int : ∀ t, Integrable (U t) Q)
    (hη_nn : ∀ t, 0 ≤ η t) (hη_sum : Summable η)
    (hD_nn : ∀ t x, 0 ≤ D_raw t x)
    (hA_nn : ∀ t x, 0 ≤ A t x)
    (hU_lb : ∀ t ≥ t₀, ∀ x, (1 / 2 : ℝ) * A t x ≤ U t x)
    (hcond_U : ∀ t, Q[U (t + 1) | Filtration.piLE t] ≤ᵐ[Q] fun x ↦
      U t x - D_raw t x + η t * A t x) :
    (∀ᵐ x ∂Q, Summable (fun n ↦ D_raw (n + t₀) x)) ∧
      (∀ᵐ x ∂Q, ∃ u ≥ 0, Tendsto (fun n ↦ U (n + t₀) x) atTop (𝓝 u)) := by
  let ℱ' : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) :=
    { seq := fun n ↦ Filtration.piLE (n + t₀)
      mono' := fun _ _ h ↦ Filtration.piLE.mono (Nat.add_le_add_right h t₀)
      le' := fun n ↦ Filtration.piLE.le (n + t₀) }
  have hASM : IsAlmostSupermartingale (fun n x ↦ U (n + t₀) x) (fun n _ ↦ 2 * η (n + t₀))
      (fun n x ↦ D_raw (n + t₀) x) 0 ℱ' Q := by
    refine isAlmostSupermartingale_iff.mpr ⟨fun n ↦ hU_meas (n + t₀),
      fun _ ↦ stronglyMeasurable_const, fun n ↦ hD_meas (n + t₀),
      stronglyAdapted_zero ℝ ℱ', fun n ↦ hU_int (n + t₀),
      fun n ↦ Filter.Eventually.of_forall fun x ↦
        (mul_nonneg (div_nonneg zero_le_one zero_le_two) (hA_nn (n + t₀) x)).trans
          (hU_lb (n + t₀) (Nat.le_add_left t₀ n) x),
      fun n ↦ Filter.Eventually.of_forall fun _ ↦ mul_nonneg zero_le_two (hη_nn (n + t₀)),
      fun n ↦ Filter.Eventually.of_forall fun x ↦ hD_nn (n + t₀) x,
      fun _ ↦ Filter.Eventually.of_forall fun _ ↦ le_rfl, fun n ↦ ?_⟩
    have hn_eq : n + 1 + t₀ = n + t₀ + 1 := by omega
    have hcu : Q[fun x ↦ U (n + 1 + t₀) x | Filtration.piLE (n + t₀)] ≤ᵐ[Q] fun x ↦
        U (n + t₀) x - D_raw (n + t₀) x + η (n + t₀) * A (n + t₀) x := by
      rw [hn_eq]; exact hcond_U (n + t₀)
    exact hcu.trans (Filter.Eventually.of_forall fun x ↦
      asm_rhs_le (hη_nn (n + t₀)) (hU_lb (n + t₀) (Nat.le_add_left t₀ n) x))
  exact hASM.ae_summable_and_exists_tendsto
    (Filter.Eventually.of_forall fun _ ↦ ((summable_nat_add_iff t₀).mpr hη_sum).mul_left 2)
    (Filter.Eventually.of_forall fun _ ↦ summable_zero)

/-- Pointwise trajectory convergence of `sgdPopLoss` and `sgdStepLoss` from Robbins–Siegmund
summability and Lyapunov convergence. -/
private lemma prop_sgd_convergence_from_asm {μ₀ π : Measure S}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ]
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α) (hα_zero : Tendsto α atTop (𝓝 0))
    (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (hvStar_min : ∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v)
    (hvStar_grad0 : ∫ s, sgdQuadGrad k h s vStar ∂π = 0)
    {Cg : ℝ} (hCg : 0 ≤ Cg)
    (hgrad_bdd : ∀ s w, ‖sgdQuadGrad k h s w‖ ≤ Cg * (‖w - vStar‖ + 1))
    (U : ℕ → (ℕ → S) → ℝ) (t₀ : ℕ)
    (hU_lb : ∀ t ≥ t₀, ∀ x,
      (1 / 2 : ℝ) *
        (‖sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x - vStar‖ ^ 2 + 1) ≤ U t x)
    (hD_ae : ∀ᵐ x ∂(markovChainLaw μ₀ κ),
      Summable (fun n ↦ 4 * α (n + t₀ + 1) *
        (sgdPopLoss k h π (sgdIter k h α (fun n x ↦ x n) v₀ (n + t₀ + 1) x) -
          sgdPopLoss k h π vStar)))
    (hV_ae : ∀ᵐ x ∂(markovChainLaw μ₀ κ),
      ∃ u ≥ 0, Tendsto (fun n ↦ U (n + t₀) x) atTop (𝓝 u)) :
    (∀ᵐ x ∂(markovChainLaw μ₀ κ),
      Tendsto (fun t ↦ sgdPopLoss k h π (sgdIter k h α (fun n x ↦ x n) v₀ t x))
        atTop (𝓝 (sgdPopLoss k h π vStar))) ∧
    (∀ᵐ x ∂(markovChainLaw μ₀ κ),
      Tendsto (fun t ↦ sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t
        (sgdIter k h α (fun n x ↦ x n) v₀ t x))
        atTop (𝓝 (sgdPopLoss k h π vStar))) := by
  let Q := markovChainLaw μ₀ κ
  let X : ℕ → (ℕ → S) → S := fun n x ↦ x n
  let v : ℕ → (ℕ → S) → EuclideanSpace ℝ (Fin d) := sgdIter k h α X v₀
  let Bk := max B_k 0; let Bh := max B_h 0
  have hBk : ∀ s, ‖k s‖ ≤ Bk := fun s ↦ (hk_bdd s).trans (le_max_left _ _)
  have hK : 0 ≤ K := by
    obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure π
    simpa using tvDist_nonneg.trans (herg 0 s₀)
  have hpop_ae : ∀ᵐ x ∂Q, Tendsto (fun t ↦ sgdPopLoss k h π (v t x))
      atTop (𝓝 (sgdPopLoss k h π vStar)) := by
    filter_upwards [hD_ae, hV_ae] with x hD_sum ⟨_, _, hV_lim⟩
    obtain ⟨MU, hMU⟩ := hV_lim.bddAbove_range
    let Rx : ℝ := max ((Finset.range (t₀ + 1)).sup'
      (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ ‖v j x - vStar‖))
      (Real.sqrt (2 * max MU 0))
    have hRx0 : 0 ≤ Rx := (Real.sqrt_nonneg _).trans (le_max_right _ _)
    have hRx : ∀ t, ‖v t x - vStar‖ ≤ Rx := fun t ↦ by
      by_cases ht : t < t₀ + 1
      · exact (Finset.le_sup' (fun j ↦ ‖v j x - vStar‖) (Finset.mem_range.mpr ht)).trans
          (le_max_left _ _)
      · rw [show t = (t - (t₀ + 1)) + t₀ + 1 by omega]
        have h1 := hU_lb ((t - (t₀ + 1)) + t₀) (Nat.le_add_left t₀ _) x
        have h2 : U ((t - (t₀ + 1)) + t₀) x ≤ max MU 0 :=
          (hMU (Set.mem_range_self _)).trans (le_max_left _ _)
        have hsqrt : ‖v ((t - (t₀ + 1)) + t₀ + 1) x - vStar‖ ≤ Real.sqrt (2 * max MU 0) := by
          rw [← Real.sqrt_sq (norm_nonneg _)]
          exact Real.sqrt_le_sqrt (by linarith only [h1, h2])
        exact hsqrt.trans (le_max_right _ _)
    let δ : ℕ → ℝ := fun t ↦ sgdPopLoss k h π (v t x) - sgdPopLoss k h π vStar
    have hsum_δ : Summable (fun t ↦ α t * δ t) := by
      rw [← summable_nat_add_iff (t₀ + 1)]
      have heq : (fun n ↦ α (n + (t₀ + 1)) * δ (n + (t₀ + 1))) =
          fun n ↦ (1 / 4 : ℝ) * (4 * α (n + t₀ + 1) * (sgdPopLoss k h π (v (n + t₀ + 1) x) -
            sgdPopLoss k h π vStar)) := by
        ext n; dsimp only [δ]; rw [show n + (t₀ + 1) = n + t₀ + 1 by omega]; ring
      rw [heq]; exact hD_sum.mul_left _
    have hδ_lip : ∀ t, |δ (t + 1) - δ t| ≤ (Bk ^ 2 * (2 * Rx) * Cg * (Rx + 1)) * α t :=
      fun t ↦ by
      have hsub : δ (t + 1) - δ t =
          ∫ s, (⟪k s, v (t + 1) x - vStar⟫_ℝ ^ 2 - ⟪k s, v t x - vStar⟫_ℝ ^ 2) ∂π := by
        dsimp only [δ]
        rw [sgdPopLoss_sub_min_eq π hk_meas hh_meas hk_bdd hh_bdd hvStar_grad0 (v (t + 1) x),
          sgdPopLoss_sub_min_eq π hk_meas hh_meas hk_bdd hh_bdd hvStar_grad0 (v t x),
          ← integral_sub (integrable_inner_sq π hk_meas hk_bdd _)
            (integrable_inner_sq π hk_meas hk_bdd _)]
      have hdiff_v : ‖v (t + 1) x - v t x‖ ≤ Cg * (Rx + 1) * α t := by
        have h1 : v (t + 1) x - v t x = -(α t • sgdQuadGrad k h (x t) (v t x)) := by
          dsimp only [v, X]; rw [sgdIter_succ, sgdQuadGrad_apply]; abel
        rw [h1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn t), mul_comm]
        exact mul_le_mul_of_nonneg_right ((hgrad_bdd _ _).trans
          (mul_le_mul_of_nonneg_left (add_le_add (hRx t) (le_rfl (a := (1 : ℝ)))) hCg)) (hα_nn t)
      rw [hsub]
      refine abs_integral_le_integral_abs.trans <|
        (integral_mono ((integrable_inner_sq π hk_meas hk_bdd _).sub
          (integrable_inner_sq π hk_meas hk_bdd _)).abs
          (integrable_const ((Bk ^ 2 * (2 * Rx) * Cg * (Rx + 1)) * α t)) fun s ↦ ?_).trans_eq
          (by simp [probReal_univ])
      simp only [Pi.sub_apply]
      rw [inner_sq_sub_inner_sq (k s) (v (t + 1) x) (v t x) vStar, abs_mul]
      have ha : |⟪k s, v (t + 1) x - v t x⟫_ℝ| ≤ Bk * (Cg * (Rx + 1) * α t) :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (hBk s) hdiff_v (norm_nonneg _) (le_max_right _ _))
      have hb : |⟪k s, v (t + 1) x - vStar⟫_ℝ + ⟪k s, v t x - vStar⟫_ℝ| ≤ Bk * (2 * Rx) :=
        (abs_add_le _ _).trans ((add_le_add
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hBk s) (hRx (t + 1)) (norm_nonneg _) (le_max_right _ _)))
          ((abs_real_inner_le_norm _ _).trans
            (mul_le_mul (hBk s) (hRx t) (norm_nonneg _) (le_max_right _ _)))).trans_eq (by ring))
      exact (mul_le_mul ha hb (abs_nonneg _)
        (mul_nonneg (le_max_right _ _)
          (mul_nonneg (mul_nonneg hCg (add_nonneg hRx0 zero_le_one)) (hα_nn t)))).trans_eq (by ring)
    have hL_nn : 0 ≤ Bk ^ 2 * (2 * Rx) * Cg * (Rx + 1) :=
      mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg zero_le_two hRx0)) hCg)
        (add_nonneg hRx0 zero_le_one)
    simpa only [δ, sub_add_cancel, zero_add] using
      (tendsto_zero_of_summable_mul_of_lip hL_nn hα_nn hα_nsum hα_zero
        (fun t ↦ sub_nonneg.mpr (hvStar_min _)) hδ_lip hsum_δ).add
        (tendsto_const_nhds (x := sgdPopLoss k h π vStar))
  refine ⟨hpop_ae, ?_⟩
  filter_upwards [hpop_ae, hV_ae] with x hpop ⟨_, _, hV_lim⟩
  obtain ⟨MU, hMU⟩ := hV_lim.bddAbove_range
  let Rx : ℝ := max ((Finset.range (t₀ + 1)).sup'
    (Finset.nonempty_range_iff.mpr (by omega)) (fun j ↦ ‖v j x‖))
    (Real.sqrt (2 * max MU 0) + ‖vStar‖)
  have hRx : ∀ t, ‖v t x‖ ≤ Rx := fun t ↦ by
    by_cases ht : t < t₀ + 1
    · exact (Finset.le_sup' (fun j ↦ ‖v j x‖) (Finset.mem_range.mpr ht)).trans (le_max_left _ _)
    · rw [show t = (t - (t₀ + 1)) + t₀ + 1 by omega]
      have h1 := hU_lb ((t - (t₀ + 1)) + t₀) (Nat.le_add_left t₀ _) x
      have h2 : U ((t - (t₀ + 1)) + t₀) x ≤ max MU 0 :=
        (hMU (Set.mem_range_self _)).trans (le_max_left _ _)
      have hnr : ‖v ((t - (t₀ + 1)) + t₀ + 1) x - vStar‖ ≤ Real.sqrt (2 * max MU 0) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith only [h1, h2])
      have htri : ‖v ((t - (t₀ + 1)) + t₀ + 1) x‖ ≤
          ‖v ((t - (t₀ + 1)) + t₀ + 1) x - vStar‖ + ‖vStar‖ := by
        simpa [show (v ((t - (t₀ + 1)) + t₀ + 1) x - vStar) + vStar =
          v ((t - (t₀ + 1)) + t₀ + 1) x by abel] using
          norm_add_le (v ((t - (t₀ + 1)) + t₀ + 1) x - vStar) vStar
      exact (htri.trans (add_le_add hnr le_rfl)).trans (le_max_right _ _)
  have hdiff_zero : Tendsto (fun t ↦ sgdStepLoss k h Q X t (v t x) - sgdPopLoss k h π (v t x))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t ↦ ?_) (by simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1).const_mul ((Bk * Rx + Bh) ^ 2 * K))
    rw [Real.norm_eq_abs]
    refine (abs_sgdStepLoss_sub_sgdPopLoss_le_of_erg herg hk_meas hh_meas hk_bdd hh_bdd t
      (v t x)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity)
        (add_le_add (mul_le_mul_of_nonneg_left (hRx t) (le_max_right _ _)) le_rfl) 2) hK)
      (pow_nonneg hρ0 t)
  simpa only [sub_add_cancel, zero_add] using hdiff_zero.add hpop

omit [MeasurableSpace S] in
private lemma sgdQuadGrad_norm_le_affine {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ}
    {B_k B_h : ℝ} (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (vStar : EuclideanSpace ℝ (Fin d)) :
    ∃ Cg ≥ 0, ∀ s w, ‖sgdQuadGrad k h s w‖ ≤ Cg * (‖w - vStar‖ + 1) := by
  let Bk := max B_k 0; let Bh := max B_h 0
  have hBk : ∀ s, ‖k s‖ ≤ Bk := fun s ↦ (hk_bdd s).trans (le_max_left _ _)
  have hBh : ∀ s, |h s| ≤ Bh := fun s ↦ (hh_bdd s).trans (le_max_left _ _)
  let Mg0 : ℝ := 2 * (Bk * ‖vStar‖ + Bh) * Bk
  have hMg0 : 0 ≤ Mg0 := by positivity
  have hg₀_bdd : ∀ s, ‖sgdQuadGrad k h s vStar‖ ≤ Mg0 := fun s ↦ by
    rw [sgdQuadGrad_apply, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hBk s) (norm_nonneg _)))
      (hBh s))) zero_le_two) (hBk s) (norm_nonneg _) (by positivity)
  refine ⟨2 * Bk ^ 2 + Mg0, by positivity, fun s w ↦ ?_⟩
  have hsplit : sgdQuadGrad k h s w =
      (2 * ⟪k s, w - vStar⟫_ℝ) • k s + sgdQuadGrad k h s vStar := by
    simp only [sgdQuadGrad_apply, inner_sub_right, ← add_smul]; congr 1; ring
  rw [hsplit]
  have h1 : ‖(2 * ⟪k s, w - vStar⟫_ℝ) • k s‖ ≤ 2 * Bk ^ 2 * ‖w - vStar‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg zero_le_two]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hBk s) (norm_nonneg _))) zero_le_two)
      (hBk s) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have h2 := hg₀_bdd s
  calc _ ≤ ‖(2 * ⟪k s, w - vStar⟫_ℝ) • k s‖ + ‖sgdQuadGrad k h s vStar‖ := norm_add_le _ _
    _ ≤ (2 * Bk ^ 2 + Mg0) * (‖w - vStar‖ + 1) := by
        nlinarith only [h1, h2, hMg0, sq_nonneg Bk, norm_nonneg (w - vStar)]

/-- Existence of the Poisson corrector `Ψ` and its kernel-averaged counterpart `PΨ` with
quadratic growth, local Lipschitz continuity, and conditional expectation pull-out on the canonical
Markov chain space. -/
private lemma exists_poisson_corrector {μ₀ π : Measure S}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ]
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    (α : ℕ → ℝ) (v₀ vStar : EuclideanSpace ℝ (Fin d))
    (hvStar_grad0 : ∫ s, sgdQuadGrad k h s vStar ∂π = 0) :
    ∃ (Ψ PΨ : S → EuclideanSpace ℝ (Fin d) → ℝ) (CΨ : ℝ),
      0 ≤ CΨ ∧
      (∀ t, Measurable[Filtration.piLE t]
        (fun x : ℕ → S ↦ PΨ (x t) (sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x))) ∧
      (∀ s w, |PΨ s w| ≤ CΨ * (‖w - vStar‖ ^ 2 + 1)) ∧
      (∀ s w₁ w₂, |PΨ s w₁ - PΨ s w₂| ≤ CΨ * ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖ + 1)) ∧
      (∀ s w, Ψ s w - PΨ s w =
        ⟪sgdQuadGrad k h s w, w - vStar⟫_ℝ -
          2 * (sgdPopLoss k h π w - sgdPopLoss k h π vStar)) ∧
      (∀ t, Integrable
        (fun x : ℕ → S ↦ Ψ (x (t + 1)) (sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x))
          (markovChainLaw μ₀ κ) ∧
        ((markovChainLaw μ₀ κ)[fun x ↦
            Ψ (x (t + 1)) (sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x) | Filtration.piLE t]
          =ᵐ[markovChainLaw μ₀ κ]
            fun x ↦ PΨ (x t) (sgdIter k h α (fun n x ↦ x n) v₀ (t + 1) x))) := by
  let Q := markovChainLaw μ₀ κ
  let v : ℕ → (ℕ → S) → EuclideanSpace ℝ (Fin d) := sgdIter k h α (fun n x ↦ x n) v₀
  let Bk := max B_k 0; let Bh := max B_h 0
  have hBk : ∀ s, ‖k s‖ ≤ Bk := fun s ↦ (hk_bdd s).trans (le_max_left _ _)
  have hBh : ∀ s, |h s| ≤ Bh := fun s ↦ (hh_bdd s).trans (le_max_left _ _)
  have hK : 0 ≤ K := by
    obtain ⟨s₀⟩ := nonempty_of_isProbabilityMeasure π
    simpa using tvDist_nonneg.trans (herg 0 s₀)
  let g₀ : S → EuclideanSpace ℝ (Fin d) := fun s ↦ sgdQuadGrad k h s vStar
  have hg₀_meas : Measurable g₀ := by
    dsimp only [g₀]; simp_rw [sgdQuadGrad_apply]
    exact (measurable_const.mul ((measurable_inner_const hk_meas vStar).sub hh_meas)).smul hk_meas
  obtain ⟨Cg₀, hCg₀, hgrad_bdd₀⟩ := sgdQuadGrad_norm_le_affine hk_bdd hh_bdd vStar
  let Mg0 : ℝ := Cg₀
  have hMg0 : 0 ≤ Mg0 := hCg₀
  have hg₀_bdd : ∀ s, ‖g₀ s‖ ≤ Mg0 := fun s ↦ by simpa [g₀] using hgrad_bdd₀ s vStar
  have hcm : ∀ i : Fin d, Measurable (fun s ↦ k s i) := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hk_meas
  have hgm : ∀ i : Fin d, Measurable (fun s ↦ g₀ s i) := fun i ↦
    (EuclideanSpace.proj i).continuous.measurable.comp hg₀_meas
  have hkk_bdd : ∀ i j s, |k s i * k s j| ≤ Bk ^ 2 := fun i j s ↦ by
    rw [abs_mul, sq]
    have hi : |k s i| ≤ Bk := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (k s) i).trans (hBk s)
    have hj : |k s j| ≤ Bk := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (k s) j).trans (hBk s)
    exact mul_le_mul hi hj (abs_nonneg _) (le_max_right _ _)
  have hg₀_cbdd : ∀ i s, |g₀ s i| ≤ Mg0 := fun i s ↦ by
    simpa only [Real.norm_eq_abs] using (PiLp.norm_apply_le (g₀ s) i).trans (hg₀_bdd s)
  have hg₀_int0 : ∀ i : Fin d, ∫ s, g₀ s i ∂π = 0 := fun i ↦ by
    have hc := (EuclideanSpace.proj i).integral_comp_comm
      (integrable_sgdQuadGrad π hk_meas hh_meas hk_bdd hh_bdd vStar)
    change ∫ s, (EuclideanSpace.proj i) (g₀ s) ∂π = 0; rw [hc, hvStar_grad0, map_zero]
  let uP : Fin d → Fin d → S → ℝ := fun i j ↦ κ.poissonSolution π (fun s ↦ k s i * k s j)
  let wP : Fin d → S → ℝ := fun i ↦ κ.poissonSolution π (fun s ↦ g₀ s i)
  let Mu : ℝ := Bk ^ 2 * K / (1 - ρ); let Mw : ℝ := Mg0 * K / (1 - ρ)
  have hMu : 0 ≤ Mu := div_nonneg (mul_nonneg (sq_nonneg _) hK) (by linarith)
  have hMw : 0 ≤ Mw := div_nonneg (mul_nonneg hMg0 hK) (by linarith)
  have huP_m : ∀ i j, Measurable (uP i j) := fun i j ↦
    measurable_poissonSolution_of_erg hρ0 hρ1 herg ((hcm i).mul (hcm j))
      (sq_nonneg Bk) (hkk_bdd i j)
  have hwP_m : ∀ i, Measurable (wP i) := fun i ↦
    measurable_poissonSolution_of_erg hρ0 hρ1 herg (hgm i) hMg0 (hg₀_cbdd i)
  have huP_b : ∀ i j s, |uP i j s| ≤ Mu := fun i j s ↦
    abs_poissonSolution_le_of_erg hρ0 hρ1 herg ((hcm i).mul (hcm j))
      (sq_nonneg Bk) (hkk_bdd i j) s
  have hwP_b : ∀ i s, |wP i s| ≤ Mw := fun i s ↦
    abs_poissonSolution_le_of_erg hρ0 hρ1 herg (hgm i) hMg0 (hg₀_cbdd i) s
  let Ψ : S → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦
    2 * (∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * uP i j s) +
      ∑ i : Fin d, (w i - vStar i) * wP i s
  let PΨ : S → EuclideanSpace ℝ (Fin d) → ℝ := fun s w ↦
    2 * (∑ i : Fin d, ∑ j : Fin d,
        (w i - vStar i) * (w j - vStar j) * κ.integralOp (uP i j) s) +
      ∑ i : Fin d, (w i - vStar i) * κ.integralOp (wP i) s
  let CΨ : ℝ := 2 * (d : ℝ) ^ 2 * Mu + (d : ℝ) * Mw
  have hCΨ : 0 ≤ CΨ := by positivity
  have hPΨ_bounds := poissonQuad_bounds hMu hMw
    (fun i j ↦ κ.abs_integralOp_le hMu (huP_b i j))
    (fun i ↦ κ.abs_integralOp_le hMw (hwP_b i)) vStar
  have hv_meas : ∀ t, Measurable[Filtration.piLE t] (v (t + 1)) :=
    measurable_sgdIter_canonical hk_meas hh_meas α v₀
  have hv_bdd : ∀ t, ∃ R ≥ 0, ∀ x, ‖v t x‖ ≤ R := exists_norm_bound_sgdIter hk_bdd hh_bdd α v₀
  have hPΨ_m : ∀ t, Measurable[Filtration.piLE t] (fun x ↦ PΨ (x t) (v (t + 1) x)) := fun t ↦ by
    have hci :
        ∀ i : Fin d, Measurable[Filtration.piLE t] (fun x ↦ v (t + 1) x i - vStar i) :=
      fun i ↦ ((EuclideanSpace.proj i).continuous.measurable.comp (hv_meas t)).sub
        measurable_const
    exact (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
      Finset.measurable_sum _ fun j _ ↦ ((hci i).mul (hci j)).mul
        ((κ.measurable_integralOp (huP_m i j)).comp (Filtration.adapted_piLE t)))).add
      (Finset.measurable_sum _ fun i _ ↦ (hci i).mul
        ((κ.measurable_integralOp (hwP_m i)).comp (Filtration.adapted_piLE t)))
  have hΨ_sub_PΨ : ∀ s w, Ψ s w - PΨ s w =
      ⟪sgdQuadGrad k h s w, w - vStar⟫_ℝ -
        2 * (sgdPopLoss k h π w - sgdPopLoss k h π vStar) := by
    intro s w
    have hsplit : ⟪sgdQuadGrad k h s w, w - vStar⟫_ℝ =
        2 * ⟪k s, w - vStar⟫_ℝ ^ 2 + ⟪g₀ s, w - vStar⟫_ℝ := by
      simp only [sgdQuadGrad_apply, g₀, inner_smul_left, inner_sub_right, conj_trivial]; ring
    have hsq_e (y : S) : ⟪k y, w - vStar⟫_ℝ ^ 2 =
        ∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * (k y i * k y j) := by
      rw [PiLp.inner_apply, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
    have hpop_e : sgdPopLoss k h π w - sgdPopLoss k h π vStar =
        ∑ i : Fin d, ∑ j : Fin d,
          (w i - vStar i) * (w j - vStar j) * ∫ y, k y i * k y j ∂π := by
      have hint_ij (i j : Fin d) :
          Integrable (fun s ↦ (w i - vStar i) * (w j - vStar j) * (k s i * k s j)) π :=
        (integrable_of_bounded ((hcm i).mul (hcm j)) (hkk_bdd i j)).const_mul _
      rw [sgdPopLoss_sub_min_eq π hk_meas hh_meas hk_bdd hh_bdd hvStar_grad0 w]
      simp_rw [hsq_e]
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_finsetSum _ fun j _ ↦ hint_ij i j]
      exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
    have h1 : (∑ i : Fin d, ∑ j : Fin d, (w i - vStar i) * (w j - vStar j) * uP i j s) -
        (∑ i : Fin d, ∑ j : Fin d,
          (w i - vStar i) * (w j - vStar j) * κ.integralOp (uP i j) s) =
        ⟪k s, w - vStar⟫_ℝ ^ 2 - (sgdPopLoss k h π w - sgdPopLoss k h π vStar) := by
      rw [hsq_e s, hpop_e, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hp := poissonSolution_sub_integralOp_of_erg hρ0 hρ1 herg
        ((hcm i).mul (hcm j)) (sq_nonneg Bk) (hkk_bdd i j) s
      change uP i j s - κ.integralOp (uP i j) s = k s i * k s j - ∫ y, k y i * k y j ∂π at hp
      linear_combination (w i - vStar i) * (w j - vStar j) * hp
    have h2 : (∑ i : Fin d, (w i - vStar i) * wP i s) -
        (∑ i : Fin d, (w i - vStar i) * κ.integralOp (wP i) s) = ⟪g₀ s, w - vStar⟫_ℝ := by
      rw [PiLp.inner_apply, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hp := poissonSolution_sub_integralOp_of_erg hρ0 hρ1 herg
        (hgm i) hMg0 (hg₀_cbdd i) s
      change wP i s - κ.integralOp (wP i) s = g₀ s i - ∫ y, g₀ y i ∂π at hp
      rw [hg₀_int0 i, sub_zero] at hp
      simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
      linear_combination (w i - vStar i) * hp
    dsimp only [Ψ, PΨ]; rw [hsplit]; linarith
  have hcond_Ψ : ∀ t, Integrable (fun x ↦ Ψ (x (t + 1)) (v (t + 1) x)) Q ∧
      (Q[fun x ↦ Ψ (x (t + 1)) (v (t + 1) x) | Filtration.piLE t] =ᵐ[Q]
        fun x ↦ PΨ (x t) (v (t + 1) x)) := by
    intro t
    obtain ⟨R, hR0, hR⟩ := hv_bdd (t + 1)
    let R' : ℝ := R + ‖vStar‖
    have hcb : ∀ (i : Fin d) (x : ℕ → S), |v (t + 1) x i - vStar i| ≤ R' := fun i x ↦ by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using
        (PiLp.norm_apply_le (v (t + 1) x - vStar) i).trans
          ((norm_sub_le _ _).trans (add_le_add (hR x) le_rfl))
    have hcs : ∀ i : Fin d,
        StronglyMeasurable[Filtration.piLE t] (fun x ↦ v (t + 1) x i - vStar i) := fun i ↦
      (((EuclideanSpace.proj i).continuous.measurable.comp (hv_meas t)).sub
        measurable_const).stronglyMeasurable
    have hpull_gen : ∀ (f : (ℕ → S) → ℝ) (Mf : ℝ) (ψ : S → ℝ) (Mψ : ℝ),
        StronglyMeasurable[Filtration.piLE t] f → (∀ x, |f x| ≤ Mf) → 0 ≤ Mf →
        Measurable ψ → (∀ s, |ψ s| ≤ Mψ) → 0 ≤ Mψ →
        Integrable (fun x ↦ f x * ψ (x (t + 1))) Q ∧
          Q[fun x ↦ f x * ψ (x (t + 1)) | Filtration.piLE t] =ᵐ[Q]
            fun x ↦ f x * κ.integralOp ψ (x t) := by
      intro f Mf ψ Mψ hf hfb hMf hψ hψb hMψ
      have hint_ψ : Integrable (fun x ↦ ψ (x (t + 1))) Q :=
        Integrable.of_bound (hψ.comp (measurable_pi_apply _)).aestronglyMeasurable Mψ
          (Filter.Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hψb _)
      have hint_p : Integrable (fun x ↦ f x * ψ (x (t + 1))) Q :=
        Integrable.of_bound ((hf.mono (Filtration.piLE.le t)).mul
          (hψ.comp (measurable_pi_apply _)).stronglyMeasurable).aestronglyMeasurable (Mf * Mψ)
          (Filter.Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hfb x) (hψb _) (abs_nonneg _) hMf)
      refine ⟨hint_p, ?_⟩
      have hpull : Q[fun x ↦ f x * ψ (x (t + 1)) | Filtration.piLE t] =ᵐ[Q]
          fun x ↦ f x * Q[fun x' ↦ ψ (x' (t + 1)) | Filtration.piLE t] x :=
        condExp_mul_of_stronglyMeasurable_left hf hint_p hint_ψ
      filter_upwards [hpull, condExp_eval_succ_markovChainLaw κ hψ hψb t] with x hx1 hx2
      rw [hx1, hx2]
    have hpull_sum : ∀ {ι : Type} [Fintype ι] (f : ι → (ℕ → S) → ℝ) (Mf : ℝ)
        (ψ : ι → S → ℝ) (Mψ : ℝ),
        (∀ a, StronglyMeasurable[Filtration.piLE t] (f a)) → (∀ a x, |f a x| ≤ Mf) → 0 ≤ Mf →
        (∀ a, Measurable (ψ a)) → (∀ a s, |ψ a s| ≤ Mψ) → 0 ≤ Mψ →
        Integrable (fun x ↦ ∑ a : ι, f a x * ψ a (x (t + 1))) Q ∧
          Q[fun x ↦ ∑ a : ι, f a x * ψ a (x (t + 1)) | Filtration.piLE t] =ᵐ[Q]
            fun x ↦ ∑ a : ι, f a x * κ.integralOp (ψ a) (x t) := by
      intro ι _ f Mf ψ Mψ hf hfb hMf hψ hψb hMψ
      have hres := fun a ↦ hpull_gen (f a) Mf (ψ a) Mψ (hf a) (hfb a) hMf (hψ a) (hψb a) hMψ
      refine ⟨integrable_finsetSum Finset.univ fun a _ ↦ (hres a).1, ?_⟩
      have hce := condExp_finsetSum (m := Filtration.piLE t) (μ := Q) (s := Finset.univ)
        (fun a _ ↦ (hres a).1)
      have heq : (∑ a : ι, fun x ↦ f a x * ψ a (x (t + 1))) =
          fun x ↦ ∑ a : ι, f a x * ψ a (x (t + 1)) := by ext x; simp
      rw [heq] at hce
      filter_upwards [hce, ae_all_iff.mpr fun a ↦ (hres a).2] with x hx hxa
      rw [hx]; simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun a _ ↦ hxa a
    have hu_sum := hpull_sum (ι := Fin d × Fin d)
      (fun p x ↦ (v (t + 1) x p.1 - vStar p.1) * (v (t + 1) x p.2 - vStar p.2))
      (R' * R') (fun p ↦ uP p.1 p.2) Mu (fun p ↦ (hcs p.1).mul (hcs p.2))
      (fun p x ↦ by
        rw [abs_mul]; exact mul_le_mul (hcb p.1 x) (hcb p.2 x) (abs_nonneg _) (by positivity))
      (by positivity) (fun p ↦ huP_m p.1 p.2) (fun p ↦ huP_b p.1 p.2) hMu
    have hw_sum := hpull_sum (ι := Fin d) (fun i x ↦ v (t + 1) x i - vStar i) R' wP Mw hcs hcb
      (by positivity) hwP_m hwP_b hMw
    have hprod_eq (g : Fin d → Fin d → (ℕ → S) → ℝ) :
        (fun x ↦ ∑ i : Fin d, ∑ j : Fin d, g i j x) =
          fun x ↦ ∑ p : Fin d × Fin d, g p.1 p.2 x := by
      ext x; exact (Fintype.sum_prod_type fun p ↦ g p.1 p.2 x).symm
    have hu_int : Integrable (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        (v (t + 1) x i - vStar i) * (v (t + 1) x j - vStar j) * uP i j (x (t + 1))) Q := by
      rw [hprod_eq]; exact hu_sum.1
    have hsum1 : Q[fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        (v (t + 1) x i - vStar i) * (v (t + 1) x j - vStar j) * uP i j (x (t + 1)) |
          Filtration.piLE t] =ᵐ[Q]
        fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
          (v (t + 1) x i - vStar i) * (v (t + 1) x j - vStar j) *
            κ.integralOp (uP i j) (x t) := by
      rw [hprod_eq, hprod_eq]; exact hu_sum.2
    refine ⟨(hu_int.const_mul 2).add hw_sum.1, ?_⟩
    have hadd := condExp_add (hu_int.const_mul 2) hw_sum.1 (Filtration.piLE t)
    have hmul := condExp_smul (2 : ℝ) (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
      (v (t + 1) x i - vStar i) * (v (t + 1) x j - vStar j) * uP i j (x (t + 1)))
      (Filtration.piLE t) (μ := Q)
    filter_upwards [hadd, hmul, hsum1, hw_sum.2] with x ha hm hs1 hs2
    change Q[(fun x ↦ 2 * ∑ i : Fin d, ∑ j : Fin d,
          (v (t + 1) x i - vStar i) * (v (t + 1) x j - vStar j) * uP i j (x (t + 1))) +
        (fun x ↦ ∑ i : Fin d, (v (t + 1) x i - vStar i) * wP i (x (t + 1))) |
          Filtration.piLE t] x = PΨ (x t) (v (t + 1) x)
    rw [ha, Pi.add_apply]
    change Q[(2 : ℝ) • (fun x ↦ ∑ i : Fin d, ∑ j : Fin d,
        (v (t + 1) x i - vStar i) * (v (t + 1) x j - vStar j) * uP i j (x (t + 1))) |
          Filtration.piLE t] x + _ = PΨ (x t) (v (t + 1) x)
    rw [hm, Pi.smul_apply, smul_eq_mul, hs1, hs2]
  exact ⟨Ψ, PΨ, CΨ, hCΨ, hPΨ_m, hPΨ_bounds.1, hPΨ_bounds.2, hΨ_sub_PΨ, hcond_Ψ⟩

/-- Canonical-path-space core of uniform-ergodic quadratic SGD convergence. -/
private lemma prop_sgd_convergence_canonical {μ₀ π : Measure S}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ]
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α)
    (hα_sq : Summable (fun t ↦ α t ^ 2)) (hα_bv : Summable (fun t ↦ |α (t + 1) - α t|))
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ vStar : EuclideanSpace ℝ (Fin d),
      (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) ∧
        (∀ᵐ x ∂(markovChainLaw μ₀ κ),
          Tendsto (fun t ↦ sgdPopLoss k h π (sgdIter k h α (fun n x ↦ x n) v₀ t x))
            atTop (𝓝 (sgdPopLoss k h π vStar))) ∧
        (∀ᵐ x ∂(markovChainLaw μ₀ κ),
          Tendsto (fun t ↦ sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t
            (sgdIter k h α (fun n x ↦ x n) v₀ t x))
            atTop (𝓝 (sgdPopLoss k h π vStar))) := by
  obtain ⟨vStar, hvStar_min, hvStar_grad0⟩ :=
    finite_dim_quad_argmin_exists π hk_meas hh_meas hk_bdd hh_bdd
  refine ⟨vStar, hvStar_min, ?_⟩
  obtain ⟨Ψ, PΨ, CΨ, hCΨ, hPΨ_m, hPΨ_bdd, hPΨ_lip, hΨ_sub_PΨ, hcond_Ψ⟩ :=
    exists_poisson_corrector (μ₀ := μ₀) hρ0 hρ1 herg hk_meas hh_meas hk_bdd hh_bdd
      α v₀ vStar hvStar_grad0
  obtain ⟨Cg, hCg, hgrad_bdd⟩ := sgdQuadGrad_norm_le_affine hk_bdd hh_bdd vStar
  let Q := markovChainLaw μ₀ κ
  let X : ℕ → (ℕ → S) → S := fun n x ↦ x n
  let v : ℕ → (ℕ → S) → EuclideanSpace ℝ (Fin d) := sgdIter k h α X v₀
  let Bk := max B_k 0; let Bh := max B_h 0
  have hBk : ∀ s, ‖k s‖ ≤ Bk := fun s ↦ (hk_bdd s).trans (le_max_left _ _)
  have hBh : ∀ s, |h s| ≤ Bh := fun s ↦ (hh_bdd s).trans (le_max_left _ _)
  have hα_zero : Tendsto α atTop (𝓝 0) :=
    (isRobbinsMonroStepSize_iff.mpr ⟨hα_nn, hα_nsum, hα_sq⟩).tendsto_zero
  obtain ⟨Amax, hAmax⟩ := hα_zero.bddAbove_range
  have hAmax_le : ∀ t, α t ≤ Amax := fun t ↦ hAmax (Set.mem_range_self t)
  have hAmax0 : 0 ≤ Amax := (hα_nn 0).trans (hAmax_le 0)
  have hv_meas : ∀ t, Measurable[Filtration.piLE t] (v (t + 1)) :=
    measurable_sgdIter_canonical hk_meas hh_meas α v₀
  have hv_bdd : ∀ t, ∃ R ≥ 0, ∀ x, ‖v t x‖ ≤ R := exists_norm_bound_sgdIter hk_bdd hh_bdd α v₀
  let U : ℕ → (ℕ → S) → ℝ := fun t x ↦
    ‖v (t + 1) x - vStar‖ ^ 2 - 2 * α (t + 1) * PΨ (x t) (v (t + 1) x) + 1
  let η : ℕ → ℝ := fun t ↦
    2 * CΨ * |α (t + 2) - α (t + 1)| +
      2 * CΨ * Cg * (2 + Amax * Cg) * (α (t + 1) ^ 2 + α (t + 2) ^ 2) +
      2 * Cg ^ 2 * α (t + 1) ^ 2
  have hη_nn : ∀ t, 0 ≤ η t := fun t ↦ by positivity
  have hη_sum : Summable η :=
    ((((summable_nat_add_iff 1).mpr hα_bv).mul_left _).add
      ((((summable_nat_add_iff 1).mpr hα_sq).add
        ((summable_nat_add_iff 2).mpr hα_sq)).mul_left _)).add
      (((summable_nat_add_iff 1).mpr hα_sq).mul_left _)
  have hsq_sm :
      ∀ t, StronglyMeasurable[Filtration.piLE t] (fun x ↦ ‖v (t + 1) x - vStar‖ ^ 2) :=
    fun t ↦ (((continuous_norm.measurable.comp ((hv_meas t).sub measurable_const)).pow_const
      2)).stronglyMeasurable
  have hU_meas : ∀ t, StronglyMeasurable[Filtration.piLE t] (U t) := fun t ↦
    ((hsq_sm t).sub (stronglyMeasurable_const.mul (hPΨ_m t).stronglyMeasurable)).add
      stronglyMeasurable_const
  have hU_int : ∀ t, Integrable (U t) Q := fun t ↦ by
    obtain ⟨R, hR0, hR⟩ := hv_bdd (t + 1)
    let R' : ℝ := R + ‖vStar‖
    refine Integrable.of_bound ((hU_meas t).mono (Filtration.piLE.le t)).aestronglyMeasurable
      (R' ^ 2 + 2 * α (t + 1) * (CΨ * (R' ^ 2 + 1)) + 1) (Filter.Eventually.of_forall fun x ↦ ?_)
    have hnr2 : ‖v (t + 1) x - vStar‖ ^ 2 ≤ R' ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hR x) le_rfl)) 2
    rw [Real.norm_eq_abs]
    have hp := (hPΨ_bdd (x t) (v (t + 1) x)).trans
      (mul_le_mul_of_nonneg_left (add_le_add hnr2 le_rfl) hCΨ)
    calc |‖v (t + 1) x - vStar‖ ^ 2 - 2 * α (t + 1) * PΨ (x t) (v (t + 1) x) + 1|
        ≤ |‖v (t + 1) x - vStar‖ ^ 2| + |2 * α (t + 1) * PΨ (x t) (v (t + 1) x)| + |1| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ R' ^ 2 + 2 * α (t + 1) * (CΨ * (R' ^ 2 + 1)) + 1 := by
          rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg zero_le_one, abs_mul,
            abs_of_nonneg (mul_nonneg zero_le_two (hα_nn _))]
          linarith [mul_le_mul_of_nonneg_left hp (mul_nonneg zero_le_two (hα_nn (t + 1)))]
  have hstep_pt : ∀ t x, U (t + 1) x ≤
      (‖v (t + 1) x - vStar‖ ^ 2 + 1) -
        4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar) -
        2 * α (t + 1) * Ψ (x (t + 1)) (v (t + 1) x) +
        η t * (‖v (t + 1) x - vStar‖ ^ 2 + 1) := by
    intro t x
    set w₁ := v (t + 1) x; set w₂ := v (t + 2) x; set s₁ := x (t + 1)
    set g₁ := sgdQuadGrad k h s₁ w₁
    have hstep_v : w₂ = w₁ - α (t + 1) • g₁ := by
      dsimp only [w₂, w₁, g₁, v, X]
      rw [sgdIter_succ, sgdQuadGrad_apply]
    have hnorm_sq : ‖w₂ - vStar‖ ^ 2 =
        ‖w₁ - vStar‖ ^ 2 - 2 * α (t + 1) * ⟪g₁, w₁ - vStar⟫_ℝ + α (t + 1) ^ 2 * ‖g₁‖ ^ 2 := by
      have heq : w₂ - vStar = (w₁ - vStar) - α (t + 1) • g₁ := by rw [hstep_v]; abel
      rw [heq, norm_sub_sq_real, inner_smul_right, real_inner_comm (w₁ - vStar) g₁, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]; ring
    have ht1 : 2 * (α (t + 1) - α (t + 2)) * PΨ s₁ w₁ ≤
        2 * CΨ * |α (t + 2) - α (t + 1)| * (‖w₁ - vStar‖ ^ 2 + 1) :=
      (le_abs_self _).trans <| by
        rw [abs_mul, abs_mul, abs_of_nonneg zero_le_two, abs_sub_comm]
        exact (mul_le_mul_of_nonneg_left (hPΨ_bdd s₁ w₁) (by positivity)).trans_eq (by ring)
    have hw12 : ‖w₁ - w₂‖ ≤ α (t + 1) * Cg * (‖w₁ - vStar‖ + 1) := by
      have hsub : w₁ - w₂ = α (t + 1) • g₁ := by rw [hstep_v]; abel
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn _), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hgrad_bdd s₁ w₁) (hα_nn _)
    have hw2_norm :
        ‖w₁ - vStar‖ + ‖w₂ - vStar‖ + 1 ≤ (2 + Amax * Cg) * (‖w₁ - vStar‖ + 1) := by
      have htri : ‖w₂ - vStar‖ ≤ ‖w₁ - vStar‖ + ‖w₁ - w₂‖ := by
        simpa [show (w₁ - vStar) - (w₁ - w₂) = w₂ - vStar by abel] using
          norm_sub_le (w₁ - vStar) (w₁ - w₂)
      have ha : α (t + 1) * Cg * (‖w₁ - vStar‖ + 1) ≤ Amax * Cg * (‖w₁ - vStar‖ + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hAmax_le _) hCg) (by positivity)
      have h12 : ‖w₁ - w₂‖ ≤ Amax * Cg * (‖w₁ - vStar‖ + 1) := hw12.trans ha
      have hnn := norm_nonneg (w₁ - vStar)
      calc ‖w₁ - vStar‖ + ‖w₂ - vStar‖ + 1
          ≤ 2 * ‖w₁ - vStar‖ + Amax * Cg * (‖w₁ - vStar‖ + 1) + 1 := by linarith
        _ ≤ 2 * (‖w₁ - vStar‖ + 1) + Amax * Cg * (‖w₁ - vStar‖ + 1) := by linarith
        _ = (2 + Amax * Cg) * (‖w₁ - vStar‖ + 1) := by ring
    have hsq2 : (‖w₁ - vStar‖ + 1) ^ 2 ≤ 2 * (‖w₁ - vStar‖ ^ 2 + 1) := by
      nlinarith only [sq_nonneg (‖w₁ - vStar‖ - 1)]
    have ht2 : 2 * α (t + 2) * (PΨ s₁ w₁ - PΨ s₁ w₂) ≤
        2 * CΨ * Cg * (2 + Amax * Cg) * (α (t + 1) ^ 2 + α (t + 2) ^ 2) *
          (‖w₁ - vStar‖ ^ 2 + 1) := by
      have hα1 : 0 ≤ α (t + 1) := hα_nn (t + 1)
      have hα2 : 0 ≤ α (t + 2) := hα_nn (t + 2)
      have hw12_nn : 0 ≤ α (t + 1) * Cg * (‖w₁ - vStar‖ + 1) := by positivity
      have hw2_nn : 0 ≤ ‖w₁ - vStar‖ + ‖w₂ - vStar‖ + 1 := by positivity
      have hconst_nn : 0 ≤ CΨ * Cg * (2 + Amax * Cg) := by positivity
      have hlip : |PΨ s₁ w₁ - PΨ s₁ w₂| ≤
          α (t + 1) * (CΨ * Cg * (2 + Amax * Cg) * (‖w₁ - vStar‖ + 1) ^ 2) := by
        calc |PΨ s₁ w₁ - PΨ s₁ w₂|
            ≤ CΨ * ‖w₁ - w₂‖ * (‖w₁ - vStar‖ + ‖w₂ - vStar‖ + 1) := hPΨ_lip s₁ w₁ w₂
          _ ≤ (CΨ * (α (t + 1) * Cg * (‖w₁ - vStar‖ + 1))) *
                ((2 + Amax * Cg) * (‖w₁ - vStar‖ + 1)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hw12 hCΨ) hw2_norm hw2_nn
                (mul_nonneg hCΨ hw12_nn)
          _ = α (t + 1) * (CΨ * Cg * (2 + Amax * Cg) * (‖w₁ - vStar‖ + 1) ^ 2) := by ring
      have hamgm : 2 * α (t + 2) * α (t + 1) ≤ α (t + 1) ^ 2 + α (t + 2) ^ 2 :=
        (two_mul_le_add_sq (α (t + 2)) (α (t + 1))).trans_eq (add_comm _ _)
      calc 2 * α (t + 2) * (PΨ s₁ w₁ - PΨ s₁ w₂)
          ≤ 2 * α (t + 2) * |PΨ s₁ w₁ - PΨ s₁ w₂| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
        _ ≤ (2 * α (t + 2) * α (t + 1)) *
              (CΨ * Cg * (2 + Amax * Cg) * (‖w₁ - vStar‖ + 1) ^ 2) :=
            (mul_le_mul_of_nonneg_left hlip (by positivity)).trans_eq (by ring)
        _ ≤ (α (t + 1) ^ 2 + α (t + 2) ^ 2) *
              (CΨ * Cg * (2 + Amax * Cg) * (2 * (‖w₁ - vStar‖ ^ 2 + 1))) :=
            mul_le_mul hamgm (mul_le_mul_of_nonneg_left hsq2 hconst_nn)
              (mul_nonneg hconst_nn (sq_nonneg _)) (by positivity)
        _ = _ := by ring
    have ht3 : α (t + 1) ^ 2 * ‖g₁‖ ^ 2 ≤ 2 * Cg ^ 2 * α (t + 1) ^ 2 * (‖w₁ - vStar‖ ^ 2 + 1) := by
      have hg2 : ‖g₁‖ ^ 2 ≤ 2 * Cg ^ 2 * (‖w₁ - vStar‖ ^ 2 + 1) := by
        calc ‖g₁‖ ^ 2 ≤ (Cg * (‖w₁ - vStar‖ + 1)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (hgrad_bdd s₁ w₁) 2
          _ = Cg ^ 2 * (‖w₁ - vStar‖ + 1) ^ 2 := mul_pow _ _ 2
          _ ≤ Cg ^ 2 * (2 * (‖w₁ - vStar‖ ^ 2 + 1)) :=
              mul_le_mul_of_nonneg_left hsq2 (sq_nonneg Cg)
          _ = 2 * Cg ^ 2 * (‖w₁ - vStar‖ ^ 2 + 1) := by ring
      exact (mul_le_mul_of_nonneg_left hg2 (sq_nonneg _)).trans_eq (by ring)
    have halg : U (t + 1) x = (‖w₁ - vStar‖ ^ 2 + 1) -
        4 * α (t + 1) * (sgdPopLoss k h π w₁ - sgdPopLoss k h π vStar) -
        2 * α (t + 1) * Ψ s₁ w₁ + 2 * (α (t + 1) - α (t + 2)) * PΨ s₁ w₁ +
        2 * α (t + 2) * (PΨ s₁ w₁ - PΨ s₁ w₂) + α (t + 1) ^ 2 * ‖g₁‖ ^ 2 := by
      have hU1 : U (t + 1) x = ‖w₂ - vStar‖ ^ 2 - 2 * α (t + 2) * PΨ s₁ w₂ + 1 := rfl
      have hps : α (t + 1) * (Ψ s₁ w₁ - PΨ s₁ w₁) =
          α (t + 1) * (⟪g₁, w₁ - vStar⟫_ℝ - 2 * (sgdPopLoss k h π w₁ - sgdPopLoss k h π vStar)) :=
        congrArg (α (t + 1) * ·) (hΨ_sub_PΨ s₁ w₁)
      linarith only [hU1, hnorm_sq, hps]
    calc U (t + 1) x
        = (‖w₁ - vStar‖ ^ 2 + 1) -
            4 * α (t + 1) * (sgdPopLoss k h π w₁ - sgdPopLoss k h π vStar) -
            2 * α (t + 1) * Ψ s₁ w₁ + 2 * (α (t + 1) - α (t + 2)) * PΨ s₁ w₁ +
            2 * α (t + 2) * (PΨ s₁ w₁ - PΨ s₁ w₂) + α (t + 1) ^ 2 * ‖g₁‖ ^ 2 := halg
      _ ≤ (‖w₁ - vStar‖ ^ 2 + 1) -
            4 * α (t + 1) * (sgdPopLoss k h π w₁ - sgdPopLoss k h π vStar) -
            2 * α (t + 1) * Ψ s₁ w₁ +
            2 * CΨ * |α (t + 2) - α (t + 1)| * (‖w₁ - vStar‖ ^ 2 + 1) +
            2 * CΨ * Cg * (2 + Amax * Cg) * (α (t + 1) ^ 2 + α (t + 2) ^ 2) *
              (‖w₁ - vStar‖ ^ 2 + 1) +
            2 * Cg ^ 2 * α (t + 1) ^ 2 * (‖w₁ - vStar‖ ^ 2 + 1) := by
          linarith only [ht1, ht2, ht3]
      _ = (‖w₁ - vStar‖ ^ 2 + 1) -
            4 * α (t + 1) * (sgdPopLoss k h π w₁ - sgdPopLoss k h π vStar) -
            2 * α (t + 1) * Ψ s₁ w₁ + η t * (‖w₁ - vStar‖ ^ 2 + 1) := by
          dsimp only [η]; ring
  have hcond_U : ∀ t, Q[U (t + 1) | Filtration.piLE t] ≤ᵐ[Q] fun x ↦
      U t x - 4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar) +
        η t * (‖v (t + 1) x - vStar‖ ^ 2 + 1) := by
    intro t
    obtain ⟨R, hR0, hR⟩ := hv_bdd (t + 1)
    let R' : ℝ := R + ‖vStar‖
    let F_t : (ℕ → S) → ℝ := fun x ↦
      (‖v (t + 1) x - vStar‖ ^ 2 + 1) -
        4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar) +
        η t * (‖v (t + 1) x - vStar‖ ^ 2 + 1)
    have hF_sm : StronglyMeasurable[Filtration.piLE t] F_t :=
      (((hsq_sm t).add stronglyMeasurable_const).sub (stronglyMeasurable_const.mul
        (((continuous_sgdPopLoss π hk_meas hh_meas hk_bdd hh_bdd).measurable.comp
          (hv_meas t)).stronglyMeasurable.sub stronglyMeasurable_const))).add
        (stronglyMeasurable_const.mul ((hsq_sm t).add stronglyMeasurable_const))
    have hF_int : Integrable F_t Q := by
      have hMG : ∀ x, |sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar| ≤
          (Bk * R + Bh) ^ 2 + sgdPopLoss k h π vStar := fun x ↦ by
        have h1 : sgdPopLoss k h π (v (t + 1) x) ≤ (Bk * R + Bh) ^ 2 := by
          rw [sgdPopLoss_def]
          exact (integral_mono (integrable_sgdQuadLoss π hk_meas hh_meas hk_bdd hh_bdd _)
            (integrable_const ((Bk * R + Bh) ^ 2)) fun s ↦ by
              rw [sgdQuadLoss_apply, ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add
                ((abs_real_inner_le_norm _ _).trans
                  (mul_le_mul (hBk s) (hR x) (norm_nonneg _) (le_max_right _ _))) (hBh s))) 2
          ).trans_eq (by simp [probReal_univ])
        rw [abs_le]; constructor <;> linarith only [h1, sgdPopLoss_nonneg k h π (v (t + 1) x),
          sgdPopLoss_nonneg k h π vStar]
      refine Integrable.of_bound (hF_sm.mono (Filtration.piLE.le t)).aestronglyMeasurable
        ((1 + η t) * (R' ^ 2 + 1) +
          4 * α (t + 1) * ((Bk * R + Bh) ^ 2 + sgdPopLoss k h π vStar))
        (Filter.Eventually.of_forall fun x ↦ ?_)
      have hnr2 : ‖v (t + 1) x - vStar‖ ^ 2 ≤ R' ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add (hR x) le_rfl)) 2
      rw [Real.norm_eq_abs, show F_t x = (1 + η t) * (‖v (t + 1) x - vStar‖ ^ 2 + 1) -
        4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar) by
          dsimp only [F_t]; ring]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_mul,
        abs_of_nonneg (mul_nonneg (by positivity) (hα_nn _))]
      have h1 := mul_le_mul_of_nonneg_left (add_le_add hnr2 (le_rfl (a := (1 : ℝ))))
        (add_nonneg zero_le_one (hη_nn t))
      have h2 := mul_le_mul_of_nonneg_left (hMG x)
        (mul_nonneg (show (0 : ℝ) ≤ 4 by positivity) (hα_nn (t + 1)))
      linarith only [h1, h2]
    exact condExp_sub_const_mul_ae_le (μ := Q) (Filtration.piLE.le t)
      (U (t + 1)) F_t (fun x ↦ Ψ (x (t + 1)) (v (t + 1) x))
      (fun x ↦ PΨ (x t) (v (t + 1) x))
      (fun x ↦ ‖v (t + 1) x - vStar‖ ^ 2)
      (fun x ↦ 4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar))
      (U t)
      (fun x ↦ η t * (‖v (t + 1) x - vStar‖ ^ 2 + 1))
      (2 * α (t + 1))
      (fun _ ↦ rfl) (hU_int (t + 1)) hF_sm hF_int (hcond_Ψ t).1 (hcond_Ψ t).2
      (fun _ ↦ rfl) (fun x ↦ by
        have hFt_x : F_t x = (‖v (t + 1) x - vStar‖ ^ 2 + 1) -
            4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar) +
            η t * (‖v (t + 1) x - vStar‖ ^ 2 + 1) := rfl
        linarith only [hstep_pt t x, hFt_x])
  have h2αC_zero : Tendsto (fun t ↦ 2 * α (t + 1) * CΨ) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero, zero_mul] using
      ((hα_zero.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul_const CΨ
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.mp
    (h2αC_zero.eventually (ge_mem_nhds (div_pos zero_lt_one zero_lt_two)))
  have hU_lb : ∀ t ≥ t₀, ∀ x, (1 / 2 : ℝ) * (‖v (t + 1) x - vStar‖ ^ 2 + 1) ≤ U t x :=
    fun t ht x ↦
      half_le_sub_of_le (mul_nonneg zero_le_two (hα_nn (t + 1))) (ht₀ t ht)
        (hPΨ_bdd (x t) (v (t + 1) x)) (sq_nonneg _)
  obtain ⟨hD_ae, hV_ae⟩ := shifted_piLE_ae_summable_and_tendsto (Q := Q) U
    (fun t x ↦ ‖v (t + 1) x - vStar‖ ^ 2 + 1)
    (fun t x ↦ 4 * α (t + 1) * (sgdPopLoss k h π (v (t + 1) x) - sgdPopLoss k h π vStar))
    η t₀ hU_meas
    (fun t ↦ stronglyMeasurable_const.mul
      (((continuous_sgdPopLoss π hk_meas hh_meas hk_bdd hh_bdd).measurable.comp
        (hv_meas t)).stronglyMeasurable.sub stronglyMeasurable_const))
    hU_int hη_nn hη_sum
    (fun t x ↦ mul_nonneg (mul_nonneg (by positivity) (hα_nn _))
      (sub_nonneg.mpr (hvStar_min _)))
    (fun _ _ ↦ add_nonneg (sq_nonneg _) zero_le_one)
    hU_lb hcond_U
  exact prop_sgd_convergence_from_asm hρ0 hρ1 herg hk_meas hh_meas hk_bdd hh_bdd
    hα_nn hα_nsum hα_zero v₀ vStar hvStar_min hvStar_grad0 hCg hgrad_bdd U t₀ hU_lb hD_ae hV_ae

/-- **Quadratic SGD convergence under uniform geometric ergodicity**: if `S_proc` is a Markov
chain with transition kernel `κ`, initial law `μ₀`, and uniform geometric ergodicity
`tvDist ((κ ^ t) s) π ≤ K * ρ ^ t` (`0 ≤ ρ < 1`), features `k` and target `h` are uniformly
bounded and measurable, and step sizes `α` satisfy the Robbins–Monro conditions plus bounded
variation `∑ t, |α (t + 1) - α t| < ∞` (automatically satisfied when `α` is antitone), then
there exists a global minimizer `vStar` of `G = sgdPopLoss k h π` such that `G(v_t) → G(vStar)`
and `G_t(v_t) → G(vStar)` almost surely. -/
theorem prop_sgd_convergence {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ π : Measure S} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ] {S_proc : ℕ → Ω → S}
    (hS_meas : ∀ t, Measurable (S_proc t))
    (hS_law : HasLaw (fun ω t ↦ S_proc t ω) (markovChainLaw μ₀ κ) P)
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α)
    (hα_sq : Summable (fun t ↦ α t ^ 2)) (hα_bv : Summable (fun t ↦ |α (t + 1) - α t|))
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ vStar : EuclideanSpace ℝ (Fin d),
      (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdPopLoss k h π (sgdIter k h α S_proc v₀ t ω))
          atTop (𝓝 (sgdPopLoss k h π vStar))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdStepLoss k h P S_proc t (sgdIter k h α S_proc v₀ t ω))
          atTop (𝓝 (sgdPopLoss k h π vStar))) := by
  obtain ⟨vStar, hvStar_min, hpop_can, hstep_can⟩ :=
    prop_sgd_convergence_canonical (μ₀ := μ₀) hρ0 hρ1 herg hk_meas hh_meas hk_bdd hh_bdd
      hα_nn hα_nsum hα_sq hα_bv v₀
  let φ : Ω → (ℕ → S) := fun ω t ↦ S_proc t ω
  have hφ : Measurable φ := measurable_pi_iff.mpr hS_meas
  have hiter_eq : ∀ t ω, sgdIter k h α S_proc v₀ t ω =
      sgdIter k h α (fun n x ↦ x n) v₀ t (φ ω) := fun t ω ↦ by
    induction t with
    | zero => simp [sgdIter_zero]
    | succ t ih => simp [sgdIter_succ, ih, φ]
  have hstep_eq : ∀ t v, sgdStepLoss k h P S_proc t v =
      sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t v := fun t v ↦ by
    have hg_meas : Measurable (fun x : ℕ → S ↦ sgdQuadLoss k h (x t) v) := by
      simp_rw [sgdQuadLoss_apply]
      exact (((measurable_inner_const hk_meas v).sub hh_meas).pow_const 2).comp
        (measurable_pi_apply t)
    rw [sgdStepLoss_def, sgdStepLoss_def, ← hS_law.map_eq,
      integral_map hφ.aemeasurable hg_meas.aestronglyMeasurable]
  have hv_can_m : ∀ t, Measurable (sgdIter k h α (fun n (x : ℕ → S) ↦ x n) v₀ t) := by
    intro t
    cases t with
    | zero =>
      have h0 : sgdIter k h α (fun n (x : ℕ → S) ↦ x n) v₀ 0 = fun _ ↦ v₀ := by
        funext x; exact sgdIter_zero _ _ _ _ _ x
      rw [h0]
      exact measurable_const
    | succ n =>
      exact (measurable_sgdIter_canonical hk_meas hh_meas α v₀ n).mono
        (Filtration.piLE.le n) le_rfl
  have hG_m : ∀ t, Measurable (fun x : ℕ → S ↦
      sgdPopLoss k h π (sgdIter k h α (fun n x ↦ x n) v₀ t x)) := fun t ↦
    (continuous_sgdPopLoss π hk_meas hh_meas hk_bdd hh_bdd).measurable.comp (hv_can_m t)
  have hGt_m : ∀ t, Measurable (fun x : ℕ → S ↦
      sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t
        (sgdIter k h α (fun n x ↦ x n) v₀ t x)) := fun t ↦ by
    have hcont : Continuous (sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t) := by
      have heq : sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t =
          sgdPopLoss k h ((markovChainLaw μ₀ κ).map (fun x ↦ x t)) := by
        ext v
        have hgv_meas : Measurable (fun s ↦ sgdQuadLoss k h s v) := by
          simp_rw [sgdQuadLoss_apply]
          exact ((measurable_inner_const hk_meas v).sub hh_meas).pow_const 2
        rw [sgdStepLoss_def, sgdPopLoss_def,
          integral_map (measurable_pi_apply t).aemeasurable hgv_meas.aestronglyMeasurable]
      have : IsFiniteMeasure ((markovChainLaw μ₀ κ).map (fun x ↦ x t)) :=
        Measure.isFiniteMeasure_map (markovChainLaw μ₀ κ) _
      rw [heq]; exact continuous_sgdPopLoss _ hk_meas hh_meas hk_bdd hh_bdd
    exact hcont.measurable.comp (hv_can_m t)
  refine ⟨vStar, hvStar_min, ?_, ?_⟩
  · have hpop_map : ∀ᵐ x ∂(Measure.map φ P),
        Tendsto (fun t ↦ sgdPopLoss k h π (sgdIter k h α (fun n x ↦ x n) v₀ t x))
          atTop (𝓝 (sgdPopLoss k h π vStar)) := by
      rw [hS_law.map_eq]
      exact hpop_can
    have h1 := (ae_map_iff hφ.aemeasurable
      (measurableSet_tendsto_real hG_m (sgdPopLoss k h π vStar))).mp hpop_map
    exact h1.mono fun ω hω ↦ by simpa only [hiter_eq] using hω
  · have hstep_map : ∀ᵐ x ∂(Measure.map φ P),
        Tendsto (fun t ↦ sgdStepLoss k h (markovChainLaw μ₀ κ) (fun n x ↦ x n) t
          (sgdIter k h α (fun n x ↦ x n) v₀ t x))
          atTop (𝓝 (sgdPopLoss k h π vStar)) := by
      rw [hS_law.map_eq]
      exact hstep_can
    have h1 := (ae_map_iff hφ.aemeasurable
      (measurableSet_tendsto_real hGt_m (sgdPopLoss k h π vStar))).mp hstep_map
    exact h1.mono fun ω hω ↦ by simpa only [hstep_eq, hiter_eq] using hω

/-- **Parameter convergence under positive-definite Gram matrix**: under the hypotheses of
`prop_sgd_convergence` together with strict coercivity
`∀ u, lam * ‖u‖ ^ 2 ≤ ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π` (`0 < lam`), the global minimizer `vStar` is unique
and the SGD iterates converge almost surely: `v_t → vStar` a.s. -/
theorem prop_sgd_convergence_of_posDef {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ π : Measure S} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ] {S_proc : ℕ → Ω → S}
    (hS_meas : ∀ t, Measurable (S_proc t))
    (hS_law : HasLaw (fun ω t ↦ S_proc t ω) (markovChainLaw μ₀ κ) P)
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {lam : ℝ} (hlam : 0 < lam) (hpd : ∀ u, lam * ‖u‖ ^ 2 ≤ ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π)
    {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α)
    (hα_sq : Summable (fun t ↦ α t ^ 2)) (hα_bv : Summable (fun t ↦ |α (t + 1) - α t|))
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃! vStar : EuclideanSpace ℝ (Fin d),
      (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) ∧
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdIter k h α S_proc v₀ t ω) atTop (𝓝 vStar) := by
  obtain ⟨vStar, hvStar_min, hpop_ae, _⟩ :=
    prop_sgd_convergence hS_meas hS_law hρ0 hρ1 herg hk_meas hh_meas hk_bdd hh_bdd
      hα_nn hα_nsum hα_sq hα_bv v₀
  obtain ⟨v₀', hv₀'_min, hv₀'_grad⟩ :=
    finite_dim_quad_argmin_exists π hk_meas hh_meas hk_bdd hh_bdd
  have huniq : ∀ v, (∀ w, sgdPopLoss k h π v ≤ sgdPopLoss k h π w) → v = v₀' := fun v hv ↦ by
    have heq : sgdPopLoss k h π v - sgdPopLoss k h π v₀' = 0 :=
      le_antisymm (sub_nonpos.mpr (hv v₀')) (sub_nonneg.mpr (hv₀'_min v))
    rw [sgdPopLoss_sub_min_eq π hk_meas hh_meas hk_bdd hh_bdd hv₀'_grad v] at heq
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hpd (v - v₀')]) (sq_nonneg _))))
  have hvStar_eq : vStar = v₀' := huniq vStar hvStar_min
  subst hvStar_eq
  refine ⟨vStar, ⟨hvStar_min, ?_⟩, fun v ⟨hv, _⟩ ↦ huniq v hv⟩
  filter_upwards [hpop_ae] with ω hω
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq_zero :
      Tendsto (fun t ↦ ‖sgdIter k h α S_proc v₀ t ω - vStar‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (by
      simpa only [sub_self, zero_div] using
        (hω.sub (tendsto_const_nhds (x := sgdPopLoss k h π vStar))).div_const lam)
    rw [le_div_iff₀ hlam, mul_comm,
      sgdPopLoss_sub_min_eq π hk_meas hh_meas hk_bdd hh_bdd hv₀'_grad]
    exact hpd _
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq_zero.sqrt

/-- **Quadratic SGD convergence under uniform geometric ergodicity (antitone step sizes)**:
specialization of `prop_sgd_convergence` when the nonnegative Robbins–Monro step sizes `α` are
antitone (`Antitone α`), automatically ensuring `∑ t, |α (t + 1) - α t| < ∞`. -/
theorem prop_sgd_convergence_of_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ π : Measure S} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ] {S_proc : ℕ → Ω → S}
    (hS_meas : ∀ t, Measurable (S_proc t))
    (hS_law : HasLaw (fun ω t ↦ S_proc t ω) (markovChainLaw μ₀ κ) P)
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α)
    (hα_sq : Summable (fun t ↦ α t ^ 2)) (hα_anti : Antitone α)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃ vStar : EuclideanSpace ℝ (Fin d),
      (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdPopLoss k h π (sgdIter k h α S_proc v₀ t ω))
          atTop (𝓝 (sgdPopLoss k h π vStar))) ∧
        (∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdStepLoss k h P S_proc t (sgdIter k h α S_proc v₀ t ω))
          atTop (𝓝 (sgdPopLoss k h π vStar))) :=
  prop_sgd_convergence hS_meas hS_law hρ0 hρ1 herg hk_meas hh_meas hk_bdd hh_bdd
    hα_nn hα_nsum hα_sq (summable_abs_sub_succ_of_antitone hα_nn hα_anti) v₀

/-- **Parameter convergence under positive-definite Gram matrix (antitone step sizes)**:
specialization of `prop_sgd_convergence_of_posDef` for nonnegative antitone step sizes
`Antitone α`. -/
theorem prop_sgd_convergence_of_posDef_antitone {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ₀ π : Measure S} [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure π] {κ : Kernel S S} [IsMarkovKernel κ] {S_proc : ℕ → Ω → S}
    (hS_meas : ∀ t, Measurable (S_proc t))
    (hS_law : HasLaw (fun ω t ↦ S_proc t ω) (markovChainLaw μ₀ κ) P)
    {K ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (herg : ∀ (t : ℕ) (s : S), tvDist ((κ ^ t) s) π ≤ K * ρ ^ t)
    {k : S → EuclideanSpace ℝ (Fin d)} {h : S → ℝ} {B_k B_h : ℝ}
    (hk_meas : Measurable k) (hh_meas : Measurable h)
    (hk_bdd : ∀ s, ‖k s‖ ≤ B_k) (hh_bdd : ∀ s, |h s| ≤ B_h)
    {lam : ℝ} (hlam : 0 < lam) (hpd : ∀ u, lam * ‖u‖ ^ 2 ≤ ∫ s, ⟪k s, u⟫_ℝ ^ 2 ∂π)
    {α : ℕ → ℝ} (hα_nn : ∀ t, 0 ≤ α t) (hα_nsum : ¬ Summable α)
    (hα_sq : Summable (fun t ↦ α t ^ 2)) (hα_anti : Antitone α)
    (v₀ : EuclideanSpace ℝ (Fin d)) :
    ∃! vStar : EuclideanSpace ℝ (Fin d),
      (∀ v, sgdPopLoss k h π vStar ≤ sgdPopLoss k h π v) ∧
        ∀ᵐ ω ∂P, Tendsto (fun t ↦ sgdIter k h α S_proc v₀ t ω) atTop (𝓝 vStar) :=
  prop_sgd_convergence_of_posDef hS_meas hS_law hρ0 hρ1 herg hk_meas hh_meas hk_bdd hh_bdd
    hlam hpd hα_nn hα_nsum hα_sq (summable_abs_sub_succ_of_antitone hα_nn hα_anti) v₀

end RepairedProp21Main

end

end Papers.arxiv_2408_00991

end

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Weber, Bahman Gharesifard, Christian
   Ebenbauer, "Inferring Global Exponential Stability Properties using Lie-bracket
   Approximations", arXiv:2409.03871, https://arxiv.org/abs/2409.03871. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03871.ExpansionDefs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Auxiliary Functional-Expansion and Comparison Bounds

Proves the auxiliary bounds on scaled virtual inputs, iterated dither integrals, subinterval and
period-grid functional-expansion remainders, and drift / Lie-bracket trajectory comparison terms
for `arXiv:2409.03871v1` (*Inferring Global Exponential Stability Properties using Lie-bracket
Approximations (Extended Version)*, Marc Weber, Bahman Gharesifard, Christian Ebenbauer).

## Main declarations

* `Papers.arxiv_2409_03871.abs_scaledInput_le`,
  `Papers.arxiv_2409_03871.abs_singleIntegral_le`,
  `Papers.arxiv_2409_03871.abs_doubleIntegral_le`: iterated dither bounds.
* `Papers.arxiv_2409_03871.norm_termQV1_le`,
  `Papers.arxiv_2409_03871.norm_termQV2Verbatim_le` and
  `Papers.arxiv_2409_03871.norm_termQV2_le`,
  `Papers.arxiv_2409_03871.norm_termQ1T_le`,
  `Papers.arxiv_2409_03871.norm_termQ1_le`,
  `Papers.arxiv_2409_03871.norm_termH_le`,
  `Papers.arxiv_2409_03871.norm_termI_le`.
* `Papers.arxiv_2409_03871.norm_termRL1_le`,
  `Papers.arxiv_2409_03871.norm_termRT1_le`,
  `Papers.arxiv_2409_03871.norm_termR_le` and
  `Papers.arxiv_2409_03871.norm_termR_le_rpow_neg_pStar`.
* `Papers.arxiv_2409_03871.norm_termJ0_le`,
  `Papers.arxiv_2409_03871.integral_norm_termJ0_le`, and
  `Papers.arxiv_2409_03871.norm_termJij_le_of_ge_one`,
  `Papers.arxiv_2409_03871.integral_norm_termJij_le_of_ge_one`,
  `Papers.arxiv_2409_03871.norm_termJij_le`,
  `Papers.arxiv_2409_03871.integral_norm_termJij_le`.

## Source correspondence

* `src/lemmata/auxiliary-bounds-common.tex`:
  `\label{prop:auxiliary-bounds}`.
* `src/lemmata/auxiliary-bounds-{QV1,QV2,Q1T,Q1,H,I,RL1,RT1,R}.tex`:
  `\label{lemma:bounds:QV1}`–`\label{lemma:bounds:R}`.
* `src/lemmata/auxiliary-bounds-{J0,Jij}.tex`:
  `\label{lemma:bounds:J0}`, `\label{lemma:bounds:Jij}`.

## Formalization Notes

* In `\label{lemma:bounds:RL1}` and `\label{lemma:bounds:RT1}`, time variation of $[f_i, f_j]$ and
  the $L \in (0, 1)$ regime require $\max(L, L^2)$ and $(l + 1)^3$; see
  `README.md#formalization-notes`.
* In `\label{lemma:bounds:Jij}`, Case 3 ($p_i + p_j < 1$) contributes an extra
  $2\pi L \Lambda_1 \|x_0\| \omega_1^{p'' - 1}$ term because $\bar{x}$ does not carry a
  finite-$\omega_1$ drift for sub-unit pairs; both the $p_i + p_j \ge 1$ bound and the general
  bound are proved.
-/

@[expose] public section

namespace Papers.arxiv_2409_03871

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

noncomputable section

/-! ### 1. Private integral, exponent, and combinatorial helpers -/

private lemma abs_extInput_le_one {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (i : Fin (l + 1)) (s : ℝ) : |extInput u i s| ≤ 1 :=
  Fin.cases (by simp) (fun j ↦ hu.abs_le_one j s) i

private lemma rpow_mul_ditherPeriod {ω a : ℝ} (hω : 0 < ω) :
    ω ^ a * ditherPeriod ω = 2 * Real.pi * ω ^ (a - 1) := by
  rw [ditherPeriod_def, div_eq_mul_inv, ← Real.rpow_neg_one ω,
    show ω ^ a * (2 * Real.pi * ω ^ (-1 : ℝ)) = 2 * Real.pi * (ω ^ a * ω ^ (-1 : ℝ)) by ring,
    ← Real.rpow_add hω, sub_eq_add_neg]

private lemma half_rpow_mul_ditherPeriod_sq {ω a : ℝ} (hω : 0 < ω) :
    (1 / 2 : ℝ) * ω ^ a * ditherPeriod ω ^ 2 = Real.pi * ω ^ (a - 1) * ditherPeriod ω := by
  calc (1 / 2 : ℝ) * ω ^ a * ditherPeriod ω ^ 2
    _ = (1 / 2 : ℝ) * (ω ^ a * ditherPeriod ω) * ditherPeriod ω := by ring
    _ = (1 / 2 : ℝ) * (2 * Real.pi * ω ^ (a - 1)) * ditherPeriod ω := by
        rw [rpow_mul_ditherPeriod hω]
    _ = Real.pi * ω ^ (a - 1) * ditherPeriod ω := by ring

private lemma sixth_rpow_mul_ditherPeriod_cube {ω a : ℝ} (hω : 0 < ω) :
    (1 / 6 : ℝ) * ω ^ a * ditherPeriod ω ^ 3 =
      (2 / 3 : ℝ) * Real.pi ^ 2 * ω ^ (a - 2) * ditherPeriod ω := by
  have hexp : a - 1 - 1 = a - 2 := by ring
  calc (1 / 6 : ℝ) * ω ^ a * ditherPeriod ω ^ 3
    _ = (1 / 6 : ℝ) * ((ω ^ a * ditherPeriod ω) * ditherPeriod ω) * ditherPeriod ω := by ring
    _ = (1 / 6 : ℝ) * (2 * Real.pi * (ω ^ (a - 1) * ditherPeriod ω)) * ditherPeriod ω := by
        rw [rpow_mul_ditherPeriod hω]; ring
    _ = (1 / 6 : ℝ) * (2 * Real.pi * (2 * Real.pi * ω ^ (a - 1 - 1))) * ditherPeriod ω := by
        rw [rpow_mul_ditherPeriod hω]
    _ = (2 / 3 : ℝ) * Real.pi ^ 2 * ω ^ (a - 2) * ditherPeriod ω := by rw [hexp]; ring

private lemma norm_sum_le_card_mul {ι E : Type*} [SeminormedAddCommGroup E] (s : Finset ι)
    (g : ι → E) {C : ℝ} (hg : ∀ i ∈ s, ‖g i‖ ≤ C) : ‖∑ i ∈ s, g i‖ ≤ (s.card : ℝ) * C :=
  (norm_sum_le s g).trans <| (Finset.sum_le_sum hg).trans_eq <| by
    rw [Finset.sum_const, nsmul_eq_mul]

private lemma norm_univ_sum_le {m : ℕ} {E : Type*} [SeminormedAddCommGroup E]
    (g : Fin m → E) {C : ℝ} (hg : ∀ i, ‖g i‖ ≤ C) : ‖∑ i : Fin m, g i‖ ≤ (m : ℝ) * C := by
  simpa using norm_sum_le_card_mul Finset.univ g fun i _ ↦ hg i

private lemma norm_integral_le_const_mul_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ‖g s‖ ≤ C) :
    ‖∫ s in a..b, g s‖ ≤ C * (b - a) := by
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    fun s hs ↦ h s (by rw [uIoc_of_le hab] at hs; exact Ioc_subset_Icc_self hs)
  rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hle

private lemma integral_sub_left_eq (a b : ℝ) :
    (∫ s in a..b, (s - a)) = (1 / 2 : ℝ) * (b - a) ^ 2 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x) a, sub_self, integral_id]
  ring

private lemma norm_integral_le_half_mul_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ‖g s‖ ≤ C * (s - a)) :
    ‖∫ s in a..b, g s‖ ≤ (1 / 2 : ℝ) * C * (b - a) ^ 2 := by
  have hle : ‖∫ s in a..b, g s‖ ≤ ∫ s in a..b, C * (s - a) :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun s hs ↦ h s (Ioc_subset_Icc_self hs))
      ((continuous_const.mul (continuous_id.sub continuous_const)).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul, integral_sub_left_eq] at hle
  linarith

private lemma integral_sub_left_sq_eq (a b : ℝ) :
    (∫ s in a..b, (s - a) ^ 2) = (1 / 3 : ℝ) * (b - a) ^ 3 := by
  rw [intervalIntegral.integral_comp_sub_right (fun x : ℝ ↦ x ^ 2) a, sub_self, integral_pow]
  ring

private lemma norm_integral_le_third_mul_cube {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {a b C : ℝ} (hab : a ≤ b) (h : ∀ s ∈ Icc a b, ‖g s‖ ≤ C * (s - a) ^ 2) :
    ‖∫ s in a..b, g s‖ ≤ (1 / 3 : ℝ) * C * (b - a) ^ 3 := by
  have hle : ‖∫ s in a..b, g s‖ ≤ ∫ s in a..b, C * (s - a) ^ 2 :=
    intervalIntegral.norm_integral_le_of_norm_le hab
      (Filter.Eventually.of_forall fun s hs ↦ h s (Ioc_subset_Icc_self hs))
      ((continuous_const.mul ((continuous_id.sub continuous_const).pow 2)).intervalIntegrable a b)
  rw [intervalIntegral.integral_const_mul, integral_sub_left_sq_eq] at hle
  linarith

private lemma norm_triple_integral_le {n l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u)
    (ω₁ : ℝ) (i : Fin l) (j m : Fin (l + 1)) {G : ℝ → EuclideanSpace ℝ (Fin n)} {ts te B : ℝ}
    (hste : ts ≤ te) (hG : ∀ σ ∈ Icc ts te, ‖G σ‖ ≤ B) :
    ‖∫ θ in ts..te, u i (ω₁ * θ) • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
        ∫ σ in ts..τ, extInput u m (ω₁ * σ) • G σ‖ ≤ (1 / 6 : ℝ) * B * (te - ts) ^ 3 := by
  have h1 : ∀ τ ∈ Icc ts te, ‖∫ σ in ts..τ, extInput u m (ω₁ * σ) • G σ‖ ≤ B * (τ - ts) :=
    fun τ hτ ↦ norm_integral_le_const_mul_sub hτ.1 fun σ hσ ↦ by
      rw [norm_smul, Real.norm_eq_abs, ← one_mul B]
      exact mul_le_mul (abs_extInput_le_one hu m _)
        (hG σ ⟨hσ.1, hσ.2.trans hτ.2⟩) (norm_nonneg _) zero_le_one
  have h2 : ∀ θ ∈ Icc ts te, ‖∫ τ in ts..θ, extInput u j (ω₁ * τ) •
      ∫ σ in ts..τ, extInput u m (ω₁ * σ) • G σ‖ ≤ (1 / 2 : ℝ) * B * (θ - ts) ^ 2 :=
    fun θ hθ ↦ norm_integral_le_half_mul_sq hθ.1 fun τ hτ ↦ by
      rw [norm_smul, Real.norm_eq_abs, ← one_mul (B * (τ - ts))]
      exact mul_le_mul (abs_extInput_le_one hu j _)
        (h1 τ ⟨hτ.1, hτ.2.trans hθ.2⟩) (norm_nonneg _) zero_le_one
  have h3 : ‖∫ θ in ts..te, u i (ω₁ * θ) • ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
      ∫ σ in ts..τ, extInput u m (ω₁ * σ) • G σ‖ ≤
      (1 / 3 : ℝ) * ((1 / 2 : ℝ) * B) * (te - ts) ^ 3 :=
    norm_integral_le_third_mul_cube hste fun θ hθ ↦ by
      rw [norm_smul, Real.norm_eq_abs, ← one_mul ((1 / 2 : ℝ) * B * (θ - ts) ^ 2)]
      exact mul_le_mul (hu.abs_le_one i _) (h2 θ hθ) (norm_nonneg _) zero_le_one
  linarith

private lemma card_upperPairs_cast (l : ℕ) :
    ((upperPairs l).card : ℝ) = (l : ℝ) * ((l : ℝ) - 1) / 2 := by
  rw [card_upperPairs]
  rcases eq_or_ne l 0 with rfl | hl0
  · simp
  · have hmul : 2 * (l * (l - 1) / 2) = l * (l - 1) :=
      Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_pred_self l))
    have hsub : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hl0), Nat.cast_one]
    have hcast : 2 * ((l * (l - 1) / 2 : ℕ) : ℝ) = (l : ℝ) * ((l : ℝ) - 1) := by
      calc 2 * ((l * (l - 1) / 2 : ℕ) : ℝ)
        _ = ((2 * (l * (l - 1) / 2) : ℕ) : ℝ) := by push_cast; rfl
        _ = ((l * (l - 1) : ℕ) : ℝ) := by rw [hmul]
        _ = (l : ℝ) * ((l : ℝ) - 1) := by rw [Nat.cast_mul, hsub]
    linarith

private lemma card_upperPairs_le_half_sq (l : ℕ) :
    ((upperPairs l).card : ℝ) ≤ (1 / 2 : ℝ) * (l : ℝ) ^ 2 := by
  rw [card_upperPairs_cast]; linarith [Nat.cast_nonneg (α := ℝ) l]

private lemma continuous_comp_of_lip {n : ℕ}
    {g : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {K : ℝ}
    (hcont : ∀ x, Continuous (fun t ↦ g t x)) (hlip : ∀ t x y, ‖g t x - g t y‖ ≤ K * ‖x - y‖)
    {γ : ℝ → EuclideanSpace ℝ (Fin n)} (hγ : Continuous γ) : Continuous (fun t ↦ g t (γ t)) := by
  rw [continuous_iff_continuousAt]; intro t
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun s ↦ (norm_sub_le_norm_sub_add_norm_sub (g s (γ s)) (g s (γ t)) (g t (γ t))).trans
      (add_le_add (hlip s (γ s) (γ t)) le_rfl)) ?_
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp hγ.continuousAt).const_mul K).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hcont (γ t)).continuousAt)

/-! ### 2. Bounds on $v_i$, $V_i$, and $V_{ij}$ -/

/-- Uniform amplitude bound $|v_i(t)| \le \omega^{p_i}$ for all $i \in \{0, \dots, l\}$. -/
theorem abs_scaledInput_le {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u) (p : Fin l → ℝ)
    {ω : ℝ} (hω : 0 < ω) (i : Fin (l + 1)) (t : ℝ) :
    |scaledInput u p ω i t| ≤ ω ^ extPower p i := by
  rw [scaledInput_def, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hω _)]
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hω _).le (abs_extInput_le_one hu i _)

/-- Single iterated dither integral bound $|V_i(t_s, t_e)| \le \omega^{p_i} (t_e - t_s)$ for
$t_s \le t_e$. -/
theorem abs_singleIntegral_le {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u) (p : Fin l → ℝ)
    {ω : ℝ} (hω : 0 < ω) (i : Fin (l + 1)) {ts te : ℝ} (hste : ts ≤ te) :
    |singleIntegral u p ω i ts te| ≤ ω ^ extPower p i * (te - ts) := by
  rw [singleIntegral_def, ← Real.norm_eq_abs]
  exact norm_integral_le_const_mul_sub hste fun θ _ ↦ by
    rw [Real.norm_eq_abs]; exact abs_scaledInput_le hu p hω i θ

/-- Double iterated dither integral bound
$|V_{ij}(t_s, t_e)| \le \frac{1}{2} \omega^{p_i + p_j} (t_e - t_s)^2$ for $t_s \le t_e$. -/
theorem abs_doubleIntegral_le {l : ℕ} {u : Fin l → ℝ → ℝ} (hu : AssumptionUi u) (p : Fin l → ℝ)
    {ω : ℝ} (hω : 0 < ω) (i j : Fin (l + 1)) {ts te : ℝ} (hste : ts ≤ te) :
    |doubleIntegral u p ω i j ts te| ≤
      (1 / 2 : ℝ) * ω ^ (extPower p i + extPower p j) * (te - ts) ^ 2 := by
  rw [doubleIntegral_def, ← Real.norm_eq_abs]
  exact norm_integral_le_half_mul_sq hste fun θ hθ ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |scaledInput u p ω i θ| * |singleIntegral u p ω j ts θ|
      _ ≤ ω ^ extPower p i * (ω ^ extPower p j * (θ - ts)) :=
          mul_le_mul (abs_scaledInput_le hu p hω i θ) (abs_singleIntegral_le hu p hω j hθ.1)
            (abs_nonneg _) (Real.rpow_pos_of_pos hω _).le
      _ = (ω ^ extPower p i * ω ^ extPower p j) * (θ - ts) := by ring
      _ = ω ^ (extPower p i + extPower p j) * (θ - ts) := by rw [← Real.rpow_add hω]

private lemma abs_singleIntegral_succ_le_two_pi {l : ℕ} {u : Fin l → ℝ → ℝ}
    (hu : AssumptionUi u) (p : Fin l → ℝ) {ω₁ ts te : ℝ} (hω1 : 1 ≤ ω₁)
    (hste : ts ≤ te) (hT : te - ts ≤ ditherPeriod ω₁) (i : Fin l) :
    |singleIntegral u p ω₁ i.succ ts te| ≤ 2 * Real.pi * ω₁ ^ (pPrime p - 1) := by
  have hω0 : 0 < ω₁ := zero_lt_one.trans_le hω1
  calc |singleIntegral u p ω₁ i.succ ts te|
    _ ≤ ω₁ ^ p i * (te - ts) := by simpa using abs_singleIntegral_le hu p hω0 i.succ hste
    _ ≤ ω₁ ^ pPrime p * ditherPeriod ω₁ :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hω1 (le_pPrime p i)) hT
          (sub_nonneg.mpr hste) (Real.rpow_pos_of_pos hω0 _).le
    _ = 2 * Real.pi * ω₁ ^ (pPrime p - 1) := rpow_mul_ditherPeriod hω0

/-! ### 3. Remainder bounds (`\label{lemma:bounds:QV1}`–`\label{lemma:bounds:R}`) -/

section RemainderBounds

variable {n l : ℕ}
  {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {L t₀ t₁ ω₁ Lambda1 : ℝ}
  {x₀ : EuclideanSpace ℝ (Fin n)}

private lemma mul_norm_esTrajectory_le
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    {C t : ℝ} (hC : 0 ≤ C) (ht : t ∈ Icc t₀ t₁) :
    C * ‖esTrajectory f u p ω₁ t₀ x₀ t‖ ≤ C * Lambda1 * ‖x₀‖ := by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hfe.norm_esTrajectory_le t ht) hC

/-- Subinterval norm bound on $Q_{V_1}(t_s, t_e)$. -/
theorem norm_termQV1_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termQV1 f u p ω₁ t₀ x₀ ts te‖ ≤
      Real.pi * (l : ℝ) * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hf.L_pos.le
    (zero_le_one.trans hfe.one_le_Lambda1)) (norm_nonneg x₀)
  rw [termQV1_def]
  refine (norm_univ_sum_le _ (C := Real.pi * B * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁)
    fun i ↦ ?_).trans_eq (by dsimp [B]; ring)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hfe.ω₁_pos _)]
  have houter : ‖∫ θ in ts..te, ∫ τ in ts..θ,
      u i (ω₁ * θ) • timePartial (f i.succ) τ (esTrajectory f u p ω₁ t₀ x₀ τ)‖ ≤
      (1 / 2 : ℝ) * B * (te - ts) ^ 2 :=
    norm_integral_le_half_mul_sq hste fun θ hθ ↦
      norm_integral_le_const_mul_sub hθ.1 fun τ hτ ↦ by
        rw [norm_smul, Real.norm_eq_abs, ← one_mul B]
        exact mul_le_mul (hu.abs_le_one i _)
          ((hf.norm_df_le i.succ τ _).trans (mul_norm_esTrajectory_le hfe hf.L_pos.le
            ⟨hts.trans hτ.1, (hτ.2.trans hθ.2).trans hte⟩))
          (norm_nonneg _) zero_le_one
  calc ω₁ ^ p i * ‖∫ θ in ts..te, ∫ τ in ts..θ,
        u i (ω₁ * θ) • timePartial (f i.succ) τ (esTrajectory f u p ω₁ t₀ x₀ τ)‖
    _ ≤ ω₁ ^ pPrime p * ((1 / 2 : ℝ) * B * ditherPeriod ω₁ ^ 2) :=
        mul_le_mul (Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ (le_pPrime p i))
          (houter.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sub_nonneg.mpr hste) hT 2) (by positivity)))
          (norm_nonneg _) (Real.rpow_pos_of_pos hfe.ω₁_pos _).le
    _ = B * ((1 / 2 : ℝ) * ω₁ ^ pPrime p * ditherPeriod ω₁ ^ 2) := by ring
    _ = Real.pi * B * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
        rw [half_rpow_mul_ditherPeriod_sq hfe.ω₁_pos]; ring

private lemma norm_termQV2_summand_le {ts te : ℝ} (hu : AssumptionUi u)
    (hf : AssumptionFiWith f L) (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁)
    (i : Fin l) (j : Fin (l + 1)) :
    ‖ω₁ ^ (p i + extPower p j) • ∫ θ in ts..te, u i (ω₁ * θ) •
        ∫ τ in ts..θ, extInput u j (ω₁ * τ) • ∫ σ in ts..τ,
          timePartial (lieDeriv (f j) (f i.succ)) σ (esTrajectory f u p ω₁ t₀ x₀ σ)‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) *
        ditherPeriod ω₁ := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hf.L_pos.le
    (zero_le_one.trans hfe.one_le_Lambda1)) (norm_nonneg x₀)
  have h3 := norm_triple_integral_le hu ω₁ i j 0 hste fun σ hσ ↦
    (hf.norm_dlie1_le i.succ j σ _).trans
      (mul_norm_esTrajectory_le hfe hf.L_pos.le ⟨hts.trans hσ.1, hσ.2.trans hte⟩)
  simp only [extInput_zero, one_smul] at h3
  have hrpow : ω₁ ^ (p i + extPower p j - 2) ≤ ω₁ ^ (pPrime p - 1) :=
    Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
      (by linarith [le_pPrime p i, extPower_le_pPrime p j, pPrime_lt_one hp])
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hfe.ω₁_pos _)]
  calc ω₁ ^ (p i + extPower p j) * _
    _ ≤ ω₁ ^ (p i + extPower p j) * ((1 / 6 : ℝ) * B * ditherPeriod ω₁ ^ 3) :=
        mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr hste) hT 3) (by positivity)))
          (Real.rpow_pos_of_pos hfe.ω₁_pos _).le
    _ = B * ((1 / 6 : ℝ) * ω₁ ^ (p i + extPower p j) * ditherPeriod ω₁ ^ 3) := by ring
    _ = B * ((2 / 3 : ℝ) * Real.pi ^ 2 * ω₁ ^ (p i + extPower p j - 2) * ditherPeriod ω₁) := by
        rw [sixth_rpow_mul_ditherPeriod_cube hfe.ω₁_pos]
    _ ≤ B * ((2 / 3 : ℝ) * Real.pi ^ 2 * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁) := by
        have hT0 := (ditherPeriod_pos hfe.ω₁_pos).le; gcongr
    _ = (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) *
          ditherPeriod ω₁ := by dsimp [B]; ring

/-- Subinterval norm bound on `termQV2` (summing over $1 \le i \le l$). -/
theorem norm_termQV2_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termQV2 f u p ω₁ t₀ x₀ ts te‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) * ((l : ℝ) + 1) * L * Lambda1 * ‖x₀‖ *
        ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
  rw [termQV2_def]
  refine (norm_univ_sum_le _ fun i ↦ norm_univ_sum_le _ fun j ↦
    norm_termQV2_summand_le hu hf hp hfe hts hste hte hT i j).trans_eq ?_
  rw [Nat.cast_add, Nat.cast_one]; ring

/-- Subinterval norm bound on `termQV2Verbatim` (summing over $1 \le i < l$). -/
theorem norm_termQV2Verbatim_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termQV2Verbatim f u p ω₁ t₀ x₀ ts te‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) ^ 2 * L * Lambda1 * ‖x₀‖ *
        ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
  set S : Finset (Fin l) := Finset.univ.filter fun i : Fin l ↦ i.val + 1 < l
  set C : ℝ :=
    (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁
  have hC : 0 ≤ C := by
    have := hf.L_pos.le; have := zero_le_one.trans hfe.one_le_Lambda1
    have := (Real.rpow_pos_of_pos hfe.ω₁_pos (pPrime p - 1)).le
    have := (ditherPeriod_pos hfe.ω₁_pos).le; dsimp [C]; positivity
  have hcard : (S.card : ℝ) * ((l : ℝ) + 1) ≤ (l : ℝ) ^ 2 := by
    rcases eq_or_ne l 0 with rfl | hl0
    · simp [Finset.eq_empty_of_isEmpty S]
    · have hlt : S.card < l := by
        simpa using Finset.card_lt_card ⟨Finset.subset_univ S, fun hsub ↦ by
          have hm := hsub (Finset.mem_univ
            (⟨l - 1, Nat.sub_lt (Nat.pos_of_ne_zero hl0) zero_lt_one⟩ : Fin l))
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hm; omega⟩
      have hle : (S.card : ℝ) ≤ (l : ℝ) - 1 := by
        have h1 : (S.card : ℝ) + 1 ≤ (l : ℝ) := by exact_mod_cast (hlt : S.card + 1 ≤ l)
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ (l : ℝ) + 1)]
  rw [termQV2Verbatim_def]
  refine (norm_sum_le_card_mul S _ fun i _ ↦ norm_univ_sum_le _ fun j ↦
    norm_termQV2_summand_le hu hf hp hfe hts hste hte hT i j).trans ?_
  rw [Nat.cast_add, Nat.cast_one, ← mul_assoc]
  exact (mul_le_mul_of_nonneg_right hcard hC).trans_eq (by dsimp [C]; ring)

/-- Subinterval norm bound on $Q_{1T}(t_s, t_e)$. -/
theorem norm_termQ1T_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termQ1T f u p ω₁ t₀ x₀ ts te‖ ≤
      2 * Real.pi ^ 2 * (l : ℝ) ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  have hts_mem : ts ∈ Icc t₀ t₁ := ⟨hts, hste.trans hte⟩
  have hrp2 : ω₁ ^ (pPrime p - 1) * ω₁ ^ (pPrime p - 1) ≤ ω₁ ^ (pPrime p - 1) := by
    rw [← Real.rpow_add hfe.ω₁_pos]
    exact Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ (by linarith [pPrime_lt_one hp])
  have hprod : ∀ i j : Fin l, |singleIntegral u p ω₁ i.succ ts te| *
      |singleIntegral u p ω₁ j.succ ts te| ≤ 4 * Real.pi ^ 2 * ω₁ ^ (pPrime p - 1) :=
    fun i j ↦ (mul_le_mul (abs_singleIntegral_succ_le_two_pi hu p hfe.one_le_ω₁ hste hT i)
      (abs_singleIntegral_succ_le_two_pi hu p hfe.one_le_ω₁ hste hT j) (abs_nonneg _)
      (mul_nonneg Real.two_pi_pos.le (Real.rpow_pos_of_pos hfe.ω₁_pos _).le)).trans <|
      (by ring : _ = 4 * Real.pi ^ 2 *
        (ω₁ ^ (pPrime p - 1) * ω₁ ^ (pPrime p - 1))).le.trans
        (mul_le_mul_of_nonneg_left hrp2 (by positivity))
  have hlie : ∀ a b : Fin (l + 1),
      ‖lieDeriv (f b) (f a) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤ B := fun a b ↦
    (hf.norm_lie1_le a b ts _).trans (mul_norm_esTrajectory_le hfe hf.L_pos.le hts_mem)
  have hterm : ∀ (i j : Fin l) {c d : Fin (l + 1)},
      ‖lieDeriv (f d) (f c) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤ B →
      |singleIntegral u p ω₁ i.succ ts te| * |singleIntegral u p ω₁ j.succ ts te| *
        ‖lieDeriv (f d) (f c) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
        4 * Real.pi ^ 2 * B * ω₁ ^ (pPrime p - 1) := fun i j {_ _} hcd ↦
    (mul_le_mul (hprod i j) hcd (norm_nonneg _)
      (mul_nonneg (by positivity) (Real.rpow_pos_of_pos hfe.ω₁_pos _).le)).trans_eq (by ring)
  rw [termQ1T_def]
  have hs1 : ‖∑ ij ∈ upperPairs l,
      (singleIntegral u p ω₁ ij.1.succ ts te * singleIntegral u p ω₁ ij.2.succ ts te) •
        lieDeriv (f ij.2.succ) (f ij.1.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
      ((upperPairs l).card : ℝ) * (4 * Real.pi ^ 2 * B * ω₁ ^ (pPrime p - 1)) :=
    norm_sum_le_card_mul (upperPairs l) _ fun ij _ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      exact hterm ij.1 ij.2 (hlie ij.1.succ ij.2.succ)
  have hs2 : ‖∑ i : Fin l, (singleIntegral u p ω₁ i.succ ts te ^ 2) •
      lieDeriv (f i.succ) (f i.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
      (l : ℝ) * (4 * Real.pi ^ 2 * B * ω₁ ^ (pPrime p - 1)) :=
    norm_univ_sum_le _ fun i : Fin l ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, sq]
      exact hterm i i (hlie i.succ i.succ)
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  calc _ ≤ ((upperPairs l).card : ℝ) * (4 * Real.pi ^ 2 * B * ω₁ ^ (pPrime p - 1)) +
          (1 / 2 : ℝ) * ((l : ℝ) * (4 * Real.pi ^ 2 * B * ω₁ ^ (pPrime p - 1))) := by linarith
    _ = 2 * Real.pi ^ 2 * (l : ℝ) ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) := by
        rw [card_upperPairs_cast]; dsimp [B]; ring

/-- Subinterval norm bound on $Q_1(t_s, t_e)$. -/
theorem norm_termQ1_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termQ1 f u p ω₁ t₀ x₀ ts te‖ ≤
      Real.pi * (l : ℝ) * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  rw [termQ1_def]
  refine (norm_univ_sum_le _ (C := Real.pi * B * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁)
    fun i ↦ ?_).trans_eq (by dsimp [B]; ring)
  rw [norm_smul, Real.norm_eq_abs]
  have hV : |doubleIntegral u p ω₁ i.succ 0 ts te| ≤
      Real.pi * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
    calc |doubleIntegral u p ω₁ i.succ 0 ts te|
      _ ≤ (1 / 2 : ℝ) * ω₁ ^ p i * (te - ts) ^ 2 := by
          simpa using abs_doubleIntegral_le hu p hfe.ω₁_pos i.succ 0 hste
      _ ≤ (1 / 2 : ℝ) * ω₁ ^ pPrime p * ditherPeriod ω₁ ^ 2 := by
          have hrp := Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ (le_pPrime p i)
          have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hste) hT 2
          have := (Real.rpow_pos_of_pos hfe.ω₁_pos (pPrime p)).le
          exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity))
            (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
      _ = Real.pi * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ :=
          half_rpow_mul_ditherPeriod_sq hfe.ω₁_pos
  exact (mul_le_mul hV ((hf.norm_lie1_le i.succ 0 ts _).trans
    (mul_norm_esTrajectory_le hfe hf.L_pos.le ⟨hts, hste.trans hte⟩)) (norm_nonneg _)
    (mul_nonneg (mul_nonneg Real.pi_pos.le (Real.rpow_pos_of_pos hfe.ω₁_pos _).le)
      (ditherPeriod_pos hfe.ω₁_pos).le)).trans_eq (by ring)

/-- Subinterval norm bound on $H(t_s, t_e)$. -/
theorem norm_termH_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termH f u p ω₁ t₀ x₀ ts te‖ ≤
      8 * Real.pi ^ 2 * (l : ℝ) ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hf.L_pos.le
    (zero_le_one.trans hfe.one_le_Lambda1)) (norm_nonneg x₀)
  have hts_mem : ts ∈ Icc t₀ t₁ := ⟨hts, hste.trans hte⟩
  have hrp_pos : 0 < ω₁ ^ (pPrime p - 1) := Real.rpow_pos_of_pos hfe.ω₁_pos _
  have hsum1 : ‖∑ i : Fin l, singleIntegral u p ω₁ i.succ ts te •
      f i.succ ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
      4 * Real.pi ^ 2 * (l : ℝ) ^ 2 * B * ω₁ ^ (pPrime p - 1) := by
    have hs : ‖∑ i : Fin l, singleIntegral u p ω₁ i.succ ts te •
        f i.succ ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
        (l : ℝ) * (2 * Real.pi * B * ω₁ ^ (pPrime p - 1)) :=
      norm_univ_sum_le _ fun i : Fin l ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_mul (abs_singleIntegral_succ_le_two_pi hu p hfe.one_le_ω₁ hste hT i)
          ((hf.norm_f_le i.succ ts _).trans (mul_norm_esTrajectory_le hfe hf.L_pos.le hts_mem))
          (norm_nonneg _) (mul_nonneg Real.two_pi_pos.le hrp_pos.le)).trans_eq (by ring)
    have hl_sq : (l : ℝ) ≤ (l : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero l
    have hmul : (2 * Real.pi) * (l : ℝ) ≤ (4 * Real.pi ^ 2) * (l : ℝ) ^ 2 :=
      mul_le_mul (by nlinarith [Real.pi_gt_three]) hl_sq (Nat.cast_nonneg l) (by positivity)
    exact hs.trans <| (by ring : (l : ℝ) * (2 * Real.pi * B * ω₁ ^ (pPrime p - 1)) =
      ((2 * Real.pi) * (l : ℝ)) * (B * ω₁ ^ (pPrime p - 1))).le.trans <|
      (mul_le_mul_of_nonneg_right hmul (mul_nonneg hB hrp_pos.le)).trans_eq (by ring)
  have hsum2 : ‖∑ ij ∈ upperPairs l, doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te •
      lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
      4 * Real.pi ^ 2 * (l : ℝ) ^ 2 * B * ω₁ ^ (pPrime p - 1) := by
    have hs : ‖∑ ij ∈ upperPairs l, doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te •
        lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤
        ((upperPairs l).card : ℝ) * (4 * Real.pi ^ 2 * B * ω₁ ^ (pPrime p - 1)) :=
      norm_sum_le_card_mul (upperPairs l) _ fun ij _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        have hVij : |doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te| ≤
            2 * Real.pi ^ 2 * ω₁ ^ (pPrime p - 1) := by
          have hrp1 := Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
            (show p ij.2 + p ij.1 ≤ 2 * pPrime p by linarith [le_pPrime p ij.1, le_pPrime p ij.2])
          have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hste) hT 2
          have hrp2 := Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
            (show 2 * pPrime p - 2 ≤ pPrime p - 1 by linarith [pPrime_lt_one hp])
          calc |doubleIntegral u p ω₁ ij.2.succ ij.1.succ ts te|
            _ ≤ (1 / 2 : ℝ) * ω₁ ^ (p ij.2 + p ij.1) * (te - ts) ^ 2 := by
                simpa using abs_doubleIntegral_le hu p hfe.ω₁_pos ij.2.succ ij.1.succ hste
            _ ≤ (1 / 2 : ℝ) * ω₁ ^ (2 * pPrime p) * ditherPeriod ω₁ ^ 2 := by
                have := (Real.rpow_pos_of_pos hfe.ω₁_pos (2 * pPrime p)).le
                exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp1 (by positivity))
                  (sq_nonneg _)).trans (mul_le_mul_of_nonneg_left hsq (by positivity))
            _ = 2 * Real.pi ^ 2 * ω₁ ^ (2 * pPrime p - 2) := by
                rw [half_rpow_mul_ditherPeriod_sq hfe.ω₁_pos, mul_assoc,
                  rpow_mul_ditherPeriod hfe.ω₁_pos,
                  show 2 * pPrime p - 1 - 1 = 2 * pPrime p - 2 by ring]; ring
            _ ≤ 2 * Real.pi ^ 2 * ω₁ ^ (pPrime p - 1) :=
                mul_le_mul_of_nonneg_left hrp2 (by positivity)
        exact (mul_le_mul hVij ((hf.norm_lieBracket_le ij.1.succ ij.2.succ ts _).trans
          (mul_norm_esTrajectory_le hfe (mul_nonneg zero_le_two hf.L_pos.le) hts_mem))
          (norm_nonneg _) (mul_nonneg (by positivity) hrp_pos.le)).trans_eq (by dsimp [B]; ring)
    have hcard : ((upperPairs l).card : ℝ) ≤ (l : ℝ) ^ 2 := by
      linarith [card_upperPairs_le_half_sq l, sq_nonneg (l : ℝ)]
    exact hs.trans <| (mul_le_mul_of_nonneg_right hcard
      (mul_nonneg (by positivity) hrp_pos.le)).trans_eq (by ring)
  rw [termH_def]
  exact (norm_add_le _ _).trans ((add_le_add hsum1 hsum2).trans_eq (by dsimp [B]; ring))

/-- Subinterval norm bound on $I(t_s, t_e)$. -/
theorem norm_termI_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termI f u p ω₁ t₀ x₀ ts te‖ ≤
      2 * Real.pi ^ 2 * (l : ℝ) ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hf.L_pos.le
    (zero_le_one.trans hfe.one_le_Lambda1)) (norm_nonneg x₀)
  have hrp_pos : 0 < ω₁ ^ (2 * pPrime p - 1) := Real.rpow_pos_of_pos hfe.ω₁_pos _
  rw [termI_def]
  have h1 : ‖∫ θ in ts..te, ∑ ij ∈ upperPairs l, gammaCoeff u p ij.1 ij.2 ω₁ •
      lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ)‖ ≤
      (Real.pi * (l : ℝ) ^ 2 * B * ω₁ ^ (2 * pPrime p - 1)) * (te - ts) :=
    norm_integral_le_const_mul_sub hste fun θ hθ ↦ by
      have hs : ‖∑ ij ∈ upperPairs l, gammaCoeff u p ij.1 ij.2 ω₁ •
          lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ)‖ ≤
          ((upperPairs l).card : ℝ) * (2 * Real.pi * B * ω₁ ^ (2 * pPrime p - 1)) :=
        norm_sum_le_card_mul (upperPairs l) _ fun ij _ ↦ by
          rw [norm_smul, Real.norm_eq_abs]
          have hgam : |gammaCoeff u p ij.1 ij.2 ω₁| ≤ Real.pi * ω₁ ^ (2 * pPrime p - 1) :=
            (hu.abs_gammaCoeff_le p ij.1 ij.2 hfe.ω₁_pos).trans <| mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
                (by linarith [le_pPrime p ij.1, le_pPrime p ij.2])) Real.pi_pos.le
          exact (mul_le_mul hgam ((hf.norm_lieBracket_le ij.1.succ ij.2.succ θ _).trans
            (mul_norm_esTrajectory_le hfe (mul_nonneg zero_le_two hf.L_pos.le)
              ⟨hts.trans hθ.1, hθ.2.trans hte⟩)) (norm_nonneg _)
            (mul_nonneg Real.pi_pos.le hrp_pos.le)).trans_eq (by dsimp [B]; ring)
      exact hs.trans <| (mul_le_mul_of_nonneg_right (card_upperPairs_le_half_sq l)
        (mul_nonneg (mul_nonneg Real.two_pi_pos.le hB) hrp_pos.le)).trans_eq (by ring)
  calc _ ≤ (Real.pi * (l : ℝ) ^ 2 * B * ω₁ ^ (2 * pPrime p - 1)) * ditherPeriod ω₁ :=
          h1.trans (mul_le_mul_of_nonneg_left hT (by positivity))
    _ = 2 * Real.pi ^ 2 * (l : ℝ) ^ 2 * B * ω₁ ^ (2 * pPrime p - 2) := by
          rw [mul_assoc _ (ω₁ ^ _), rpow_mul_ditherPeriod hfe.ω₁_pos,
            show 2 * pPrime p - 1 - 1 = 2 * pPrime p - 2 by ring]; ring
    _ ≤ 2 * Real.pi ^ 2 * (l : ℝ) ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) :=
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
            (show 2 * pPrime p - 2 ≤ pPrime p - 1 by linarith [pPrime_lt_one hp]))
            (by positivity)).trans_eq (by dsimp [B]; ring)

private lemma norm_lieBracketField_sub_time_le (hf : AssumptionFiWith f L) (a b : Fin (l + 1))
    {ts θ : ℝ} (h : ts ≤ θ) (y : EuclideanSpace ℝ (Fin n)) :
    ‖lieBracketField (f a) (f b) ts y - lieBracketField (f a) (f b) θ y‖ ≤
      2 * L * ‖y‖ * (θ - ts) := by
  have hpart : ∀ c d : Fin (l + 1),
      ‖lieDeriv (f c) (f d) ts y - lieDeriv (f c) (f d) θ y‖ ≤ L * ‖y‖ * (θ - ts) := fun c d ↦ by
    have hmvt := convex_univ.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
      (f := fun s ↦ lieDeriv (f c) (f d) s y) (C := L * ‖y‖)
      (fun s _ ↦ hf.diff_time_lie1 d c s y) (fun s _ ↦ hf.norm_dlie1_le d c s y)
      (mem_univ θ) (mem_univ ts)
    rwa [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hmvt
  calc ‖lieBracketField (f a) (f b) ts y - lieBracketField (f a) (f b) θ y‖
    _ = ‖(lieDeriv (f a) (f b) ts y - lieDeriv (f a) (f b) θ y) -
          (lieDeriv (f b) (f a) ts y - lieDeriv (f b) (f a) θ y)‖ := by
        simp only [lieBracketField_def]; congr 1; abel
    _ ≤ L * ‖y‖ * (θ - ts) + L * ‖y‖ * (θ - ts) :=
        (norm_sub_le _ _).trans (add_le_add (hpart a b) (hpart b a))
    _ = 2 * L * ‖y‖ * (θ - ts) := by ring

private lemma norm_esTrajectory_sub_le {ts θ : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hθs : ts ≤ θ) (hθ1 : θ ≤ t₁) :
    ‖esTrajectory f u p ω₁ t₀ x₀ θ - esTrajectory f u p ω₁ t₀ x₀ ts‖ ≤
      ((l : ℝ) + 1) * L * Lambda1 * ‖x₀‖ * ω₁ ^ pPrime p * (θ - ts) := by
  rw [esTrajectory_sub_esTrajectory p hu ⟨L, hf⟩ hfe.ω₁_pos t₀ x₀ ts θ]
  refine norm_integral_le_const_mul_sub hθs fun s hs ↦ ?_
  rw [esVectorField_eq_sum_ext]
  refine (norm_univ_sum_le _ (C := L * Lambda1 * ‖x₀‖ * ω₁ ^ pPrime p) fun m ↦ ?_).trans_eq
    (by rw [Nat.cast_add, Nat.cast_one]; ring)
  rw [← scaledInput_def, norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul ((abs_scaledInput_le hu p hfe.ω₁_pos m s).trans
    (Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ (extPower_le_pPrime p m)))
    ((hf.norm_f_le m s _).trans (mul_norm_esTrajectory_le hfe hf.L_pos.le
      ⟨hts.trans hs.1, hs.2.trans hθ1⟩)) (norm_nonneg _)
    (Real.rpow_pos_of_pos hfe.ω₁_pos _).le).trans_eq (by ring)

/-- Subinterval norm bound on $R_{L1}(t_s, t_e)$ accounting for both time variation and state
variation of $[f_i, f_j]$ and all $L > 0$. -/
theorem norm_termRL1_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hpi : AssumptionPi f u p) (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termRL1 f u p ω₁ t₀ x₀ ts te‖ ≤
      Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L (L ^ 2) * Lambda1 * ‖x₀‖ *
        ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
  set M : ℝ := max L (L ^ 2) * Lambda1 * ‖x₀‖
  have hM : 0 ≤ M := mul_nonneg (mul_nonneg (hf.L_pos.le.trans (le_max_left L (L ^ 2)))
    (zero_le_one.trans hfe.one_le_Lambda1)) (norm_nonneg x₀)
  have h1_le_rp : (1 : ℝ) ≤ ω₁ ^ pPrime p := by
    simpa using Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ (pPrime_nonneg p)
  rw [termRL1_def]
  have hs : ‖∑ ij ∈ upperPairs l, gammaCoeff u p ij.1 ij.2 ω₁ •
      ∫ θ in ts..te,
        (lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) -
          lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ))‖ ≤
      ((upperPairs l).card : ℝ) *
        (2 * Real.pi ^ 2 * ((l : ℝ) + 2) * M * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁) :=
    norm_sum_le_card_mul (upperPairs l) _ fun ij _ ↦ by
      rcases lt_or_ge 1 (p ij.1 + p ij.2) with hgt | hle
      · have hzero : gammaCoeff u p ij.1 ij.2 ω₁ • (∫ θ in ts..te,
            (lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) -
              lieBracketField (f ij.1.succ) (f ij.2.succ) θ
                (esTrajectory f u p ω₁ t₀ x₀ θ))) = 0 := by
          rcases hpi ij.1 ij.2 hgt with hint | hbr
          · rw [gammaCoeff_def, hint ω₁ hfe.ω₁_pos, mul_zero, zero_smul]
          · simp_rw [hbr, sub_self, intervalIntegral.integral_zero, smul_zero]
        rw [hzero, norm_zero]
        have := (Real.rpow_pos_of_pos hfe.ω₁_pos (pPrime p - 1)).le
        have := (ditherPeriod_pos hfe.ω₁_pos).le; positivity
      · rw [norm_smul, Real.norm_eq_abs]
        have hgam : |gammaCoeff u p ij.1 ij.2 ω₁| ≤ Real.pi :=
          (hu.abs_gammaCoeff_le p ij.1 ij.2 hfe.ω₁_pos).trans <|
            (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
              (show p ij.1 + p ij.2 - 1 ≤ 0 by linarith)) Real.pi_pos.le).trans_eq
              (by rw [Real.rpow_zero, mul_one])
        have hint : ‖∫ θ in ts..te,
            (lieBracketField (f ij.1.succ) (f ij.2.succ) ts (esTrajectory f u p ω₁ t₀ x₀ ts) -
              lieBracketField (f ij.1.succ) (f ij.2.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ))‖ ≤
            (1 / 2 : ℝ) * (2 * ((l : ℝ) + 2) * M * ω₁ ^ pPrime p) * (te - ts) ^ 2 :=
          norm_integral_le_half_mul_sq hste fun θ hθ ↦ by
            have htvar : ‖lieBracketField (f ij.1.succ) (f ij.2.succ) ts
                (esTrajectory f u p ω₁ t₀ x₀ ts) - lieBracketField (f ij.1.succ) (f ij.2.succ) θ
                  (esTrajectory f u p ω₁ t₀ x₀ ts)‖ ≤ 2 * M * ω₁ ^ pPrime p * (θ - ts) := by
              refine (norm_lieBracketField_sub_time_le hf ij.1.succ ij.2.succ hθ.1 _).trans
                (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hθ.1))
              have h1 : 2 * L * ‖esTrajectory f u p ω₁ t₀ x₀ ts‖ ≤ 2 * M :=
                (mul_norm_esTrajectory_le hfe (mul_nonneg zero_le_two hf.L_pos.le)
                  ⟨hts, hste.trans hte⟩).trans <| by
                  dsimp [M]
                  have hLam : 0 ≤ Lambda1 * ‖x₀‖ :=
                    mul_nonneg (zero_le_one.trans hfe.one_le_Lambda1) (norm_nonneg x₀)
                  linarith [mul_le_mul_of_nonneg_right (le_max_left L (L ^ 2)) hLam]
              exact h1.trans ((mul_one _).symm.le.trans
                (mul_le_mul_of_nonneg_left h1_le_rp (mul_nonneg zero_le_two hM)))
            have hxvar : ‖lieBracketField (f ij.1.succ) (f ij.2.succ) θ
                (esTrajectory f u p ω₁ t₀ x₀ ts) - lieBracketField (f ij.1.succ) (f ij.2.succ) θ
                  (esTrajectory f u p ω₁ t₀ x₀ θ)‖ ≤
                2 * ((l : ℝ) + 1) * M * ω₁ ^ pPrime p * (θ - ts) := by
              have h1 := hf.lip_lieBracket ij.1.succ ij.2.succ θ
                (esTrajectory f u p ω₁ t₀ x₀ ts) (esTrajectory f u p ω₁ t₀ x₀ θ)
              rw [norm_sub_rev (esTrajectory f u p ω₁ t₀ x₀ ts)] at h1
              refine (h1.trans (mul_le_mul_of_nonneg_left
                (norm_esTrajectory_sub_le hu hf hfe hts hθ.1 (hθ.2.trans hte))
                (mul_nonneg zero_le_two hf.L_pos.le))).trans ?_
              have hfac : 0 ≤ 2 * ((l : ℝ) + 1) * Lambda1 * ‖x₀‖ * ω₁ ^ pPrime p * (θ - ts) := by
                have := zero_le_one.trans hfe.one_le_Lambda1
                have := (Real.rpow_pos_of_pos hfe.ω₁_pos (pPrime p)).le
                have := sub_nonneg.mpr hθ.1; positivity
              calc 2 * L * (((l : ℝ) + 1) * L * Lambda1 * ‖x₀‖ * ω₁ ^ pPrime p * (θ - ts))
                _ = L ^ 2 *
                      (2 * ((l : ℝ) + 1) * Lambda1 * ‖x₀‖ * ω₁ ^ pPrime p * (θ - ts)) := by ring
                _ ≤ max L (L ^ 2) *
                      (2 * ((l : ℝ) + 1) * Lambda1 * ‖x₀‖ * ω₁ ^ pPrime p * (θ - ts)) :=
                    mul_le_mul_of_nonneg_right (le_max_right L (L ^ 2)) hfac
                _ = 2 * ((l : ℝ) + 1) * M * ω₁ ^ pPrime p * (θ - ts) := by dsimp [M]; ring
            exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
              ((add_le_add htvar hxvar).trans_eq (by ring))
        have hrp_pos := (Real.rpow_pos_of_pos hfe.ω₁_pos (pPrime p)).le
        have hsq := pow_le_pow_left₀ (sub_nonneg.mpr hste) hT 2
        calc |gammaCoeff u p ij.1 ij.2 ω₁| * ‖_‖
          _ ≤ Real.pi *
                ((1 / 2 : ℝ) * (2 * ((l : ℝ) + 2) * M * ω₁ ^ pPrime p) * ditherPeriod ω₁ ^ 2) :=
              (mul_le_mul hgam hint (norm_nonneg _) Real.pi_pos.le).trans
                (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq (by positivity))
                  Real.pi_pos.le)
          _ = 2 * Real.pi * ((l : ℝ) + 2) * M *
                ((1 / 2 : ℝ) * ω₁ ^ pPrime p * ditherPeriod ω₁ ^ 2) := by ring
          _ = 2 * Real.pi ^ 2 * ((l : ℝ) + 2) * M * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
              rw [half_rpow_mul_ditherPeriod_sq hfe.ω₁_pos]; ring
  have hpoly : (l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) + 2) ≤ ((l : ℝ) + 1) ^ 3 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) l, sq_nonneg (l : ℝ)]
  have hK : 0 ≤ Real.pi ^ 2 * M * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by
    have := (Real.rpow_pos_of_pos hfe.ω₁_pos (pPrime p - 1)).le
    have := (ditherPeriod_pos hfe.ω₁_pos).le; positivity
  refine hs.trans ?_
  rw [card_upperPairs_cast]
  calc ((l : ℝ) * ((l : ℝ) - 1) / 2) *
        (2 * Real.pi ^ 2 * ((l : ℝ) + 2) * M * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁)
    _ = ((l : ℝ) * ((l : ℝ) - 1) * ((l : ℝ) + 2)) *
          (Real.pi ^ 2 * M * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁) := by ring
    _ ≤ ((l : ℝ) + 1) ^ 3 * (Real.pi ^ 2 * M * ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁) :=
        mul_le_mul_of_nonneg_right hpoly hK
    _ = Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L (L ^ 2) * Lambda1 * ‖x₀‖ *
          ω₁ ^ (pPrime p - 1) * ditherPeriod ω₁ := by dsimp [M]; ring

private lemma norm_add4_le {E : Type*} [SeminormedAddCommGroup E] (a b c d : E) :
    ‖a + b + c + d‖ ≤ (‖a‖ + ‖b‖ + ‖c‖) + ‖d‖ := by
  linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]

private lemma norm_rt1_decomp_le {E : Type*} [SeminormedAddCommGroup E] (a b c d e g h : E) :
    ‖a - b + c + d + e + g + h‖ ≤ ‖a‖ + (‖c‖ + ‖d‖ + ‖e‖) + (‖b‖ + ‖g‖ + ‖h‖) := by
  linarith [norm_sub_le a b, norm_add_le (a - b) c, norm_add_le (a - b + c) d,
    norm_add_le (a - b + c + d) e, norm_add_le (a - b + c + d + e) g,
    norm_add_le (a - b + c + d + e + g) h]

/-- Full-horizon norm bound on $R_{T1}(t_0, t_1)$ over the period grid and tail interval. -/
theorem norm_termRT1_le (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hpi : AssumptionPi f u p)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀) :
    ‖termRT1 f u p ω₁ t₀ x₀ t₁‖ ≤
      Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L (L ^ 2) * Lambda1 * ω₁ ^ (pPrime p - 1) * ‖x₀‖ *
        (8 * (t₁ - t₀) + 12 + 6 * Real.pi) := by
  set r := periodCount t₀ t₁ ω₁
  set tr := gridTime t₀ ω₁ r
  set T₁ := ditherPeriod ω₁
  set K : ℝ := max L (L ^ 2) * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1)
  have ht01 : t₀ ≤ t₁ := hfe.t₀_lt_t₁.le
  have hT_pos : 0 < T₁ := ditherPeriod_pos hfe.ω₁_pos
  have hL_max : L ≤ max L (L ^ 2) := le_max_left L (L ^ 2)
  have hLam : 0 ≤ Lambda1 := zero_le_one.trans hfe.one_le_Lambda1
  have hrp_pos : 0 < ω₁ ^ (pPrime p - 1) := Real.rpow_pos_of_pos hfe.ω₁_pos _
  have hK : 0 ≤ K := by
    have := hf.L_pos.le.trans hL_max; dsimp [K]; positivity
  have hLK : L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1) ≤ K := by dsimp [K]; gcongr
  have hl_pos : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
  have hsub_sum : ∀ a b : ℝ, t₀ ≤ a → a ≤ b → b ≤ t₁ → b - a ≤ T₁ →
      ‖termQV1 f u p ω₁ t₀ x₀ a b‖ + ‖termQV2 f u p ω₁ t₀ x₀ a b‖ +
          ‖termQ1 f u p ω₁ t₀ x₀ a b‖ ≤
        (2 / 3 : ℝ) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K * T₁ := by
    intro a b ha hab hb hT
    have b1 : ‖termQV1 f u p ω₁ t₀ x₀ a b‖ ≤ Real.pi * (l : ℝ) * K * T₁ :=
      (norm_termQV1_le hu hf hfe ha hab hb hT).trans <| by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLK (by positivity : 0 ≤ Real.pi * (l : ℝ))) hT_pos.le
    have b2 : ‖termQV2 f u p ω₁ t₀ x₀ a b‖ ≤
        (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) * ((l : ℝ) + 1) * K * T₁ :=
      (norm_termQV2_le hu hf hp hfe ha hab hb hT).trans <| by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLK
            (by positivity : 0 ≤ (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) * ((l : ℝ) + 1))) hT_pos.le
    have b3 : ‖termQ1 f u p ω₁ t₀ x₀ a b‖ ≤ Real.pi * (l : ℝ) * K * T₁ :=
      (norm_termQ1_le hu hf hfe ha hab hb hT).trans <| by
        simpa [mul_assoc] using mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hLK (by positivity : 0 ≤ Real.pi * (l : ℝ))) hT_pos.le
    have hcoeff : 2 * Real.pi * (l : ℝ) +
        (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) * ((l : ℝ) + 1) ≤
        (2 / 3 : ℝ) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 := by
      have h2pil : 2 * Real.pi * (l : ℝ) ≤ (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) :=
        mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three]) hl_pos
      have hl_poly : (l : ℝ) + (l : ℝ) * ((l : ℝ) + 1) ≤ ((l : ℝ) + 1) ^ 3 := by
        nlinarith [sq_nonneg (l : ℝ)]
      exact (by linarith : _ ≤ (2 / 3 : ℝ) * Real.pi ^ 2 *
        ((l : ℝ) + (l : ℝ) * ((l : ℝ) + 1))).trans
        (mul_le_mul_of_nonneg_left hl_poly (by positivity))
    exact (by linarith : _ ≤ (2 * Real.pi * (l : ℝ) +
      (2 / 3 : ℝ) * Real.pi ^ 2 * (l : ℝ) * ((l : ℝ) + 1)) * (K * T₁)).trans
      ((mul_le_mul_of_nonneg_right hcoeff (mul_nonneg hK hT_pos.le)).trans_eq (by ring))
  have hgrid : ‖∑ q ∈ Finset.range r,
      (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termQV2 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
        termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))‖ ≤
      8 * (t₁ - t₀) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K := by
    have hs : ‖∑ q ∈ Finset.range r,
        (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
          termQV2 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
          termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)) +
          termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))‖ ≤
        ((Finset.range r).card : ℝ) * (8 * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K * T₁) :=
      norm_sum_le_card_mul (Finset.range r) _ fun q hq ↦ by
        have hq_lt : q < r := Finset.mem_range.mp hq
        have ha := (gridTime_mem_Icc ht01 hfe.ω₁_pos hq_lt.le).1
        have hb := (gridTime_mem_Icc ht01 hfe.ω₁_pos (Nat.succ_le_of_lt hq_lt)).2
        have hab : gridTime t₀ ω₁ q ≤ gridTime t₀ ω₁ (q + 1) := by
          linarith [gridTime_sub_gridTime t₀ ω₁ q, hT_pos]
        have hT := (gridTime_sub_gridTime t₀ ω₁ q).le
        have hb123 := hsub_sum _ _ ha hab hb hT
        have hb4 : ‖termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1))‖ ≤
            Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K * T₁ := by
          simpa [K, T₁, mul_assoc] using norm_termRL1_le hu hf hpi hfe ha hab hb hT
        have hpos : 0 ≤ Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K * T₁ := by positivity
        linarith [norm_add4_le
          (termQV1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))
          (termQV2 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))
          (termQ1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))
          (termRL1 f u p ω₁ t₀ x₀ (gridTime t₀ ω₁ q) (gridTime t₀ ω₁ (q + 1)))]
    rw [Finset.card_range] at hs
    exact hs.trans <| (by ring : (r : ℝ) * (8 * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K * T₁) =
      ((r : ℝ) * T₁) * (8 * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K)).le.trans <|
      (mul_le_mul_of_nonneg_right (periodCount_mul_ditherPeriod_le ht01 hfe.ω₁_pos)
        (by positivity)).trans_eq (by ring)
  have htr0 : t₀ ≤ tr := (gridTime_mem_Icc ht01 hfe.ω₁_pos le_rfl).1
  have htr1 : tr ≤ t₁ := gridTime_periodCount_le ht01 hfe.ω₁_pos
  have htrT : t₁ - tr ≤ T₁ := (sub_gridTime_periodCount_lt_ditherPeriod hfe.ω₁_pos).le
  have htail_T : ‖termQV1 f u p ω₁ t₀ x₀ tr t₁‖ + ‖termQV2 f u p ω₁ t₀ x₀ tr t₁‖ +
      ‖termQ1 f u p ω₁ t₀ x₀ tr t₁‖ ≤ 6 * Real.pi ^ 3 * ((l : ℝ) + 1) ^ 3 * K := by
    have hb' : ‖termQV1 f u p ω₁ t₀ x₀ tr t₁‖ + ‖termQV2 f u p ω₁ t₀ x₀ tr t₁‖ +
        ‖termQ1 f u p ω₁ t₀ x₀ tr t₁‖ ≤ (4 / 3 : ℝ) * Real.pi ^ 3 * ((l : ℝ) + 1) ^ 3 * K :=
      ((hsub_sum tr t₁ htr0 htr1 le_rfl htrT).trans
        (mul_le_mul_of_nonneg_left hfe.ditherPeriod_le_two_pi (by positivity))).trans_eq (by ring)
    have : 0 ≤ Real.pi ^ 3 * ((l : ℝ) + 1) ^ 3 * K := by positivity
    linarith
  have htail_noT : ‖termI f u p ω₁ t₀ x₀ tr t₁‖ + ‖termQ1T f u p ω₁ t₀ x₀ tr t₁‖ +
      ‖termH f u p ω₁ t₀ x₀ tr t₁‖ ≤ 12 * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K := by
    have bI := norm_termI_le hu hf hp hfe htr0 htr1 le_rfl htrT
    have bQ1T := norm_termQ1T_le hu hf hp hfe htr0 htr1 le_rfl htrT
    have bH := norm_termH_le hu hf hp hfe htr0 htr1 le_rfl htrT
    have hl2 : (l : ℝ) ^ 2 ≤ ((l : ℝ) + 1) ^ 3 := by nlinarith [sq_nonneg (l : ℝ)]
    refine (by linarith : _ ≤
      12 * Real.pi ^ 2 * (l : ℝ) ^ 2 * (L * Lambda1 * ‖x₀‖ * ω₁ ^ (pPrime p - 1))).trans ?_
    gcongr
    exact mul_nonneg (mul_nonneg (mul_nonneg hf.L_pos.le hLam) (norm_nonneg _)) hrp_pos.le
  rw [termRT1_def]
  refine (norm_rt1_decomp_le _ _ _ _ _ _ _).trans ?_
  calc _ ≤ 8 * (t₁ - t₀) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K +
          6 * Real.pi ^ 3 * ((l : ℝ) + 1) ^ 3 * K +
          12 * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * K := by linarith
    _ = Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * max L (L ^ 2) * Lambda1 * ω₁ ^ (pPrime p - 1) * ‖x₀‖ *
          (8 * (t₁ - t₀) + 12 + 6 * Real.pi) := by dsimp [K]; ring

private lemma norm_termR_summand_le_of_exp_le {ts te e : ℝ} (hu : AssumptionUi u)
    (hf : AssumptionFiWith f L) (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁)
    (i : Fin l) (j m : Fin (l + 1)) (hexp : p i + extPower p j + extPower p m - 2 ≤ e) :
    ‖ω₁ ^ (p i + extPower p j + extPower p m) •
        ∫ θ in ts..te, u i (ω₁ * θ) •
          ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
            ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
              lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ
                (esTrajectory f u p ω₁ t₀ x₀ σ)‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ e * ditherPeriod ω₁ := by
  set B : ℝ := L * Lambda1 * ‖x₀‖
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg hf.L_pos.le
    (zero_le_one.trans hfe.one_le_Lambda1)) (norm_nonneg x₀)
  have htri := norm_triple_integral_le hu ω₁ i j m hste fun σ hσ ↦
    (hf.norm_lie2_le i.succ j m σ _).trans
      (mul_norm_esTrajectory_le hfe hf.L_pos.le ⟨hts.trans hσ.1, hσ.2.trans hte⟩)
  have hrpow : ω₁ ^ (p i + extPower p j + extPower p m - 2) ≤ ω₁ ^ e :=
    Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁ hexp
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hfe.ω₁_pos _)]
  calc ω₁ ^ (p i + extPower p j + extPower p m) * _
    _ ≤ ω₁ ^ (p i + extPower p j + extPower p m) * ((1 / 6 : ℝ) * B * ditherPeriod ω₁ ^ 3) :=
        mul_le_mul_of_nonneg_left (htri.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (sub_nonneg.mpr hste) hT 3) (by positivity)))
          (Real.rpow_pos_of_pos hfe.ω₁_pos _).le
    _ = B * ((1 / 6 : ℝ) * ω₁ ^ (p i + extPower p j + extPower p m) *
          ditherPeriod ω₁ ^ 3) := by ring
    _ = B * ((2 / 3 : ℝ) * Real.pi ^ 2 * ω₁ ^ (p i + extPower p j + extPower p m - 2) *
          ditherPeriod ω₁) := by rw [sixth_rpow_mul_ditherPeriod_cube hfe.ω₁_pos]
    _ ≤ B * ((2 / 3 : ℝ) * Real.pi ^ 2 * ω₁ ^ e * ditherPeriod ω₁) := by
        have := (ditherPeriod_pos hfe.ω₁_pos).le; gcongr
    _ = (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ e * ditherPeriod ω₁ := by
        dsimp [B]; ring

private lemma norm_termR_le_of_summand_le {ts te e : ℝ} (hf : AssumptionFiWith f L)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hsummand : ∀ (i : Fin l) (j m : Fin (l + 1)),
      ‖ω₁ ^ (p i + extPower p j + extPower p m) •
          ∫ θ in ts..te, u i (ω₁ * θ) •
            ∫ τ in ts..θ, extInput u j (ω₁ * τ) •
              ∫ σ in ts..τ, extInput u m (ω₁ * σ) •
                lieDeriv (f m) (lieDeriv (f j) (f i.succ)) σ
                  (esTrajectory f u p ω₁ t₀ x₀ σ)‖ ≤
        (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ e * ditherPeriod ω₁) :
    ‖termR f u p ω₁ t₀ x₀ ts te‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * L * Lambda1 * ‖x₀‖ *
        ω₁ ^ e * ditherPeriod ω₁ := by
  set C : ℝ := (2 / 3 : ℝ) * Real.pi ^ 2 * L * Lambda1 * ‖x₀‖ * ω₁ ^ e * ditherPeriod ω₁
  have hC : 0 ≤ C := by
    have := hf.L_pos.le; have := zero_le_one.trans hfe.one_le_Lambda1
    have := (Real.rpow_pos_of_pos hfe.ω₁_pos e).le
    have := (ditherPeriod_pos hfe.ω₁_pos).le; dsimp [C]; positivity
  rw [termR_def]
  have hs := norm_univ_sum_le _ fun i : Fin l ↦ norm_univ_sum_le _ fun j : Fin (l + 1) ↦
    norm_univ_sum_le _ fun m : Fin (l + 1) ↦ hsummand i j m
  have hcount : (l : ℝ) * ((l : ℝ) + 1) * ((l : ℝ) + 1) ≤ ((l : ℝ) + 1) ^ 3 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) l, sq_nonneg ((l : ℝ) + 1)]
  rw [Nat.cast_add, Nat.cast_one, ← mul_assoc, ← mul_assoc] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_right hcount hC).trans_eq (by dsimp [C]; ring))

/-- Subinterval norm bound on the third-order spatial remainder $R(t_s, t_e)$ when all triple
power sums satisfy $p_i + p_j + p_m < 2$. -/
theorem norm_termR_le {ts te : ℝ} (hu : AssumptionUi u) (hf : AssumptionFiWith f L)
    (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1) (hp₃ : ∀ i j m, p i + p j + p m < 2)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termR f u p ω₁ t₀ x₀ ts te‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * L * Lambda1 * ‖x₀‖ *
        ω₁ ^ (pTriplePrime p - 2) * ditherPeriod ω₁ := by
  have hext_le : ∀ (i : Fin l) (k : Fin (l + 1)), extPower p k ≤ p (Fin.cases i id k) :=
    fun i k ↦ Fin.cases (hp i).1.le (fun _ ↦ le_rfl) k
  refine norm_termR_le_of_summand_le hf hfe fun i j m ↦
    norm_termR_summand_le_of_exp_le hu hf hfe hts hste hte hT i j m ?_
  linarith [hext_le i j, hext_le i m,
    le_pTriplePrime_of_lt_two (hp₃ i (Fin.cases i id j) (Fin.cases i id m))]

/-- Subinterval norm bound on $R(t_s, t_e)$ under `ThirdOrderCondition` in terms of
$\omega_1^{-p^\star}$ whenever all triples with $p_i + p_j + p_m \ge 2$ have vanishing
$\mathcal{L}_{f_m}\mathcal{L}_{f_j} f_i$. -/
theorem norm_termR_le_rpow_neg_pStar {ts te : ℝ} (hu : AssumptionUi u)
    (hf : AssumptionFiWith f L) (hp : ∀ i, p i ∈ Ioo (0 : ℝ) 1)
    (h3 : ThirdOrderCondition f p)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) (hT : te - ts ≤ ditherPeriod ω₁) :
    ‖termR f u p ω₁ t₀ x₀ ts te‖ ≤
      (2 / 3 : ℝ) * Real.pi ^ 2 * ((l : ℝ) + 1) ^ 3 * L * Lambda1 * ‖x₀‖ *
        ω₁ ^ (-pStar p) * ditherPeriod ω₁ := by
  rw [thirdOrderCondition_def] at h3
  refine norm_termR_le_of_summand_le hf hfe fun i j m ↦ ?_
  refine Fin.cases ?_ (fun j' ↦ Fin.cases ?_ (fun m' ↦ ?_) m) j
  · refine norm_termR_summand_le_of_exp_le hu hf hfe hts hste hte hT i 0 m ?_
    rw [extPower_zero]
    linarith [le_pPrime p i, extPower_le_pPrime p m, pPrime_lt_one hp, pStar_le_one_sub_pPrime p]
  · refine norm_termR_summand_le_of_exp_le hu hf hfe hts hste hte hT i j'.succ 0 ?_
    rw [extPower_zero]
    linarith [le_pPrime p i, extPower_le_pPrime p j'.succ, pPrime_lt_one hp,
      pStar_le_one_sub_pPrime p]
  · rcases lt_or_ge (p i + p j' + p m') 2 with hlt | hge
    · refine norm_termR_summand_le_of_exp_le hu hf hfe hts hste hte hT i j'.succ m'.succ ?_
      rw [extPower_succ, extPower_succ]
      linarith [le_pTriplePrime_of_lt_two hlt, pStar_le_two_sub_pTriplePrime p]
    · simp only [h3 i j' m' hge, smul_zero, intervalIntegral.integral_zero, norm_zero]
      have := hf.L_pos.le; have := zero_le_one.trans hfe.one_le_Lambda1
      have := (Real.rpow_pos_of_pos hfe.ω₁_pos (-pStar p)).le
      have := (ditherPeriod_pos hfe.ω₁_pos).le; positivity

end RemainderBounds

/-! ### 4. Comparison bounds -/

section ComparisonBounds

variable {n l : ℕ}
  {f : Fin (l + 1) → ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}

private lemma continuous_termJ0 {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {L ω₁ : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hω : 0 < ω₁) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    Continuous (termJ0 f u p ω₁ t₀ x₀) := by
  have hdef : termJ0 f u p ω₁ t₀ x₀ = fun θ ↦
      f 0 θ (esTrajectory f u p ω₁ t₀ x₀ θ) - f 0 θ (lbsTrajectory f u p t₀ x₀ θ) :=
    funext (termJ0_def f u p ω₁ t₀ x₀)
  rw [hdef]
  exact (continuous_comp_of_lip (hf.cont_f 0) (hf.lip_f 0)
    (continuous_esTrajectory p hu ⟨L, hf⟩ hω t₀ x₀)).sub
    (continuous_comp_of_lip (hf.cont_f 0) (hf.lip_f 0)
      (continuous_lbsTrajectory hu ⟨L, hf⟩ hpi t₀ x₀))

private lemma continuous_termJij {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {L ω₁ : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hω : 0 < ω₁) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (i j : Fin l) :
    Continuous (termJij f u p ω₁ t₀ x₀ i j) := by
  have hdef : termJij f u p ω₁ t₀ x₀ i j = fun θ ↦
      gammaCoeff u p i j ω₁ •
          lieBracketField (f i.succ) (f j.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ) -
        lbsBracketTerm f u p i j θ (lbsTrajectory f u p t₀ x₀ θ) :=
    funext (termJij_def f u p ω₁ t₀ x₀ i j)
  rw [hdef]
  have hbr_cont : ∀ x, Continuous (fun t ↦ lieBracketField (f i.succ) (f j.succ) t x) := fun x ↦ by
    simp_rw [lieBracketField_def]
    exact (hf.cont_lie1 j.succ i.succ x).sub (hf.cont_lie1 i.succ j.succ x)
  have h1 : Continuous (fun θ ↦ gammaCoeff u p i j ω₁ •
      lieBracketField (f i.succ) (f j.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ)) :=
    (continuous_comp_of_lip hbr_cont (hf.lip_lieBracket i.succ j.succ)
      (continuous_esTrajectory p hu ⟨L, hf⟩ hω t₀ x₀)).const_smul (gammaCoeff u p i j ω₁)
  have h2 : Continuous (fun θ ↦ lbsBracketTerm f u p i j θ (lbsTrajectory f u p t₀ x₀ θ)) := by
    rcases lt_trichotomy (p i + p j) 1 with hlt | heq | hgt
    · simp_rw [(lbsBracketTerm_of_lt_one hlt _ _).2]; exact continuous_const
    · simp_rw [(lbsBracketTerm_of_eq_one heq _ _).2]
      exact (continuous_comp_of_lip hbr_cont (hf.lip_lieBracket i.succ j.succ)
        (continuous_lbsTrajectory hu ⟨L, hf⟩ hpi t₀ x₀)).const_smul
        (unitPeriodIteratedIntegral u i j)
    · simp_rw [(hpi.lbsBracketTerm_of_gt_one hgt _ _).2.2]; exact continuous_const
  exact h1.sub h2

/-- Pointwise Lipschitz bound on the drift difference $J_0(\theta)$. -/
theorem norm_termJ0_le {L : ℝ} (hf : AssumptionFiWith f L)
    (u : Fin l → ℝ → ℝ) (p : Fin l → ℝ) (ω₁ t₀ : ℝ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    ‖termJ0 f u p ω₁ t₀ x₀ θ‖ ≤
      L * ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ := by
  rw [termJ0_def]
  exact hf.lip_f 0 θ _ _

/-- Interval-integral bound on $\|J_0(\theta)\|$ for $t_s \le t_e$. -/
theorem integral_norm_termJ0_le {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {L ω₁ ts te : ℝ}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hω : 0 < ω₁) (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hste : ts ≤ te) :
    (∫ θ in ts..te, ‖termJ0 f u p ω₁ t₀ x₀ θ‖) ≤
      L * ∫ θ in ts..te, ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ := by
  have hdiff_cont : Continuous (fun θ ↦
      ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖) :=
    ((continuous_esTrajectory p hu ⟨L, hf⟩ hω t₀ x₀).sub
      (continuous_lbsTrajectory hu ⟨L, hf⟩ hpi t₀ x₀)).norm
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hste
    ((continuous_termJ0 hu hf hpi hω t₀ x₀).norm.intervalIntegrable ts te)
    ((hdiff_cont.const_mul L).intervalIntegrable ts te)
    fun θ _ ↦ norm_termJ0_le hf u p ω₁ t₀ x₀ θ

/-- Pointwise Lipschitz bound on $J_{ij}(\theta)$ when $p_i + p_j \ge 1$. -/
theorem norm_termJij_le_of_ge_one {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {L ω₁ : ℝ} {i j : Fin l}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hω : 0 < ω₁) (hpij : 1 ≤ p i + p j)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (θ : ℝ) :
    ‖termJij f u p ω₁ t₀ x₀ i j θ‖ ≤
      2 * Real.pi * L * ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ := by
  rw [termJij_def]
  rcases eq_or_lt_of_le hpij with heq | hgt
  · have hp_eq : p i + p j = 1 := heq.symm
    rw [gammaCoeff_eq_rpow_mul_unitPeriod p i j hω, hp_eq, sub_self, Real.rpow_zero, one_mul,
      (lbsBracketTerm_of_eq_one hp_eq θ _).2, ← smul_sub, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul (hu.abs_unitPeriodIteratedIntegral_le i j)
      (hf.lip_lieBracket i.succ j.succ θ _ _) (norm_nonneg _) Real.pi_pos.le).trans_eq (by ring)
  · rw [(hpi.lbsBracketTerm_of_gt_one hgt θ _).1 ω₁ hω,
      (hpi.lbsBracketTerm_of_gt_one hgt θ _).2.2, sub_zero, norm_zero]
    exact mul_nonneg (mul_nonneg Real.two_pi_pos.le hf.L_pos.le) (norm_nonneg _)

/-- Interval-integral bound on $\|J_{ij}(\theta)\|$ when $p_i + p_j \ge 1$ and $t_s \le t_e$. -/
theorem integral_norm_termJij_le_of_ge_one {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    {L ω₁ ts te : ℝ} {i j : Fin l}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hω : 0 < ω₁) (hpij : 1 ≤ p i + p j)
    (t₀ : ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (hste : ts ≤ te) :
    (∫ θ in ts..te, ‖termJij f u p ω₁ t₀ x₀ i j θ‖) ≤
      2 * Real.pi * L *
        ∫ θ in ts..te, ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ := by
  have hdiff_cont : Continuous (fun θ ↦
      ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖) :=
    ((continuous_esTrajectory p hu ⟨L, hf⟩ hω t₀ x₀).sub
      (continuous_lbsTrajectory hu ⟨L, hf⟩ hpi t₀ x₀)).norm
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hste
    ((continuous_termJij hu hf hpi hω t₀ x₀ i j).norm.intervalIntegrable ts te)
    ((hdiff_cont.const_mul (2 * Real.pi * L)).intervalIntegrable ts te)
    fun θ _ ↦ norm_termJij_le_of_ge_one hu hf hpi hω hpij t₀ x₀ θ

/-- Pointwise bound on $J_{ij}(\theta)$ for arbitrary $p_i, p_j$, including the
$O(\omega_1^{p'' - 1})$ residual when $p_i + p_j < 1$. -/
theorem norm_termJij_le {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ} {L t₀ t₁ ω₁ Lambda1 θ : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (i j : Fin l) (hθ : θ ∈ Icc t₀ t₁) :
    ‖termJij f u p ω₁ t₀ x₀ i j θ‖ ≤
      2 * Real.pi * L * ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ +
        2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pDoublePrime p - 1) := by
  rcases le_or_gt 1 (p i + p j) with hp_ge | hp_lt
  · have h1 := norm_termJij_le_of_ge_one hu hf hpi hfe.ω₁_pos hp_ge t₀ x₀ θ
    have hrem : 0 ≤ 2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pDoublePrime p - 1) := by
      have := hf.L_pos.le; have := zero_le_one.trans hfe.one_le_Lambda1
      have := (Real.rpow_pos_of_pos hfe.ω₁_pos (pDoublePrime p - 1)).le; positivity
    linarith
  · rw [termJij_def, (lbsBracketTerm_of_lt_one hp_lt θ _).2, sub_zero, norm_smul, Real.norm_eq_abs]
    have hgam : |gammaCoeff u p i j ω₁| ≤ Real.pi * ω₁ ^ (pDoublePrime p - 1) :=
      (hu.abs_gammaCoeff_le p i j hfe.ω₁_pos).trans <| mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hfe.one_le_ω₁
          (by linarith [le_pDoublePrime_of_lt_one hp_lt])) Real.pi_pos.le
    have hterm2 : |gammaCoeff u p i j ω₁| *
        ‖lieBracketField (f i.succ) (f j.succ) θ (esTrajectory f u p ω₁ t₀ x₀ θ)‖ ≤
        2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pDoublePrime p - 1) :=
      (mul_le_mul hgam ((hf.norm_lieBracket_le i.succ j.succ θ _).trans
        (mul_norm_esTrajectory_le hfe (mul_nonneg zero_le_two hf.L_pos.le) hθ)) (norm_nonneg _)
        (mul_nonneg Real.pi_pos.le (Real.rpow_pos_of_pos hfe.ω₁_pos _).le)).trans_eq (by ring)
    have hnonneg :
        0 ≤ 2 * Real.pi * L * ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ :=
      mul_nonneg (mul_nonneg Real.two_pi_pos.le hf.L_pos.le) (norm_nonneg _)
    linarith

/-- Interval-integral bound on $\|J_{ij}(\theta)\|$ over $[t_s, t_e] \subseteq [t_0, t_1]$ for
arbitrary $p_i, p_j$. -/
theorem integral_norm_termJij_le {u : Fin l → ℝ → ℝ} {p : Fin l → ℝ}
    {L t₀ t₁ ω₁ Lambda1 ts te : ℝ} {x₀ : EuclideanSpace ℝ (Fin n)}
    (hu : AssumptionUi u) (hf : AssumptionFiWith f L) (hpi : AssumptionPi f u p)
    (hfe : AssumptionFunctionalExpansion f u p t₀ t₁ ω₁ Lambda1 x₀)
    (i j : Fin l) (hts : t₀ ≤ ts) (hste : ts ≤ te) (hte : te ≤ t₁) :
    (∫ θ in ts..te, ‖termJij f u p ω₁ t₀ x₀ i j θ‖) ≤
      2 * Real.pi * L *
          (∫ θ in ts..te, ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖) +
        2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pDoublePrime p - 1) * (te - ts) := by
  set C : ℝ := 2 * Real.pi * L * Lambda1 * ‖x₀‖ * ω₁ ^ (pDoublePrime p - 1)
  have hdiff_cont : Continuous (fun θ ↦
      ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖) :=
    ((continuous_esTrajectory p hu ⟨L, hf⟩ hfe.ω₁_pos t₀ x₀).sub
      (continuous_lbsTrajectory hu ⟨L, hf⟩ hpi t₀ x₀)).norm
  have h1_int : IntervalIntegrable
      (fun θ ↦ 2 * Real.pi * L *
        ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖) volume ts te :=
    (hdiff_cont.const_mul (2 * Real.pi * L)).intervalIntegrable ts te
  have hmono : (∫ θ in ts..te, ‖termJij f u p ω₁ t₀ x₀ i j θ‖) ≤
      ∫ θ in ts..te,
        (2 * Real.pi * L *
            ‖esTrajectory f u p ω₁ t₀ x₀ θ - lbsTrajectory f u p t₀ x₀ θ‖ + C) :=
    intervalIntegral.integral_mono_on hste
      ((continuous_termJij hu hf hpi hfe.ω₁_pos t₀ x₀ i j).norm.intervalIntegrable ts te)
      (h1_int.add intervalIntegrable_const)
      fun θ hθ ↦ norm_termJij_le hu hf hpi hfe i j ⟨hts.trans hθ.1, hθ.2.trans hte⟩
  rw [intervalIntegral.integral_add h1_int intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul] at hmono
  linarith

end ComparisonBounds

end

end Papers.arxiv_2409_03871

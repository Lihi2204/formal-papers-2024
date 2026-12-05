module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rongbiao Wang, JungHo Lee, Lek-Heng Lim,
   "Summing divergent matrix series", arXiv:2405.19713v2, https://arxiv.org/abs/2405.19713v2,
   journal DOI: https://doi.org/10.1007/s00211-025-01493-4. Original preprint copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_19713.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Section 4.3 (Part II): Hardy's Lemmas and Weak/Strong Borel Equivalence

Formalization of Lemmas 4.16, 4.17, and Theorem 4.15 of Section 4.3 of Rongbiao Wang,
JungHo Lee, and Lek-Heng Lim, *Summing divergent matrix series* (`arXiv:2405.19713v2`,
Numerische Mathematik, 2025), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2405_19713.tendsto_zero_of_tendsto_add_deriv`: Hardy's lemma for complex
  functions (`f + f' → 0 ⇒ f → 0`, Lemma 4.16).
* `Papers.arxiv_2405_19713.weakBorel_summable_iff_strongBorel_summable` and
  `Papers.arxiv_2405_19713.weakBorel_summable_iff_strongBorel_summable_matrix`: equivalence
  of everywhere-convergence of the weak and strong Borel transforms (Lemma 4.17).
* `Papers.arxiv_2405_19713.strongBorelSummable_of_weakBorelSummable` and
  `Papers.arxiv_2405_19713.weakBorelSummable_iff_of_strongBorelSummable`: inclusion and
  equivalence criterion between weak and strong Borel summation (Theorem 4.15).

## Source correspondence

Corresponds to Section 4.3 (Theorem 4.15 and Lemmas 4.16–4.17, lines 936–978) of
`arXiv.tex`.
-/

public section

namespace Papers.arxiv_2405_19713

open Filter Topology Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator

attribute [local instance] Matrix.l2OpNormedAlgebraReal

private theorem exists_pos_norm_le_of_tendsto' {E : Type*} [NormedAddCommGroup E]
    {B : ℕ → E} {L : E} (hB : Tendsto B atTop (𝓝 L)) : ∃ β > 0, ∀ k, ‖B k‖ ≤ β := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB 1 one_pos
  refine ⟨1 + ‖L‖ + ∑ k ∈ Finset.range N, ‖B k‖, by positivity, fun k ↦ ?_⟩
  by_cases hk : N ≤ k
  · have hdist : ‖B k - L‖ < 1 := by simpa [dist_eq_norm] using hN k hk
    calc ‖B k‖ = ‖(B k - L) + L‖ := by simp
      _ ≤ ‖B k - L‖ + ‖L‖ := norm_add_le _ _
      _ ≤ 1 + ‖L‖ := by linarith
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ :=
        le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  · have hklt : k ∈ Finset.range N := Finset.mem_range.mpr (lt_of_not_ge hk)
    calc ‖B k‖ ≤ ∑ j ∈ Finset.range N, ‖B j‖ :=
        Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hklt
      _ ≤ 1 + ‖L‖ + ∑ j ∈ Finset.range N, ‖B j‖ := le_add_of_nonneg_left (by positivity)

private theorem norm_coeff_smul_eq' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (r : ℝ) (v : E) : ‖((r : ℝ) : ℂ) • v‖ = |r| * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-! ### Lemma 4.16: Hardy's lemma (`f + f' → 0 ⇒ f → 0`) -/

private theorem tendsto_zero_of_tendsto_add_deriv_real {g : ℝ → ℝ}
    (hg : Differentiable ℝ g) (hlim : Tendsto (fun x ↦ g x + deriv g x) atTop (𝓝 0)) :
    Tendsto g atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨x₀, hx₀⟩ := hlim (ε / 2) (half_pos hε)
  have hdec_lim : Tendsto (fun x : ℝ ↦ Real.exp x₀ * |g x₀| * Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).const_mul (Real.exp x₀ * |g x₀|)
  obtain ⟨x₁, hx₁⟩ := Metric.tendsto_atTop.mp hdec_lim (ε / 2) (half_pos hε)
  refine ⟨max (x₀ + 1) x₁, fun x hx ↦ ?_⟩
  have hx0 : x₀ < x := by linarith [le_max_left (x₀ + 1) x₁]
  have hx1 : x₁ ≤ x := le_trans (le_max_right (x₀ + 1) x₁) hx
  let u : ℝ → ℝ := fun t ↦ Real.exp t * g t
  let u' : ℝ → ℝ := fun t ↦ Real.exp t * (g t + deriv g t)
  have hu_cont : ContinuousOn u (Set.Icc x₀ x) :=
    (Real.continuous_exp.mul hg.continuous).continuousOn
  have hv_cont : ContinuousOn Real.exp (Set.Icc x₀ x) := Real.continuous_exp.continuousOn
  have hu_deriv : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt u (u' t) t := fun t _ ↦ by
    have hmul := (Real.hasDerivAt_exp t).mul (hg t).hasDerivAt
    refine hmul.congr_deriv ?_
    dsimp only [u']
    ring
  have hv_deriv : ∀ t ∈ Set.Ioo x₀ x, HasDerivAt Real.exp (Real.exp t) t := fun t _ ↦
    Real.hasDerivAt_exp t
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope u u' hx0 hu_cont hu_deriv
    Real.exp Real.exp hv_cont hv_deriv
  have hcmvt' : (Real.exp x - Real.exp x₀) * (g c + deriv g c) =
      Real.exp x * g x - Real.exp x₀ * g x₀ := by
    dsimp only [u, u'] at hcmvt
    have hmul : (Real.exp x - Real.exp x₀) * (Real.exp c * (g c + deriv g c)) =
        ((Real.exp x - Real.exp x₀) * (g c + deriv g c)) * Real.exp c := by ring
    rw [hmul] at hcmvt
    exact mul_right_cancel₀ (Real.exp_pos c).ne' hcmvt
  have heq_gx : Real.exp x * g x =
      Real.exp x₀ * g x₀ + (Real.exp x - Real.exp x₀) * (g c + deriv g c) := by linarith
  have hgc : |g c + deriv g c| < ε / 2 := by
    have hd := hx₀ c hc.1.le
    simpa [Real.dist_eq] using hd
  have hexp_diff_pos : 0 < Real.exp x - Real.exp x₀ :=
    sub_pos.mpr (Real.exp_lt_exp.mpr hx0)
  have hexp_diff_le : Real.exp x - Real.exp x₀ ≤ Real.exp x := by
    linarith [Real.exp_pos x₀]
  have hprod_le : Real.exp x * |g x| ≤ Real.exp x₀ * |g x₀| + Real.exp x * (ε / 2) := by
    calc Real.exp x * |g x| = |Real.exp x * g x| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos x)]
      _ = |Real.exp x₀ * g x₀ + (Real.exp x - Real.exp x₀) * (g c + deriv g c)| := by
          rw [heq_gx]
      _ ≤ |Real.exp x₀ * g x₀| + |(Real.exp x - Real.exp x₀) * (g c + deriv g c)| :=
          abs_add_le _ _
      _ = Real.exp x₀ * |g x₀| + (Real.exp x - Real.exp x₀) * |g c + deriv g c| := by
          rw [abs_mul, abs_of_pos (Real.exp_pos x₀), abs_mul, abs_of_pos hexp_diff_pos]
      _ ≤ Real.exp x₀ * |g x₀| + Real.exp x * (ε / 2) := by gcongr
  have hgx_le : |g x| ≤ Real.exp x₀ * |g x₀| * Real.exp (-x) + ε / 2 := by
    have hdiv := div_le_div_of_nonneg_right hprod_le (Real.exp_pos x).le
    have hne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
    calc |g x| = (Real.exp x * |g x|) / Real.exp x := by field_simp [hne]
      _ ≤ (Real.exp x₀ * |g x₀| + Real.exp x * (ε / 2)) / Real.exp x := hdiv
      _ = Real.exp x₀ * |g x₀| * Real.exp (-x) + ε / 2 := by
          rw [Real.exp_neg]
          field_simp [hne]
  have hdec_lt : Real.exp x₀ * |g x₀| * Real.exp (-x) < ε / 2 := by
    have hnn : 0 ≤ Real.exp x₀ * |g x₀| * Real.exp (-x) := by positivity
    have hd := hx₁ x hx1
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  rw [Real.dist_eq, sub_zero]
  linarith

/-- **Lemma 4.16 (Hardy)**: if `f : ℝ → ℂ` is differentiable and `lim_{x → ∞} (f x + f' x) = 0`,
then `lim_{x → ∞} f x = 0`. -/
theorem tendsto_zero_of_tendsto_add_deriv {f : ℝ → ℂ}
    (hf : Differentiable ℝ f) (hlim : Tendsto (fun x ↦ f x + deriv f x) atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  let g₁ : ℝ → ℝ := fun x ↦ (f x).re
  let g₂ : ℝ → ℝ := fun x ↦ (f x).im
  have hg₁_deriv : ∀ x : ℝ, HasDerivAt g₁ (deriv f x).re x := fun x ↦
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt
  have hg₂_deriv : ∀ x : ℝ, HasDerivAt g₂ (deriv f x).im x := fun x ↦
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hf x).hasDerivAt
  have hg₁_diff : Differentiable ℝ g₁ := fun x ↦ (hg₁_deriv x).differentiableAt
  have hg₂_diff : Differentiable ℝ g₂ := fun x ↦ (hg₂_deriv x).differentiableAt
  have hg₁_lim : Tendsto g₁ atTop (𝓝 0) := by
    refine tendsto_zero_of_tendsto_add_deriv_real hg₁_diff ?_
    have hre : Tendsto (fun x ↦ (f x + deriv f x).re) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.reCLM.continuous.tendsto 0).comp hlim
    refine hre.congr fun x ↦ ?_
    rw [Complex.add_re, (hg₁_deriv x).deriv]
  have hg₂_lim : Tendsto g₂ atTop (𝓝 0) := by
    refine tendsto_zero_of_tendsto_add_deriv_real hg₂_diff ?_
    have him : Tendsto (fun x ↦ (f x + deriv f x).im) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.imCLM.continuous.tendsto 0).comp hlim
    refine him.congr fun x ↦ ?_
    rw [Complex.add_im, (hg₂_deriv x).deriv]
  have hf_eq : f = fun x ↦ (g₁ x : ℂ) + (g₂ x : ℂ) * Complex.I :=
    funext fun x ↦ Complex.ext (by simp [g₁]) (by simp [g₂])
  rw [hf_eq]
  have hc1 : Tendsto (fun x ↦ (g₁ x : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hg₁_lim
  have hc2 : Tendsto (fun x ↦ (g₂ x : ℂ) * Complex.I) atTop (𝓝 0) := by
    simpa [Function.comp_def] using
      ((Complex.continuous_ofReal.tendsto 0).comp hg₂_lim).mul_const Complex.I
  simpa using hc1.add hc2

/-! ### Lemma 4.17: Equivalence of weak and strong Borel transform convergence -/

private theorem borel_conv_iff_bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℕ → E) :
    (∀ x : ℝ, 0 < x → ∃ L : E,
      Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k) atTop (𝓝 L)) ↔
      (∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧
        ∀ k : ℕ, ‖c k‖ * (R ^ k / (k.factorial : ℝ)) ≤ M) := by
  constructor
  · intro h R hR
    obtain ⟨L, hL⟩ := h R hR
    have hterm_succ : Tendsto (fun k : ℕ ↦
        ((R ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) atTop (𝓝 0) := by
      have hsub := (hL.comp (tendsto_add_atTop_nat 1)).sub hL
      rw [sub_self] at hsub
      refine hsub.congr fun k ↦ ?_
      dsimp only [Function.comp_def]
      rw [Finset.sum_range_succ, add_sub_cancel_left]
    have hterm : Tendsto (fun k : ℕ ↦
        ((R ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k) atTop (𝓝 0) :=
      (tendsto_add_atTop_iff_nat 1).mp hterm_succ
    obtain ⟨β, hβ_pos, hβ⟩ := exists_pos_norm_le_of_tendsto' hterm
    refine ⟨β, hβ_pos.le, fun k ↦ ?_⟩
    have hk := hβ k
    rwa [norm_coeff_smul_eq', abs_of_nonneg (by positivity), mul_comm] at hk
  · intro hbd x hx
    obtain ⟨M, _, hM⟩ := hbd (2 * x) (by linarith)
    have hsumm_norm : Summable (fun k : ℕ ↦
        ‖((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (summable_geometric_two.mul_left M)
      rw [norm_coeff_smul_eq', abs_of_nonneg (by positivity), mul_comm]
      have hpow : x ^ k / (k.factorial : ℝ) =
          ((2 * x) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
        calc x ^ k / (k.factorial : ℝ)
            = (x ^ k / (k.factorial : ℝ)) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ k := by norm_num
          _ = ((2 * x) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
              rw [mul_pow, mul_pow]; ring
      rw [hpow, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hM k) (by positivity)
    have hsumm : Summable (fun k : ℕ ↦
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k) := hsumm_norm.of_norm
    refine ⟨∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k, ?_⟩
    exact hsumm.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

/-- **Lemma 4.17 (Hardy, scalar form)**: `WB(a)(x)` converges conventionally for all `x > 0` if and
only if `SB(a)(x)` converges conventionally for all `x > 0`. -/
theorem weakBorel_summable_iff_strongBorel_summable (a : ℕ → ℂ) :
    (∀ x : ℝ, 0 < x → ∃ L, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      (∑ j ∈ Finset.range (k + 1), a j) * ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) atTop (𝓝 L)) ↔
    (∀ x : ℝ, 0 < x → ∃ L, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      a k * ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) atTop (𝓝 L)) := by
  let s : ℕ → ℂ := fun k ↦ ∑ j ∈ Finset.range (k + 1), a j
  have hrew_s : ∀ x : ℝ, (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      s k * ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • s k := fun x ↦ by
    ext n; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_eq_mul, mul_comm]
  have hrew_a : ∀ x : ℝ, (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
      a k * ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) =
      fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • a k := fun x ↦ by
    ext n; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [smul_eq_mul, mul_comm]
  change (∀ x : ℝ, 0 < x → ∃ L, Tendsto (fun n ↦ ∑ k ∈ Finset.range (n + 1),
      s k * ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) atTop (𝓝 L)) ↔ _
  simp_rw [hrew_s, hrew_a, borel_conv_iff_bounded]
  constructor
  · intro hs R hR
    obtain ⟨M, hM_nn, hM⟩ := hs R hR
    refine ⟨M + M * R + ‖a 0‖, by positivity, fun k ↦ ?_⟩
    cases k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
      linarith [hM_nn, mul_nonneg hM_nn hR.le]
    | succ k =>
      have ha_eq : a (k + 1) = s (k + 1) - s k := by
        dsimp only [s]; rw [Finset.sum_range_succ, add_sub_cancel_left]
      have hfac_cast : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hterm2 : ‖s k‖ * (R ^ (k + 1) / ((k + 1).factorial : ℝ)) ≤ M * R := by
        have hstep : R ^ (k + 1) / ((k + 1).factorial : ℝ) =
            (R ^ k / (k.factorial : ℝ)) * (R / (k + 1 : ℝ)) := by
          rw [pow_succ, hfac_cast, div_eq_mul_inv, mul_inv]; ring
        have hdiv_le : R / (k + 1 : ℝ) ≤ R := by
          exact div_le_self hR.le (by exact_mod_cast Nat.succ_pos k)
        calc ‖s k‖ * (R ^ (k + 1) / ((k + 1).factorial : ℝ))
            = (‖s k‖ * (R ^ k / (k.factorial : ℝ))) * (R / (k + 1 : ℝ)) := by rw [hstep]; ring
          _ ≤ M * R := mul_le_mul (hM k) hdiv_le (by positivity) hM_nn
      calc ‖a (k + 1)‖ * (R ^ (k + 1) / ((k + 1).factorial : ℝ))
          ≤ (‖s (k + 1)‖ + ‖s k‖) * (R ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            rw [ha_eq]
            exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (by positivity)
        _ = ‖s (k + 1)‖ * (R ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              ‖s k‖ * (R ^ (k + 1) / ((k + 1).factorial : ℝ)) := add_mul _ _ _
        _ ≤ M + M * R := add_le_add (hM (k + 1)) hterm2
        _ ≤ M + M * R + ‖a 0‖ := le_add_of_nonneg_right (norm_nonneg _)
  · intro ha R hR
    obtain ⟨M, hM_nn, hM⟩ := ha (2 * R) (by linarith)
    refine ⟨2 * M * Real.exp R, by positivity, fun k ↦ ?_⟩
    have hterm_le : ∀ j ≤ k, ‖a j‖ * (R ^ k / (k.factorial : ℝ)) ≤
        M * Real.exp R * (1 / 2 : ℝ) ^ j := fun j hjk ↦ by
      have hchoose_ge : (1 : ℝ) ≤ (k.choose j : ℝ) := by
        exact_mod_cast Nat.choose_pos hjk
      have hfac_eq : (k.factorial : ℝ) =
          (k.choose j : ℝ) * (j.factorial : ℝ) * ((k - j).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjk).symm
      have hpow_eq : R ^ k = ((2 * R) ^ j * (1 / 2 : ℝ) ^ j) * R ^ (k - j) := by
        have h2 : (2 * R) ^ j * (1 / 2 : ℝ) ^ j = R ^ j := by
          calc (2 * R) ^ j * (1 / 2 : ℝ) ^ j = (2 * R * (1 / 2 : ℝ)) ^ j := (mul_pow _ _ _).symm
            _ = R ^ j := by congr 1; ring
        rw [h2, ← pow_add, Nat.add_sub_cancel' hjk]
      have hsplit : R ^ k / (k.factorial : ℝ) ≤
          ((2 * R) ^ j / (j.factorial : ℝ)) * (R ^ (k - j) / ((k - j).factorial : ℝ)) *
            (1 / 2 : ℝ) ^ j := by
        have h1 : R ^ k / (k.factorial : ℝ) =
            ((2 * R) ^ j / (j.factorial : ℝ)) * (R ^ (k - j) / ((k - j).factorial : ℝ)) *
              (1 / 2 : ℝ) ^ j * (k.choose j : ℝ)⁻¹ := by
          rw [hpow_eq, hfac_eq]
          ring
        rw [h1]
        exact mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hchoose_ge)
      have hexp_le : R ^ (k - j) / ((k - j).factorial : ℝ) ≤ Real.exp R :=
        Real.pow_div_factorial_le_exp R hR.le (k - j)
      calc ‖a j‖ * (R ^ k / (k.factorial : ℝ))
          ≤ ‖a j‖ * (((2 * R) ^ j / (j.factorial : ℝ)) *
              (R ^ (k - j) / ((k - j).factorial : ℝ)) * (1 / 2 : ℝ) ^ j) :=
            mul_le_mul_of_nonneg_left hsplit (norm_nonneg _)
        _ = (‖a j‖ * ((2 * R) ^ j / (j.factorial : ℝ))) *
              (R ^ (k - j) / ((k - j).factorial : ℝ)) * (1 / 2 : ℝ) ^ j := by ring
        _ ≤ M * Real.exp R * (1 / 2 : ℝ) ^ j := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (hM j) hexp_le (by positivity) hM_nn
    calc ‖s k‖ * (R ^ k / (k.factorial : ℝ))
        ≤ (∑ j ∈ Finset.range (k + 1), ‖a j‖) * (R ^ k / (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (by positivity)
      _ = ∑ j ∈ Finset.range (k + 1), ‖a j‖ * (R ^ k / (k.factorial : ℝ)) :=
          Finset.sum_mul _ _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), M * Real.exp R * (1 / 2 : ℝ) ^ j :=
          Finset.sum_le_sum fun j hj ↦ hterm_le j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = (M * Real.exp R) * ∑ j ∈ Finset.range (k + 1), (1 / 2 : ℝ) ^ j :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (M * Real.exp R) * 2 :=
          mul_le_mul_of_nonneg_left (sum_geometric_two_le (k + 1)) (by positivity)
      _ = 2 * M * Real.exp R := by ring

private theorem tendsto_matrix_iff {ι : Type*} {l : Filter ι} {d : ℕ}
    {F : ι → Matrix (Fin d) (Fin d) ℂ} {L : Matrix (Fin d) (Fin d) ℂ} :
    Tendsto F l (𝓝 L) ↔ ∀ i j : Fin d, Tendsto (fun n ↦ F n i j) l (𝓝 (L i j)) := by
  constructor
  · intro h i j
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [Metric.tendsto_nhds.mp h ε hε] with n hn
    rw [dist_eq_norm] at hn ⊢
    exact (Matrix.norm_apply_le_l2_opNorm (F n - L) i j).trans_lt hn
  · intro h
    have hsum : ∀ M : Matrix (Fin d) (Fin d) ℂ,
        M = ∑ i : Fin d, ∑ j : Fin d, M i j • Matrix.single i j (1 : ℂ) := fun M ↦ by
      conv_lhs => rw [Matrix.matrix_eq_sum_single M]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    have hF : F = fun n ↦ ∑ i : Fin d, ∑ j : Fin d, F n i j • Matrix.single i j (1 : ℂ) :=
      funext fun n ↦ hsum (F n)
    rw [hF, hsum L]
    exact tendsto_finsetSum Finset.univ fun i _ ↦
      tendsto_finsetSum Finset.univ fun j _ ↦ (h i j).smul_const _

/-- **Lemma 4.17 (Hardy, matrix form)**: for any matrix series `A`, `WB(A)(x)` converges
conventionally for all `x > 0` if and only if `SB(A)(x)` converges conventionally for all
`x > 0`. -/
theorem weakBorel_summable_iff_strongBorel_summable_matrix {d : ℕ}
    (A : ℕ → Matrix (Fin d) (Fin d) ℂ) :
    (∀ x : ℝ, 0 < x →
      ∃ L, ConvSummable (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k) L) ↔
    (∀ x : ℝ, 0 < x →
      ∃ L, ConvSummable (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k) L) := by
  have hconv_entry : ∀ (C : ℕ → Matrix (Fin d) (Fin d) ℂ),
      (∀ x : ℝ, 0 < x → ∃ L, ConvSummable
        (fun k ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • C k) L) ↔
      (∀ i j : Fin d, ∀ x : ℝ, 0 < x → ∃ L : ℂ, Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.range (n + 1), C k i j * ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ))
        atTop (𝓝 L)) := by
    intro C
    constructor
    · intro h i j x hx
      obtain ⟨L, hL⟩ := h x hx
      refine ⟨L i j, ?_⟩
      have hlim := tendsto_matrix_iff.mp (convSummable_iff.mp hL) i j
      refine hlim.congr fun n ↦ ?_
      rw [partialSum_def, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
    · intro h x hx
      choose L hL using fun i j ↦ h i j x hx
      refine ⟨Matrix.of L, ?_⟩
      rw [convSummable_iff, tendsto_matrix_iff]
      intro i j
      refine (hL i j).congr fun n ↦ ?_
      rw [partialSum_def, Matrix.sum_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Matrix.smul_apply, smul_eq_mul, mul_comm]
  rw [hconv_entry, hconv_entry]
  have hpart : ∀ (i j : Fin d) (k : ℕ),
      partialSum A k i j = ∑ m ∈ Finset.range (k + 1), A m i j :=
    fun i j k ↦ by rw [partialSum_def, Matrix.sum_apply]
  simp_rw [hpart]
  exact forall₂_congr fun i j ↦ weakBorel_summable_iff_strongBorel_summable (fun k ↦ A k i j)

/-! ### Theorem 4.15: Relationship between weak and strong Borel summation -/

private theorem nat_add_one_le_two_pow (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by norm_num)
    calc k + 1 + 1 ≤ 2 ^ k + 1 := Nat.add_le_add_right ih 1
      _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h1 _
      _ = 2 ^ (k + 1) := by ring

private theorem shift_borel_bound {E : Type*} [NormedAddCommGroup E]
    {c : ℕ → E}
    (hc : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖c k‖ * (R ^ k / (k.factorial : ℝ)) ≤ M)
    {R : ℝ} (hR : 0 < R) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ k : ℕ, ‖c (k + 1)‖ * (R ^ k / (k.factorial : ℝ)) ≤ M' := by
  obtain ⟨M, hM, hcM⟩ := hc (2 * R) (by linarith)
  refine ⟨M / (2 * R), by positivity, fun k ↦ ?_⟩
  have hfac : ((k + 1).factorial : ℝ) = (k + 1 : ℝ) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have hk_pow : (k + 1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_add_one_le_two_pow k
  have hstep : R ^ k / (k.factorial : ℝ) =
      ((2 * R) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ((k + 1 : ℝ) / (2 * R)) * (1 / 2 : ℝ) ^ k := by
    have h2 : (2 * R) ^ k * (1 / 2 : ℝ) ^ k = R ^ k := by
      rw [mul_pow, mul_right_comm, ← mul_pow]; norm_num
    rw [pow_succ, hfac, ← h2]
    field_simp [hR.ne']
  rw [hstep]
  calc ‖c (k + 1)‖ * (((2 * R) ^ (k + 1) / ((k + 1).factorial : ℝ)) *
        ((k + 1 : ℝ) / (2 * R)) * (1 / 2 : ℝ) ^ k)
      = (‖c (k + 1)‖ * ((2 * R) ^ (k + 1) / ((k + 1).factorial : ℝ))) *
          ((k + 1 : ℝ) / (2 * R)) * (1 / 2 : ℝ) ^ k := by ring
    _ ≤ M * ((2 : ℝ) ^ k / (2 * R)) * (1 / 2 : ℝ) ^ k := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        refine mul_le_mul (hcM (k + 1)) (div_le_div_of_nonneg_right hk_pow (by positivity))
          (by positivity) hM
    _ = M / (2 * R) := by
        have h22 : (2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc M * ((2 : ℝ) ^ k / (2 * R)) * (1 / 2 : ℝ) ^ k
            = (M / (2 * R)) * ((2 : ℝ) ^ k * (1 / 2 : ℝ) ^ k) := by ring
          _ = M / (2 * R) := by rw [h22, mul_one]

private theorem hasDerivAt_powerSeries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (c : ℕ → E)
    (hc : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖c k‖ * (R ^ k / (k.factorial : ℝ)) ≤ M) :
    (∀ x : ℝ, Summable (fun k : ℕ ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k)) ∧
    (∀ t : ℝ, HasDerivAt
      (fun x : ℝ ↦ ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k)
      (∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1)) t) := by
  have hsumm : ∀ x : ℝ, Summable (fun k : ℕ ↦
      ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k) := fun x ↦ by
    obtain ⟨M, _, hM⟩ := hc (2 * (|x| + 1)) (by positivity)
    refine Summable.of_norm_bounded (summable_geometric_two.mul_left M) fun k ↦ ?_
    rw [norm_coeff_smul_eq', abs_div, abs_pow, Nat.abs_cast, mul_comm]
    have hpow : |x| ^ k / (k.factorial : ℝ) ≤
        ((2 * (|x| + 1)) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
      have hle : |x| ≤ |x| + 1 := le_add_of_nonneg_right zero_le_one
      have h1 : |x| ^ k ≤ (|x| + 1) ^ k := pow_le_pow_left₀ (abs_nonneg x) hle k
      have h2 : (|x| + 1) ^ k / (k.factorial : ℝ) =
          ((2 * (|x| + 1)) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
        calc (|x| + 1) ^ k / (k.factorial : ℝ)
            = ((|x| + 1) ^ k / (k.factorial : ℝ)) * ((2 : ℝ) * (1 / 2 : ℝ)) ^ k := by norm_num
          _ = ((2 * (|x| + 1)) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k := by
              rw [mul_pow, mul_pow]; ring
      rw [← h2]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    calc ‖c k‖ * (|x| ^ k / (k.factorial : ℝ))
        ≤ ‖c k‖ * (((2 * (|x| + 1)) ^ k / (k.factorial : ℝ)) * (1 / 2 : ℝ) ^ k) :=
          mul_le_mul_of_nonneg_left hpow (norm_nonneg _)
      _ = (‖c k‖ * ((2 * (|x| + 1)) ^ k / (k.factorial : ℝ))) * (1 / 2 : ℝ) ^ k := by ring
      _ ≤ M * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (hM k) (by positivity)
  refine ⟨hsumm, fun t ↦ ?_⟩
  let R : ℝ := |t| + 1
  have hR : 0 < R := by positivity
  obtain ⟨M', hM'_nn, hM'⟩ := shift_borel_bound hc (by linarith : 0 < 2 * R)
  let g : ℕ → ℝ → E := fun k x ↦ ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k
  let g' : ℕ → ℝ → E := fun k x ↦
    if k = 0 then 0 else ((x ^ (k - 1) / ((k - 1).factorial : ℝ) : ℝ) : ℂ) • c k
  let u : ℕ → ℝ := fun k ↦ if k = 0 then 0 else M' * (1 / 2 : ℝ) ^ (k - 1)
  have hu_summ : Summable u := by
    rw [← summable_nat_add_iff 1]
    have hshift : (fun k : ℕ ↦ u (k + 1)) = fun k ↦ M' * (1 / 2 : ℝ) ^ k := by
      ext k; simp [u]
    rw [hshift]
    exact summable_geometric_two.mul_left M'
  have hg_deriv : ∀ k x, x ∈ Set.Ioo (-R) R → HasDerivAt (g k) (g' k x) x := fun k x _ ↦ by
    cases k with
    | zero =>
      simp only [g, g', ↓reduceIte, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        Complex.ofReal_one, one_smul]
      exact hasDerivAt_const x (c 0)
    | succ k =>
      simp only [g, g', Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      have hreal : HasDerivAt (fun y : ℝ ↦ y ^ (k + 1) / ((k + 1).factorial : ℝ))
          (x ^ k / (k.factorial : ℝ)) x := by
        have hp := (hasDerivAt_pow (k + 1) x).div_const ((k + 1).factorial : ℝ)
        refine hp.congr_deriv ?_
        have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        rw [Nat.add_sub_cancel, hfac]
        field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k),
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).smul_const (c (k + 1))
  have hg'_bound : ∀ k x, x ∈ Set.Ioo (-R) R → ‖g' k x‖ ≤ u k := fun k x hx ↦ by
    cases k with
    | zero => simp [g', u]
    | succ k =>
      simp only [g', u, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [norm_coeff_smul_eq', abs_div, abs_pow, Nat.abs_cast, mul_comm]
      have hx_lt : |x| ≤ R := (abs_lt.mpr hx).le
      have hpow : R ^ k = (2 * R) ^ k * (1 / 2 : ℝ) ^ k := by
        rw [mul_pow, mul_comm ((2 : ℝ) ^ k), mul_assoc, ← mul_pow]; norm_num
      calc ‖c (k + 1)‖ * (|x| ^ k / (k.factorial : ℝ))
          ≤ ‖c (k + 1)‖ * (R ^ k / (k.factorial : ℝ)) := by gcongr
        _ = (‖c (k + 1)‖ * ((2 * R) ^ k / (k.factorial : ℝ))) * (1 / 2 : ℝ) ^ k := by
            rw [hpow]; ring
        _ ≤ M' * (1 / 2 : ℝ) ^ k := mul_le_mul_of_nonneg_right (hM' k) (by positivity)
  have ht_mem : t ∈ Set.Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith [abs_nonneg t])
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-R) R := by simp [hR]
  have hderiv := hasDerivAt_tsum_of_isPreconnected hu_summ isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg'_bound h0_mem (hsumm 0) ht_mem
  have hval : (∑' k : ℕ, g' k t) =
      ∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c (k + 1) := by
    have hsumm_g' : Summable (fun k : ℕ ↦ g' k t) :=
      Summable.of_norm_bounded hu_summ fun k ↦ hg'_bound k t ht_mem
    rw [hsumm_g'.tsum_eq_zero_add]
    simp [g']
  rwa [hval] at hderiv

private theorem borel_fundamental_identity {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ}
    (hSB_conv : ∀ t : ℝ, 0 < t →
      ∃ L, ConvSummable (fun k ↦ ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k) L) :
    (∀ x : ℝ, ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t =
      ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform A x -
        ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) ∧
    (∀ x : ℝ, HasDerivAt
      (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t)
      (((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) x) := by
  have hWB_conv := (weakBorel_summable_iff_strongBorel_summable_matrix A).mpr hSB_conv
  have hbd_S : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, ‖partialSum A k‖ * (R ^ k / (k.factorial : ℝ)) ≤ M :=
    (borel_conv_iff_bounded (partialSum A)).mp fun x hx ↦ by
      obtain ⟨L, hL⟩ := hWB_conv x hx
      exact ⟨L, (convSummable_iff.mp hL).congr fun n ↦ partialSum_def _ n⟩
  have hbd_A : ∀ R : ℝ, 0 < R → ∃ M : ℝ, 0 ≤ M ∧
      ∀ k : ℕ, ‖A k‖ * (R ^ k / (k.factorial : ℝ)) ≤ M :=
    (borel_conv_iff_bounded A).mp fun x hx ↦ by
      obtain ⟨L, hL⟩ := hSB_conv x hx
      exact ⟨L, (convSummable_iff.mp hL).congr fun n ↦ partialSum_def _ n⟩
  obtain ⟨hsumm_S, hderiv_S⟩ := hasDerivAt_powerSeries (partialSum A) hbd_S
  obtain ⟨hsumm_A, hderiv_A⟩ := hasDerivAt_powerSeries A hbd_A
  have hwb_eq : ∀ x : ℝ, weakBorelTransform A x =
      ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A k := fun x ↦ by
    rw [weakBorelTransform_def]
    exact ConvSummable.hasSum_eq_convSum (hsumm_S x).hasSum
  have hsb_eq : ∀ x : ℝ, strongBorelTransform A x =
      ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k := fun x ↦ by
    rw [strongBorelTransform_def]
    exact ConvSummable.hasSum_eq_convSum (hsumm_A x).hasSum
  let F : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform A x
  let G : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x
  have hexp_deriv : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ ((Real.exp (-y) : ℝ) : ℂ)) (-((Real.exp (-x) : ℝ) : ℂ)) x :=
    fun x ↦ by
      have hreal : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (-Real.exp (-x)) x :=
        ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hreal).congr_deriv (by simp)
  have hsumm_S_succ := (hasDerivAt_powerSeries (fun k ↦ partialSum A (k + 1))
    (fun _ hR ↦ shift_borel_bound hbd_S hR)).1
  have hFG_deriv : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ F y - G y) (G x) x := fun x ↦ by
    have hwb_d : HasDerivAt (weakBorelTransform A)
        (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A (k + 1)) x := by
      simpa only [← hwb_eq] using hderiv_S x
    have hsb_d : HasDerivAt (strongBorelTransform A)
        (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A (k + 1)) x := by
      simpa only [← hsb_eq] using hderiv_A x
    have hF_d := (hexp_deriv x).smul hwb_d
    have hG_d := (hexp_deriv x).smul hsb_d
    have hdiff_d := hF_d.sub hG_d
    refine hdiff_d.congr_deriv ?_
    have hwb_sub' : (∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A (k + 1)) -
        weakBorelTransform A x =
        ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A (k + 1) := by
      rw [hwb_eq x, ← (hsumm_S_succ x).tsum_sub (hsumm_S x)]
      refine tsum_congr fun k ↦ ?_
      rw [partialSum_succ, smul_add, add_sub_cancel_left]
    let wb' := ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • partialSum A (k + 1)
    let sb' := ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A (k + 1)
    change ((Real.exp (-x) : ℝ) : ℂ) • wb' +
        (-((Real.exp (-x) : ℝ) : ℂ)) • weakBorelTransform A x -
        (((Real.exp (-x) : ℝ) : ℂ) • sb' +
          (-((Real.exp (-x) : ℝ) : ℂ)) • strongBorelTransform A x) =
      G x
    have hwb_sub'' : wb' - weakBorelTransform A x = sb' := hwb_sub'
    have hsb_eq_sum : sb' = wb' - weakBorelTransform A x := hwb_sub''.symm
    rw [hsb_eq_sum]
    dsimp only [G]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hG_cont : Continuous G := by
    have hsb_cont : Continuous (strongBorelTransform A) := by
      rw [show strongBorelTransform A = fun x ↦
          ∑' k : ℕ, ((x ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • A k from funext hsb_eq]
      exact Differentiable.continuous fun x ↦ (hderiv_A x).differentiableAt
    exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp continuous_neg)).smul hsb_cont
  have hFG_zero : F 0 - G 0 = 0 := by
    have h0_eval : ∀ (c : ℕ → Matrix (Fin d) (Fin d) ℂ),
        Summable (fun k : ℕ ↦ (((0 : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k) →
        ∑' k : ℕ, (((0 : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) • c k = c 0 := fun c hc ↦ by
      rw [hc.tsum_eq_zero_add]
      have htail : (∑' k : ℕ, (((0 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) : ℝ) : ℂ) •
          c (k + 1)) = 0 := by
        simp [zero_pow (Nat.succ_ne_zero _)]
      rw [htail]
      simp
    have hF0 : F 0 = A 0 := by
      dsimp only [F]
      rw [neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, hwb_eq 0,
        h0_eval (partialSum A) (hsumm_S 0), partialSum_zero]
    have hG0 : G 0 = A 0 := by
      dsimp only [G]
      rw [neg_zero, Real.exp_zero, Complex.ofReal_one, one_smul, hsb_eq 0,
        h0_eval A (hsumm_A 0)]
    rw [hF0, hG0, sub_self]
  have hint_eq : ∀ x : ℝ, ∫ t in (0 : ℝ)..x, G t = F x - G x := fun x ↦ by
    have hint : IntervalIntegrable G volume 0 x := hG_cont.intervalIntegrable 0 x
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hFG_deriv t) hint,
      hFG_zero, sub_zero]
  refine ⟨hint_eq, fun x ↦ ?_⟩
  have hfun : (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, G t) = fun y : ℝ ↦ F y - G y := funext hint_eq
  change HasDerivAt (fun y : ℝ ↦ ∫ t in (0 : ℝ)..y, G t) (G x) x
  rw [hfun]
  exact hFG_deriv x

/-- **Theorem 4.15 (Part 1, inclusion)**: if `∑ A_k` is weakly Borel summable to `S`, then
`∑ A_k` is strongly Borel summable to `S`. -/
theorem strongBorelSummable_of_weakBorelSummable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : WeakBorelSummable A S) : StrongBorelSummable A S := by
  rw [weakBorelSummable_iff] at hA
  have hSB_conv := (weakBorel_summable_iff_strongBorel_summable_matrix A).mp hA.1
  obtain ⟨hint_eq, hderiv⟩ := borel_fundamental_identity hSB_conv
  rw [strongBorelSummable_iff]
  refine ⟨hSB_conv, ?_⟩
  let I : ℝ → Matrix (Fin d) (Fin d) ℂ := fun x ↦
    ∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t
  have hlim_sum : Tendsto (fun x : ℝ ↦
      I x + ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) atTop (𝓝 S) := by
    refine hA.2.congr fun x ↦ ?_
    dsimp only [I]
    rw [hint_eq x, sub_add_cancel]
  rw [tendsto_matrix_iff]
  intro i j
  let evalIJ : Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℂ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ M i j
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun (_ : ℝ) _ ↦ rfl }
  let g : ℝ → ℂ := fun x ↦ I x i j - S i j
  have hg_deriv : ∀ x : ℝ, HasDerivAt g
      ((((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) i j) x := fun x ↦
    (evalIJ.hasFDerivAt.comp_hasDerivAt x (hderiv x)).sub_const (S i j)
  have hg_diff : Differentiable ℝ g := fun x ↦ (hg_deriv x).differentiableAt
  have hg_lim : Tendsto (fun x ↦ g x + deriv g x) atTop (𝓝 0) := by
    have hadd := tendsto_matrix_iff.mp (hlim_sum.sub_const S) i j
    rw [sub_self, Matrix.zero_apply] at hadd
    refine hadd.congr fun x ↦ ?_
    dsimp only [g]
    rw [(hg_deriv x).deriv]
    simp only [Matrix.sub_apply, Matrix.add_apply]
    ring
  have hg0 := tendsto_zero_of_tendsto_add_deriv hg_diff hg_lim
  simpa only [g, zero_add, sub_add_cancel] using hg0.add_const (S i j)

/-- **Theorem 4.15 (Part 2, equivalence criterion)**: if `∑ A_k` is strongly Borel summable to
`S`, then `∑ A_k` is weakly Borel summable to `S` if and only if
`lim_{x → ∞} e^{-x} SB(A)(x) = 0`. -/
theorem weakBorelSummable_iff_of_strongBorelSummable {d : ℕ}
    {A : ℕ → Matrix (Fin d) (Fin d) ℂ} {S : Matrix (Fin d) (Fin d) ℂ}
    (hA : StrongBorelSummable A S) :
    WeakBorelSummable A S ↔
      Tendsto (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x) atTop (𝓝 0) := by
  rw [strongBorelSummable_iff] at hA
  have hWB_conv := (weakBorel_summable_iff_strongBorel_summable_matrix A).mpr hA.1
  obtain ⟨hint_eq, _⟩ := borel_fundamental_identity hA.1
  rw [weakBorelSummable_iff]
  have hid : (fun x : ℝ ↦ ((Real.exp (-x) : ℝ) : ℂ) • weakBorelTransform A x) =
      fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, ((Real.exp (-t) : ℝ) : ℂ) • strongBorelTransform A t) +
        ((Real.exp (-x) : ℝ) : ℂ) • strongBorelTransform A x := by
    ext x i j
    rw [hint_eq x]
    simp
  constructor
  · rintro ⟨_, hWB_lim⟩
    rw [hid] at hWB_lim
    have hdiff := hWB_lim.sub hA.2
    rw [sub_self] at hdiff
    exact hdiff.congr fun x ↦ by abel
  · intro hG_lim
    refine ⟨hWB_conv, ?_⟩
    rw [hid]
    simpa using hA.2.add hG_lim

end Papers.arxiv_2405_19713

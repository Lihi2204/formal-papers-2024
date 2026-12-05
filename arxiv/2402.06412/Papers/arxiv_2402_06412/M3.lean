module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.M3Lemmas
public import Papers.arxiv_2402_06412.StochasticSpaces
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Convergence and Bidirectional Communication Complexity of `M3`

This module formalizes the nonconvex convergence corollaries and bidirectional communication
complexity bounds of `M3` (Section 5 Theorem 5.1 and Appendix E Corollaries E.2 and E.3) on
`EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.FunctionalInequality.tighten_with_isLocalSmooth` — unconditional
  tightening of any `FunctionalInequality LA LB f` under `IsLocalSmooth Li f` to
  `FunctionalInequality (√2 * min LA Lmax) (√2 * Lmax) f`.
* `Papers.arxiv_2402_06412.m3Beta` — optimal momentum parameter
  `β = (max 1 ((ω_D * ω_P * (ω_D + 1) / n) ^ (1 / 3)))⁻¹` and its tradeoff inequality.
* `Papers.arxiv_2402_06412.permK_randK_m3_probSpace_exists` — concrete infinite-product
  probability space realizing `PermK` (primal) and independent `RandK` (dual) for `M3`.
* `Papers.arxiv_2402_06412.cor_mthree_cor_of_sq_le`, `Papers.arxiv_2402_06412.cor_mthree_cor`,
  `Papers.arxiv_2402_06412.cor_m3_total_comm` — nonconvex `ℙ(0)` iteration and bidirectional
  communication complexities (Corollaries E.2 and E.3).
* `Papers.arxiv_2402_06412.thm_marinap_gen_m_exact`,
  `Papers.arxiv_2402_06412.thm_marinap_gen_m` — main bidirectional `M3` convergence theorem
  with the literal Theorem 5.1 step size `γ = (L + 34 (n L_A + n^(2/3) L_B + n^(2/3) L_max))⁻¹`.
* `Papers.arxiv_2402_06412.m3StepVarTerm_zero_le`,
  `Papers.arxiv_2402_06412.permK_randK_S_bound` — `ℙ(0)` variance-term complexity bounds.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{sec:convergence_m}`, `\label{cor:m3_total_comm}`.

## Formalization notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2402_06412

/-! ### 1. Functional-Inequality Tightening, `m3Beta`, and Concrete `PermK`/`RandK` Space -/

/-- Unconditional functional-inequality tightening under `IsLocalSmooth Li f`: any valid
`FunctionalInequality LA LB f` can be sharpened to `(√2 * min LA Lmax, √2 * Lmax)` without
assuming `LA^2 + LB^2 ≤ Lmax^2`. -/
theorem FunctionalInequality.tighten_with_isLocalSmooth {n d : ℕ} (hn : 0 < n)
    {Li : Fin n → ℝ} {LA LB : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLi : IsLocalSmooth Li f) (hF : FunctionalInequality LA LB f) :
    FunctionalInequality (Real.sqrt 2 * min LA (maxSmooth Li))
      (Real.sqrt 2 * maxSmooth Li) f := by
  have hLmax_nn : 0 ≤ maxSmooth Li := hLi.maxSmooth_nonneg
  have h1le : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  rcases le_total (maxSmooth Li) LA with hle | hle
  · rw [min_eq_right hle]
    exact (theorem_a_b_max hLi).mono (by nlinarith) (by positivity)
  · rw [min_eq_left hle]
    refine functionalInequality_iff.mpr
      ⟨mul_nonneg (Real.sqrt_nonneg _) hF.nonneg_left,
        mul_nonneg (Real.sqrt_nonneg _) hLmax_nn, hLi.differentiable, fun x u ↦ ?_⟩
    set uBar : EuclideanSpace ℝ (Fin d) := avgVec u
    let v : Fin n → EuclideanSpace ℝ (Fin d) := fun i ↦ u i - uBar
    have hv_avg : avgVec v = 0 := by
      dsimp only [v]; rw [avgVec_sub_const hn, sub_self]
    have hsplit : avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x) =
        avgVec (fun i ↦ gradient (f i) ((x + uBar) + v i) - gradient (f i) (x + uBar)) +
          avgVec (fun i ↦ gradient (f i) (x + uBar) - gradient (f i) x) := by
      rw [← avgVec_add]
      congr 1; ext i
      have hpt : (x + uBar) + v i = x + u i := by dsimp only [v]; abel
      rw [hpt, sub_add_sub_cancel]
    have hy : ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2 ≤
        2 * ‖avgVec (fun i ↦ gradient (f i) ((x + uBar) + v i) -
            gradient (f i) (x + uBar))‖ ^ 2 +
          2 * ‖avgVec (fun i ↦ gradient (f i) (x + uBar) - gradient (f i) x)‖ ^ 2 := by
      rw [hsplit]
      have h := norm_add_sq_le_one_add_mul zero_lt_one
        (avgVec fun i ↦ gradient (f i) ((x + uBar) + v i) - gradient (f i) (x + uBar))
        (avgVec fun i ↦ gradient (f i) (x + uBar) - gradient (f i) x)
      rw [inv_one, show (1 : ℝ) + 1 = 2 by norm_num] at h
      exact h
    have h1 : ‖avgVec (fun i ↦ gradient (f i) ((x + uBar) + v i) -
          gradient (f i) (x + uBar))‖ ^ 2 ≤ LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) := by
      have hFv := hF.norm_avgVec_gradient_sub_sq_le (x + uBar) v
      rw [hv_avg, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hFv
      have hvar : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2 := by
        dsimp only [v, uBar]; rw [norm_sub_avgVec_sq_sum hn u]; linarith [sq_nonneg ‖avgVec u‖]
      exact hFv.trans (mul_le_mul_of_nonneg_left hvar (sq_nonneg LA))
    have h2 : ‖avgVec (fun i ↦ gradient (f i) (x + uBar) - gradient (f i) x)‖ ^ 2 ≤
        maxSmooth Li ^ 2 * ‖uBar‖ ^ 2 := by
      have hsm := hLi.isSmooth_avgObj_maxSmooth.norm_gradient_sub_le (x + uBar) x
      rw [gradient_avgObj hLi.differentiable, gradient_avgObj hLi.differentiable,
        avgVec_sub_avgVec, add_sub_cancel_left] at hsm
      exact (pow_le_pow_left₀ (norm_nonneg _) hsm 2).trans_eq (mul_pow _ _ 2)
    have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    rw [mul_pow, mul_pow, hsq2]
    nlinarith

/-- Optimal momentum parameter `β` for `M3` with `ℙ(0)` primal compressors:
`(max 1 ((ω_D * ω_P * (ω_D + 1) / n) ^ (1 / 3)))⁻¹`, which stays strictly positive even when
`ω_P = 0` or `ω_D = 0`. -/
noncomputable def m3Beta (n : ℕ) (ω_P ω_D : ℝ) : ℝ :=
  (max 1 ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3)))⁻¹

/-- Unapplied defining equation for `m3Beta`. -/
theorem m3Beta_def : m3Beta = fun (n : ℕ) (ω_P ω_D : ℝ) ↦
    (max 1 ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3)))⁻¹ := by
  unfold m3Beta; rfl

@[simp] theorem m3Beta_apply (n : ℕ) (ω_P ω_D : ℝ) :
    m3Beta n ω_P ω_D = (max 1 ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3)))⁻¹ := by
  unfold m3Beta; rfl

/-- Strict positivity of `m3Beta`. -/
theorem m3Beta_pos (n : ℕ) (ω_P ω_D : ℝ) : 0 < m3Beta n ω_P ω_D := by
  rw [m3Beta_apply]; exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left _ _))

/-- `m3Beta` always lies in `(0, 1]`. -/
theorem m3Beta_le_one (n : ℕ) (ω_P ω_D : ℝ) : m3Beta n ω_P ω_D ≤ 1 := by
  rw [m3Beta_apply]; exact inv_le_one_of_one_le₀ (le_max_left _ _)

/-- Explicit inverse formula for `m3Beta`. -/
theorem m3Beta_inv_eq (n : ℕ) (ω_P ω_D : ℝ) :
    (m3Beta n ω_P ω_D)⁻¹ = max 1 ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  rw [m3Beta_apply, inv_inv]

/-- When `0 < n`, `0 < ω_P`, `0 < ω_D`, `m3Beta` coincides with the paper's formula
`min ((n / (ω_D * ω_P * (ω_D + 1))) ^ (1 / 3)) 1`. -/
theorem m3Beta_eq_min {n : ℕ} {ω_P ω_D : ℝ} (hn : 0 < n) (hωP : 0 < ω_P) (hωD : 0 < ω_D) :
    m3Beta n ω_P ω_D = min (((n : ℝ) / (ω_D * ω_P * (ω_D + 1))) ^ ((1 : ℝ) / 3)) 1 := by
  have ha : 0 < ω_D * ω_P * (ω_D + 1) / (n : ℝ) := by positivity
  have hr : 0 < (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos ha _
  rw [m3Beta_apply]
  have hinv_r : ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3))⁻¹ =
      ((n : ℝ) / (ω_D * ω_P * (ω_D + 1))) ^ ((1 : ℝ) / 3) := by
    rw [← Real.inv_rpow ha.le, inv_div]
  rcases le_total 1 ((ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3)) with hle | hle
  · rw [max_eq_right hle, hinv_r, min_eq_left (hinv_r ▸ inv_le_one_of_one_le₀ hle)]
  · rw [max_eq_left hle, inv_one, min_eq_right (hinv_r ▸ (one_le_inv₀ hr).mpr hle)]

private lemma m3Beta_parts_le {n : ℕ} {ω_P ω_D : ℝ} (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) :
    let a := ω_D * ω_P * (ω_D + 1) / (n : ℝ)
    1 / (m3Beta n ω_P ω_D) ^ 2 ≤ 1 + a ^ ((2 : ℝ) / 3) ∧
      a * m3Beta n ω_P ω_D ≤ a ^ ((2 : ℝ) / 3) := by
  intro a
  have ha : 0 ≤ a := by dsimp only [a]; positivity
  set r := a ^ ((1 : ℝ) / 3)
  set m := max (1 : ℝ) r
  have hr_nn : 0 ≤ r := Real.rpow_nonneg ha _
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hr2 : r ^ 2 = a ^ ((2 : ℝ) / 3) := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hr3 : r ^ 3 = a := by
    dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha]; norm_num
  have hβ_eq : m3Beta n ω_P ω_D = m⁻¹ := m3Beta_apply n ω_P ω_D
  refine ⟨?_, ?_⟩
  · rw [hβ_eq, one_div, inv_pow, inv_inv, ← hr2]
    dsimp only [m]
    rcases le_total 1 r with hle | hle
    · rw [max_eq_right hle]; linarith
    · rw [max_eq_left hle]; nlinarith
  · calc a * m3Beta n ω_P ω_D
        = r ^ 3 * m⁻¹ := by rw [← hr3, hβ_eq]
      _ = r ^ 2 * (r * m⁻¹) := by ring
      _ ≤ r ^ 2 * 1 := mul_le_mul_of_nonneg_left
          ((mul_le_mul_of_nonneg_right (le_max_right 1 r) (inv_nonneg.mpr hm_pos.le)).trans_eq
            (mul_inv_cancel₀ hm_pos.ne')) (sq_nonneg r)
      _ = a ^ ((2 : ℝ) / 3) := by rw [mul_one, hr2]

/-- Tradeoff inequality for `m3Beta`: `1 / β^2 + a * β ≤ 2 * (1 + a^(2/3))` where
`a = ω_D * ω_P * (ω_D + 1) / n`. -/
theorem m3Beta_tradeoff {n : ℕ} {ω_P ω_D : ℝ} (_hn : 0 < n) (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) :
    1 / (m3Beta n ω_P ω_D) ^ 2 + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) * m3Beta n ω_P ω_D ≤
      2 * (1 + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((2 : ℝ) / 3)) := by
  obtain ⟨h1, h2⟩ := m3Beta_parts_le (n := n) hωP hωD
  linarith

/-- Concrete infinite-product probability space realizing `M3` with `PermK` primal compressors
(`𝕌(n - 1) ∩ ℙ(0)`, `q`-sparse with exact worker average) and mutually independent `q`-sparse
`RandK` dual compressors (`𝕌(n - 1)`, `K = q`), where `d = q * n`. -/
theorem permK_randK_m3_probSpace_exists {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {pP pD : ℝ} (hpP0 : 0 < pP) (hpP1 : pP ≤ 1) (hpD0 : 0 < pD) (hpD1 : pD ≤ 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d),
      IsM3Randomness P pP pD cP cD C Q ∧
      (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (C t i)) ∧
      (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
      (∀ t i, IsSparseCompressor q (C t i)) ∧
      (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
      (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (Q t i)) ∧
      (∀ t, AreIndependentCompressors P (Q t)) ∧
      (∀ t i, IsSparseCompressor q (Q t i)) := by
  have hqd : q ≤ d := hd ▸ Nat.le_mul_of_pos_right q hn
  let _ : MeasurableSpace (Equiv.Perm (Fin d)) := instMeasurableSpacePerm (Fin d)
  obtain ⟨hC_unb, hC_corr⟩ := permK_mem_U_and_P hn hq hd
  have hdq : (d : ℝ) / (q : ℝ) - 1 = (n : ℝ) - 1 := by
    rw [(by exact_mod_cast hd : (d : ℝ) = (q : ℝ) * (n : ℝ)),
      mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hq).ne']
  have hQ_unb : ∀ _ : Fin n, IsUnbiasedCompressor (randKSubMeasure hqd) ((n : ℝ) - 1)
      (randKSub (d := d) q) :=
    fun _ ↦ hdq ▸ randKSub_isUnbiasedCompressor hq hqd
  obtain ⟨Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hQ, hInd, hSpC, _, hAvgC, hSpQ⟩ :=
    exists_m3_probSpace (permKMeasure d) (randKSubMeasure hqd) hpP0 hpP1 hpD0 hpD1
      (fun i ↦ measurable_uncurry_permK hd i) (fun _ ↦ measurable_uncurry_randKSub q)
      hC_unb hC_corr hQ_unb
  exact ⟨Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr,
    hSpC q (fun i ↦ permK_isSparseCompressor hd i),
    fun t s ↦ hasExactAvg_iff.mpr (hAvgC (permK_avgVec hn hd) t s),
    hQ, hInd, hSpQ q (fun _ ↦ randKSub_isSparseCompressor)⟩

/-! ### 2. General Nonconvex `M3` Corollaries and Theorem 5.1 -/

private lemma m3_ceil_rate_bounds {B Ψ0 ε : ℝ} (hB : 0 < B) (hΨ : 0 ≤ Ψ0) (hε : 0 < ε) :
    let T : ℕ := max 1 ⌈2 * Ψ0 / (B⁻¹ * ε)⌉₊
    1 ≤ T ∧ 2 * Ψ0 / (B⁻¹ * (T : ℝ)) ≤ ε ∧ (T : ℝ) ≤ 2 * (Ψ0 / ε) * B + 1 := by
  intro T
  have hT1 : 1 ≤ T := le_max_left 1 _
  have hrew : 2 * Ψ0 / (B⁻¹ * ε) = 2 * (Ψ0 / ε) * B := by
    field_simp [hB.ne', hε.ne']
  have hceil : 2 * (Ψ0 / ε) * B ≤ (T : ℝ) :=
    hrew ▸ (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 ⌈2 * Ψ0 / (B⁻¹ * ε)⌉₊)
  have hrate : 2 * Ψ0 / (B⁻¹ * (T : ℝ)) ≤ ε := by
    rw [div_le_iff₀ (mul_pos (inv_pos.mpr hB) (by exact_mod_cast lt_of_lt_of_le Nat.one_pos hT1))]
    have hmul := mul_le_mul_of_nonneg_right hceil hε.le
    rw [show 2 * (Ψ0 / ε) * B * ε = 2 * Ψ0 * B by field_simp [hε.ne']] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hB.le)
    rw [show B⁻¹ * (2 * Ψ0 * B) = 2 * Ψ0 by field_simp [hB.ne']] at hmul2
    linarith [show B⁻¹ * ((T : ℝ) * ε) = ε * (B⁻¹ * (T : ℝ)) by ring]
  refine ⟨hT1, hrate, ?_⟩
  rw [show (T : ℝ) = max (1 : ℝ) (⌈2 * Ψ0 / (B⁻¹ * ε)⌉₊ : ℝ) by simp [T], hrew]
  exact max_le (le_add_of_nonneg_left (by positivity)) (Nat.ceil_lt_add_one (by positivity)).le

/-- Quadratic upper bound on `m3StepVarTerm` for `θ = 0`, `pP = 1/(ω_P+1)`, `pD = 1/(ω_D+1)`,
and `β = m3Beta n ω_P ω_D`. -/
theorem m3StepVarTerm_zero_le {n : ℕ} (hn : 0 < n)
    {ω_P ω_D LA LB LA0 Lmax cSq cA2 : ℝ}
    (hωP : 0 ≤ ω_P) (hωD : 0 ≤ ω_D) (hLA0 : 0 ≤ LA0) (hLmax : 0 ≤ Lmax)
    (hcSq : 1 ≤ cSq) (_hcA2 : 1 ≤ cA2)
    (hLA_le : LA ^ 2 ≤ cA2 * LA0 ^ 2) (hsq : LA ^ 2 + LB ^ 2 ≤ cSq * Lmax ^ 2) :
    let β := m3Beta n ω_P ω_D
    let S := Lmax + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * Lmax +
      Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax + Real.sqrt (ω_P * (ω_P + 1)) * LA0
    m3StepVarTerm n β (1 / (ω_P + 1)) (1 / (ω_D + 1)) ω_P ω_D 0 LA LB Lmax ≤
      max (2 * cSq + 1) cA2 * S ^ 2 := by
  intro β S
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hωP1 : 0 < ω_P + 1 := by linarith
  have hωD1 : 0 < ω_D + 1 := by linarith
  have hβ_pos : 0 < β := m3Beta_pos n ω_P ω_D
  set a := ω_D * ω_P * (ω_D + 1) / (n : ℝ)
  set M := max (2 * cSq + 1) cA2
  have ha_nn : 0 ≤ a := by dsimp only [a]; positivity
  obtain ⟨hinv_b, ha_b⟩ := m3Beta_parts_le (n := n) hωP hωD
  have hωPpP : 1 + ω_P * (1 / (ω_P + 1)) ≤ 2 := by
    rw [show 1 + ω_P * (1 / (ω_P + 1)) = 2 - 1 / (ω_P + 1) by field_simp [hωP1.ne']; ring]
    linarith [one_div_pos.mpr hωP1]
  have hsimp : m3StepVarTerm n β (1 / (ω_P + 1)) (1 / (ω_D + 1)) ω_P ω_D 0 LA LB Lmax =
      (1 / β ^ 2) * LB ^ 2 + (ω_P * (ω_P + 1) + (1 + ω_P * (1 / (ω_P + 1))) / β ^ 2) * LA ^ 2 +
        (a * β + (1 + ω_P * (1 / (ω_P + 1))) * (ω_D * (ω_D + 1) / (n : ℝ))) * Lmax ^ 2 := by
    rw [m3StepVarTerm_apply]; dsimp only [a]
    field_simp [hωP1.ne', hωD1.ne', hn_pos.ne', hβ_pos.ne']; ring
  have h1 : m3StepVarTerm n β (1 / (ω_P + 1)) (1 / (ω_D + 1)) ω_P ω_D 0 LA LB Lmax ≤
      (2 / β ^ 2) * (LA ^ 2 + LB ^ 2) + ω_P * (ω_P + 1) * LA ^ 2 +
        (a * β + 2 * (ω_D * (ω_D + 1) / (n : ℝ))) * Lmax ^ 2 := by
    rw [hsimp]
    have hA1 : (1 + ω_P * (1 / (ω_P + 1))) / β ^ 2 * LA ^ 2 ≤ 2 / β ^ 2 * LA ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hωPpP (sq_nonneg β)) (sq_nonneg LA)
    have hB1 : 1 / β ^ 2 * LB ^ 2 ≤ 2 / β ^ 2 * LB ^ 2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) (sq_nonneg β))
        (sq_nonneg LB)
    have hD1 : (1 + ω_P * (1 / (ω_P + 1))) * (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2 ≤
        2 * (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hωPpP (by positivity))
        (sq_nonneg Lmax)
    linarith
  have h2 : (2 / β ^ 2) * (LA ^ 2 + LB ^ 2) + a * β * Lmax ^ 2 ≤
      (2 * cSq + 1) * (1 + a ^ ((2 : ℝ) / 3)) * Lmax ^ 2 := by
    have hba := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 / β ^ 2)
    have hbb : (2 / β ^ 2) * (cSq * Lmax ^ 2) ≤ (2 * cSq * (1 + a ^ ((2 : ℝ) / 3))) * Lmax ^ 2 := by
      have := mul_le_mul_of_nonneg_left hinv_b (by positivity : 0 ≤ 2 * cSq * Lmax ^ 2)
      linarith [show 2 / β ^ 2 * (cSq * Lmax ^ 2) = 2 * cSq * Lmax ^ 2 * (1 / β ^ 2) by ring,
        show 2 * cSq * Lmax ^ 2 * (1 + a ^ ((2 : ℝ) / 3)) =
          2 * cSq * (1 + a ^ ((2 : ℝ) / 3)) * Lmax ^ 2 by ring]
    have hbc := mul_le_mul_of_nonneg_right ha_b (sq_nonneg Lmax)
    nlinarith [sq_nonneg Lmax, Real.rpow_nonneg ha_nn ((2 : ℝ) / 3)]
  have hLA_term : ω_P * (ω_P + 1) * LA ^ 2 ≤ M * (ω_P * (ω_P + 1) * LA0 ^ 2) := by
    have h1' := mul_le_mul_of_nonneg_left hLA_le (by positivity : 0 ≤ ω_P * (ω_P + 1))
    have h2' := mul_le_mul_of_nonneg_right (le_max_right (2 * cSq + 1) cA2)
      (by positivity : 0 ≤ ω_P * (ω_P + 1) * LA0 ^ 2)
    linarith
  have hsum_sq : Lmax ^ 2 + a ^ ((2 : ℝ) / 3) * Lmax ^ 2 +
      (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2 + ω_P * (ω_P + 1) * LA0 ^ 2 ≤ S ^ 2 := by
    set t1 := Lmax
    set t2 := a ^ ((1 : ℝ) / 3) * Lmax
    set t3 := Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax
    set t4 := Real.sqrt (ω_P * (ω_P + 1)) * LA0
    have ht1 : 0 ≤ t1 := hLmax
    have ht2 : 0 ≤ t2 := mul_nonneg (Real.rpow_nonneg ha_nn _) hLmax
    have ht3 : 0 ≤ t3 := mul_nonneg (Real.sqrt_nonneg _) hLmax
    have ht4 : 0 ≤ t4 := mul_nonneg (Real.sqrt_nonneg _) hLA0
    have ht2_sq : t2 ^ 2 = a ^ ((2 : ℝ) / 3) * Lmax ^ 2 := by
      dsimp only [t2]; rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul ha_nn]; norm_num
    have ht3_sq : t3 ^ 2 = (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2 := by
      dsimp only [t3]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    have ht4_sq : t4 ^ 2 = ω_P * (ω_P + 1) * LA0 ^ 2 := by
      dsimp only [t4]; rw [mul_pow, Real.sq_sqrt (by positivity)]
    change t1 ^ 2 + a ^ ((2 : ℝ) / 3) * Lmax ^ 2 + (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2 +
      ω_P * (ω_P + 1) * LA0 ^ 2 ≤ (t1 + t2 + t3 + t4) ^ 2
    rw [← ht2_sq, ← ht3_sq, ← ht4_sq]
    nlinarith [mul_nonneg ht1 ht2, mul_nonneg ht1 ht3, mul_nonneg ht1 ht4,
      mul_nonneg ht2 ht3, mul_nonneg ht2 ht4, mul_nonneg ht3 ht4]
  have hM1 : 2 * cSq + 1 ≤ M := le_max_left _ _
  have h2M : 2 ≤ M := by linarith
  have hM_nn : 0 ≤ M := by linarith
  have hLmax_a : (2 * cSq + 1) * (1 + a ^ ((2 : ℝ) / 3)) * Lmax ^ 2 ≤
      M * ((1 + a ^ ((2 : ℝ) / 3)) * Lmax ^ 2) := by
    have := mul_le_mul_of_nonneg_right hM1
      (mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg ha_nn ((2 : ℝ) / 3))) (sq_nonneg Lmax))
    linarith
  have hD_M : 2 * (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2 ≤
      M * ((ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2) := by
    have := mul_le_mul_of_nonneg_right h2M
      (by positivity : 0 ≤ (ω_D * (ω_D + 1) / (n : ℝ)) * Lmax ^ 2)
    linarith
  have hfinal := mul_le_mul_of_nonneg_left hsum_sq hM_nn
  linarith

/-- Simplification of the Corollary E.2 rate factor for `ω_P = ω_D = n - 1` (`PermK` + `RandK`). -/
theorem permK_randK_S_bound {n : ℕ} (hn : 0 < n) {LA Lmax : ℝ}
    (hLA : 0 ≤ LA) (hLmax : 0 ≤ Lmax) :
    let ω : ℝ := (n : ℝ) - 1
    Lmax + (ω * ω * (ω + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * Lmax +
        Real.sqrt (ω * (ω + 1) / (n : ℝ)) * Lmax + Real.sqrt (ω * (ω + 1)) * LA ≤
      3 * ((n : ℝ) ^ ((2 : ℝ) / 3) * Lmax + (n : ℝ) * LA) := by
  intro ω
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hω_nn : 0 ≤ ω := sub_nonneg.mpr hn1
  have hω1 : ω + 1 = (n : ℝ) := by dsimp only [ω]; ring
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have ht2 : (ω * ω * (ω + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hω1, mul_div_cancel_right₀ _ hn_pos.ne']
    have hsq : ω * ω ≤ (n : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]; dsimp only [ω]; nlinarith
    exact (Real.rpow_le_rpow (mul_nonneg hω_nn hω_nn) hsq (by norm_num)).trans_eq
      (by rw [← Real.rpow_mul hn_pos.le]; norm_num)
  have ht3 : Real.sqrt (ω * (ω + 1) / (n : ℝ)) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := by
    rw [hω1, mul_div_cancel_right₀ _ hn_pos.ne', Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow hω_nn (by dsimp only [ω]; linarith) (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num))
  have ht4 : Real.sqrt (ω * (ω + 1)) ≤ (n : ℝ) := by
    rw [hω1]
    exact (Real.sqrt_le_sqrt (by dsimp only [ω]; nlinarith : ω * (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
      (Real.sqrt_sq hn_pos.le)
  nlinarith

/-- Corollary E.2, literal-pair version on arbitrary `st0` under
`L ≤ maxSmooth Li` and `LA^2 + LB^2 ≤ maxSmooth Li ^ 2`. -/
theorem cor_mthree_cor_of_sq_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {L fStar ω_P ω_D LA LB ε : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hSmooth : IsSmooth L (avgObj f))
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hL_le : L ≤ maxSmooth Li)
    (hsq : LA ^ 2 + LB ^ 2 ≤ maxSmooth Li ^ 2)
    (hRand : IsM3Randomness P (1 / (ω_P + 1)) (1 / (ω_D + 1)) cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P 0 (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i))
    (hden : 0 < L + Real.sqrt (288 * m3StepVarTerm n (m3Beta n ω_P ω_D) (1 / (ω_P + 1))
      (1 / (ω_D + 1)) ω_P ω_D 0 LA LB (maxSmooth Li)))
    (hε : 0 < ε) (st0 : M3State n d) :
    let β := m3Beta n ω_P ω_D
    let pP := 1 / (ω_P + 1)
    let pD := 1 / (ω_D + 1)
    let γ := (L + Real.sqrt (288 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li)))⁻¹
    let Ψ0 := m3Lyapunov f fStar γ β pP pD ω_D LA LB (maxSmooth Li) st0
    let T := max 1 ⌈2 * Ψ0 / (γ * ε)⌉₊
    1 ≤ T ∧
      (T : ℝ) ≤ 62 * (Ψ0 / ε) * (maxSmooth Li +
        (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li +
        Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li +
        Real.sqrt (ω_P * (ω_P + 1)) * LA) + 1 ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (m3Run f γ β cP cD C Q st0 tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f) ε
        (fun q ↦ (m3Run f γ β cP cD C Q st0 q.2.1 q.1).x) := by
  intro β pP pD γ Ψ0 T
  have hωP : 0 ≤ ω_P := (hC 0 ⟨0, hn⟩).nonneg
  have hωD : 0 ≤ ω_D := (hQ 0 ⟨0, hn⟩).nonneg
  have hγ_pos : 0 < γ := inv_pos.mpr hden
  have hΨ0_nn : 0 ≤ Ψ0 := m3Lyapunov_nonneg hBound hγ_pos.le (m3Beta_pos n ω_P ω_D).le
    (one_div_pos.mpr (by linarith)).le (one_div_pos.mpr (by linarith)).le hωD st0
  obtain ⟨hT1, hrate, hT_le⟩ := m3_ceil_rate_bounds hden hΨ0_nn hε
  have hmain := (theorem_mthree hn hSmooth hBound hLi hF hRand hC hCorr hQ
    (m3Beta_pos n ω_P ω_D) (m3Beta_le_one n ω_P ω_D) hγ_pos
    (by simp only [γ, pP, pD, one_div]; exact le_rfl) st0).2.2 hT1
  set S := maxSmooth Li + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li +
    Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li + Real.sqrt (ω_P * (ω_P + 1)) * LA
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    have := hLi.maxSmooth_nonneg; have := hF.nonneg_left
    positivity
  have hvar := m3StepVarTerm_zero_le hn hωP hωD hF.nonneg_left hLi.maxSmooth_nonneg le_rfl le_rfl
    (by ring_nf; exact le_rfl) (by simpa only [one_mul] using hsq)
  have hmax3 : max (2 * (1 : ℝ) + 1) 1 = 3 := by norm_num
  rw [hmax3] at hvar
  have hsqrt_le : Real.sqrt (288 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li)) ≤
      30 * S := by
    have h1 : 288 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li) ≤ (30 * S) ^ 2 := by
      nlinarith [sq_nonneg S]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hL_S : L ≤ S := hL_le.trans (by
    dsimp only [S]; have := hLi.maxSmooth_nonneg; have := hF.nonneg_left
    have h1 : 0 ≤ (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li := by positivity
    have h2 : 0 ≤ Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li := by positivity
    have h3 : 0 ≤ Real.sqrt (ω_P * (ω_P + 1)) * LA := by positivity
    linarith)
  have hT_bound : (T : ℝ) ≤ 62 * (Ψ0 / ε) * S + 1 := by
    have hB_le : L + Real.sqrt (288 * m3StepVarTerm n β pP pD ω_P ω_D 0 LA LB (maxSmooth Li)) ≤
        31 * S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hB_le (by positivity : 0 ≤ 2 * (Ψ0 / ε))
    linarith
  exact ⟨hT1, hT_bound, hmain.2 hrate⟩

/-- Corollary E.2, unconditional version at canonical initialization
`m3InitState f x0` with no extra `L ≤ maxSmooth Li` or `LA^2 + LB^2 ≤ maxSmooth Li ^ 2`
hypotheses. -/
theorem cor_mthree_cor {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {n d : ℕ} (hn : 0 < n) {fStar ω_P ω_D LA LB ε : ℝ}
    {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {cP cD : ℕ → Ω → Bool}
    {C Q : ℕ → Fin n → Compressor Ω d} (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hLi : IsLocalSmooth Li f) (hF : FunctionalInequality LA LB f)
    (hRand : IsM3Randomness P (1 / (ω_P + 1)) (1 / (ω_D + 1)) cP cD C Q)
    (hC : ∀ t i, IsUnbiasedCompressor P ω_P (C t i))
    (hCorr : ∀ t, IsCorrelatedCompressorFamily P 0 (C t))
    (hQ : ∀ t i, IsUnbiasedCompressor P ω_D (Q t i))
    (hLmax_pos : 0 < maxSmooth Li) (hε : 0 < ε) (x0 : EuclideanSpace ℝ (Fin d)) :
    let β := m3Beta n ω_P ω_D
    let LA' := Real.sqrt 2 * min LA (maxSmooth Li)
    let LB' := Real.sqrt 2 * maxSmooth Li
    let γ := (maxSmooth Li + Real.sqrt (288 * m3StepVarTerm n β (1 / (ω_P + 1)) (1 / (ω_D + 1))
      ω_P ω_D 0 LA' LB' (maxSmooth Li)))⁻¹
    let δ0 := initGap (avgObj f) fStar x0
    let T := max 1 ⌈2 * δ0 / (γ * ε)⌉₊
    0 < γ ∧ 1 ≤ T ∧
      (T : ℝ) ≤ 104 * (δ0 / ε) * (maxSmooth Li +
        (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li +
        Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li +
        Real.sqrt (ω_P * (ω_P + 1)) * LA) + 1 ∧
      (∃ tBest < T, IsEpsStationary P (avgObj f) ε
        (fun s ↦ (m3Run f γ β cP cD C Q (m3InitState f x0) tBest s).x)) ∧
      IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f) ε
        (fun q ↦ (m3Run f γ β cP cD C Q (m3InitState f x0) q.2.1 q.1).x) := by
  intro β LA' LB' γ δ0 T
  have hωP : 0 ≤ ω_P := (hC 0 ⟨0, hn⟩).nonneg
  have hωD : 0 ≤ ω_D := (hQ 0 ⟨0, hn⟩).nonneg
  have hden : 0 < maxSmooth Li + Real.sqrt (288 * m3StepVarTerm n β (1 / (ω_P + 1))
      (1 / (ω_D + 1)) ω_P ω_D 0 LA' LB' (maxSmooth Li)) :=
    add_pos_of_pos_of_nonneg hLmax_pos (Real.sqrt_nonneg _)
  have hγ_pos : 0 < γ := inv_pos.mpr hden
  have hF' := hF.tighten_with_isLocalSmooth hn hLi
  have hSmooth' := hLi.isSmooth_avgObj_maxSmooth
  obtain ⟨hT1, hrate, hT_le⟩ := m3_ceil_rate_bounds hden (hBound.initGap_nonneg x0) hε
  have hmain := (theorem_mthree hn hSmooth' hBound hLi hF' hRand hC hCorr hQ
    (m3Beta_pos n ω_P ω_D) (m3Beta_le_one n ω_P ω_D) hγ_pos
    (by simp only [γ, one_div]; exact le_rfl) (m3InitState f x0)).2.2 hT1
  rw [m3Lyapunov_initState hn] at hmain
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hLA'_le : LA' ^ 2 ≤ 2 * LA ^ 2 := by
    dsimp only [LA']; rw [mul_pow, hsq2]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_min hF.nonneg_left hLmax_pos.le)
      (min_le_left _ _) 2) zero_le_two
  have hsq' : LA' ^ 2 + LB' ^ 2 ≤ 4 * maxSmooth Li ^ 2 := by
    dsimp only [LA', LB']; rw [mul_pow, mul_pow, hsq2]
    have hmin_sq := pow_le_pow_left₀ (le_min hF.nonneg_left hLmax_pos.le) (min_le_right _ _) 2
    linarith
  set S := maxSmooth Li + (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li +
    Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li + Real.sqrt (ω_P * (ω_P + 1)) * LA
  have hS_nn : 0 ≤ S := by
    dsimp only [S]; have := hF.nonneg_left; positivity
  have hvar := m3StepVarTerm_zero_le hn hωP hωD hF.nonneg_left hLmax_pos.le
    (by norm_num : (1 : ℝ) ≤ 4) (by norm_num : (1 : ℝ) ≤ 2) hLA'_le hsq'
  have hmax9 : max (2 * (4 : ℝ) + 1) 2 = 9 := by norm_num
  rw [hmax9] at hvar
  have hsqrt_le : Real.sqrt (288 * m3StepVarTerm n β (1 / (ω_P + 1)) (1 / (ω_D + 1))
      ω_P ω_D 0 LA' LB' (maxSmooth Li)) ≤ 51 * S := by
    have h1 : 288 * m3StepVarTerm n β (1 / (ω_P + 1)) (1 / (ω_D + 1))
        ω_P ω_D 0 LA' LB' (maxSmooth Li) ≤ (51 * S) ^ 2 := by nlinarith [sq_nonneg S]
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hL_S : maxSmooth Li ≤ S := by
    dsimp only [S]; have := hF.nonneg_left
    have h1 : 0 ≤ (ω_D * ω_P * (ω_D + 1) / (n : ℝ)) ^ ((1 : ℝ) / 3) * maxSmooth Li := by positivity
    have h2 : 0 ≤ Real.sqrt (ω_D * (ω_D + 1) / (n : ℝ)) * maxSmooth Li := by positivity
    have h3 : 0 ≤ Real.sqrt (ω_P * (ω_P + 1)) * LA := by positivity
    linarith
  have hT_bound : (T : ℝ) ≤ 104 * (δ0 / ε) * S + 1 := by
    have hB_le : maxSmooth Li + Real.sqrt (288 * m3StepVarTerm n β (1 / (ω_P + 1))
        (1 / (ω_D + 1)) ω_P ω_D 0 LA' LB' (maxSmooth Li)) ≤ 52 * S := by linarith
    have hmul := mul_le_mul_of_nonneg_left hB_le
      (by positivity [hBound.initGap_nonneg x0] : 0 ≤ 2 * (δ0 / ε))
    linarith
  exact ⟨hγ_pos, hT1, hT_bound, hmain.2 hrate⟩

private lemma bidir_commCost_le_of_iter {n q d T : ℕ} (hn : 0 < n) (hd : d = q * n)
    {U : ℝ} (hT : (T : ℝ) ≤ U) :
    commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T +
        commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
      4 * (d : ℝ) / (n : ℝ) * U := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hq_le : (q : ℝ) ≤ (d : ℝ) / (n : ℝ) := by
    rw [(by exact_mod_cast hd : (d : ℝ) = (q : ℝ) * (n : ℝ)), mul_div_cancel_right₀ _ hn_pos.ne']
  have hcomm_one := bernoulliSparsifierCoords_le_two_mul_div hn rfl hq_le
  rw [commCost_apply]
  have hstep1 : bernoulliSparsifierCoords (1 / (n : ℝ)) d q * (T : ℝ) +
      bernoulliSparsifierCoords (1 / (n : ℝ)) d q * (T : ℝ) ≤ 4 * (d : ℝ) / (n : ℝ) * (T : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_right hcomm_one (Nat.cast_nonneg T)
    have h2 : 2 * (2 * (d : ℝ) / (n : ℝ) * (T : ℝ)) = 4 * (d : ℝ) / (n : ℝ) * (T : ℝ) := by ring
    linarith
  exact hstep1.trans (mul_le_mul_of_nonneg_left hT (by positivity))

private lemma bidir_commCost_from_iter {n q d T : ℕ} (hn : 0 < n) (hd : d = q * n)
    {C δ0 ε Lmax LA : ℝ} (_hC : 0 ≤ C) (_hδ0 : 0 ≤ δ0) (_hε : 0 < ε)
    (hT : (T : ℝ) ≤ C * (δ0 / ε) * ((n : ℝ) ^ ((2 : ℝ) / 3) * Lmax + (n : ℝ) * LA) + 1) :
    commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T +
        commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
      (4 * C) * (δ0 / ε) * ((d : ℝ) * Lmax / (n : ℝ) ^ ((1 : ℝ) / 3) + (d : ℝ) * LA) +
        4 * (d : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hpow_mul : (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3) = (n : ℝ) := by
    rw [← Real.rpow_add hn_pos]; norm_num
  have hpow_pos : 0 < (n : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have h2_eq : 4 * (d : ℝ) / (n : ℝ) * (C * (δ0 / ε) *
        ((n : ℝ) ^ ((2 : ℝ) / 3) * Lmax + (n : ℝ) * LA) + 1) =
      (4 * C) * (δ0 / ε) * ((d : ℝ) * Lmax / (n : ℝ) ^ ((1 : ℝ) / 3) + (d : ℝ) * LA) +
        4 * (d : ℝ) / (n : ℝ) := by
    have hdiv : (d : ℝ) / (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) =
        (d : ℝ) / (n : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [div_mul_eq_mul_div, div_eq_div_iff hn_pos.ne' hpow_pos.ne']
      calc (d : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)
          = (d : ℝ) * ((n : ℝ) ^ ((2 : ℝ) / 3) * (n : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = (d : ℝ) * (n : ℝ) := by rw [hpow_mul]
    calc 4 * (d : ℝ) / (n : ℝ) * (C * (δ0 / ε) *
            ((n : ℝ) ^ ((2 : ℝ) / 3) * Lmax + (n : ℝ) * LA) + 1)
        = (4 * C) * (δ0 / ε) * (((d : ℝ) / (n : ℝ) * (n : ℝ) ^ ((2 : ℝ) / 3)) * Lmax +
            (d : ℝ) / (n : ℝ) * (n : ℝ) * LA) + 4 * (d : ℝ) / (n : ℝ) := by ring
      _ = (4 * C) * (δ0 / ε) * ((d : ℝ) * Lmax / (n : ℝ) ^ ((1 : ℝ) / 3) + (d : ℝ) * LA) +
            4 * (d : ℝ) / (n : ℝ) := by
          rw [hdiv, div_mul_cancel₀ _ hn_pos.ne']; ring
  exact (bidir_commCost_le_of_iter hn hd hT).trans_eq h2_eq

/-- Corollary E.3: concrete `PermK` + independent `RandK`
(`K = q = d / n`, `p_P = p_D = 1 / n`) iteration and bidirectional communication complexity
bounds for `M3` at `m3InitState f x0`, without extra `L ≤ Lmax` or `LA^2 + LB^2 ≤ Lmax^2`
hypotheses. -/
theorem cor_m3_total_comm {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {fStar LA LB ε : ℝ} {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hBound : IsBoundedBelowBy fStar (avgObj f)) (hLi : IsLocalSmooth Li f)
    (hF : FunctionalInequality LA LB f) (hLmax_pos : 0 < maxSmooth Li) (hε : 0 < ε)
    (x0 : EuclideanSpace ℝ (Fin d)) :
    let ω := (n : ℝ) - 1
    let p := 1 / (n : ℝ)
    let β := m3Beta n ω ω
    let LA' := Real.sqrt 2 * min LA (maxSmooth Li)
    let LB' := Real.sqrt 2 * maxSmooth Li
    let γ := (maxSmooth Li + Real.sqrt (288 * m3StepVarTerm n β p p ω ω 0 LA' LB'
      (maxSmooth Li)))⁻¹
    let δ0 := initGap (avgObj f) fStar x0
    let T := max 1 ⌈2 * δ0 / (γ * ε)⌉₊
    0 < γ ∧ 1 ≤ T ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d),
        IsM3Randomness P p p cP cD C Q ∧
        (∀ t i, IsUnbiasedCompressor P ω (C t i)) ∧
        (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
        (∀ t i, IsSparseCompressor q (C t i)) ∧
        (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
        (∀ t i, IsUnbiasedCompressor P ω (Q t i)) ∧
        (∀ t, AreIndependentCompressors P (Q t)) ∧
        (∀ t i, IsSparseCompressor q (Q t i)) ∧
        (T : ℝ) ≤ 312 * (δ0 / ε) * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) + 1 ∧
        (∃ tBest < T, IsEpsStationary P (avgObj f) ε
          (fun s ↦ (m3Run f γ β cP cD C Q (m3InitState f x0) tBest s).x)) ∧
        IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f)
          ε (fun q ↦ (m3Run f γ β cP cD C Q (m3InitState f x0) q.2.1 q.1).x) ∧
        (∀ i : Fin n,
          Integrable
              (fun s ↦ (m3TotalCommCoords f γ β cP cD C Q (m3InitState f x0) T i s : ℝ)) P ∧
            ∫ s, (m3TotalCommCoords f γ β cP cD C Q (m3InitState f x0) T i s : ℝ) ∂P ≤
              commCost (bernoulliSparsifierCoords p d q) T +
                commCost (bernoulliSparsifierCoords p d q) T) ∧
        commCost (bernoulliSparsifierCoords p d q) T +
            commCost (bernoulliSparsifierCoords p d q) T ≤
          1248 * (δ0 / ε) * ((d : ℝ) * maxSmooth Li / (n : ℝ) ^ ((1 : ℝ) / 3) + (d : ℝ) * LA) +
            4 * (d : ℝ) / (n : ℝ) := by
  intro ω p β LA' LB' γ δ0 T
  have hp0 : 0 < p := one_div_pos.mpr (Nat.cast_pos.mpr hn)
  have hp1 : p ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hn) (Nat.cast_nonneg n)
  obtain ⟨Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ⟩ :=
    permK_randK_m3_probSpace_exists hn hq hd hp0 hp1 hp0 hp1
  have hω1 : ω + 1 = (n : ℝ) := by dsimp only [ω]; ring
  have hp_eq : p = 1 / (ω + 1) := by dsimp only [p]; rw [hω1]
  obtain ⟨hγ_pos, hT1, hT_S, hBest, hUnif⟩ :=
    cor_mthree_cor hn hBound hLi hF (hp_eq ▸ hRand) hC hCorr hQ hLmax_pos hε x0
  have hγ_eq : (maxSmooth Li + Real.sqrt (288 * m3StepVarTerm n β (1 / (ω + 1)) (1 / (ω + 1))
      ω ω 0 LA' LB' (maxSmooth Li)))⁻¹ = γ := by simp only [γ, ← hp_eq]
  rw [hγ_eq] at hγ_pos hT1 hT_S hBest hUnif
  have hS_le := permK_randK_S_bound hn hF.nonneg_left hLmax_pos.le
  have hT_le : (T : ℝ) ≤ 312 * (δ0 / ε) *
      ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hS_le
      (by positivity [hBound.initGap_nonneg x0] : 0 ≤ 104 * (δ0 / ε))
    linarith
  have hcomm := bidir_commCost_from_iter hn hd (by norm_num : (0 : ℝ) ≤ 312)
    (hBound.initGap_nonneg x0) hε hT_le
  exact ⟨hγ_pos, hT1, Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ,
    hT_le, hBest, hUnif,
      fun i ↦ integral_m3TotalCommCoords_le hRand hSpC hSpQ (m3InitState f x0) T i,
    by simpa only [show (4 : ℝ) * 312 = 1248 by norm_num] using hcomm⟩

private lemma thm_marinap_gen_m_var_bound {n : ℕ} (hn : 0 < n) {LA LB Lmax : ℝ}
    (hLA : 0 ≤ LA) (hLB : 0 ≤ LB) (hLmax : 0 ≤ Lmax) :
    288 * m3StepVarTerm n ((n : ℝ) ^ (-(2 : ℝ) / 3)) (1 / (n : ℝ)) (1 / (n : ℝ))
        ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB Lmax ≤
      (34 * ((n : ℝ) * LA + (n : ℝ) ^ ((2 : ℝ) / 3) * LB +
        (n : ℝ) ^ ((2 : ℝ) / 3) * Lmax)) ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hβ_pos : 0 < (n : ℝ) ^ (-(2 : ℝ) / 3) := Real.rpow_pos_of_pos hn_pos _
  have hβ_inv_sq : ((n : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2 = (((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le,
      ← Real.rpow_mul hn_pos.le, show (-(2 : ℝ) / 3) * (2 : ℕ) = -(((2 : ℝ) / 3) * (2 : ℕ)) by
        ring, Real.rpow_neg hn_pos.le]
  have hinv_β2 : 1 / ((n : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2 = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [hβ_inv_sq, one_div, inv_inv]
  have hn23_sq : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 = (n : ℝ) ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
  have h43_le_2 : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤ (n : ℝ) ^ 2 := by
    rw [hn23_sq, ← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num)
  have h1_le_43 : (n : ℝ) ≤ ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [hn23_sq, ← Real.rpow_one (n : ℝ)]
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num : (1 : ℝ) ≤ 4 / 3)
  have hn2_mul_β : (n : ℝ) ^ 2 * (n : ℝ) ^ (-(2 : ℝ) / 3) = ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    rw [hn23_sq, ← Real.rpow_two, ← Real.rpow_add hn_pos]; norm_num
  have h1p : 1 + ((n : ℝ) - 1) * (1 / (n : ℝ)) ≤ 2 := by
    rw [show 1 + ((n : ℝ) - 1) * (1 / (n : ℝ)) = 2 - 1 / (n : ℝ) by field_simp [hn_pos.ne']; ring]
    linarith [one_div_pos.mpr hn_pos]
  have hLA_coeff : ((n : ℝ) - 1) / (1 / (n : ℝ)) +
      (1 + ((n : ℝ) - 1) * (1 / (n : ℝ))) / ((n : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2 ≤ 3 * (n : ℝ) ^ 2 := by
    rw [one_div, div_inv_eq_mul, div_eq_mul_inv, show (((n : ℝ) ^ (-(2 : ℝ) / 3)) ^ 2)⁻¹ =
      ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 by rw [hβ_inv_sq, inv_inv]]
    have h1 : ((n : ℝ) - 1) * (n : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have h2 : (1 + ((n : ℝ) - 1) * (n : ℝ)⁻¹) * ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 ≤
        2 * (n : ℝ) ^ 2 := by
      rw [← one_div]
      exact (mul_le_mul_of_nonneg_right h1p (sq_nonneg _)).trans
        (mul_le_mul_of_nonneg_left h43_le_2 zero_le_two)
    linarith
  have hLmax_coeff : ((n : ℝ) - 1) * ((n : ℝ) - 1) * (n : ℝ) ^ (-(2 : ℝ) / 3) /
        ((n : ℝ) * (1 / (n : ℝ))) + ((n : ℝ) - 1) * (1 + ((n : ℝ) - 1) * (1 / (n : ℝ))) /
        ((n : ℝ) * (1 / (n : ℝ))) ≤ 3 * ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
    have hnp : (n : ℝ) * (1 / (n : ℝ)) = 1 := by field_simp [hn_pos.ne']
    rw [hnp, div_one, div_one]
    have h1 : ((n : ℝ) - 1) * ((n : ℝ) - 1) * (n : ℝ) ^ (-(2 : ℝ) / 3) ≤
        ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 := by
      rw [← hn2_mul_β]
      exact mul_le_mul_of_nonneg_right (by nlinarith : ((n : ℝ) - 1) * ((n : ℝ) - 1) ≤ (n : ℝ) ^ 2)
        hβ_pos.le
    have h2 : ((n : ℝ) - 1) * (1 + ((n : ℝ) - 1) * (1 / (n : ℝ))) ≤ 2 * (n : ℝ) := by
      have hω_nn : 0 ≤ (n : ℝ) - 1 := sub_nonneg.mpr hn1
      exact (mul_le_mul_of_nonneg_left h1p hω_nn).trans (by linarith)
    linarith
  have hstep_le : m3StepVarTerm n ((n : ℝ) ^ (-(2 : ℝ) / 3)) (1 / (n : ℝ)) (1 / (n : ℝ))
      ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB Lmax ≤
      3 * (((n : ℝ) * LA) ^ 2 + ((n : ℝ) ^ ((2 : ℝ) / 3) * LB) ^ 2 +
        ((n : ℝ) ^ ((2 : ℝ) / 3) * Lmax) ^ 2) := by
    rw [m3StepVarTerm_apply, zero_div, zero_mul, zero_add, add_zero, hinv_β2]
    have hA := mul_le_mul_of_nonneg_right hLA_coeff (sq_nonneg LA)
    have hM := mul_le_mul_of_nonneg_right hLmax_coeff (sq_nonneg Lmax)
    have hB : ((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * LB ^ 2 ≤
        3 * (((n : ℝ) ^ ((2 : ℝ) / 3)) ^ 2 * LB ^ 2) := by
      nlinarith [sq_nonneg ((n : ℝ) ^ ((2 : ℝ) / 3) * LB)]
    rw [mul_pow, mul_pow, mul_pow]
    linarith
  have ht1 : 0 ≤ (n : ℝ) * LA := by positivity
  have ht2 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * LB := by positivity
  have ht3 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * Lmax := by positivity
  nlinarith [mul_nonneg ht1 ht2, mul_nonneg ht1 ht3, mul_nonneg ht2 ht3]

/-- Theorem 5.1, exact literal step-size form: `M3` with `PermK`
and independent `RandK` (`K = q = d / n`), `p_P = p_D = 1 / n`, `β = n ^ (-2 / 3)`, and
`γ = (L + 34 * (n * LA + n ^ (2 / 3) * LB + n ^ (2 / 3) * Lmax))⁻¹`. -/
theorem thm_marinap_gen_m_exact {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L fStar LA LB ε : ℝ} {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hLi : IsLocalSmooth Li f) (hF : FunctionalInequality LA LB f)
    (hden : 0 < L + 34 * ((n : ℝ) * LA + (n : ℝ) ^ ((2 : ℝ) / 3) * LB +
      (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li))
    (hε : 0 < ε) (x0 : EuclideanSpace ℝ (Fin d)) :
    let B := L + 34 * ((n : ℝ) * LA + (n : ℝ) ^ ((2 : ℝ) / 3) * LB +
      (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li)
    let γ := B⁻¹
    let β := (n : ℝ) ^ (-(2 : ℝ) / 3)
    let st0 := m3InitState f x0
    let T := max 1 ⌈2 * initGap (avgObj f) fStar x0 / (γ * ε)⌉₊
    0 < γ ∧ 1 ≤ T ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d),
        IsM3Randomness P (1 / (n : ℝ)) (1 / (n : ℝ)) cP cD C Q ∧
        (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (C t i)) ∧
        (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
        (∀ t i, IsSparseCompressor q (C t i)) ∧
        (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
        (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (Q t i)) ∧
        (∀ t, AreIndependentCompressors P (Q t)) ∧
        (∀ t i, IsSparseCompressor q (Q t i)) ∧
        (T : ℝ) ≤ 2 * (initGap (avgObj f) fStar x0 / ε) * B + 1 ∧
        (∃ tBest < T, IsEpsStationary P (avgObj f) ε
          (fun s ↦ (m3Run f γ β cP cD C Q st0 tBest s).x)) ∧
        IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f)
          ε (fun q ↦ (m3Run f γ β cP cD C Q st0 q.2.1 q.1).x) ∧
        (∀ i : Fin n,
          Integrable (fun s ↦ (m3TotalCommCoords f γ β cP cD C Q st0 T i s : ℝ)) P ∧
            ∫ s, (m3TotalCommCoords f γ β cP cD C Q st0 T i s : ℝ) ∂P ≤
              commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T +
                commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T) ∧
        commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T +
            commCost (bernoulliSparsifierCoords (1 / (n : ℝ)) d q) T ≤
          4 * (d : ℝ) / (n : ℝ) * (2 * (initGap (avgObj f) fStar x0 / ε) * B + 1) := by
  intro B γ β st0 T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hp0 : 0 < 1 / (n : ℝ) := one_div_pos.mpr hn_pos
  have hp1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn1 hn_pos.le
  have hβ0 : 0 < β := Real.rpow_pos_of_pos hn_pos _
  have hβ1 : β ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hγ_pos : 0 < γ := inv_pos.mpr hden
  obtain ⟨Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ⟩ :=
    permK_randK_m3_probSpace_exists hn hq hd hp0 hp1 hp0 hp1
  have hvar := thm_marinap_gen_m_var_bound hn hF.nonneg_left hF.nonneg_right hLi.maxSmooth_nonneg
  have hsqrt : Real.sqrt (288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
      ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li)) ≤
      34 * ((n : ℝ) * LA + (n : ℝ) ^ ((2 : ℝ) / 3) * LB +
        (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li) :=
    (Real.sqrt_le_sqrt hvar).trans_eq (Real.sqrt_sq (by
      have := hF.nonneg_left; have := hF.nonneg_right; have := hLi.maxSmooth_nonneg; positivity))
  have hγ_mul : 288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ)) ((n : ℝ) - 1) ((n : ℝ) - 1)
      0 LA LB (maxSmooth Li) * γ ^ 2 + L * γ ≤ 1 := by
    have hvar_nn : 0 ≤ 288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
        ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li) := mul_nonneg (by norm_num)
      (m3StepVarTerm_nonneg hβ0.le hp0.le hp0.le (sub_nonneg.mpr hn1) (sub_nonneg.mpr hn1) le_rfl)
    have hden' : Real.sqrt (288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
        ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li)) + L ≤ B := by
      dsimp only [B]; linarith
    have h1 : Real.sqrt (288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
        ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li)) * γ + L * γ ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hden' hγ_pos.le
      rw [show B * γ = 1 by dsimp only [γ]; exact mul_inv_cancel₀ hden.ne'] at this
      linarith
    have hsq_le : 288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
        ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li) * γ ^ 2 ≤
        (Real.sqrt (288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
          ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li)) * γ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hvar_nn]
    have h0a : 0 ≤ Real.sqrt (288 * m3StepVarTerm n β (1 / (n : ℝ)) (1 / (n : ℝ))
        ((n : ℝ) - 1) ((n : ℝ) - 1) 0 LA LB (maxSmooth Li)) * γ :=
      mul_nonneg (Real.sqrt_nonneg _) hγ_pos.le
    have h0b : 0 ≤ L * γ := mul_nonneg hSmooth.nonneg hγ_pos.le
    nlinarith
  obtain ⟨hT1, hrate, hT_le⟩ := m3_ceil_rate_bounds hden (hBound.initGap_nonneg x0) hε
  have hmain := (theorem_mthree_of_mul_le hn hSmooth hBound hLi hF hRand hC hCorr hQ
    hβ0 hβ1 hγ_pos hγ_mul st0).2.2 hT1
  rw [m3Lyapunov_initState hn] at hmain
  obtain ⟨hBest, hUnif⟩ := hmain.2 hrate
  exact ⟨hγ_pos, hT1, Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ,
    hT_le, hBest, hUnif, fun i ↦ integral_m3TotalCommCoords_le hRand hSpC hSpQ st0 T i,
    bidir_commCost_le_of_iter hn hd hT_le⟩

/-- Theorem 5.1: under `L ≤ maxSmooth Li` and `LB ≤ √2 * maxSmooth Li`
(which covers Theorems 4.4, 4.5, 4.8, 4.9 and `LA^2 + LB^2 ≤ Lmax^2`), the exact literal
Theorem 5.1 step size achieves iteration complexity `O((δ0 / ε) * (n^(2/3) * Lmax + n * LA))`
and bidirectional total communication complexity
`O((d * δ0 * Lmax) / (n^(1/3) * ε) + (d * δ0 * LA) / ε)`. -/
theorem thm_marinap_gen_m {n q d : ℕ} (hn : 0 < n) (hq : 0 < q) (hd : d = q * n)
    {L fStar LA LB ε : ℝ} {Li : Fin n → ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hSmooth : IsSmooth L (avgObj f)) (hBound : IsBoundedBelowBy fStar (avgObj f))
    (hLi : IsLocalSmooth Li f) (hF : FunctionalInequality LA LB f)
    (hL_le : L ≤ maxSmooth Li) (hLB_le : LB ≤ Real.sqrt 2 * maxSmooth Li)
    (hLmax_pos : 0 < maxSmooth Li) (hε : 0 < ε) (x0 : EuclideanSpace ℝ (Fin d)) :
    let B := L + 34 * ((n : ℝ) * LA + (n : ℝ) ^ ((2 : ℝ) / 3) * LB +
      (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li)
    let γ := B⁻¹
    let p := 1 / (n : ℝ)
    let β := (n : ℝ) ^ (-(2 : ℝ) / 3)
    let δ0 := initGap (avgObj f) fStar x0
    let T := max 1 ⌈2 * δ0 / (γ * ε)⌉₊
    0 < γ ∧ 1 ≤ T ∧
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (cP cD : ℕ → Ω → Bool) (C Q : ℕ → Fin n → Compressor Ω d),
        IsM3Randomness P p p cP cD C Q ∧
        (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (C t i)) ∧
        (∀ t, IsCorrelatedCompressorFamily P 0 (C t)) ∧
        (∀ t i, IsSparseCompressor q (C t i)) ∧
        (∀ t s, HasExactAvg (fun i ↦ C t i s)) ∧
        (∀ t i, IsUnbiasedCompressor P ((n : ℝ) - 1) (Q t i)) ∧
        (∀ t, AreIndependentCompressors P (Q t)) ∧
        (∀ t i, IsSparseCompressor q (Q t i)) ∧
        (T : ℝ) ≤ 172 * (δ0 / ε) * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) + 1 ∧
        (∃ tBest < T, IsEpsStationary P (avgObj f) ε
          (fun s ↦ (m3Run f γ β cP cD C Q (m3InitState f x0) tBest s).x)) ∧
        IsEpsStationary (P.prod (ProbabilityTheory.uniformOn (Set.univ : Set (Fin T)))) (avgObj f)
          ε (fun q ↦ (m3Run f γ β cP cD C Q (m3InitState f x0) q.2.1 q.1).x) ∧
        (∀ i : Fin n,
          Integrable
              (fun s ↦ (m3TotalCommCoords f γ β cP cD C Q (m3InitState f x0) T i s : ℝ)) P ∧
            ∫ s, (m3TotalCommCoords f γ β cP cD C Q (m3InitState f x0) T i s : ℝ) ∂P ≤
              commCost (bernoulliSparsifierCoords p d q) T +
                commCost (bernoulliSparsifierCoords p d q) T) ∧
        commCost (bernoulliSparsifierCoords p d q) T +
            commCost (bernoulliSparsifierCoords p d q) T ≤
          688 * (δ0 / ε) * ((d : ℝ) * maxSmooth Li / (n : ℝ) ^ ((1 : ℝ) / 3) + (d : ℝ) * LA) +
            4 * (d : ℝ) / (n : ℝ) := by
  intro B γ p β δ0 T
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ ((2 : ℝ) / 3) := Real.one_le_rpow hn1 (by norm_num)
  have hden : 0 < B := by
    dsimp only [B]
    have := hSmooth.nonneg; have := hF.nonneg_left; have := hF.nonneg_right
    have hpos : 0 < (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li :=
      mul_pos (Real.rpow_pos_of_pos hn_pos _) hLmax_pos
    have h1 : 0 ≤ (n : ℝ) * LA := by positivity
    have h2 : 0 ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * LB := by positivity
    linarith
  obtain ⟨hγ_pos, hT1, Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ,
      hT_B, hBest, hUnif, hCoords, _⟩ :=
    thm_marinap_gen_m_exact hn hq hd hSmooth hBound hLi hF hden hε x0
  have hsqrt2_le : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hB_le : B ≤ 86 * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) := by
    dsimp only [B]
    have hL' : L ≤ (n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li :=
      hL_le.trans (by nlinarith)
    have hLB' : (n : ℝ) ^ ((2 : ℝ) / 3) * LB ≤
        (3 / 2) * ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li) := by
      have := mul_le_mul_of_nonneg_left (hLB_le.trans (mul_le_mul_of_nonneg_right hsqrt2_le
        hLmax_pos.le)) (Real.rpow_nonneg hn_pos.le ((2 : ℝ) / 3))
      linarith
    have hLA_nn : 0 ≤ (n : ℝ) * LA := mul_nonneg hn_pos.le hF.nonneg_left
    linarith
  have hT_le : (T : ℝ) ≤ 172 * (δ0 / ε) *
      ((n : ℝ) ^ ((2 : ℝ) / 3) * maxSmooth Li + (n : ℝ) * LA) + 1 := by
    have hmul := mul_le_mul_of_nonneg_left hB_le
      (by positivity [hBound.initGap_nonneg x0] : 0 ≤ 2 * (δ0 / ε))
    linarith
  have hcomm := bidir_commCost_from_iter hn hd (by norm_num : (0 : ℝ) ≤ 172)
    (hBound.initGap_nonneg x0) hε hT_le
  exact ⟨hγ_pos, hT1, Ω, mΩ, P, hP, cP, cD, C, Q, hRand, hC, hCorr, hSpC, hAvgC, hQ, hInd, hSpQ,
    hT_le, hBest, hUnif, hCoords,
    by simpa only [show (4 : ℝ) * 172 = 688 by norm_num] using hcomm⟩

end Papers.arxiv_2402_06412

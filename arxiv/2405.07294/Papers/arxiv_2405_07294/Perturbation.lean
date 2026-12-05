module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weilin Chen, Clifford Lam, "Factor Strength
   Estimation in Vector and Matrix Time Series Factor Models", arXiv:2405.07294 (v1),
   https://arxiv.org/abs/2405.07294. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TauCeti.Analysis.Matrix.L2OpNorm
public import Papers.arxiv_2405_07294.StochasticOrder

/-!
# Stochastic Perturbation Lemmas and Diagonal Loading Operator Norms

This module provides logarithmic and square-root stochastic perturbation decompositions, diagonal
loading square-root matrices, realized factor strength expressions, and Euclidean operator-norm
estimates shared by the vector and matrix factor model developments of Weilin Chen and Clifford
Lam, *Factor Strength Estimation in Vector and Matrix Time Series Factor Models*
(`arXiv:2405.07294v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2405.07294».isBigOInProb_div_log_of_bounded_inProb`,
  `Papers.«arxiv-2405.07294».isBigOInProb_log_one_add`,
  `Papers.«arxiv-2405.07294».isBigOInProb_add_isLittleOInProb_log_one_add`: logarithmic
  stochastic perturbation bounds.
* `Papers.«arxiv-2405.07294».IsLittleOInProb.sqrt_sub_one`,
  `Papers.«arxiv-2405.07294».IsLittleOInProb.inv_sub_one`,
  `Papers.«arxiv-2405.07294».isLittleOInProb_sqrt_ratio_of_ic`,
  `Papers.«arxiv-2405.07294».isBigOInProb_add_isLittleOInProb_sqrt_one_add`: square-root and
  reciprocal stochastic perturbation bounds.
* `Papers.«arxiv-2405.07294».diagSqrt`, `Papers.«arxiv-2405.07294».realizedFactorStrength`,
  `Papers.«arxiv-2405.07294».simStrengthFromZeta`,
  `Papers.«arxiv-2405.07294».l2_opNorm_transpose`,
  `Papers.«arxiv-2405.07294».l2_opNorm_le_sum_abs`,
  `Papers.«arxiv-2405.07294».l2_opNorm_le_card_mul_trace_of_symm_diag_dom`: diagonal loading
  square roots, realized factor strengths, and Euclidean operator-norm bounds.

## Source correspondence

* Section 2, eqs. (2.3)--(2.8) (`main.tex` lines 375--415), Section 3, eqs. (3.6)--(3.10)
  (`main.tex` lines 544--615), Section 4.1 (`main.tex` lines 656--674), and Section 5 Appendix
  (`main.tex` lines 1107--1193, 1286--1290, 1332--1358).
-/

public section

open Filter MeasureTheory ProbabilityTheory Finset Matrix
open scoped BigOperators Matrix.Norms.L2Operator Topology ENNReal

namespace Papers.arxiv_2405_07294

/-! ### Section 1: Logarithmic and Square-Root Perturbation Lemmas -/

section Perturbation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Elementary logarithmic perturbation bound: for $|x| \le 1/2$, $|\log(1 + x)| \le 2 |x|$. -/
theorem abs_log_one_add_le_two_mul_abs {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x)| ≤ 2 * |x| := by
  have hx_bounds := abs_le.mp hx
  have h1x_ge : (1 / 2 : ℝ) ≤ 1 + x := by linarith [hx_bounds.1]
  have h1x_pos : 0 < 1 + x := by linarith
  have h_upper : Real.log (1 + x) ≤ 2 * |x| := by
    have := Real.log_le_sub_one_of_pos h1x_pos
    linarith [le_abs_self x, abs_nonneg x]
  have h_lower : -(2 * |x|) ≤ Real.log (1 + x) := by
    have h_log_inv : -Real.log (1 + x) ≤ (1 + x)⁻¹ - 1 := by
      rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.mpr h1x_pos)
    have h_inv_sub : (1 + x)⁻¹ - 1 ≤ 2 * |x| := by
      have heq : (1 + x)⁻¹ - 1 = -x / (1 + x) := by field_simp [h1x_pos.ne']; ring
      rw [heq, div_le_iff₀ h1x_pos]
      have h3 : 2 * |x| * (1 / 2) ≤ 2 * |x| * (1 + x) :=
        mul_le_mul_of_nonneg_left h1x_ge (by positivity)
      linarith [neg_le_abs x]
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

/-- If $X_n = O_{\mathbb{P}}(1)$ and $X_n$ is bounded away from zero in probability at unit scale,
then for any $C > 0$ and $d_n > 1$,
$|\log(C X_n)| / \log(d_n) = O_{\mathbb{P}}(1 / \log(d_n))$. -/
theorem isBigOInProb_div_log_of_bounded_inProb {μ : Measure Ω} [IsFiniteMeasure μ]
    {X : ℕ → Ω → ℝ} {d : ℕ → ℕ} {C : ℝ} (hC : 0 < C) (hd : ∀ n, 1 < d n)
    (hX_upper : IsBigOInProb μ X (fun _ ↦ 1))
    (hX_lower : IsBoundedAwayFromZeroInProb μ X (fun _ ↦ 1)) :
    IsBigOInProb μ (fun n ω ↦ |Real.log (C * X n ω)| / Real.log (d n : ℝ))
      (fun n ↦ 1 / Real.log (d n : ℝ)) := by
  rw [isBigOInProb_iff]
  intro ε hε
  obtain ⟨M₁, hM₁, hMe₁⟩ := (isBigOInProb_iff _ _ _).mp hX_upper (ε / 2) (half_pos hε)
  obtain ⟨η, hη, hηe⟩ := (isBoundedAwayFromZeroInProb_iff _ _ _).mp hX_lower (ε / 2) (half_pos hε)
  let K := |Real.log C| + Real.log (M₁ + 1) + |Real.log η| + 1
  have h2 : 0 ≤ Real.log (M₁ + 1) := Real.log_nonneg (by linarith)
  have hK : 0 < K := by dsimp [K]; linarith [abs_nonneg (Real.log C), abs_nonneg (Real.log η)]
  refine ⟨K, hK, (hMe₁.and hηe).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hlogd : 0 < Real.log (d n : ℝ) := Real.log_pos (by exact_mod_cast hd n)
  have hsub : {ω | K * |1 / Real.log (d n : ℝ)| <
        |(|Real.log (C * X n ω)| / Real.log (d n : ℝ))|} ⊆
      {ω | M₁ * |(1 : ℝ)| < |X n ω|} ∪ {ω | X n ω ≤ η * |(1 : ℝ)|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, abs_one, mul_one] at hω ⊢
    by_contra hnot; push Not at hnot
    have hxpos : 0 < X n ω := lt_trans hη hnot.2
    have hlog_x_upper : Real.log (X n ω) ≤ Real.log (M₁ + 1) :=
      Real.log_le_log hxpos (by linarith [le_of_abs_le hnot.1])
    have hlog_x_lower : -|Real.log η| ≤ Real.log (X n ω) :=
      (neg_abs_le (Real.log η)).trans (Real.log_le_log hη hnot.2.le)
    have hlog_abs : |Real.log (X n ω)| ≤ Real.log (M₁ + 1) + |Real.log η| :=
      abs_le.mpr ⟨by linarith [abs_nonneg (Real.log η)], by linarith [abs_nonneg (Real.log η)]⟩
    have hlog_cx : |Real.log (C * X n ω)| ≤ K := by
      rw [Real.log_mul hC.ne' hxpos.ne']
      have := abs_add_le (Real.log C) (Real.log (X n ω))
      dsimp [K]; linarith
    rw [abs_of_pos (div_pos one_pos hlogd),
      abs_of_nonneg (div_nonneg (abs_nonneg _) hlogd.le), mul_one_div] at hω
    linarith [div_le_div_of_nonneg_right hlog_cx hlogd.le]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hn₁ hn₂).trans_eq (add_halves ε))

/-- If $R_n = o_{\mathbb{P}}(1)$ and $R_n = O_{\mathbb{P}}(u_n)$, then
$\log(1 + R_n) = O_{\mathbb{P}}(u_n)$. -/
theorem isBigOInProb_log_one_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {R : ℕ → Ω → ℝ} {u : ℕ → ℝ} (hR_little : IsLittleOInProb μ R (fun _ ↦ 1))
    (hR_big : IsBigOInProb μ R u) : IsBigOInProb μ (fun n ω ↦ Real.log (1 + R n ω)) u := by
  rw [isBigOInProb_iff]
  intro ε hε
  obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp hR_big (ε / 2) (half_pos hε)
  have h_ev : ∀ᶠ n in Filter.atTop, μ.real {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} ≤ ε / 2 :=
    ((isLittleOInProb_iff _ _ _).mp hR_little (1 / 2) (by norm_num)).eventually
      (ge_mem_nhds (half_pos hε))
  refine ⟨2 * M, by linarith, (hMe.and h_ev).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
  have hsub : {ω | (2 * M) * |u n| < |Real.log (1 + R n ω)|} ⊆
      {ω | M * |u n| < |R n ω|} ∪ {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} := by
    intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, abs_one, mul_one] at hω ⊢
    by_cases hhalf : (1 / 2 : ℝ) < |R n ω|
    · exact Or.inr hhalf
    · push Not at hhalf; left; linarith [abs_log_one_add_le_two_mul_abs hhalf]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add hn₁ hn₂).trans_eq (add_halves ε))

private noncomputable def logOneAddSecant (x : ℝ) : ℝ :=
  if |x| ≤ 1 / 2 then (if x = 0 then 0 else Real.log (1 + x) / x) else 0

private theorem abs_logOneAddSecant_le_two (x : ℝ) : |logOneAddSecant x| ≤ 2 := by
  dsimp [logOneAddSecant]; split_ifs with h1 h2
  · norm_num
  · rw [abs_div, div_le_iff₀ (abs_pos.mpr h2)]; exact abs_log_one_add_le_two_mul_abs h1
  · norm_num

private theorem logOneAddSecant_mul_self {x : ℝ} (hx : |x| ≤ 1 / 2) :
    logOneAddSecant x * x = Real.log (1 + x) := by
  dsimp [logOneAddSecant]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h]
  split_ifs with h0
  · simp [h0]
  · exact div_mul_cancel₀ _ h0

/-- Exact decomposition of $\log(1 + (U_n + V_n)) / \log(d_n)$ into an
$O_{\mathbb{P}}(u_n / \log(d_n))$ component and an $o_{\mathbb{P}}(v_n / \log(d_n))$ component
whenever $U_n = O_{\mathbb{P}}(u_n)$, $V_n = o_{\mathbb{P}}(v_n)$, and $U_n + V_n =
o_{\mathbb{P}}(1)$. -/
theorem isBigOInProb_add_isLittleOInProb_log_one_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : ℕ → Ω → ℝ} {u v : ℕ → ℝ} {d : ℕ → ℕ} (hd : ∀ n, 1 < d n)
    (hU : IsBigOInProb μ U u) (hV : IsLittleOInProb μ V v)
    (hR_little : IsLittleOInProb μ (fun n ω ↦ U n ω + V n ω) (fun _ ↦ 1)) :
    ∃ U' V' : ℕ → Ω → ℝ,
      (∀ n ω, Real.log (1 + (U n ω + V n ω)) / Real.log (d n : ℝ) = U' n ω + V' n ω) ∧
      IsBigOInProb μ U' (fun n ↦ u n / Real.log (d n : ℝ)) ∧
      IsLittleOInProb μ V' (fun n ↦ v n / Real.log (d n : ℝ)) := by
  let R : ℕ → Ω → ℝ := fun n ω ↦ U n ω + V n ω
  let U' : ℕ → Ω → ℝ := fun n ω ↦
    if |R n ω| ≤ 1 / 2 then (logOneAddSecant (R n ω) * U n ω) / Real.log (d n : ℝ)
    else Real.log (1 + R n ω) / Real.log (d n : ℝ)
  let V' : ℕ → Ω → ℝ := fun n ω ↦ (logOneAddSecant (R n ω) * V n ω) / Real.log (d n : ℝ)
  refine ⟨U', V', ?_, ?_, ?_⟩
  · intro n ω; dsimp [U', V']
    by_cases hR : |R n ω| ≤ 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hR h, ← add_div, ← mul_add]
      have h_mul := logOneAddSecant_mul_self hR; dsimp [R] at h_mul; rw [h_mul]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hR]
      have hsec0 : logOneAddSecant (R n ω) = 0 := by
        dsimp [logOneAddSecant]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hR
      simp [hsec0, R]
  · rw [isBigOInProb_iff]
    intro ε hε
    obtain ⟨M, hM, hMe⟩ := (isBigOInProb_iff _ _ _).mp hU (ε / 2) (half_pos hε)
    have h_ev : ∀ᶠ n in Filter.atTop,
        μ.real {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} ≤ ε / 2 :=
      ((isLittleOInProb_iff _ _ _).mp hR_little (1 / 2) (by norm_num)).eventually
        (ge_mem_nhds (half_pos hε))
    refine ⟨2 * M, by linarith, (hMe.and h_ev).mono fun n ⟨hn₁, hn₂⟩ ↦ ?_⟩
    have hlogd : 0 < Real.log (d n : ℝ) := Real.log_pos (by exact_mod_cast hd n)
    have hsub : {ω | (2 * M) * |u n / Real.log (d n : ℝ)| < |U' n ω|} ⊆
        {ω | M * |u n| < |U n ω|} ∪ {ω | (1 / 2 : ℝ) * |(1 : ℝ)| < |R n ω|} := by
      intro ω hω; simp only [Set.mem_ofPred_eq, Set.mem_union, abs_one, mul_one] at hω ⊢
      by_cases hhalf : (1 / 2 : ℝ) < |R n ω|
      · exact Or.inr hhalf
      · push Not at hhalf; left; dsimp [U'] at hω
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hhalf h, abs_div, abs_div, abs_of_pos hlogd,
          mul_div_assoc', div_lt_div_iff_of_pos_right hlogd, abs_mul] at hω
        have := mul_le_mul_of_nonneg_right (abs_logOneAddSecant_le_two (R n ω))
          (abs_nonneg (U n ω))
        linarith
    exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
      ((add_le_add hn₁ hn₂).trans_eq (add_halves ε))
  · rw [isLittleOInProb_iff]
    intro δ hδ
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
      ((isLittleOInProb_iff _ _ _).mp hV (δ / 2) (half_pos hδ))
    have hlogd : 0 < Real.log (d n : ℝ) := Real.log_pos (by exact_mod_cast hd n)
    refine measureReal_mono fun ω hω ↦ ?_
    simp only [Set.mem_ofPred_eq] at hω ⊢; dsimp [V'] at hω
    rw [abs_div, abs_div, abs_of_pos hlogd, mul_div_assoc',
      div_lt_div_iff_of_pos_right hlogd, abs_mul] at hω
    have := mul_le_mul_of_nonneg_right (abs_logOneAddSecant_le_two (R n ω)) (abs_nonneg (V n ω))
    linarith

/-- If $U_n - 1 = o_{\mathbb{P}}(1)$, then $\sqrt{U_n} - 1 = o_{\mathbb{P}}(1)$. -/
theorem IsLittleOInProb.sqrt_sub_one {μ : Measure Ω} [IsFiniteMeasure μ] {U : ℕ → Ω → ℝ}
    (hU : IsLittleOInProb μ (fun n ω ↦ U n ω - 1) (fun _ ↦ 1)) :
    IsLittleOInProb μ (fun n ω ↦ Real.sqrt (U n ω) - 1) (fun _ ↦ 1) := by
  rw [isLittleOInProb_iff]
  intro δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    ((isLittleOInProb_iff _ _ _).mp hU (min 1 δ) (lt_min zero_lt_one hδ))
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra! hle
  have hle1 : |U n ω - 1| ≤ 1 := hle.trans (min_le_left 1 δ)
  have hleδ : |U n ω - 1| ≤ δ := hle.trans (min_le_right 1 δ)
  have hU_nonneg : 0 ≤ U n ω := by linarith [(abs_le.1 hle1).1]
  have hprod : (Real.sqrt (U n ω) - 1) * (Real.sqrt (U n ω) + 1) = U n ω - 1 := by
    rw [show (Real.sqrt (U n ω) - 1) * (Real.sqrt (U n ω) + 1) =
        Real.sqrt (U n ω) ^ 2 - 1 by ring, Real.sq_sqrt hU_nonneg]
  have hpos : 1 ≤ Real.sqrt (U n ω) + 1 := by linarith [Real.sqrt_nonneg (U n ω)]
  have habs : |Real.sqrt (U n ω) - 1| ≤ |U n ω - 1| := by
    calc |Real.sqrt (U n ω) - 1|
        ≤ |Real.sqrt (U n ω) - 1| * |Real.sqrt (U n ω) + 1| := by
          simpa [abs_of_pos (by linarith : 0 < Real.sqrt (U n ω) + 1)] using
            mul_le_mul_of_nonneg_left hpos (abs_nonneg (Real.sqrt (U n ω) - 1))
      _ = |U n ω - 1| := by rw [← abs_mul, hprod]
  linarith

/-- If $Z_n - 1 = o_{\mathbb{P}}(1)$, then $1 / Z_n - 1 = o_{\mathbb{P}}(1)$. -/
theorem IsLittleOInProb.inv_sub_one {μ : Measure Ω} [IsFiniteMeasure μ] {Z : ℕ → Ω → ℝ}
    (hZ : IsLittleOInProb μ (fun n ω ↦ Z n ω - 1) (fun _ ↦ 1)) :
    IsLittleOInProb μ (fun n ω ↦ 1 / Z n ω - 1) (fun _ ↦ 1) := by
  rw [isLittleOInProb_iff]
  intro δ hδ
  refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono fun ω hω ↦ ?_)
    ((isLittleOInProb_iff _ _ _).mp hZ (min (1 / 2) (δ / 2)) (lt_min (by positivity) (half_pos hδ)))
  simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
  by_contra! hle
  have hle1 : |Z n ω - 1| ≤ 1 / 2 := hle.trans (min_le_left _ _)
  have hle2 : |Z n ω - 1| ≤ δ / 2 := hle.trans (min_le_right _ _)
  have hZ_pos : 0 < Z n ω := by linarith [(abs_le.1 hle1).1]
  have hdiff : 1 / Z n ω - 1 = -(Z n ω - 1) / Z n ω := by field_simp [hZ_pos.ne']; ring
  have habs : |1 / Z n ω - 1| ≤ 2 * |Z n ω - 1| := by
    rw [hdiff, abs_div, abs_neg, abs_of_pos hZ_pos, div_le_iff₀ hZ_pos]
    nlinarith [(abs_le.1 hle1).1, abs_nonneg (Z n ω - 1)]
  linarith

/-- Square-root ratio consistency under the identifiability relation $g_1 / a = g_2 / b$. -/
theorem isLittleOInProb_sqrt_ratio_of_ic {μ : Measure Ω} [IsFiniteMeasure μ]
    {X Y : ℕ → Ω → ℝ} {g1 g2 a b : ℕ → ℝ}
    (hg1 : ∀ n, 0 < g1 n) (hg2 : ∀ n, 0 < g2 n)
    (ha : ∀ n, 0 < a n) (hb : ∀ n, 0 < b n)
    (hic : ∀ n, g1 n / a n = g2 n / b n)
    (hX : IsLittleOInProb μ (fun n ω ↦ X n ω / (g1 n * g2 n) - 1) (fun _ ↦ 1))
    (hY : IsLittleOInProb μ (fun n ω ↦ Y n ω / (g1 n * g2 n) - 1) (fun _ ↦ 1)) :
    IsLittleOInProb μ
      (fun n ω ↦ Real.sqrt (((X n ω + Y n ω) / 2) * (a n / b n)) / g1 n - 1)
      (fun _ ↦ 1) := by
  have havg : IsLittleOInProb μ
      (fun n ω ↦ ((X n ω + Y n ω) / 2) / (g1 n * g2 n) - 1) (fun _ ↦ 1) := by
    refine ((hX.add hY).const_mul (1 / 2 : ℝ)).mono_bound (Eventually.of_forall fun n ω ↦ ?_)
    ring_nf; exact le_rfl
  refine havg.sqrt_sub_one.mono_bound (Eventually.of_forall fun n ω ↦ ?_)
  have hg1_pos := hg1 n; have hg2_pos := hg2 n; have ha_pos := ha n; have hb_pos := hb n
  have hcross : g1 n * b n = g2 n * a n := (div_eq_div_iff ha_pos.ne' hb_pos.ne').1 (hic n)
  have hratio : a n / b n / (g1 n) ^ 2 = 1 / (g1 n * g2 n) := by
    rw [div_div, div_eq_div_iff (mul_ne_zero hb_pos.ne' (pow_ne_zero 2 hg1_pos.ne'))
      (mul_ne_zero hg1_pos.ne' hg2_pos.ne')]
    nlinarith [hcross]
  have h_eq : Real.sqrt (((X n ω + Y n ω) / 2) * (a n / b n)) / g1 n =
      Real.sqrt (((X n ω + Y n ω) / 2) / (g1 n * g2 n)) := by
    rw [show Real.sqrt (((X n ω + Y n ω) / 2) * (a n / b n)) / g1 n =
        Real.sqrt (((X n ω + Y n ω) / 2) * (a n / b n)) / Real.sqrt (g1 n ^ 2) by
      rw [Real.sqrt_sq hg1_pos.le], ← Real.sqrt_div' _ (sq_nonneg (g1 n))]
    congr 1
    calc ((X n ω + Y n ω) / 2) * (a n / b n) / g1 n ^ 2
        = ((X n ω + Y n ω) / 2) * (a n / b n / g1 n ^ 2) := by ring
      _ = ((X n ω + Y n ω) / 2) / (g1 n * g2 n) := by rw [hratio]; ring
  rw [h_eq]

/-- Exact decomposition of $\sqrt{1 + (U_n + V_n)} - 1$ into an $O_{\mathbb{P}}(u_n)$ component
and an $o_{\mathbb{P}}(v_n)$ component when $U_n + V_n = o_{\mathbb{P}}(1)$. -/
theorem isBigOInProb_add_isLittleOInProb_sqrt_one_add {μ : Measure Ω} [IsFiniteMeasure μ]
    {U V : ℕ → Ω → ℝ} {u v : ℕ → ℝ}
    (hU : IsBigOInProb μ U u) (hV : IsLittleOInProb μ V v)
    (hR_little : IsLittleOInProb μ (fun n ω ↦ U n ω + V n ω) (fun _ ↦ 1)) :
    ∃ U' V' : ℕ → Ω → ℝ,
      (∀ n ω, Real.sqrt (1 + (U n ω + V n ω)) - 1 = U' n ω + V' n ω) ∧
      IsBigOInProb μ U' u ∧
      IsLittleOInProb μ V' v := by
  let R : ℕ → Ω → ℝ := fun n ω ↦ U n ω + V n ω
  let sec : ℕ → Ω → ℝ := fun n ω ↦
    if |R n ω| ≤ 3 / 4 then 1 / (Real.sqrt (1 + R n ω) + 1) else 0
  have hsec_le (n : ℕ) (ω : Ω) : |sec n ω| ≤ 1 := by
    dsimp [sec]; split_ifs with h
    · have hden : 1 ≤ Real.sqrt (1 + R n ω) + 1 := by linarith [Real.sqrt_nonneg (1 + R n ω)]
      rw [abs_of_pos (one_div_pos.mpr (by linarith))]
      exact div_le_one_of_le₀ hden (by positivity)
    · simp
  let U' : ℕ → Ω → ℝ := fun n ω ↦
    if |R n ω| ≤ 3 / 4 then sec n ω * U n ω else Real.sqrt (1 + R n ω) - 1
  let V' : ℕ → Ω → ℝ := fun n ω ↦ sec n ω * V n ω
  refine ⟨U', V', ?_, ?_, ?_⟩
  · intro n ω; dsimp [U', V']
    by_cases h : |R n ω| ≤ 3 / 4
    · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, ← mul_add]
      dsimp [sec]; rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc]
      have hpos : 0 ≤ 1 + R n ω := by linarith [(abs_le.mp h).1]
      have hden : Real.sqrt (1 + R n ω) + 1 ≠ 0 := by linarith [Real.sqrt_nonneg (1 + R n ω)]
      have hsq : (Real.sqrt (1 + R n ω) - 1) * (Real.sqrt (1 + R n ω) + 1) = R n ω := by
        calc (Real.sqrt (1 + R n ω) - 1) * (Real.sqrt (1 + R n ω) + 1)
            = Real.sqrt (1 + R n ω) ^ 2 - 1 := by ring
          _ = R n ω := by rw [Real.sq_sqrt hpos]; ring
      dsimp [R] at hsq ⊢; field_simp [hden]; linarith
    · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]
      dsimp [sec, R]; rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc h]; simp
  · refine (hU.of_le (X := fun n ω ↦ sec n ω * U n ω) zero_le_one
        (Eventually.of_forall fun n ω ↦ ?_)).of_tendsto_measure_ne_zero ?_
    · rw [abs_mul, one_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hsec_le n ω)
    · refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_)
        ((isLittleOInProb_iff _ _ _).mp hR_little (3 / 4) (by norm_num))
      refine measureReal_mono fun ω hω ↦ ?_
      simp only [Set.mem_ofPred_eq, abs_one, mul_one] at hω ⊢
      by_contra! hh
      dsimp [U'] at hω
      exact hω (ite_eq_left_iff.mpr fun hc ↦ absurd hh hc)
  · refine hV.of_le zero_le_one (Eventually.of_forall fun n ω ↦ ?_)
    dsimp [V']; rw [abs_mul, one_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hsec_le n ω)

end Perturbation

/-! ### Section 2: Diagonal Loading Square Roots, Realized Strengths, and Operator-Norm Bounds -/

/-- The diagonal square-root matrix $\mathbf{D}^{1/2} = \mathrm{diag}(\sqrt{d_{11}}, \dots,
\sqrt{d_{rr}})$. -/
noncomputable def diagSqrt {ι : Type*} [DecidableEq ι] (d_diag : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun j ↦ Real.sqrt (d_diag j))

/-- Definitional unfolding of `diagSqrt`. -/
theorem diagSqrt_def {ι : Type*} [DecidableEq ι] (d_diag : ι → ℝ) :
    diagSqrt d_diag = Matrix.diagonal (fun j ↦ Real.sqrt (d_diag j)) := by rfl

@[simp, grind =]
theorem diagSqrt_apply {ι : Type*} [DecidableEq ι] (d_diag : ι → ℝ) (i j : ι) :
    diagSqrt d_diag i j = if i = j then Real.sqrt (d_diag i) else 0 :=
  Matrix.diagonal_apply _ i j

@[simp]
theorem diagSqrt_transpose {ι : Type*} [DecidableEq ι] (d_diag : ι → ℝ) :
    (diagSqrt d_diag)ᵀ = diagSqrt d_diag :=
  Matrix.diagonal_transpose _

/-- When $d_{jj} \ge 0$, $\mathbf{D}^{1/2} \mathbf{D}^{1/2} = \mathbf{D}$. -/
theorem diagSqrt_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] {d_diag : ι → ℝ}
    (hd : ∀ j, 0 ≤ d_diag j) : diagSqrt d_diag * diagSqrt d_diag = Matrix.diagonal d_diag := by
  rw [diagSqrt, Matrix.diagonal_mul_diagonal]; congr 1; ext j; exact Real.mul_self_sqrt (hd j)

/-- Transpose preserves the Euclidean operator norm on real matrices. -/
theorem l2_opNorm_transpose {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] (A : Matrix m n ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

/-- A matrix with orthonormal columns ($\mathbf{Q}^\top \mathbf{Q} = \mathbf{I}$) has Euclidean
operator norm at most $1$, as does its transpose. -/
theorem l2_opNorm_of_orthonormalCols {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {Q : Matrix m n ℝ} (hQ : Qᵀ * Q = 1) :
    ‖Q‖ ≤ 1 ∧ ‖Qᵀ‖ ≤ 1 := by
  have hconj : Qᴴ * Q = 1 := by rwa [Matrix.conjTranspose_eq_transpose_of_trivial]
  have hsq : ‖Q‖ * ‖Q‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self Q, hconj]; exact Matrix.l2_opNorm_one_le
  have hQ_le : ‖Q‖ ≤ 1 := by nlinarith [norm_nonneg Q]
  exact ⟨hQ_le, by rw [l2_opNorm_transpose]; exact hQ_le⟩

/-- Subspace alignment operator-norm bound: when $\hat{\mathbf{Q}}^\top \hat{\mathbf{Q}} =
\mathbf{I}$, $\|\hat{\mathbf{Q}}^\top \mathbf{Q} - \mathbf{I}\| \le
\|\hat{\mathbf{Q}} - \mathbf{Q}\|$. -/
theorem l2_opNorm_sub_one_le {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] {Q_hat Q : Matrix m n ℝ} (hQ_hat : Q_hatᵀ * Q_hat = 1) :
    ‖Q_hatᵀ * Q - 1‖ ≤ ‖Q_hat - Q‖ := by
  classical
  rw [show Q_hatᵀ * Q - 1 = Q_hatᵀ * (Q - Q_hat) by rw [Matrix.mul_sub, hQ_hat]]
  calc ‖Q_hatᵀ * (Q - Q_hat)‖ ≤ ‖Q_hatᵀ‖ * ‖Q - Q_hat‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ 1 * ‖Q - Q_hat‖ :=
        mul_le_mul_of_nonneg_right (l2_opNorm_of_orthonormalCols hQ_hat).2 (norm_nonneg _)
    _ = ‖Q_hat - Q‖ := by rw [one_mul, norm_sub_rev]

/-- When $d_{jj} \ge 0$, $\|\mathbf{D}^{1/2}\|^2 = \|\mathbf{D}\|$ in the Euclidean operator
norm. -/
theorem l2_opNorm_diagSqrt_sq {ι : Type*} [Fintype ι] [DecidableEq ι] {d_diag : ι → ℝ}
    (hd : ∀ j, 0 ≤ d_diag j) :
    ‖diagSqrt d_diag‖ * ‖diagSqrt d_diag‖ = ‖Matrix.diagonal d_diag‖ := by
  have hconj : (diagSqrt d_diag)ᴴ = diagSqrt d_diag := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, diagSqrt_transpose]
  rw [← Matrix.l2_opNorm_conjTranspose_mul_self (diagSqrt d_diag), hconj, diagSqrt_mul_self hd]

/-- Euclidean operator-norm bound for a nonnegative diagonal matrix. -/
theorem l2_opNorm_diagonal_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_diag : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd0 : ∀ j, 0 ≤ d_diag j)
    (hdB : ∀ j, d_diag j ≤ B) : ‖Matrix.diagonal d_diag‖ ≤ B := by
  rw [Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hB).2 fun j ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hd0 j)]
  exact hdB j

/-- Euclidean operator-norm bound for `diagSqrt`. -/
theorem l2_opNorm_diagSqrt_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d_diag : ι → ℝ} {B : ℝ} (hB : 0 ≤ B) (hd0 : ∀ j, 0 ≤ d_diag j)
    (hdB : ∀ j, d_diag j ≤ B) :
    ‖diagSqrt d_diag‖ ≤ Real.sqrt B := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact (l2_opNorm_diagSqrt_sq hd0).trans_le (l2_opNorm_diagonal_le hB hd0 hdB)

/-- Euclidean operator norm of a real matrix is bounded by the $\ell^1$ sum of its entries. -/
theorem l2_opNorm_le_sum_abs {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) : ‖A‖ ≤ ∑ i : m, ∑ j : n, |A i j| := by
  classical
  let E (i : m) (j : n) : Matrix m n ℝ :=
    Matrix.of fun x y ↦ if x = i ∧ y = j then 1 else 0
  have hsingle (i : m) (j : n) : ‖E i j‖ ≤ 1 := by
    have hprod : (E i j)ᴴ * E i j =
        Matrix.diagonal (fun k : n ↦ if k = j then (1 : ℝ) else 0) := by
      ext k l
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      simp only [E, Matrix.conjTranspose_apply, star_trivial, Matrix.of_apply]
      by_cases hkl : k = l
      · subst hkl
        by_cases hkj : k = j
        · subst hkj
          rw [Fintype.sum_eq_single i]
          · simp
          · intro x hxi; simp [hxi]
        · simp [hkj]
      · simp only [hkl, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        by_cases hkj : k = j
        · subst hkj; simp [Ne.symm hkl]
        · simp [hkj]
    have hsq : ‖E i j‖ * ‖E i j‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, hprod]
      exact l2_opNorm_diagonal_le zero_le_one (fun k ↦ by split_ifs <;> norm_num)
        (fun k ↦ by split_ifs <;> norm_num)
    nlinarith [norm_nonneg (E i j)]
  have h_eq : A = ∑ i : m, ∑ j : n, A i j • E i j := by
    ext i₀ j₀
    simp only [E, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply]
    rw [Fintype.sum_eq_single i₀]
    · rw [Fintype.sum_eq_single j₀]
      · simp
      · intro j hj; simp [Ne.symm hj]
    · intro i hi
      exact Finset.sum_eq_zero fun j _ ↦ by simp [Ne.symm hi]
  conv_lhs => rw [h_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hsingle i j)

/-- For a square matrix $B \in \mathbb{R}^{r \times r}$ satisfying $|B_{ij}| \le (B_{ii} + B_{jj}) /
2$ (such as any nonnegative-weighted sample Gram matrix), $\|B\| \le r \cdot \mathrm{tr}(B)$. -/
theorem l2_opNorm_le_card_mul_trace_of_symm_diag_dom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (hdom : ∀ i j : ι, |B i j| ≤ (B i i + B j j) / 2) :
    ‖B‖ ≤ (Fintype.card ι : ℝ) * B.trace := by
  refine (l2_opNorm_le_sum_abs B).trans ?_
  calc ∑ i : ι, ∑ j : ι, |B i j|
      ≤ ∑ i : ι, ∑ j : ι, (B i i + B j j) / 2 :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hdom i j
    _ = (Fintype.card ι : ℝ) * B.trace := by
        simp_rw [add_div, Finset.sum_add_distrib, ← Finset.sum_div]
        rw [Finset.sum_comm (f := fun i j : ι ↦ B j j)]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Matrix.trace, Matrix.diag,
          ← Finset.mul_sum]
        ring

/-- Realized factor strength $\tilde{\alpha}_j = \log(d_{jj}) / \log(d)$. -/
noncomputable def realizedFactorStrength (d : ℕ) (d_jj : ℝ) : ℝ :=
  Real.log d_jj / Real.log (d : ℝ)

/-- Definitional unfolding of `realizedFactorStrength`. -/
theorem realizedFactorStrength_def (d : ℕ) (d_jj : ℝ) :
    realizedFactorStrength d d_jj = Real.log d_jj / Real.log (d : ℝ) := by rfl

/-- If $d_{jj} = C d^\alpha$ with $d > 1$ and $C > 0$, then
$\tilde{\alpha} = \alpha + \log(C) / \log(d)$. -/
theorem realizedFactorStrength_eq_add_log_div {d : ℕ} {C α d_jj : ℝ}
    (hd : 1 < d) (hC : 0 < C) (hd_jj : d_jj = C * (d : ℝ) ^ α) :
    realizedFactorStrength d d_jj = α + Real.log C / Real.log (d : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hlog_ne : Real.log (d : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hd)).ne'
  rw [realizedFactorStrength, hd_jj, Real.log_mul hC.ne' (Real.rpow_pos_of_pos hd_pos α).ne',
    Real.log_rpow hd_pos, add_div, mul_div_cancel_right₀ _ hlog_ne, add_comm]

/-- In the identifiable case $C = 1$ ($d_{jj} = d^\alpha$), $\tilde{\alpha} = \alpha$. -/
@[simp]
theorem realizedFactorStrength_eq_self_of_C_eq_one {d : ℕ} (hd : 1 < d) (α : ℝ) :
    realizedFactorStrength d ((d : ℝ) ^ α) = α := by
  simpa using realizedFactorStrength_eq_add_log_div hd one_pos (one_mul ((d : ℝ) ^ α)).symm

/-- Factor strength $\alpha_j = 1 - 2 \zeta_j$ induced by the simulation loading decay parameter
$\zeta_j \in [0, 1/2]$ when $\mathbf{A} = \mathbf{B} \mathbf{R}$ with $R_{jj} = d^{-\zeta_j}$. -/
def simStrengthFromZeta (ζ : ℝ) : ℝ := 1 - 2 * ζ

/-- Definitional unfolding of `simStrengthFromZeta`. -/
theorem simStrengthFromZeta_def (ζ : ℝ) : simStrengthFromZeta ζ = 1 - 2 * ζ := by rfl

end Papers.arxiv_2405_07294

end

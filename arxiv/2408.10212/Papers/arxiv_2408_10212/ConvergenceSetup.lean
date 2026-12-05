module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Narendra Kumar, Lok Nath Kannaujiya, and Amit K. Verma, "Uniform Haar Wavelet Solutions for
Fractional Regular beta-Singular BVPs Modeling Human Head Heat Conduction under Febrifuge Effects",
arXiv:2408.10212 (v1), https://arxiv.org/abs/2408.10212. Original paper copyright (c) 2024 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2408_10212.Method

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Convergence Setup, Sharp Power-Difference Bounds, and Counterexamples

Formalizes the first part of Section 4.1 (`\label{P3_lemma4_2}`, `\eqref{P3_4_1_1}`) of Kumar,
Kannaujiya, and Verma (`arXiv:2408.10212v1`):

- **Lemma 4.1**: counterexamples to the stated inequality
  $r^\alpha - s^\alpha \le (r - s)^\alpha$ for $1 < \alpha \le 2$ (`lemma4_1_counterexample`,
  `lemma4_1_proof_min_counterexample`), together with the sharp repaired bounds for $\alpha \ge 1$
  (`sub_rpow_le_rpow_sub_rpow_of_one_le`) and $0 < \alpha \le 1$
  (`rpow_sub_rpow_le_sub_rpow_of_le_one`).
- **Convergence definitions**: exact Haar coefficients (`exactHaarCoeffs`), truncation error
  (`haarError`), $L^2([0, 1])$ norm (`l2Norm01`), repaired error bound (`convBound`), and
  unmodified paper bound (`convBoundPaper`).
- **Theorem 4.2 counterexamples** (`\eqref{P3_4_1_1}`): `theorem4_2_k_arbitrary_counterexample`,
  `theorem4_2_order_shift_counterexample`, and `theorem4_2_signed_cd_counterexample`.

## Main declarations

- `Papers.arxiv_2408_10212.lemma4_1_counterexample`,
  `Papers.arxiv_2408_10212.lemma4_1_proof_min_counterexample`,
  `Papers.arxiv_2408_10212.sub_rpow_le_rpow_sub_rpow_of_one_le`,
  `Papers.arxiv_2408_10212.rpow_sub_rpow_le_sub_rpow_of_le_one`
- `Papers.arxiv_2408_10212.exactHaarCoeffs`, `Papers.arxiv_2408_10212.haarError`,
  `Papers.arxiv_2408_10212.l2Norm01`, `Papers.arxiv_2408_10212.convBound`,
  `Papers.arxiv_2408_10212.convBoundPaper`
- `Papers.arxiv_2408_10212.theorem4_2_k_arbitrary_counterexample`,
  `Papers.arxiv_2408_10212.theorem4_2_order_shift_counterexample`,
  `Papers.arxiv_2408_10212.theorem4_2_signed_cd_counterexample`

## Source correspondence

- `LN3.tex`: Section 4.1 (`\label{P3_lemma4_2}`,
  `\eqref{P3_4_1_1}`)

## Formalization Notes

- Lemma `\ref{P3_lemma4_2}`: the stated inequality $r^\alpha - s^\alpha \le (r - s)^\alpha$ for
  $1 < \alpha \le 2$ fails (e.g. $r = 2, s = 1, \alpha = 2$ gives $3 \le 1$), because
  $\min_{x \in [0, 1]} ((1 - x)^\alpha + x^\alpha) = 2^{1 - \alpha} < 1$ rather than $1$; the
  sharp inequalities are $(r - s)^\alpha \le r^\alpha - s^\alpha$ for $\alpha \ge 1, 0 \le s \le r$
  and $r^\alpha - s^\alpha \le (r - s)^\alpha$ for $0 < \alpha \le 1, 0 \le s \le r$.
- Theorem 4.2 (`\eqref{P3_4_1_1}`): (1) $k$ cannot be an arbitrary positive real (must satisfy
  $k \ge 2 / \Gamma(\alpha + 1)$); (2) bounding $|D^{\alpha + 1} y| \le \varepsilon$ alone fails
  without $\alpha = 2$ or $y_{[0, 1]}''(0) = 0$; (3) the boundary term requires
  $|\mathbf{c}| / (2 |\mathbf{d}|)$ with $\mathbf{d} \neq 0$ rather than signed
  $\mathbf{c} / (2 \mathbf{d})$.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped BigOperators Topology

namespace Papers.arxiv_2408_10212

/-! ### Power-Difference Inequalities -/

/-- Counterexample to the reversed power-difference inequality for $1 < \alpha \le 2$: at
$r = 2$, $s = 1$, $\alpha = 2$, $r^\alpha - s^\alpha \le (r - s)^\alpha$ fails ($3 \not\le 1$). -/
theorem lemma4_1_counterexample :
    ∃ r s α : ℝ, 0 < r ∧ 0 < s ∧ s < r ∧ 1 < α ∧ α ≤ 2 ∧
      ¬ (r ^ α - s ^ α ≤ (r - s) ^ α) :=
  ⟨2, 1, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- For $\alpha > 1$, the symmetric value at $x = 1/2$ satisfies
$(1 - 1/2)^\alpha + (1/2)^\alpha < 1$, refuting $\min_{x \in [0, 1]} ((1 - x)^\alpha + x^\alpha) =
1$. -/
theorem lemma4_1_proof_min_counterexample {α : ℝ} (hα : 1 < α) :
    (1 - (1 / 2 : ℝ)) ^ α + (1 / 2 : ℝ) ^ α < 1 := by
  have hhalf : (1 - (1 / 2 : ℝ)) ^ α + (1 / 2 : ℝ) ^ α = 2 * (1 / 2 : ℝ) ^ α := by ring_nf
  have hlt : (1 / 2 : ℝ) ^ α < (1 / 2 : ℝ) ^ (1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) hα
  rw [Real.rpow_one] at hlt
  rw [hhalf]
  linarith

/-- Sharp power-difference inequality for $\alpha \ge 1$ and $0 \le s \le r$:
$(r - s)^\alpha \le r^\alpha - s^\alpha$. -/
theorem sub_rpow_le_rpow_sub_rpow_of_one_le {r s α : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hα : 1 ≤ α) : (r - s) ^ α ≤ r ^ α - s ^ α := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have : s = 0 := le_antisymm hsr hs
    subst this
    have hα0 : α ≠ 0 := by linarith
    simp [Real.zero_rpow hα0]
  · have hle_one : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ^ α ≤ u := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · rw [Real.zero_rpow (by linarith)]
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hα
    have h1 := hle_one ((r - s) / r) (div_nonneg (sub_nonneg.mpr hsr) hr_pos.le)
      (div_le_one_of_le₀ (by linarith) hr_pos.le)
    have h2 := hle_one (s / r) (div_nonneg hs hr_pos.le) (div_le_one_of_le₀ hsr hr_pos.le)
    have hsum : ((r - s) / r) ^ α + (s / r) ^ α ≤ 1 := by
      have : (r - s) / r + s / r = 1 := by field_simp [hr_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hr_pos.le α)
    rw [one_mul, add_mul, Real.div_rpow (sub_nonneg.mpr hsr) hr_pos.le,
      Real.div_rpow hs hr_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_pos α).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_pos α).ne'] at hmul
    linarith

/-- Sharp power-difference inequality in the concave regime $0 < \alpha \le 1$ and
$0 \le s \le r$: $r^\alpha - s^\alpha \le (r - s)^\alpha$. -/
theorem rpow_sub_rpow_le_sub_rpow_of_le_one {r s α : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (hsr : s ≤ r)
    (hα0 : 0 < α) (hα1 : α ≤ 1) : r ^ α - s ^ α ≤ (r - s) ^ α := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have : s = 0 := le_antisymm hsr hs
    subst this
    simp [Real.zero_rpow hα0.ne']
  · have hge_one : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ α := fun u hu0 hu1 ↦ by
      rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · rw [Real.zero_rpow hα0.ne']
      · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hu_pos hu1 hα1
    have h1 := hge_one ((r - s) / r) (div_nonneg (sub_nonneg.mpr hsr) hr_pos.le)
      (div_le_one_of_le₀ (by linarith) hr_pos.le)
    have h2 := hge_one (s / r) (div_nonneg hs hr_pos.le) (div_le_one_of_le₀ hsr hr_pos.le)
    have hsum : (1 : ℝ) ≤ ((r - s) / r) ^ α + (s / r) ^ α := by
      have : (r - s) / r + s / r = 1 := by field_simp [hr_pos.ne']; ring
      linarith
    have hmul := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hr_pos.le α)
    rw [one_mul, add_mul, Real.div_rpow (sub_nonneg.mpr hsr) hr_pos.le,
      Real.div_rpow hs hr_pos.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_pos α).ne',
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hr_pos α).ne'] at hmul
    linarith

/-! ### Error Functional, $L^2([0, 1])$ Norm, and Convergence Bounds -/

/-- Exact 1D Haar wavelet coefficients of $D^\alpha y$ up to resolution level $J$
(indexing $\varrho = i + 1 \in \{1, \dots, 2 M\}$). -/
noncomputable def exactHaarCoeffs (P : BetaSingularBVP) (J : ℕ) (y : ℝ → ℝ)
    (i : Fin (2 * haarM J)) : ℝ :=
  haarCoeff1D (caputoDerivCeil P.alpha 0 y)
    (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2

theorem exactHaarCoeffs_def (P : BetaSingularBVP) (J : ℕ) (y : ℝ → ℝ)
    (i : Fin (2 * haarM J)) :
    exactHaarCoeffs P J y i =
      haarCoeff1D (caputoDerivCeil P.alpha 0 y)
        (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 := by
  rw [exactHaarCoeffs]

/-- Truncation error $E_M(x) = y(x) - y_M(x)$ between an exact function $y$ and its
`haarApproxSol` projection built from `exactHaarCoeffs`. -/
noncomputable def haarError (P : BetaSingularBVP) (J : ℕ) (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  y x - haarApproxSol P J (exactHaarCoeffs P J y) x

theorem haarError_def (P : BetaSingularBVP) (J : ℕ) (y : ℝ → ℝ) (x : ℝ) :
    haarError P J y x = y x - haarApproxSol P J (exactHaarCoeffs P J y) x := by
  rw [haarError]

/-- $L^2([0, 1])$ norm $\|f\|_2 = \bigl(\int_0^1 f(x)^2 \, \mathrm{d}x\bigr)^{1/2}$. -/
noncomputable def l2Norm01 (f : ℝ → ℝ) : ℝ :=
  Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2)

theorem l2Norm01_def (f : ℝ → ℝ) :
    l2Norm01 f = Real.sqrt (∫ x in (0 : ℝ)..1, (f x) ^ 2) := by
  rw [l2Norm01]

theorem l2Norm01_nonneg (f : ℝ → ℝ) : 0 ≤ l2Norm01 f := by
  rw [l2Norm01_def]
  exact Real.sqrt_nonneg _

/-- Repaired convergence error bound RHS with $|\mathbf{c}| / (2 |\mathbf{d}|)$:
$k \varepsilon \left(\frac{1}{2^{J + 1}}\right)^{\alpha - 1} \left\{
\frac{1}{2^{J + 1}} \frac{1}{2^\alpha - 1} +
\frac{|\mathbf{c}|}{2 |\mathbf{d}|} \frac{1}{2^{\alpha - 1} - 1} \right\}$. -/
noncomputable def convBound (P : BetaSingularBVP) (J : ℕ) (ε k : ℝ) : ℝ :=
  k * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
    ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
      |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)))

theorem convBound_def (P : BetaSingularBVP) (J : ℕ) (ε k : ℝ) :
    convBound P J ε k =
      k * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
        ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
          |P.bcC| / (2 * |P.bcD|) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) := by
  rw [convBound]

/-- Unmodified paper convergence RHS using signed $\mathbf{c} / (2 \mathbf{d})$. -/
noncomputable def convBoundPaper (P : BetaSingularBVP) (J : ℕ) (ε k : ℝ) : ℝ :=
  k * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
    ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
      P.bcC / (2 * P.bcD) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1)))

theorem convBoundPaper_def (P : BetaSingularBVP) (J : ℕ) (ε k : ℝ) :
    convBoundPaper P J ε k =
      k * ε * (1 / (2 : ℝ) ^ (J + 1)) ^ (P.alpha - 1) *
        ((1 / (2 : ℝ) ^ (J + 1)) * (1 / ((2 : ℝ) ^ P.alpha - 1)) +
          P.bcC / (2 * P.bcD) * (1 / ((2 : ℝ) ^ (P.alpha - 1) - 1))) := by
  rw [convBoundPaper]

/-! ### Continuity of `haarApproxSol` and $L^2([0, 1])$ Positivity -/

/-- Continuity on $[0, 1]$ of the uniform Haar wavelet approximate solution `haarApproxSol`. -/
theorem continuousOn_haarApproxSol (P : BetaSingularBVP) (hα : 1 < P.alpha) (J : ℕ)
    (a : Fin (2 * haarM J) → ℝ) :
    ContinuousOn (haarApproxSol P J a) (Set.Icc 0 1) := by
  have hα0 : 0 < P.alpha := by linarith
  have hfun : haarApproxSol P J a = fun x ↦
      (∑ i : Fin (2 * haarM J),
        a i * (riemannLiouvilleIntegral P.alpha 0
          (haar1D (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2) x -
          (P.bcC / P.bcD) * riemannLiouvilleIntegral (P.alpha - 1) 0
            (uniformHaar J (i.1 + 1)) 1 -
          riemannLiouvilleIntegral P.alpha 0 (uniformHaar J (i.1 + 1)) 1)) +
      P.bcA * x + bcOffset P := by
    ext x
    rw [haarApproxSol_def]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show uniformHaar J (i.1 + 1) =
        haar1D (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 from
      funext (uniformHaar_eq_haar1D_toPair (by omega))]
  rw [hfun]
  refine ((continuousOn_finsetSum Finset.univ fun i _ ↦ ?_).add
    (continuousOn_const.mul continuousOn_id)).add continuousOn_const
  refine continuousOn_const.mul
    ((((continuousOn_riemannLiouvilleIntegral_haar1D hα0 _ _).mono
      fun t (ht : t ∈ Set.Icc (0 : ℝ) 1) ↦ Set.mem_Ici.mpr ht.1).sub
        continuousOn_const).sub continuousOn_const)

private lemma pos_l2Norm01_of_ne_zero {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc 0 1))
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1) (hne : f x₀ ≠ 0) :
    0 < l2Norm01 f := by
  rw [l2Norm01_def, Real.sqrt_pos]
  have hf2 : ContinuousOn (fun x ↦ (f x) ^ 2) (Set.Icc 0 1) := hf.pow 2
  have hcontAt : ContinuousAt (fun x ↦ (f x) ^ 2) x₀ :=
    hf2.continuousAt (Icc_mem_nhds hx₀.1 hx₀.2)
  have hpos : 0 < (f x₀) ^ 2 := sq_pos_of_ne_zero hne
  have hmem : {x : ℝ | (f x₀) ^ 2 / 2 < (f x) ^ 2} ∈ 𝓝 x₀ :=
    hcontAt.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  rw [Metric.mem_nhds_iff] at hmem
  obtain ⟨r, hr, hrsub⟩ := hmem
  let δ : ℝ := min (r / 2) (min (x₀ / 2) ((1 - x₀) / 2))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
  let a : ℝ := x₀ - δ
  let b : ℝ := x₀ + δ
  have hδ1 : δ ≤ x₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δ ≤ (1 - x₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [hx₀.1]
  have hb1 : b ≤ 1 := by dsimp only [b]; linarith [hx₀.2]
  have hab : a < b := by dsimp only [a, b]; linarith
  have hint : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 1 :=
    hf2.intervalIntegrable_of_Icc zero_le_one
  have hint_ab : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a b :=
    hint.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hab.le]
                      exact Set.Icc_subset_Icc ha0 hb1)
  have hsplit : ∫ x in (0 : ℝ)..1, (f x) ^ 2 =
      (∫ x in (0 : ℝ)..a, (f x) ^ 2) + (∫ x in a..b, (f x) ^ 2) +
        (∫ x in b..1, (f x) ^ 2) := by
    have h0a : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume 0 a :=
      hint.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le ha0]
                        exact Set.Icc_subset_Icc le_rfl (by linarith))
    have hb1_int : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume b 1 :=
      hint.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le hb1]
                        exact Set.Icc_subset_Icc (by linarith) le_rfl)
    have hab1 : IntervalIntegrable (fun x ↦ (f x) ^ 2) volume a 1 :=
      hint.mono_set (by rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le (by linarith)]
                        exact Set.Icc_subset_Icc ha0 le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals h0a hab1,
      ← intervalIntegral.integral_add_adjacent_intervals hint_ab hb1_int]
    ring
  have h1_nn : 0 ≤ ∫ x in (0 : ℝ)..a, (f x) ^ 2 :=
    intervalIntegral.integral_nonneg ha0 fun _ _ ↦ sq_nonneg _
  have h3_nn : 0 ≤ ∫ x in b..1, (f x) ^ 2 :=
    intervalIntegral.integral_nonneg hb1 fun _ _ ↦ sq_nonneg _
  have h2_pos : 0 < ∫ x in a..b, (f x) ^ 2 := by
    have hlow : ∀ x ∈ Set.Icc a b, (f x₀) ^ 2 / 2 ≤ (f x) ^ 2 := fun x hx ↦ by
      have hdist : dist x x₀ < r := by
        rw [Real.dist_eq, abs_lt]
        have hδr : δ ≤ r / 2 := min_le_left _ _
        exact ⟨by dsimp only [a] at hx; linarith [hx.1], by dsimp only [b] at hx; linarith [hx.2]⟩
      exact (hrsub hdist).le
    have hle := intervalIntegral.integral_mono_on hab.le intervalIntegrable_const hint_ab hlow
    rw [intervalIntegral.integral_const, smul_eq_mul, show b - a = 2 * δ by dsimp only [a, b]; ring]
      at hle
    linarith [mul_pos (by linarith : 0 < 2 * δ) (by linarith : 0 < (f x₀) ^ 2 / 2)]
  linarith

/-! ### Counterexamples to Unqualified Convergence Bounds -/

private lemma caputoDerivCeil_alpha_haarApproxSol_J0 (P : BetaSingularBVP) (hα1 : 1 < P.alpha)
    (hα2 : P.alpha ≤ 2) (a : Fin (2 * haarM 0) → ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    caputoDerivCeil P.alpha 0 (haarApproxSol P 0 a) x =
      a ⟨0, by decide⟩ + a ⟨1, by decide⟩ := by
  have hjumps : ∀ i : Fin (2 * haarM 0),
      x ∉ haar1DJumps (toHaar1DPair (i.1 + 1)).1 (toHaar1DPair (i.1 + 1)).2 := fun i ↦ by
    fin_cases i
    · rw [toHaar1DPair_one]
      rw [haar1DJumps_zero, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hx.1.ne', by linarith [hx.2]⟩
    · rw [toHaar1DPair_two]
      rw [haar1DJumps_succ, Set.mem_insert_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or, not_or]
      norm_num
      exact ⟨hx.1.ne', hx.2.ne, by linarith [hx.2]⟩
  rw [caputoDerivCeil_alpha_haarApproxSol hα1 hα2 0 a hjumps]
  let i0 : Fin (2 * haarM 0) := ⟨0, by decide⟩
  let i1 : Fin (2 * haarM 0) := ⟨1, by decide⟩
  have huniv : (Finset.univ : Finset (Fin (2 * haarM 0))) = {i0, i1} := by
    ext i; fin_cases i <;> simp [i0, i1]
  have hne : i0 ≠ i1 := by decide
  rw [huniv, Finset.sum_pair hne]
  have h1 : uniformHaar 0 1 x = 1 := by
    have hmem : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.le, by linarith [hx.2]⟩
    rw [uniformHaar_one, Set.indicator_of_mem hmem]; rfl
  have h2 : uniformHaar 0 2 x = 1 := by
    rw [uniformHaar_eq_haar1D (by decide : 1 < 2), haarLevel_two, haarShift_two,
      haar1D_succ, dyadicInterval1D_def]
    have hmem : x ∈ Set.Ico ((2 * ((0 : ℕ) : ℤ)) * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 1))
        ((2 * ((0 : ℕ) : ℤ) + 1) * (2 : ℝ) ^ (-((0 : ℕ) : ℤ) - 1)) := by
      norm_num
      exact ⟨hx.1.le, hx.2⟩
    have hnot : x ∉ dyadicInterval1D ((0 : ℕ) + 1 : ℤ) (2 * ((0 : ℕ) : ℤ) + 1) := by
      rw [mem_dyadicInterval1D]
      norm_num
      intro _; linarith [hx.2]
    rw [dyadicInterval1D_def] at hnot
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
      neg_add_rev, Int.reduceNeg] at hmem hnot ⊢
    rw [Set.indicator_of_mem (by simpa using hmem), Set.indicator_of_notMem (by simpa using hnot)]
    simp
  dsimp only [i0, i1]
  rw [show (⟨0, by decide⟩ : Fin (2 * haarM 0)).1 + 1 = 1 by rfl,
    show (⟨1, by decide⟩ : Fin (2 * haarM 0)).1 + 1 = 2 by rfl, h1, h2, mul_one, mul_one]

/-- Counterexample showing $k$ cannot be an arbitrary positive real in the convergence bound:
for the exact solution $y(x) = x^3$ at $(\alpha, \beta) = (2, 1)$ with $\mathbf{c} = 0$,
$\mathbf{d} = 1$, $f(u) = -9 \max(u, 0)^{1/3}$, $\varepsilon = 6$, and $J = 0$, $D^3 y$ is
continuous on $[0, 1]$ and bounded by $\varepsilon$, yet $\|E_1\|_2 > 0$, so `convBoundPaper`
fails for sufficiently small $k > 0$. -/
theorem theorem4_2_k_arbitrary_counterexample :
    ∃ (P : BetaSingularBVP) (y : ℝ → ℝ) (ε : ℝ),
      P.ValidOrders ∧ P.bcD ≠ 0 ∧ ContDiff ℝ 3 y ∧ P.IsSolution y ∧
      ContinuousOn (caputoDerivCeil (P.alpha + 1) 0 y) (Set.Icc 0 1) ∧ 0 < ε ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |caputoDerivCeil (P.alpha + 1) 0 y x| ≤ ε) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv (caputoDerivCeil P.alpha 0 y) x| ≤ ε) ∧
      ∃ k > 0, ¬ (l2Norm01 (haarError P 0 y) ≤ convBoundPaper P 0 ε k) := by
  let P : BetaSingularBVP := ⟨2, 1, 1, fun u ↦ -9 * (max u 0) ^ (1 / 3 : ℝ), 0, 1, 0, 1⟩
  let y : ℝ → ℝ := fun x ↦ x ^ 3
  refine ⟨P, y, 6,
    BetaSingularBVP.validOrders_iff.mpr ⟨by norm_num, le_rfl, zero_lt_one, le_rfl⟩,
    one_ne_zero, contDiff_id.pow 3,
    (BetaSingularBVP.isSolution_iff P y).mpr
      ⟨(BetaSingularBVP.hasBoundaryCond_iff P y).mpr ⟨?_, ?_⟩, fun x hx ↦ ?_⟩,
    ?_, by norm_num, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl, zero_le_one⟩)]
    norm_num [P]
  · simp [P, y]
  · rw [BetaSingularBVP.isEqAt_two_one_iff rfl rfl, isClassicalLaneEmdenEq_def]
    dsimp only [P, y]
    have h1 : deriv (fun t : ℝ ↦ t ^ 3) x = 3 * x ^ 2 := by
      simp
    have h2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) x = 6 * x := by
      rw [iteratedDeriv_pow]; norm_num
    have hx3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx.1.le 3
    have hpow : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.1.le]
      norm_num
    rw [h1, h2, max_eq_left hx3, hpow]
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp [hx0]
    ring
  · have heq : Set.EqOn (caputoDerivCeil (P.alpha + 1) 0 y) (fun _ ↦ (6 : ℝ)) (Set.Icc 0 1) := by
      intro x _
      rw [show P.alpha + 1 = ((3 : ℕ) : ℝ) by norm_num [P], caputoDerivCeil_natCast]
      dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
    exact continuousOn_const.congr heq
  · intro x _
    rw [show P.alpha + 1 = ((3 : ℕ) : ℝ) by norm_num [P], caputoDerivCeil_natCast]
    have hd3 : iteratedDeriv 3 y x = 6 := by
      dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
    rw [hd3]
    norm_num
  · intro x _
    change |deriv (caputoDerivCeil 2 0 y) x| ≤ 6
    rw [show caputoDerivCeil 2 0 y = iteratedDeriv 2 y from funext (caputoDerivCeil_two 0 y),
      ← iteratedDeriv_succ]
    have hd3 : iteratedDeriv 3 y x = 6 := by
      dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
    rw [hd3]
    norm_num
  · have hpos : 0 < l2Norm01 (haarError P 0 y) := by
      have hcont : ContinuousOn (haarError P 0 y) (Set.Icc 0 1) := by
        rw [show haarError P 0 y = fun x ↦ y x - haarApproxSol P 0 (exactHaarCoeffs P 0 y) x from
          funext (haarError_def P 0 y)]
        exact (continuous_id.pow 3).continuousOn.sub
          (continuousOn_haarApproxSol P one_lt_two 0 (exactHaarCoeffs P 0 y))
      have hne : ∃ x₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), haarError P 0 y x₀ ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have heq_on : Set.EqOn y (haarApproxSol P 0 (exactHaarCoeffs P 0 y))
            (Set.Ioo (0 : ℝ) (1 / 2)) := fun x hx ↦
          sub_eq_zero.mp (by simpa only [haarError_def] using hzero x hx)
        have hc1 := caputoDerivCeil_congr (γ := (2 : ℝ)) (a := 0) (b := 1 / 2)
          (x := 1 / 8) (by norm_num) heq_on
        have hc2 := caputoDerivCeil_congr (γ := (2 : ℝ)) (a := 0) (b := 1 / 2)
          (x := 1 / 4) (by norm_num) heq_on
        rw [caputoDerivCeil_alpha_haarApproxSol_J0 P one_lt_two le_rfl _ (by norm_num)] at hc1
        rw [caputoDerivCeil_alpha_haarApproxSol_J0 P one_lt_two le_rfl _ (by norm_num)] at hc2
        have hd1 : caputoDerivCeil 2 0 y (1 / 8) = 6 * (1 / 8 : ℝ) := by
          rw [caputoDerivCeil_two]; dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
        have hd2 : caputoDerivCeil 2 0 y (1 / 4) = 6 * (1 / 4 : ℝ) := by
          rw [caputoDerivCeil_two]; dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
        change caputoDerivCeil 2 0 y (1 / 8) = _ at hc1
        change caputoDerivCeil 2 0 y (1 / 4) = _ at hc2
        linarith [hc1, hc2, hd1, hd2]
      obtain ⟨x₀, hx₀, hne⟩ := hne
      exact pos_l2Norm01_of_ne_zero hcont ⟨hx₀.1, by linarith [hx₀.2]⟩ hne
    have hB : convBoundPaper P 0 6 1 = 1 / 2 := by
      rw [convBoundPaper_def]
      dsimp only [P]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_two,
        zero_div, zero_mul, add_zero]
      norm_num
    refine ⟨l2Norm01 (haarError P 0 y), hpos, ?_⟩
    intro hle
    have hmul : convBoundPaper P 0 6 (l2Norm01 (haarError P 0 y)) =
        l2Norm01 (haarError P 0 y) * convBoundPaper P 0 6 1 := by
      rw [convBoundPaper_def, convBoundPaper_def]; dsimp only [P]; ring
    rw [hmul, hB] at hle
    linarith

/-- Counterexample showing that bounding $|D^{\alpha + 1} y| \le \varepsilon$ alone does not
suffice when $1 < \alpha < 2$ and $y''(0) \neq 0$: for the exact solution $y(x) = x^2$ at
$(\alpha, \beta) = (3/2, 1/2)$ with $f(u) = -\frac{4}{\sqrt{\pi}} \max(u,0)^{1/4} -
\frac{8}{3\sqrt{\pi}} \sqrt{\max(u,0)}$, $D^{5/2} y \equiv 0$ on $[0, 1]$, yet $\|E_1\|_2 > 0$,
refuting the bound for every $k > 0$. -/
theorem theorem4_2_order_shift_counterexample :
    ∃ (P : BetaSingularBVP) (y : ℝ → ℝ),
      P.ValidOrders ∧ P.bcD ≠ 0 ∧ ContDiff ℝ 3 y ∧ P.IsSolution y ∧
      ContinuousOn (caputoDerivCeil (P.alpha + 1) 0 y) (Set.Icc 0 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, caputoDerivCeil (P.alpha + 1) 0 y x = 0) ∧
      ∀ k > 0, ∃ ε > 0,
        (∀ x ∈ Set.Icc (0 : ℝ) 1, |caputoDerivCeil (P.alpha + 1) 0 y x| ≤ ε) ∧
        ¬ (l2Norm01 (haarError P 0 y) ≤ convBoundPaper P 0 ε k) := by
  let P : BetaSingularBVP :=
    ⟨3 / 2, 1 / 2, 1, fun u ↦
      -(4 / Real.sqrt Real.pi) * (max u 0) ^ (1 / 4 : ℝ) -
        (8 / (3 * Real.sqrt Real.pi)) * Real.sqrt (max u 0),
      0, 1, 0, 1⟩
  let y : ℝ → ℝ := fun x ↦ x ^ 2
  have hD3_zero : caputoDerivCeil (5 / 2 : ℝ) 0 y = 0 := funext fun x ↦ by
    rw [caputoDerivCeil_eq_caputoDerivOrder (n := 3) (by norm_num) (by norm_num),
      caputoDerivOrder_def]
    have hd3 : iteratedDeriv 3 y = 0 := funext fun t ↦ by
      dsimp only [y]; rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]; simp
    rw [hd3, riemannLiouvilleIntegral_zero]
    rfl
  refine ⟨P, y,
    BetaSingularBVP.validOrders_iff.mpr ⟨by norm_num, by norm_num, by norm_num, by norm_num⟩,
    one_ne_zero, contDiff_id.pow 2,
    (BetaSingularBVP.isSolution_iff P y).mpr
      ⟨(BetaSingularBVP.hasBoundaryCond_iff P y).mpr ⟨?_, ?_⟩, fun x hx ↦ ?_⟩,
    ?_, ?_, ?_⟩
  · rw [(hasDerivAt_pow 2 (0 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl, zero_le_one⟩)]
    norm_num [P]
  · simp [P, y]
  · rw [BetaSingularBVP.isEqAt_iff]
    dsimp only [P, y]
    have hα : caputoDerivCeil (3 / 2 : ℝ) 0 (fun t : ℝ ↦ t ^ 2) x =
        4 / Real.sqrt Real.pi * x ^ (1 / 2 : ℝ) :=
      (caputoDerivCeil_sq_three_halves_witness hx.1).1
    have hβ : caputoDerivCeil (1 / 2 : ℝ) 0 (fun t : ℝ ↦ t ^ 2) x =
        (8 / (3 * Real.sqrt Real.pi)) * x ^ (3 / 2 : ℝ) := by
      rw [caputoDerivCeil_eq_caputoDeriv (by norm_num) (by norm_num), caputoDeriv_def]
      have hd : deriv (fun t : ℝ ↦ t ^ 2) = fun t : ℝ ↦ 2 * t := funext fun t ↦ by
        simp
      have hcongr : riemannLiouvilleIntegral (1 - 1 / 2 : ℝ) 0 (deriv (fun t : ℝ ↦ t ^ 2)) x =
          (2 : ℝ) * riemannLiouvilleIntegral (1 / 2 : ℝ) 0 (fun t : ℝ ↦ t ^ (1 : ℝ)) x := by
        rw [hd, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num,
          show (fun t : ℝ ↦ 2 * t) = (2 : ℝ) • fun t : ℝ ↦ t ^ (1 : ℝ) by
            ext t; simp [Real.rpow_one],
          riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      rw [hcongr, rlIntegral_rpow (by norm_num) (by norm_num) (by norm_num) hx.1.le]
      have hG2 : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
      have hG52 : Real.Gamma ((1 : ℝ) + 1 / 2 + 1) = (3 / 4 : ℝ) * Real.sqrt Real.pi := by
        rw [show (1 : ℝ) + 1 / 2 + 1 = 3 / 2 + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num,
          Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
        ring
      rw [hG2, hG52, show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num]
      ring
    have hx2 : (0 : ℝ) ≤ x ^ 2 := sq_nonneg x
    have hpow14 : (x ^ 2) ^ (1 / 4 : ℝ) = x ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.1.le]
      norm_num
    have hsqrt : Real.sqrt (x ^ 2) = x := Real.sqrt_sq hx.1.le
    have hx_div : x ^ (3 / 2 : ℝ) / x ^ (1 / 2 : ℝ) = x := by
      have hpos : 0 < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx.1 _
      rw [div_eq_iff hpos.ne']
      conv_rhs => lhs; rw [← Real.rpow_one x]
      rw [← Real.rpow_add hx.1, show (1 : ℝ) + 1 / 2 = 3 / 2 by norm_num]
    rw [hα, hβ, max_eq_left hx2, hpow14, hsqrt]
    calc (4 / Real.sqrt Real.pi * x ^ (1 / 2 : ℝ)) +
          (1 / x ^ (1 / 2 : ℝ)) * ((8 / (3 * Real.sqrt Real.pi)) * x ^ (3 / 2 : ℝ)) +
          (-(4 / Real.sqrt Real.pi) * x ^ (1 / 2 : ℝ) - (8 / (3 * Real.sqrt Real.pi)) * x)
        = (8 / (3 * Real.sqrt Real.pi)) * (x ^ (3 / 2 : ℝ) / x ^ (1 / 2 : ℝ)) -
            (8 / (3 * Real.sqrt Real.pi)) * x := by ring
      _ = 0 := by rw [hx_div, sub_self]
  · rw [show P.alpha + 1 = (5 / 2 : ℝ) by dsimp only [P]; norm_num, hD3_zero]
    exact continuousOn_const
  · intro x _
    rw [show P.alpha + 1 = (5 / 2 : ℝ) by dsimp only [P]; norm_num, hD3_zero]
    rfl
  · have hpos : 0 < l2Norm01 (haarError P 0 y) := by
      have hcont : ContinuousOn (haarError P 0 y) (Set.Icc 0 1) := by
        rw [show haarError P 0 y = fun x ↦ y x - haarApproxSol P 0 (exactHaarCoeffs P 0 y) x from
          funext (haarError_def P 0 y)]
        exact (continuous_id.pow 2).continuousOn.sub
          (continuousOn_haarApproxSol P (by norm_num) 0 (exactHaarCoeffs P 0 y))
      have hne : ∃ x₀ ∈ Set.Ioo (0 : ℝ) (1 / 2), haarError P 0 y x₀ ≠ 0 := by
        by_contra hzero
        push Not at hzero
        have heq_on : Set.EqOn y (haarApproxSol P 0 (exactHaarCoeffs P 0 y))
            (Set.Ioo (0 : ℝ) (1 / 2)) := fun x hx ↦
          sub_eq_zero.mp (by simpa only [haarError_def] using hzero x hx)
        have hc1 := caputoDerivCeil_congr (γ := (3 / 2 : ℝ)) (a := 0) (b := 1 / 2)
          (x := 1 / 8) (by norm_num) heq_on
        have hc2 := caputoDerivCeil_congr (γ := (3 / 2 : ℝ)) (a := 0) (b := 1 / 2)
          (x := 1 / 4) (by norm_num) heq_on
        rw [caputoDerivCeil_alpha_haarApproxSol_J0 P (by norm_num) (by norm_num) _
          (by norm_num)] at hc1
        rw [caputoDerivCeil_alpha_haarApproxSol_J0 P (by norm_num) (by norm_num) _
          (by norm_num)] at hc2
        have hw1 := (caputoDerivCeil_sq_three_halves_witness (x := (1 / 8 : ℝ)) (by norm_num)).1
        have hw2 := (caputoDerivCeil_sq_three_halves_witness (x := (1 / 4 : ℝ)) (by norm_num)).1
        have hlt : (1 / 8 : ℝ) ^ (1 / 2 : ℝ) < (1 / 4 : ℝ) ^ (1 / 2 : ℝ) :=
          Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
        have hpi : 0 < 4 / Real.sqrt Real.pi :=
          div_pos (by norm_num) (Real.sqrt_pos.mpr Real.pi_pos)
        change caputoDerivCeil (3 / 2 : ℝ) 0 y (1 / 8) = _ at hc1
        change caputoDerivCeil (3 / 2 : ℝ) 0 y (1 / 4) = _ at hc2
        nlinarith [hc1, hc2, hw1, hw2]
      obtain ⟨x₀, hx₀, hne⟩ := hne
      exact pos_l2Norm01_of_ne_zero hcont ⟨hx₀.1, by linarith [hx₀.2]⟩ hne
    intro k hk
    let C : ℝ := convBoundPaper P 0 1 k
    have hC_pos : 0 < C := by
      dsimp only [C]; rw [convBoundPaper_def]; dsimp only [P]
      have h1 : (0 : ℝ) < (2 : ℝ) ^ (3 / 2 : ℝ) - 1 := by
        have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
          (by norm_num : (0 : ℝ) < 3 / 2)
        rw [Real.rpow_zero] at this; linarith
      have h2 : (0 : ℝ) < (2 : ℝ) ^ ((3 / 2 : ℝ) - 1) - 1 := by
        have := Real.rpow_lt_rpow_of_exponent_lt (x := (2 : ℝ)) (by norm_num)
          (by norm_num : (0 : ℝ) < 3 / 2 - 1)
        rw [Real.rpow_zero] at this; linarith
      positivity
    refine ⟨l2Norm01 (haarError P 0 y) / (2 * C), by positivity, fun x _ ↦ ?_, ?_⟩
    · rw [show P.alpha + 1 = (5 / 2 : ℝ) by dsimp only [P]; norm_num, hD3_zero]
      simp only [Pi.zero_apply, abs_zero]
      positivity
    · have hmul : convBoundPaper P 0 (l2Norm01 (haarError P 0 y) / (2 * C)) k =
          (l2Norm01 (haarError P 0 y) / (2 * C)) * C := by
        dsimp only [C]; rw [convBoundPaper_def, convBoundPaper_def]; ring
      rw [hmul, show (l2Norm01 (haarError P 0 y) / (2 * C)) * C =
          l2Norm01 (haarError P 0 y) / 2 by field_simp [hC_pos.ne']]
      linarith

/-- Counterexample showing that signed $\mathbf{c} / (2 \mathbf{d})$ in `convBoundPaper` can
make the right-hand side negative when $\mathbf{c} / \mathbf{d} < 0$: on the exact solution
$y(x) = x^3$ with $\mathbf{c} = -2$, $\mathbf{d} = 1$, $\mathbf{b} = -5$, `convBoundPaper` is
$-5 / 2 < 0 \le \|E_1\|_2$. -/
theorem theorem4_2_signed_cd_counterexample :
    ∃ (P : BetaSingularBVP) (y : ℝ → ℝ) (ε k : ℝ),
      P.ValidOrders ∧ P.bcD ≠ 0 ∧ ContDiff ℝ 3 y ∧ P.IsSolution y ∧
      ContinuousOn (caputoDerivCeil (P.alpha + 1) 0 y) (Set.Icc 0 1) ∧ 0 < ε ∧ 0 < k ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, |caputoDerivCeil (P.alpha + 1) 0 y x| ≤ ε) ∧
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, |deriv (caputoDerivCeil P.alpha 0 y) x| ≤ ε) ∧
      ¬ (l2Norm01 (haarError P 0 y) ≤ convBoundPaper P 0 ε k) := by
  let P : BetaSingularBVP := ⟨2, 1, 1, fun u ↦ -9 * (max u 0) ^ (1 / 3 : ℝ), 0, -5, -2, 1⟩
  let y : ℝ → ℝ := fun x ↦ x ^ 3
  refine ⟨P, y, 6, 1,
    BetaSingularBVP.validOrders_iff.mpr ⟨by norm_num, le_rfl, zero_lt_one, le_rfl⟩,
    one_ne_zero, contDiff_id.pow 3,
    (BetaSingularBVP.isSolution_iff P y).mpr
      ⟨(BetaSingularBVP.hasBoundaryCond_iff P y).mpr ⟨?_, ?_⟩, fun x hx ↦ ?_⟩,
    ?_, by norm_num, by norm_num, ?_, ?_, ?_⟩
  · rw [(hasDerivAt_pow 3 (0 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ ⟨le_rfl, zero_le_one⟩)]
    norm_num [P]
  · rw [(hasDerivAt_pow 3 (1 : ℝ)).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc zero_lt_one _ ⟨zero_le_one, le_rfl⟩)]
    simp [P, y]
    norm_num
  · rw [BetaSingularBVP.isEqAt_two_one_iff rfl rfl, isClassicalLaneEmdenEq_def]
    dsimp only [P, y]
    have h1 : deriv (fun t : ℝ ↦ t ^ 3) x = 3 * x ^ 2 := by
      simp
    have h2 : iteratedDeriv 2 (fun t : ℝ ↦ t ^ 3) x = 6 * x := by
      rw [iteratedDeriv_pow]; norm_num
    have hx3 : (0 : ℝ) ≤ x ^ 3 := pow_nonneg hx.1.le 3
    have hpow : (x ^ 3) ^ (1 / 3 : ℝ) = x := by
      rw [← Real.rpow_natCast x 3, ← Real.rpow_mul hx.1.le]
      norm_num
    rw [h1, h2, max_eq_left hx3, hpow]
    have hx0 : x ≠ 0 := hx.1.ne'
    field_simp [hx0]
    ring
  · have heq : Set.EqOn (caputoDerivCeil (P.alpha + 1) 0 y) (fun _ ↦ (6 : ℝ)) (Set.Icc 0 1) := by
      intro x _
      rw [show P.alpha + 1 = ((3 : ℕ) : ℝ) by norm_num [P], caputoDerivCeil_natCast]
      dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
    exact continuousOn_const.congr heq
  · intro x _
    rw [show P.alpha + 1 = ((3 : ℕ) : ℝ) by norm_num [P], caputoDerivCeil_natCast]
    have hd3 : iteratedDeriv 3 y x = 6 := by
      dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
    rw [hd3]; norm_num
  · intro x _
    change |deriv (caputoDerivCeil 2 0 y) x| ≤ 6
    rw [show caputoDerivCeil 2 0 y = iteratedDeriv 2 y from funext (caputoDerivCeil_two 0 y),
      ← iteratedDeriv_succ]
    have hd3 : iteratedDeriv 3 y x = 6 := by
      dsimp only [y]; rw [iteratedDeriv_pow]; norm_num
    rw [hd3]; norm_num
  · have hneg : convBoundPaper P 0 6 1 = -5 / 2 := by
      rw [convBoundPaper_def]
      dsimp only [P]
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_one, Real.rpow_two]
      norm_num
    rw [hneg]
    linarith [l2Norm01_nonneg (haarError P 0 y)]

end Papers.arxiv_2408_10212

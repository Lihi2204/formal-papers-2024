module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Dymond, Vojtěch Kaluža, "Planar
   bilipschitz extension from separated nets", arXiv:2410.22294,
   https://arxiv.org/abs/2410.22294, DOI: https://doi.org/10.1112/jlms.70540. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PlanarBiLipschitz.Switching

import PaperLib.Analysis.PlanarBiLipschitz.PiecewiseAffine

/-!
# First Approximation of the Shore (`arXiv:2410.22294`)

This module formalizes the "First approximation of the shore" construction from Dymond and
Kaluža (`arXiv:2410.22294`, `2d_p.tex`), together with an explicit
piecewise-linear Lipschitz extension from `ℤ` to `ℝ`, under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_22294.segmentThickening_subset_union_ball_sqrt_three_div_two`: in any real
  inner product space, the `(1 / √2)`-thickening of a unit segment `[u, v]` is covered by the
  union of the open `(√3 / 2)`-balls around `u` and `v`.
- `Papers.arxiv_2410_22294.sqrt_three_div_two_mul_le_norm_sub_of_mem_segment`,
  `Papers.arxiv_2410_22294.div_sqrt_two_le_norm_sub_of_mem_segment`: Stewart/parallelogram
  distance bound and `(ω / √2)`-separation between length-`ω` segments whose cross-endpoint
  distances are at least `ω`.
- `Papers.arxiv_2410_22294.coarse_bilipschitz_of_lipschitz_int`: coarse lower bi-Lipschitz bound
  `|s - t| / (2 * L) ≤ ‖γ s - γ t‖` for `4 * L ^ 2 ≤ |s - t|`.
- `Papers.arxiv_2410_22294.exists_initial_red_shore`: existence of a globally symmetrically
  `(40 * L)`-bi-Lipschitz curve `ξ : ℝ → EuclideanSpace ℝ (Fin 2)` within uniform distance
  `8 * L ^ 5` of an `L`-Lipschitz curve `γ` that is symmetrically `L`-bi-Lipschitz on `ℤ`.
- `Papers.arxiv_2410_22294.intAffineInterp`,
  `Papers.arxiv_2410_22294.norm_intAffineInterp_sub_le`,
  `Papers.arxiv_2410_22294.piecewiseLinear_int_extension`: explicit piecewise-affine
  `L`-Lipschitz extension from `ℤ` to `ℝ`.

## Source correspondence

- `2d_p.tex` (`arXiv:2410.22294`):
  Section 3 (`2d_p.tex:537`),
  Proposition 1.6 (`2d_p.tex:324-326`).

## Formalization Notes

None.
-/

public section

open Metric Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2410_22294

/-! ### Two-Discs Covering and Segment Separation -/

section TwoDiscs

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- In any real inner product space, the open `(1 / √2)`-thickening of a unit-length segment
`[u, v]` is contained in the union of the open `(√3 / 2)`-balls centered at `u` and `v`. -/
theorem segmentThickening_subset_union_ball_sqrt_three_div_two {u v : E} (huv : ‖v - u‖ = 1) :
    segmentThickening u v (1 / Real.sqrt 2) ⊆
      ball u (Real.sqrt 3 / 2) ∪ ball v (Real.sqrt 3 / 2) := by
  rintro x ⟨p, hp, hxp⟩
  rw [segment_eq_image] at hp
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ := hp
  set d : E := v - u
  set w : E := x - u
  set t₀ : ℝ := ⟪w, d⟫
  set t : ℝ := max 0 (min 1 t₀)
  have hsq : ∀ r : ℝ, ‖w - r • d‖ ^ 2 = ‖w‖ ^ 2 - 2 * r * t₀ + r ^ 2 := fun r ↦ by
    rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, huv, mul_one,
      sq_abs]
    ring
  have hxs_lt : ‖w - s • d‖ ^ 2 < 1 / 2 := by
    have hxs : x - ((1 - s) • u + s • v) = w - s • d := by simp only [w, d]; module
    rw [dist_eq_norm, hxs] at hxp
    have hlt : ‖w - s • d‖ ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      nlinarith [norm_nonneg (w - s • d), show 0 < 1 / Real.sqrt 2 by positivity]
    rwa [div_pow, one_pow, Real.sq_sqrt zero_le_two] at hlt
  have hwt_lt : ‖w - t • d‖ ^ 2 < 1 / 2 := by
    have hvar : 0 ≤ (t - t₀) * (s - t) := by
      by_cases h0 : t₀ ≤ 0
      · rw [show t = 0 by simp [t, min_eq_right (h0.trans zero_le_one), max_eq_left h0]]; nlinarith
      · push Not at h0
        by_cases h1 : t₀ ≤ 1
        · rw [show t = t₀ by simp [t, min_eq_right h1, max_eq_right h0.le]]; norm_num
        · push Not at h1
          rw [show t = 1 by simp [t, min_eq_left h1.le]]; nlinarith
    have hts : ‖w - t • d‖ ^ 2 ≤ ‖w - s • d‖ ^ 2 := by
      rw [hsq t, hsq s]; nlinarith [sq_nonneg (s - t)]
    exact hts.trans_lt hxs_lt
  have hrad_sq : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hrad_pos : 0 < Real.sqrt 3 / 2 := by positivity
  by_cases ht_half : t ≤ 1 / 2
  · left; rw [mem_ball, dist_eq_norm]
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht₀_le : t₀ ≤ t := by
      have hmin : min 1 t₀ ≤ 1 / 2 := (le_max_right 0 _).trans ht_half
      have ht₀_lt : t₀ < 1 := by by_contra h1; push Not at h1; linarith [min_eq_left h1]
      simpa only [t, min_eq_right ht₀_lt.le] using le_max_right 0 t₀
    have hxu_sq : ‖x - u‖ ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      change ‖w‖ ^ 2 < (Real.sqrt 3 / 2) ^ 2; nlinarith [hsq t]
    nlinarith [norm_nonneg (x - u)]
  · right; push Not at ht_half; rw [mem_ball, dist_eq_norm]
    have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have ht_le_t₀ : t ≤ t₀ := by
      have hmin_pos : 0 < min 1 t₀ := by by_contra h0; push Not at h0; linarith [max_eq_left h0]
      exact (max_eq_right hmin_pos.le).trans_le (min_le_right 1 t₀)
    have hxv_sq : ‖x - v‖ ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [show x - v = w - (1 : ℝ) • d by simp only [w, d, one_smul]; abel, hsq 1]
      nlinarith [hsq t]
    nlinarith [norm_nonneg (x - v)]

private lemma norm_sub_segment_sq_add (q u v : E) (t : ℝ) :
    ‖q - ((1 - t) • u + t • v)‖ ^ 2 + t * (1 - t) * ‖v - u‖ ^ 2 =
      (1 - t) * ‖q - u‖ ^ 2 + t * ‖q - v‖ ^ 2 := by
  set x : E := q - u
  set d : E := v - u
  have h1 : q - ((1 - t) • u + t • v) = x - t • d := by simp only [x, d]; module
  have h2 : q - v = x - d := by simp only [x, d]; abel
  rw [h1, h2, norm_sub_sq_real x (t • d), norm_sub_sq_real x d, real_inner_smul_right,
    norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

/-- In any real inner product space, if a segment `[u, v]` has length `ω ≥ 0` and a point `q` lies
at distance at least `ω` from both endpoints `u` and `v`, then every point of `[u, v]` lies at
distance at least `(√3 / 2) * ω` from `q`. -/
theorem sqrt_three_div_two_mul_le_norm_sub_of_mem_segment {u v q : E} {ω : ℝ} (hω : 0 ≤ ω)
    (huv : ‖v - u‖ = ω) (hqu : ω ≤ ‖q - u‖) (hqv : ω ≤ ‖q - v‖)
    {a : E} (ha : a ∈ segment ℝ u v) :
    Real.sqrt 3 / 2 * ω ≤ ‖q - a‖ := by
  rw [segment_eq_image] at ha
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := ha
  have hid := norm_sub_segment_sq_add q u v t
  rw [huv] at hid
  have hsq : (Real.sqrt 3 / 2 * ω) ^ 2 ≤ ‖q - ((1 - t) • u + t • v)‖ ^ 2 := by
    rw [show (Real.sqrt 3 / 2 * ω) ^ 2 = 3 / 4 * ω ^ 2 by
      rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num)]; ring]
    have h1 := mul_le_mul_of_nonneg_left (show ω ^ 2 ≤ ‖q - u‖ ^ 2 by nlinarith)
      (sub_nonneg.mpr ht1)
    have h2 := mul_le_mul_of_nonneg_left (show ω ^ 2 ≤ ‖q - v‖ ^ 2 by nlinarith) ht0
    have h3 := mul_le_mul_of_nonneg_right
      (show t * (1 - t) ≤ 1 / 4 by nlinarith [sq_nonneg (t - 1 / 2)]) (sq_nonneg ω)
    linarith
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Rescaled segment-separation estimate in any real inner product space: if two segments `[u, v]`
and `[q₁, q₂]` each have length `ω > 0` and all four cross-endpoint distances are at least `ω`,
then the distance between any point of `[u, v]` and any point of `[q₁, q₂]` is at least
`ω / √2`. -/
theorem div_sqrt_two_le_norm_sub_of_mem_segment {u v q₁ q₂ : E} {ω : ℝ} (hω : 0 < ω)
    (huv : ‖v - u‖ = ω) (hq : ‖q₂ - q₁‖ = ω)
    (huq₁ : ω ≤ ‖u - q₁‖) (huq₂ : ω ≤ ‖u - q₂‖)
    (hvq₁ : ω ≤ ‖v - q₁‖) (hvq₂ : ω ≤ ‖v - q₂‖)
    {a b : E} (ha : a ∈ segment ℝ u v) (hb : b ∈ segment ℝ q₁ q₂) :
    ω / Real.sqrt 2 ≤ ‖a - b‖ := by
  have hq_dist : ∀ q : E, ω ≤ ‖u - q‖ → ω ≤ ‖v - q‖ → Real.sqrt 3 / 2 * ω ≤ ‖a - q‖ :=
    fun q huq hvq ↦ by
      rw [norm_sub_rev]
      exact sqrt_three_div_two_mul_le_norm_sub_of_mem_segment hω.le huv
        (by rwa [norm_sub_rev]) (by rwa [norm_sub_rev]) ha
  have haq₁ := hq_dist q₁ huq₁ hvq₁
  have haq₂ := hq_dist q₂ huq₂ hvq₂
  by_contra hlt; push Not at hlt
  have hunit : ‖ω⁻¹ • q₂ - ω⁻¹ • q₁‖ = 1 := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω.le), hq,
      inv_mul_cancel₀ hω.ne']
  have hb' : ω⁻¹ • b ∈ segment ℝ (ω⁻¹ • q₁) (ω⁻¹ • q₂) := by
    rw [segment_eq_image] at hb ⊢
    obtain ⟨t, ht, rfl⟩ := hb
    exact ⟨t, ht, by rw [smul_add, smul_comm ω⁻¹ (1 - t), smul_comm ω⁻¹ t]⟩
  have hmem : ω⁻¹ • a ∈ segmentThickening (ω⁻¹ • q₁) (ω⁻¹ • q₂) (1 / Real.sqrt 2) := by
    refine ⟨ω⁻¹ • b, hb', ?_⟩
    rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hω.le)]
    calc ω⁻¹ * ‖a - b‖ < ω⁻¹ * (ω / Real.sqrt 2) := mul_lt_mul_of_pos_left hlt (inv_pos.mpr hω)
      _ = 1 / Real.sqrt 2 := by field_simp [hω.ne']
  have hbound : ∀ q : E, ω⁻¹ • a ∈ ball (ω⁻¹ • q) (Real.sqrt 3 / 2) →
      ‖a - q‖ < Real.sqrt 3 / 2 * ω := fun q hq_ball ↦ by
    rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hω.le)] at hq_ball
    calc ‖a - q‖ = ω * (ω⁻¹ * ‖a - q‖) := by field_simp [hω.ne']
      _ < ω * (Real.sqrt 3 / 2) := mul_lt_mul_of_pos_left hq_ball hω
      _ = Real.sqrt 3 / 2 * ω := mul_comm _ _
  rcases segmentThickening_subset_union_ball_sqrt_three_div_two hunit hmem with h1 | h2
  · linarith [hbound q₁ h1]
  · linarith [hbound q₂ h2]

end TwoDiscs

/-! ### Coarse Bi-Lipschitz Estimate and Initial Red Shore -/

section InitialRedShore

/-- If `γ : ℝ → ℝ²` is `L`-Lipschitz (`L ≥ 1`) and symmetrically `L`-bi-Lipschitz on `ℤ`, then
`|s - t| / (2 * L) ≤ ‖γ s - γ t‖` whenever `|s - t| ≥ 4 * L ^ 2`. -/
theorem coarse_bilipschitz_of_lipschitz_int {L : ℝ} (hL : 1 ≤ L)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ)))
    {s t : ℝ} (hst : 4 * L ^ 2 ≤ |s - t|) :
    |s - t| / (2 * L) ≤ ‖γ s - γ t‖ := by
  have hL_pos : 0 < L := by linarith
  have haux : ∀ a b : ℝ, b ≤ a → 4 * L ^ 2 ≤ a - b → (a - b) / (2 * L) ≤ ‖γ a - γ b‖ := by
    intro a b hba hab
    let m : ℤ := ⌈a⌉
    let n : ℤ := ⌊b⌋
    have hm_ge : a ≤ (m : ℝ) := Int.le_ceil a
    have hm_lt : (m : ℝ) < a + 1 := Int.ceil_lt_add_one a
    have hn_le : (n : ℝ) ≤ b := Int.floor_le b
    have hn_gt : b - 1 < (n : ℝ) := by linarith [Int.lt_floor_add_one b]
    have hlip_m : ‖γ (m : ℝ) - γ a‖ ≤ L := by
      have := hγ_lip m a; rw [abs_of_nonneg (by linarith)] at this; nlinarith
    have hlip_n : ‖γ b - γ (n : ℝ)‖ ≤ L := by
      have := hγ_lip b n; rw [abs_of_nonneg (by linarith)] at this; nlinarith
    have htri : ‖γ (m : ℝ) - γ (n : ℝ)‖ ≤ ‖γ a - γ b‖ + 2 * L := by
      rw [show γ (m : ℝ) - γ (n : ℝ) =
        (γ (m : ℝ) - γ a) + (γ a - γ b) + (γ b - γ (n : ℝ)) by abel]
      have h3 : ‖(γ (m : ℝ) - γ a) + (γ a - γ b) + (γ b - γ (n : ℝ))‖ ≤
          ‖γ (m : ℝ) - γ a‖ + ‖γ a - γ b‖ + ‖γ b - γ (n : ℝ)‖ := norm_add₃_le
      linarith
    have hint : ((m : ℝ) - (n : ℝ)) / L ≤ ‖γ (m : ℝ) - γ (n : ℝ)‖ := by
      have h := hγ_int.inv_mul_dist_le (mem_range_self m) (mem_range_self n)
      rwa [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, abs_of_nonneg (by linarith),
        inv_mul_eq_div] at h
    have hstep1 := div_le_div_of_nonneg_right (show a - b ≤ (m : ℝ) - (n : ℝ) by linarith) hL_pos.le
    have hstep2 : 2 * L ≤ (a - b) / (2 * L) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have hsplit : (a - b) / L = (a - b) / (2 * L) + (a - b) / (2 * L) := by
      field_simp [hL_pos.ne']; ring
    linarith
  rcases le_total t s with hts | hst_le
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hst ⊢; exact haux s t hts hst
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst_le)] at hst ⊢
    rw [norm_sub_rev]; exact haux t s hst_le hst

private lemma continuous_of_norm_sub_le {L : ℝ} (hL : 0 ≤ L)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|) :
    Continuous γ :=
  (lipschitzWith_iff_dist_le_mul.mpr fun s t ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.norm_eq_abs, Real.coe_toNNReal L hL]
    exact hγ_lip s t).continuous

private lemma abs_sub_le_of_norm_sub_le {L ω : ℝ} (hL : 1 ≤ L) (hω : 4 * L ^ 3 ≤ ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ)))
    {s t : ℝ} (hdist : ‖γ s - γ t‖ ≤ ω) :
    |s - t| ≤ 2 * L * ω := by
  by_contra hgt; push Not at hgt
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have h4 : 4 * L ^ 2 ≤ 2 * L * ω := by nlinarith [show 4 * L ^ 2 ≤ 4 * L ^ 3 by nlinarith]
  have hlow := coarse_bilipschitz_of_lipschitz_int hL hγ_lip hγ_int (h4.trans hgt.le)
  linarith [(lt_div_iff₀ (by linarith : 0 < 2 * L)).mpr (by linarith : ω * (2 * L) < |s - t|)]

private lemma exists_shore_anchor {L ω : ℝ} (hL : 1 ≤ L) (hω : 4 * L ^ 3 ≤ ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ))) :
    ∃ p₀ : ℝ, p₀ ≤ 0 ∧ (∃ q₀ : ℝ, 0 ≤ q₀ ∧ ‖γ p₀ - γ q₀‖ ≤ ω) ∧
      ∀ t < p₀, ∀ s : ℝ, 0 ≤ s → ω < ‖γ t - γ s‖ := by
  have hL_pos : 0 < L := by linarith
  have hω_pos : 0 < ω := by nlinarith [pow_pos hL_pos 3]
  have hcont : Continuous γ := continuous_of_norm_sub_le hL_pos.le hγ_lip
  let P : Set (ℝ × ℝ) := {q | q.1 ≤ 0 ∧ 0 ≤ q.2 ∧ ‖γ q.1 - γ q.2‖ ≤ ω}
  have hP_closed : IsClosed P := by
    rw [show P = (Iic (0 : ℝ) ×ˢ Ici (0 : ℝ)) ∩
      ((fun q : ℝ × ℝ ↦ ‖γ q.1 - γ q.2‖) ⁻¹' Iic ω) by ext ⟨a, b⟩; simp [P, and_assoc]]
    exact (isClosed_Iic.prod isClosed_Ici).inter
      (isClosed_Iic.preimage ((hcont.comp continuous_fst).sub (hcont.comp continuous_snd)).norm)
  have hP_sub : P ⊆ Icc (-(2 * L * ω)) 0 ×ˢ Icc 0 (2 * L * ω) := by
    rintro ⟨a, b⟩ ⟨ha, hb, hdist⟩
    have hbd := abs_sub_le_of_norm_sub_le hL hω hγ_lip hγ_int hdist
    rw [abs_of_nonpos (by linarith)] at hbd
    exact ⟨⟨by linarith, ha⟩, ⟨hb, by linarith⟩⟩
  have hS_compact : IsCompact (Prod.fst '' P) :=
    ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hP_closed hP_sub).image continuous_fst
  obtain ⟨p₀, ⟨⟨a, q₀⟩, ⟨ha, hq₀, hdist⟩, rfl⟩, hp₀_least⟩ :=
    hS_compact.exists_isLeast ⟨0, ⟨(0, 0), ⟨le_rfl, le_rfl, by simp [hω_pos.le]⟩, rfl⟩⟩
  refine ⟨a, ha, ⟨q₀, hq₀, hdist⟩, fun t ht s hs ↦ ?_⟩
  by_contra hle; push Not at hle
  exact absurd (hp₀_least ⟨(t, s), ⟨ht.le.trans ha, hs, hle⟩, rfl⟩) (not_le.mpr ht)

private noncomputable def shoreNextStep (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ω a : ℝ) : ℝ :=
  sSup {t : ℝ | ‖γ t - γ a‖ ≤ ω}

private noncomputable def shorePrevStep (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ω a : ℝ) : ℝ :=
  -shoreNextStep (fun t ↦ γ (-t)) ω (-a)

private lemma shoreNextStep_props {L ω : ℝ} (hL : 1 ≤ L) (hω : 4 * L ^ 3 ≤ ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ))) (a : ℝ) :
    let b := shoreNextStep γ ω a
    ‖γ b - γ a‖ = ω ∧ ω / L ≤ b - a ∧ b - a ≤ 2 * L * ω ∧
      (∀ t : ℝ, ‖γ t - γ a‖ ≤ ω → t ≤ b) ∧
      (∀ t : ℝ, b < t → ω < ‖γ t - γ a‖) := by
  have hL_pos : 0 < L := by linarith
  have hω_pos : 0 < ω := by nlinarith [pow_pos hL_pos 3]
  have hcont : Continuous γ := continuous_of_norm_sub_le hL_pos.le hγ_lip
  let A : Set ℝ := {t : ℝ | ‖γ t - γ a‖ ≤ ω}
  have ha_mem : a ∈ A := by simp [A, hω_pos.le]
  have hA_closed : IsClosed A := isClosed_Iic.preimage (hcont.sub continuous_const).norm
  have hA_bdd : BddAbove A := ⟨a + 2 * L * ω, fun t ht ↦ by
    linarith [(abs_le.mp (abs_sub_le_of_norm_sub_le hL hω hγ_lip hγ_int ht)).2]⟩
  set b : ℝ := shoreNextStep γ ω a
  have hb_mem : b ∈ A := hA_closed.csSup_mem ⟨a, ha_mem⟩ hA_bdd
  have hab : a ≤ b := le_csSup hA_bdd ha_mem
  have hnorm_eq : ‖γ b - γ a‖ = ω := by
    refine le_antisymm hb_mem ?_
    by_contra hlt; push Not at hlt
    let ε : ℝ := (ω - ‖γ b - γ a‖) / L
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hlt) hL_pos
    have hmem_eps : b + ε ∈ A := by
      change ‖γ (b + ε) - γ a‖ ≤ ω
      calc ‖γ (b + ε) - γ a‖
          ≤ ‖γ (b + ε) - γ b‖ + ‖γ b - γ a‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ L * |(b + ε) - b| + ‖γ b - γ a‖ := by linarith [hγ_lip (b + ε) b]
        _ = L * ε + ‖γ b - γ a‖ := by rw [add_sub_cancel_left, abs_of_pos hε_pos]
        _ = ω := by simp only [ε]; field_simp [hL_pos.ne']; ring
    linarith [show b + ε ≤ b from le_csSup hA_bdd hmem_eps]
  have hstep_lo : ω / L ≤ b - a := (div_le_iff₀' hL_pos).mpr <| by
    have := hγ_lip b a; rw [hnorm_eq, abs_of_nonneg (sub_nonneg.mpr hab)] at this; exact this
  have hstep_hi : b - a ≤ 2 * L * ω := by
    have hbd := abs_sub_le_of_norm_sub_le hL hω hγ_lip hγ_int hb_mem
    rwa [abs_of_nonneg (sub_nonneg.mpr hab)] at hbd
  refine ⟨hnorm_eq, hstep_lo, hstep_hi, fun t ht ↦ le_csSup hA_bdd ht, fun t ht ↦ ?_⟩
  by_contra hle; push Not at hle; exact absurd (le_csSup hA_bdd hle) (not_le.mpr ht)

private lemma shorePrevStep_props {L ω : ℝ} (hL : 1 ≤ L) (hω : 4 * L ^ 3 ≤ ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ))) (a : ℝ) :
    let c := shorePrevStep γ ω a
    ‖γ c - γ a‖ = ω ∧ ω / L ≤ a - c ∧ a - c ≤ 2 * L * ω ∧
      (∀ t : ℝ, t < c → ω < ‖γ t - γ a‖) := by
  have hγ'_lip : ∀ s t : ℝ, ‖γ (-s) - γ (-t)‖ ≤ L * |s - t| := fun s t ↦ by
    have h := hγ_lip (-s) (-t)
    rwa [show -s - -t = -(s - t) by ring, abs_neg] at h
  have hγ'_int : SymmBiLipschitzOnWith L (fun t ↦ γ (-t)) (range ((↑) : ℤ → ℝ)) := by
    refine ⟨hγ_int.pos, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    simpa only [dist_neg_neg] using hγ_int.2 (⟨-m, by simp⟩ : -(m : ℝ) ∈ range ((↑) : ℤ → ℝ))
      (⟨-n, by simp⟩ : -(n : ℝ) ∈ range ((↑) : ℤ → ℝ))
  obtain ⟨hnorm, hlo, hhi, -, hgt⟩ := shoreNextStep_props hL hω hγ'_lip hγ'_int (-a)
  refine ⟨by simpa [shorePrevStep] using hnorm,
    by simpa [shorePrevStep, sub_neg_eq_add, add_comm] using hlo,
    by simpa [shorePrevStep, sub_neg_eq_add, add_comm] using hhi, fun t ht ↦ ?_⟩
  simpa only [neg_neg] using hgt (-t) (by simp only [shorePrevStep] at ht; linarith)

private lemma exists_shore_nodes {L ω : ℝ} (hL : 1 ≤ L) (hω : 4 * L ^ 3 ≤ ω)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ))) :
    ∃ p : ℤ → ℝ,
      (∀ k : ℤ, ω / L ≤ p k - p (k - 1) ∧ p k - p (k - 1) ≤ 2 * L * ω) ∧
      (∀ k : ℤ, ‖γ (p k) - γ (p (k - 1))‖ = ω) ∧
      (∀ i j : ℤ, 2 ≤ |j - i| → ω < ‖γ (p i) - γ (p j)‖) := by
  have hL_pos : 0 < L := by linarith
  have hω_pos : 0 < ω := by nlinarith [pow_pos hL_pos 3]
  obtain ⟨p₀, hp₀_le, ⟨q₀, hq₀_ge, hq₀_dist⟩, hp₀_sep⟩ :=
    exists_shore_anchor hL hω hγ_lip hγ_int
  let p : ℤ → ℝ := fun
    | Int.ofNat n => (shoreNextStep γ ω)^[n] p₀
    | Int.negSucc n => (shorePrevStep γ ω)^[n + 1] p₀
  have hpos_step : ∀ {k : ℤ}, 0 < k → p k = shoreNextStep γ ω (p (k - 1)) := fun {k} hk ↦ by
    rcases k with (_ | m) | n
    · simp at hk
    · rw [show Int.ofNat (m + 1) - 1 = Int.ofNat m by simp only [Int.ofNat_eq_natCast]; omega]
      exact Function.iterate_succ_apply' _ m p₀
    · omega
  have hnonpos_step : ∀ {k : ℤ}, k ≤ 0 → p (k - 1) = shorePrevStep γ ω (p k) := fun {k} hk ↦ by
    rcases k with (_ | m) | n
    · rfl
    · simp only [Int.ofNat_eq_natCast] at hk; omega
    · rw [show Int.negSucc n - 1 = Int.negSucc (n + 1) by omega]
      exact Function.iterate_succ_apply' _ (n + 1) p₀
  have hstep : ∀ k : ℤ, (ω / L ≤ p k - p (k - 1) ∧ p k - p (k - 1) ≤ 2 * L * ω) ∧
      ‖γ (p k) - γ (p (k - 1))‖ = ω := fun k ↦ by
    by_cases hk : 0 < k
    · obtain ⟨hnorm, hlo, hhi, -, -⟩ := shoreNextStep_props hL hω hγ_lip hγ_int (p (k - 1))
      rw [hpos_step hk]; exact ⟨⟨hlo, hhi⟩, hnorm⟩
    · obtain ⟨hnorm, hlo, hhi, -⟩ := shorePrevStep_props hL hω hγ_lip hγ_int (p k)
      rw [hnonpos_step (not_lt.mp hk), norm_sub_rev]; exact ⟨⟨hlo, hhi⟩, hnorm⟩
  have hmono : StrictMono p := strictMono_of_pred_lt fun k ↦ by
    linarith [(hstep k).1.1, div_pos hω_pos hL_pos]
  have hp1_nonneg : 0 ≤ p 1 := by
    obtain ⟨-, -, -, hle_sup, -⟩ := shoreNextStep_props hL hω hγ_lip hγ_int p₀
    exact hq₀_ge.trans (hle_sup q₀ (by rwa [norm_sub_rev]))
  have hnonadj_lt : ∀ i j : ℤ, i + 1 < j → ω < ‖γ (p i) - γ (p j)‖ := fun i j hij ↦ by
    by_cases hi : 0 ≤ i
    · have hrec : p (i + 1) = shoreNextStep γ ω (p i) := by
        simpa [add_sub_cancel_right] using hpos_step (k := i + 1) (by omega)
      obtain ⟨-, -, -, -, hgt⟩ := shoreNextStep_props hL hω hγ_lip hγ_int (p i)
      rw [norm_sub_rev]; exact hgt (p j) (hrec ▸ hmono hij)
    · push Not at hi
      by_cases hj : j ≤ 0
      · obtain ⟨-, -, -, hlt⟩ := shorePrevStep_props hL hω hγ_lip hγ_int (p j)
        exact hlt (p i) (hnonpos_step hj ▸ hmono (by omega : i < j - 1))
      · push Not at hj
        exact hp₀_sep (p i) (hmono hi) (p j)
          (hp1_nonneg.trans (hmono.monotone (by omega : (1 : ℤ) ≤ j)))
  refine ⟨p, fun k ↦ (hstep k).1, fun k ↦ (hstep k).2, fun i j hij ↦ ?_⟩
  rcases le_abs.mp hij with h1 | h2
  · exact hnonadj_lt i j (by omega)
  · rw [norm_sub_rev]; exact hnonadj_lt j i (by omega)

private lemma exists_piecewiseAffine_of_nodes {p : ℤ → ℝ} {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hp_lt : ∀ k : ℤ, p (k - 1) < p k) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ k : ℤ, ξ (p k) = γ (p k)) ∧
      (∀ k : ℤ, ∀ s ∈ Icc (p (k - 1)) (p k),
        ξ s = ((p k - s) / (p k - p (k - 1))) • ξ (p (k - 1)) +
          ((s - p (k - 1)) / (p k - p (k - 1))) • ξ (p k)) := by
  have hp_mono : StrictMono p := strictMono_of_pred_lt hp_lt
  let A : ℤ → Set ℝ := fun k ↦ Icc (p (k - 1)) (p k)
  let piece : ℤ → ℝ → EuclideanSpace ℝ (Fin 2) := fun k s ↦
    ((p k - s) / (p k - p (k - 1))) • γ (p (k - 1)) +
      ((s - p (k - 1)) / (p k - p (k - 1))) • γ (p k)
  have hleft : ∀ k : ℤ, piece k (p (k - 1)) = γ (p (k - 1)) := fun k ↦ by
    simp [piece, div_self (sub_pos.mpr (hp_lt k)).ne']
  have hright : ∀ k : ℤ, piece k (p k) = γ (p k) := fun k ↦ by
    simp [piece, div_self (sub_pos.mpr (hp_lt k)).ne']
  have hlt_eq : ∀ {j k : ℤ} {s : ℝ}, j < k → s ∈ A j → s ∈ A k → piece j s = piece k s :=
    fun {j k s} hjk hsj hsk ↦ by
      have hle : p j ≤ p (k - 1) := hp_mono.monotone (by omega)
      have hs_eq : s = p j := le_antisymm hsj.2 (hle.trans hsk.1)
      rw [hs_eq, hright j, hp_mono.injective (le_antisymm hle (hs_eq ▸ hsk.1)), hleft k]
  have hcompat : PairwiseEqOn A piece := fun j k s ⟨hsj, hsk⟩ ↦ by
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · exact hlt_eq hjk hsj hsk
    · rfl
    · exact (hlt_eq hkj hsk hsj).symm
  let ξ := glueFamily A piece (fun _ ↦ 0)
  have hξ_piece : ∀ k : ℤ, ∀ s ∈ A k, ξ s = piece k s := fun k s hs ↦ glueFamily_of_mem hcompat hs
  have hξ_node : ∀ k : ℤ, ξ (p k) = γ (p k) := fun k ↦ by
    rw [hξ_piece k (p k) ⟨(hp_lt k).le, le_rfl⟩, hright k]
  exact ⟨ξ, hξ_node, fun k s hs ↦ by rw [hξ_piece k s hs, hξ_node (k - 1), hξ_node k]⟩

/-- Given `L ≥ 1` and an `L`-Lipschitz curve `γ : ℝ → EuclideanSpace ℝ (Fin 2)` that is
symmetrically `L`-bi-Lipschitz on `ℤ`, there exists a globally symmetrically
`(40 * L)`-bi-Lipschitz curve `ξ` within uniform distance `8 * L ^ 5` of `γ`. -/
theorem exists_initial_red_shore {L : ℝ} (hL : 1 ≤ L)
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ_lip : ∀ s t : ℝ, ‖γ s - γ t‖ ≤ L * |s - t|)
    (hγ_int : SymmBiLipschitzOnWith L γ (range ((↑) : ℤ → ℝ))) :
    ∃ ξ : ℝ → EuclideanSpace ℝ (Fin 2),
      SymmBiLipschitzWith (40 * L) ξ ∧
      ∀ t : ℝ, ‖γ t - ξ t‖ ≤ 8 * L ^ 5 := by
  have hL_pos : 0 < L := by linarith
  set ω : ℝ := 4 * L ^ 3
  have hω_pos : 0 < ω := by positivity
  obtain ⟨p, hp_step, hp_norm, hp_nonadj⟩ := exists_shore_nodes (ω := ω) hL le_rfl hγ_lip hγ_int
  have hp_lt : ∀ k : ℤ, p (k - 1) < p k := fun k ↦ by
    linarith [(hp_step k).1, div_pos hω_pos hL_pos]
  have hp_mono : StrictMono p := strictMono_of_pred_lt hp_lt
  obtain ⟨ξ, hξ_node, hξ_aff⟩ := exists_piecewiseAffine_of_nodes (γ := γ) hp_lt
  have hp_distinct : ∀ m n : ℤ, m ≠ n → ω ≤ ‖γ (p m) - γ (p n)‖ := fun m n hmn ↦ by
    by_cases h2 : 2 ≤ |n - m|
    · exact (hp_nonadj m n h2).le
    · rw [le_abs] at h2; push Not at h2
      rcases (show n = m + 1 ∨ m = n + 1 by omega) with rfl | rfl
      · rw [norm_sub_rev]; simpa [add_sub_cancel_right] using (hp_norm (m + 1)).ge
      · simpa [add_sub_cancel_right] using (hp_norm (n + 1)).ge
  have hspeed : ∀ k : ℤ,
      (2 * L)⁻¹ ≤ ‖ξ (p k) - ξ (p (k - 1))‖ / (p k - p (k - 1)) ∧
        ‖ξ (p k) - ξ (p (k - 1))‖ / (p k - p (k - 1)) ≤ 2 * L := fun k ↦ by
    have hdt : 0 < p k - p (k - 1) := sub_pos.mpr (hp_lt k)
    rw [hξ_node k, hξ_node (k - 1), hp_norm k, le_div_iff₀ hdt, inv_mul_le_iff₀ (by positivity),
      div_le_iff₀ hdt]
    exact ⟨(hp_step k).2, by linarith [(div_le_iff₀' hL_pos).mp (hp_step k).1]⟩
  have hangle : ∀ k : ℤ,
      ⟪ξ (p (k - 1)) - ξ (p k), ξ (p (k + 1)) - ξ (p k)⟫ ≤
        Real.cos (Real.pi / 3) * ‖ξ (p (k - 1)) - ξ (p k)‖ *
          ‖ξ (p (k + 1)) - ξ (p k)‖ := fun k ↦ by
    rw [hξ_node (k - 1), hξ_node k, hξ_node (k + 1), Real.cos_pi_div_three]
    set u := γ (p (k - 1)) - γ (p k)
    set v := γ (p (k + 1)) - γ (p k)
    have hu : ‖u‖ = ω := by rw [norm_sub_rev]; exact hp_norm k
    have hv : ‖v‖ = ω := by simpa [add_sub_cancel_right] using hp_norm (k + 1)
    have huv_gt : ω < ‖u - v‖ := by
      rw [show u - v = γ (p (k - 1)) - γ (p (k + 1)) by simp only [u, v]; abel]
      exact hp_nonadj (k - 1) (k + 1) (by rw [show (k + 1) - (k - 1) = 2 by ring]; norm_num)
    have hsq : ω ^ 2 ≤ ‖u - v‖ ^ 2 := by nlinarith [norm_nonneg (u - v)]
    rw [norm_sub_sq_real, hu, hv] at hsq
    rw [hu, hv]; linarith
  have hsep : ∀ j k : ℤ, 2 ≤ |j - k| →
      ∀ a ∈ segment ℝ (ξ (p (j - 1))) (ξ (p j)),
      ∀ b ∈ segment ℝ (ξ (p (k - 1))) (ξ (p k)), ω / Real.sqrt 2 ≤ ‖a - b‖ := by
    intro j k hjk a ha b hb
    rw [hξ_node (j - 1), hξ_node j] at ha; rw [hξ_node (k - 1), hξ_node k] at hb; rw [le_abs] at hjk
    exact div_sqrt_two_le_norm_sub_of_mem_segment hω_pos (hp_norm j) (hp_norm k)
      (hp_distinct (j - 1) (k - 1) (by omega)) (hp_distinct (j - 1) k (by omega))
      (hp_distinct j (k - 1) (by omega)) (hp_distinct j k (by omega)) ha hb
  have hnode : SymmBiLipschitzOnWith (2 * L) ξ (range p) := by
    rw [symmBiLipschitzOnWith_iff_norm]
    refine ⟨by positivity, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    rw [hξ_node m, hξ_node n, Real.norm_eq_abs]
    refine ⟨?_, (hγ_lip (p m) (p n)).trans (by nlinarith [abs_nonneg (p m - p n)])⟩
    by_cases hmn : m = n
    · subst hmn; simp
    · have h4eq : ω / L = 4 * L ^ 2 := by simp only [ω]; field_simp [hL_pos.ne']
      have hdist_ge : 4 * L ^ 2 ≤ |p m - p n| := by
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hp_mono hlt).le)]
          linarith [hp_mono.monotone (by omega : m ≤ n - 1), (hp_step n).1]
        · rw [abs_of_nonneg (sub_nonneg.mpr (hp_mono hgt).le)]
          linarith [hp_mono.monotone (by omega : n ≤ m - 1), (hp_step m).1]
      rw [inv_mul_eq_div]
      exact coarse_bilipschitz_of_lipschitz_int hL hγ_lip hγ_int hdist_ge
  have hbilip_raw := symmBiLipschitzWith_piecewiseAffine_of_nodes hp_lt hξ_aff
    (by positivity : 0 < 2 * L) (by positivity : 0 < ω / Real.sqrt 2) hω_pos
    ⟨by positivity, by linarith [Real.pi_pos]⟩ hspeed hangle hsep hnode
    (fun k ↦ by rw [hξ_node k, hξ_node (k - 1), hp_norm k])
  have hsqrt2_le : Real.sqrt 2 ≤ 2 :=
    le_of_sq_le_sq (by rw [Real.sq_sqrt zero_le_two]; norm_num) (by positivity)
  have hconst_le :
      max (4 * (2 * L) / Real.sqrt (1 - Real.cos (Real.pi / 3)))
          (10 * (2 * L) * ω / (ω / Real.sqrt 2)) ≤ 40 * L := by
    refine max_le ?_ ?_
    · rw [Real.cos_pi_div_three, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num,
        Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]; nlinarith
    · rw [show 10 * (2 * L) * ω / (ω / Real.sqrt 2) = 20 * L * Real.sqrt 2 by
        field_simp [hω_pos.ne']; ring]; nlinarith
  refine ⟨ξ, hbilip_raw.mono hconst_le, fun t ↦ ?_⟩
  have hcov := iUnion_Icc_eq_univ_of_sub_ge (div_pos hω_pos hL_pos) hp_lt (fun k ↦ (hp_step k).1)
  obtain ⟨k, hk⟩ := mem_iUnion.mp (hcov.symm ▸ mem_univ t)
  have hdt : 0 < p k - p (k - 1) := sub_pos.mpr (hp_lt k)
  set α : ℝ := (p k - t) / (p k - p (k - 1))
  set β : ℝ := (t - p (k - 1)) / (p k - p (k - 1))
  have hα : 0 ≤ α := div_nonneg (sub_nonneg.mpr hk.2) hdt.le
  have hβ : 0 ≤ β := div_nonneg (sub_nonneg.mpr hk.1) hdt.le
  have hαβ : α + β = 1 := by simp only [α, β]; rw [← add_div, sub_add_sub_cancel, div_self hdt.ne']
  have hdiff : γ t - ξ t = α • (γ t - γ (p (k - 1))) + β • (γ t - γ (p k)) := by
    rw [hξ_aff k t hk, hξ_node (k - 1), hξ_node k]
    change γ t - (α • γ (p (k - 1)) + β • γ (p k)) = _
    conv_lhs => rw [show γ t = (α + β) • γ t by rw [hαβ, one_smul]]
    module
  have hd1 : ‖γ t - γ (p (k - 1))‖ ≤ 2 * L ^ 2 * ω := by
    have := hγ_lip t (p (k - 1)); rw [abs_of_nonneg (sub_nonneg.mpr hk.1)] at this
    nlinarith [(hp_step k).2, hk.2]
  have hd2 : ‖γ t - γ (p k)‖ ≤ 2 * L ^ 2 * ω := by
    have := hγ_lip t (p k); rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hk.2)] at this
    nlinarith [(hp_step k).2, hk.1]
  have hnorm_le : ‖γ t - ξ t‖ ≤ α * ‖γ t - γ (p (k - 1))‖ + β * ‖γ t - γ (p k)‖ := by
    rw [hdiff]
    simpa [norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ] using
      norm_add_le (α • (γ t - γ (p (k - 1)))) (β • (γ t - γ (p k)))
  have hbound : α * (2 * L ^ 2 * ω) + β * (2 * L ^ 2 * ω) = 8 * L ^ 5 := by
    rw [show α * (2 * L ^ 2 * ω) + β * (2 * L ^ 2 * ω) = (α + β) * (2 * L ^ 2 * ω) by ring,
      hαβ, one_mul]; simp only [ω]; ring
  nlinarith [mul_le_mul_of_nonneg_left hd1 hα, mul_le_mul_of_nonneg_left hd2 hβ]

end InitialRedShore

/-! ### Piecewise-Linear Lipschitz Extension from `ℤ` to `ℝ` -/

section IntAffineExtension

/-- Explicit piecewise-affine interpolation of a sequence `g : ℤ → E` on each unit interval
`[n, n + 1]`. -/
noncomputable def intAffineInterp {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℤ → E) (t : ℝ) : E :=
  (((⌊t⌋ : ℝ) + 1) - t) • g ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • g (⌊t⌋ + 1)

/-- Definitional unfolding of `intAffineInterp`. -/
theorem intAffineInterp_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℤ → E) (t : ℝ) :
    intAffineInterp g t = (((⌊t⌋ : ℝ) + 1) - t) • g ⌊t⌋ + (t - (⌊t⌋ : ℝ)) • g (⌊t⌋ + 1) := by
  rfl

/-- `intAffineInterp g` agrees with `g` at every integer point. -/
@[simp, grind =]
theorem intAffineInterp_intCast {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℤ → E) (n : ℤ) : intAffineInterp g (n : ℝ) = g n := by
  simp [intAffineInterp]

/-- On each closed unit interval `[n, n + 1]`, `intAffineInterp g` is the affine combination of
`g n` and `g (n + 1)`. -/
theorem intAffineInterp_eq_of_mem_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (g : ℤ → E) {n : ℤ} {t : ℝ} (ht : t ∈ Icc (n : ℝ) ((n : ℝ) + 1)) :
    intAffineInterp g t = (((n : ℝ) + 1) - t) • g n + (t - (n : ℝ)) • g (n + 1) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · rw [show ((n : ℝ) + 1) = ((n + 1 : ℤ) : ℝ) by push_cast; rfl, intAffineInterp_intCast]
    simp
  · simp [intAffineInterp, Int.floor_eq_iff.mpr ⟨ht.1, hlt⟩]

/-- If `g : ℤ → E` is `L`-Lipschitz on `ℤ`, then `intAffineInterp g : ℝ → E` is globally
`L`-Lipschitz on `ℝ`. -/
theorem norm_intAffineInterp_sub_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {g : ℤ → E} (hg : ∀ m n : ℤ, ‖g m - g n‖ ≤ L * |(m : ℝ) - (n : ℝ)|) (s t : ℝ) :
    ‖intAffineInterp g s - intAffineInterp g t‖ ≤ L * |s - t| := by
  have hadj : ∀ k : ℤ, ‖g (k + 1) - g k‖ ≤ L := fun k ↦ by
    simpa [show (((k + 1 : ℤ) : ℝ) - (k : ℝ)) = 1 by push_cast; ring] using hg (k + 1) k
  have hle_case : ∀ a b : ℝ, a ≤ b →
      ‖intAffineInterp g b - intAffineInterp g a‖ ≤ L * (b - a) := by
    intro a b hab
    let m : ℤ := ⌊a⌋; let n : ℤ := ⌊b⌋
    have ham1 : a < (m : ℝ) + 1 := Int.lt_floor_add_one a
    have hnb : (n : ℝ) ≤ b := Int.floor_le b
    rcases eq_or_lt_of_le (Int.floor_mono hab) with heq | hlt
    · rw [show intAffineInterp g b - intAffineInterp g a = (b - a) • (g (m + 1) - g m) by
        simp only [intAffineInterp, show ⌊b⌋ = m from heq.symm, show ⌊a⌋ = m from rfl]; module,
        norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hab), mul_comm]
      exact mul_le_mul_of_nonneg_right (hadj m) (sub_nonneg.mpr hab)
    · have h1 : ‖intAffineInterp g b - g n‖ ≤ L * (b - (n : ℝ)) := by
        rw [show intAffineInterp g b - g n = (b - (n : ℝ)) • (g (n + 1) - g n) by
          simp only [intAffineInterp, show ⌊b⌋ = n from rfl]; module,
          norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hnb), mul_comm]
        exact mul_le_mul_of_nonneg_right (hadj n) (sub_nonneg.mpr hnb)
      have h2 : ‖g n - g (m + 1)‖ ≤ L * ((n : ℝ) - ((m : ℝ) + 1)) := by
        have h := hg n (m + 1)
        have hm1n : ((m + 1 : ℤ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : m + 1 ≤ n)
        rw [abs_of_nonneg (sub_nonneg.mpr hm1n)] at h; simpa [Int.cast_add, Int.cast_one] using h
      have h3 : ‖g (m + 1) - intAffineInterp g a‖ ≤ L * ((m : ℝ) + 1 - a) := by
        rw [show g (m + 1) - intAffineInterp g a = ((m : ℝ) + 1 - a) • (g (m + 1) - g m) by
          simp only [intAffineInterp, show ⌊a⌋ = m from rfl]; module,
          norm_smul, Real.norm_of_nonneg (by linarith), mul_comm]
        exact mul_le_mul_of_nonneg_right (hadj m) (by linarith)
      rw [show intAffineInterp g b - intAffineInterp g a =
        (intAffineInterp g b - g n) + (g n - g (m + 1)) + (g (m + 1) - intAffineInterp g a) by abel]
      have htri : ‖(intAffineInterp g b - g n) + (g n - g (m + 1)) +
            (g (m + 1) - intAffineInterp g a)‖ ≤
          ‖intAffineInterp g b - g n‖ + ‖g n - g (m + 1)‖ +
            ‖g (m + 1) - intAffineInterp g a‖ := norm_add₃_le
      linarith
  rcases le_total s t with hst | hts
  · rw [norm_sub_rev, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]; exact hle_case s t hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]; exact hle_case t s hts

/-- Explicit piecewise-linear `L`-Lipschitz extension from `ℤ` to `ℝ`: any `L`-Lipschitz map
`g : ℤ → E` into a real seminormed space extends to a globally `L`-Lipschitz map `μ : ℝ → E` by
affine interpolation on each `[n, n + 1]`. -/
theorem piecewiseLinear_int_extension {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℝ} {g : ℤ → E} (hg : ∀ m n : ℤ, ‖g m - g n‖ ≤ L * |(m : ℝ) - (n : ℝ)|) :
    ∃ μ : ℝ → E, (∀ n : ℤ, μ n = g n) ∧ ∀ s t : ℝ, ‖μ s - μ t‖ ≤ L * |s - t| :=
  ⟨intAffineInterp g, intAffineInterp_intCast g, norm_intAffineInterp_sub_le hg⟩

end IntAffineExtension

end Papers.arxiv_2410_22294

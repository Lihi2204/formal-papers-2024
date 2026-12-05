module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hossein Safi, Mohammad Taghi Dabiri, Julian
   Cheng, Iman Tavakkolnia, Harald Haas, "CubeSat-Enabled Free-Space Optics: Joint Data
   Communication and Fine Beam Tracking", arXiv:2406.18598 (v1),
   https://arxiv.org/abs/2406.18598v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_18598.GlrtDetection
public import Papers.arxiv_2406_18598.IdealDetection

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Spatial Beam Tracking Proposition and Errata Counterexamples

Formalizes the spatial beam tracking dominance proposition and time-averaged tracking identities
in Section III.D of Safi, Dabiri, Cheng, Tavakkolnia, and Haas (`arXiv:2406.18598v1`, lines
771–813), together with compiling counterexamples for the typographical discrepancies documented
in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2406_18598.apdOverlapX_le_of_mem_interior`,
  `apdOverlapY_le_of_mem_interior`, and `spatial_beam_tracking_proposition`: 1D and 2D Gaussian
  interval dominance showing that when `(θ_x f_c, θ_y f_c)` lies strictly inside the `(i', j')`-th
  APD active cell, `h_{2,i'j'} ≥ h_{2,ij}` for all `(i, j) ∈ {1, ..., N_a}^2` (lines 774–789).
- `Papers.arxiv_2406_18598.timeAvgPhotocurrent`, `timeAvgNoiseVar`,
  `timeAvgPhotocurrent_eq`, `timeAvgNoiseVar_eq`, and `noiseless_tracking_argmax`:
  time-averaged photocurrent decomposition (`\eqref{g2}`), noise variance (`\eqref{g3}`), and
  noiseless argmax tracking rule (`\eqref{g1}`).
- `Papers.arxiv_2406_18598.erratum_n4_counterexample`, `erratum_k3_counterexample`,
  `erratum_k1_counterexample`, `erratum_k7_counterexample`, and `erratum_d5_counterexample`:
  concrete counterexamples for the five typographical discrepancies in
  `README.md#formalization-notes`.

## Source correspondence

- `CubeSat_data_detection.tex` (`arXiv:2406.18598v1`), Section III.D: Proposition (lines 774–789),
  `\eqref{x1}`, `\eqref{x2}`, `\eqref{g2}`, `\eqref{g3}`, and `\eqref{g1}`.
-/

namespace Papers.arxiv_2406_18598

open MeasureTheory ProbabilityTheory Real Finset

public section

/-! ### Spatial Beam Tracking Proposition and Time-Averaged Output (Section III.D) -/

private noncomputable def stdGaussDensity (σ x_d x : ℝ) : ℝ :=
  (1 / (Real.sqrt (2 * Real.pi) * σ)) * Real.exp (-(x - x_d) ^ 2 / (2 * σ ^ 2))

private lemma continuous_stdGaussDensity (σ x_d : ℝ) : Continuous (stdGaussDensity σ x_d) := by
  unfold stdGaussDensity; fun_prop

private lemma stdGaussDensity_antitone_abs {σ : ℝ} (hσ : 0 < σ) (x_d x y : ℝ)
    (hxy : |x - x_d| ≤ |y - x_d|) :
    stdGaussDensity σ x_d y ≤ stdGaussDensity σ x_d x := by
  unfold stdGaussDensity
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsq : (x - x_d) ^ 2 ≤ (y - x_d) ^ 2 := by
    rw [← sq_abs (x - x_d), ← sq_abs (y - x_d)]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg _), abs_of_nonneg (abs_nonneg _)])
  linarith

private lemma gaussian1D_interval_le_right {σ a' b' a b x_d : ℝ}
    (hσ : 0 < σ) (ha' : a' < x_d) (hb' : x_d < b') (hba : b' ≤ a) (hlen : b - a = b' - a') :
    ∫ x in a..b, stdGaussDensity σ x_d x ≤ ∫ x in a'..b', stdGaussDensity σ x_d x := by
  have hint : ∀ u v, IntervalIntegrable (stdGaussDensity σ x_d) volume u v :=
    fun u v ↦ (continuous_stdGaussDensity σ x_d).intervalIntegrable u v
  set c : ℝ := a + (b' - x_d)
  have hac : a ≤ c := by dsimp [c]; linarith
  have hcb : c ≤ b := by dsimp [c]; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint a c) (hint c b),
    ← intervalIntegral.integral_add_adjacent_intervals (hint a' x_d) (hint x_d b')]
  have hpiece1 :
      ∫ y in a..c, stdGaussDensity σ x_d y ≤ ∫ x in x_d..b', stdGaussDensity σ x_d x := by
    have hshift : ∫ y in a..c, stdGaussDensity σ x_d y =
        ∫ x in x_d..b', stdGaussDensity σ x_d (x + (a - x_d)) := by
      have h := intervalIntegral.integral_comp_add_right
        (fun y ↦ stdGaussDensity σ x_d y) (a - x_d) (a := x_d) (b := b')
      have h1 : x_d + (a - x_d) = a := by ring
      have h2 : b' + (a - x_d) = c := by dsimp [c]; ring
      rw [h1, h2] at h
      exact h.symm
    have hint_shift : IntervalIntegrable (fun x ↦ stdGaussDensity σ x_d (x + (a - x_d)))
        volume x_d b' :=
      ((continuous_stdGaussDensity σ x_d).comp
        (by fun_prop : Continuous fun x : ℝ ↦ x + (a - x_d))).intervalIntegrable _ _
    rw [hshift]
    refine intervalIntegral.integral_mono_on hb'.le hint_shift (hint _ _) fun x hx ↦ ?_
    refine stdGaussDensity_antitone_abs hσ x_d x (x + (a - x_d)) ?_
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (by linarith [hx.1, hb', hba])]
    linarith [hb', hba]
  have hpiece2 :
      ∫ y in c..b, stdGaussDensity σ x_d y ≤ ∫ x in a'..x_d, stdGaussDensity σ x_d x := by
    have hrefl : ∫ y in c..b, stdGaussDensity σ x_d y =
        ∫ x in a'..x_d, stdGaussDensity σ x_d (a + b' - x) := by
      have h := intervalIntegral.integral_comp_sub_left
        (fun y ↦ stdGaussDensity σ x_d y) (a + b') (a := a') (b := x_d)
      have h1 : a + b' - x_d = c := by dsimp [c]; ring
      have h2 : a + b' - a' = b := by linarith
      rw [h1, h2] at h
      exact h.symm
    have hint_refl : IntervalIntegrable (fun x ↦ stdGaussDensity σ x_d (a + b' - x))
        volume a' x_d :=
      ((continuous_stdGaussDensity σ x_d).comp
        (by fun_prop : Continuous fun x : ℝ ↦ a + b' - x)).intervalIntegrable _ _
    rw [hrefl]
    refine intervalIntegral.integral_mono_on ha'.le hint_refl (hint _ _) fun x hx ↦ ?_
    refine stdGaussDensity_antitone_abs hσ x_d x (a + b' - x) ?_
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2),
      abs_of_nonneg (by linarith [hx.2, hb', hba])]
    linarith [hx.2, hb', hba]
  linarith

private lemma gaussian1D_interval_le_of_mem_interior {σ a' b' a b x_d : ℝ}
    (hσ : 0 < σ) (ha' : a' < x_d) (hb' : x_d < b') (hlen : b - a = b' - a')
    (hdisj : b' ≤ a ∨ b ≤ a') :
    ∫ x in a..b, stdGaussDensity σ x_d x ≤ ∫ x in a'..b', stdGaussDensity σ x_d x := by
  rcases hdisj with hright | hleft
  · exact gaussian1D_interval_le_right hσ ha' hb' hright hlen
  · have hrefl_fn : ∀ u v, ∫ x in u..v, stdGaussDensity σ x_d x =
        ∫ y in (-v)..(-u), stdGaussDensity σ (-x_d) y := by
      intro u v
      have h := intervalIntegral.integral_comp_neg
        (fun y ↦ stdGaussDensity σ (-x_d) y) (a := u) (b := v)
      have hfun : (fun x ↦ stdGaussDensity σ (-x_d) (-x)) = stdGaussDensity σ x_d := by
        ext x
        unfold stdGaussDensity
        congr 2
        ring
      rw [hfun] at h
      exact h
    rw [hrefl_fn a b, hrefl_fn a' b']
    exact gaussian1D_interval_le_right hσ (by linarith) (by linarith) (by linarith) (by linarith)

/-- Horizontal 1D overlap dominance: if `f_c θ_x` lies strictly inside the `i'`-th APD cell,
then `h_{2,i'j}^1 ≥ h_{2,ij}^1` for all `i`. -/
theorem apdOverlapX_le_of_mem_interior {N_a i' i : ℕ} {w_a w_f σ_I f_c θ_x : ℝ}
    (hw0 : 0 ≤ w_f) (hwa : w_f < w_a) (hσ : 0 < σ_I)
    (hx_lo : apdLowerEdge N_a w_a w_f i' < θ_x * f_c)
    (hx_hi : θ_x * f_c < apdUpperEdge N_a w_a w_f i') :
    apdOverlapX N_a w_a w_f σ_I f_c θ_x i ≤ apdOverlapX N_a w_a w_f σ_I f_c θ_x i' := by
  have _ := hw0
  rcases eq_or_ne i i' with rfl | hne
  · exact le_rfl
  rw [apdOverlapX_eq_integral N_a w_a w_f hσ f_c θ_x i,
    apdOverlapX_eq_integral N_a w_a w_f hσ f_c θ_x i']
  change ∫ x in apdLowerEdge N_a w_a w_f i..apdUpperEdge N_a w_a w_f i,
      stdGaussDensity σ_I (f_c * θ_x) x ≤
    ∫ x in apdLowerEdge N_a w_a w_f i'..apdUpperEdge N_a w_a w_f i',
      stdGaussDensity σ_I (f_c * θ_x) x
  have hlen : apdUpperEdge N_a w_a w_f i - apdLowerEdge N_a w_a w_f i =
      apdUpperEdge N_a w_a w_f i' - apdLowerEdge N_a w_a w_f i' := by
    simp [apdUpperEdge_sub_apdLowerEdge]
  have hdisj : apdUpperEdge N_a w_a w_f i' ≤ apdLowerEdge N_a w_a w_f i ∨
      apdUpperEdge N_a w_a w_f i ≤ apdLowerEdge N_a w_a w_f i' := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · right
      rw [apdUpperEdge_def, apdLowerEdge_def]
      have hcast : (i : ℝ) + 1 ≤ (i' : ℝ) := by exact_mod_cast hlt
      nlinarith
    · left
      rw [apdUpperEdge_def, apdLowerEdge_def]
      have hcast : (i' : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast hgt
      nlinarith
  exact gaussian1D_interval_le_of_mem_interior hσ (by linarith) (by linarith) hlen hdisj

/-- Vertical 1D overlap dominance: if `f_c θ_y` lies strictly inside the `j'`-th APD cell,
then `h_{2,ij'}^2 ≥ h_{2,ij}^2` for all `j`. -/
theorem apdOverlapY_le_of_mem_interior {N_a j' j : ℕ} {w_a w_f σ_I f_c θ_y : ℝ}
    (hw0 : 0 ≤ w_f) (hwa : w_f < w_a) (hσ : 0 < σ_I)
    (hy_lo : apdLowerEdge N_a w_a w_f j' < θ_y * f_c)
    (hy_hi : θ_y * f_c < apdUpperEdge N_a w_a w_f j') :
    apdOverlapY N_a w_a w_f σ_I f_c θ_y j ≤ apdOverlapY N_a w_a w_f σ_I f_c θ_y j' := by
  have hx_eq : ∀ k, apdOverlapY N_a w_a w_f σ_I f_c θ_y k =
      apdOverlapX N_a w_a w_f σ_I f_c θ_y k := fun k ↦ by
    rw [apdOverlapY_def, apdOverlapX_def]
  rw [hx_eq j, hx_eq j']
  exact apdOverlapX_le_of_mem_interior hw0 hwa hσ hy_lo hy_hi

/-- **Spatial Beam Tracking Proposition** (lines 774–789): if the focal-plane beam center
`(θ_x f_c, θ_y f_c)` lies strictly inside the `(i', j')`-th APD active region, then
`h_{2,i'j'} ≥ h_{2,ij}` for every `(i, j) ∈ {1, ..., N_a}^2`. -/
theorem spatial_beam_tracking_proposition {N_a i' j' i j : ℕ}
    {w_a w_f σ_I f_c θ_x θ_y : ℝ}
    (hw0 : 0 ≤ w_f) (hwa : w_f < w_a) (hσ : 0 < σ_I)
    (hi'1 : 1 ≤ i') (hi'N : i' ≤ N_a) (hj'1 : 1 ≤ j') (hj'N : j' ≤ N_a)
    (hi1 : 1 ≤ i) (hiN : i ≤ N_a) (hj1 : 1 ≤ j) (hjN : j ≤ N_a)
    (hx_lo : apdLowerEdge N_a w_a w_f i' < θ_x * f_c)
    (hx_hi : θ_x * f_c < apdUpperEdge N_a w_a w_f i')
    (hy_lo : apdLowerEdge N_a w_a w_f j' < θ_y * f_c)
    (hy_hi : θ_y * f_c < apdUpperEdge N_a w_a w_f j') :
    apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j ≤
      apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i' j' := by
  have _ := hi'1; have _ := hi'N; have _ := hj'1; have _ := hj'N
  have _ := hi1; have _ := hiN; have _ := hj1; have _ := hjN
  rw [apdCouplingCoeff_def, apdCouplingCoeff_def]
  exact mul_le_mul
    (apdOverlapX_le_of_mem_interior hw0 hwa hσ hx_lo hx_hi)
    (apdOverlapY_le_of_mem_interior hw0 hwa hσ hy_lo hy_hi)
    (apdOverlapY_nonneg hwa.le hσ j)
    (apdOverlapX_nonneg hwa.le hσ i')

/-- Time-averaged photocurrent `r_{ij}^s = (1 / L) ∑_{k=1}^L r_{ij}[k]` (line 790). -/
noncomputable def timeAvgPhotocurrent {L : ℕ} (r : Fin L → ℝ) : ℝ :=
  (1 / (L : ℝ)) * ∑ k : Fin L, r k

theorem timeAvgPhotocurrent_def {L : ℕ} (r : Fin L → ℝ) :
    timeAvgPhotocurrent r = (1 / (L : ℝ)) * ∑ k : Fin L, r k := by
  unfold timeAvgPhotocurrent; rfl

/-- Variance `σ_{s,ij}^2 = m h_1 h_{2,ij} σ_s^2 / L^2 + σ_0^2 / L` of the time-averaged noise
`n_{ij}^s` (`\eqref{g3}`). -/
noncomputable def timeAvgNoiseVar (L : ℕ) (σ_s_sq σ_0_sq h_1 h_2_ij m : ℝ) : ℝ :=
  m * h_1 * h_2_ij * σ_s_sq / (L : ℝ) ^ 2 + σ_0_sq / (L : ℝ)

theorem timeAvgNoiseVar_def (L : ℕ) (σ_s_sq σ_0_sq h_1 h_2_ij m : ℝ) :
    timeAvgNoiseVar L σ_s_sq σ_0_sq h_1 h_2_ij m =
      m * h_1 * h_2_ij * σ_s_sq / (L : ℝ) ^ 2 + σ_0_sq / (L : ℝ) := by
  unfold timeAvgNoiseVar; rfl

/-- Signal-plus-noise decomposition `r_{ij}^s = (m μ h_1 h_{2,ij}) / L + n_{ij}^s`
(`\eqref{g2}`). -/
theorem timeAvgPhotocurrent_eq {L : ℕ} (hL : L ≠ 0) (h_1 h_2_ij μ : ℝ) (s n : Fin L → ℝ) :
    timeAvgPhotocurrent (fun k ↦ receivedPhotocurrent (apdGain h_1 h_2_ij) μ (s k) (n k)) =
      (∑ k : Fin L, s k) * μ * h_1 * h_2_ij / (L : ℝ) + timeAvgPhotocurrent n := by
  have hL_pos : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [timeAvgPhotocurrent_def, timeAvgPhotocurrent_def]
  simp only [receivedPhotocurrent_def, apdGain_def, Finset.sum_add_distrib, ← Finset.mul_sum]
  field_simp [hL_pos]

/-- Exact variance identity for the time-averaged noise `n_{ij}^s` (`\eqref{g3}`). -/
theorem timeAvgNoiseVar_eq {L : ℕ} (hL : L ≠ 0) (σ_s_sq σ_0_sq h_1 h_2_ij : ℝ)
    (s : Fin L → ℝ) :
    (1 / (L : ℝ)) ^ 2 *
        ∑ k : Fin L, symbolNoiseVar σ_s_sq σ_0_sq (apdGain h_1 h_2_ij) (s k) =
      timeAvgNoiseVar L σ_s_sq σ_0_sq h_1 h_2_ij (∑ k : Fin L, s k) := by
  have hL_pos : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
  rw [timeAvgNoiseVar_def]
  simp only [symbolNoiseVar_def, apdGain_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hL_pos]

/-- In the noiseless large-`L` regime `r_{ij}^s ≈ m μ h_1 h_{2,ij} / L`, the true beam-center
APD `(i', j')` achieves the global maximum of `r_{ij}^s` over `{1, ..., N_a}^2` (`\eqref{g1}`). -/
theorem noiseless_tracking_argmax {N_a L i' j' i j : ℕ}
    {w_a w_f σ_I f_c θ_x θ_y h_1 μ m : ℝ}
    (hL : 0 < L) (hm : 0 < m) (hμ : 0 < μ) (hh1 : 0 < h_1)
    (hw0 : 0 ≤ w_f) (hwa : w_f < w_a) (hσ : 0 < σ_I)
    (hi'1 : 1 ≤ i') (hi'N : i' ≤ N_a) (hj'1 : 1 ≤ j') (hj'N : j' ≤ N_a)
    (hi1 : 1 ≤ i) (hiN : i ≤ N_a) (hj1 : 1 ≤ j) (hjN : j ≤ N_a)
    (hx_lo : apdLowerEdge N_a w_a w_f i' < θ_x * f_c)
    (hx_hi : θ_x * f_c < apdUpperEdge N_a w_a w_f i')
    (hy_lo : apdLowerEdge N_a w_a w_f j' < θ_y * f_c)
    (hy_hi : θ_y * f_c < apdUpperEdge N_a w_a w_f j') :
    m * μ * h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i j / (L : ℝ) ≤
      m * μ * h_1 * apdCouplingCoeff N_a w_a w_f σ_I f_c θ_x θ_y i' j' / (L : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  refine div_le_div_of_nonneg_right ?_ hL_pos.le
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact spatial_beam_tracking_proposition hw0 hwa hσ hi'1 hi'N hj'1 hj'N hi1 hiN hj1 hjN
    hx_lo hx_hi hy_lo hy_hi

/-! ### Source Discrepancy Counterexample Witnesses -/

/-- Counterexample to the verbatim `\eqref{n4}`/`\eqref{x2}` vertical `Q`-argument `- f_c θ_x`:
for a `2 × 2` array (`N_a = 2, w_a = 2, w_f = 0, σ_I = 1, f_c = 1`) with beam center
`(θ_x, θ_y) = (1/2, -1/4)` strictly inside cell `(2, 1)`, the verbatim expression assigns
strictly smaller coupling to `(2, 1)` than to `(2, 2)`. -/
theorem erratum_n4_counterexample :
    apdLowerEdge 2 2 0 2 < (1 / 2 : ℝ) * 1 ∧
    (1 / 2 : ℝ) * 1 < apdUpperEdge 2 2 0 2 ∧
    apdLowerEdge 2 2 0 1 < (-1 / 4 : ℝ) * 1 ∧
    (-1 / 4 : ℝ) * 1 < apdUpperEdge 2 2 0 1 ∧
    apdCouplingCoeffTypo 2 2 0 1 1 (1 / 2) (-1 / 4) 2 1 <
      apdCouplingCoeffTypo 2 2 0 1 1 (1 / 2) (-1 / 4) 2 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · norm_num [apdLowerEdge_def]
  · norm_num [apdUpperEdge_def]
  · norm_num [apdLowerEdge_def]
  · norm_num [apdUpperEdge_def]
  · rw [apdCouplingCoeffTypo_def, apdCouplingCoeffTypo_def, apdOverlapX_def,
      apdOverlapYTypo_def, apdOverlapYTypo_def]
    have ha1 : (apdLowerEdge 2 2 0 2 - 1 * (1 / 2)) / 1 = -(1 / 2) := by
      norm_num [apdLowerEdge_def]
    have hb1 : (apdUpperEdge 2 2 0 2 - 1 * (1 / 2)) / 1 = 3 / 2 := by
      norm_num [apdUpperEdge_def]
    have ha2 : (apdLowerEdge 2 2 0 1 - 1 * (-1 / 4)) / 1 = -(7 / 4) := by
      norm_num [apdLowerEdge_def]
    have hb2 : (apdUpperEdge 2 2 0 1 - 1 * (1 / 2)) / 1 = -(1 / 2) := by
      norm_num [apdUpperEdge_def]
    have ha3 : (apdLowerEdge 2 2 0 2 - 1 * (-1 / 4)) / 1 = 1 / 4 := by
      norm_num [apdLowerEdge_def]
    rw [ha1, hb1, ha2, hb2, ha3]
    have hx_pos : 0 < gaussianQ (-(1 / 2)) - gaussianQ (3 / 2) :=
      sub_pos.mpr (strictAnti_gaussianQ (by norm_num : -(1 / 2 : ℝ) < 3 / 2))
    have hq_neg : gaussianQ (-(7 / 4)) - gaussianQ (-(1 / 2)) =
        gaussianQ (1 / 2) - gaussianQ (7 / 4) := by
      rw [gaussianQ_neg, gaussianQ_neg]
      ring
    rw [hq_neg]
    have hint_diff : ∀ a b : ℝ, gaussianQ a - gaussianQ b =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in a..b, Real.exp (-u ^ 2 / 2) := by
      intro a b
      have h := integral_gaussian1D_eq_gaussianQ_sub (a := a) (b := b) (μ := 0) (σ := 1) zero_lt_one
      simp only [mul_one, sub_zero, div_one, one_pow, one_div,
        intervalIntegral.integral_const_mul] at h
      exact h.symm
    have hq1 : gaussianQ (3 / 2) - gaussianQ (7 / 4) =
        (Real.sqrt (2 * Real.pi))⁻¹ *
          ∫ u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-(u + 5 / 4) ^ 2 / 2) := by
      rw [hint_diff]
      congr 1
      have h := intervalIntegral.integral_comp_add_right
        (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (5 / 4 : ℝ) (a := (1 / 4 : ℝ)) (b := (1 / 2 : ℝ))
      norm_num at h
      exact h.symm
    have hq2 : gaussianQ (1 / 4) - gaussianQ (1 / 2) =
        (Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) :=
      hint_diff (1 / 4) (1 / 2)
    have hle1 : ∫ u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-(u + 5 / 4) ^ 2 / 2) ≤
        ∫ _u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-1) := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        ((by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-(u + 5 / 4) ^ 2 / 2)).intervalIntegrable (1 / 4) (1 / 2))
        intervalIntegrable_const fun u hu ↦ Real.exp_le_exp.mpr ?_
      have hu1 : (1 / 4 : ℝ) ≤ u := hu.1
      nlinarith
    have hle2 : ∫ _u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-1 / 2) ≤
        ∫ u in (1 / 4 : ℝ)..(1 / 2), Real.exp (-u ^ 2 / 2) := by
      refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
        ((by fun_prop : Continuous fun u : ℝ ↦
          Real.exp (-u ^ 2 / 2)).intervalIntegrable (1 / 4) (1 / 2))
        fun u hu ↦ Real.exp_le_exp.mpr ?_
      have hu1 : (1 / 4 : ℝ) ≤ u := hu.1
      have hu2 : u ≤ (1 / 2 : ℝ) := hu.2
      nlinarith
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hle1 hle2
    have hexp_lt : Real.exp (-1) < Real.exp (-1 / 2) := Real.exp_lt_exp.mpr (by norm_num)
    have hscale : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
    have hy_lt :
        gaussianQ (3 / 2) - gaussianQ (7 / 4) < gaussianQ (1 / 4) - gaussianQ (1 / 2) := by
      rw [hq1, hq2]
      exact mul_lt_mul_of_pos_left (by linarith) hscale
    exact mul_lt_mul_of_pos_left (by linarith) hx_pos

/-- Counterexample to the verbatim `\eqref{k3}` variance denominator (`N_a = 1, σ_0^2 = 4,
σ_s^2 = 0, μ = 2, h = 1`): omitting the square root yields `Q(1/4)` instead of `Q(1/2)`. -/
theorem erratum_k3_counterexample :
    gaussianQ
      ((∑ _i : Fin 1, ∑ _j : Fin 1,
          ((2 : ℝ) * (1 : ℝ) / 2 +
            (4 * 0 * (1 : ℝ) + 4 ^ 2) / (2 * 2 * (1 : ℝ) * (4 + 0 * (1 : ℝ))) *
              Real.log (4 / (0 * (1 : ℝ) + 4)))) /
        (((1 : ℕ) : ℝ) ^ 2 * 4 + 0 * ∑ _i : Fin 1, ∑ _j : Fin 1, (1 : ℝ))) ≠
    gaussianQ
      ((∑ _i : Fin 1, ∑ _j : Fin 1,
          ((2 : ℝ) * (1 : ℝ) / 2 +
            (4 * 0 * (1 : ℝ) + 4 ^ 2) / (2 * 2 * (1 : ℝ) * (4 + 0 * (1 : ℝ))) *
              Real.log (4 / (0 * (1 : ℝ) + 4)))) /
        Real.sqrt (((1 : ℕ) : ℝ) ^ 2 * 4 + 0 * ∑ _i : Fin 1, ∑ _j : Fin 1, (1 : ℝ))) := by
  simp only [Finset.univ_unique, Finset.sum_singleton, Nat.cast_one]
  norm_num
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsqrt4]
  exact (strictAnti_gaussianQ (by norm_num : (1 / 4 : ℝ) < 2⁻¹)).ne'

/-- Counterexample to unweighted clearing in `\eqref{k1}` (`N_a = 2, μ = 1, σ_s^2 = 0, σ_0^2 = 1`)
with heterogeneous gains `h_{0,0} = 1, h_{0,1} = 2, h_{1,0} = 1, h_{1,1} = 1` and noise
`n_{0,0} = 2, n_{0,1} = -4, n_{1,0} = 0, n_{1,1} = 0`: `idealCondErr10NoQuad > 0` holds whereas
`idealCondErr10Linear < 0` fails. -/
theorem erratum_k1_counterexample :
    let h : Fin 2 → Fin 2 → ℝ :=
      fun i j ↦ if i = ⟨0, by decide⟩ ∧ j = ⟨1, by decide⟩ then 2 else 1
    let n : Fin 2 → Fin 2 → ℝ :=
      fun i j ↦
        if i = ⟨0, by decide⟩ ∧ j = ⟨0, by decide⟩ then 2
        else if i = ⟨0, by decide⟩ ∧ j = ⟨1, by decide⟩ then -4
        else 0
    idealCondErr10NoQuad 1 0 1 h n > 0 ∧ ¬(idealCondErr10Linear 1 0 1 h n < 0) := by
  dsimp only
  rw [idealCondErr10NoQuad_def, idealCondErr10Linear_def]
  simp only [Fin.sum_univ_two, Fin.isValue]
  norm_num

/-- Counterexample to the verbatim `\eqref{k7}` EGC threshold (`N_a = 1, μ = 1, σ_s^2 = 1,
σ_0 = 1, h_t = 1`): the derivative of `egcCondBer` at `egcThresholdPaper` is nonzero. -/
theorem erratum_k7_counterexample :
    deriv (egcCondBer 1 1 1 1 1) (egcThresholdPaper 1 1 1 1 1) ≠ 0 := by
  intro hzero
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsqrt2_gt : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt zero_le_one]; norm_num
  have hrad_paper_gt : 1 < Real.sqrt (1 + 2 * Real.log 2) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hth_nonneg : 0 ≤ egcThresholdPaper 1 1 1 1 1 := by
    rw [egcThresholdPaper_def]
    norm_num
    nlinarith
  have heq := (hasDerivAt_egcCondBer_zero_iff (by omega) zero_lt_one zero_lt_one zero_lt_one
    zero_lt_one hth_nonneg).mp hzero
  rw [egcThresholdPaper_def, egcOptimalThresholdExact_def] at heq
  norm_num at heq
  have hsq := congrArg (fun x : ℝ ↦ x ^ 2) heq
  rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at hsq
  linarith

/-- Counterexample to the verbatim `\eqref{d5}` concentrated GLRT objective (`N_a = 2, L = 2,
μ = 1, σ_s^2 = 1, σ_0^2 = 1`): the unsummed `N_a^2` noise term disagrees with the exact
concentrated objective. -/
theorem erratum_d5_counterexample :
    glrtConcentratedObjPaperTypo (N_a := 2) (L := 2) 1 1 1 ⟨0, by decide⟩ ⟨0, by decide⟩
      (fun i j k ↦ if i = ⟨0, by decide⟩ ∧ j = ⟨0, by decide⟩ ∧ k = ⟨1, by decide⟩ then 1 else 0)
      (fun k ↦ if k = ⟨0, by decide⟩ then 1 else 0) ≠
    glrtConcentratedObj (N_a := 2) (L := 2) 1 1 1
      (fun i j k ↦ if i = ⟨0, by decide⟩ ∧ j = ⟨0, by decide⟩ ∧ k = ⟨1, by decide⟩ then 1 else 0)
      (fun k ↦ if k = ⟨0, by decide⟩ then 1 else 0) := by
  rw [glrtConcentratedObjPaperTypo_def, glrtConcentratedObj_def]
  simp only [glrtSufficientStatR_def, Fin.sum_univ_two, Fin.isValue, Finset.sum_filter,
    Nat.cast_ofNat]
  norm_num

end

end Papers.arxiv_2406_18598

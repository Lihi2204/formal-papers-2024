module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. Arvind Rameshwar, Anshoo Tandon, "On
   Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error",
   arXiv:2405.06261 (v1), https://arxiv.org/abs/2405.06261. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_06261.VarianceSensitivity

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

/-!
# Uniform-Cap Clipping Sensitivity Analysis (`arXiv:2405.06261v1`, Appendix D)

Formalizes Appendix D (`app-array-av.tex`) of V. Arvind Rameshwar and Anshoo Tandon, *On
Improving the Composition Privacy Loss in Differential Privacy for Fixed Estimation Error*
(`arXiv:2405.06261v1`) for uniform-cap clipping strategies `Γ ℓ = min cap (m ℓ)`:

- **Mean sensitivity monotonicity (`Lemma III.1`)**: `uniformCapClip`,
  `meanSensitivity_clip_le`, and `meanSensitivity_clip_le_general`.
- **Real-parameter variance sensitivity curve & concavity (`lem:sensconcave`)**:
  `uniformCapVarSensReal`, `uniformCapVarSensReal_eq_gridScalarSensitivity`, and
  `lem_sensconcave`.
- **Optimal uniform cap in `{m ℓ}` (`app-array-av.tex:45-101`)**: Case-1 counterexample
  `disproof_uniformCap_argmin_L2` for `L = 2` and sharp repair
  `exists_uniformCap_argmin_mem_range` for `L ≥ 3`.
- **Even-sum variance sensitivity comparison (`app-array-av.tex:103-143`)**:
  `varSensitivity_clip_le_of_even` for all `L ≥ 1` and `disproof_varSensitivity_clip_le_of_odd`
  for odd total sample count.
-/

namespace Papers.arxiv_2405_06261

open MeasureTheory InformationTheory

public section

/-! ## Uniform-cap clipping strategy and mean sensitivity (`Lemma III.1`) -/

/-- Uniform clipping threshold vector `Γ ℓ = cap` producing effective retained counts
`clipCount m (uniformCapClip cap) ℓ = min cap (m ℓ)` (`app-array-av.tex:2`). -/
def uniformCapClip {L : ℕ} (cap : ℕ) : Fin L → ℕ :=
  fun _ ↦ cap

lemma uniformCapClip_def {L : ℕ} (cap : ℕ) :
    uniformCapClip (L := L) cap = fun _ ↦ cap := by
  unfold uniformCapClip
  rfl

@[simp]
lemma uniformCapClip_apply {L : ℕ} (cap : ℕ) (ℓ : Fin L) :
    uniformCapClip cap ℓ = cap := by
  unfold uniformCapClip
  rfl

private lemma clipCount_eq_min {L : ℕ} (m Γ : Fin L → ℕ) :
    clipCount m Γ = fun ℓ ↦ min (Γ ℓ) (m ℓ) :=
  funext (clipCount_def m Γ)

private lemma singleMaxContrib_clipCount_uniform {L : ℕ} (hL : 0 < L)
    (m : Fin L → ℕ) (cap : ℕ) :
    singleMaxContrib (clipCount m (uniformCapClip cap)) = min cap (singleMaxContrib m) := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_singleMaxContrib hL m
  refine le_antisymm ?_ ?_
  · rw [singleMaxContrib_def]
    refine Finset.sup_le fun ℓ _ ↦ ?_
    rw [clipCount_def, uniformCapClip_apply]
    exact min_le_min_left cap (le_singleMaxContrib m ℓ)
  · calc
      min cap (singleMaxContrib m) = min cap (m ℓ₀) := by rw [hℓ₀]
      _ = clipCount m (uniformCapClip cap) ℓ₀ := by rw [clipCount_def, uniformCapClip_apply]
      _ ≤ singleMaxContrib (clipCount m (uniformCapClip cap)) := le_singleMaxContrib _ ℓ₀

private lemma singleTotalSamples_clipCount_uniform_pos {L : ℕ} (m : Fin L → ℕ) {cap : ℕ}
    (hcap_pos : 0 < cap) (hcap_le : cap ≤ singleMaxContrib m) (hm : 0 < singleTotalSamples m) :
    0 < singleTotalSamples (clipCount m (uniformCapClip cap)) := by
  have hL : 0 < L := pos_of_singleTotalSamples_pos hm
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_singleMaxContrib hL m
  rw [singleTotalSamples_def]
  refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨ℓ₀, Finset.mem_univ ℓ₀, ?_⟩
  rw [clipCount_def, uniformCapClip_apply, hℓ₀, min_eq_left hcap_le]
  exact hcap_pos

private lemma gridScalarSensitivity_singleClippedMean_zero {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    gridScalarSensitivity (singleClippedMean (m := m) (U := U) (uniformCapClip 0)) = 0 := by
  have hzero : ∀ D : GridDataset m U, singleClippedMean (uniformCapClip 0) D = 0 := by
    intro D
    rw [singleClippedMean_def]
    simp [uniformCapClip_apply]
  refine le_antisymm ?_ (gridScalarSensitivity_nonneg _)
  rw [gridScalarSensitivity_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨D₁, D₂, _, rfl⟩
  rw [hzero D₁, hzero D₂, sub_self, abs_zero]

private lemma gridScalarSensitivity_singleClippedVar_zero {L : ℕ} (m : Fin L → ℕ) (U : ℝ) :
    gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ 0)) = 0 := by
  have hzero : ∀ D : GridDataset m U, singleClippedVar (fun _ ↦ 0) D = 0 := by
    intro D
    rw [singleClippedVar_def]
    simp
  refine le_antisymm ?_ (gridScalarSensitivity_nonneg _)
  rw [gridScalarSensitivity_def]
  refine Real.sSup_le ?_ le_rfl
  rintro _ ⟨D₁, D₂, _, rfl⟩
  rw [hzero D₁, hzero D₂, sub_self, abs_zero]

/-- **Mean sensitivity monotonicity (`Lemma III.1 in [dp_preprint]`, `app-array-av.tex:6-8`)**:
For `0 ≤ U`, `0 < singleTotalSamples m`, and `0 < cap ≤ singleMaxContrib m`, uniform clipping
does not increase the sensitivity of the sample mean. -/
theorem meanSensitivity_clip_le {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) {cap : ℕ}
    (hcap_pos : 0 < cap) (hcap_le : cap ≤ singleMaxContrib m) :
    gridScalarSensitivity (singleClippedMean (m := m) (U := U) (uniformCapClip cap)) ≤
      gridScalarSensitivity (singleMean (m := m) (U := U)) := by
  have hL : 0 < L := pos_of_singleTotalSamples_pos hm
  have hclip_pos := singleTotalSamples_clipCount_uniform_pos m hcap_pos hcap_le hm
  rw [eq_muarrsens hU (uniformCapClip cap) hclip_pos, gridScalarSensitivity_singleMean hU hm,
    singleMaxContrib_clipCount_uniform hL m cap, min_eq_left hcap_le]
  have hden_clip : (0 : ℝ) < (singleTotalSamples (clipCount m (uniformCapClip cap)) : ℝ) :=
    Nat.cast_pos.mpr hclip_pos
  have hden_m : (0 : ℝ) < (singleTotalSamples m : ℝ) := Nat.cast_pos.mpr hm
  have hterm : ∀ ℓ : Fin L,
      cap * m ℓ ≤ singleMaxContrib m * clipCount m (uniformCapClip cap) ℓ := by
    intro ℓ
    rw [clipCount_def, uniformCapClip_apply]
    rcases le_total cap (m ℓ) with hle | hle
    · rw [min_eq_left hle, mul_comm (singleMaxContrib m) cap]
      exact Nat.mul_le_mul_left cap (le_singleMaxContrib m ℓ)
    · rw [min_eq_right hle]
      exact Nat.mul_le_mul_right (m ℓ) hcap_le
  have hsum_nat : cap * singleTotalSamples m ≤
      singleMaxContrib m * singleTotalSamples (clipCount m (uniformCapClip cap)) := by
    rw [singleTotalSamples_def, singleTotalSamples_def, Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun ℓ _ ↦ hterm ℓ
  have hsum_real : (cap : ℝ) * (singleTotalSamples m : ℝ) ≤
      (singleMaxContrib m : ℝ) * (singleTotalSamples (clipCount m (uniformCapClip cap)) : ℝ) := by
    exact_mod_cast hsum_nat
  rw [div_le_div_iff₀ hden_clip hden_m]
  nlinarith

/-- General uniform-cap mean sensitivity comparison without upper/positivity restrictions on
`cap` (including `cap = 0` and `singleMaxContrib m < cap`). -/
theorem meanSensitivity_clip_le_general {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hU : 0 ≤ U) (hm : 0 < singleTotalSamples m) (cap : ℕ) :
    gridScalarSensitivity (singleClippedMean (m := m) (U := U) (uniformCapClip cap)) ≤
      gridScalarSensitivity (singleMean (m := m) (U := U)) := by
  rcases Nat.eq_zero_or_pos cap with rfl | hcap_pos
  · rw [gridScalarSensitivity_singleClippedMean_zero]
    exact gridScalarSensitivity_nonneg _
  · rcases le_or_gt cap (singleMaxContrib m) with hcap_le | hcap_gt
    · exact meanSensitivity_clip_le hU hm hcap_pos hcap_le
    · have hclip_eq : clipCount m (uniformCapClip cap) = m := by
        funext ℓ
        rw [clipCount_def, uniformCapClip_apply,
          min_eq_right ((le_singleMaxContrib m ℓ).trans hcap_gt.le)]
      rw [eq_muarrsens hU (uniformCapClip cap) (by rwa [hclip_eq]), hclip_eq,
        gridScalarSensitivity_singleMean hU hm]

/-! ## Real-parameter variance sensitivity curve and concavity (`lem:sensconcave`) -/

/-- Real-parameter clipped variance sensitivity curve `Δ_{Var_clip}(x)` (`app-array-av.tex:18-28`)
under uniform cap `x`, agreeing with `gridScalarSensitivity (singleClippedVar (fun _ ↦ k))`
for every positive integer `k` with `0 < ∑ ℓ, min k (m ℓ)`. -/
noncomputable def uniformCapVarSensReal {L : ℕ} (m : Fin L → ℕ) (U x : ℝ) : ℝ :=
  let s : ℝ := ∑ ℓ : Fin L, min x (m ℓ : ℝ)
  let c : ℝ := min x (singleMaxContrib m : ℝ)
  if 2 * c < s then
    U ^ 2 * c * (s - c) / s ^ 2
  else if x = ((Nat.floor x : ℕ) : ℝ) ∧ Odd (∑ ℓ : Fin L, min (Nat.floor x) (m ℓ)) then
    U ^ 2 / 4 * (1 - 1 / s ^ 2)
  else
    U ^ 2 / 4

lemma uniformCapVarSensReal_def {L : ℕ} (m : Fin L → ℕ) (U x : ℝ) :
    uniformCapVarSensReal m U x =
      let s : ℝ := ∑ ℓ : Fin L, min x (m ℓ : ℝ)
      let c : ℝ := min x (singleMaxContrib m : ℝ)
      if 2 * c < s then
        U ^ 2 * c * (s - c) / s ^ 2
      else if x = ((Nat.floor x : ℕ) : ℝ) ∧ Odd (∑ ℓ : Fin L, min (Nat.floor x) (m ℓ)) then
        U ^ 2 / 4 * (1 - 1 / s ^ 2)
      else
        U ^ 2 / 4 := by
  unfold uniformCapVarSensReal
  rfl

/-- `uniformCapVarSensReal` matches the exact clipped variance sensitivity
`gridScalarSensitivity (singleClippedVar (fun _ ↦ k))` at integer caps `k : ℕ`. -/
theorem uniformCapVarSensReal_eq_gridScalarSensitivity {L : ℕ} (m : Fin L → ℕ) {U : ℝ}
    (hU : 0 ≤ U) {k : ℕ} (_hk_pos : 0 < k)
    (hk_sum : 0 < ∑ ℓ : Fin L, min k (m ℓ)) :
    uniformCapVarSensReal m U (k : ℝ) =
      gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ k)) := by
  have hclip_pos : 0 < singleTotalSamples (clipCount m (fun _ ↦ k)) := by
    simpa [singleTotalSamples_def, clipCount_def] using hk_sum
  have hL : 0 < L := pos_of_singleTotalSamples_pos hclip_pos
  have hs : (∑ ℓ : Fin L, min (k : ℝ) (m ℓ : ℝ)) =
      (singleTotalSamples (clipCount m (fun _ ↦ k)) : ℝ) := by
    rw [singleTotalSamples_def, Nat.cast_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [clipCount_def, Nat.cast_min]
  have hc : min (k : ℝ) (singleMaxContrib m : ℝ) =
      (singleMaxContrib (clipCount m (fun _ ↦ k)) : ℝ) := by
    have hmax := singleMaxContrib_clipCount_uniform hL m k
    rw [show uniformCapClip k = fun _ ↦ k from uniformCapClip_def k] at hmax
    rw [hmax, Nat.cast_min]
  rw [uniformCapVarSensReal_def, lem_vararrsens hU (fun _ ↦ k) hclip_pos]
  dsimp only
  rw [hs, hc, Nat.floor_natCast]
  have hlt_iff :
      2 * (singleMaxContrib (clipCount m (fun _ ↦ k)) : ℝ) <
        (singleTotalSamples (clipCount m (fun _ ↦ k)) : ℝ) ↔
      2 * singleMaxContrib (clipCount m (fun _ ↦ k)) <
        singleTotalSamples (clipCount m (fun _ ↦ k)) := by
    exact_mod_cast Iff.rfl
  by_cases hgt :
      2 * singleMaxContrib (clipCount m (fun _ ↦ k)) <
        singleTotalSamples (clipCount m (fun _ ↦ k))
  · rw [ite_eq_left (hlt_iff.mpr hgt), ite_eq_left hgt]
  · have hgt' : ¬ 2 * (singleMaxContrib (clipCount m (fun _ ↦ k)) : ℝ) <
        (singleTotalSamples (clipCount m (fun _ ↦ k)) : ℝ) := fun hc' ↦ hgt (hlt_iff.mp hc')
    rw [ite_eq_right hgt', ite_eq_right hgt]
    have hodd_iff :
        ((k : ℝ) = ((k : ℕ) : ℝ) ∧ Odd (∑ ℓ : Fin L, min k (m ℓ))) ↔
          ¬ Even (singleTotalSamples (clipCount m (fun _ ↦ k))) := by
      rw [Nat.not_even_iff_odd, singleTotalSamples_def]
      simp_rw [clipCount_def]
      simp
    by_cases hev : Even (singleTotalSamples (clipCount m (fun _ ↦ k)))
    · have hno : ¬ ((k : ℝ) = ((k : ℕ) : ℝ) ∧ Odd (∑ ℓ : Fin L, min k (m ℓ))) :=
        fun hc' ↦ (hodd_iff.mp hc') hev
      rw [ite_eq_right hno, ite_eq_left hev]
    · rw [ite_eq_left (hodd_iff.mpr hev), ite_eq_right hev]

private lemma alpha1_partial_fraction (c₁ c₂ U u : ℝ) (hc₂ : c₂ ≠ 0) (hs : c₁ + c₂ * u ≠ 0) :
    U ^ 2 * u * (c₁ + (c₂ - 1) * u) / (c₁ + c₂ * u) ^ 2 =
      U ^ 2 * ((c₂ - 1) / c₂ ^ 2 - (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * u)) -
        c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * u) ^ 2)) := by
  have hc₂_sq : c₂ ^ 2 ≠ 0 := pow_ne_zero 2 hc₂
  have hs_sq : (c₁ + c₂ * u) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hden : c₂ ^ 2 * (c₁ + c₂ * u) ^ 2 ≠ 0 := mul_ne_zero hc₂_sq hs_sq
  have hrhs : (c₂ - 1) / c₂ ^ 2 - (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * u)) -
      c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * u) ^ 2) =
      u * (c₁ + (c₂ - 1) * u) / (c₁ + c₂ * u) ^ 2 := by
    rw [div_sub_div _ _ hc₂_sq (mul_ne_zero hc₂_sq hs),
      div_sub_div _ _ (mul_ne_zero hc₂_sq (mul_ne_zero hc₂_sq hs)) hden,
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hc₂_sq (mul_ne_zero hc₂_sq hs)) hden) hs_sq]
    ring
  rw [hrhs]
  ring

private lemma inv_convex_comb {sx sy p q : ℝ} (hsx : 0 < sx) (hsy : 0 < sy)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    1 / (p * sx + q * sy) ≤ p / sx + q / sy := by
  have hsz : 0 < p * sx + q * sy := by
    rcases lt_or_eq_of_le hp with hp0 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hp0 hsx) (mul_nonneg hq hsy.le)
    · have hq1 : q = 1 := by linarith
      simpa [hq1] using hsy
  rw [← sub_nonneg]
  have hid : p / sx + q / sy - 1 / (p * sx + q * sy) =
      p * q * (sx - sy) ^ 2 / (sx * sy * (p * sx + q * sy)) := by
    have h1 : (p + q) ^ 2 = 1 := by rw [hpq, one_pow]
    rw [div_add_div _ _ hsx.ne' hsy.ne',
      div_sub_div _ _ (mul_ne_zero hsx.ne' hsy.ne') hsz.ne',
      div_eq_div_iff (mul_ne_zero (mul_ne_zero hsx.ne' hsy.ne') hsz.ne')
        (mul_ne_zero (mul_ne_zero hsx.ne' hsy.ne') hsz.ne')]
    have hexp : ((p * sy + sx * q) * (p * sx + q * sy) - sx * sy * 1) *
          (sx * sy * (p * sx + q * sy)) =
        ((p * sy + sx * q) * (p * sx + q * sy) - sx * sy * (p + q) ^ 2) *
          (sx * sy * (p * sx + q * sy)) := by
      rw [h1]
    rw [hexp]
    ring
  rw [hid]
  positivity

private lemma inv_sq_convex_comb {sx sy p q : ℝ} (hsx : 0 < sx) (hsy : 0 < sy)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    1 / (p * sx + q * sy) ^ 2 ≤ p / sx ^ 2 + q / sy ^ 2 := by
  have hsz : 0 < p * sx + q * sy := by
    rcases lt_or_eq_of_le hp with hp0 | rfl
    · exact add_pos_of_pos_of_nonneg (mul_pos hp0 hsx) (mul_nonneg hq hsy.le)
    · have hq1 : q = 1 := by linarith
      simpa [hq1] using hsy
  have hinv := inv_convex_comb hsx hsy hp hq hpq
  have hsq1 : 1 / (p * sx + q * sy) ^ 2 ≤ (p / sx + q / sy) ^ 2 := by
    rw [show 1 / (p * sx + q * sy) ^ 2 = (1 / (p * sx + q * sy)) ^ 2 by rw [div_pow, one_pow]]
    exact pow_le_pow_left₀ (by positivity) hinv 2
  have hsq2 : (p / sx + q / sy) ^ 2 ≤ p / sx ^ 2 + q / sy ^ 2 := by
    rw [← sub_nonneg]
    have hid : p / sx ^ 2 + q / sy ^ 2 - (p / sx + q / sy) ^ 2 =
        p * q * (1 / sx - 1 / sy) ^ 2 := by
      have hid0 : p * (p + q) / sx ^ 2 + q * (p + q) / sy ^ 2 - (p / sx + q / sy) ^ 2 =
          p * q * (1 / sx - 1 / sy) ^ 2 := by ring
      rwa [hpq, mul_one, mul_one] at hid0
    rw [hid]
    positivity
  exact hsq1.trans hsq2

private lemma concaveOn_alpha1 {s : Set ℝ} (hs : Convex ℝ s) (hs_pos : ∀ x ∈ s, 0 < x)
    {c₁ c₂ U : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 2 ≤ c₂) :
    ConcaveOn ℝ s (fun x ↦ U ^ 2 * x * (c₁ + (c₂ - 1) * x) / (c₁ + c₂ * x) ^ 2) := by
  rw [concaveOn_iff_div]
  refine ⟨hs, ?_⟩
  intro x hx y hy a b ha hb hab
  have hx0 : 0 < x := hs_pos x hx
  have hy0 : 0 < y := hs_pos y hy
  have hc₂0 : 0 < c₂ := by linarith
  let p : ℝ := a / (a + b)
  let q : ℝ := b / (a + b)
  have hp0 : 0 ≤ p := div_nonneg ha hab.le
  have hq0 : 0 ≤ q := div_nonneg hb hab.le
  have hpq : p + q = 1 := by simp only [p, q, ← add_div, div_self hab.ne']
  let z : ℝ := p * x + q * y
  have hsx : 0 < c₁ + c₂ * x := by positivity
  have hsy : 0 < c₁ + c₂ * y := by positivity
  have hsz_eq : c₁ + c₂ * z = p * (c₁ + c₂ * x) + q * (c₁ + c₂ * y) := by
    calc
      c₁ + c₂ * (p * x + q * y) = (p + q) * c₁ + c₂ * (p * x + q * y) := by rw [hpq, one_mul]
      _ = p * (c₁ + c₂ * x) + q * (c₁ + c₂ * y) := by ring
  have hsz : 0 < c₁ + c₂ * z := by
    rcases eq_or_lt_of_le hp0 with hp_eq | hp_pos
    · have hq1 : q = 1 := by linarith
      rw [hsz_eq, ← hp_eq, hq1]
      linarith
    · rw [hsz_eq]
      exact add_pos_of_pos_of_nonneg (mul_pos hp_pos hsx) (mul_nonneg hq0 hsy.le)
  have hinv1 : 1 / (c₁ + c₂ * z) ≤ p / (c₁ + c₂ * x) + q / (c₁ + c₂ * y) := by
    rw [hsz_eq]
    exact inv_convex_comb hsx hsy hp0 hq0 hpq
  have hinv2 : 1 / (c₁ + c₂ * z) ^ 2 ≤ p / (c₁ + c₂ * x) ^ 2 + q / (c₁ + c₂ * y) ^ 2 := by
    rw [hsz_eq]
    exact inv_sq_convex_comb hsx hsy hp0 hq0 hpq
  have hterm1 : (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * z)) ≤
      p * ((c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * x))) +
        q * ((c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * y))) := by
    have hcoeff : 0 ≤ (c₂ - 2) * c₁ / c₂ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinv1 hcoeff
    calc
      (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * z))
        = (c₂ - 2) * c₁ / c₂ ^ 2 * (1 / (c₁ + c₂ * z)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ (c₂ - 2) * c₁ / c₂ ^ 2 * (p / (c₁ + c₂ * x) + q / (c₁ + c₂ * y)) := hmul
      _ = p * ((c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * x))) +
            q * ((c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * y))) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  have hterm2 : c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * z) ^ 2) ≤
      p * (c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * x) ^ 2)) +
        q * (c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * y) ^ 2)) := by
    have hcoeff : 0 ≤ c₁ ^ 2 / c₂ ^ 2 := by positivity
    have hmul := mul_le_mul_of_nonneg_left hinv2 hcoeff
    calc
      c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * z) ^ 2)
        = c₁ ^ 2 / c₂ ^ 2 * (1 / (c₁ + c₂ * z) ^ 2) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
      _ ≤ c₁ ^ 2 / c₂ ^ 2 * (p / (c₁ + c₂ * x) ^ 2 + q / (c₁ + c₂ * y) ^ 2) := hmul
      _ = p * (c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * x) ^ 2)) +
            q * (c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * y) ^ 2)) := by
          simp only [div_eq_mul_inv, mul_inv]; ring
  simp only [smul_eq_mul]
  change p * (U ^ 2 * x * (c₁ + (c₂ - 1) * x) / (c₁ + c₂ * x) ^ 2) +
      q * (U ^ 2 * y * (c₁ + (c₂ - 1) * y) / (c₁ + c₂ * y) ^ 2) ≤
    U ^ 2 * z * (c₁ + (c₂ - 1) * z) / (c₁ + c₂ * z) ^ 2
  rw [alpha1_partial_fraction c₁ c₂ U x hc₂0.ne' hsx.ne',
    alpha1_partial_fraction c₁ c₂ U y hc₂0.ne' hsy.ne',
    alpha1_partial_fraction c₁ c₂ U z hc₂0.ne' hsz.ne']
  have hconst : p * ((c₂ - 1) / c₂ ^ 2) + q * ((c₂ - 1) / c₂ ^ 2) = (c₂ - 1) / c₂ ^ 2 := by
    rw [← add_mul, hpq, one_mul]
  have hinner : p * ((c₂ - 1) / c₂ ^ 2 - (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * x)) -
        c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * x) ^ 2)) +
      q * ((c₂ - 1) / c₂ ^ 2 - (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * y)) -
        c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * y) ^ 2)) ≤
      (c₂ - 1) / c₂ ^ 2 - (c₂ - 2) * c₁ / (c₂ ^ 2 * (c₁ + c₂ * z)) -
        c₁ ^ 2 / (c₂ ^ 2 * (c₁ + c₂ * z) ^ 2) := by
    linarith
  nlinarith [sq_nonneg U]

private lemma sum_min_real_interval {L : ℕ} {m : Fin L → ℕ} (hm_mono : Monotone m)
    {t : ℕ} (ht : t + 1 < L) {x : ℝ}
    (hx1 : (m ⟨t, by omega⟩ : ℝ) ≤ x) (hx2 : x ≤ (m ⟨t + 1, ht⟩ : ℝ)) :
    (∑ ℓ : Fin L, min x (m ℓ : ℝ)) =
      (∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) ≤ t), (m ℓ : ℝ)) +
        ((L - (t + 1) : ℕ) : ℝ) * x := by
  have hite : ∀ ℓ : Fin L, min x (m ℓ : ℝ) =
      if (ℓ : ℕ) ≤ t then (m ℓ : ℝ) else x := by
    intro ℓ
    by_cases hℓ : (ℓ : ℕ) ≤ t
    · rw [ite_eq_left hℓ]
      have hle : (m ℓ : ℝ) ≤ x := (Nat.cast_le.mpr (hm_mono hℓ)).trans hx1
      exact min_eq_right hle
    · rw [ite_eq_right hℓ]
      have hge : x ≤ (m ℓ : ℝ) :=
        hx2.trans (Nat.cast_le.mpr (hm_mono (by change t + 1 ≤ (ℓ : ℕ); omega)))
      exact min_eq_left hge
  simp_rw [hite]
  have hsplit : (∑ ℓ : Fin L, if (ℓ : ℕ) ≤ t then (m ℓ : ℝ) else x) =
      (∑ ℓ : Fin L, if (ℓ : ℕ) ≤ t then (m ℓ : ℝ) else 0) +
        (∑ ℓ : Fin L, if (ℓ : ℕ) ≤ t then 0 else x) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by by_cases h : (ℓ : ℕ) ≤ t <;> simp [h]
  rw [hsplit, ← Finset.sum_filter]
  congr 1
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ if j ≤ t then (0 : ℝ) else x)]
  conv_lhs => rw [(Nat.add_sub_cancel' (by omega : t + 1 ≤ L)).symm, Finset.sum_range_add]
  rw [Finset.sum_eq_zero (fun i hi ↦ ite_eq_left (by rw [Finset.mem_range] at hi; omega)),
    zero_add, Finset.sum_congr rfl (fun i _ ↦ ite_eq_right (by omega)),
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **Concavity lemma (`lem:sensconcave`, `app-array-av.tex:11-42`)**: When `3 ≤ L`, `0 ≤ U`,
`m` is monotone with positive entries, and `t + 3 ≤ L`, the uniform-cap variance sensitivity curve
`uniformCapVarSensReal m U` is concave on `[m t, m (t + 1)]`. -/
theorem lem_sensconcave {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (_hL : 3 ≤ L) (_hU : 0 ≤ U) (hm_mono : Monotone m) (hm_pos : ∀ ℓ : Fin L, 0 < m ℓ)
    {t : ℕ} (ht : t + 3 ≤ L) :
    ConcaveOn ℝ (Set.Icc (m ⟨t, by omega⟩ : ℝ) (m ⟨t + 1, by omega⟩ : ℝ))
      (uniformCapVarSensReal m U) := by
  let s₀ : Finset (Fin L) := Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) ≤ t)
  let c₁ : ℝ := ∑ ℓ ∈ s₀, (m ℓ : ℝ)
  let c₂ : ℝ := ((L - (t + 1) : ℕ) : ℝ)
  have hc₁_ge : 1 ≤ c₁ := by
    have h0mem : ⟨0, by omega⟩ ∈ s₀ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le t⟩
    have hm0 : (1 : ℝ) ≤ (m ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hm_pos ⟨0, by omega⟩
    have hle : (m ⟨0, by omega⟩ : ℝ) ≤ ∑ ℓ ∈ s₀, (m ℓ : ℝ) :=
      Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) h0mem
    exact hm0.trans hle
  have hc₂_ge : 2 ≤ c₂ := by
    dsimp [c₂]
    exact_mod_cast (by omega : 2 ≤ L - (t + 1))
  have hI_pos : ∀ x ∈ Set.Icc (m ⟨t, by omega⟩ : ℝ) (m ⟨t + 1, by omega⟩ : ℝ), 0 < x := by
    intro x hx
    have hm0 : (1 : ℝ) ≤ (m ⟨0, by omega⟩ : ℝ) := by exact_mod_cast hm_pos ⟨0, by omega⟩
    have hm_le : (m ⟨0, by omega⟩ : ℝ) ≤ (m ⟨t, by omega⟩ : ℝ) :=
      Nat.cast_le.mpr (hm_mono (Fin.mk_le_mk.mpr (Nat.zero_le t)))
    linarith [hx.1]
  have hconc : ConcaveOn ℝ
      (Set.Icc (m ⟨t, by omega⟩ : ℝ) (m ⟨t + 1, by omega⟩ : ℝ))
      (fun x ↦ U ^ 2 * x * (c₁ + (c₂ - 1) * x) / (c₁ + c₂ * x) ^ 2) :=
    concaveOn_alpha1 (convex_Icc _ _) hI_pos (by linarith : 0 ≤ c₁) hc₂_ge
  refine hconc.congr ?_
  intro x hx
  have hsum : (∑ ℓ : Fin L, min x (m ℓ : ℝ)) = c₁ + c₂ * x :=
    sum_min_real_interval hm_mono (by omega) hx.1 hx.2
  have hle_max : x ≤ (singleMaxContrib m : ℝ) :=
    hx.2.trans (Nat.cast_le.mpr (le_singleMaxContrib m ⟨t + 1, by omega⟩))
  have hmin_c : min x (singleMaxContrib m : ℝ) = x := min_eq_left hle_max
  have hlt : 2 * min x (singleMaxContrib m : ℝ) < ∑ ℓ : Fin L, min x (m ℓ : ℝ) := by
    rw [hmin_c, hsum]
    have hx0 : 0 < x := hI_pos x hx
    nlinarith
  rw [uniformCapVarSensReal_def]
  dsimp only
  rw [ite_eq_left hlt, hmin_c, hsum]
  ring_nf

/-! ## Optimal uniform cap in `{m ℓ}`: `L = 2` disproof and `L ≥ 3` repair -/

/-- **Case-1 Disproof for `L = 2` (`app-array-av.tex:45-101`)**: For `L = 2`, `m = ![1, 3]`, and
`U = 1`, both endpoints `m 0 = 1` and `m 1 = 3` have clipped variance sensitivity `1 / 4`, whereas
the interior cap `k = 2 ∈ [1, 3]` strictly achieves `2 / 9 < 1 / 4`. -/
theorem disproof_uniformCap_argmin_L2 :
    let m : Fin 2 → ℕ := ![1, 3]
    (∀ ℓ : Fin 2,
      gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m ℓ)) = 1 / 4) ∧
    (2 ∈ Set.Icc (singleMinContrib m) (singleMaxContrib m) ∧
      gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ 2)) = 2 / 9 ∧
      (2 / 9 : ℝ) < 1 / 4) ∧
    ¬ ∃ ℓ₀ : Fin 2, ∀ k ∈ Set.Icc (singleMinContrib m) (singleMaxContrib m),
      gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m ℓ₀)) ≤
        gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ k)) := by
  intro m
  have hmin : singleMinContrib m = 1 := by rw [singleMinContrib_def]; decide
  have hmax : singleMaxContrib m = 3 := by rw [singleMaxContrib_def]; decide
  have h0 : gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m 0)) = 1 / 4 := by
    have hm0 : m 0 = 1 := rfl
    have htot : singleTotalSamples (clipCount m (fun _ ↦ 1)) = 2 := by
      rw [singleTotalSamples_def, clipCount_eq_min]; decide
    have hmx : singleMaxContrib (clipCount m (fun _ ↦ 1)) = 1 := by
      rw [singleMaxContrib_def, clipCount_eq_min]; decide
    rw [hm0, lem_vararrsens zero_le_one (fun _ ↦ 1) (by omega), htot, hmx]
    norm_num
  have h1 : gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m 1)) = 1 / 4 := by
    have hm1 : m 1 = 3 := rfl
    have htot : singleTotalSamples (clipCount m (fun _ ↦ 3)) = 4 := by
      rw [singleTotalSamples_def, clipCount_eq_min]; decide
    have hmx : singleMaxContrib (clipCount m (fun _ ↦ 3)) = 3 := by
      rw [singleMaxContrib_def, clipCount_eq_min]; decide
    rw [hm1, lem_vararrsens zero_le_one (fun _ ↦ 3) (by omega), htot, hmx]
    norm_num
  have h2 : gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ 2)) = 2 / 9 := by
    have htot : singleTotalSamples (clipCount m (fun _ ↦ 2)) = 3 := by
      rw [singleTotalSamples_def, clipCount_eq_min]; decide
    have hmx : singleMaxContrib (clipCount m (fun _ ↦ 2)) = 2 := by
      rw [singleMaxContrib_def, clipCount_eq_min]; decide
    rw [lem_vararrsens zero_le_one (fun _ ↦ 2) (by omega), htot, hmx]
    norm_num
  have hmem : 2 ∈ Set.Icc (singleMinContrib m) (singleMaxContrib m) := by
    rw [hmin, hmax]; exact ⟨by decide, by decide⟩
  have hlt : (2 / 9 : ℝ) < 1 / 4 := by norm_num
  refine ⟨fun ℓ ↦ by fin_cases ℓ <;> [exact h0; exact h1], ⟨hmem, h2, hlt⟩, ?_⟩
  rintro ⟨ℓ₀, hmin_ℓ⟩
  have hle := hmin_ℓ 2 hmem
  fin_cases ℓ₀ <;> dsimp at hle <;> linarith

private lemma alpha1_r1_mono {c x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hxy : x ≤ y) (hyc : y ≤ c) :
    x * c / (c + x) ^ 2 ≤ y * c / (c + y) ^ 2 := by
  have hcx : 0 < c + x := by linarith
  have hcy : 0 < c + y := by linarith
  rw [div_le_div_iff₀ (sq_pos_of_pos hcx) (sq_pos_of_pos hcy)]
  have hdiff : y * c * (c + x) ^ 2 - x * c * (c + y) ^ 2 = c * (y - x) * (c ^ 2 - x * y) := by
    ring
  have hc2 : 0 ≤ c ^ 2 - x * y := by nlinarith
  nlinarith [mul_nonneg (mul_nonneg hc.le (sub_nonneg.mpr hxy)) hc2]

private lemma alpha1_rge2_mono {c r x y : ℝ} (hc : 0 ≤ c) (hr : 2 ≤ r)
    (_hx : 0 ≤ x) (hxy : x ≤ y) (hpos : 0 < c + r * x) :
    x * (c + (r - 1) * x) / (c + r * x) ^ 2 ≤ y * (c + (r - 1) * y) / (c + r * y) ^ 2 := by
  have hrx : c + r * x ≠ 0 := hpos.ne'
  have hry : 0 < c + r * y := by nlinarith
  have hr0 : r ≠ 0 := by linarith
  rw [show x * (c + (r - 1) * x) / (c + r * x) ^ 2 =
      1 ^ 2 * x * (c + (r - 1) * x) / (c + r * x) ^ 2 by ring,
    show y * (c + (r - 1) * y) / (c + r * y) ^ 2 =
      1 ^ 2 * y * (c + (r - 1) * y) / (c + r * y) ^ 2 by ring,
    alpha1_partial_fraction c r 1 x hr0 hrx,
    alpha1_partial_fraction c r 1 y hr0 hry.ne']
  have hle_s : c + r * x ≤ c + r * y := by nlinarith
  have hinv1 : 1 / (c + r * y) ≤ 1 / (c + r * x) := one_div_le_one_div_of_le hpos hle_s
  have hinv2 : 1 / (c + r * y) ^ 2 ≤ 1 / (c + r * x) ^ 2 :=
    one_div_le_one_div_of_le (sq_pos_of_pos hpos) (sq_le_sq' (by linarith) hle_s)
  have ht1 : (r - 2) * c / (r ^ 2 * (c + r * y)) ≤ (r - 2) * c / (r ^ 2 * (c + r * x)) := by
    have hcoeff : 0 ≤ (r - 2) * c / r ^ 2 := by positivity
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hinv1 hcoeff
  have ht2 : c ^ 2 / (r ^ 2 * (c + r * y) ^ 2) ≤ c ^ 2 / (r ^ 2 * (c + r * x) ^ 2) := by
    have hcoeff : 0 ≤ c ^ 2 / r ^ 2 := by positivity
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hinv2 hcoeff
  linarith

private lemma odd_transition_lt (c₁ : ℕ) (hc₁ : 1 ≤ c₁) :
    ((c₁ - 1 : ℕ) : ℝ) * (c₁ : ℝ) / ((2 * (c₁ : ℝ) - 1) ^ 2) <
      (1 : ℝ) / 4 * (1 - 1 / ((2 * (c₁ : ℝ) + 1) ^ 2)) := by
  have hc_real : (1 : ℝ) ≤ (c₁ : ℝ) := by exact_mod_cast hc₁
  have hden1 : 0 < (2 * (c₁ : ℝ) - 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hden2 : 0 < (2 * (c₁ : ℝ) + 1) ^ 2 := sq_pos_of_pos (by linarith)
  have hcast : ((c₁ - 1 : ℕ) : ℝ) = (c₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hc₁, Nat.cast_one]
  rw [hcast, show (1 : ℝ) / 4 * (1 - 1 / ((2 * (c₁ : ℝ) + 1) ^ 2)) =
      (c₁ : ℝ) * ((c₁ : ℝ) + 1) / (2 * (c₁ : ℝ) + 1) ^ 2 by
    field_simp [hden2.ne']; ring]
  rw [div_lt_div_iff₀ hden1 hden2]
  have hdiff : (c₁ : ℝ) * ((c₁ : ℝ) + 1) * (2 * (c₁ : ℝ) - 1) ^ 2 -
      ((c₁ : ℝ) - 1) * (c₁ : ℝ) * (2 * (c₁ : ℝ) + 1) ^ 2 = 2 * (c₁ : ℝ) := by ring
  nlinarith

private lemma singleTotalSamples_clipCount_comp_equiv {L : ℕ} (σ : Equiv.Perm (Fin L))
    (m : Fin L → ℕ) (k : ℕ) :
    singleTotalSamples (clipCount (m ∘ σ) (fun _ ↦ k)) =
      singleTotalSamples (clipCount m (fun _ ↦ k)) := by
  rw [singleTotalSamples_def, singleTotalSamples_def]
  simp_rw [clipCount_def, Function.comp_apply]
  exact Equiv.sum_comp σ (fun ℓ ↦ min k (m ℓ))

private lemma singleMaxContrib_comp_equiv {L : ℕ} (σ : Equiv.Perm (Fin L)) (m : Fin L → ℕ) :
    singleMaxContrib (m ∘ σ) = singleMaxContrib m := by
  rw [singleMaxContrib_def, singleMaxContrib_def]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun ℓ _ ↦ ?_
    simpa [singleMaxContrib_def] using le_singleMaxContrib m (σ ℓ)
  · refine Finset.sup_le fun ℓ _ ↦ ?_
    calc
      m ℓ = (m ∘ σ) (σ.symm ℓ) := by simp
      _ ≤ Finset.univ.sup (m ∘ σ) := Finset.le_sup (Finset.mem_univ _)

private lemma singleMinContrib_comp_equiv {L : ℕ} (σ : Equiv.Perm (Fin L)) (m : Fin L → ℕ) :
    singleMinContrib (m ∘ σ) = singleMinContrib m := by
  by_cases hL : L = 0
  · subst hL
    rw [singleMinContrib_def, singleMinContrib_def]
    simp
  · have hpos : 0 < L := Nat.pos_of_ne_zero hL
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    rw [singleMinContrib_def, singleMinContrib_def, dite_eq_left hne, dite_eq_left hne]
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' hne _ fun ℓ _ ↦ ?_
      calc
        Finset.univ.inf' hne (m ∘ σ) ≤ (m ∘ σ) (σ.symm ℓ) :=
          Finset.inf'_le (m ∘ σ) (Finset.mem_univ _)
        _ = m ℓ := by simp
    · refine Finset.le_inf' hne _ fun ℓ _ ↦ ?_
      exact Finset.inf'_le m (Finset.mem_univ (σ ℓ))

private lemma gridScalarSensitivity_singleClippedVar_comp_equiv {L : ℕ}
    (σ : Equiv.Perm (Fin L)) (m : Fin L → ℕ) {U : ℝ} (hU : 0 ≤ U) (k : ℕ) :
    gridScalarSensitivity (singleClippedVar (m := m ∘ σ) (U := U) (fun _ ↦ k)) =
      gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ k)) := by
  rcases Nat.eq_zero_or_pos (singleTotalSamples (clipCount m (fun _ ↦ k))) with h0 | hpos
  · have h0' : singleTotalSamples (clipCount (m ∘ σ) (fun _ ↦ k)) = 0 := by
      rwa [singleTotalSamples_clipCount_comp_equiv]
    have hzero : ∀ {m' : Fin L → ℕ},
        singleTotalSamples (clipCount m' (fun _ ↦ k)) = 0 →
        gridScalarSensitivity (singleClippedVar (m := m') (U := U) (fun _ ↦ k)) = 0 := by
      intro m' hm'
      rw [singleTotalSamples_def] at hm'
      simp_rw [clipCount_def] at hm'
      have hval : ∀ D : GridDataset m' U, singleClippedVar (fun _ ↦ k) D = 0 := by
        intro D; rw [singleClippedVar_def, hm']; simp
      refine le_antisymm ?_ (gridScalarSensitivity_nonneg _)
      rw [gridScalarSensitivity_def]
      refine Real.sSup_le ?_ le_rfl
      rintro _ ⟨D₁, D₂, _, rfl⟩
      rw [hval D₁, hval D₂, sub_self, abs_zero]
    rw [hzero h0', hzero h0]
  · have hpos' : 0 < singleTotalSamples (clipCount (m ∘ σ) (fun _ ↦ k)) := by
      rwa [singleTotalSamples_clipCount_comp_equiv]
    have hL : 0 < L := pos_of_singleTotalSamples_pos hpos
    have htot := singleTotalSamples_clipCount_comp_equiv σ m k
    have hmax : singleMaxContrib (clipCount (m ∘ σ) (fun _ ↦ k)) =
        singleMaxContrib (clipCount m (fun _ ↦ k)) := by
      have h1 := singleMaxContrib_clipCount_uniform hL (m ∘ σ) k
      have h2 := singleMaxContrib_clipCount_uniform hL m k
      rw [show uniformCapClip k = fun _ ↦ k from uniformCapClip_def k] at h1 h2
      rw [h1, h2, singleMaxContrib_comp_equiv]
    rw [lem_vararrsens hU (fun _ ↦ k) hpos', lem_vararrsens hU (fun _ ↦ k) hpos, htot, hmax]

private lemma exists_interval_of_monotone {L : ℕ} (hL : 2 ≤ L) {m : Fin L → ℕ}
    (hm_mono : Monotone m) {k : ℕ} (hk_lo : singleMinContrib m ≤ k)
    (hk_hi : k ≤ singleMaxContrib m) :
    ∃ t : ℕ, ∃ ht : t + 1 < L,
      m ⟨t, by omega⟩ ≤ k ∧ k ≤ m ⟨t + 1, ht⟩ := by
  have hm0_eq : singleMinContrib m = m ⟨0, by omega⟩ := by
    refine le_antisymm (singleMinContrib_le m ⟨0, by omega⟩) ?_
    have hne : (Finset.univ : Finset (Fin L)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    rw [singleMinContrib_def, dite_eq_left hne]
    exact Finset.le_inf' hne m fun ℓ _ ↦ hm_mono (Fin.mk_le_mk.mpr (Nat.zero_le ℓ.1))
  let S : Finset (Fin L) := Finset.univ.filter (fun ℓ : Fin L ↦ m ℓ ≤ k)
  have h0_mem : ⟨0, by omega⟩ ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm0_eq ▸ hk_lo⟩
  obtain ⟨ℓt, hℓt_mem, hℓt_max⟩ := Finset.exists_max_image S (fun ℓ : Fin L ↦ (ℓ : ℕ)) ⟨_, h0_mem⟩
  have hℓt_le : m ℓt ≤ k := (Finset.mem_filter.mp hℓt_mem).2
  by_cases hlast : ℓt.1 + 1 < L
  · refine ⟨ℓt.1, hlast, hℓt_le, ?_⟩
    by_contra hnot
    have hmem' : (⟨ℓt.1 + 1, hlast⟩ : Fin L) ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Nat.lt_of_not_ge hnot).le⟩
    have hle' := hℓt_max _ hmem'
    dsimp at hle'
    omega
  · have hℓt_eq : ℓt = ⟨L - 1, by omega⟩ := by
      refine Fin.ext ?_
      have := ℓt.2
      dsimp
      omega
    have hkeq : k = m ⟨L - 1, by omega⟩ :=
      le_antisymm (hk_hi.trans (by
        obtain ⟨ℓm, hℓm⟩ := exists_eq_singleMaxContrib (by omega : 0 < L) m
        rw [← hℓm]
        exact hm_mono (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt ℓm.2)))) (hℓt_eq ▸ hℓt_le)
    refine ⟨L - 2, by omega, ?_, ?_⟩
    · rw [hkeq]
      exact hm_mono (Fin.mk_le_mk.mpr (by omega))
    · rw [show (⟨L - 2 + 1, by omega⟩ : Fin L) = ⟨L - 1, by omega⟩ from
        Fin.ext (by dsimp; omega), hkeq]

private lemma argmin_last_interval {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hL : 3 ≤ L) (hU : 0 ≤ U) (hm_mono : Monotone m) (hm_pos : ∀ ℓ : Fin L, 0 < m ℓ)
    {k : ℕ} (hk_lo : m ⟨L - 2, by omega⟩ ≤ k) (hk_hi : k ≤ m ⟨L - 1, by omega⟩) :
    gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ m ⟨L - 2, by omega⟩)) ≤
      gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ k)) := by
  let a := m ⟨L - 2, by omega⟩
  let c₁ : ℕ := ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < L - 1), m ℓ
  have ha_pos : 0 < a := hm_pos ⟨L - 2, by omega⟩
  have hk_pos : 0 < k := lt_of_lt_of_le ha_pos hk_lo
  have h0_lt : (⟨0, by omega⟩ : Fin L).1 < L - 1 := by dsimp; omega
  have h2_lt : (⟨L - 2, by omega⟩ : Fin L).1 < L - 1 := by dsimp; omega
  have hc₁_ge : a + 1 ≤ c₁ := by
    have h0mem : ⟨0, by omega⟩ ∈
        Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < L - 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_lt⟩
    have hamem : ⟨L - 2, by omega⟩ ∈
        Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < L - 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2_lt⟩
    have hne : (⟨0, by omega⟩ : Fin L) ≠ ⟨L - 2, by omega⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    have hsum2 : m ⟨0, by omega⟩ + m ⟨L - 2, by omega⟩ ≤ c₁ := by
      have hsub : ({⟨0, by omega⟩, ⟨L - 2, by omega⟩} : Finset (Fin L)) ⊆
          Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < L - 1) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hs := Finset.sum_le_sum_of_subset (f := m) hsub
      rwa [Finset.sum_pair hne] at hs
    have h0pos : 1 ≤ m ⟨0, by omega⟩ := hm_pos ⟨0, by omega⟩
    dsimp [a]
    omega
  have hchar : ∀ x : ℕ, a ≤ x → x ≤ m ⟨L - 1, by omega⟩ → 0 < x →
      singleTotalSamples (clipCount m (fun _ ↦ x)) = c₁ + x ∧
        singleMaxContrib (clipCount m (fun _ ↦ x)) = x := by
    intro x hax hxb hxpos
    have htot : singleTotalSamples (clipCount m (fun _ ↦ x)) = c₁ + x := by
      rw [singleTotalSamples_def]
      have heq : ∀ ℓ : Fin L, clipCount m (fun _ ↦ x) ℓ =
          if (ℓ : ℕ) < L - 1 then m ℓ else x := by
        intro ℓ
        rw [clipCount_def]
        by_cases hℓ : (ℓ : ℕ) < L - 1
        · rw [ite_eq_left hℓ,
            min_eq_right ((hm_mono (by change (ℓ : ℕ) ≤ L - 2; omega)).trans hax)]
        · have hlast : ℓ = ⟨L - 1, by omega⟩ := by
            refine Fin.ext ?_
            have := ℓ.2
            dsimp
            omega
          rw [ite_eq_right hℓ, hlast, min_eq_left hxb]
      simp_rw [heq]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ ⟨L - 1, by omega⟩),
        ite_eq_right (by dsimp; omega)]
      have hfil : Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < L - 1) =
          Finset.univ.erase ⟨L - 1, by omega⟩ := by
        ext ℓ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h heq ↦ by have hval := congrArg Fin.val heq; dsimp at hval; omega,
          fun h ↦ Nat.lt_of_le_of_ne (Nat.le_pred_of_lt ℓ.2) fun heq ↦
            h (Fin.ext (by dsimp; exact heq))⟩
      rw [← hfil]
      have hcongr : ∑ ℓ ∈ Finset.univ.filter (fun ℓ : Fin L ↦ (ℓ : ℕ) < L - 1),
          (if (ℓ : ℕ) < L - 1 then m ℓ else x) = c₁ :=
        Finset.sum_congr rfl fun ℓ hℓ ↦ ite_eq_left (Finset.mem_filter.mp hℓ).2
      rw [hcongr, add_comm]
    have hmax : singleMaxContrib (clipCount m (fun _ ↦ x)) = x := by
      rw [show (fun _ : Fin L ↦ x) = uniformCapClip x from (uniformCapClip_def x).symm,
        singleMaxContrib_clipCount_uniform (by omega) m x]
      exact min_eq_left (hxb.trans (le_singleMaxContrib m ⟨L - 1, by omega⟩))
    exact ⟨htot, hmax⟩
  obtain ⟨htot_a, hmax_a⟩ := hchar a le_rfl (hk_lo.trans hk_hi) ha_pos
  obtain ⟨htot_k, hmax_k⟩ := hchar k hk_lo hk_hi hk_pos
  have ha_sens :
      gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ a)) =
        U ^ 2 * (a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2 := by
    rw [lem_vararrsens hU (fun _ ↦ a) (by omega), htot_a, hmax_a,
      ite_eq_left (by omega : 2 * a < c₁ + a), Nat.cast_add, add_sub_cancel_right]
  rw [show m ⟨L - 2, by omega⟩ = a from rfl, ha_sens,
    lem_vararrsens hU (fun _ ↦ k) (by omega), htot_k, hmax_k]
  have hc₁_pos : (0 : ℝ) < (c₁ : ℝ) := by exact_mod_cast (by omega : 0 < c₁)
  by_cases hk_lt : k < c₁
  · rw [ite_eq_left (by omega : 2 * k < c₁ + k), Nat.cast_add, add_sub_cancel_right]
    have hmono := alpha1_r1_mono hc₁_pos (Nat.cast_nonneg a) (Nat.cast_le.mpr hk_lo)
      (Nat.cast_le.mpr hk_lt.le)
    simpa [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hmono (sq_nonneg U)
  · rw [ite_eq_right (by omega : ¬ 2 * k < c₁ + k)]
    by_cases hev : Even (c₁ + k)
    · rw [ite_eq_left hev]
      have h4 : 4 * (a : ℝ) * (c₁ : ℝ) ≤ ((c₁ : ℝ) + (a : ℝ)) ^ 2 := by
        nlinarith [sq_nonneg ((c₁ : ℝ) - (a : ℝ))]
      have hden : 0 < ((c₁ : ℝ) + (a : ℝ)) ^ 2 := sq_pos_of_pos (by positivity)
      rw [show U ^ 2 * (a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2 =
          U ^ 2 * ((a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2) by ring,
        show U ^ 2 / 4 = U ^ 2 * (1 / 4) by ring]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg U)
      rw [div_le_div_iff₀ hden (by norm_num)]
      linarith
    · rw [ite_eq_right hev]
      have hk_ge : c₁ + 1 ≤ k := by
        by_contra hlt
        have hkeq : k = c₁ := by omega
        subst hkeq
        exact hev ⟨c₁, by omega⟩
      have ha_le_pred : a ≤ c₁ - 1 := by omega
      have hmono := alpha1_r1_mono hc₁_pos (Nat.cast_nonneg a)
        (Nat.cast_le.mpr ha_le_pred) (by exact_mod_cast (by omega : c₁ - 1 ≤ c₁))
      have hodd_tr := odd_transition_lt c₁ (by omega)
      have h2c_pos : (0 : ℝ) < 2 * (c₁ : ℝ) + 1 := by positivity
      have hsum_le : (2 * (c₁ : ℝ) + 1) ^ 2 ≤ ((c₁ + k : ℕ) : ℝ) ^ 2 := by
        have h1 : (2 * (c₁ : ℝ) + 1) ≤ ((c₁ + k : ℕ) : ℝ) := by
          exact_mod_cast (by omega : 2 * c₁ + 1 ≤ c₁ + k)
        exact sq_le_sq' (by linarith) h1
      have hinv_le : 1 / ((c₁ + k : ℕ) : ℝ) ^ 2 ≤ 1 / (2 * (c₁ : ℝ) + 1) ^ 2 :=
        one_div_le_one_div_of_le (sq_pos_of_pos h2c_pos) hsum_le
      have hstep1 : (a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2 ≤
          ((c₁ - 1 : ℕ) : ℝ) * (c₁ : ℝ) / (2 * (c₁ : ℝ) - 1) ^ 2 := by
        rwa [show ((c₁ : ℝ) + ((c₁ - 1 : ℕ) : ℝ)) = 2 * (c₁ : ℝ) - 1 by
          rw [Nat.cast_sub (by omega : 1 ≤ c₁), Nat.cast_one]; ring] at hmono
      have hcomb : (a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2 ≤
          (1 : ℝ) / 4 * (1 - 1 / ((c₁ + k : ℕ) : ℝ) ^ 2) :=
        hstep1.trans (hodd_tr.le.trans (by linarith))
      have hmul := mul_le_mul_of_nonneg_left hcomb (sq_nonneg U)
      linarith [show U ^ 2 * (a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2 =
          U ^ 2 * ((a : ℝ) * (c₁ : ℝ) / ((c₁ : ℝ) + (a : ℝ)) ^ 2) by ring,
        show U ^ 2 / 4 * (1 - 1 / ((c₁ + k : ℕ) : ℝ) ^ 2) =
          U ^ 2 * ((1 : ℝ) / 4 * (1 - 1 / ((c₁ + k : ℕ) : ℝ) ^ 2)) by ring]

private lemma exists_uniformCap_argmin_monotone {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hL : 3 ≤ L) (hU : 0 ≤ U) (hm_mono : Monotone m) (hm_pos : ∀ ℓ : Fin L, 0 < m ℓ) :
    ∃ ℓ₀ : Fin L, ∀ k : ℕ,
      singleMinContrib m ≤ k → k ≤ singleMaxContrib m →
      gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ m ℓ₀)) ≤
        gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ k)) := by
  let f : ℕ → ℝ := fun k ↦ gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ k))
  obtain ⟨ℓ₀, _, hℓ₀⟩ :=
    Finset.exists_min_image Finset.univ (fun ℓ : Fin L ↦ f (m ℓ)) ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  refine ⟨ℓ₀, fun k hk_lo hk_hi ↦ ?_⟩
  obtain ⟨t, ht, hkt1, hkt2⟩ := exists_interval_of_monotone (by omega) hm_mono hk_lo hk_hi
  by_cases ht3 : t + 3 ≤ L
  · have hconc := lem_sensconcave hL hU hm_mono hm_pos ht3
    let a := m ⟨t, by omega⟩
    let b := m ⟨t + 1, ht⟩
    have ha_pos : 0 < a := hm_pos ⟨t, by omega⟩
    have hk_pos : 0 < k := lt_of_lt_of_le ha_pos hkt1
    have hb_pos : 0 < b := lt_of_lt_of_le hk_pos hkt2
    have hsum_pos : ∀ x : ℕ, 0 < x → 0 < ∑ ℓ : Fin L, min x (m ℓ) := fun x hx ↦
      Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
        ⟨⟨0, by omega⟩, Finset.mem_univ _, lt_min hx (hm_pos ⟨0, by omega⟩)⟩
    have hfa : f a = uniformCapVarSensReal m U (a : ℝ) :=
      (uniformCapVarSensReal_eq_gridScalarSensitivity m hU ha_pos (hsum_pos a ha_pos)).symm
    have hfk : f k = uniformCapVarSensReal m U (k : ℝ) :=
      (uniformCapVarSensReal_eq_gridScalarSensitivity m hU hk_pos (hsum_pos k hk_pos)).symm
    have hfb : f b = uniformCapVarSensReal m U (b : ℝ) :=
      (uniformCapVarSensReal_eq_gridScalarSensitivity m hU hb_pos (hsum_pos b hb_pos)).symm
    rcases eq_or_lt_of_le (hkt1.trans hkt2) with hab | hab
    · have hka : k = a := by omega
      change f (m ℓ₀) ≤ f k
      rw [hka]
      exact hℓ₀ ⟨t, by omega⟩ (Finset.mem_univ _)
    · have hab_real : (a : ℝ) < (b : ℝ) := Nat.cast_lt.mpr hab
      have hden_pos : 0 < ((b : ℝ) - (k : ℝ)) + ((k : ℝ) - (a : ℝ)) := by linarith
      have hdiv := (concaveOn_iff_div.mp hconc).2
        (Set.left_mem_Icc.mpr hab_real.le)
        (Set.right_mem_Icc.mpr hab_real.le)
        (sub_nonneg.mpr (Nat.cast_le.mpr hkt2))
        (sub_nonneg.mpr (Nat.cast_le.mpr hkt1))
        hden_pos
      let p : ℝ := ((b : ℝ) - (k : ℝ)) / (((b : ℝ) - (k : ℝ)) + ((k : ℝ) - (a : ℝ)))
      let q : ℝ := ((k : ℝ) - (a : ℝ)) / (((b : ℝ) - (k : ℝ)) + ((k : ℝ) - (a : ℝ)))
      have hp0 : 0 ≤ p := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkt2)) hden_pos.le
      have hq0 : 0 ≤ q := div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hkt1)) hden_pos.le
      have hpq : p + q = 1 := by simp only [p, q, ← add_div, div_self hden_pos.ne']
      have hzk : p * (a : ℝ) + q * (b : ℝ) = (k : ℝ) := by
        simp only [p, q]
        field_simp [hden_pos.ne']
        ring
      simp only [smul_eq_mul] at hdiv
      change p * uniformCapVarSensReal m U (a : ℝ) + q * uniformCapVarSensReal m U (b : ℝ) ≤
          uniformCapVarSensReal m U (p * (a : ℝ) + q * (b : ℝ)) at hdiv
      rw [hzk, ← hfa, ← hfb, ← hfk] at hdiv
      have hm_le_a : f (m ℓ₀) ≤ f a := hℓ₀ ⟨t, by omega⟩ (Finset.mem_univ _)
      have hm_le_b : f (m ℓ₀) ≤ f b := hℓ₀ ⟨t + 1, ht⟩ (Finset.mem_univ _)
      have hlin : f (m ℓ₀) = p * f (m ℓ₀) + q * f (m ℓ₀) := by rw [← add_mul, hpq, one_mul]
      change f (m ℓ₀) ≤ f k
      nlinarith
  · have ht_eq : t = L - 2 := by omega
    subst ht_eq
    have hkt2' : k ≤ m ⟨L - 1, by omega⟩ := by
      rwa [show (⟨L - 2 + 1, ht⟩ : Fin L) = ⟨L - 1, by omega⟩ from
        Fin.ext (by dsimp; omega)] at hkt2
    have hlast := argmin_last_interval hL hU hm_mono hm_pos hkt1 hkt2'
    exact (hℓ₀ ⟨L - 2, by omega⟩ (Finset.mem_univ _)).trans hlast

/-- **Sharp repair for `L ≥ 3` (`app-array-av.tex:45-101`)**: For `3 ≤ L`, `0 ≤ U`, and
positive counts `∀ ℓ, 0 < m ℓ`, there exists a user index `ℓ₀ : Fin L` such that clipping at
uniform cap `m ℓ₀` minimizes `gridScalarSensitivity (singleClippedVar (fun _ ↦ k))` over all
integer caps `k ∈ [singleMinContrib m, singleMaxContrib m]`. -/
theorem exists_uniformCap_argmin_mem_range {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hL : 3 ≤ L) (hU : 0 ≤ U) (hm_pos : ∀ ℓ : Fin L, 0 < m ℓ) :
    ∃ ℓ₀ : Fin L, ∀ k : ℕ,
      singleMinContrib m ≤ k → k ≤ singleMaxContrib m →
      gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ m ℓ₀)) ≤
        gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ k)) := by
  let σ : Equiv.Perm (Fin L) := Tuple.sort m
  have hm'_mono : Monotone (m ∘ σ) := Tuple.monotone_sort m
  have hm'_pos : ∀ ℓ : Fin L, 0 < (m ∘ σ) ℓ := fun ℓ ↦ hm_pos (σ ℓ)
  obtain ⟨ℓ₀', hℓ₀'⟩ := exists_uniformCap_argmin_monotone hL hU hm'_mono hm'_pos
  refine ⟨σ ℓ₀', fun k hk_lo hk_hi ↦ ?_⟩
  rw [← singleMinContrib_comp_equiv σ m] at hk_lo
  rw [← singleMaxContrib_comp_equiv σ m] at hk_hi
  have hle := hℓ₀' k hk_lo hk_hi
  rwa [gridScalarSensitivity_singleClippedVar_comp_equiv σ m hU,
    gridScalarSensitivity_singleClippedVar_comp_equiv σ m hU] at hle

/-! ## Even-sum variance sensitivity comparison and odd-sum counterexample -/

private lemma eta_antitone {M t₁ t₂ : ℝ} (hM : 0 ≤ M) (ht₁ : 2 * M ≤ t₁) (hle : t₁ ≤ t₂)
    (ht₁_pos : 0 < t₁) :
    M * (t₂ - M) / t₂ ^ 2 ≤ M * (t₁ - M) / t₁ ^ 2 := by
  have ht₂_pos : 0 < t₂ := lt_of_lt_of_le ht₁_pos hle
  rw [div_le_div_iff₀ (sq_pos_of_pos ht₂_pos) (sq_pos_of_pos ht₁_pos)]
  have hdiff : M * (t₁ - M) * t₂ ^ 2 - M * (t₂ - M) * t₁ ^ 2 =
      M * (t₂ - t₁) * ((t₁ - M) * (t₂ - M) - M ^ 2) := by ring
  have hfac : 0 ≤ (t₁ - M) * (t₂ - M) - M ^ 2 := by
    have h1 : M ≤ t₁ - M := by linarith
    have h2 : M ≤ t₂ - M := by linarith
    nlinarith
  nlinarith [mul_nonneg (mul_nonneg hM (sub_nonneg.mpr hle)) hfac]

/-- **Even-sum variance sensitivity comparison (`app-array-av.tex:103-143`)**: Whenever
`singleTotalSamples m` is positive and even and `0 ≤ U`, clipping at uniform cap `m ℓ₀` (for any
`ℓ₀ : Fin L`) does not increase the sensitivity of the sample variance. -/
theorem varSensitivity_clip_le_of_even {L : ℕ} {m : Fin L → ℕ} {U : ℝ}
    (hm_even : Even (singleTotalSamples m)) (hU : 0 ≤ U)
    (hm_pos : 0 < singleTotalSamples m) (ℓ₀ : Fin L) :
    gridScalarSensitivity (singleClippedVar (m := m) (U := U) (fun _ ↦ m ℓ₀)) ≤
      gridScalarSensitivity (singleVar (m := m) (U := U)) := by
  rcases Nat.eq_zero_or_pos (m ℓ₀) with hk0 | hk_pos
  · rw [hk0, gridScalarSensitivity_singleClippedVar_zero]
    exact gridScalarSensitivity_nonneg _
  · have hL : 0 < L := pos_of_singleTotalSamples_pos hm_pos
    let k := m ℓ₀
    let S := singleTotalSamples m
    let M := singleMaxContrib m
    let S_clip := singleTotalSamples (clipCount m (fun _ ↦ k))
    have hS_eq : S = ∑ ℓ : Fin L, m ℓ := singleTotalSamples_def m
    have hS_clip_eq : S_clip = ∑ ℓ : Fin L, clipCount m (fun _ ↦ k) ℓ :=
      singleTotalSamples_def _
    have hS_clip_pos : 0 < S_clip := by
      rw [hS_clip_eq]
      refine Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _) ⟨ℓ₀, Finset.mem_univ ℓ₀, ?_⟩
      rw [clipCount_def, min_self]
      exact hk_pos
    have hM_clip : singleMaxContrib (clipCount m (fun _ ↦ k)) = k := by
      have h1 := singleMaxContrib_clipCount_uniform hL m k
      rw [show uniformCapClip k = fun _ ↦ k from uniformCapClip_def k] at h1
      rw [h1, min_eq_left (le_singleMaxContrib m ℓ₀)]
    rw [lem_vararrsens hU (fun _ ↦ k) hS_clip_pos, prop_varsens hU hm_pos, hM_clip]
    change (if 2 * k < S_clip then U ^ 2 * (k : ℝ) * ((S_clip : ℝ) - (k : ℝ)) / (S_clip : ℝ) ^ 2
        else if Even S_clip then U ^ 2 / 4
        else U ^ 2 / 4 * (1 - 1 / (S_clip : ℝ) ^ 2)) ≤
      if 2 * M < S then U ^ 2 * (M : ℝ) * ((S : ℝ) - (M : ℝ)) / (S : ℝ) ^ 2
      else if Even S then U ^ 2 / 4
      else U ^ 2 / 4 * (1 - 1 / (S : ℝ) ^ 2)
    by_cases hM_reg : 2 * M < S
    · rw [ite_eq_left hM_reg]
      have hk_le_M : k ≤ M := le_singleMaxContrib m ℓ₀
      rcases eq_or_lt_of_le hk_le_M with hkM | hkM
      · have hclip_eq : clipCount m (fun _ ↦ k) = m := by
          funext ℓ
          rw [clipCount_def, hkM, min_eq_right (le_singleMaxContrib m ℓ)]
        have hSeq : S_clip = S := by simp only [S_clip, S, hclip_eq]
        rw [hkM, hSeq, ite_eq_left hM_reg]
      · obtain ⟨ℓ_max, hℓ_max⟩ := exists_eq_singleMaxContrib hL m
        have hS_clip_gt : 2 * k < S_clip := by
          by_contra hnot
          have hS_clip_le : S_clip ≤ 2 * k := Nat.le_of_not_lt hnot
          by_cases hex : ∃ ℓ₁ : Fin L, ℓ₁ ≠ ℓ_max ∧ k ≤ m ℓ₁
          · rcases hex with ⟨ℓ₁, hne, hℓ₁⟩
            have hge2 : 2 * k ≤ S_clip := by
              have hsub : ({ℓ_max, ℓ₁} : Finset (Fin L)) ⊆ Finset.univ := Finset.subset_univ _
              have hs := Finset.sum_le_sum_of_subset (f := clipCount m (fun _ ↦ k)) hsub
              rw [Finset.sum_pair hne.symm, clipCount_def, clipCount_def,
                hℓ_max, min_eq_left hkM.le, min_eq_left hℓ₁] at hs
              rw [hS_clip_eq]
              exact (by omega : 2 * k ≤ k + k).trans hs
            have hsum_erase : ∑ ℓ ∈ (Finset.univ \ {ℓ_max, ℓ₁}), clipCount m (fun _ ↦ k) ℓ = 0 := by
              have htot : ∑ ℓ ∈ (Finset.univ \ {ℓ_max, ℓ₁}), clipCount m (fun _ ↦ k) ℓ +
                  ∑ ℓ ∈ ({ℓ_max, ℓ₁} : Finset (Fin L)), clipCount m (fun _ ↦ k) ℓ = S_clip := by
                rw [Finset.sum_sdiff (Finset.subset_univ _), hS_clip_eq]
              have hs_pair : ∑ ℓ ∈ ({ℓ_max, ℓ₁} : Finset (Fin L)), clipCount m (fun _ ↦ k) ℓ =
                  2 * k := by
                rw [Finset.sum_pair hne.symm, clipCount_def, clipCount_def,
                  hℓ_max, min_eq_left hkM.le, min_eq_left hℓ₁]
                omega
              omega
            have hall_zero : ∀ ℓ ∈ (Finset.univ \ {ℓ_max, ℓ₁}), m ℓ = 0 := by
              intro ℓ hℓ
              have h0 := (Finset.sum_eq_zero_iff.mp hsum_erase) ℓ hℓ
              rw [clipCount_def] at h0
              omega
            have hS_le : S ≤ 2 * M := by
              rw [hS_eq, ← Finset.sum_sdiff (Finset.subset_univ {ℓ_max, ℓ₁}),
                Finset.sum_eq_zero hall_zero, zero_add, Finset.sum_pair hne.symm, hℓ_max]
              have hle1 : m ℓ₁ ≤ M := le_singleMaxContrib m ℓ₁
              omega
            exact hM_reg.not_ge hS_le
          · push Not at hex
            have hS_lt : S < 2 * M := by
              have h1 : ∀ ℓ ∈ Finset.univ.erase ℓ_max,
                  m ℓ = clipCount m (fun _ ↦ k) ℓ := by
                intro ℓ hℓ
                rw [clipCount_def, min_eq_right (hex ℓ (Finset.ne_of_mem_erase hℓ)).le]
              have hsum_eq : ∑ ℓ ∈ Finset.univ.erase ℓ_max, m ℓ =
                  ∑ ℓ ∈ Finset.univ.erase ℓ_max, clipCount m (fun _ ↦ k) ℓ :=
                Finset.sum_congr rfl h1
              have htot_m : S = M +
                  ∑ ℓ ∈ Finset.univ.erase ℓ_max, clipCount m (fun _ ↦ k) ℓ := by
                rw [hS_eq, ← Finset.add_sum_erase Finset.univ m (Finset.mem_univ ℓ_max)]
                dsimp only [M]
                rw [← hℓ_max, hsum_eq]
              have htot_c : S_clip = k +
                  ∑ ℓ ∈ Finset.univ.erase ℓ_max, clipCount m (fun _ ↦ k) ℓ := by
                rw [hS_clip_eq,
                  ← Finset.add_sum_erase Finset.univ (fun ℓ ↦ clipCount m (fun _ ↦ k) ℓ)
                    (Finset.mem_univ ℓ_max),
                  clipCount_def, hℓ_max, min_eq_left hkM.le]
              omega
            exact hM_reg.not_ge hS_lt.le
        rw [ite_eq_left hS_clip_gt]
        let B : Finset (Fin L) := Finset.univ.filter (fun ℓ : Fin L ↦ m ℓ < k)
        let Bc : Finset (Fin L) := Finset.univ.filter (fun ℓ : Fin L ↦ k ≤ m ℓ)
        let c : ℕ := ∑ ℓ ∈ B, m ℓ
        let r : ℕ := Bc.card
        have hdisj : Disjoint B Bc := by
          rw [Finset.disjoint_left]
          intro ℓ h1 h2
          have := (Finset.mem_filter.mp h1).2
          have := (Finset.mem_filter.mp h2).2
          omega
        have hunion : B ∪ Bc = Finset.univ := by
          ext ℓ
          simp only [B, Bc, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          exact lt_or_ge (m ℓ) k
        have hS_split : S = c + ∑ ℓ ∈ Bc, m ℓ := by
          rw [hS_eq, ← hunion, Finset.sum_union hdisj]
        have hS_clip_split : S_clip = c + r * k := by
          have hB : ∑ ℓ ∈ B, clipCount m (fun _ ↦ k) ℓ = c := Finset.sum_congr rfl fun ℓ hℓ ↦ by
            rw [clipCount_def, min_eq_right (Finset.mem_filter.mp hℓ).2.le]
          have hBc : ∑ ℓ ∈ Bc, clipCount m (fun _ ↦ k) ℓ = r * k := by
            have heq : ∀ ℓ ∈ Bc, clipCount m (fun _ ↦ k) ℓ = k := fun ℓ hℓ ↦ by
              rw [clipCount_def, min_eq_left (Finset.mem_filter.mp hℓ).2]
            rw [Finset.sum_congr rfl heq, Finset.sum_const, smul_eq_mul]
          rw [hS_clip_eq, ← hunion, Finset.sum_union hdisj, hB, hBc]
        have hr_pos : 1 ≤ r := Finset.card_pos.mpr
          ⟨ℓ_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_max ▸ hkM.le⟩⟩
        rcases eq_or_lt_of_le hr_pos with hr1 | hr2
        · have hBc_eq : Bc = {ℓ_max} := Finset.card_eq_one.mp hr1.symm |> fun ⟨ℓ', hℓ'⟩ ↦ by
            have hmem : ℓ_max ∈ Bc := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hℓ_max ▸ hkM.le⟩
            rw [hℓ', Finset.mem_singleton] at hmem
            rwa [← hmem] at hℓ'
          have hS_r1 : S = c + M := by
            rw [hS_split, hBc_eq, Finset.sum_singleton, hℓ_max]
          have hS_clip_r1 : S_clip = c + k := by
            rw [hS_clip_split, ← hr1, one_mul]
          have hM_lt_c : M < c := by omega
          have hmono := alpha1_r1_mono (by exact_mod_cast (by omega : 0 < c))
            (Nat.cast_nonneg k) (Nat.cast_le.mpr hkM.le) (Nat.cast_le.mpr hM_lt_c.le)
          rw [hS_clip_r1, hS_r1, Nat.cast_add, Nat.cast_add, add_sub_cancel_right,
            add_sub_cancel_right]
          simpa [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hmono (sq_nonneg U)
        · have hS_le_crM : S ≤ c + r * M := by
            have hsum_Bc : ∑ ℓ ∈ Bc, m ℓ ≤ r * M := by
              calc
                ∑ ℓ ∈ Bc, m ℓ ≤ ∑ _ℓ ∈ Bc, M :=
                  Finset.sum_le_sum fun ℓ _ ↦ le_singleMaxContrib m ℓ
                _ = r * M := by rw [Finset.sum_const, smul_eq_mul]
            omega
          have hS_le_real : (S : ℝ) ≤ ((c + r * M : ℕ) : ℝ) := Nat.cast_le.mpr hS_le_crM
          have heta := eta_antitone (Nat.cast_nonneg M) (by exact_mod_cast hM_reg.le)
            hS_le_real (Nat.cast_pos.mpr hm_pos)
          have hr_real : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
          have hk_real : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk_pos
          have hmono := alpha1_rge2_mono (c := (c : ℝ)) (r := (r : ℝ)) (Nat.cast_nonneg c)
            (by exact_mod_cast (by omega : 2 ≤ r)) (Nat.cast_nonneg k) (Nat.cast_le.mpr hkM.le)
            (by positivity)
          have hgoal_div :
              (k : ℝ) * ((S_clip : ℝ) - (k : ℝ)) / (S_clip : ℝ) ^ 2 ≤
                (M : ℝ) * ((S : ℝ) - (M : ℝ)) / (S : ℝ) ^ 2 := by
            have hclip_id : (k : ℝ) * ((S_clip : ℝ) - (k : ℝ)) / (S_clip : ℝ) ^ 2 =
                (k : ℝ) * ((c : ℝ) + ((r : ℝ) - 1) * (k : ℝ)) /
                  ((c : ℝ) + (r : ℝ) * (k : ℝ)) ^ 2 := by
              rw [hS_clip_split, Nat.cast_add, Nat.cast_mul]; ring
            have hM_id : (M : ℝ) * (((c + r * M : ℕ) : ℝ) - (M : ℝ)) /
                  ((c + r * M : ℕ) : ℝ) ^ 2 =
                (M : ℝ) * ((c : ℝ) + ((r : ℝ) - 1) * (M : ℝ)) /
                  ((c : ℝ) + (r : ℝ) * (M : ℝ)) ^ 2 := by
              rw [Nat.cast_add, Nat.cast_mul]; ring
            rw [hclip_id]
            exact hmono.trans (hM_id ▸ heta)
          simpa [mul_div_assoc, mul_assoc] using mul_le_mul_of_nonneg_left hgoal_div (sq_nonneg U)
    · rw [ite_eq_right hM_reg, ite_eq_left hm_even]
      by_cases hclip_reg : 2 * k < S_clip
      · rw [ite_eq_left hclip_reg]
        have h4 : 4 * (k : ℝ) * ((S_clip : ℝ) - (k : ℝ)) ≤ (S_clip : ℝ) ^ 2 := by
          nlinarith [sq_nonneg ((S_clip : ℝ) - 2 * (k : ℝ))]
        have hden : 0 < (S_clip : ℝ) ^ 2 := sq_pos_of_pos (Nat.cast_pos.mpr hS_clip_pos)
        rw [show U ^ 2 * (k : ℝ) * ((S_clip : ℝ) - (k : ℝ)) / (S_clip : ℝ) ^ 2 =
            U ^ 2 * ((k : ℝ) * ((S_clip : ℝ) - (k : ℝ)) / (S_clip : ℝ) ^ 2) by ring,
          show U ^ 2 / 4 = U ^ 2 * (1 / 4) by ring]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg U)
        rw [div_le_div_iff₀ hden (by norm_num)]
        linarith
      · rw [ite_eq_right hclip_reg]
        by_cases hev_c : Even S_clip
        · rw [ite_eq_left hev_c]
        · rw [ite_eq_right hev_c]
          have hsub : 1 - 1 / (S_clip : ℝ) ^ 2 ≤ 1 := by
            have : 0 ≤ 1 / (S_clip : ℝ) ^ 2 := by positivity
            linarith
          nlinarith [sq_nonneg U]

/-- **Odd-sum counterexample (`app-array-av.tex:103-143`)**: The evenness hypothesis on
`singleTotalSamples m` in `varSensitivity_clip_le_of_even` is sharp; for `m = ![1, 4]` (odd sum
`5`), `U = 1`, and `ℓ₀ = 0`, uniform clipping at `m 0 = 1` strictly increases variance sensitivity
from `6 / 25` to `1 / 4`. -/
theorem disproof_varSensitivity_clip_le_of_odd :
    let m : Fin 2 → ℕ := ![1, 4]
    Odd (singleTotalSamples m) ∧
    gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m 0)) = 1 / 4 ∧
    gridScalarSensitivity (singleVar (m := m) (U := 1)) = 6 / 25 ∧
    ¬ (gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m 0)) ≤
      gridScalarSensitivity (singleVar (m := m) (U := 1))) := by
  intro m
  have htot : singleTotalSamples m = 5 := by rw [singleTotalSamples_def]; decide
  have hmax : singleMaxContrib m = 4 := by rw [singleMaxContrib_def]; decide
  have hclip_tot : singleTotalSamples (clipCount m (fun _ ↦ 1)) = 2 := by
    rw [singleTotalSamples_def, clipCount_eq_min]; decide
  have hclip_max : singleMaxContrib (clipCount m (fun _ ↦ 1)) = 1 := by
    rw [singleMaxContrib_def, clipCount_eq_min]; decide
  have hodd : Odd (singleTotalSamples m) := by rw [htot]; exact ⟨2, rfl⟩
  have hclip :
      gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m 0)) = 1 / 4 := by
    change gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ 1)) = 1 / 4
    rw [lem_vararrsens zero_le_one (fun _ ↦ 1) (by omega), hclip_tot, hclip_max]
    norm_num
  have hvar : gridScalarSensitivity (singleVar (m := m) (U := 1)) = 6 / 25 := by
    rw [prop_varsens zero_le_one (by omega), htot, hmax]
    norm_num
  exact ⟨hodd, hclip, hvar, by rw [hclip, hvar]; norm_num⟩

/-! ## Non-vacuity witness -/

/-- Non-vacuity witness jointly instantiating `meanSensitivity_clip_le`, `lem_sensconcave`,
`exists_uniformCap_argmin_mem_range`, and `varSensitivity_clip_le_of_even` on `m = ![1, 2, 3]`
with `U = 1`. -/
theorem nonvacuity_specialClipping :
    let m : Fin 3 → ℕ := ![1, 2, 3]
    Even (singleTotalSamples m) ∧ Monotone m ∧ (∀ ℓ : Fin 3, 0 < m ℓ) ∧
      gridScalarSensitivity (singleClippedMean (m := m) (U := 1) (uniformCapClip 2)) ≤
        gridScalarSensitivity (singleMean (m := m) (U := 1)) ∧
      ConcaveOn ℝ (Set.Icc (m 0 : ℝ) (m 1 : ℝ)) (uniformCapVarSensReal m 1) ∧
      (∃ ℓ₀ : Fin 3, ∀ k : ℕ, singleMinContrib m ≤ k → k ≤ singleMaxContrib m →
        gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m ℓ₀)) ≤
          gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ k))) ∧
      (∀ ℓ₀ : Fin 3,
        gridScalarSensitivity (singleClippedVar (m := m) (U := 1) (fun _ ↦ m ℓ₀)) ≤
          gridScalarSensitivity (singleVar (m := m) (U := 1))) := by
  intro m
  have htot : singleTotalSamples m = 6 := by rw [singleTotalSamples_def]; decide
  have hev : Even (singleTotalSamples m) := by rw [htot]; exact ⟨3, rfl⟩
  have hmono : Monotone m := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp only [Fin.le_def] at hij <;> dsimp [m] <;> omega
  have hpos : ∀ ℓ : Fin 3, 0 < m ℓ := fun ℓ ↦ by fin_cases ℓ <;> decide
  have hmax : singleMaxContrib m = 3 := by rw [singleMaxContrib_def]; decide
  exact ⟨hev, hmono, hpos,
    meanSensitivity_clip_le zero_le_one (by omega) (by decide) (by omega),
    lem_sensconcave (by decide) zero_le_one hmono hpos (t := 0) (by decide),
    exists_uniformCap_argmin_mem_range (by decide) zero_le_one hpos,
    fun ℓ₀ ↦ varSensitivity_clip_le_of_even hev zero_le_one (by omega) ℓ₀⟩

end

end Papers.arxiv_2405_06261

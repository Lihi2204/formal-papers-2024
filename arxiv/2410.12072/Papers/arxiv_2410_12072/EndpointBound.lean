module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Tanganelli Castrillón, "An improved
   stability result for Grünbaum's inequality", arXiv:2410.12072,
   https://arxiv.org/abs/2410.12072, DOI: https://doi.org/10.1007/s12220-025-02079-0. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_12072.ComparisonModel

/-!
# Section-3 Endpoint Stability Estimate (`b' - b`)

Proof of the right-endpoint stability bound (Section 3, Proposition `\ref{bprimebbound}`) for
Luca Tanganelli Castrillón, *An improved stability result for Grünbaum's inequality*
(`arXiv:2410.12072`), proved in Lean with standard Lean axioms:

1. **Grünbaum excess root `excessRoot` (`d`)**: definition
   `d = (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}) ^ (1 / n) - q_n ^ (1 / n)`, nonnegativity, strict
   upper bound `< 1`, and the linear comparison `d ≤ 3 * (|K ∩ H^+| - q_n)`.
2. **Comparison L1 and first-moment estimates**: the tail lower bound
   `1 / 3 * ((b' - b) / b') ^ n ≤ ∫ x, |c(x) ^ (n - 1) - g(x) ^ (n - 1)|`, exact first-moment
   evaluation `∫ x, x * c(x) ^ (n - 1) = (b' - a') * d`, and the difference first-moment bound
   `∫ x, x * (c(x) ^ (n - 1) - g(x) ^ (n - 1)) ≤ 4 * n ^ 2 * d`.
3. **Halfline splitting and endpoint bound**: splitting `c^(n-1) - g^(n-1)` at `0`, applying the
   sign-change L1 lemma on `(-∞, 0)` (at `w = a'`) and `[0, ∞)` (at `w = v`) to obtain
   `∫ x, |c(x) ^ (n - 1) - g(x) ^ (n - 1)| ≤ 16 * n ^ (3 / 2) * Real.sqrt d`, and deducing
   `b' - b ≤ 288 * n ^ 2 * d ^ (1 / (2 * n))`.

## Main declarations (inside `Papers.arxiv_2410_12072`)

- **Grünbaum excess root**: `excessRoot`, `excessRoot_def`,
  `IsNormalizedBody.excessRoot_nonneg`, `IsNormalizedBody.excessRoot_lt_one`,
  `IsNormalizedBody.excessRoot_le_one`, `IsNormalizedBody.excessRoot_le_three_mul`.
- **Tail lower bound & first moment**: `IsNormalizedBody.modelRad_sub_sectionVol_l1_ge`,
  `IsNormalizedBody.integral_mul_modelRad_pow`,
  `IsNormalizedBody.integral_mul_modelRad_pow_sub_sectionVol_le`.
- **Difference L1 and endpoint stability**:
  `IsNormalizedBody.integral_abs_modelRad_pow_sub_sectionVol_le`,
  `IsNormalizedBody.modelRight_sub_supportMax_le`.

## Source correspondence

`main.tex`, Section 3 (`arXiv:2410.12072`):
- Definition of `d` (line 355): `excessRoot`.
- Equation `\eqref{remember}` (line 360): `IsNormalizedBody.modelRad_sub_sectionVol_l1_ge`.
- First-moment evaluation and `\eqref{intxhbound}` (lines 364–376):
  `IsNormalizedBody.integral_mul_modelRad_pow`,
  `IsNormalizedBody.integral_mul_modelRad_pow_sub_sectionVol_le`.
- Splitting `h = h_1 + h_2`, `\eqref{intxhibound}`, `\eqref{abshbound}`, `\eqref{inthbound}`
  (lines 377–392): `IsNormalizedBody.integral_abs_modelRad_pow_sub_sectionVol_le`.
- Proposition `\ref{bprimebbound}` (lines 354–356, 393–397):
  `IsNormalizedBody.modelRight_sub_supportMax_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_12072

open Convex MeasureTheory Set
open scoped RealInnerProductSpace

section ExcessRoot

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The $n$-th root Grünbaum excess
`d = (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}) ^ (1 / n) - (grunbaumConst n) ^ (1 / n)`. -/
noncomputable def excessRoot (e : E) (K : Set E) : ℝ :=
  (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}) ^ (1 / (Module.finrank ℝ E : ℝ)) -
    (grunbaumConst (Module.finrank ℝ E)) ^ (1 / (Module.finrank ℝ E : ℝ))

/-- Definitional unfolding lemma for `excessRoot`. -/
theorem excessRoot_def (e : E) (K : Set E) :
    excessRoot e K =
      (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}) ^ (1 / (Module.finrank ℝ E : ℝ)) -
        (grunbaumConst (Module.finrank ℝ E)) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
  rfl

/-- Nonnegativity of `excessRoot e K` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.excessRoot_nonneg {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    0 ≤ excessRoot e K := by
  rw [excessRoot_def, sub_nonneg]
  exact Real.rpow_le_rpow (grunbaumConst_pos (by omega)).le
    (hK.grunbaumConst_le_halfspace_nonneg hd) (by positivity)

/-- Strict upper bound `excessRoot e K < 1` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.excessRoot_lt_one {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    excessRoot e K < 1 := by
  rw [excessRoot_def]
  have h1 : (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}) ^ (1 / (Module.finrank ℝ E : ℝ)) ≤ 1 :=
    Real.rpow_le_one measureReal_nonneg (hK.halfspace_nonneg_lt_one hd).le (by positivity)
  have hq : 0 < (grunbaumConst (Module.finrank ℝ E)) ^ (1 / (Module.finrank ℝ E : ℝ)) :=
    Real.rpow_pos_of_pos (grunbaumConst_pos (by omega)) _
  linarith

/-- Upper bound `excessRoot e K ≤ 1` for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.excessRoot_le_one {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    excessRoot e K ≤ 1 :=
  (hK.excessRoot_lt_one hd).le

/-- Linear comparison `excessRoot e K ≤ 3 * (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst n)`
for a normalized body in dimension `n ≥ 2`. -/
theorem IsNormalizedBody.excessRoot_le_three_mul {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    excessRoot e K ≤
      3 * (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} - grunbaumConst (Module.finrank ℝ E)) := by
  rw [excessRoot_def]
  exact rpow_sub_grunbaumConst_le hd (hK.grunbaumConst_le_halfspace_nonneg hd)
    (hK.halfspace_nonneg_lt_one hd).le

end ExcessRoot

section EndpointStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Tail $L^1$ lower bound for the comparison-profile discrepancy:
`1 / 3 * ((b' - b) / b') ^ n ≤ ∫ x, |modelRad e K x ^ (n - 1) - sectionVol e K x|`. -/
theorem IsNormalizedBody.modelRad_sub_sectionVol_l1_ge {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    (1 : ℝ) / 3 *
        ((modelRight e K - supportMax e K) / modelRight e K) ^ Module.finrank ℝ E ≤
      ∫ x, |modelRad e K x ^ (Module.finrank ℝ E - 1) - sectionVol e K x| := by
  set b := supportMax e K
  set b' := modelRight e K
  set n := Module.finrank ℝ E
  have ha' : modelLeft e K < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hbb' : b ≤ b' := hK.supportMax_le_modelRight hd
  have hint : Integrable (fun x ↦ |modelRad e K x ^ (n - 1) - sectionVol e K x|) :=
    ((integrable_modelRad_pow e K hd).sub (integrable_sectionVol hK.isCompact hK.norm_eq_one)).abs
  have htail_le : ∫ x in Ioc b b', |modelRad e K x ^ (n - 1) - sectionVol e K x| ≤
      ∫ x, |modelRad e K x ^ (n - 1) - sectionVol e K x| :=
    setIntegral_le_integral hint (ae_of_all _ fun _ ↦ abs_nonneg _)
  have htail_eq : ∫ x in Ioc b b', |modelRad e K x ^ (n - 1) - sectionVol e K x| =
      ∫ x in Icc b b', modelRad e K x ^ (n - 1) := by
    rw [integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hnot : x ∉ Icc (supportMin e K) b := fun hm ↦ (not_le_of_gt hx.1) hm.2
    rw [sectionVol_eq_zero_of_notMem_Icc hK.isBounded hK.norm_eq_one hnot, sub_zero,
      abs_of_nonneg (pow_nonneg (modelRad_nonneg e K x) _)]
  have heval : ∫ x in Icc b b', modelRad e K x ^ (n - 1) =
      volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} * ((b' - b) / b') ^ n := by
    rw [hK.setIntegral_Icc_modelRad_pow hd (ha'.trans hb).le hbb']
    have hcoeff : sectionVol e K 0 * b' / (n : ℝ) = volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
      dsimp only [b', n]
      rw [modelRight_def]
      have hk0 : sectionVol e K 0 ≠ 0 := (hK.sectionVol_zero_pos hd).ne'
      have hn0 : (Module.finrank ℝ E : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hk0, hn0]
    have hsub : 1 - b / b' = (b' - b) / b' := by field_simp [hb'.ne']
    rw [hcoeff, hsub]
  have hq : (1 : ℝ) / 3 ≤ volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} :=
    (hK.one_div_three_lt_halfspace_nonneg hd).le
  have hpow_nn : 0 ≤ ((b' - b) / b') ^ n := pow_nonneg (div_nonneg (sub_nonneg.mpr hbb') hb'.le) _
  have hbound : (1 : ℝ) / 3 * ((b' - b) / b') ^ n ≤
      volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} * ((b' - b) / b') ^ n :=
    mul_le_mul_of_nonneg_right hq hpow_nn
  linarith

/-- Exact first-moment evaluation of the comparison profile:
`∫ x, x * modelRad e K x ^ (n - 1) = (modelRight e K - modelLeft e K) * excessRoot e K`. -/
theorem IsNormalizedBody.integral_mul_modelRad_pow {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x, x * modelRad e K x ^ (Module.finrank ℝ E - 1) =
      (modelRight e K - modelLeft e K) * excessRoot e K := by
  set a' := modelLeft e K
  set b' := modelRight e K
  set n := Module.finrank ℝ E
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hab' : a' < b' := ha'.trans hb'
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hk0_pos : 0 < sectionVol e K 0 := hK.sectionVol_zero_pos hd
  have hind : (fun x ↦ x * modelRad e K x ^ (n - 1)) =
      (Icc a' b').indicator
        (fun x ↦ x * (sectionRad e K 0 * (1 - x / b')) ^ (n - 1)) := by
    ext x
    by_cases hx : x ∈ Icc a' b'
    · rw [indicator_of_mem hx, modelRad_of_mem hx]
      congr 2
      field_simp [(hK.modelRight_pos hd).ne']
      ring
    · rw [indicator_of_notMem hx, modelRad_of_notMem hx, zero_pow (by omega : n - 1 ≠ 0), mul_zero]
  rw [hind, integral_indicator measurableSet_Icc,
    integral_mul_one_sub_div_pow_right hb' hab'.le]
  have hn_cast : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, sub_add_cancel]
  have hn_cast2 : ((n - 1 : ℕ) : ℝ) + 2 = (n : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have hvol_eq : sectionRad e K 0 ^ (n - 1) * b' / ((n - 1 : ℕ) + 1 : ℝ) *
      (1 - a' / b') ^ ((n - 1) + 1) = 1 := by
    have h1 := hK.setIntegral_Icc_modelRad_pow hd le_rfl hab'.le
    have h2 := hK.setIntegral_Icc_modelLeft_modelRight_modelRad_pow hd
    rw [h1] at h2
    rw [hn_cast, Nat.sub_add_cancel (by omega : 1 ≤ n), sectionRad_pow_eq hd K 0]
    exact h2
  rw [hvol_eq, one_mul, hn_cast2]
  have hdiff_pow : (b' - a') ^ n = (n : ℝ) * b' ^ (n - 1) / sectionVol e K 0 := by
    have hdiff : b' - a' = ((n : ℝ) * b' ^ (n - 1) / sectionVol e K 0) ^ (1 / (n : ℝ)) := by
      dsimp only [a', b', n]
      rw [modelLeft_def, sub_sub_cancel]
    rw [hdiff, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      one_div_mul_cancel hn_pos.ne', Real.rpow_one]
  have hratio_pow : (b' / (b' - a')) ^ n = volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
    have hbm1 : b' ^ (n - 1) ≠ 0 := pow_ne_zero _ hb'.ne'
    have h1 : (b' / (b' - a')) ^ n = b' * sectionVol e K 0 / (n : ℝ) := by
      have hb_split : b' ^ n = b' * b' ^ (n - 1) := by
        have hn1 : n = (n - 1) + 1 := by omega
        nth_rw 1 [hn1, pow_succ']
      rw [div_pow, hdiff_pow, hb_split]
      field_simp [hk0_pos.ne', hn_pos.ne', hbm1]
    rw [h1]
    dsimp only [b', n] at hn_pos ⊢
    rw [modelRight_def]
    field_simp [hk0_pos.ne', hn_pos.ne']
  have hratio_root : b' / (b' - a') =
      (volume.real {x ∈ K | 0 ≤ ⟪e, x⟫}) ^ (1 / (n : ℝ)) := by
    rw [← hratio_pow, one_div]
    exact (Real.pow_rpow_inv_natCast (div_nonneg hb'.le (sub_pos.mpr hab').le) (by omega)).symm
  have hq_root : (n : ℝ) / ((n : ℝ) + 1) = (grunbaumConst n) ^ (1 / (n : ℝ)) := by
    rw [grunbaumConst_def, one_div]
    exact (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
  rw [excessRoot_def, ← hratio_root, ← hq_root]
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  field_simp [(sub_pos.mpr hab').ne', hn1_pos.ne']
  ring

/-- First-moment upper bound for the comparison-profile discrepancy:
`∫ x, x * (modelRad e K x ^ (n - 1) - sectionVol e K x) ≤ 4 * n ^ 2 * excessRoot e K`. -/
theorem IsNormalizedBody.integral_mul_modelRad_pow_sub_sectionVol_le {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x, x * (modelRad e K x ^ (Module.finrank ℝ E - 1) - sectionVol e K x) ≤
      4 * (Module.finrank ℝ E : ℝ) ^ 2 * excessRoot e K := by
  set n := Module.finrank ℝ E
  have hrew : (fun x ↦ x * (modelRad e K x ^ (n - 1) - sectionVol e K x)) =
      fun x ↦ x * modelRad e K x ^ (n - 1) - x * sectionVol e K x :=
    funext fun x ↦ by ring
  rw [hrew, integral_sub (integrable_mul_modelRad_pow e K hd)
      (integrable_mul_sectionVol hK.isCompact hK.norm_eq_one),
    integral_mul_sectionVol_eq_zero hK.isCompact hK.barycenter_eq_zero hK.norm_eq_one,
    sub_zero, hK.integral_mul_modelRad_pow hd]
  have hb'_le : modelRight e K ≤ 3 * (n : ℝ) ^ 2 :=
    hK.modelRight_le_three_mul_finrank_sq hd
  have ha'_ge : -(n : ℝ) ≤ modelLeft e K :=
    (hK.neg_finrank_lt_supportMin hd).le.trans (hK.supportMin_le_modelLeft hd)
  have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    nlinarith
  have hwidth : modelRight e K - modelLeft e K ≤ 4 * (n : ℝ) ^ 2 := by linarith
  exact mul_le_mul_of_nonneg_right hwidth (hK.excessRoot_nonneg hd)

/-- Total $L^1$ bound for the comparison-profile discrepancy:
`∫ x, |modelRad e K x ^ (n - 1) - sectionVol e K x| ≤`
`16 * n ^ (3 / 2) * Real.sqrt (excessRoot e K)`. -/
theorem IsNormalizedBody.integral_abs_modelRad_pow_sub_sectionVol_le {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    ∫ x, |modelRad e K x ^ (Module.finrank ℝ E - 1) - sectionVol e K x| ≤
      16 * (Module.finrank ℝ E : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (excessRoot e K) := by
  set n := Module.finrank ℝ E
  set a' := modelLeft e K
  set b := supportMax e K
  set b' := modelRight e K
  set d := excessRoot e K
  have ha' : a' < 0 := hK.modelLeft_lt_zero hd
  have hb : 0 < b := hK.zero_lt_supportMax
  have hbb' : b ≤ b' := hK.supportMax_le_modelRight hd
  let h : ℝ → ℝ := fun x ↦ modelRad e K x ^ (n - 1) - sectionVol e K x
  let h₁ : ℝ → ℝ := (Iio (0 : ℝ)).indicator h
  let h₂ : ℝ → ℝ := (Ici (0 : ℝ)).indicator h
  have hh_int : Integrable h :=
    (integrable_modelRad_pow e K hd).sub (integrable_sectionVol hK.isCompact hK.norm_eq_one)
  have hxh_int : Integrable (fun x ↦ x * h x) := by
    have heq : (fun x ↦ x * h x) =
        fun x ↦ x * modelRad e K x ^ (n - 1) - x * sectionVol e K x :=
      funext fun x ↦ by dsimp only [h]; ring
    rw [heq]
    exact (integrable_mul_modelRad_pow e K hd).sub
      (integrable_mul_sectionVol hK.isCompact hK.norm_eq_one)
  have hh₁_int : Integrable h₁ := hh_int.indicator measurableSet_Iio
  have hh₂_int : Integrable h₂ := hh_int.indicator measurableSet_Ici
  have hxh₁_int : Integrable (fun x ↦ x * h₁ x) := by
    have heq : (fun x ↦ x * h₁ x) = (Iio (0 : ℝ)).indicator (fun x ↦ x * h x) := by
      ext x; by_cases hx : x < 0 <;> simp [h₁, hx]
    rw [heq]
    exact hxh_int.indicator measurableSet_Iio
  have hxh₂_int : Integrable (fun x ↦ x * h₂ x) := by
    have heq : (fun x ↦ x * h₂ x) = (Ici (0 : ℝ)).indicator (fun x ↦ x * h x) := by
      ext x; by_cases hx : 0 ≤ x <;> simp [h₂, hx]
    rw [heq]
    exact hxh_int.indicator measurableSet_Ici
  have hh₁_zero : ∫ x, h₁ x = 0 := by
    rw [integral_indicator measurableSet_Iio,
      integral_sub (integrable_modelRad_pow e K hd).integrableOn
        (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn]
    have hc_left : ∫ x in Iio (0 : ℝ), modelRad e K x ^ (n - 1) =
        volume.real {x ∈ K | ⟪e, x⟫ ≤ 0} := by
      rw [setIntegral_congr_set Iio_ae_eq_Iic, ← hK.setIntegral_Icc_modelLeft_zero_modelRad_pow hd,
        ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Icc]
      congr 1; ext x; dsimp only [a', b', n]
      by_cases hx0 : x ≤ 0
      · by_cases hxa' : modelLeft e K ≤ x
        · simp [hx0, hxa']
        · simp [hx0, hxa', zero_pow (by omega : Module.finrank ℝ E - 1 ≠ 0)]
      · simp [hx0]
    have hg_left : ∫ x in Iio (0 : ℝ), sectionVol e K x = volume.real {x ∈ K | ⟪e, x⟫ ≤ 0} := by
      rw [setIntegral_Iio_sectionVol_eq_Icc hK.isCompact hK.norm_eq_one,
        ← hK.volumeReal_halfspace_nonpos_eq]
    rw [hc_left, hg_left, sub_self]
  have hh₂_zero : ∫ x, h₂ x = 0 := by
    rw [integral_indicator measurableSet_Ici,
      integral_sub (integrable_modelRad_pow e K hd).integrableOn
        (integrable_sectionVol hK.isCompact hK.norm_eq_one).integrableOn]
    have hc_right : ∫ x in Ici (0 : ℝ), modelRad e K x ^ (n - 1) =
        volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
      rw [← hK.setIntegral_Icc_zero_modelRight_modelRad_pow hd,
        ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
      congr 1; ext x; dsimp only [a', b', n]
      by_cases hx0 : 0 ≤ x
      · by_cases hxb' : x ≤ modelRight e K
        · simp [hx0, hxb']
        · simp [hx0, hxb', zero_pow (by omega : Module.finrank ℝ E - 1 ≠ 0)]
      · simp [hx0]
    have hg_right : ∫ x in Ici (0 : ℝ), sectionVol e K x = volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
      rw [setIntegral_Ici_sectionVol_eq_Icc hK.isCompact hK.norm_eq_one,
        ← hK.volumeReal_halfspace_nonneg_eq]
    rw [hc_right, hg_right, sub_self]
  have hh₁_neg : ∀ x < a', h₁ x ≤ 0 := fun x hx ↦ by
    have hx0 : x < 0 := hx.trans ha'
    have hnot : x ∉ Icc a' b' := fun hm ↦ (not_le_of_gt hx) hm.1
    rw [show h₁ x = h x by simp [h₁, hx0]]
    dsimp only [h]
    rw [modelRad_of_notMem hnot, zero_pow (by omega : n - 1 ≠ 0), zero_sub, neg_nonpos]
    exact sectionVol_nonneg e K x
  have hh₁_pos : ∀ x > a', 0 ≤ h₁ x := fun x hx ↦ by
    by_cases hx0 : x < 0
    · rw [show h₁ x = h x by simp [h₁, hx0]]
      dsimp only [h]
      rw [sub_nonneg, ← sectionRad_pow_eq hd K x]
      exact pow_le_pow_left₀ (sectionRad_nonneg e K x)
        (hK.sectionRad_le_modelRad_of_mem_left hd ⟨hx.le, hx0.le⟩) (n - 1)
    · rw [show h₁ x = 0 by simp [h₁, hx0]]
  obtain ⟨v, hv_mem, hv_left, hv_right⟩ := hK.exists_crossing_sectionRad_modelRad hd
  have hh₂_neg : ∀ x < v, h₂ x ≤ 0 := fun x hx ↦ by
    by_cases hx0 : 0 ≤ x
    · rw [show h₂ x = h x by simp [h₂, hx0]]
      dsimp only [h]
      rw [sub_nonpos, ← sectionRad_pow_eq hd K x]
      exact pow_le_pow_left₀ (modelRad_nonneg e K x) (hv_left x ⟨hx0, hx.le⟩) (n - 1)
    · rw [show h₂ x = 0 by simp [h₂, hx0]]
  have hh₂_pos : ∀ x > v, 0 ≤ h₂ x := fun x hx ↦ by
    have hx0 : 0 ≤ x := hv_mem.1.le.trans hx.le
    rw [show h₂ x = h x by simp [h₂, hx0]]
    dsimp only [h]
    rw [sub_nonneg, ← sectionRad_pow_eq hd K x]
    by_cases hxb : x ≤ b
    · exact pow_le_pow_left₀ (sectionRad_nonneg e K x) (hv_right x ⟨hx, hxb⟩) (n - 1)
    · exact pow_le_pow_left₀ (sectionRad_nonneg e K x)
        (hK.sectionRad_le_modelRad_of_gt hd (lt_of_not_ge hxb)) (n - 1)
  have hmom₁_nn : 0 ≤ ∫ x, x * h₁ x :=
    integral_mul_nonneg_of_sign_change hh₁_int hxh₁_int hh₁_zero hh₁_neg hh₁_pos
  have hmom₂_nn : 0 ≤ ∫ x, x * h₂ x :=
    integral_mul_nonneg_of_sign_change hh₂_int hxh₂_int hh₂_zero hh₂_neg hh₂_pos
  have hmom_sum : (∫ x, x * h₁ x) + ∫ x, x * h₂ x = ∫ x, x * h x := by
    rw [← integral_add hxh₁_int hxh₂_int]
    congr 1; ext x
    by_cases hx0 : x < 0
    · simp [h₁, h₂, hx0, not_le.mpr hx0]
    · simp [h₁, h₂, hx0, not_lt.mp hx0]
  have hmom_le : ∫ x, x * h x ≤ 4 * (n : ℝ) ^ 2 * d :=
    hK.integral_mul_modelRad_pow_sub_sectionVol_le hd
  have hmom₁_le : ∫ x, x * h₁ x ≤ 4 * (n : ℝ) ^ 2 * d := by linarith
  have hmom₂_le : ∫ x, x * h₂ x ≤ 4 * (n : ℝ) ^ 2 * d := by linarith
  have hbound_h : ∀ x : ℝ, |h x| ≤ 3 * (n : ℝ) + 1 := fun x ↦ by
    have hc_nn : 0 ≤ modelRad e K x ^ (n - 1) := pow_nonneg (modelRad_nonneg e K x) _
    have hc_le : modelRad e K x ^ (n - 1) ≤ 3 * (n : ℝ) :=
      hK.modelRad_pow_le_three_mul_finrank hd x
    have hg_nn : 0 ≤ sectionVol e K x := sectionVol_nonneg e K x
    have hg_le : sectionVol e K x ≤ 1 := hK.sectionVol_le_one x
    dsimp only [h]
    rw [abs_le]
    constructor <;> linarith
  have hbound₁ : ∀ x : ℝ, |h₁ x| ≤ 3 * (n : ℝ) + 1 := fun x ↦ by
    by_cases hx0 : x < 0
    · simp [h₁, hx0, hbound_h x]
    · rw [show h₁ x = 0 by simp [h₁, hx0], abs_zero]
      positivity
  have hbound₂ : ∀ x : ℝ, |h₂ x| ≤ 3 * (n : ℝ) + 1 := fun x ↦ by
    by_cases hx0 : 0 ≤ x
    · simp [h₂, hx0, hbound_h x]
    · rw [show h₂ x = 0 by simp [h₂, hx0], abs_zero]
      positivity
  have hl1₁ : ∫ x, |h₁ x| ≤ 2 * Real.sqrt ((3 * (n : ℝ) + 1) * (4 * (n : ℝ) ^ 2 * d)) := by
    refine (integral_abs_le_two_sqrt_mul_integral_mul hh₁_int hxh₁_int hh₁_zero hh₁_neg hh₁_pos
      hbound₁).trans ?_
    gcongr
  have hl1₂ : ∫ x, |h₂ x| ≤ 2 * Real.sqrt ((3 * (n : ℝ) + 1) * (4 * (n : ℝ) ^ 2 * d)) := by
    refine (integral_abs_le_two_sqrt_mul_integral_mul hh₂_int hxh₂_int hh₂_zero hh₂_neg hh₂_pos
      hbound₂).trans ?_
    gcongr
  have habs_sum : ∫ x, |h x| = (∫ x, |h₁ x|) + ∫ x, |h₂ x| := by
    rw [← integral_add hh₁_int.abs hh₂_int.abs]
    congr 1; ext x
    by_cases hx0 : x < 0
    · simp [h₁, h₂, hx0, not_le.mpr hx0]
    · simp [h₁, h₂, hx0, not_lt.mp hx0]
  have hsqrt_bound :
      4 * Real.sqrt ((3 * (n : ℝ) + 1) * (4 * (n : ℝ) ^ 2 * d)) ≤
        16 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge2 : (2 : ℝ) ≤ n := by exact_mod_cast hd
    have hd_nn : 0 ≤ d := hK.excessRoot_nonneg hd
    have h4 : (3 * (n : ℝ) + 1) * (4 * (n : ℝ) ^ 2 * d) ≤ 16 * (n : ℝ) ^ 3 * d := by
      have h31 : 3 * (n : ℝ) + 1 ≤ 4 * (n : ℝ) := by linarith
      have hsq_nn : 0 ≤ 4 * (n : ℝ) ^ 2 * d := by positivity
      calc (3 * (n : ℝ) + 1) * (4 * (n : ℝ) ^ 2 * d)
          ≤ (4 * (n : ℝ)) * (4 * (n : ℝ) ^ 2 * d) := mul_le_mul_of_nonneg_right h31 hsq_nn
        _ = 16 * (n : ℝ) ^ 3 * d := by ring
    have hsq_le := Real.sqrt_le_sqrt h4
    have hrhs : Real.sqrt (16 * (n : ℝ) ^ 3 * d) = 4 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by positivity),
        Real.sqrt_eq_rpow, ← Real.rpow_natCast (n : ℝ) 3, ← Real.rpow_mul hn_pos.le]
      norm_num
    linarith
  calc ∫ x, |h x| = (∫ x, |h₁ x|) + ∫ x, |h₂ x| := habs_sum
    _ ≤ 4 * Real.sqrt ((3 * (n : ℝ) + 1) * (4 * (n : ℝ) ^ 2 * d)) := by linarith
    _ ≤ 16 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d := hsqrt_bound

/-- Right-endpoint stability estimate:
`modelRight e K - supportMax e K ≤ 288 * n ^ 2 * (excessRoot e K) ^ (1 / (2 * n))`. -/
theorem IsNormalizedBody.modelRight_sub_supportMax_le {e : E} {K : Set E}
    (hd : 2 ≤ Module.finrank ℝ E) (hK : IsNormalizedBody e K) :
    modelRight e K - supportMax e K ≤
      288 * (Module.finrank ℝ E : ℝ) ^ 2 *
        (excessRoot e K) ^ (1 / (2 * (Module.finrank ℝ E : ℝ))) := by
  set b := supportMax e K
  set b' := modelRight e K
  set n := Module.finrank ℝ E
  set d := excessRoot e K
  have hb' : 0 < b' := hK.modelRight_pos hd
  have hbb' : 0 ≤ b' - b := sub_nonneg.mpr (hK.supportMax_le_modelRight hd)
  have hd_nn : 0 ≤ d := hK.excessRoot_nonneg hd
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h1 := hK.modelRad_sub_sectionVol_l1_ge hd
  have h2 := hK.integral_abs_modelRad_pow_sub_sectionVol_le hd
  have h3 : ((b' - b) / b') ^ n ≤ 48 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d := by linarith
  have h4 : (b' - b) / b' ≤ (48 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d) ^ (1 / (n : ℝ)) := by
    have hr := Real.rpow_le_rpow (pow_nonneg (div_nonneg hbb' hb'.le) _) h3 (by positivity :
      (0 : ℝ) ≤ 1 / n)
    rwa [← Real.rpow_natCast ((b' - b) / b') n,
      ← Real.rpow_mul (div_nonneg hbb' hb'.le),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one] at hr
  have hsplit : (48 * (n : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt d) ^ (1 / (n : ℝ)) =
      (48 : ℝ) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) *
        (Real.sqrt d) ^ (1 / (n : ℝ)) := by
    rw [Real.mul_rpow (by positivity) (Real.sqrt_nonneg d),
      Real.mul_rpow (by positivity) (by positivity)]
  have h48 : (48 : ℝ) ^ (1 / (n : ℝ)) ≤ 48 := by
    have hexp : 1 / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast (by omega : 1 ≤ n))
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 48) hexp
  have hn32 : ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) ≤ 2 :=
    pow_three_halves_rpow_inv_le_two (by omega)
  have hsqrt_d : (Real.sqrt d) ^ (1 / (n : ℝ)) = d ^ (1 / (2 * (n : ℝ))) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hd_nn]
    congr 1
    ring
  have hratio_le : (b' - b) / b' ≤ 96 * d ^ (1 / (2 * (n : ℝ))) := by
    rw [hsplit, hsqrt_d] at h4
    have hd_pow_nn : 0 ≤ d ^ (1 / (2 * (n : ℝ))) := Real.rpow_nonneg hd_nn _
    have hprod48 : (48 : ℝ) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) ≤ 96 := by
      have hpos1 : 0 ≤ ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) := by positivity
      nlinarith
    calc (b' - b) / b'
        ≤ (48 : ℝ) ^ (1 / (n : ℝ)) * ((n : ℝ) ^ (3 / 2 : ℝ)) ^ (1 / (n : ℝ)) *
            d ^ (1 / (2 * (n : ℝ))) := h4
      _ ≤ 96 * d ^ (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_right hprod48 hd_pow_nn
  have hmul : b' - b ≤ b' * (96 * d ^ (1 / (2 * (n : ℝ)))) := by
    have hmul' := (div_le_iff₀ hb').mp hratio_le
    linarith
  have hb'_le : b' ≤ 3 * (n : ℝ) ^ 2 := hK.modelRight_le_three_mul_finrank_sq hd
  calc b' - b ≤ b' * (96 * d ^ (1 / (2 * (n : ℝ)))) := hmul
    _ ≤ (3 * (n : ℝ) ^ 2) * (96 * d ^ (1 / (2 * (n : ℝ)))) :=
        mul_le_mul_of_nonneg_right hb'_le (by positivity)
    _ = 288 * (n : ℝ) ^ 2 * d ^ (1 / (2 * (n : ℝ))) := by ring

end EndpointStability

end Papers.arxiv_2410_12072

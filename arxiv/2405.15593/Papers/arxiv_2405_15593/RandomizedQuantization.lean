module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ionut-Vlad Modoranu, Mher Safaryan, Grigory
   Malinovsky, Eldar Kurtic, Thomas Robert, Peter Richtarik, Dan Alistarh, "MicroAdam: Accurate
   Adaptive Optimization with Low Space Overhead and Provable Convergence", arXiv:2405.15593
   (v1), https://arxiv.org/abs/2405.15593v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_15593.PracticalAlgorithm
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Randomized Rounding Quantization and Unbiased Error Compression

Uniform dithering on $[0, 1)$, guarded $b$-bit randomized rounding quantization `randQuant`,
unbiasedness, coordinate-extrema Euclidean error bounds in both cleared-denominator and guarded
ratio forms, and instantiation of `IsUnbiasedErrorCompressor` for `arXiv:2405.15593v1`, formalized
under standard Lean axioms.

## Main declarations

- **Uniform dithering measure**: `Uniform01`, `uniform01Measure`,
  `instIsProbabilityMeasureUniform01Measure`, `integral_uniform01Measure`.
- **Guarded randomized rounding quantizer**: `randQuant`, `randQuant_of_vecMin_eq_vecMax`,
  `randQuant_zero`, `randQuant_apply_of_lt`, `randQuant_eq_unconditional`,
  `measurable_uncurry_randQuant`, `stronglyMeasurable_uncurry_randQuant`,
  `randQuant_apply_eq_of_eq_vecMin`, `randQuant_apply_eq_of_eq_vecMax`,
  `vecMin_le_randQuant_apply`, `randQuant_apply_le_vecMax`.
- **Unbiasedness & Euclidean error bounds**: `integral_floor_add_Ico`,
  `abs_randQuant_sub_le_step`, `integral_randQuant`, `norm_randQuant_sub_mul_sqrt_le`,
  `norm_randQuant_sub_le`, `lemma_quant`.
- **Error-compressor instantiation**: `vecMax_sub_vecMin_div_sqrt_le`,
  `isUnbiasedErrorCompressor_randQuant`, `isUnbiasedErrorCompressor_randQuant_max`.

## Source correspondence

- `MicroAdam_CameraReady.tex` (`arXiv:2405.15593v1`):
  - `\label{lem:quant}` (Lemma 1, lines 454–460; proof in Appendix E.1, lines 862–874):
    `randQuant`, `integral_randQuant`, `norm_randQuant_sub_mul_sqrt_le`, `norm_randQuant_sub_le`,
    `lemma_quant`.
  - `\label{ass:quant-error}` instantiation (Section 4.1, lines 445–453):
    `vecMax_sub_vecMin_div_sqrt_le`, `isUnbiasedErrorCompressor_randQuant`,
    `isUnbiasedErrorCompressor_randQuant_max`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_15593

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-! ### Uniform dithering space `[0, 1)` and Lebesgue probability measure -/

section UniformDithering

/-- Half-open unit interval $[0, 1) \subset \mathbb{R}$ for uniform dithering $\xi \sim U[0, 1)$. -/
abbrev Uniform01 : Type := Set.Ico (0 : ℝ) 1

/-- Canonical uniform probability measure on `Uniform01 = [0, 1)` induced by restricted Lebesgue
measure. -/
noncomputable def uniform01Measure : Measure Uniform01 :=
  Measure.comap Subtype.val (volume.restrict (Set.Ico (0 : ℝ) 1))

/-- Definitional unfolding of `uniform01Measure`. -/
theorem uniform01Measure_def :
    uniform01Measure = Measure.comap Subtype.val (volume.restrict (Set.Ico (0 : ℝ) 1)) := rfl

/-- `uniform01Measure` is a probability measure on $[0, 1)$. -/
instance instIsProbabilityMeasureUniform01Measure : IsProbabilityMeasure uniform01Measure := by
  constructor
  rw [uniform01Measure_def, (MeasurableEmbedding.subtype_coe measurableSet_Ico).comap_apply,
    Set.image_univ, Subtype.range_val, Measure.restrict_apply_self, Real.volume_Ico]
  norm_num

/-- Change-of-variables bridge from `uniform01Measure` on `Uniform01` to the set integral over
`Set.Ico (0 : ℝ) 1`. -/
theorem integral_uniform01Measure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) : ∫ ξ : Uniform01, f ξ.1 ∂uniform01Measure = ∫ t in Set.Ico (0 : ℝ) 1, f t := by
  rw [uniform01Measure_def, integral_subtype_comap measurableSet_Ico,
    Measure.restrict_restrict measurableSet_Ico, Set.inter_self]

end UniformDithering

/-! ### Guarded randomized rounding quantizer and measurability -/

section RandQuantDef

variable {d : ℕ} [NeZero d]

/-- Randomized rounding $b$-bit quantizer: returns $x$ unchanged when $\delta = \Delta$ (avoiding
division by a zero step size $u = 0$ on constant vectors), and otherwise sets
$\hat{x}_i = \lfloor(x_i - \delta) / u + \xi\rfloor u + \delta$ with quantization step
$u = (\Delta - \delta) / (2^b - 1)$ and $\xi \in [0, 1)$. -/
noncomputable def randQuant (b : ℕ) (ξ : Uniform01)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  if vecMin x = vecMax x then x
  else
    let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    WithLp.toLp 2 fun i ↦ (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) * u + vecMin x

/-- Definitional unfolding of `randQuant`. -/
theorem randQuant_def (b : ℕ) (ξ : Uniform01) (x : EuclideanSpace ℝ (Fin d)) :
    randQuant b ξ x =
      if vecMin x = vecMax x then x
      else
        let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
        WithLp.toLp 2 fun i ↦ (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) * u + vecMin x := rfl

/-- On constant vectors ($\delta = \Delta$), `randQuant` acts as the identity. -/
theorem randQuant_of_vecMin_eq_vecMax (b : ℕ) (ξ : Uniform01)
    {x : EuclideanSpace ℝ (Fin d)} (heq : vecMin x = vecMax x) : randQuant b ξ x = x := by
  simp [randQuant_def, heq]

@[simp]
theorem randQuant_zero (b : ℕ) (ξ : Uniform01) :
    randQuant b ξ (0 : EuclideanSpace ℝ (Fin d)) = 0 :=
  randQuant_of_vecMin_eq_vecMax b ξ (by simp)

/-- Coordinate evaluation of `randQuant` when $\delta < \Delta$. -/
theorem randQuant_apply_of_lt (b : ℕ) (ξ : Uniform01)
    {x : EuclideanSpace ℝ (Fin d)} (hlt : vecMin x < vecMax x) (i : Fin d) :
    randQuant b ξ x i =
      (⌊(x i - vecMin x) / ((vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)) + ξ.1⌋ : ℝ) *
        ((vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)) + vecMin x := by
  simp [randQuant_def, hlt.ne]

/-- Guarded `randQuant` agrees everywhere with the unconditional floor formula (where on constant
vectors multiplication by $u = 0$ cancels the totalized division). -/
theorem randQuant_eq_unconditional (b : ℕ) (ξ : Uniform01) (x : EuclideanSpace ℝ (Fin d)) :
    randQuant b ξ x =
      let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
      WithLp.toLp 2 fun i ↦ (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) * u + vecMin x := by
  by_cases heq : vecMin x = vecMax x
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq]
    ext i
    have hxi : x i = vecMin x := le_antisymm ((le_vecMax x i).trans_eq heq.symm) (vecMin_le x i)
    dsimp only
    rw [show vecMax x - vecMin x = 0 by linarith, zero_div, mul_zero, zero_add, hxi]
  · simp [randQuant_def, heq]

/-- Joint Borel measurability of `randQuant b` on `Uniform01 × EuclideanSpace ℝ (Fin d)`. -/
theorem measurable_uncurry_randQuant (b : ℕ) :
    Measurable (Function.uncurry (randQuant (d := d) b)) := by
  have heq_fn : Function.uncurry (randQuant (d := d) b) = fun p ↦
      let u := (vecMax p.2 - vecMin p.2) / ((2 : ℝ) ^ b - 1)
      WithLp.toLp 2 fun i ↦ (⌊(p.2 i - vecMin p.2) / u + p.1.1⌋ : ℝ) * u + vecMin p.2 := by
    funext ⟨ξ, x⟩
    exact randQuant_eq_unconditional b ξ x
  rw [heq_fn]
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
  have hξ : Measurable (fun p : Uniform01 × EuclideanSpace ℝ (Fin d) ↦ p.1.1) :=
    measurable_subtype_coe.comp measurable_fst
  have hxi : Measurable (fun p : Uniform01 × EuclideanSpace ℝ (Fin d) ↦ p.2 i) :=
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i).measurable.comp measurable_snd
  have hmin : Measurable (fun p : Uniform01 × EuclideanSpace ℝ (Fin d) ↦ vecMin p.2) :=
    continuous_vecMin.measurable.comp measurable_snd
  have hmax : Measurable (fun p : Uniform01 × EuclideanSpace ℝ (Fin d) ↦ vecMax p.2) :=
    continuous_vecMax.measurable.comp measurable_snd
  have hu : Measurable (fun p : Uniform01 × EuclideanSpace ℝ (Fin d) ↦
      (vecMax p.2 - vecMin p.2) / ((2 : ℝ) ^ b - 1)) := (hmax.sub hmin).div measurable_const
  have hcast : Measurable (Int.cast : ℤ → ℝ) := measurable_from_top
  exact ((hcast.comp (Int.measurable_floor.comp (((hxi.sub hmin).div hu).add hξ))).mul hu).add hmin

/-- Joint strong measurability of `randQuant b` on `Uniform01 × EuclideanSpace ℝ (Fin d)`. -/
theorem stronglyMeasurable_uncurry_randQuant (b : ℕ) :
    StronglyMeasurable (Function.uncurry (randQuant (d := d) b)) :=
  (measurable_uncurry_randQuant b).stronglyMeasurable

end RandQuantDef

/-! ### Unbiasedness, boundary exactness, and Euclidean quantization error bounds -/

section QuantizationBounds

/-- Scalar dithering identity: $\int_0^1 \lfloor y + t \rfloor\,dt = y$ for all
$y \in \mathbb{R}$. -/
theorem integral_floor_add_Ico (y : ℝ) : ∫ t in Set.Ico (0 : ℝ) 1, (⌊y + t⌋ : ℝ) = y := by
  let n : ℤ := ⌊y⌋
  let c : ℝ := 1 - Int.fract y
  have hc0 : 0 ≤ c := by dsimp [c]; linarith [Int.fract_lt_one y]
  have hc1 : c ≤ 1 := by dsimp [c]; linarith [Int.fract_nonneg y]
  have hy_eq : (n : ℝ) + Int.fract y = y := Int.floor_add_fract y
  have heq_left : Set.EqOn (fun t : ℝ ↦ (⌊y + t⌋ : ℝ)) (fun _ ↦ (n : ℝ)) (Set.Ico 0 c) := by
    intro t ⟨ht0, htc⟩
    exact congrArg (Int.cast (R := ℝ)) (Int.floor_eq_iff.mpr
      ⟨by linarith [Int.floor_le y], by dsimp [c] at htc; linarith [hy_eq]⟩)
  have heq_right :
      Set.EqOn (fun t : ℝ ↦ (⌊y + t⌋ : ℝ)) (fun _ ↦ ((n : ℝ) + 1)) (Set.Ico c 1) := by
    intro t ⟨htc, ht1⟩
    have hfl : ⌊y + t⌋ = n + 1 := Int.floor_eq_iff.mpr
      ⟨by push_cast; dsimp [c] at htc; linarith [hy_eq],
        by push_cast; linarith [Int.lt_floor_add_one y]⟩
    simpa using congrArg (Int.cast (R := ℝ)) hfl
  have hint_left : IntegrableOn (fun t : ℝ ↦ (⌊y + t⌋ : ℝ)) (Set.Ico 0 c) volume :=
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).congr_fun
      heq_left.symm measurableSet_Ico
  have hint_right : IntegrableOn (fun t : ℝ ↦ (⌊y + t⌋ : ℝ)) (Set.Ico c 1) volume :=
    (integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)).congr_fun
      heq_right.symm measurableSet_Ico
  rw [← Set.Ico_union_Ico_eq_Ico hc0 hc1,
    setIntegral_union Set.Ico_disjoint_Ico_same measurableSet_Ico hint_left hint_right,
    setIntegral_congr_fun measurableSet_Ico heq_left,
    setIntegral_congr_fun measurableSet_Ico heq_right, setIntegral_const, setIntegral_const]
  simp only [Measure.real, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal hc0,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hc1), smul_eq_mul]
  dsimp [c]; linarith [hy_eq]

private lemma abs_floor_add_sub_le (y : ℝ) (ξ : Uniform01) : |(⌊y + ξ.1⌋ : ℝ) - y| ≤ 1 :=
  abs_le.mpr ⟨by linarith [ξ.2.1, Int.sub_one_lt_floor (y + ξ.1)],
    by linarith [ξ.2.2, Int.floor_le (y + ξ.1)]⟩

private lemma two_pow_sub_one_pos {b : ℕ} (hb : 1 ≤ b) : (0 : ℝ) < (2 : ℝ) ^ b - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ b := by
    simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hb
  linarith

variable {d : ℕ} [NeZero d]

/-- Exact reconstruction at any minimum coordinate: if $x_i = \delta$, then $\hat{x}_i = x_i$. -/
theorem randQuant_apply_eq_of_eq_vecMin (b : ℕ) (ξ : Uniform01)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : x i = vecMin x) :
    randQuant b ξ x i = x i := by
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq]
  · have hfl : ⌊(0 : ℝ) + ξ.1⌋ = 0 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith [ξ.2.1], by push_cast; linarith [ξ.2.2]⟩
    rw [randQuant_apply_of_lt b ξ hlt i, hi, sub_self, zero_div, hfl, Int.cast_zero, zero_mul,
      zero_add]

/-- Exact reconstruction at any maximum coordinate for $b \ge 1$: if $x_i = \Delta$, then
$\hat{x}_i = x_i$. -/
theorem randQuant_apply_eq_of_eq_vecMax {b : ℕ} (hb : 1 ≤ b) (ξ : Uniform01)
    {x : EuclideanSpace ℝ (Fin d)} {i : Fin d} (hi : x i = vecMax x) :
    randQuant b ξ x i = x i := by
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq]
  · let M : ℤ := (2 : ℤ) ^ b - 1
    let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
    have hM_cast : (M : ℝ) = (2 : ℝ) ^ b - 1 := by dsimp [M]; push_cast; rfl
    have hquot : (vecMax x - vecMin x) / u = (M : ℝ) := by
      dsimp [u]; rw [div_div_cancel₀ (sub_pos.mpr hlt).ne', hM_cast]
    have hfl : ⌊(M : ℝ) + ξ.1⌋ = M :=
      Int.floor_eq_iff.mpr ⟨by linarith [ξ.2.1], by linarith [ξ.2.2]⟩
    rw [randQuant_apply_of_lt b ξ hlt i, hi]
    change (⌊(vecMax x - vecMin x) / u + ξ.1⌋ : ℝ) * u + vecMin x = vecMax x
    rw [hquot, hfl, hM_cast]; dsimp [u]; rw [mul_div_cancel₀ _ hpow_pos.ne']; ring

/-- Coordinatewise quantization error bound $|\hat{x}_i - x_i| \le (\Delta - \delta) / (2^b - 1)$
for $b \ge 1$. -/
theorem abs_randQuant_sub_le_step {b : ℕ} (hb : 1 ≤ b)
    (ξ : Uniform01) (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    |randQuant b ξ x i - x i| ≤ (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1) := by
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq, sub_self, abs_zero,
      show vecMax x - vecMin x = 0 by linarith, zero_div]
  · let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hlt) (two_pow_sub_one_pos hb)
    have hid : randQuant b ξ x i - x i =
        ((⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) - (x i - vecMin x) / u) * u := by
      rw [randQuant_apply_of_lt b ξ hlt i]
      change (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) * u + vecMin x - x i = _
      linarith [div_mul_cancel₀ (x i - vecMin x) hu_pos.ne']
    rw [hid, abs_mul, abs_of_pos hu_pos]
    exact mul_le_of_le_one_left hu_pos.le (abs_floor_add_sub_le _ ξ)

/-- Lower range preservation $\delta \le \hat{x}_i$ for $b \ge 1$. -/
theorem vecMin_le_randQuant_apply {b : ℕ} (hb : 1 ≤ b) (ξ : Uniform01)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : vecMin x ≤ randQuant b ξ x i := by
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq]; exact vecMin_le x i
  · let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hlt) (two_pow_sub_one_pos hb)
    have harg : 0 ≤ (x i - vecMin x) / u + ξ.1 :=
      add_nonneg (div_nonneg (sub_nonneg.mpr (vecMin_le x i)) hu_pos.le) ξ.2.1
    have hfl : (0 : ℝ) ≤ (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) := by
      exact_mod_cast Int.floor_nonneg.mpr harg
    rw [randQuant_apply_of_lt b ξ hlt i]
    exact le_add_of_nonneg_left (mul_nonneg hfl hu_pos.le)

/-- Upper range preservation $\hat{x}_i \le \Delta$ for $b \ge 1$. -/
theorem randQuant_apply_le_vecMax {b : ℕ} (hb : 1 ≤ b) (ξ : Uniform01)
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) : randQuant b ξ x i ≤ vecMax x := by
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq]; exact le_vecMax x i
  · let M : ℤ := (2 : ℤ) ^ b - 1
    let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hlt) hpow_pos
    have hM_cast : (M : ℝ) = (2 : ℝ) ^ b - 1 := by dsimp [M]; push_cast; rfl
    have hdiv_le : (x i - vecMin x) / u ≤ (M : ℝ) := by
      calc (x i - vecMin x) / u ≤ (vecMax x - vecMin x) / u :=
            div_le_div_of_nonneg_right (sub_le_sub_right (le_vecMax x i) _) hu_pos.le
        _ = (M : ℝ) := by dsimp [u]; rw [div_div_cancel₀ (sub_pos.mpr hlt).ne', hM_cast]
    have hfl_le : (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) ≤ (M : ℝ) := by
      exact_mod_cast Int.le_of_lt_add_one
        (Int.floor_lt.mpr (by push_cast; linarith [hdiv_le, ξ.2.2]))
    rw [randQuant_apply_of_lt b ξ hlt i]
    calc (⌊(x i - vecMin x) / u + ξ.1⌋ : ℝ) * u + vecMin x
        ≤ (M : ℝ) * u + vecMin x := by linarith [mul_le_mul_of_nonneg_right hfl_le hu_pos.le]
      _ = vecMax x := by rw [hM_cast]; dsimp [u]; rw [mul_div_cancel₀ _ hpow_pos.ne']; ring

/-- Unbiasedness of `randQuant`: $\mathbb{E}_{\xi \sim U[0, 1)}[\hat{x}] = x$ for $b \ge 1$. -/
theorem integral_randQuant {b : ℕ} (hb : 1 ≤ b)
    (x : EuclideanSpace ℝ (Fin d)) : ∫ ξ, randQuant b ξ x ∂uniform01Measure = x := by
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · simp_rw [randQuant_of_vecMin_eq_vecMax b _ heq]; simp [integral_const]
  · let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hlt) (two_pow_sub_one_pos hb)
    have hsm : StronglyMeasurable (fun ξ : Uniform01 ↦ randQuant b ξ x) :=
      (stronglyMeasurable_uncurry_randQuant b).comp_measurable
        (measurable_id.prodMk measurable_const)
    have hint : Integrable (fun ξ : Uniform01 ↦ randQuant b ξ x) uniform01Measure := by
      refine Integrable.of_bound hsm.aestronglyMeasurable (‖x‖ + (d : ℝ) * u)
        (ae_of_all _ fun ξ ↦ ?_)
      have herr : ‖randQuant b ξ x - x‖ ≤ (d : ℝ) * u := (norm_le_l1Norm _).trans
        ((l1Norm_eq_sum_abs _).trans_le ((Finset.sum_le_sum fun i _ ↦
          abs_randQuant_sub_le_step hb ξ x i).trans_eq
            (by simp [Finset.sum_const, nsmul_eq_mul, u])))
      linarith [norm_le_insert' (randQuant b ξ x) x]
    ext i
    have hproj := (PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i).integral_comp_comm hint
    let y : ℝ := (x i - vecMin x) / u
    change (∫ ξ, randQuant b ξ x ∂uniform01Measure) i = x i
    rw [show (∫ ξ, randQuant b ξ x ∂uniform01Measure) i =
      ∫ ξ, randQuant b ξ x i ∂uniform01Measure from hproj.symm]
    have hcoord : ∀ ξ : Uniform01, randQuant b ξ x i = (⌊y + ξ.1⌋ : ℝ) * u + vecMin x :=
      fun ξ ↦ randQuant_apply_of_lt b ξ hlt i
    simp_rw [hcoord]
    rw [integral_uniform01Measure (fun t : ℝ ↦ (⌊y + t⌋ : ℝ) * u + vecMin x)]
    have hint_fl : IntegrableOn (fun t : ℝ ↦ (⌊y + t⌋ : ℝ)) (Set.Ico (0 : ℝ) 1) volume := by
      have : Fact (volume (Set.Ico (0 : ℝ) 1) < ⊤) :=
        ⟨by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top⟩
      refine Integrable.of_bound (((measurable_from_top (α := ℤ)).comp
        (Int.measurable_floor.comp (measurable_const.add measurable_id))).stronglyMeasurable
          ).aestronglyMeasurable (|y| + 2) ((ae_restrict_iff' measurableSet_Ico).mpr
            (ae_of_all _ fun t ht ↦ ?_))
      rw [Real.norm_eq_abs]
      have htri : |(⌊y + t⌋ : ℝ)| ≤ |y| + |(⌊y + t⌋ : ℝ) - y| :=
        (congrArg abs (by ring : (⌊y + t⌋ : ℝ) = y + ((⌊y + t⌋ : ℝ) - y))).trans_le (abs_add_le _ _)
      linarith [abs_floor_add_sub_le y ⟨t, ht⟩]
    have hint_c : IntegrableOn (fun _ : ℝ ↦ vecMin x) (Set.Ico (0 : ℝ) 1) volume :=
      integrableOn_const (by rw [Real.volume_Ico]; exact ENNReal.ofReal_lt_top.ne)
    rw [integral_add (hint_fl.mul_const u) hint_c, integral_mul_const, integral_floor_add_Ico,
      setIntegral_const]
    simp only [Measure.real, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one,
      one_smul]
    linarith [div_mul_cancel₀ (x i - vecMin x) hu_pos.ne']

/-- Cleared-denominator Euclidean quantization error bound for all $d \ge 2$, $b \ge 1$, and all
$x \in \mathbb{R}^d$:
$\|\hat{x} - x\| \sqrt{\Delta^2 + \delta^2} \le
  \frac{\sqrt{d - 2}}{2^b - 1} (\Delta - \delta) \|x\|$. -/
theorem norm_randQuant_sub_mul_sqrt_le (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b)
    (ξ : Uniform01) (x : EuclideanSpace ℝ (Fin d)) :
    ‖randQuant b ξ x - x‖ * Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2) ≤
      (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) * (vecMax x - vecMin x) * ‖x‖ := by
  have hd2_nonneg : 0 ≤ (d : ℝ) - 2 := by
    have h2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rcases (vecMin_le_vecMax x).eq_or_lt with heq | hlt
  · rw [randQuant_of_vecMin_eq_vecMax b ξ heq, sub_self, norm_zero, zero_mul,
      show vecMax x - vecMin x = 0 by linarith, mul_zero, zero_mul]
  · obtain ⟨i_min, hi_min⟩ := exists_eq_vecMin x
    obtain ⟨i_max, hi_max⟩ := exists_eq_vecMax x
    have hne_idx : i_min ≠ i_max := fun hsame ↦ by
      rw [hsame, hi_max] at hi_min; exact hlt.ne hi_min.symm
    let E : Finset (Fin d) := {i_min, i_max}
    let R : Finset (Fin d) := Finset.univ \ E
    have hE_card : E.card = 2 := Finset.card_pair hne_idx
    have hR_card : (R.card : ℝ) = (d : ℝ) - 2 := by
      have hnat : R.card + E.card = d := by
        simpa [R, Finset.card_univ] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ E)
      have hcast : (R.card : ℝ) + (E.card : ℝ) = (d : ℝ) := by exact_mod_cast hnat
      rw [hE_card] at hcast; push_cast at hcast; linarith
    let u := (vecMax x - vecMin x) / ((2 : ℝ) ^ b - 1)
    have hu_pos : 0 < u := div_pos (sub_pos.mpr hlt) (two_pow_sub_one_pos hb)
    have herr_sq : ‖randQuant b ξ x - x‖ ^ 2 ≤ ((d : ℝ) - 2) * u ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_subset (Finset.subset_univ R)]
      · exact (Finset.sum_le_sum fun i _ ↦ sq_le_sq.mpr
          (by rw [abs_of_pos hu_pos]; exact abs_randQuant_sub_le_step hb ξ x i)).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul, hR_card])
      · intro i _ hiR
        have hiE : i ∈ E := by
          by_contra hnotE; exact hiR (Finset.mem_sdiff.mpr ⟨Finset.mem_univ i, hnotE⟩)
        rcases Finset.mem_insert.mp hiE with rfl | hmax_mem
        · rw [PiLp.sub_apply, randQuant_apply_eq_of_eq_vecMin b ξ hi_min, sub_self, sq, zero_mul]
        · rw [Finset.mem_singleton.mp hmax_mem, PiLp.sub_apply,
            randQuant_apply_eq_of_eq_vecMax hb ξ hi_max, sub_self, sq, zero_mul]
    have hextr_le_norm_sq : vecMax x ^ 2 + vecMin x ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have hpair : ∑ i ∈ E, (x i) ^ 2 = vecMin x ^ 2 + vecMax x ^ 2 := by
        rw [Finset.sum_pair hne_idx, hi_min, hi_max]
      linarith [hpair, Finset.sum_le_univ_sum_of_nonneg (s := E) fun i : Fin d ↦ sq_nonneg (x i)]
    have hrt_err := Real.sqrt_le_sqrt herr_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hd2_nonneg, Real.sqrt_sq hu_pos.le] at hrt_err
    have hrt_extr := Real.sqrt_le_sqrt hextr_le_norm_sq
    rw [Real.sqrt_sq (norm_nonneg _)] at hrt_extr
    calc ‖randQuant b ξ x - x‖ * Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2)
        ≤ (Real.sqrt ((d : ℝ) - 2) * u) * ‖x‖ :=
          mul_le_mul hrt_err hrt_extr (Real.sqrt_nonneg _)
            (mul_nonneg (Real.sqrt_nonneg _) hu_pos.le)
      _ = (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) * (vecMax x - vecMin x) * ‖x‖ := by
          dsimp [u]; ring

/-- Guarded coordinate-extrema Euclidean error bound for $d \ge 2$, $b \ge 1$, and $x \ne 0$
(where $\Delta^2 + \delta^2 > 0$ and $d - 2 \ge 0$):
$\|\hat{x} - x\| \le
  \frac{\sqrt{d - 2}}{2^b - 1} \frac{\Delta - \delta}{\sqrt{\Delta^2 + \delta^2}} \|x\|$. -/
theorem norm_randQuant_sub_le (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b)
    (ξ : Uniform01) {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    ‖randQuant b ξ x - x‖ ≤
      (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) *
        ((vecMax x - vecMin x) / Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2)) * ‖x‖ := by
  have hrt_pos : 0 < Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2) :=
    Real.sqrt_pos.mpr (vecMax_sq_add_vecMin_sq_pos_of_ne_zero hx)
  rw [show (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) *
        ((vecMax x - vecMin x) / Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2)) * ‖x‖ =
      ((Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) * (vecMax x - vecMin x) * ‖x‖) /
        Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2) by ring]
  exact (le_div_iff₀ hrt_pos).mpr (norm_randQuant_sub_mul_sqrt_le hd hb ξ x)

/-- Combined unbiasedness and guarded coordinate-extrema Euclidean error bound for $b$-bit
randomized rounding quantization in dimension $d \ge 2$ ($b \ge 1$, with $x = 0$ covered by
`randQuant_zero`). -/
theorem lemma_quant (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b) :
    (∀ x : EuclideanSpace ℝ (Fin d), ∫ ξ, randQuant b ξ x ∂uniform01Measure = x) ∧
      ∀ (ξ : Uniform01) (x : EuclideanSpace ℝ (Fin d)), x ≠ 0 →
        ‖randQuant b ξ x - x‖ ≤ (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) *
          ((vecMax x - vecMin x) / Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2)) * ‖x‖ :=
  ⟨integral_randQuant hb, fun ξ _ hx ↦ norm_randQuant_sub_le hd hb ξ hx⟩

/-- Coordinate-extrema ratio bound $(\Delta - \delta) / \sqrt{\Delta^2 + \delta^2} \le \sqrt{2}$
for any nonzero $x \in \mathbb{R}^d$. -/
theorem vecMax_sub_vecMin_div_sqrt_le {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) :
    (vecMax x - vecMin x) / Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2) ≤ Real.sqrt 2 := by
  have hpos : 0 < vecMax x ^ 2 + vecMin x ^ 2 := vecMax_sq_add_vecMin_sq_pos_of_ne_zero hx
  rw [div_le_iff₀ (Real.sqrt_pos.mpr hpos), ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.sqrt_sq (sub_nonneg.mpr (vecMin_le_vecMax x))]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (vecMax x + vecMin x)])

/-- Instantiation of `IsUnbiasedErrorCompressor` by `randQuant` for $d \ge 2$ and $b \ge 1$ with
error parameter $\omega_q = \sqrt{2(d - 2)} / (2^b - 1)$. -/
theorem isUnbiasedErrorCompressor_randQuant (hd : 2 ≤ d) {b : ℕ} (hb : 1 ≤ b) :
    IsUnbiasedErrorCompressor (randQuant (d := d) b) uniform01Measure
      (Real.sqrt (2 * ((d : ℝ) - 2)) / ((2 : ℝ) ^ b - 1)) := by
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ b - 1 := two_pow_sub_one_pos hb
  rw [isUnbiasedErrorCompressor_iff]
  refine ⟨div_nonneg (Real.sqrt_nonneg _) hpow_pos.le, stronglyMeasurable_uncurry_randQuant b,
    integral_randQuant hb, fun ξ x ↦ ?_⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hcoef : (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) *
        ((vecMax x - vecMin x) / Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2)) ≤
        Real.sqrt (2 * ((d : ℝ) - 2)) / ((2 : ℝ) ^ b - 1) := by
      calc (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) *
              ((vecMax x - vecMin x) / Real.sqrt (vecMax x ^ 2 + vecMin x ^ 2))
        _ ≤ (Real.sqrt ((d : ℝ) - 2) / ((2 : ℝ) ^ b - 1)) * Real.sqrt 2 :=
            mul_le_mul_of_nonneg_left (vecMax_sub_vecMin_div_sqrt_le hx)
              (div_nonneg (Real.sqrt_nonneg _) hpow_pos.le)
        _ = Real.sqrt (2 * ((d : ℝ) - 2)) / ((2 : ℝ) ^ b - 1) := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; ring
    exact (norm_randQuant_sub_le hd hb ξ hx).trans
      (mul_le_mul_of_nonneg_right hcoef (norm_nonneg x))

/-- Instantiation of `IsUnbiasedErrorCompressor` by `randQuant` for all $d \ge 1$ and $b \ge 1$
with $\omega_q = \sqrt{2 \max(d - 2, 0)} / (2^b - 1)$ (reducing to $\omega_q = 0$ in dimension
$d = 1$, where every vector is constant). -/
theorem isUnbiasedErrorCompressor_randQuant_max {b : ℕ} (hb : 1 ≤ b) :
    IsUnbiasedErrorCompressor (randQuant (d := d) b) uniform01Measure
      (Real.sqrt (2 * max ((d : ℝ) - 2) 0) / ((2 : ℝ) ^ b - 1)) := by
  by_cases hd : 2 ≤ d
  · have h2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    rw [max_eq_left (by linarith)]
    exact isUnbiasedErrorCompressor_randQuant hd hb
  · have hd1 : d = 1 := by have := NeZero.pos d; omega
    have hmax0 : max ((d : ℝ) - 2) 0 = 0 := max_eq_right (by subst hd1; norm_num)
    rw [hmax0, mul_zero, Real.sqrt_zero, zero_div, isUnbiasedErrorCompressor_iff]
    refine ⟨le_refl 0, stronglyMeasurable_uncurry_randQuant b, integral_randQuant hb, fun ξ x ↦ ?_⟩
    obtain ⟨i_min, hi_min⟩ := exists_eq_vecMin x
    obtain ⟨i_max, hi_max⟩ := exists_eq_vecMax x
    have hsame : i_min = i_max := Fin.ext (by have := i_min.2; have := i_max.2; omega)
    have heq : vecMin x = vecMax x := hi_min.symm.trans ((congrArg x hsame).trans hi_max)
    rw [randQuant_of_vecMin_eq_vecMax b ξ heq, sub_self, norm_zero, zero_mul]

end QuantizationBounds

end Papers.arxiv_2405_15593

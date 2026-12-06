module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brian C. Kiedrowski, Emily H. Vu,
   "Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media",
   arXiv:2412.19359 (v1), https://arxiv.org/abs/2412.19359. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_19359.Defs
public import Papers.arxiv_2412_19359.MeasureAndMarkov
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Forms and Atomic-Mix Limit for Transit-Length Distributions

Formalization of Sections 2.2, 2.3, and 2.5.2 of Brian C. Kiedrowski and Emily H. Vu,
*Transit-Length Distribution for Particle Transport in Binary Markovian Mixed Media*,
`arXiv:2412.19359v1` (2024), under standard Lean axioms.
-/

public section
noncomputable section

open MeasureTheory Set Real Filter Topology BoundedContinuousFunction intervalIntegral
open TauCeti.Real (erf hasDerivAt_erf tendsto_erf_atTop tendsto_erf_atBot)
open ENNReal (ofReal ofReal_zero ofReal_one ofReal_mul ofReal_add ofReal_le_ofReal ofReal_le_one)
open scoped ENNReal NNReal
namespace Papers.arxiv_2412_19359

/-! ### Coordinate bijection and Jacobian -/

/-- The coordinate map `u(ℓ) = √ℓ - √(k * (s - ℓ))` maps `[0, s]` into `[-√(k * s), √s]`. -/
theorem uFromEll_mem_Icc {k ℓ s : ℝ} (hk : 0 ≤ k) (hℓ : ℓ ∈ Icc 0 s) :
    uFromEll k ℓ s ∈ Icc (-√(k * s)) (√s) := by
  rw [uFromEll_def]; constructor <;> linarith [sqrt_nonneg ℓ, sqrt_nonneg (k * (s - ℓ)),
    sqrt_le_sqrt hℓ.2, sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sub_le_self s hℓ.1) hk)]
/-- The coordinate map `u(ℓ)` maps `(0, s)` into `(-√(k * s), √s)` when `k > 0`. -/
theorem uFromEll_mem_Ioo {k ℓ s : ℝ} (hk : 0 < k) (hℓ : ℓ ∈ Ioo 0 s) :
    uFromEll k ℓ s ∈ Ioo (-√(k * s)) (√s) := by
  rw [uFromEll_def]
  have := sqrt_lt_sqrt (mul_nonneg hk.le (sub_nonneg.mpr hℓ.2.le))
    (mul_lt_mul_of_pos_left (sub_lt_self s hℓ.1) hk)
  exact ⟨by linarith [sqrt_pos.mpr hℓ.1],
    by linarith [sqrt_lt_sqrt hℓ.1.le hℓ.2, sqrt_pos.mpr (mul_pos hk (sub_pos.mpr hℓ.2))]⟩
private theorem u_sq_le_Icc {k u s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hu : u ∈ Icc (-√(k * s)) (√s)) : (u ≤ 0 → u ^ 2 ≤ k * s) ∧ (0 ≤ u → u ^ 2 ≤ s) :=
  ⟨fun h ↦ by
    simpa [sq_sqrt (mul_nonneg hk.le hs)] using sq_le_sq' hu.1 (h.trans (sqrt_nonneg _)),
   fun _ ↦ by simpa [sq_sqrt hs] using sq_le_sq' (by linarith [sqrt_nonneg s]) hu.2⟩
private theorem ellFromU_sq_id {k u s : ℝ} (hs : 0 ≤ s) : ((1 + k) * √s - u) ^ 2 -
    (k * (1 + k) * s - k * u ^ 2) = (1 + k) * (√s - u) ^ 2 := by ring_nf; rw [sq_sqrt hs]; ring
private theorem ellFromU_num_bd {k u s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hu : u ∈ Icc (-√(k * s)) (√s)) : 0 ≤ u + √(k * (1 + k) * s - k * u ^ 2) ∧
      u + √(k * (1 + k) * s - k * u ^ 2) ≤ (1 + k) * √s := by
  set D := k * (1 + k) * s - k * u ^ 2
  refine ⟨(le_or_gt 0 u).elim (fun _ ↦ by positivity) fun h0 ↦ ?_, by
    linarith [(sqrt_le_iff.mpr ⟨by nlinarith [sqrt_nonneg s, hu.2],
      by rw [← sub_nonneg, ellFromU_sq_id hs]; positivity⟩ : √D ≤ (1 + k) * √s - u)]⟩
  have := (u_sq_le_Icc hk hs hu).1 h0.le
  linarith [le_sqrt_of_sq_le (show (-u) ^ 2 ≤ D by dsimp [D]; nlinarith)]
/-- The inverse coordinate map `ℓ(u)` maps `[-√(k * s), √s]` into `[0, s]`. -/
theorem ellFromU_mem_Icc {k u s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hu : u ∈ Icc (-√(k * s)) (√s)) : ellFromU k u s ∈ Icc 0 s := by
  rw [ellFromU_def, mem_Icc]; obtain ⟨hl, hh⟩ := ellFromU_num_bd hk hs hu
  have hk1 := add_pos one_pos hk
  have hsq := sq_le_sq' (by linarith [div_nonneg hl hk1.le, sqrt_nonneg s])
    ((div_le_iff₀ hk1).mpr (by linarith : u + √(k * (1 + k) * s - k * u ^ 2) ≤ √s * (1 + k)))
  rw [sq_sqrt hs] at hsq; exact ⟨sq_nonneg _, hsq⟩
/-- The inverse coordinate map `ℓ(u)` maps `(-√(k * s), √s)` into `(0, s)`. -/
theorem ellFromU_mem_Ioo {k u s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hu : u ∈ Ioo (-√(k * s)) (√s)) : ellFromU k u s ∈ Ioo 0 s := by
  rw [ellFromU_def, mem_Ioo]; set D := k * (1 + k) * s - k * u ^ 2; have hk1 := add_pos one_pos hk
  have hl : 0 < u + √D := (lt_or_ge 0 u).elim (fun _ ↦ by positivity) fun h0 ↦ by
    have h := sq_lt_sq' hu.1 (h0.trans_lt (sqrt_pos.mpr (mul_pos hk hs)))
    rw [sq_sqrt (by positivity)] at h
    linarith [lt_sqrt_of_sq_lt (show (-u) ^ 2 < D by dsimp [D]; nlinarith)]
  have hh : u + √D < (1 + k) * √s := by
    have := sub_pos.mpr hu.2; linarith [(sqrt_lt' (by nlinarith [sqrt_pos.mpr hs, hu.2] :
      0 < (1 + k) * √s - u)).mpr (by rw [← sub_pos, ellFromU_sq_id hs.le]; positivity)]
  have hsq := sq_lt_sq' (by linarith [div_pos hl hk1, sqrt_pos.mpr hs])
    ((div_lt_iff₀ hk1).mpr (by linarith : u + √D < √s * (1 + k)))
  rw [sq_sqrt hs.le] at hsq; exact ⟨sq_pos_of_pos (div_pos hl hk1), hsq⟩
/-- Left-inverse identity `ℓ(u(ℓ)) = ℓ` on `[0, s]`. -/
theorem ellFromU_uFromEll {k ℓ s : ℝ} (hk : 0 ≤ k) (hℓ : ℓ ∈ Icc 0 s) :
    ellFromU k (uFromEll k ℓ s) s = ℓ := by
  rw [ellFromU_def, uFromEll_def]; set a := √ℓ; set b := √(k * (s - ℓ))
  have ha := sq_sqrt hℓ.1; have hb := sq_sqrt (mul_nonneg hk (sub_nonneg.mpr hℓ.2))
  have hd : k * (1 + k) * s - k * (a - b) ^ 2 = (k * a + b) ^ 2 := by
    rw [show k * (1 + k) * s - k * (a - b) ^ 2 = (k * a + b) ^ 2 +
      (1 + k) * (k * s - k * a ^ 2 - b ^ 2) by ring, ha, hb]; ring
  rw [hd, sqrt_sq (by positivity), show (a - b + (k * a + b)) / (1 + k) = a by
    field_simp [show (1 + k : ℝ) ≠ 0 by linarith]; ring, ha]
/-- Right-inverse identity `u(ℓ(u)) = u` on `[-√(k * s), √s]`. -/
theorem uFromEll_ellFromU {k u s : ℝ} (hk : 0 < k) (hs : 0 ≤ s)
    (hu : u ∈ Icc (-√(k * s)) (√s)) : uFromEll k (ellFromU k u s) s = u := by
  set D := k * (1 + k) * s - k * u ^ 2; set r := (u + √D) / (1 + k)
  have hk1 := add_pos one_pos hk; have hb := u_sq_le_Icc hk hs hu
  have hr0 := div_nonneg (ellFromU_num_bd hk hs hu).1 hk1.le
  have hku (h : 0 ≤ u) : (k * u) ^ 2 ≤ D := by
    nlinarith [mul_nonneg (mul_pos hk hk1).le (sub_nonneg.mpr (hb.2 h)), sq_nonneg (k * u),
      show D = (k * u) ^ 2 + k * (1 + k) * (s - u ^ 2) by dsimp [D]; ring]
  have hD0 : 0 ≤ D := (le_or_gt 0 u).elim (fun h ↦ (sq_nonneg _).trans (hku h)) fun h ↦ by
    nlinarith [mul_nonneg hk1.le (sub_nonneg.mpr (hb.1 h.le)), sq_nonneg u,
      show D = (-u) ^ 2 + (1 + k) * (k * s - u ^ 2) by dsimp [D]; ring]
  have hr1 : (1 + k) * r - u = √D := by dsimp [r]; field_simp [hk1.ne']; ring
  have hq : (r - u) ^ 2 = k * (s - r ^ 2) := sub_eq_zero.mp <| mul_left_cancel₀ hk1.ne' <| by
    rw [mul_zero, show (1 + k) * ((r - u) ^ 2 - k * (s - r ^ 2)) = ((1 + k) * r - u) ^ 2 - D
      by dsimp [D]; ring, hr1, sq_sqrt hD0, sub_self]
  have hru : 0 ≤ r - u := (le_or_gt u 0).elim (fun _ ↦ by nlinarith [sqrt_nonneg D])
    fun h0 ↦ by nlinarith [le_sqrt_of_sq_le (hku h0.le)]
  rw [uFromEll_def, ellFromU_def]; change √(r ^ 2) - √(k * (s - r ^ 2)) = u
  rw [sqrt_sq hr0, ← hq, sqrt_sq hru]; ring
theorem ellFromU_zero {k s : ℝ} (hk : 0 ≤ k) (hs : 0 ≤ s) : ellFromU k 0 s = k / (1 + k) * s := by
  rw [ellFromU_def, zero_add, show k * (1 + k) * s - k * (0 : ℝ) ^ 2 = k * (1 + k) * s by ring,
    div_pow, sq_sqrt (by positivity)]; field_simp [show (1 + k : ℝ) ≠ 0 by linarith]
theorem ellFromU_zero_eq_equilibriumVolumeFrac {α k s : ℝ} (hα : α ≠ 0) (hk : 0 ≤ k)
    (hs : 0 ≤ s) : ellFromU k 0 s = equilibriumVolumeFrac α (k * α) * s := by
  rw [ellFromU_zero hk hs, equilibriumVolumeFrac_eq_ratio hα]
theorem uFromEll_equilibrium {k s : ℝ} (hk : 0 < k) (hs : 0 ≤ s) :
    uFromEll k (k / (1 + k) * s) s = 0 := (ellFromU_zero hk.le hs) ▸
  uFromEll_ellFromU hk hs ⟨by linarith [sqrt_nonneg (k * s)], sqrt_nonneg _⟩
theorem continuous_ellFromU (k s : ℝ) : Continuous (fun u ↦ ellFromU k u s) := by
  rw [funext fun u ↦ ellFromU_def k u s]
  exact ((continuous_id.add (continuous_sqrt.comp (by fun_prop))).div_const _).pow 2
theorem continuous_uFromEll (k s : ℝ) : Continuous (fun ℓ ↦ uFromEll k ℓ s) := by
  rw [funext fun ℓ ↦ uFromEll_def k ℓ s]
  exact continuous_sqrt.sub (continuous_sqrt.comp (by fun_prop))
theorem uFromEll_deriv_pos {k ℓ s : ℝ} (hk : 0 < k) (hℓ : ℓ ∈ Ioo 0 s) :
    0 < (√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ))) := by
  have := hℓ.1; have := sub_pos.mpr hℓ.2; positivity
/-- Exact derivative `du / dℓ = (√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ)))` on `(0, s)`. -/
theorem hasDerivAt_uFromEll {k ℓ s : ℝ} (hk : 0 < k) (hℓ : ℓ ∈ Ioo 0 s) :
    HasDerivAt (fun t ↦ uFromEll k t s) ((√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ)))) ℓ := by
  have hsℓ := sub_pos.mpr hℓ.2
  have hlin : HasDerivAt (fun t ↦ k * (s - t)) (-k) ℓ := by
    simpa using ((hasDerivAt_const ℓ s).sub (hasDerivAt_id ℓ)).const_mul k
  convert (hasDerivAt_sqrt hℓ.1.ne').sub (hlin.sqrt (mul_pos hk hsℓ).ne') using 1
  · ext t; exact (uFromEll_def k t s).symm
  · have := (sqrt_pos.mpr hk).ne'; have := (sqrt_pos.mpr hℓ.1).ne'; have := (sqrt_pos.mpr hsℓ).ne'
    rw [sqrt_mul hk.le, sqrt_mul hℓ.1.le, sqrt_mul hk.le]; field_simp; ring_nf
    rw [sq_sqrt hk.le]; ring
/-- Exact derivative `dℓ / du` on `(-√(k * s), √s)`. -/
theorem hasDerivAt_ellFromU {k u s : ℝ} (hk : 0 < k) (hs : 0 < s)
    (hu : u ∈ Ioo (-√(k * s)) (√s)) : HasDerivAt (fun v ↦ ellFromU k v s)
      (2 * √(ellFromU k u s * (s - ellFromU k u s)) /
        (√(s - ellFromU k u s) + √(k * ellFromU k u s))) u := by
  have hℓ := ellFromU_mem_Ioo hk hs hu; have hinv := Filter.Eventually.mono
    (Ioo_mem_nhds hu.1 hu.2) fun _ hv ↦ uFromEll_ellFromU hk hs.le (Ioo_subset_Icc_self hv)
  convert (hasDerivAt_uFromEll hk hℓ).of_local_left_inverse (continuous_ellFromU k s).continuousAt
    (uFromEll_deriv_pos hk hℓ).ne' hinv using 1; rw [inv_div]

/-! ### Exponential factoring and Bessel large-argument asymptotics -/

theorem exp_exponent_uFromEll (α : ℝ) {k ℓ s : ℝ} (hk : 0 ≤ k) (hℓ : ℓ ∈ Icc 0 s) :
    -α * ℓ - (k * α) * (s - ℓ) + 2 * α * √(k * ℓ * (s - ℓ)) = -α * (uFromEll k ℓ s) ^ 2 := by
  rw [uFromEll_def, show k * ℓ * (s - ℓ) = ℓ * (k * (s - ℓ)) by ring, sqrt_mul hℓ.1, sub_sq,
    sq_sqrt hℓ.1, sq_sqrt (mul_nonneg hk (sub_nonneg.mpr hℓ.2))]; ring
/-- Square-root asymptotic density `f̃_{A|A}` pulled back to transit-length `ℓ ∈ (0, s)`. -/
@[expose] def asympSqrtDensityEllAA (α k CA ℓ s : ℝ) : ℝ := indicator (Ioo 0 s)
  (fun t ↦ asympSqrtDensityUAA α k CA (uFromEll k t s) s *
    ((√(s - t) + √(k * t)) / (2 * √(t * (s - t))))) ℓ
theorem asympSqrtDensityEllAA_def (α k CA ℓ s : ℝ) : asympSqrtDensityEllAA α k CA ℓ s =
    indicator (Ioo 0 s) (fun t ↦ asympSqrtDensityUAA α k CA (uFromEll k t s) s *
      ((√(s - t) + √(k * t)) / (2 * √(t * (s - t))))) ℓ := rfl
/-- Square-root asymptotic density `f̃_{A|B}` pulled back to transit-length `ℓ ∈ (0, s)`. -/
@[expose] def asympSqrtDensityEllAB (α k CB ℓ s : ℝ) : ℝ := indicator (Ioo 0 s)
  (fun t ↦ asympSqrtDensityUAB α k CB (uFromEll k t s) s *
    ((√(s - t) + √(k * t)) / (2 * √(t * (s - t))))) ℓ
theorem asympSqrtDensityEllAB_def (α k CB ℓ s : ℝ) : asympSqrtDensityEllAB α k CB ℓ s =
    indicator (Ioo 0 s) (fun t ↦ asympSqrtDensityUAB α k CB (uFromEll k t s) s *
      ((√(s - t) + √(k * t)) / (2 * √(t * (s - t))))) ℓ := rfl
private theorem sqrt_common {α x y : ℝ} (hα : 0 < α) (hx : 0 < x) (hy : 0 < y) :
    (x / y) ^ (1 / 4 : ℝ) * √(α / π) / (2 * √x) = α / √(2 * π * (2 * α * √(x * y))) := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  have h14 : ((x / y) ^ (1 / 4 : ℝ)) ^ 2 = √(x / y) := by
    rw [← rpow_two, ← rpow_mul (div_pos hx hy).le, sqrt_eq_rpow]; norm_num
  have := (sqrt_pos.mpr hy).ne'; have := (sqrt_pos.mpr hx).ne'
  rw [div_pow, mul_pow, h14, sq_sqrt (div_pos hα pi_pos).le, div_pow, mul_pow, sq_sqrt hx.le,
    sqrt_div hx.le, sqrt_mul hx.le, sq_sqrt (by positivity)]
  field_simp [hα.ne', pi_pos.ne', hx.ne']; ring_nf; rw [sq_sqrt hx.le]
theorem asympSqrtDensityEllAA_of_mem {α k CA ℓ s : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hℓ : ℓ ∈ Ioo 0 s) : asympSqrtDensityEllAA α k CA ℓ s = CA * ((1 + √(k * ℓ / (s - ℓ))) *
      (α / √(2 * π * (2 * α * √(k * ℓ * (s - ℓ))))) * Real.exp (-α * (uFromEll k ℓ s) ^ 2)) := by
  have hsℓ := sub_pos.mpr hℓ.2; have := (sqrt_pos.mpr hℓ.1).ne'; have := (sqrt_pos.mpr hsℓ).ne'
  have hc := sqrt_common hα hℓ.1 (mul_pos hk hsℓ)
  rw [show ℓ * (k * (s - ℓ)) = k * ℓ * (s - ℓ) by ring] at hc
  rw [asympSqrtDensityEllAA_def, indicator_of_mem hℓ, asympSqrtDensityUAA_def,
    indicator_of_mem (uFromEll_mem_Icc hk.le (Ioo_subset_Icc_self hℓ)), ellFromU_uFromEll hk.le
    (Ioo_subset_Icc_self hℓ), sqrt_mul hℓ.1.le, sqrt_div (mul_nonneg hk.le hℓ.1.le), ← hc]
  field_simp
theorem asympSqrtDensityEllAB_of_mem {α k CB ℓ s : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hℓ : ℓ ∈ Ioo 0 s) : asympSqrtDensityEllAB α k CB ℓ s = CB * ((k + √(k * (s - ℓ) / ℓ)) *
      (α / √(2 * π * (2 * α * √(k * ℓ * (s - ℓ))))) * Real.exp (-α * (uFromEll k ℓ s) ^ 2)) := by
  have hsℓ := sub_pos.mpr hℓ.2; have := (sqrt_pos.mpr hℓ.1).ne'; have := (sqrt_pos.mpr hsℓ).ne'
  have := (sqrt_pos.mpr hk).ne'; have hc := sqrt_common hα (mul_pos hk hsℓ) hℓ.1
  rw [show k * (s - ℓ) * ℓ = k * ℓ * (s - ℓ) by ring, sqrt_mul hk.le] at hc
  rw [asympSqrtDensityEllAB_def, indicator_of_mem hℓ, asympSqrtDensityUAB_def,
    indicator_of_mem (uFromEll_mem_Icc hk.le (Ioo_subset_Icc_self hℓ)),
    ellFromU_uFromEll hk.le (Ioo_subset_Icc_self hℓ), sqrt_mul hℓ.1.le, sqrt_mul hk.le,
    sqrt_div (mul_nonneg hk.le hsℓ.le), sqrt_mul hk.le, ← hc]
  field_simp; ring_nf; rw [sq_sqrt hk.le]; ring
private theorem sqrt_scale_a {α k c : ℝ} (hα : 0 < α) : √(α * (k * α) * c) = α * √(k * c) := by
  rw [show α * (k * α) * c = α ^ 2 * (k * c) by ring, sqrt_mul (sq_nonneg α), sqrt_sq hα.le]
private theorem div_tendsto_aux {k ℓ s : ℝ} (w₀ w₁ : ℝ) (hk : 0 < k) (hℓ : ℓ ∈ Ioo 0 s)
    (hw : 0 < w₀ + w₁) {f : ℝ → ℝ} (hf : ∀ α > 0, f α = (exp (-α * ℓ - k * α * (s - ℓ)) *
      (α * w₀ * besselI 0 (2 * α * √(k * ℓ * (s - ℓ))) + α * w₁ * besselI 1
        (2 * α * √(k * ℓ * (s - ℓ))))) / ((w₀ + w₁) *
      (α / √(2 * π * (2 * α * √(k * ℓ * (s - ℓ))))) * exp (-α * (uFromEll k ℓ s) ^ 2))) :
    Tendsto f atTop (𝓝 1) := by
  have hℓ0 := hℓ.1; have hsℓ := sub_pos.mpr hℓ.2
  have hz : Tendsto (fun α ↦ 2 * α * √(k * ℓ * (s - ℓ))) atTop atTop :=
    (tendsto_id.const_mul_atTop two_pos).atTop_mul_const (sqrt_pos.mpr (by positivity))
  simpa [mul_one, div_self hw.ne'] using ((((tendsto_const_nhds (x := w₀)).mul
    ((tendsto_sqrt_mul_exp_neg_mul_besselI 0).comp hz)).add ((tendsto_const_nhds (x := w₁)).mul
    ((tendsto_sqrt_mul_exp_neg_mul_besselI 1).comp hz))).div_const (w₀ + w₁)).congr'
    (eventually_gt_atTop (0 : ℝ) |>.mono fun α hα ↦ by
      dsimp only [Function.comp_def]; rw [hf α hα, show exp (-α * ℓ - k * α * (s - ℓ)) =
        exp (-α * (uFromEll k ℓ s) ^ 2) * exp (-(2 * α * √(k * ℓ * (s - ℓ)))) by
        rw [← exp_add, ← exp_exponent_uFromEll α hk.le (Ioo_subset_Icc_self hℓ)]; congr 1; ring]
      field_simp [(by positivity : √(2 * π * (2 * α * √(k * ℓ * (s - ℓ)))) ≠ 0),
        (exp_pos _).ne', hα.ne', hw.ne'])
theorem tendsto_transitDensityAA_div_asympSqrtDensityEllAA {k ℓ s : ℝ} (hk : 0 < k)
    (hℓ : ℓ ∈ Ioo 0 s) : Tendsto
      (fun α ↦ transitDensityAA α (k * α) ℓ s / asympSqrtDensityEllAA α k 1 ℓ s) atTop (𝓝 1) := by
  refine div_tendsto_aux 1 (√(k * ℓ / (s - ℓ))) hk hℓ (by positivity) fun α hα ↦ ?_
  rw [transitDensityAA_of_mem hℓ, asympSqrtDensityEllAA_of_mem hα hk hℓ, one_mul, mul_one,
    mul_assoc (α * (k * α)), sqrt_scale_a hα, mul_div_assoc (α * (k * α)), sqrt_scale_a hα]
  ring_nf
theorem tendsto_transitDensityAB_div_asympSqrtDensityEllAB {k ℓ s : ℝ} (hk : 0 < k)
    (hℓ : ℓ ∈ Ioo 0 s) : Tendsto
      (fun α ↦ transitDensityAB α (k * α) ℓ s / asympSqrtDensityEllAB α k 1 ℓ s) atTop (𝓝 1) := by
  refine div_tendsto_aux k (√(k * (s - ℓ) / ℓ)) hk hℓ (by positivity) fun α hα ↦ ?_
  rw [transitDensityAB_of_mem hℓ, asympSqrtDensityEllAB_of_mem hα hk hℓ, one_mul, mul_assoc
    (α * (k * α)), sqrt_scale_a hα, mul_div_assoc (α * (k * α)), sqrt_scale_a hα, mul_comm k α]
  ring_nf

/-! ### First-order Taylor linearization of the skew factors -/

/-- Fourth-root skew factor `(ℓ(u) / (k * (s - ℓ(u)))) ^ (1 / 4)` in `u`-coordinates. -/
@[expose] def skewFactor (k s u : ℝ) : ℝ :=
  (ellFromU k u s / (k * (s - ellFromU k u s))) ^ (1 / 4 : ℝ)
theorem skewFactor_def (k s u : ℝ) : skewFactor k s u =
    (ellFromU k u s / (k * (s - ellFromU k u s))) ^ (1 / 4 : ℝ) := rfl
/-- Reciprocal fourth-root skew factor `(k * (s - ℓ(u)) / ℓ(u)) ^ (1 / 4)` in `u`-coordinates. -/
@[expose] def skewFactorInv (k s u : ℝ) : ℝ :=
  (k * (s - ellFromU k u s) / ellFromU k u s) ^ (1 / 4 : ℝ)
theorem skewFactorInv_def (k s u : ℝ) :
    skewFactorInv k s u = (k * (s - ellFromU k u s) / ellFromU k u s) ^ (1 / 4 : ℝ) := rfl
private theorem ellFromU_zero_ratio {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ellFromU k 0 s / (k * (s - ellFromU k 0 s)) = 1 := by
  rw [ellFromU_zero hk.le hs.le]
  field_simp [hk.ne', hs.ne', show (1 + k : ℝ) ≠ 0 by linarith]; ring
@[simp] theorem skewFactor_zero {k s : ℝ} (hk : 0 < k) (hs : 0 < s) : skewFactor k s 0 = 1 := by
  rw [skewFactor_def, ellFromU_zero_ratio hk hs, one_rpow]
@[simp] theorem skewFactorInv_zero {k s : ℝ} (hk : 0 < k) (hs : 0 < s) : skewFactorInv k s 0 =
    1 := by rw [skewFactorInv_def, ← inv_div, ellFromU_zero_ratio hk hs, inv_one, one_rpow]
theorem hasDerivAt_skewFactor {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (skewFactor k s) (asympBCoeff k 1 s) 0 := by
  have hk1 := add_pos one_pos hk; set r := s / (1 + k); have hr : 0 < r := div_pos hs hk1
  have hval0 : ellFromU k 0 s = k * r := by rw [ellFromU_zero hk.le hs.le]; dsimp [r]; ring
  have hs0 : s - k * r = r := by dsimp [r]; field_simp [hk1.ne']; ring
  have := (sqrt_pos.mpr hr).ne'; have := (sqrt_pos.mpr hk).ne'
  have hℓ0 : HasDerivAt (fun v ↦ ellFromU k v s) (2 / (1 + k) * √(k * r)) 0 := by
    convert hasDerivAt_ellFromU hk hs ⟨neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hk hs)),
      sqrt_pos.mpr hs⟩ using 1
    rw [hval0, hs0, show k * r * r = r * (k * r) by ring, show k * (k * r) = k ^ 2 * r by ring,
      sqrt_mul hr.le, sqrt_mul (sq_nonneg k), sqrt_sq hk.le]; field_simp
  have hq : HasDerivAt (fun v ↦ ellFromU k v s / (k * (s - ellFromU k v s)))
      (2 * √((1 + k) / (k * s))) 0 := by
    convert hℓ0.div (by simpa [mul_comm, neg_mul] using
      ((hasDerivAt_const 0 s).sub hℓ0).const_mul k) (by rw [hval0, hs0]; positivity) using 1
    rw [hval0, hs0, show (1 + k) / (k * s) = (k * r)⁻¹ by dsimp [r]; field_simp [hk1.ne'],
      sqrt_inv]; have := (sqrt_pos.mpr (mul_pos hk hr)).ne'
    field_simp; ring_nf; rw [sq_sqrt (mul_pos hk hr).le]; ring
  convert hq.rpow_const (p := (1 / 4 : ℝ)) (Or.inl (by rw [ellFromU_zero_ratio hk hs]; norm_num))
    using 1; · ext u; exact (skewFactor_def k s u).symm
  · rw [ellFromU_zero_ratio hk hs, one_rpow, asympBCoeff_def]; ring
theorem hasDerivAt_skewFactorInv {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    HasDerivAt (skewFactorInv k s) (asympBCoeff k 0 s) 0 := by
  have heq : ∀ᶠ u in 𝓝 0, skewFactorInv k s u = (skewFactor k s u)⁻¹ := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hk hs)))
      (sqrt_pos.mpr hs)] with u hu
    have hℓ := ellFromU_mem_Ioo hk hs hu; rw [skewFactorInv_def, skewFactor_def, ← inv_rpow
      (div_nonneg hℓ.1.le (mul_nonneg hk.le (sub_nonneg.mpr hℓ.2.le))), inv_div]
  exact (((hasDerivAt_skewFactor hk hs).inv (by simp [hk, hs])).congr_of_eventuallyEq
    heq).congr_deriv (by simp [hk, hs, asympBCoeff_def]; ring)
theorem asympBCoeff_mix (k ω s : ℝ) : ω * asympBCoeff k 1 s + (1 - ω) * asympBCoeff k 0 s =
    asympBCoeff k ω s := by simp only [asympBCoeff_def]; ring

/-! ### Truncation bounds and exact normalization -/

theorem neg_sqrt_le_asympUMinus (k ω s : ℝ) : -√(k * s) ≤ asympUMinus k ω s := by
  rw [asympUMinus_def]; split_ifs <;> [exact le_max_left _ _; exact le_rfl]
theorem asympUPlus_le_sqrt (k ω s : ℝ) : asympUPlus k ω s ≤ √s := by
  rw [asympUPlus_def]; split_ifs <;> [exact min_le_left _ _; exact le_rfl]
theorem asympUMinus_lt_zero {k ω s : ℝ} (hk : 0 < k) (hs : 0 < s) : asympUMinus k ω s < 0 := by
  have h0 := neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hk hs)); rw [asympUMinus_def]
  split_ifs with hb <;> [exact max_lt h0 (div_neg_of_neg_of_pos (by norm_num) hb); exact h0]
theorem zero_lt_asympUPlus {k ω s : ℝ} (hs : 0 < s) : 0 < asympUPlus k ω s := by
  rw [asympUPlus_def]; split_ifs with hb <;> first
    | exact lt_min (sqrt_pos.mpr hs) (div_pos_of_neg_of_neg (by norm_num) hb)
    | exact sqrt_pos.mpr hs
theorem asympUMinus_lt_asympUPlus {k ω s : ℝ} (hk : 0 < k) (hs : 0 < s) : asympUMinus k ω s <
    asympUPlus k ω s := (asympUMinus_lt_zero hk hs).trans (zero_lt_asympUPlus hs)
theorem one_add_asympBCoeff_mul_nonneg {k ω s u : ℝ}
    (hu : u ∈ Icc (asympUMinus k ω s) (asympUPlus k ω s)) : 0 ≤ 1 + asympBCoeff k ω s * u := by
  rcases lt_trichotomy (asympBCoeff k ω s) 0 with hb | hb | hb
  · have h := hu.2; rw [asympUPlus_def] at h; split_ifs at h with hlt
    · nlinarith [h.trans (min_le_right _ _), div_mul_cancel₀ (-1 : ℝ) hb.ne]
    · exact absurd hb hlt
  · simp [hb]
  · have h := hu.1; rw [asympUMinus_def] at h; split_ifs at h with hlt
    · nlinarith [(le_max_right _ _).trans h, div_mul_cancel₀ (-1 : ℝ) hb.ne']
    · exact absurd hb hlt
theorem integral_one_add_mul_gaussian {α uMinus uPlus b : ℝ} (hα : 0 < α) :
    ∫ u in uMinus..uPlus, (1 + b * u) * √(α / π) * Real.exp (-α * u ^ 2) =
      1 / 2 * (TauCeti.Real.erf (√α * uPlus) - TauCeti.Real.erf (√α * uMinus) -
        b / √(π * α) * (Real.exp (-α * uPlus ^ 2) - Real.exp (-α * uMinus ^ 2))) := by
  let F := fun u ↦ 1 / 2 * (erf (√α * u) - b / √(π * α) * exp (-α * u ^ 2))
  have hderiv : ∀ u ∈ uIcc uMinus uPlus,
      HasDerivAt F ((1 + b * u) * √(α / π) * exp (-α * u ^ 2)) u := fun u _ ↦ by
    have h1 := (hasDerivAt_erf (√α * u)).comp u (by simpa using (hasDerivAt_id u).const_mul (√α))
    have h2 : HasDerivAt (fun t ↦ exp (-α * t ^ 2)) (exp (-α * u ^ 2) * (-α * (2 * u))) u := by
      simpa using ((hasDerivAt_pow 2 u).const_mul (-α)).exp
    convert (h1.sub (h2.const_mul (b / √(π * α)))).const_mul (1 / 2 : ℝ) using 1; · rfl
    · rw [show -(√α * u) ^ 2 = -α * u ^ 2 by rw [mul_pow, sq_sqrt hα.le]; ring, sqrt_div hα.le,
        sqrt_mul pi_pos.le]; have := (sqrt_pos.mpr hα).ne'; have := (sqrt_pos.mpr pi_pos).ne'
      field_simp; ring_nf; rw [sq_sqrt hα.le]
  rw [integral_eq_sub_of_hasDerivAt hderiv (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; ring
theorem asympNormConst_denom_pos {α uMinus uPlus b : ℝ} (hα : 0 < α) (hu : uMinus < uPlus)
    (hnonneg : ∀ u ∈ Icc uMinus uPlus, 0 ≤ 1 + b * u)
    (hpos : ∃ u ∈ Ioo uMinus uPlus, 0 < 1 + b * u) :
    0 < TauCeti.Real.erf (√α * uPlus) - TauCeti.Real.erf (√α * uMinus) -
      b / √(π * α) * (Real.exp (-α * uPlus ^ 2) - Real.exp (-α * uMinus ^ 2)) := by
  obtain ⟨u₀, hu₀, hgu₀⟩ := hpos; have hint := intervalIntegral.integral_pos hu
    (by fun_prop : Continuous fun u ↦ (1 + b * u) * √(α / π) * exp (-α * u ^ 2)).continuousOn
    (fun u hm ↦ mul_nonneg (mul_nonneg (hnonneg u (Ioc_subset_Icc_self hm)) (sqrt_nonneg _))
      (exp_nonneg _)) ⟨u₀, Ioo_subset_Icc_self hu₀,
      mul_pos (mul_pos hgu₀ (sqrt_pos.mpr (div_pos hα pi_pos))) (exp_pos _)⟩
  rw [integral_one_add_mul_gaussian hα] at hint; linarith
theorem asympNormC_pos {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s) :
    0 < asympNormC α k ω s := by
  rw [asympNormC_def, asympNormConst_def]; exact div_pos two_pos (asympNormConst_denom_pos hα
    (asympUMinus_lt_asympUPlus hk hs) (fun _ hm ↦ one_add_asympBCoeff_mul_nonneg hm)
    ⟨0, ⟨asympUMinus_lt_zero hk hs, zero_lt_asympUPlus hs⟩, by simp⟩)
theorem asympLinearDensityU_nonneg {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s)
    (u : ℝ) : 0 ≤ asympLinearDensityU α k ω u s := by
  rw [asympLinearDensityU_def]; exact indicator_nonneg (fun _ hv ↦ mul_nonneg (mul_nonneg
    (mul_nonneg (asympNormC_pos hα hk hs).le (one_add_asympBCoeff_mul_nonneg hv))
    (sqrt_nonneg _)) (exp_nonneg _)) u
@[fun_prop] theorem measurable_asympLinearDensityU (α k ω s : ℝ) :
    Measurable (fun u ↦ asympLinearDensityU α k ω u s) := by
  simp only [asympLinearDensityU_def]; exact Measurable.indicator (by fun_prop) measurableSet_Icc
theorem integrable_asympLinearDensityU (α k ω s : ℝ) :
    Integrable (fun u ↦ asympLinearDensityU α k ω u s) := by
  simp only [asympLinearDensityU_def]; exact (integrable_indicator_iff measurableSet_Icc).mpr
    ((Continuous.continuousOn (by fun_prop)).integrableOn_compact isCompact_Icc)
theorem integral_Icc_asympLinearDensityU {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s) :
    ∫ u in Icc (asympUMinus k ω s) (asympUPlus k ω s), asympLinearDensityU α k ω u s = 1 := by
  set D := erf (√α * asympUPlus k ω s) - erf (√α * asympUMinus k ω s) - asympBCoeff k ω s /
    √(π * α) * (exp (-α * asympUPlus k ω s ^ 2) - exp (-α * asympUMinus k ω s ^ 2))
  have hden : D ≠ 0 := (asympNormConst_denom_pos hα (asympUMinus_lt_asympUPlus hk hs)
    (fun _ hm ↦ one_add_asympBCoeff_mul_nonneg hm)
    ⟨0, ⟨asympUMinus_lt_zero hk hs, zero_lt_asympUPlus hs⟩, by simp⟩).ne'
  have hcongr : ∫ u in Icc (asympUMinus k ω s) (asympUPlus k ω s), asympLinearDensityU α k ω u s =
      ∫ u in Icc (asympUMinus k ω s) (asympUPlus k ω s), asympNormC α k ω s *
        ((1 + asympBCoeff k ω s * u) * √(α / π) * exp (-α * u ^ 2)) := setIntegral_congr_fun
    measurableSet_Icc fun u hu ↦ by rw [asympLinearDensityU_def, indicator_of_mem hu]; ring
  rw [hcongr, integral_Icc_eq_integral_Ioc, ← integral_of_le (asympUMinus_lt_asympUPlus hk hs).le,
    intervalIntegral.integral_const_mul, integral_one_add_mul_gaussian hα, asympNormC_def,
    asympNormConst_def]; change (2 / D) * (1 / 2 * D) = 1; field_simp [hden]
theorem integral_asympLinearDensityU {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s) :
    ∫ u, asympLinearDensityU α k ω u s = 1 := by
  rw [← integral_Icc_asympLinearDensityU hα hk hs (ω := ω), ← MeasureTheory.integral_indicator
    measurableSet_Icc]; simp only [asympLinearDensityU_def, indicator_indicator, inter_self]
theorem asympLinearDensityEll_nonneg {α β ω s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (ℓ : ℝ) : 0 ≤ asympLinearDensityEll α β ω ℓ s := by
  rw [asympLinearDensityEll_def]; exact indicator_nonneg (fun _ _ ↦ mul_nonneg
    (asympLinearDensityU_nonneg hα (by rw [rateRatio_def]; positivity) hs _) (by positivity)) ℓ
@[fun_prop] theorem measurable_asympLinearDensityEll (α β ω s : ℝ) :
    Measurable (fun ℓ ↦ asympLinearDensityEll α β ω ℓ s) := by
  simp only [asympLinearDensityEll_def]; exact Measurable.indicator
    (((measurable_asympLinearDensityU α _ ω s).comp (continuous_uFromEll _ s).measurable).mul
      (by fun_prop)) measurableSet_Ioo
private theorem uFromEll_deriv_on {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ∀ ℓ ∈ Ioo (min 0 s) (max 0 s), HasDerivAt (fun t ↦ uFromEll k t s)
      ((√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ)))) ℓ := fun _ hℓ ↦
  hasDerivAt_uFromEll hk (by rwa [min_eq_left hs.le, max_eq_right hs.le] at hℓ)
private theorem uFromEll_deriv_nonneg {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    ∀ ℓ ∈ Ioo (min 0 s) (max 0 s), 0 ≤ (√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ))) :=
  fun _ hℓ ↦ (uFromEll_deriv_pos hk (by rwa [min_eq_left hs.le, max_eq_right hs.le] at hℓ)).le
private theorem integral_comp_uFromEll {k s : ℝ} (hk : 0 < k) (hs : 0 < s) (g : ℝ → ℝ) :
    ∫ ℓ in (0 : ℝ)..s, (g ∘ fun t ↦ uFromEll k t s) ℓ *
        ((√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ)))) = ∫ u in Icc (-√(k * s)) (√s), g u := by
  rw [integral_comp_mul_deriv_of_deriv_nonneg (continuous_uFromEll k s).continuousOn
    (uFromEll_deriv_on hk hs) (uFromEll_deriv_nonneg hk hs), show uFromEll k 0 s = -√(k * s) by
    simp [uFromEll_def], show uFromEll k s s = √s by simp [uFromEll_def], integral_of_le
    (by linarith [sqrt_nonneg (k * s), sqrt_nonneg s]), ← integral_Icc_eq_integral_Ioc]
theorem integrableOn_asympLinearDensityEll {α β ω s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) : IntegrableOn (fun ℓ ↦ asympLinearDensityEll α β ω ℓ s) (Ioo 0 s) := by
  set k := rateRatio α β; have hk : 0 < k := by dsimp [k]; rw [rateRatio_def]; positivity
  have hint := (integrable_comp_mul_deriv_iff_of_deriv_nonneg (f := fun ℓ ↦ uFromEll k ℓ s)
    (f' := fun ℓ ↦ (√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ))))
    (g := fun u ↦ asympLinearDensityU α k ω u s) (continuous_uFromEll k s).continuousOn
    (uFromEll_deriv_on hk hs) (uFromEll_deriv_nonneg hk hs)).mpr
      (integrable_asympLinearDensityU α k ω s).intervalIntegrable
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hs.le] at hint
  exact hint.congr_fun (fun ℓ hℓ ↦ by rw [asympLinearDensityEll_def, indicator_of_mem hℓ]; rfl)
    measurableSet_Ioo
theorem integrable_asympLinearDensityEll {α β ω s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    Integrable (fun ℓ ↦ asympLinearDensityEll α β ω ℓ s) := by
  have h := (integrable_indicator_iff measurableSet_Ioo).mpr
    (integrableOn_asympLinearDensityEll hα hβ hs (ω := ω))
  exact h.congr (ae_of_all _ fun ℓ ↦ by
    by_cases m : ℓ ∈ Ioo 0 s <;> simp [m, asympLinearDensityEll_def])
theorem integral_Ioo_asympLinearDensityEll {α β ω s : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hs : 0 < s) : ∫ ℓ in Ioo 0 s, asympLinearDensityEll α β ω ℓ s = 1 := by
  set k := rateRatio α β; have hk : 0 < k := by dsimp [k]; rw [rateRatio_def]; positivity
  have hcongr : ∫ ℓ in Ioo 0 s, asympLinearDensityEll α β ω ℓ s = ∫ ℓ in (0 : ℝ)..s,
      ((fun u ↦ asympLinearDensityU α k ω u s) ∘ fun t ↦ uFromEll k t s) ℓ *
        ((√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ)))) := by
    rw [integral_of_le hs.le, integral_Ioc_eq_integral_Ioo]; exact setIntegral_congr_fun
      measurableSet_Ioo fun ℓ hℓ ↦ by rw [asympLinearDensityEll_def, indicator_of_mem hℓ]; rfl
  rw [hcongr, integral_comp_uFromEll hk hs, ← integral_Icc_asympLinearDensityU hα hk hs (ω := ω),
    ← MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_indicator measurableSet_Icc]
  simp only [asympLinearDensityU_def, indicator_indicator, inter_eq_right.mpr
    (Icc_subset_Icc (neg_sqrt_le_asympUMinus k ω s) (asympUPlus_le_sqrt k ω s)), inter_self]
theorem integral_asympLinearDensityEll {α β ω s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    ∫ ℓ, asympLinearDensityEll α β ω ℓ s = 1 := by
  rw [← integral_Ioo_asympLinearDensityEll hα hβ hs (ω := ω), ← MeasureTheory.integral_indicator
    measurableSet_Ioo]; simp only [asympLinearDensityEll_def, indicator_indicator, inter_self]

/-! ### Bessel bounds, `L¹` integrability, and `L²` divergence -/

private theorem bessel_large_bd (ν : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 1 ≤ z → exp (-z) * besselI ν z ≤ C := by
  obtain ⟨C₁, _, hlg⟩ := exists_abs_besselI_sub_leading_le_large ν
  refine ⟨(2 * π) ^ (-(1 / 2 : ℝ)) + C₁, by positivity, fun z hz1 ↦ ?_⟩
  have hl : (2 * π * z) ^ (-(1 / 2 : ℝ)) ≤ (2 * π) ^ (-(1 / 2 : ℝ)) := by
    rw [mul_rpow (by positivity) (zero_le_one.trans hz1)]
    exact mul_le_of_le_one_right (by positivity)
      (rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num))
  have hz32 := rpow_le_one_of_one_le_of_nonpos hz1 (by norm_num : -(3 / 2 : ℝ) ≤ 0)
  have hI : besselI ν z ≤ ((2 * π) ^ (-(1 / 2 : ℝ)) + C₁) * exp z := by
    nlinarith [(abs_le.mp (hlg z hz1)).2, exp_pos z,
      mul_le_mul_of_nonneg_right hz32 (exp_pos z).le,
      mul_le_mul_of_nonneg_right hl (exp_pos z).le]
  exact (mul_le_mul_of_nonneg_left hI (exp_nonneg _)).trans_eq
    (by rw [exp_neg]; field_simp [(exp_pos z).ne'])
private theorem bessel_zero_bd :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 ≤ z → exp (-z) * besselI 0 z ≤ C := by
  obtain ⟨C₁, _, hlg⟩ := bessel_large_bd 0; obtain ⟨C₀, hC₀⟩ := isCompact_Icc.bddAbove_image
    (by simpa using continuous_besselI_natCast 0 : Continuous (besselI 0)).continuousOn
  refine ⟨max (max C₀ 1) C₁, by positivity, fun z hz ↦ ?_⟩
  rcases le_or_gt 1 z with hz1 | hz1; · exact (hlg z hz1).trans (le_max_right _ _)
  exact (mul_le_mul (exp_le_one_iff.mpr (neg_nonpos.mpr hz)) (hC₀ ⟨z, ⟨hz, hz1.le⟩, rfl⟩)
    (besselI_zero_left_pos z).le zero_le_one).trans
    (by linarith [le_max_left (max C₀ 1) C₁, le_max_left C₀ 1])
private theorem bessel_one_bd :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℝ, 0 < z → exp (-z) * besselI 1 z ≤ C * z := by
  obtain ⟨C₁, _, hlg⟩ := bessel_large_bd 1
  obtain ⟨C₂, hC₂, hsm⟩ := exists_abs_besselI_sub_leading_le_small (ν := 1) (by norm_num)
  refine ⟨max C₁ (1 / 2 + C₂), by positivity, fun z hz ↦ ?_⟩
  rcases le_or_gt 1 z with hz1 | hz1
  · exact (hlg z hz1).trans ((le_max_left _ _).trans (le_mul_of_one_le_right (by positivity) hz1))
  · have h1 := (abs_le.mp (hsm z ⟨hz, hz1.le⟩)).2
    rw [show (1 + 1 : ℝ) = 2 by norm_num, Gamma_two, inv_one, one_mul, rpow_one] at h1
    have hz3 := (rpow_le_rpow_of_exponent_ge hz hz1.le (by norm_num : (1 : ℝ) ≤ 1 + 2)).trans_eq
      (rpow_one z)
    have hI : besselI 1 z ≤ (1 / 2 + C₂) * z := ((sub_le_iff_le_add'.mp h1).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left hz3 hC₂.le) _)).trans_eq (by ring)
    exact (mul_le_mul (exp_le_one_iff.mpr (neg_nonpos.mpr hz.le)) hI (besselI_pos (ν := 1)
      (by norm_num) hz).le zero_le_one).trans (by rw [one_mul]; gcongr; exact le_max_right _ _)
private theorem density_exp_bd {k s : ℝ} (hk : 0 < k) (hs : 0 < s) : ∃ M : ℝ, 0 < M ∧ ∀ {α ℓ : ℝ},
    0 < α → ℓ ∈ Ioo 0 s →
      transitDensityAA α (k * α) ℓ s ≤ M * (α + α ^ 2) * exp (-α * uFromEll k ℓ s ^ 2) ∧
      transitDensityAB α (k * α) ℓ s ≤ M * (α + α ^ 2) * exp (-α * uFromEll k ℓ s ^ 2) := by
  obtain ⟨C₀, _, hI0⟩ := bessel_zero_bd; obtain ⟨C₁, _, hI1⟩ := bessel_one_bd
  let M := C₀ * max 1 k + 2 * C₁ * k * s; refine ⟨M, by positivity, fun {α ℓ} hα hℓ ↦ ?_⟩
  let A := 2 * √(α * (k * α) * ℓ * (s - ℓ)); let z := 2 * α * √(k * ℓ * (s - ℓ))
  have hbd {r a d : ℝ} (ha : 0 < a) (hd : 0 < d) (has : a ≤ s) (hr : r ≤ max 1 k)
      (had : a * d = ℓ * (s - ℓ)) : exp (-α * ℓ - k * α * (s - ℓ)) * (r * α * besselI 0 A +
        √(α * (k * α) * a / d) * besselI 1 A) ≤
      M * (α + α ^ 2) * exp (-α * uFromEll k ℓ s ^ 2) := by
    have hℓ0 := hℓ.1; have hsℓ := sub_pos.mpr hℓ.2; have hz : 0 < z := by dsimp [z]; positivity
    have hA : A = z := by
      dsimp [A, z]; rw [mul_assoc (α * (k * α)), sqrt_scale_a hα, ← mul_assoc k]; ring
    have hexp : exp (-α * ℓ - k * α * (s - ℓ)) = exp (-α * uFromEll k ℓ s ^ 2) * exp (-z) := by
      rw [← exp_add, ← exp_exponent_uFromEll α hk.le (Ioo_subset_Icc_self hℓ)]; dsimp [z]
      congr 1; ring
    have h0 : r * α * (exp (-z) * besselI 0 z) ≤ C₀ * max 1 k * α := (mul_le_mul
      (mul_le_mul_of_nonneg_right hr hα.le) (hI0 z hz.le) (mul_nonneg (exp_nonneg _)
        (besselI_zero_left_pos z).le) (by positivity)).trans_eq (by ring)
    have hid : √(α * (k * α) * a / d) * z = 2 * α ^ 2 * (k * a) :=
      (sq_eq_sq₀ (by positivity) (by positivity)).mp <| by
        dsimp [z]; rw [mul_pow, mul_pow, sq_sqrt (by positivity), mul_pow,
          sq_sqrt (by positivity), mul_assoc k, ← had]; field_simp [hd.ne']
    have h1 : √(α * (k * α) * a / d) * (exp (-z) * besselI 1 z) ≤ 2 * C₁ * k * s * α ^ 2 :=
      (mul_le_mul_of_nonneg_left (hI1 z hz) (sqrt_nonneg _)).trans
        (by rw [mul_left_comm, hid]; nlinarith [show 0 ≤ C₁ * α ^ 2 * k by positivity])
    have hsum : exp (-z) * (r * α * besselI 0 z + √(α * (k * α) * a / d) * besselI 1 z) ≤
        M * (α + α ^ 2) := by
      dsimp [M]; nlinarith [show 0 ≤ C₀ * max 1 k * α ^ 2 by positivity,
        show 0 ≤ 2 * C₁ * k * s * α by positivity]
    rw [hA, hexp, mul_assoc]
    exact (mul_le_mul_of_nonneg_left hsum (exp_nonneg _)).trans_eq (by ring)
  refine ⟨?_, ?_⟩
  · rw [transitDensityAA_of_mem hℓ]
    simpa only [one_mul] using hbd hℓ.1 (sub_pos.mpr hℓ.2) hℓ.2.le (le_max_left _ _) rfl
  · rw [transitDensityAB_of_mem hℓ]
    exact hbd (sub_pos.mpr hℓ.2) hℓ.1 (by linarith [hℓ.1]) (le_max_right _ _) (mul_comm _ _)
theorem exists_bound_transitDensityA {α β s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (ω : ℝ) : ∃ M : ℝ, 0 ≤ M ∧ ∀ ℓ ∈ Ioo 0 s, |transitDensityA α β ω ℓ s| ≤ M := by
  let k := β / α; have hk : 0 < k := div_pos hβ hα
  have hka : k * α = β := div_mul_cancel₀ β hα.ne'; obtain ⟨C, _, hbd⟩ := density_exp_bd hk hs
  refine ⟨(|ω| + |1 - ω|) * (C * (α + α ^ 2)), by positivity, fun ℓ hℓ ↦ ?_⟩
  have hexp1 : exp (-α * (uFromEll k ℓ s) ^ 2) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [sq_nonneg (uFromEll k ℓ s)])
  obtain ⟨hAA0, hAB0⟩ := hbd hα hℓ; rw [transitDensityA_def]; refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (transitDensityAA_nonneg hα.le _ _ _),
    abs_of_nonneg (transitDensityAB_nonneg _ hβ.le _ _)]
  nlinarith [(hka ▸ hAA0).trans (mul_le_of_le_one_right (by positivity) hexp1),
    (hka ▸ hAB0).trans (mul_le_of_le_one_right (by positivity) hexp1),
    abs_nonneg ω, abs_nonneg (1 - ω)]
theorem integrableOn_transitDensityA {α β ω s : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    IntegrableOn (fun ℓ ↦ transitDensityA α β ω ℓ s) (Ioo 0 s) := by
  obtain ⟨M, _, hM⟩ := exists_bound_transitDensityA hα hβ hs ω
  refine IntegrableOn.of_bound measure_Ioo_lt_top
    (measurable_transitDensityA α β ω s).aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ hℓ
  simpa [Real.norm_eq_abs] using hM ℓ hℓ
theorem integrableOn_abs_transitDensityA_sub_asympLinearDensityEll {α β ω s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) : IntegrableOn
      (fun ℓ ↦ |transitDensityA α β ω ℓ s - asympLinearDensityEll α β ω ℓ s|) (Ioo 0 s) :=
  ((integrableOn_transitDensityA hα hβ hs).sub (integrableOn_asympLinearDensityEll hα hβ hs)).abs
theorem memLp_one_transitDensityA_sub_asympLinearDensityEll {α β ω s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) : MemLp
      (fun ℓ ↦ transitDensityA α β ω ℓ s - asympLinearDensityEll α β ω ℓ s) 1
      (volume.restrict (Ioo 0 s)) := memLp_one_iff_integrable.mpr
  ((integrableOn_transitDensityA hα hβ hs).sub (integrableOn_asympLinearDensityEll hα hβ hs))
private theorem asymp_sq_not_int_of {α β ω s c : ℝ} (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s)
    (hc : 0 < c) (d : ℝ → ℝ) (hd_meas : Measurable d)
    (hex : ∀ ε > 0, ∃ a b, Ioo a b ⊆ Ioo 0 s ∧
      (∀ ℓ ∈ Ioo a b, 0 < d ℓ ∧ d ℓ < ε ∧
        0 ≤ asympBCoeff (rateRatio α β) ω s * uFromEll (rateRatio α β) ℓ s ∧
        c / √(d ℓ) ≤ (√(s - ℓ) + √(rateRatio α β * ℓ)) / (2 * √(ℓ * (s - ℓ)))) ∧
      ¬ IntegrableOn (fun ℓ ↦ (d ℓ)⁻¹) (Ioo a b)) :
    ¬ IntegrableOn (fun ℓ ↦ (transitDensityA α β ω ℓ s -
      asympLinearDensityEll α β ω ℓ s) ^ 2) (Ioo 0 s) := by
  intro hint; set k := rateRatio α β
  have hk : 0 < k := by dsimp [k]; rw [rateRatio_def]; positivity
  obtain ⟨M, _, hM⟩ := exists_bound_transitDensityA hα hβ hs ω
  set m := max (k * s) s; set c₀ := asympNormC α k ω s * √(α / π) * exp (-α * m) * c
  have hc₀ : 0 < c₀ := by have := asympNormC_pos hα hk hs (ω := ω); positivity
  obtain ⟨a, b, hsub, hprop, hnot⟩ := hex ((c₀ / (2 * (M + 1))) ^ 2) (by positivity)
  have hdom : IntegrableOn (fun ℓ ↦ (c₀ / 2) ^ 2 * (d ℓ)⁻¹) (Ioo a b) := by
    refine (hint.mono_set hsub).mono' (hd_meas.inv.const_mul _).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with ℓ hℓ
    obtain ⟨hd0, hds, hbu, hj⟩ := hprop ℓ hℓ; set u := uFromEll k ℓ s; set r := √(d ℓ)
    have huc := uFromEll_mem_Icc hk.le (Ioo_subset_Icc_self (hsub hℓ))
    have hm : u ∈ Icc (asympUMinus k ω s) (asympUPlus k ω s) := by
      rw [asympUMinus_def, asympUPlus_def]; constructor <;> split_ifs with hb <;> first
        | exact huc.1 | exact huc.2
        | exact max_le huc.1 (by nlinarith [div_mul_cancel₀ (-1 : ℝ) hb.ne'])
        | exact le_min huc.2 (by nlinarith [div_mul_cancel₀ (-1 : ℝ) hb.ne])
    have hsq : u ^ 2 ≤ m := (le_or_gt 0 u).elim (fun h ↦ ((u_sq_le_Icc hk hs.le huc).2 h).trans
      (le_max_right _ _)) fun h ↦ ((u_sq_le_Icc hk hs.le huc).1 h.le).trans (le_max_left _ _)
    have hf : c₀ / r ≤ asympLinearDensityEll α β ω ℓ s := by
      have hC := (asympNormC_pos hα hk hs (ω := ω)).le
      have h1bu : 1 ≤ 1 + asympBCoeff k ω s * u := by linarith
      have hexp := exp_le_exp.mpr (by nlinarith : -α * m ≤ -α * u ^ 2)
      rw [asympLinearDensityEll_def, indicator_of_mem (hsub hℓ), asympLinearDensityU_def,
        indicator_of_mem hm]
      exact (show c₀ / r = asympNormC α k ω s * 1 * √(α / π) * exp (-α * m) * (c / r) by
        dsimp [c₀]; ring).trans_le (by gcongr)
    have hr : 0 < r := sqrt_pos.mpr hd0
    have hMle : M ≤ c₀ / (2 * r) := (le_div_iff₀ (by positivity)).mpr <| by
      nlinarith [(lt_div_iff₀ (by positivity)).mp ((sqrt_lt' (by positivity)).mpr hds)]
    have hdiff : c₀ / (2 * r) ≤ asympLinearDensityEll α β ω ℓ s - transitDensityA α β ω ℓ s := by
      linarith [hf, (abs_le.mp (hM ℓ (hsub hℓ))).2, show c₀ / r = 2 * (c₀ / (2 * r)) by ring]
    have h2 : (2 * r) ^ 2 = 4 * d ℓ := by dsimp [r]; rw [mul_pow, sq_sqrt hd0.le]; ring
    rw [Real.norm_of_nonneg (by positivity), show (c₀ / 2) ^ 2 * (d ℓ)⁻¹ = (c₀ / (2 * r)) ^ 2 by
      rw [div_pow, div_pow, h2]; ring]
    exact (sq_le_sq' (by linarith [show 0 ≤ c₀ / (2 * r) by positivity]) hdiff).trans_eq (by ring)
  exact hnot ((hdom.const_mul (((c₀ / 2) ^ 2)⁻¹)).congr (ae_of_all _ fun _ ↦
    inv_mul_cancel_left₀ (pow_ne_zero 2 (div_ne_zero hc₀.ne' two_ne_zero)) _))
theorem not_integrableOn_sq_transitDensityA_sub_asympLinearDensityEll {α β ω s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) :
    ¬ IntegrableOn (fun ℓ ↦ (transitDensityA α β ω ℓ s -
      asympLinearDensityEll α β ω ℓ s) ^ 2) (Ioo 0 s) := by
  set k := rateRatio α β; have hk : 0 < k := by dsimp [k]; rw [rateRatio_def]; exact div_pos hβ hα
  set b := asympBCoeff k ω s; set ℓ₀ := k / (1 + k) * s; have hk1 : 0 < 1 + k := by linarith
  have hℓ₀ : ℓ₀ ∈ Ioo 0 s :=
    ⟨by positivity, mul_lt_of_lt_one_left hs ((div_lt_one hk1).mpr (by linarith))⟩
  have hℓ₀eq : (1 + k) * ℓ₀ = k * s := by dsimp [ℓ₀]; field_simp [hk1.ne']
  rcases le_or_gt 0 b with hb | hb
  · refine asymp_sq_not_int_of hα hβ hs (c := √(k * ℓ₀) / (2 * √s)) (by positivity)
      (fun ℓ ↦ s - ℓ) (by fun_prop) fun ε hε ↦ ?_
    set a := max ℓ₀ (s - ε); have ha_lt : a < s := max_lt hℓ₀.2 (sub_lt_self s hε)
    have hsub : Ioo a s ⊆ Ioo 0 s := Ioo_subset_Ioo (hℓ₀.1.le.trans (le_max_left _ _)) le_rfl
    refine ⟨a, s, hsub, fun ℓ hℓ ↦ ?_, fun hneg ↦ ?_⟩
    · have hm := hsub hℓ; have hℓ_ge := (le_max_left ℓ₀ (s - ε)).trans hℓ.1.le
      refine ⟨sub_pos.mpr hℓ.2, by linarith [le_max_right ℓ₀ (s - ε), hℓ.1], mul_nonneg hb
        ((uFromEll_def k ℓ s).symm ▸ sub_nonneg.mpr (sqrt_le_sqrt (by nlinarith))), ?_⟩
      rw [div_div, sqrt_mul hm.1.le]
      exact div_le_div₀ (by positivity)
        (by linarith [sqrt_nonneg (s - ℓ), sqrt_le_sqrt (by gcongr : k * ℓ₀ ≤ k * ℓ)])
        (mul_pos two_pos (mul_pos (sqrt_pos.mpr hm.1) (sqrt_pos.mpr (sub_pos.mpr hm.2))))
        (by nlinarith [sqrt_le_sqrt hm.2.le, sqrt_nonneg (s - ℓ)])
    · have hneg' : IntervalIntegrable (fun ℓ ↦ (ℓ - s)⁻¹) volume a s :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le ha_lt.le).mpr <|
          hneg.neg.congr_fun (fun ℓ _ ↦ by dsimp; rw [← inv_neg, neg_sub]) measurableSet_Ioo
      rw [intervalIntegrable_sub_inv_iff] at hneg'
      rcases hneg' with h | h <;> [exact ha_lt.ne h; exact h right_mem_uIcc]
  · refine asymp_sq_not_int_of hα hβ hs (c := √(s - ℓ₀) / (2 * √s))
      (by have := hℓ₀.2; positivity) (fun ℓ ↦ ℓ) measurable_id fun ε hε ↦ ?_
    set d := min ℓ₀ ε; have hd_pos : 0 < d := lt_min hℓ₀.1 hε
    have hsub : Ioo 0 d ⊆ Ioo 0 s := Ioo_subset_Ioo le_rfl ((min_le_left _ _).trans hℓ₀.2.le)
    refine ⟨0, d, hsub, fun ℓ hℓ ↦ ?_, fun h0 ↦ ?_⟩
    · have hm := hsub hℓ; have hℓ_le := hℓ.2.le.trans (min_le_left ℓ₀ ε)
      refine ⟨hℓ.1, hℓ.2.trans_le (min_le_right ℓ₀ ε), mul_nonneg_of_nonpos_of_nonpos hb.le
        ((uFromEll_def k ℓ s).symm ▸ sub_nonpos.mpr (sqrt_le_sqrt (by nlinarith))), ?_⟩
      rw [div_div, sqrt_mul hℓ.1.le]
      exact div_le_div₀ (by positivity)
        (by linarith [sqrt_le_sqrt (by linarith : s - ℓ₀ ≤ s - ℓ), sqrt_nonneg (k * ℓ)])
        (mul_pos two_pos (mul_pos (sqrt_pos.mpr hℓ.1) (sqrt_pos.mpr (sub_pos.mpr hm.2))))
        (by nlinarith [sqrt_le_sqrt (by linarith [hℓ.1] : s - ℓ ≤ s), sqrt_nonneg ℓ])
    · have h0' := (intervalIntegrable_iff_integrableOn_Ioo_of_le hd_pos.le).mpr h0
      rw [intervalIntegrable_inv_iff] at h0'
      rcases h0' with h | h <;> [exact hd_pos.ne h; exact h left_mem_uIcc]
theorem not_memLp_two_transitDensityA_sub_asympLinearDensityEll {α β ω s : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hs : 0 < s) : ¬ MemLp
      (fun ℓ ↦ transitDensityA α β ω ℓ s - asympLinearDensityEll α β ω ℓ s) 2
      (volume.restrict (Ioo 0 s)) := fun hmem ↦
  not_integrableOn_sq_transitDensityA_sub_asympLinearDensityEll hα hβ hs
    ((memLp_two_iff_integrable_sq hmem.aestronglyMeasurable).mp hmem)

/-! ### Atomic-mix limit and weak convergence -/

theorem tendsto_asympNormConst {uMinus uPlus b : ℝ} (hm : uMinus < 0) (hp : 0 < uPlus) :
    Tendsto (fun α ↦ asympNormConst α uMinus uPlus b) atTop (𝓝 1) := by
  have hsq : Tendsto sqrt atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦ (sqrt_eq_rpow x).symm
  have hexp {c : ℝ} (hc : c ≠ 0) : Tendsto (fun α ↦ exp (-α * c ^ 2)) atTop (𝓝 0) :=
    (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg
      (neg_lt_zero.mpr (sq_pos_of_ne_zero hc)))).congr fun α ↦ congrArg exp (by dsimp; ring)
  have hden : Tendsto (fun α ↦ erf (√α * uPlus) - erf (√α * uMinus) - b / √(π * α) *
      (exp (-α * uPlus ^ 2) - exp (-α * uMinus ^ 2))) atTop (𝓝 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using ((tendsto_erf_atTop.comp
      (hsq.atTop_mul_const hp)).sub (tendsto_erf_atBot.comp
      (hsq.atTop_mul_const_of_neg hm))).sub (((tendsto_const_nhds (x := b)).div_atTop
        (hsq.comp (tendsto_id.const_mul_atTop pi_pos))).mul ((hexp hp.ne').sub (hexp hm.ne)))
  have hdiv := (tendsto_const_nhds (x := (2 : ℝ))).div hden two_ne_zero
  rw [div_self two_ne_zero] at hdiv; exact hdiv.congr fun α ↦ (asympNormConst_def α _ _ _).symm
theorem tendsto_asympNormCA {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Tendsto (fun α ↦ asympNormCA α k s) atTop (𝓝 1) := by
  simpa [asympNormCA_def] using
    tendsto_asympNormConst (neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hk hs))) (sqrt_pos.mpr hs)
theorem tendsto_asympNormCB {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Tendsto (fun α ↦ asympNormCB α k s) atTop (𝓝 1) := by
  simpa [asympNormCB_def] using
    tendsto_asympNormConst (neg_lt_zero.mpr (sqrt_pos.mpr (mul_pos hk hs))) (sqrt_pos.mpr hs)
theorem tendsto_asympNormC {k ω s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Tendsto (fun α ↦ asympNormC α k ω s) atTop (𝓝 1) := by
  simpa [asympNormC_def] using
    tendsto_asympNormConst (asympUMinus_lt_zero hk hs) (zero_lt_asympUPlus hs)
private theorem tendsto_dirac_of_tail {P : ℝ → ProbabilityMeasure ℝ} {x₀ : ℝ}
    (htail : ∀ δ > 0, Tendsto (fun α ↦ (P α : Measure ℝ) (Ioo (x₀ - δ) (x₀ + δ))ᶜ)
      atTop (𝓝 0)) : Tendsto P atTop (𝓝 (diracProba x₀)) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]; intro φ
  rw [show ∫ x, φ x ∂(diracProba x₀ : Measure ℝ) = φ x₀ by simp [diracProba],
    Metric.tendsto_atTop]
  intro ε hε; obtain ⟨δ, hδ, hφ⟩ := Metric.continuousAt_iff.mp
    (φ.continuous.continuousAt (x := x₀)) (ε / 2) (half_pos hε)
  let M := 2 * ‖φ‖ + 1; have hM : 0 < M := by positivity
  obtain ⟨A, hA⟩ := Metric.tendsto_atTop.mp ((ENNReal.continuousAt_toReal
    ENNReal.zero_ne_top).tendsto.comp (htail δ hδ)) (ε / (2 * M)) (by positivity)
  refine ⟨A, fun α hα ↦ ?_⟩; let μ : Measure ℝ := P α; let U := Ioo (x₀ - δ) (x₀ + δ)
  have heq : ∫ x, φ x ∂μ - φ x₀ = (∫ x in U, (φ x - φ x₀) ∂μ) + ∫ x in Uᶜ, (φ x - φ x₀) ∂μ :=
    Eq.trans (by simp only [Pi.sub_apply]; rw [integral_sub (φ.integrable μ)
      (integrable_const (φ x₀)), MeasureTheory.integral_const]; simp [Measure.real, measure_univ])
      (integral_add_compl measurableSet_Ioo ((φ.integrable μ).sub (integrable_const _))).symm
  rw [Real.dist_eq, heq, ← Real.norm_eq_abs]
  refine ((norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ?_ ?_)).trans_eq (add_halves ε)
  · exact (norm_setIntegral_le_of_norm_le_const (C := ε / 2) (measure_lt_top _ _) fun x hx ↦
      (hφ (by simpa [U, Real.dist_eq, abs_lt, sub_lt_iff_lt_add'] using hx)).le).trans
      ((mul_le_mul_of_nonneg_left measureReal_le_one (half_pos hε).le).trans_eq (mul_one _))
  · exact ((norm_setIntegral_le_of_norm_le_const (C := M) (measure_lt_top _ _) fun x _ ↦
      (norm_sub_le _ _).trans (by
        linarith [φ.norm_coe_le_norm x, φ.norm_coe_le_norm x₀])).trans_lt
      (mul_lt_mul_of_pos_left (by simpa [U, μ, Measure.real] using hA α hα) hM)).trans_eq
      (by field_simp [hM.ne'])
/-- Probability measure associated with `f^*_A(u, s)` in `u`-coordinates. -/
@[expose] def asympProbaU (α k ω s : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < α ∧ 0 < k ∧ 0 < s then
    ⟨volume.withDensity (fun u ↦ ENNReal.ofReal (asympLinearDensityU α k ω u s)), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal (integrable_asympLinearDensityU α k ω s)
          (ae_of_all _ (asympLinearDensityU_nonneg h.1 h.2.1 h.2.2)),
        integral_asympLinearDensityU h.1 h.2.1 h.2.2, ENNReal.ofReal_one]⟩⟩
  else diracProba 0
theorem toMeasure_asympProbaU {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s) :
    (asympProbaU α k ω s : Measure ℝ) =
      volume.withDensity (fun u ↦ ENNReal.ofReal (asympLinearDensityU α k ω u s)) := by
  simp [asympProbaU, hα, hk, hs]
/-- Probability measure associated with `f^*_A(ℓ, s)` in transit-length coordinates. -/
@[expose] def asympProbaEll (α k ω s : ℝ) : ProbabilityMeasure ℝ :=
  if h : 0 < α ∧ 0 < k ∧ 0 < s then
    ⟨volume.withDensity (fun ℓ ↦ ENNReal.ofReal (asympLinearDensityEll α (k * α) ω ℓ s)), ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          (integrable_asympLinearDensityEll h.1 (mul_pos h.2.1 h.1) h.2.2)
          (ae_of_all _ (asympLinearDensityEll_nonneg h.1 (mul_pos h.2.1 h.1) h.2.2)),
        integral_asympLinearDensityEll h.1 (mul_pos h.2.1 h.1) h.2.2, ENNReal.ofReal_one]⟩⟩
  else diracProba (k / (1 + k) * s)
theorem toMeasure_asympProbaEll {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s) :
    (asympProbaEll α k ω s : Measure ℝ) =
      volume.withDensity (fun ℓ ↦ ENNReal.ofReal (asympLinearDensityEll α (k * α) ω ℓ s)) := by
  simp [asympProbaEll, hα, hk, hs]
theorem asympProbaEll_eq_map_asympProbaU {α k ω s : ℝ} (hα : 0 < α) (hk : 0 < k) (hs : 0 < s) :
    asympProbaEll α k ω s = (asympProbaU α k ω s).map (fun u ↦ ellFromU k u s) := by
  apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq; intro A hA
  have hβ := mul_pos hk hα; have hm := (continuous_ellFromU k s).measurable
  have hr : rateRatio α (k * α) = k := by rw [rateRatio_def]; field_simp [hα.ne']
  rw [ProbabilityMeasure.toMeasure_map, toMeasure_asympProbaEll hα hk hs,
    toMeasure_asympProbaU hα hk hs, Measure.map_apply hm hA, withDensity_apply _ hA,
    withDensity_apply _ (hm hA), ← ofReal_integral_eq_lintegral_ofReal
      (integrable_asympLinearDensityEll hα hβ hs).integrableOn
      (ae_of_all _ (asympLinearDensityEll_nonneg hα hβ hs)),
    ← ofReal_integral_eq_lintegral_ofReal
      (integrable_asympLinearDensityU α k ω s).integrableOn
      (ae_of_all _ (asympLinearDensityU_nonneg hα hk hs))]
  congr 1; let g := fun u ↦ A.indicator 1 (ellFromU k u s) * asympLinearDensityU α k ω u s
  rw [show ∫ ℓ in A, asympLinearDensityEll α (k * α) ω ℓ s = ∫ ℓ in (0 : ℝ)..s,
      (g ∘ fun t ↦ uFromEll k t s) ℓ * ((√(s - ℓ) + √(k * ℓ)) / (2 * √(ℓ * (s - ℓ)))) by
      rw [← MeasureTheory.integral_indicator hA, integral_of_le hs.le,
        integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_indicator measurableSet_Ioo]
      congr 1 with ℓ; by_cases hℓ : ℓ ∈ Ioo 0 s
      · by_cases hℓA : ℓ ∈ A <;> simp [g, hℓ, hℓA, asympLinearDensityEll_def, hr,
          ellFromU_uFromEll hk.le (Ioo_subset_Icc_self hℓ)]
      · simp [hℓ, asympLinearDensityEll_def],
    integral_comp_uFromEll hk hs, ← MeasureTheory.integral_indicator measurableSet_Icc,
    ← MeasureTheory.integral_indicator (hm hA)]
  congr 1 with u; by_cases hu : u ∈ Icc (-√(k * s)) (√s)
  · by_cases hAu : ellFromU k u s ∈ A <;> simp [g, hu, hAu]
  · have hu2 : u ∉ Icc (asympUMinus k ω s) (asympUPlus k ω s) := fun h ↦
      hu (Icc_subset_Icc (neg_sqrt_le_asympUMinus k ω s) (asympUPlus_le_sqrt k ω s) h)
    by_cases hAu : u ∈ (fun u ↦ ellFromU k u s) ⁻¹' A <;>
      simp [hu, hu2, hAu, asympLinearDensityU_def]
private theorem tendsto_pow_exp {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Tendsto (fun α ↦ α ^ n * exp (-α * c)) atTop (𝓝 0) := by
  have h := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.atTop_mul_const hc)).div_const (c ^ n)
  rw [zero_div] at h; exact h.congr fun α ↦ by
    dsimp; rw [show -(α * c) = -α * c by ring]; field_simp [(pow_pos hc n).ne']; ring
private theorem tendsto_ofReal_zero {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun α ↦ ofReal (f α)) atTop (𝓝 0) := by
  simpa [ofReal_zero, Function.comp_def] using
    ENNReal.continuous_ofReal.continuousAt.tendsto.comp hf
theorem tendsto_asympProbaU {k ω s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Tendsto (fun α ↦ asympProbaU α k ω s) atTop (𝓝 (diracProba 0)) := by
  refine tendsto_dirac_of_tail fun δ hδ ↦ ?_
  let uM := asympUMinus k ω s; let uP := asympUPlus k ω s; let b := asympBCoeff k ω s
  let B := (1 + |b| * max |uM| |uP|) * (uP - uM)
  have hlim : Tendsto (fun α ↦ ofReal (asympNormC α k ω s * (B / √π) *
      (α * exp (-α * δ ^ 2)))) atTop (𝓝 0) := tendsto_ofReal_zero <| by
    simpa [pow_one, mul_zero] using (((tendsto_asympNormC hk hs (ω := ω)).mul_const
      (B / √π)).mul (tendsto_pow_exp (sq_pos_of_pos hδ) 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with α hα1
  have hα := one_pos.trans_le hα1; have hC0 := (asympNormC_pos hα hk hs (ω := ω)).le
  rw [toMeasure_asympProbaU hα hk hs, withDensity_apply _ measurableSet_Ioo.compl]
  let K := asympNormC α k ω s * (1 + |b| * max |uM| |uP|) * (α / √π) * exp (-α * δ ^ 2)
  have hsqα : √(α / π) ≤ α / √π := by
    rw [sqrt_div hα.le]; gcongr; exact sqrt_le_iff.mpr ⟨hα.le, by nlinarith⟩
  have hbd : ∀ u ∈ (Ioo (0 - δ) (0 + δ))ᶜ, ofReal (asympLinearDensityU α k ω u s) ≤
      (Icc uM uP).indicator (fun _ ↦ ofReal K) u := fun u hu ↦ by
    by_cases hm : u ∈ Icc uM uP
    · rw [indicator_of_mem hm, asympLinearDensityU_def, indicator_of_mem hm]
      have hua : |u| ≤ max |uM| |uP| := abs_le.mpr
        ⟨by linarith [neg_abs_le uM, hm.1, le_max_left |uM| |uP|],
         by linarith [le_abs_self uP, hm.2, le_max_right |uM| |uP|]⟩
      have h1 : 1 + b * u ≤ 1 + |b| * max |uM| |uP| := by
        linarith [le_abs_self (b * u), abs_mul b u ▸ mul_le_mul_of_nonneg_left hua (abs_nonneg b)]
      have hsq : δ ^ 2 ≤ u ^ 2 := (sq_le_sq (a := δ) (b := u)).mpr <| by
        rw [abs_of_pos hδ]; exact not_lt.mp fun h ↦ hu (by simpa [mem_Ioo, abs_lt] using h)
      have h2 := exp_le_exp.mpr (by nlinarith : -α * u ^ 2 ≤ -α * δ ^ 2)
      have h1nn := one_add_asympBCoeff_mul_nonneg hm
      exact ofReal_le_ofReal (by dsimp [K]; gcongr)
    · rw [indicator_of_notMem hm, asympLinearDensityU_def, indicator_of_notMem hm, ofReal_zero]
  refine (setLIntegral_mono' measurableSet_Ioo.compl hbd).trans
    ((setLIntegral_le_lintegral _ _).trans_eq (by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
        ← ofReal_mul (by dsimp [K]; positivity)]; congr 1; dsimp [K, B]; ring))
theorem tendsto_asympProbaEll {k ω s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    Tendsto (fun α ↦ asympProbaEll α k ω s) atTop (𝓝 (diracProba (k / (1 + k) * s))) := by
  have hmap := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
    (fun α ↦ asympProbaU α k ω s) (diracProba 0) (tendsto_asympProbaU hk hs)
    (continuous_ellFromU k s)
  have hdir : (diracProba 0).map (fun u ↦ ellFromU k u s) = diracProba (k / (1 + k) * s) := by
    apply ProbabilityMeasure.eq_of_forall_toMeasure_apply_eq; intro A _
    rw [ProbabilityMeasure.toMeasure_map, diracProba, ProbabilityMeasure.coe_mk,
      Measure.map_dirac' (continuous_ellFromU k s).measurable, ellFromU_zero hk.le hs.le]; rfl
  rw [hdir] at hmap; exact hmap.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun α hα ↦
    (asympProbaEll_eq_map_asympProbaU hα hk hs).symm)
private theorem u_abs_ge {k ℓ s : ℝ} (hk : 0 < k) (hs : 0 < s) (hℓ : ℓ ∈ Icc 0 s) :
    |ℓ - k / (1 + k) * s| / (2 * √s) ≤ |uFromEll k ℓ s| := by
  have hk1 : 0 < 1 + k := add_pos zero_lt_one hk; have hsℓ := sub_nonneg.mpr hℓ.2
  have hmul : uFromEll k ℓ s * (√ℓ + √(k * (s - ℓ))) = (1 + k) * (ℓ - k / (1 + k) * s) := by
    rw [uFromEll_def, mul_comm (√ℓ - _), ← sq_sub_sq, sq_sqrt hℓ.1,
      sq_sqrt (mul_nonneg hk.le hsℓ)]; field_simp [hk1.ne']; ring
  have hsum : √ℓ + √(k * (s - ℓ)) ≤ 2 * (1 + k) * √s := by
    have h2 : √(k * (s - ℓ)) ≤ √k * √s := by rw [sqrt_mul hk.le]; gcongr; linarith [hℓ.1]
    nlinarith [sqrt_le_sqrt hℓ.2, sqrt_nonneg s, sq_sqrt hk.le, sq_nonneg (√k - 1)]
  have heq := congrArg abs hmul; rw [abs_mul, abs_mul, abs_of_pos hk1,
    abs_of_nonneg (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))] at heq
  rw [div_le_iff₀ (by positivity)]
  exact le_of_mul_le_mul_left
    (by nlinarith [heq ▸ mul_le_mul_of_nonneg_left hsum (abs_nonneg (uFromEll k ℓ s))]) hk1
theorem tendsto_transitMeasureA_compl_Ioo {k ω s δ : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1)
    (hs : 0 < s) (hδ : 0 < δ) : Tendsto (fun α ↦ transitMeasureA α (k * α) ω s
      (Ioo (k / (1 + k) * s - δ) (k / (1 + k) * s + δ))ᶜ) atTop (𝓝 0) := by
  let ℓ₀ := k / (1 + k) * s; let T : Set ℝ := (Ioo (ℓ₀ - δ) (ℓ₀ + δ))ᶜ
  let u₀ := δ / (2 * √s); have hu₀ : 0 < u₀ := by positivity
  obtain ⟨M, _, hbd⟩ := density_exp_bd hk hs; let B := M * s
  have hlim : Tendsto (fun α ↦ ofReal (exp (-α * s)) + ofReal (exp (-α * (k * s))) +
      ofReal (B * (α + α ^ 2) * exp (-α * u₀ ^ 2))) atTop (𝓝 0) := by
    simpa only [add_zero] using ((tendsto_ofReal_zero (by simpa using tendsto_pow_exp hs 0)).add
      (tendsto_ofReal_zero (by simpa using tendsto_pow_exp (mul_pos hk hs) 0))).add
        (tendsto_ofReal_zero (by simpa [pow_one, add_mul, mul_assoc] using
          (((tendsto_pow_exp (sq_pos_of_pos hu₀) 1).add
            (tendsto_pow_exp (sq_pos_of_pos hu₀) 2)).const_mul B)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
  have hexp_u : ∀ ℓ ∈ T ∩ Ioo 0 s, exp (-α * uFromEll k ℓ s ^ 2) ≤ exp (-α * u₀ ^ 2) :=
    fun ℓ ⟨hT, hℓ⟩ ↦ exp_le_exp.mpr <| mul_le_mul_of_nonpos_left ((sq_le_sq (a := u₀)).mpr <| by
      rw [abs_of_pos hu₀]; exact (div_le_div_of_nonneg_right (not_lt.mp fun h ↦ hT <| by
        rw [mem_Ioo]; constructor <;> linarith [abs_lt.mp h]) (by positivity)).trans
        (u_abs_ge hk hs (Ioo_subset_Icc_self hℓ))) (by linarith)
  set E := ofReal (B * (α + α ^ 2) * exp (-α * u₀ ^ 2))
  have hcomp {r p : ℝ} {f : ℝ → ℝ} (hfb : ∀ ℓ ∈ Ioo 0 s, f ℓ ≤ M * (α + α ^ 2) *
      exp (-α * uFromEll k ℓ s ^ 2)) (hfz : ∀ ℓ ∉ Ioo 0 s, f ℓ = 0) :
      (ofReal r • Measure.dirac p + volume.withDensity (fun ℓ ↦ ofReal (f ℓ))) T ≤
        ofReal r + E := by
    rw [add_apply, smul_apply, smul_eq_mul, withDensity_apply _ measurableSet_Ioo.compl]
    refine add_le_add (mul_le_of_le_one_right bot_le prob_le_one) ((setLIntegral_mono'
      measurableSet_Ioo.compl (g := (Ioo 0 s).indicator (fun _ ↦ ofReal (M * (α + α ^ 2) *
        exp (-α * u₀ ^ 2)))) fun ℓ hT ↦ ?_).trans ((setLIntegral_le_lintegral _ _).trans_eq ?_))
    · by_cases hℓ : ℓ ∈ Ioo 0 s
      · rw [indicator_of_mem hℓ]; exact ofReal_le_ofReal
          ((hfb ℓ hℓ).trans (mul_le_mul_of_nonneg_left (hexp_u ℓ ⟨hT, hℓ⟩) (by positivity)))
      · rw [hfz ℓ hℓ, ofReal_zero]; exact bot_le
    · rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← ofReal_mul (by positivity)]; congr 1; dsimp [B, E]; ring
  rw [transitMeasureA_def, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  have hws : ofReal ω + ofReal (1 - ω) = 1 := by
    rw [← ofReal_add hω.1 (sub_nonneg.mpr hω.2), add_sub_cancel, ofReal_one]
  calc ofReal ω * transitMeasureAA α (k * α) s T + ofReal (1 - ω) * transitMeasureAB α (k * α) s T
      ≤ ofReal ω * (ofReal (exp (-α * s)) + E) +
        ofReal (1 - ω) * (ofReal (exp (-α * (k * s))) + E) := by
          gcongr
          · rw [transitMeasureAA_def]
            exact hcomp (fun _ hℓ ↦ (hbd hα hℓ).1) fun _ ↦ transitDensityAA_of_notMem
          · rw [transitMeasureAB_def, show -(k * α) * s = -α * (k * s) by ring]
            exact hcomp (fun _ hℓ ↦ (hbd hα hℓ).2) fun _ ↦ transitDensityAB_of_notMem
    _ ≤ ofReal (exp (-α * s)) + ofReal (exp (-α * (k * s))) + E := by
        rw [mul_add, mul_add, add_add_add_comm, ← add_mul, hws, one_mul]; gcongr <;>
          exact mul_le_of_le_one_left bot_le (ofReal_le_one.mpr (by linarith [hω.1, hω.2]))
private lemma tendsto_transitProbaA_of_isProbabilityMeasure {k ω s : ℝ} (hk : 0 < k)
    (hω : ω ∈ Icc 0 1) (hs : 0 < s) (P : ℝ → ProbabilityMeasure ℝ)
    (hP : ∀ᶠ α in atTop, (P α : Measure ℝ) = transitMeasureA α (k * α) ω s) :
    Tendsto P atTop (𝓝 (diracProba (k / (1 + k) * s))) :=
  tendsto_dirac_of_tail fun δ hδ ↦
    (tendsto_transitMeasureA_compl_Ioo hk hω hs hδ).congr' (hP.mono fun _ h ↦ by rw [← h])
/-- Unconditional weak convergence of `transitProbaA` to `diracProba (k / (1 + k) * s)` in the
`ProbabilityMeasure ℝ` topology as `α → ∞` with `β = k * α`. -/
theorem tendsto_transitProbaA {k ω s : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1) (hs : 0 < s) :
    Tendsto (fun α : ℝ ↦ if h : 0 < α then
        transitProbaA α (k * α) ω s h (mul_pos hk h) hs hω.1 hω.2
      else diracProba (k / (1 + k) * s)) atTop (𝓝 (diracProba (k / (1 + k) * s))) :=
  tendsto_transitProbaA_of_isProbabilityMeasure hk hω hs _ ((eventually_gt_atTop (0 : ℝ)).mono
    fun _ hα ↦ by rw [dite_eq_left hα, coe_transitProbaA])
/-- Unconditional weak convergence of `(transitMeasureA α (k * α) ω s).toProbabilityMeasure` to
`diracProba (k / (1 + k) * s)` as `α → ∞` with `β = k * α`. -/
theorem tendsto_toProbabilityMeasure_transitMeasureA {k ω s : ℝ} (hk : 0 < k) (hω : ω ∈ Icc 0 1)
    (hs : 0 < s) :
    Tendsto (fun α : ℝ ↦ if h : 1 ≤ α then
        have := isProbabilityMeasure_transitMeasureA (zero_le_one.trans h)
          (mul_nonneg hk.le (zero_le_one.trans h)) hω.1 hω.2 hs.le
        (transitMeasureA α (k * α) ω s).toProbabilityMeasure
      else diracProba (k / (1 + k) * s)) atTop (𝓝 (diracProba (k / (1 + k) * s))) :=
  tendsto_transitProbaA_of_isProbabilityMeasure hk hω hs _ ((eventually_ge_atTop (1 : ℝ)).mono
    fun _ hα ↦ by rw [dite_eq_left hα]; rfl)

/-! ### Negativity thresholds for linearized densities and Eq. (29) exponent witness -/

/-- Threshold for `1 + b_A * u < 0` in `f^*_{A|A}`: occurs iff `u < -2 √(k s / (k + 1))`. -/
theorem one_add_asympBCoeff_one_mul_lt_zero_iff {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) :
    1 + asympBCoeff k 1 s * u < 0 ↔ u < -2 * √(k * s / (k + 1)) := by
  rw [asympBCoeff_def, mul_one, show (2 - 1 : ℝ) / 2 = 1 / 2 by norm_num]
  have hr : 0 < 1 / 2 * √((1 + k) / (k * s)) := by positivity
  have hid : -(1 / 2 * √((1 + k) / (k * s)))⁻¹ = -2 * √(k * s / (k + 1)) := by
    rw [mul_inv, one_div, inv_inv, ← sqrt_inv, inv_div, add_comm 1 k]; ring
  rw [← add_lt_add_iff_right (-1 : ℝ),
    add_neg_cancel_comm, zero_add, mul_comm, ← lt_div_iff₀ hr, div_eq_mul_inv, neg_one_mul, hid]

/-- The negativity cutoff `-2 √(k s / (k + 1))` enters `[-√(k s), √s]` iff `k > 3`. -/
theorem neg_sqrt_lt_neg_two_sqrt_iff {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    -√(k * s) < -2 * √(k * s / (k + 1)) ↔ 3 < k := by
  have hk1 : 0 < k + 1 := by linarith
  have hpos : 0 < k * s := mul_pos hk hs
  rw [show -2 * √(k * s / (k + 1)) = -(2 * √(k * s / (k + 1))) by ring, neg_lt_neg_iff,
    ← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt (div_nonneg hpos.le hk1.le),
    sq_sqrt hpos.le, show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', div_lt_iff₀ hk1]
  constructor <;> intro h <;> nlinarith

/-- Threshold for `1 + b_B * u < 0` in `f^*_{A|B}`: occurs iff `u > 2 √(k s / (k + 1))`. -/
theorem one_add_asympBCoeff_zero_mul_lt_zero_iff {k s u : ℝ} (hk : 0 < k) (hs : 0 < s) :
    1 + asympBCoeff k 0 s * u < 0 ↔ 2 * √(k * s / (k + 1)) < u := by
  rw [asympBCoeff_def, mul_zero, zero_sub]
  have hr : 0 < √((1 + k) / (k * s)) / 2 := by positivity
  have hid : (√((1 + k) / (k * s)) / 2)⁻¹ = 2 * √(k * s / (k + 1)) := by
    rw [inv_div, div_eq_mul_inv, ← sqrt_inv, inv_div, add_comm 1 k]
  rw [show (-1 : ℝ) / 2 * √((1 + k) / (k * s)) * u = -(√((1 + k) / (k * s)) / 2 * u) by ring,
    add_neg_lt_iff_lt_add, zero_add, mul_comm, ← div_lt_iff₀ hr, one_div, hid]

/-- The negativity cutoff `2 √(k s / (k + 1))` enters `[-√(k s), √s]` iff `k < 1 / 3`. -/
theorem two_sqrt_lt_sqrt_iff {k s : ℝ} (hk : 0 < k) (hs : 0 < s) :
    2 * √(k * s / (k + 1)) < √s ↔ k < 1 / 3 := by
  have hk1 : 0 < k + 1 := by linarith
  rw [← sq_lt_sq₀ (by positivity) (by positivity), mul_pow, sq_sqrt (by positivity), sq_sqrt hs.le,
    show (2 : ℝ) ^ 2 = 4 by norm_num, mul_div_assoc', div_lt_iff₀ hk1]
  constructor <;> intro h <;> nlinarith

/-- Erratum witness for Eq. (29): omitting `+` before `2 α √(k ℓ (s - ℓ))` produces the wrong
exponential factor `exp (-α ℓ - k α (s - ℓ) * 2 α √(k ℓ (s - ℓ))) ≠ exp (-α u(ℓ)^2)`. -/
theorem literalAsympSqrtExp_erratum_witness :
    Real.exp (-1 * 1 - 1 * 1 * (2 - 1) * (2 * 1 * √(1 * 1 * (2 - 1)))) ≠
      Real.exp (-1 * (uFromEll 1 1 2) ^ 2) := by
  have h1 : (-1 * 1 - 1 * 1 * (2 - 1) * (2 * 1 * √(1 * 1 * (2 - 1))) : ℝ) = -3 := by norm_num
  have h2 : (-1 * (uFromEll 1 1 2) ^ 2 : ℝ) = 0 := by rw [uFromEll_def]; norm_num
  rw [h1, h2, ne_eq, Real.exp_eq_exp]
  norm_num

end Papers.arxiv_2412_19359
end

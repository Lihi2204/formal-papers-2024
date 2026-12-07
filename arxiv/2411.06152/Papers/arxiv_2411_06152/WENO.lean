module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Deng, Zhen-hua Jiang, Omar K. Matar,
   Chao Yan, "On the convection boundedness of numerical schemes across discontinuities",
   arXiv:2411.06152, https://arxiv.org/abs/2411.06152v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06152.WENODefs

/-!
# Convection Boundedness Evaluation of Fifth-Order WENO Schemes

Formalization of the fifth-order WENO evaluation (`WENOJS5` and `WENOZ5`) in Section 3.2 of
Xi Deng, Zhen-hua Jiang, Omar K. Matar, and Chao Yan,
*"On the convection boundedness of numerical schemes across discontinuities"*
(`arXiv:2411.06152v1`), building on `Papers.arxiv_2411_06152.WENODefs`:

1. **Scale-independence across isolated discontinuities**:
   exact smoothness indicator identities on `isolatedDiscontinuityProfile`, canonical normalised
   variable diagram curves `wenoJS5NVD` and `wenoZ5NVD` with explicit rational closed forms
   (`wenoJS5NVD_eq`, `wenoZ5NVD_eq`), and proof of scale-independence
   (`wenoJS5_scale_independent`, `wenoZ5_scale_independent`).
2. **NVD boundedness and strict CFL comparison between WENOJS5 and WENOZ5**:
   strict upper boundedness `< 1` (`wenoJS5NVD_lt_one`, `wenoZ5NVD_lt_one`), CFL boundedness at
   `c = 2 / 5` (`wenoJS5NVD_cfl04`, `wenoZ5NVD_cfl04`) and `c = 49 / 100` for WENOJS5
   (`wenoJS5NVD_cfl049`), explicit CFL violations at `c = 1 / 2` and `c = 49 / 100`
   (`wenoJS5NVD_cfl05_violated`, `wenoZ5NVD_cfl05_violated`, `wenoZ5NVD_cfl049_violated`),
   discrete convection boundedness violations at `ε = 1 / 10 ^ 6`
   (`wenoJS5_cfl05_violates_convectionBoundedness`, `wenoZ5_cfl05_violates_convectionBoundedness`,
   `wenoZ5_cfl049_violates_convectionBoundedness`) and general regularized discrete CFL violations
   with cell-`i` undershoot (`0 < ε ≤ 1 / 10 ^ 3`), strict NVD ordering
   `wenoJS5NVD t < wenoZ5NVD t` on `(0, 1 / 2)` (`wenoJS5NVD_lt_wenoZ5NVD`), and the theorem that
   WENOZ5 requires a strictly stricter CFL number than WENOJS5
   (`wenoZ5_stricter_cfl_than_wenoJS5`).

## Main declarations

- `Papers.arxiv_2411_06152`:
  `weno5Smoothness_isolatedDiscontinuityProfile_zero`,
  `weno5Smoothness_isolatedDiscontinuityProfile_one`,
  `weno5Smoothness_isolatedDiscontinuityProfile_two`,
  `weno5Smoothness_isolatedDiscontinuityProfile_zero_scaled`,
  `weno5Smoothness_isolatedDiscontinuityProfile_one_scaled`,
  `weno5Smoothness_isolatedDiscontinuityProfile_two_scaled`, `wenoJS5NVD`, `wenoJS5NVD_def`,
  `wenoZ5NVD`, `wenoZ5NVD_def`, `wenoJS5NVD_eq`, `wenoZ5NVD_eq`, `wenoJS5_scale_independent`,
  `wenoZ5_scale_independent`, `wenoJS5NVD_lt_one`, `wenoZ5NVD_lt_one`, `wenoJS5NVD_cfl049`,
  `wenoJS5NVD_cfl04`, `wenoZ5NVD_cfl04`, `wenoJS5NVD_cfl05_violated`, `wenoZ5NVD_cfl05_violated`,
  `wenoZ5NVD_cfl049_violated`, `wenoJS5_cfl05_violates_convectionBoundedness`,
  `wenoZ5_cfl05_violates_convectionBoundedness`, `wenoZ5_cfl049_violates_convectionBoundedness`,
  `wenoJS5_violates_convectionBoundedness_of_pos_eps`,
  `wenoZ5_violates_convectionBoundedness_of_pos_eps`, `wenoJS5NVD_lt_wenoZ5NVD`,
  `wenoZ5_stricter_cfl_than_wenoJS5`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.06152v1`), Section 3.2:
- Scale-independence across isolated discontinuities: `wenoJS5NVD`, `wenoZ5NVD`, `wenoJS5NVD_eq`,
  `wenoZ5NVD_eq`, `wenoJS5_scale_independent`, `wenoZ5_scale_independent`.
- NVD boundedness and strict CFL comparison:
  `wenoJS5NVD_lt_one`, `wenoZ5NVD_lt_one`, `wenoJS5NVD_cfl04`, `wenoZ5NVD_cfl04`,
  `wenoJS5NVD_cfl05_violated`, `wenoZ5NVD_cfl05_violated`,
  `wenoZ5NVD_cfl049_violated`, `wenoJS5_cfl05_violates_convectionBoundedness`,
  `wenoZ5_cfl05_violates_convectionBoundedness`, `wenoZ5_cfl049_violates_convectionBoundedness`,
  `wenoJS5_violates_convectionBoundedness_of_pos_eps`,
  `wenoZ5_violates_convectionBoundedness_of_pos_eps`, `wenoJS5NVD_lt_wenoZ5NVD`,
  `wenoZ5_stricter_cfl_than_wenoJS5`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_06152

open NumericalAnalysis.FiniteVolume

/-! ### 3. Scale-Independence Across Isolated Discontinuities -/

section ScaleIndependence

private lemma fin3_eq (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases k with ⟨_ | _ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · omega

private lemma weno5StencilRecon_iso_zero (a m b : ℝ) (i : ℤ) :
    weno5StencilRecon (isolatedDiscontinuityProfile a m b i) i 0 =
      (11 / 6 : ℝ) * m - (5 / 6 : ℝ) * a := by
  rw [weno5StencilRecon_zero, isolatedDiscontinuityProfile_of_le a m b (by omega),
    isolatedDiscontinuityProfile_of_le a m b le_rfl, isolatedDiscontinuityProfile_self a m b i]
  ring

private lemma weno5StencilRecon_iso_one (a m b : ℝ) (i : ℤ) :
    weno5StencilRecon (isolatedDiscontinuityProfile a m b i) i 1 =
      -(1 / 6 : ℝ) * a + (5 / 6 : ℝ) * m + (1 / 3 : ℝ) * b := by
  rw [weno5StencilRecon_one, isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_self a m b i, isolatedDiscontinuityProfile_of_ge a m b le_rfl]

private lemma weno5StencilRecon_iso_two (a m b : ℝ) (i : ℤ) :
    weno5StencilRecon (isolatedDiscontinuityProfile a m b i) i 2 =
      (1 / 3 : ℝ) * m + (2 / 3 : ℝ) * b := by
  rw [weno5StencilRecon_two, isolatedDiscontinuityProfile_self a m b i,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b (by omega)]
  ring

/-- Exact left-stencil smoothness indicator $IS_0 = \frac{10}{3}(m - a)^2$ across an isolated
discontinuity profile `(a, m, b)` at cell `i`. -/
theorem weno5Smoothness_isolatedDiscontinuityProfile_zero (a m b : ℝ) (i : ℤ) :
    weno5Smoothness (isolatedDiscontinuityProfile a m b i) i 0 =
      (10 / 3 : ℝ) * (m - a) ^ 2 := by
  rw [weno5Smoothness_zero, isolatedDiscontinuityProfile_of_le a m b (by omega),
    isolatedDiscontinuityProfile_of_le a m b le_rfl, isolatedDiscontinuityProfile_self a m b i]
  ring

/-- Exact central-stencil smoothness indicator across an isolated discontinuity profile `(a, m, b)`
at cell `i`. -/
theorem weno5Smoothness_isolatedDiscontinuityProfile_one (a m b : ℝ) (i : ℤ) :
    weno5Smoothness (isolatedDiscontinuityProfile a m b i) i 1 =
      (13 / 12 : ℝ) * (a - 2 * m + b) ^ 2 + (1 / 4 : ℝ) * (a - b) ^ 2 := by
  rw [weno5Smoothness_one, isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_self a m b i, isolatedDiscontinuityProfile_of_ge a m b le_rfl]

/-- Exact right-stencil smoothness indicator $IS_2 = \frac{10}{3}(b - m)^2$ across an isolated
discontinuity profile `(a, m, b)` at cell `i`. -/
theorem weno5Smoothness_isolatedDiscontinuityProfile_two (a m b : ℝ) (i : ℤ) :
    weno5Smoothness (isolatedDiscontinuityProfile a m b i) i 2 =
      (10 / 3 : ℝ) * (b - m) ^ 2 := by
  rw [weno5Smoothness_two, isolatedDiscontinuityProfile_self a m b i,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b (by omega)]
  ring

/-- Scaled left-stencil smoothness indicator across an isolated discontinuity profile `(a, m, b)`
with `a ≠ b`: $IS_0 = \frac{10}{3}(b - a)^2 t^2$ where $t = (m - a)/(b - a)$. -/
theorem weno5Smoothness_isolatedDiscontinuityProfile_zero_scaled {a m b : ℝ} (hab : a ≠ b)
    (i : ℤ) :
    weno5Smoothness (isolatedDiscontinuityProfile a m b i) i 0 =
      (10 / 3 : ℝ) * (b - a) ^ 2 * ((m - a) / (b - a)) ^ 2 := by
  rw [weno5Smoothness_isolatedDiscontinuityProfile_zero]
  field_simp [sub_ne_zero.mpr hab.symm]

/-- Scaled central-stencil smoothness indicator across an isolated discontinuity profile `(a, m, b)`
with `a ≠ b`: $IS_1 = \frac{1}{3}(b - a)^2 (13 t^2 - 13 t + 4)$ where $t = (m - a)/(b - a)$. -/
theorem weno5Smoothness_isolatedDiscontinuityProfile_one_scaled {a m b : ℝ} (hab : a ≠ b)
    (i : ℤ) :
    weno5Smoothness (isolatedDiscontinuityProfile a m b i) i 1 =
      (1 / 3 : ℝ) * (b - a) ^ 2 *
        (13 * ((m - a) / (b - a)) ^ 2 - 13 * ((m - a) / (b - a)) + 4) := by
  rw [weno5Smoothness_isolatedDiscontinuityProfile_one]
  field_simp [sub_ne_zero.mpr hab.symm]
  ring

/-- Scaled right-stencil smoothness indicator across an isolated discontinuity profile `(a, m, b)`
with `a ≠ b`: $IS_2 = \frac{10}{3}(b - a)^2 (1 - t)^2$ where $t = (m - a)/(b - a)$. -/
theorem weno5Smoothness_isolatedDiscontinuityProfile_two_scaled {a m b : ℝ} (hab : a ≠ b)
    (i : ℤ) :
    weno5Smoothness (isolatedDiscontinuityProfile a m b i) i 2 =
      (10 / 3 : ℝ) * (b - a) ^ 2 * (1 - (m - a) / (b - a)) ^ 2 := by
  rw [weno5Smoothness_isolatedDiscontinuityProfile_two]
  field_simp [sub_ne_zero.mpr hab.symm]
  ring

private lemma weno5Smoothness_unit_zero (t : ℝ) :
    weno5Smoothness (isolatedDiscontinuityProfile 0 t 1 0) 0 0 = (10 / 3 : ℝ) * t ^ 2 := by
  rw [weno5Smoothness_isolatedDiscontinuityProfile_zero]
  ring

private lemma weno5Smoothness_unit_one (t : ℝ) :
    weno5Smoothness (isolatedDiscontinuityProfile 0 t 1 0) 0 1 =
      (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) := by
  rw [weno5Smoothness_isolatedDiscontinuityProfile_one]
  ring

private lemma weno5Smoothness_unit_two (t : ℝ) :
    weno5Smoothness (isolatedDiscontinuityProfile 0 t 1 0) 0 2 = (10 / 3 : ℝ) * (1 - t) ^ 2 :=
  weno5Smoothness_isolatedDiscontinuityProfile_two 0 t 1 0

private lemma weno5StencilRecon_unit_zero (t : ℝ) :
    weno5StencilRecon (isolatedDiscontinuityProfile 0 t 1 0) 0 0 = (11 / 6 : ℝ) * t := by
  rw [weno5StencilRecon_iso_zero]; ring

private lemma weno5StencilRecon_unit_one (t : ℝ) :
    weno5StencilRecon (isolatedDiscontinuityProfile 0 t 1 0) 0 1 = (5 / 6 : ℝ) * t + 1 / 3 := by
  rw [weno5StencilRecon_iso_one]; ring

private lemma weno5StencilRecon_unit_two (t : ℝ) :
    weno5StencilRecon (isolatedDiscontinuityProfile 0 t 1 0) 0 2 = (1 / 3 : ℝ) * t + 2 / 3 := by
  rw [weno5StencilRecon_iso_two]; ring

/-- Canonical scale-independent normalised variable diagram (NVD) curve $\tilde{\phi}_{i+1/2}(t)$
of the `WENOJS5` scheme on $(0, 1)$. -/
@[expose] noncomputable def wenoJS5NVD (t : ℝ) : ℝ :=
  normalisedInterfaceVal (isolatedDiscontinuityProfile 0 t 1 0)
    (wenoJS5Recon 0 (isolatedDiscontinuityProfile 0 t 1 0) 0) 0

theorem wenoJS5NVD_def (t : ℝ) :
    wenoJS5NVD t =
      normalisedInterfaceVal (isolatedDiscontinuityProfile 0 t 1 0)
        (wenoJS5Recon 0 (isolatedDiscontinuityProfile 0 t 1 0) 0) 0 := rfl

/-- Canonical scale-independent normalised variable diagram (NVD) curve $\tilde{\phi}_{i+1/2}(t)$
of the `WENOZ5` scheme on $(0, 1)$. -/
@[expose] noncomputable def wenoZ5NVD (t : ℝ) : ℝ :=
  normalisedInterfaceVal (isolatedDiscontinuityProfile 0 t 1 0)
    (wenoZ5Recon 0 (isolatedDiscontinuityProfile 0 t 1 0) 0) 0

theorem wenoZ5NVD_def (t : ℝ) :
    wenoZ5NVD t =
      normalisedInterfaceVal (isolatedDiscontinuityProfile 0 t 1 0)
        (wenoZ5Recon 0 (isolatedDiscontinuityProfile 0 t 1 0) 0) 0 := rfl

private noncomputable def wenoJS5Num (t : ℝ) : ℝ :=
  176 * t - 1848 * t ^ 2 + 8635 * t ^ 3 - 21906 * t ^ 4 + 36549 * t ^ 5 - 45048 * t ^ 6
  + 39811 * t ^ 7 - 21954 * t ^ 8 + 5873 * t ^ 9

private noncomputable def wenoJS5Den (t : ℝ) : ℝ :=
  96 - 1008 * t + 4710 * t ^ 2 - 12708 * t ^ 3 + 25434 * t ^ 4 - 39672 * t ^ 5 + 42348 * t ^ 6
  - 26568 * t ^ 7 + 7656 * t ^ 8

private lemma wenoJS5Den_pos_of_ne {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) : 0 < wenoJS5Den t := by
  have hS1 : (0 : ℝ) < (1 / 3) * (13 * t ^ 2 - 13 * t + 4) := by
    have : (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) = (13 / 3) * (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [this]; positivity
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hid : wenoJS5Den t =
      (243 / 50 : ℝ) *
        (((1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4)) ^ 2 * ((10 / 3 : ℝ) * (1 - t) ^ 2) ^ 2 +
          6 * ((10 / 3 : ℝ) * t ^ 2) ^ 2 * ((10 / 3 : ℝ) * (1 - t) ^ 2) ^ 2 +
          3 * ((10 / 3 : ℝ) * t ^ 2) ^ 2 * ((1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4)) ^ 2) := by
    dsimp only [wenoJS5Den]; ring
  rw [hid]
  positivity

private lemma wenoJS5Weights_eq (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoJS5Weights ε φ i k =
      (weno5IdealWeights k / (weno5Smoothness φ i k + ε) ^ 2) /
        ((weno5IdealWeights 0 / (weno5Smoothness φ i 0 + ε) ^ 2) +
          (weno5IdealWeights 1 / (weno5Smoothness φ i 1 + ε) ^ 2) +
          (weno5IdealWeights 2 / (weno5Smoothness φ i 2 + ε) ^ 2)) := by
  rw [wenoJS5Weights_def]
  dsimp only
  rw [wenoJSWeight_def, Fin.sum_univ_three]
  simp only [wenoJSRawWeight_def, div_eq_mul_inv]

private lemma wenoZ5Weights_eq (ε : ℝ) (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    wenoZ5Weights ε φ i k =
      wenoZ5RawWeight ε φ i k /
        (wenoZ5RawWeight ε φ i 0 + wenoZ5RawWeight ε φ i 1 + wenoZ5RawWeight ε φ i 2) := by
  rw [wenoZ5Weights_def, Fin.sum_univ_three]

private lemma wenoJS5NVD_eq_of_ne {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    wenoJS5NVD t = wenoJS5Num t / wenoJS5Den t := by
  have _hden_ne : wenoJS5Den t ≠ 0 := (wenoJS5Den_pos_of_ne ht0 ht1).ne'
  rw [wenoJS5NVD_def, normalisedInterfaceVal_def,
    isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl,
    isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl, sub_zero, sub_zero, div_one,
    wenoJS5Recon_def, Fin.sum_univ_three]
  simp only [wenoJS5Weights_eq, weno5IdealWeights_zero, weno5IdealWeights_one,
    weno5IdealWeights_two, add_zero]
  rw [weno5Smoothness_unit_zero, weno5Smoothness_unit_one, weno5Smoothness_unit_two,
    weno5StencilRecon_unit_zero, weno5StencilRecon_unit_one, weno5StencilRecon_unit_two]
  have hS0' : (10 / 3 : ℝ) * t ^ 2 ≠ 0 := by positivity
  have hS1' : (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) ≠ 0 := by
    have : (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) = (13 / 3) * (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [this]; positivity
  have hS2' : (10 / 3 : ℝ) * (1 - t) ^ 2 ≠ 0 := by
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm; positivity
  have h13' : (t * 13 * (t - 1) + 4 : ℝ) ≠ 0 := by
    have : (t * 13 * (t - 1) + 4 : ℝ) = 13 * (t - 1 / 2) ^ 2 + 3 / 4 := by ring
    rw [this]; positivity
  field_simp [hS0', hS1', hS2']
  field_simp [h13']
  dsimp only [wenoJS5Num, wenoJS5Den]; ring

/-- Explicit rational polynomial closed form of `wenoJS5NVD t` for `t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoJS5NVD_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    wenoJS5NVD t =
      (176 * t - 1848 * t ^ 2 + 8635 * t ^ 3 - 21906 * t ^ 4 + 36549 * t ^ 5 -
          45048 * t ^ 6 + 39811 * t ^ 7 - 21954 * t ^ 8 + 5873 * t ^ 9) /
        (96 - 1008 * t + 4710 * t ^ 2 - 12708 * t ^ 3 + 25434 * t ^ 4 - 39672 * t ^ 5 +
          42348 * t ^ 6 - 26568 * t ^ 7 + 7656 * t ^ 8) :=
  wenoJS5NVD_eq_of_ne ht.1.ne' ht.2.ne

private noncomputable def wenoZ5Num (t : ℝ) : ℝ :=
  176 * t - 2552 * t ^ 2 + 16731 * t ^ 3 - 63454 * t ^ 4 + 155433 * t ^ 5 - 267924 * t ^ 6
  + 352262 * t ^ 7 - 374752 * t ^ 8 + 328110 * t ^ 9 - 231272 * t ^ 10 + 123189 * t ^ 11
  - 43602 * t ^ 12 + 7943 * t ^ 13

private noncomputable def wenoZ5Den (t : ℝ) : ℝ :=
  96 - 1392 * t + 9126 * t ^ 2 - 35580 * t ^ 3 + 96066 * t ^ 4 - 202320 * t ^ 5 + 349872 * t ^ 6
  - 481728 * t ^ 7 + 498780 * t ^ 8 - 370896 * t ^ 9 + 188964 * t ^ 10 - 60840 * t ^ 11
  + 10140 * t ^ 12

private lemma wenoZ5Den_pos_of_ne {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) : 0 < wenoZ5Den t := by
  have hS1 : (0 : ℝ) < (1 / 3) * (13 * t ^ 2 - 13 * t + 4) := by
    have : (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) = (13 / 3) * (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [this]; positivity
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm
  have hid : wenoZ5Den t =
      (2187 / 5000 : ℝ) *
        ((((10 / 3 : ℝ) * t ^ 2) ^ 2 + ((10 / 3 : ℝ) * t ^ 2 - (10 / 3) * (1 - t) ^ 2) ^ 2) *
            ((1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4)) ^ 2 * ((10 / 3 : ℝ) * (1 - t) ^ 2) ^ 2 +
          6 * (((1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4)) ^ 2 +
              ((10 / 3 : ℝ) * t ^ 2 - (10 / 3) * (1 - t) ^ 2) ^ 2) *
            ((10 / 3 : ℝ) * t ^ 2) ^ 2 * ((10 / 3 : ℝ) * (1 - t) ^ 2) ^ 2 +
          3 * (((10 / 3 : ℝ) * (1 - t) ^ 2) ^ 2 +
              ((10 / 3 : ℝ) * t ^ 2 - (10 / 3) * (1 - t) ^ 2) ^ 2) *
            ((10 / 3 : ℝ) * t ^ 2) ^ 2 * ((1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4)) ^ 2) := by
    dsimp only [wenoZ5Den]; ring
  rw [hid]
  positivity

private lemma wenoZ5NVD_eq_of_ne {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) :
    wenoZ5NVD t = wenoZ5Num t / wenoZ5Den t := by
  have _hden_ne : wenoZ5Den t ≠ 0 := (wenoZ5Den_pos_of_ne ht0 ht1).ne'
  rw [wenoZ5NVD_def, normalisedInterfaceVal_def,
    isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl,
    isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl, sub_zero, sub_zero, div_one,
    wenoZ5Recon_def, Fin.sum_univ_three]
  simp only [wenoZ5Weights_eq, wenoZ5RawWeight_def, wenoZ5Tau_def, div_pow, sq_abs,
    weno5IdealWeights_zero, weno5IdealWeights_one, weno5IdealWeights_two, add_zero]
  rw [weno5Smoothness_unit_zero, weno5Smoothness_unit_one, weno5Smoothness_unit_two,
    weno5StencilRecon_unit_zero, weno5StencilRecon_unit_one, weno5StencilRecon_unit_two]
  have hS0' : (10 / 3 : ℝ) * t ^ 2 ≠ 0 := by positivity
  have hS1' : (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) ≠ 0 := by
    have : (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) = (13 / 3) * (t - 1 / 2) ^ 2 + 1 / 4 := by ring
    rw [this]; positivity
  have hS2' : (10 / 3 : ℝ) * (1 - t) ^ 2 ≠ 0 := by
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.symm; positivity
  have h13' : (t * 13 * (t - 1) + 4 : ℝ) ≠ 0 := by
    have : (t * 13 * (t - 1) + 4 : ℝ) = 13 * (t - 1 / 2) ^ 2 + 3 / 4 := by ring
    rw [this]; positivity
  field_simp [hS0', hS1', hS2']
  field_simp [h13']
  dsimp only [wenoZ5Num, wenoZ5Den]; ring

/-- Explicit rational polynomial closed form of `wenoZ5NVD t` for `t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoZ5NVD_eq {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    wenoZ5NVD t =
      (176 * t - 2552 * t ^ 2 + 16731 * t ^ 3 - 63454 * t ^ 4 + 155433 * t ^ 5 -
          267924 * t ^ 6 + 352262 * t ^ 7 - 374752 * t ^ 8 + 328110 * t ^ 9 -
          231272 * t ^ 10 + 123189 * t ^ 11 - 43602 * t ^ 12 + 7943 * t ^ 13) /
        (96 - 1392 * t + 9126 * t ^ 2 - 35580 * t ^ 3 + 96066 * t ^ 4 - 202320 * t ^ 5 +
          349872 * t ^ 6 - 481728 * t ^ 7 + 498780 * t ^ 8 - 370896 * t ^ 9 +
          188964 * t ^ 10 - 60840 * t ^ 11 + 10140 * t ^ 12) :=
  wenoZ5NVD_eq_of_ne ht.1.ne' ht.2.ne

private lemma weno5StencilRecon_shift (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    weno5StencilRecon (fun j ↦ φ (i + j)) 0 k = weno5StencilRecon φ i k := by
  have hm2 : i + (0 - 2 : ℤ) = i - 2 := by omega
  have hm1 : i + (0 - 1 : ℤ) = i - 1 := by omega
  have h0 : i + (0 : ℤ) = i := by omega
  have hp1 : i + (0 + 1 : ℤ) = i + 1 := by omega
  have hp2 : i + (0 + 2 : ℤ) = i + 2 := by omega
  rcases fin3_eq k with rfl | rfl | rfl
  · rw [weno5StencilRecon_zero, weno5StencilRecon_zero, hm2, hm1, h0]
  · rw [weno5StencilRecon_one, weno5StencilRecon_one, hm1, h0, hp1]
  · rw [weno5StencilRecon_two, weno5StencilRecon_two, h0, hp1, hp2]

private lemma weno5Smoothness_shift (φ : ℤ → ℝ) (i : ℤ) (k : Fin 3) :
    weno5Smoothness (fun j ↦ φ (i + j)) 0 k = weno5Smoothness φ i k := by
  have hm2 : i + (0 - 2 : ℤ) = i - 2 := by omega
  have hm1 : i + (0 - 1 : ℤ) = i - 1 := by omega
  have h0 : i + (0 : ℤ) = i := by omega
  have hp1 : i + (0 + 1 : ℤ) = i + 1 := by omega
  have hp2 : i + (0 + 2 : ℤ) = i + 2 := by omega
  rcases fin3_eq k with rfl | rfl | rfl
  · rw [weno5Smoothness_zero, weno5Smoothness_zero, hm2, hm1, h0]
  · rw [weno5Smoothness_one, weno5Smoothness_one, hm1, h0, hp1]
  · rw [weno5Smoothness_two, weno5Smoothness_two, h0, hp1, hp2]

private lemma wenoJS5Recon_zero_affine {α : ℝ} (hα : α ≠ 0) (β : ℝ) (φ : ℤ → ℝ) (i : ℤ)
    (hne : ∃ k : Fin 3, weno5Smoothness φ i k ≠ 0) :
    wenoJS5Recon 0 (fun j ↦ α * φ j + β) i = α * wenoJS5Recon 0 φ i + β := by
  have hα4 : (α ^ 4)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 4 hα)
  have hraw : ∀ k : Fin 3,
      wenoJSRawWeight 2 0 weno5IdealWeights (weno5Smoothness (fun j ↦ α * φ j + β) i) k =
        (α ^ 4)⁻¹ * wenoJSRawWeight 2 0 weno5IdealWeights (weno5Smoothness φ i) k := by
    intro k
    rw [wenoJSRawWeight_def, wenoJSRawWeight_def, weno5Smoothness_affine]
    have hsq : (α ^ 2 * weno5Smoothness φ i k + 0) ^ 2 =
        α ^ 4 * (weno5Smoothness φ i k + 0) ^ 2 := by ring
    rw [hsq, div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]
    ring
  have hw : ∀ k : Fin 3,
      wenoJS5Weights 0 (fun j ↦ α * φ j + β) i k = wenoJS5Weights 0 φ i k := by
    intro k
    rw [wenoJS5Weights_def, wenoJS5Weights_def]
    dsimp only
    rw [wenoJSWeight_def, wenoJSWeight_def, hraw k]
    simp_rw [hraw, ← Finset.mul_sum]
    exact mul_div_mul_left _ _ hα4
  have hsum_pos : 0 < ∑ l : Fin 3,
      wenoJSRawWeight 2 0 weno5IdealWeights (weno5Smoothness φ i) l := by
    rcases hne with ⟨k₀, hk₀⟩
    have hk₀_pos : 0 < wenoJSRawWeight 2 0 weno5IdealWeights (weno5Smoothness φ i) k₀ := by
      rw [wenoJSRawWeight_def, add_zero]
      exact div_pos (weno5IdealWeights_pos k₀) (sq_pos_of_ne_zero hk₀)
    refine lt_of_lt_of_le hk₀_pos (Finset.single_le_sum (fun l _ ↦ ?_) (Finset.mem_univ k₀))
    rw [wenoJSRawWeight_def, add_zero]
    exact div_nonneg (weno5IdealWeights_nonneg l) (sq_nonneg _)
  have hsum_w : ∑ k : Fin 3, wenoJS5Weights 0 φ i k = 1 := by
    simp_rw [wenoJS5Weights_def, wenoJSWeight_def]
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  rw [wenoJS5Recon_def, wenoJS5Recon_def]
  simp_rw [hw, weno5StencilRecon_affine, mul_add, Finset.sum_add_distrib, mul_left_comm _ α,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum_w, one_mul]

private lemma wenoZ5Recon_zero_affine {α : ℝ} (hα : α ≠ 0) (β : ℝ) (φ : ℤ → ℝ) (i : ℤ)
    (hsm : ∀ k : Fin 3, weno5Smoothness φ i k ≠ 0) :
    wenoZ5Recon 0 (fun j ↦ α * φ j + β) i = α * wenoZ5Recon 0 φ i + β := by
  have htau : wenoZ5Tau (fun j ↦ α * φ j + β) i = α ^ 2 * wenoZ5Tau φ i := by
    rw [wenoZ5Tau_def, wenoZ5Tau_def, weno5Smoothness_affine, weno5Smoothness_affine, ← mul_sub,
      abs_mul, abs_sq]
  have hraw : ∀ k : Fin 3,
      wenoZ5RawWeight 0 (fun j ↦ α * φ j + β) i k = wenoZ5RawWeight 0 φ i k := by
    intro k
    rw [wenoZ5RawWeight_def, wenoZ5RawWeight_def, weno5Smoothness_affine, htau, add_zero, add_zero,
      mul_div_mul_left _ _ (pow_ne_zero 2 hα)]
  have hw : ∀ k : Fin 3, wenoZ5Weights 0 (fun j ↦ α * φ j + β) i k = wenoZ5Weights 0 φ i k := by
    intro k
    rw [wenoZ5Weights_def, wenoZ5Weights_def, hraw k]
    simp_rw [hraw]
  have hsum_pos : 0 < ∑ l : Fin 3, wenoZ5RawWeight 0 φ i l := by
    refine Finset.sum_pos (fun l _ ↦ ?_) ⟨0, Finset.mem_univ 0⟩
    rw [wenoZ5RawWeight_def]
    exact mul_pos (weno5IdealWeights_pos l) (by positivity)
  have hsum_w : ∑ k : Fin 3, wenoZ5Weights 0 φ i k = 1 := by
    simp_rw [wenoZ5Weights_def]
    rw [← Finset.sum_div, div_self hsum_pos.ne']
  have _ := hsm
  rw [wenoZ5Recon_def, wenoZ5Recon_def]
  simp_rw [hw, weno5StencilRecon_affine, mul_add, Finset.sum_add_distrib, mul_left_comm _ α,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum_w, one_mul]

private lemma isolatedDiscontinuityProfile_shift_affine {a m b : ℝ} (hab : a ≠ b) (i k : ℤ) :
    isolatedDiscontinuityProfile a m b i (i + k) =
      (b - a) * isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0 k + a := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · rw [isolatedDiscontinuityProfile_of_le a m b (by omega),
      isolatedDiscontinuityProfile_of_le 0 ((m - a) / (b - a)) 1 (by omega)]
    ring
  · rw [add_zero, isolatedDiscontinuityProfile_self a m b i,
      isolatedDiscontinuityProfile_self 0 ((m - a) / (b - a)) 1 0,
      mul_div_cancel₀ _ hba]
    ring
  · rw [isolatedDiscontinuityProfile_of_ge a m b (by omega),
      isolatedDiscontinuityProfile_of_ge 0 ((m - a) / (b - a)) 1 (by omega)]
    ring

private lemma weno5Smoothness_unit_zero_two_ne {a m b : ℝ} (hab : a ≠ b) (hma : m ≠ a)
    (hmb : m ≠ b) :
    weno5Smoothness (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0 0 ≠ 0 ∧
      weno5Smoothness (isolatedDiscontinuityProfile 0 ((m - a) / (b - a)) 1 0) 0 2 ≠ 0 := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have ht0 : (m - a) / (b - a) ≠ 0 := div_ne_zero (sub_ne_zero.mpr hma) hba
  have ht1 : 1 - (m - a) / (b - a) ≠ 0 := by
    have h1 : (1 : ℝ) - (m - a) / (b - a) = (b - m) / (b - a) := by field_simp [hba]; ring
    rw [h1]; exact div_ne_zero (sub_ne_zero.mpr hmb.symm) hba
  rw [weno5Smoothness_isolatedDiscontinuityProfile_zero,
    weno5Smoothness_isolatedDiscontinuityProfile_two]
  exact ⟨by positivity, by positivity⟩

/-- Exact scale-independence of `WENOJS5` across any non-degenerate isolated discontinuity
profile `(a, m, b)` with `a < b` and `m ∉ {a, b}`. -/
theorem wenoJS5_scale_independent {a m b : ℝ} (hab : a < b) (hma : m ≠ a) (hmb : m ≠ b)
    (i : ℤ) :
    normalisedInterfaceVal (isolatedDiscontinuityProfile a m b i)
      (wenoJS5Recon 0 (isolatedDiscontinuityProfile a m b i) i) i =
      wenoJS5NVD ((m - a) / (b - a)) := by
  set t : ℝ := (m - a) / (b - a)
  set ψ : ℤ → ℝ := isolatedDiscontinuityProfile 0 t 1 0
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  obtain ⟨hS0_ne, hS2_ne⟩ := weno5Smoothness_unit_zero_two_ne hab.ne hma hmb
  have hprof : (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) =
      fun k ↦ (b - a) * ψ k + a :=
    funext fun k ↦ isolatedDiscontinuityProfile_shift_affine hab.ne i k
  have hS1_ne : weno5Smoothness ψ 0 1 ≠ 0 := by
    dsimp only [ψ]; rw [weno5Smoothness_isolatedDiscontinuityProfile_one]; positivity
  have hrecon : wenoJS5Recon 0 (isolatedDiscontinuityProfile a m b i) i =
      (b - a) * wenoJS5Recon 0 ψ 0 + a := by
    have hS : weno5Smoothness (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 = _ :=
      funext fun k ↦ weno5Smoothness_shift _ i k
    have hP : weno5StencilRecon (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 = _ :=
      funext fun k ↦ weno5StencilRecon_shift _ i k
    rw [wenoJS5Recon_def, wenoJS5Weights_def, ← hS, ← hP, ← wenoJS5Weights_def, ← wenoJS5Recon_def,
      hprof]
    exact wenoJS5Recon_zero_affine hba a ψ 0 ⟨1, hS1_ne⟩
  rw [wenoJS5NVD_def, hrecon, normalisedInterfaceVal_def, normalisedInterfaceVal_def,
    isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl,
    isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl,
    isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl]
  field_simp [hba, hS0_ne, hS2_ne]; dsimp only [ψ]; ring

/-- Exact scale-independence of `WENOZ5` across any non-degenerate isolated discontinuity
profile `(a, m, b)` with `a < b` and `m ∉ {a, b}`. -/
theorem wenoZ5_scale_independent {a m b : ℝ} (hab : a < b) (hma : m ≠ a) (hmb : m ≠ b)
    (i : ℤ) :
    normalisedInterfaceVal (isolatedDiscontinuityProfile a m b i)
      (wenoZ5Recon 0 (isolatedDiscontinuityProfile a m b i) i) i =
      wenoZ5NVD ((m - a) / (b - a)) := by
  set t : ℝ := (m - a) / (b - a)
  set ψ : ℤ → ℝ := isolatedDiscontinuityProfile 0 t 1 0
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  obtain ⟨hS0_ne, hS2_ne⟩ := weno5Smoothness_unit_zero_two_ne hab.ne hma hmb
  have hprof : (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) =
      fun k ↦ (b - a) * ψ k + a :=
    funext fun k ↦ isolatedDiscontinuityProfile_shift_affine hab.ne i k
  have hS1_ne : weno5Smoothness ψ 0 1 ≠ 0 := by
    dsimp only [ψ]; rw [weno5Smoothness_isolatedDiscontinuityProfile_one]; positivity
  have hsm_ne : ∀ k : Fin 3, weno5Smoothness ψ 0 k ≠ 0 := fun k ↦ by
    rcases fin3_eq k with rfl | rfl | rfl
    · exact hS0_ne
    · exact hS1_ne
    · exact hS2_ne
  have hrecon : wenoZ5Recon 0 (isolatedDiscontinuityProfile a m b i) i =
      (b - a) * wenoZ5Recon 0 ψ 0 + a := by
    have hS : weno5Smoothness (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 = _ :=
      funext fun k ↦ weno5Smoothness_shift _ i k
    have hP : weno5StencilRecon (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 = _ :=
      funext fun k ↦ weno5StencilRecon_shift _ i k
    have hT : wenoZ5Tau (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 =
        wenoZ5Tau (isolatedDiscontinuityProfile a m b i) i := by
      rw [wenoZ5Tau_def, wenoZ5Tau_def, hS]
    have hW : wenoZ5Weights 0 (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 =
        wenoZ5Weights 0 (isolatedDiscontinuityProfile a m b i) i := by
      ext k; simp only [wenoZ5Weights_def, wenoZ5RawWeight_def, hS, hT]
    have hshift : wenoZ5Recon 0 (isolatedDiscontinuityProfile a m b i) i =
        wenoZ5Recon 0 (fun k ↦ isolatedDiscontinuityProfile a m b i (i + k)) 0 := by
      rw [wenoZ5Recon_def, wenoZ5Recon_def, hW, hP]
    rw [hshift, hprof]; exact wenoZ5Recon_zero_affine hba a ψ 0 hsm_ne
  rw [wenoZ5NVD_def, hrecon, normalisedInterfaceVal_def, normalisedInterfaceVal_def,
    isolatedDiscontinuityProfile_of_le a m b le_rfl,
    isolatedDiscontinuityProfile_of_ge a m b le_rfl,
    isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl,
    isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl]
  field_simp [hba, hS0_ne, hS2_ne]; dsimp only [ψ]; ring

end ScaleIndependence

/-! ### 4. NVD Boundedness and Strict CFL Comparison Between WENOJS5 and WENOZ5 -/

section NVDBoundednessAndComparison

private lemma bernstein_pos {d : ℕ} {a b : ℝ} (hab : a < b) (c : Fin (d + 1) → ℝ)
    (hc : ∀ k : Fin (d + 1), 0 < c k) {P : ℝ → ℝ}
    (hP : ∀ t : ℝ, (b - a) ^ d * P t =
      ∑ k : Fin (d + 1), c k * (b - t) ^ (d - k) * (t - a) ^ (k : ℕ))
    {t : ℝ} (ht : t ∈ Set.Icc a b) : 0 < P t := by
  have hα : 0 ≤ b - t := sub_nonneg.mpr ht.2
  have hβ : 0 ≤ t - a := sub_nonneg.mpr ht.1
  have hterm : ∀ k : Fin (d + 1), 0 ≤ c k * (b - t) ^ (d - k) * (t - a) ^ (k : ℕ) :=
    fun k ↦ mul_nonneg (mul_nonneg (hc k).le (pow_nonneg hα _)) (pow_nonneg hβ _)
  have hsum_pos : 0 < ∑ k : Fin (d + 1), c k * (b - t) ^ (d - k) * (t - a) ^ (k : ℕ) := by
    rcases eq_or_lt_of_le hα with hα0 | hαpos
    · have hβpos : 0 < t - a := by linarith
      refine Finset.sum_pos' (fun k _ ↦ hterm k) ⟨Fin.last d, Finset.mem_univ _, ?_⟩
      rw [Fin.val_last, ← hα0, Nat.sub_self, pow_zero, mul_one]
      exact mul_pos (hc (Fin.last d)) (pow_pos hβpos d)
    · refine Finset.sum_pos' (fun k _ ↦ hterm k) ⟨0, Finset.mem_univ _, ?_⟩
      rw [Fin.val_zero, Nat.sub_zero, pow_zero, mul_one]
      exact mul_pos (hc 0) (pow_pos hαpos d)
  rw [← hP t] at hsum_pos
  exact pos_of_mul_pos_right hsum_pos (pow_nonneg (sub_nonneg.mpr hab.le) d)

private noncomputable def wenoJS5TopQuot (t : ℝ) : ℝ :=
  96 - 1088 * t + 5470 * t ^ 2 - 15873 * t ^ 3 + 31467 * t ^ 4 - 44754 * t ^ 5 + 42642 * t ^ 6
  - 23737 * t ^ 7 + 5873 * t ^ 8

private lemma wenoJS5TopQuot_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < wenoJS5TopQuot t := by
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · refine bernstein_pos (by norm_num)
      ![96, 224, (495 / 2), (1383 / 8), (3817 / 16), (5007 / 16), (6591 / 32), (8007 / 128),
      (1863 / 256)] (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoJS5TopQuot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht.1, ht12⟩
  · refine bernstein_pos (by norm_num)
      ![(1863 / 256), (6897 / 128), (9297 / 64), (5259 / 32), (821 / 8), (367 / 2), (675 / 2),
      264, 96] (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoJS5TopQuot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht12.le, ht.2⟩

/-- Strict upper NVD bound `wenoJS5NVD t < 1` for every `t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoJS5NVD_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : wenoJS5NVD t < 1 := by
  rw [wenoJS5NVD_eq_of_ne ht.1.ne' ht.2.ne]
  have hden : 0 < wenoJS5Den t := wenoJS5Den_pos_of_ne ht.1.ne' ht.2.ne
  have hquot : 0 < wenoJS5TopQuot t := wenoJS5TopQuot_pos ⟨ht.1.le, ht.2.le⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [div_lt_one hden]
  have hid : wenoJS5Den t - wenoJS5Num t = (1 - t) * wenoJS5TopQuot t := by
    dsimp only [wenoJS5Den, wenoJS5Num, wenoJS5TopQuot]; ring
  linarith [mul_pos h1t hquot]

private noncomputable def wenoZ5TopQuot (t : ℝ) : ℝ :=
  96 - 1472 * t + 10206 * t ^ 2 - 42105 * t ^ 3 + 117415 * t ^ 4 - 240338 * t ^ 5 + 377458 * t ^ 6
  - 456532 * t ^ 7 + 417000 * t ^ 8 - 282006 * t ^ 9 + 138230 * t ^ 10 - 45799 * t ^ 11
  + 7943 * t ^ 12

private lemma wenoZ5TopQuot_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < wenoZ5TopQuot t := by
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · refine bernstein_pos (by norm_num)
      ![96, 416, (1583 / 2), (7135 / 8), (13885 / 16), (16903 / 16), (37907 / 32), (27999 / 32),
      (12305 / 32), (24117 / 256), (5961 / 512), (1449 / 2048), (225 / 4096)]
      (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoZ5TopQuot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht.1, ht12⟩
  · refine bernstein_pos (by norm_num)
      ![(225 / 4096), (1251 / 2048), (10833 / 1024), (40791 / 512), (36557 / 128), (34885 / 64),
      (9647 / 16), (1089 / 2), (6173 / 8), (2201 / 2), (1923 / 2), 456, 96]
      (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoZ5TopQuot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht12.le, ht.2⟩

/-- Strict upper NVD bound `wenoZ5NVD t < 1` for every `t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoZ5NVD_lt_one {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) : wenoZ5NVD t < 1 := by
  rw [wenoZ5NVD_eq_of_ne ht.1.ne' ht.2.ne]
  have hden : 0 < wenoZ5Den t := wenoZ5Den_pos_of_ne ht.1.ne' ht.2.ne
  have hquot : 0 < wenoZ5TopQuot t := wenoZ5TopQuot_pos ⟨ht.1.le, ht.2.le⟩
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [div_lt_one hden]
  have hid : wenoZ5Den t - wenoZ5Num t = (1 - t) * wenoZ5TopQuot t := by
    dsimp only [wenoZ5Den, wenoZ5Num, wenoZ5TopQuot]; ring
  linarith [mul_pos h1t hquot]

private noncomputable def wenoJS5Cfl49Quot (t : ℝ) : ℝ :=
  976 - 10248 * t + 47885 * t ^ 2 - 197406 * t ^ 3 + 752499 * t ^ 4 - 1759848 * t ^ 5
  + 2284061 * t ^ 6 - 1581054 * t ^ 7 + 477823 * t ^ 8

private lemma wenoJS5Cfl49Quot_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < wenoJS5Cfl49Quot t := by
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · rcases le_or_gt t (1 / 4) with ht14 | ht14
    · refine bernstein_pos (by norm_num)
        ![976, 5246, (198189 / 16), (503245 / 32), (2831179 / 256), (516705 / 128),
        (2506845 / 4096), (239925 / 8192), (761175 / 65536)]
        (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
          dsimp only [wenoJS5Cfl49Quot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
            Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
            zero_add, add_zero]; ring) ⟨ht.1, ht14⟩
    · refine bernstein_pos (by norm_num)
        ![(761175 / 65536), (1282425 / 8192), (6155595 / 4096), (12391815 / 2048),
        (25028357 / 2048), (6970119 / 512), (2183235 / 256), (361209 / 128), (98919 / 256)]
        (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
          dsimp only [wenoJS5Cfl49Quot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
            Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
            zero_add, add_zero]; ring) ⟨ht14.le, ht12⟩
  · refine bernstein_pos (by norm_num)
      ![(98919 / 256), (232305 / 64), (829743 / 64), (90687 / 4), (196787 / 8), 29835,
      (82107 / 2), 35688, 14688] (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoJS5Cfl49Quot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht12.le, ht.2⟩

/-- `WENOJS5` satisfies the NVD CFL line bound at Courant number `c = 49 / 100` for every
`t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoJS5NVD_cfl049 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    wenoJS5NVD t ≤ (1 / (49 / 100 : ℝ)) * t := by
  rw [wenoJS5NVD_eq_of_ne ht.1.ne' ht.2.ne]
  have hden : 0 < wenoJS5Den t := wenoJS5Den_pos_of_ne ht.1.ne' ht.2.ne
  have hquot : 0 < wenoJS5Cfl49Quot t := wenoJS5Cfl49Quot_pos ⟨ht.1.le, ht.2.le⟩
  have hid : 100 * t * wenoJS5Den t - 49 * wenoJS5Num t = t * wenoJS5Cfl49Quot t := by
    dsimp only [wenoJS5Den, wenoJS5Num, wenoJS5Cfl49Quot]; ring
  have hmul_pos : 0 < t * wenoJS5Cfl49Quot t := mul_pos ht.1 hquot
  rw [div_le_iff₀ hden]
  linarith

/-- `WENOJS5` satisfies the NVD CFL line bound at Courant number `c = 2 / 5` for every
`t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoJS5NVD_cfl04 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    wenoJS5NVD t ≤ (1 / (2 / 5 : ℝ)) * t := by
  refine (wenoJS5NVD_cfl049 ht).trans ?_
  have ht0 : 0 ≤ t := ht.1.le
  nlinarith

private noncomputable def wenoZ5Cfl04Quot (t : ℝ) : ℝ :=
  128 - 1856 * t + 12168 * t ^ 2 - 50992 * t ^ 3 + 169464 * t ^ 4 - 475752 * t ^ 5
  + 1044836 * t ^ 6 - 1659136 * t ^ 7 + 1837680 * t ^ 8 - 1391936 * t ^ 9 + 698442 * t ^ 10
  - 216996 * t ^ 11 + 34814 * t ^ 12

private lemma wenoZ5Cfl04Quot_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < wenoZ5Cfl04Quot t := by
  rcases le_or_gt t (1 / 2) with ht12 | ht12
  · refine bernstein_pos (by norm_num)
      ![128, 608, 1282, 1166, (711 / 2), (2307 / 4), (28109 / 16), (16025 / 8), (8953 / 8),
      (2565 / 8), (22533 / 512), (1377 / 512), (495 / 2048)]
      (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoZ5Cfl04Quot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht.1, ht12⟩
  · refine bernstein_pos (by norm_num)
      ![(495 / 2048), (1593 / 512), (24909 / 512), (12585 / 32), (26141 / 16), (62521 / 16),
      (48001 / 8), 7106, (66389 / 8), (18705 / 2), (15675 / 2), 3912, 864]
      (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
        dsimp only [wenoZ5Cfl04Quot]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
          Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
          zero_add, add_zero]; ring) ⟨ht12.le, ht.2⟩

/-- `WENOZ5` satisfies the NVD CFL line bound at Courant number `c = 2 / 5` for every
`t ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem wenoZ5NVD_cfl04 {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    wenoZ5NVD t ≤ (1 / (2 / 5 : ℝ)) * t := by
  rw [wenoZ5NVD_eq_of_ne ht.1.ne' ht.2.ne]
  have hden : 0 < wenoZ5Den t := wenoZ5Den_pos_of_ne ht.1.ne' ht.2.ne
  have hquot : 0 < wenoZ5Cfl04Quot t := wenoZ5Cfl04Quot_pos ⟨ht.1.le, ht.2.le⟩
  have hid : 5 * t * wenoZ5Den t - 2 * wenoZ5Num t = t * wenoZ5Cfl04Quot t := by
    dsimp only [wenoZ5Den, wenoZ5Num, wenoZ5Cfl04Quot]; ring
  have hmul_pos : 0 < t * wenoZ5Cfl04Quot t := mul_pos ht.1 hquot
  rw [div_le_iff₀ hden]
  linarith

/-- Explicit violation of the CFL `1 / 2` NVD line by `WENOJS5` at `t = 6 / 25`. -/
theorem wenoJS5NVD_cfl05_violated :
    (1 / (1 / 2 : ℝ)) * (6 / 25) < wenoJS5NVD (6 / 25) := by
  rw [wenoJS5NVD_eq (by norm_num)]; norm_num

/-- Explicit violation of the CFL `1 / 2` NVD line by `WENOZ5` at `t = 6 / 25`. -/
theorem wenoZ5NVD_cfl05_violated :
    (1 / (1 / 2 : ℝ)) * (6 / 25) < wenoZ5NVD (6 / 25) := by
  rw [wenoZ5NVD_eq (by norm_num)]; norm_num

/-- Explicit violation of the CFL `49 / 100` NVD line by `WENOZ5` at `t = 6 / 25`. -/
theorem wenoZ5NVD_cfl049_violated :
    (1 / (49 / 100 : ℝ)) * (6 / 25) < wenoZ5NVD (6 / 25) := by
  rw [wenoZ5NVD_eq (by norm_num)]; norm_num

private lemma iso_6_25_1_data (i : ℤ) :
    let φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (6 / 25) 1 i
    IsPerfectIsolatedDiscontinuity φ i ∧ normalisedCellAvg φ i = 6 / 25 ∧
      weno5Smoothness φ i 0 = 24 / 125 ∧ weno5Smoothness φ i 1 = 1018 / 1875 ∧
      weno5Smoothness φ i 2 = 722 / 375 ∧ weno5StencilRecon φ i 0 = 11 / 25 ∧
      weno5StencilRecon φ i 1 = 8 / 15 ∧ weno5StencilRecon φ i 2 = 56 / 75 := by
  refine ⟨isPerfectIsolatedDiscontinuity_isolatedDiscontinuityProfile (by norm_num) (by norm_num) i,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [normalisedCellAvg_isolatedDiscontinuityProfile]; ring
  · rw [weno5Smoothness_isolatedDiscontinuityProfile_zero]; ring
  · rw [weno5Smoothness_isolatedDiscontinuityProfile_one]; ring
  · rw [weno5Smoothness_isolatedDiscontinuityProfile_two]; ring
  · rw [weno5StencilRecon_iso_zero]; ring
  · rw [weno5StencilRecon_iso_one]; ring
  · rw [weno5StencilRecon_iso_two]; ring

private lemma iso_6_25_1_prev_data (i : ℤ) :
    let φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (6 / 25) 1 i
    weno5Smoothness φ (i - 1) 0 = 0 ∧ weno5Smoothness φ (i - 1) 1 = 48 / 625 ∧
      weno5Smoothness φ (i - 1) 2 = 22 / 75 ∧ weno5StencilRecon φ (i - 1) 0 = 0 ∧
      weno5StencilRecon φ (i - 1) 1 = 2 / 25 ∧ weno5StencilRecon φ (i - 1) 2 = 1 / 30 := by
  dsimp only
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (6 / 25) 1 i
  have hm3 : φ (i - 1 - 2) = 0 := isolatedDiscontinuityProfile_of_le 0 (6 / 25) 1 (by omega)
  have hm2 : φ (i - 1 - 1) = 0 := isolatedDiscontinuityProfile_of_le 0 (6 / 25) 1 (by omega)
  have hm1 : φ (i - 1) = 0 := isolatedDiscontinuityProfile_of_le 0 (6 / 25) 1 (by omega)
  have h0 : φ (i - 1 + 1) = 6 / 25 := by
    have hidx : i - 1 + 1 = i := by omega
    dsimp only [φ]; rw [hidx, isolatedDiscontinuityProfile_self]
  have h1 : φ (i - 1 + 2) = 1 := isolatedDiscontinuityProfile_of_ge 0 (6 / 25) 1 (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [weno5Smoothness_zero, hm3, hm2, hm1]; ring
  · rw [weno5Smoothness_one, hm2, hm1, h0]; ring
  · rw [weno5Smoothness_two, hm1, h0, h1]; ring
  · rw [weno5StencilRecon_zero, hm3, hm2, hm1]; ring
  · rw [weno5StencilRecon_one, hm2, hm1, h0]; ring
  · rw [weno5StencilRecon_two, hm1, h0, h1]; ring

/-- Discrete CFL violation and cell-`i` undershoot of `WENOJS5` for any `0 < ε ≤ 1 / 10 ^ 3`
and any Courant number `1 / 2 ≤ c` across `isolatedDiscontinuityProfile 0 (6 / 25) 1 i`. -/
theorem wenoJS5_violates_convectionBoundedness_of_pos_eps {ε c : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10 ^ 3) (hc0 : 1 / 2 ≤ c) (i : ℤ) :
    advectionSchemeStep c (wenoJS5Recon ε)
        (isolatedDiscontinuityProfile 0 (6 / 25) 1 i) i < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (6 / 25) 1 i)
        (advectionSchemeStep c (wenoJS5Recon ε)
          (isolatedDiscontinuityProfile 0 (6 / 25) 1 i)) i := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (6 / 25) 1 i
  obtain ⟨hφ, havg, hS0, hS1, hS2, hP0, hP1, hP2⟩ := iso_6_25_1_data i
  have hRi_gt : (481 / 1000 : ℝ) < wenoJS5Recon ε φ i := by
    rw [wenoJS5Recon_def, Fin.sum_univ_three]
    simp only [wenoJS5Weights_eq, weno5IdealWeights_zero, weno5IdealWeights_one,
      weno5IdealWeights_two]
    rw [hS0, hS1, hS2, hP0, hP1, hP2]
    set D : ℝ :=
      (1 / 10 : ℝ) / (24 / 125 + ε) ^ 2 + (6 / 10 : ℝ) / (1018 / 1875 + ε) ^ 2 +
        (3 / 10 : ℝ) / (722 / 375 + ε) ^ 2
    set N : ℝ :=
      (1 / 10 : ℝ) / (24 / 125 + ε) ^ 2 * (11 / 25) +
        (6 / 10 : ℝ) / (1018 / 1875 + ε) ^ 2 * (8 / 15) +
        (3 / 10 : ℝ) / (722 / 375 + ε) ^ 2 * (56 / 75)
    have hD : 0 < D := by positivity
    have hsum :
        ((1 / 10 : ℝ) / (24 / 125 + ε) ^ 2) / D * (11 / 25) +
          ((6 / 10 : ℝ) / (1018 / 1875 + ε) ^ 2) / D * (8 / 15) +
          ((3 / 10 : ℝ) / (722 / 375 + ε) ^ 2) / D * (56 / 75) = N / D := by
      dsimp only [N]; ring
    rw [hsum, lt_div_iff₀ hD]
    have h1 : (24 / 125 + ε : ℝ) ≠ 0 := by positivity
    have h2 : (1018 / 1875 + ε : ℝ) ≠ 0 := by positivity
    have h3 : (722 / 375 + ε : ℝ) ≠ 0 := by positivity
    have hdiff :
        N - (481 / 1000 : ℝ) * D =
          ((209130104431 / 308990478515625 : ℝ) + (33130694666 / 823974609375) * ε +
            (1670787241 / 8789062500) * ε ^ 2 + (359183 / 1562500) * ε ^ 3 +
            (107 / 1000) * ε ^ 4) /
            ((24 / 125 + ε) ^ 2 * (1018 / 1875 + ε) ^ 2 * (722 / 375 + ε) ^ 2) := by
      dsimp only [N, D]; field_simp [h1, h2, h3]; ring
    have hpos : (0 : ℝ) <
        ((209130104431 / 308990478515625 : ℝ) + (33130694666 / 823974609375) * ε +
          (1670787241 / 8789062500) * ε ^ 2 + (359183 / 1562500) * ε ^ 3 +
          (107 / 1000) * ε ^ 4) /
          ((24 / 125 + ε) ^ 2 * (1018 / 1875 + ε) ^ 2 * (722 / 375 + ε) ^ 2) := by positivity
    linarith
  obtain ⟨hmS0, hmS1, hmS2, hmP0, hmP1, hmP2⟩ := iso_6_25_1_prev_data i
  have hRm_lt : wenoJS5Recon ε φ (i - 1) < (1 / 1000 : ℝ) := by
    rw [wenoJS5Recon_def, Fin.sum_univ_three]
    simp only [wenoJS5Weights_eq, weno5IdealWeights_zero, weno5IdealWeights_one,
      weno5IdealWeights_two]
    rw [hmS0, hmS1, hmS2, hmP0, hmP1, hmP2, zero_add, mul_zero, zero_add]
    set Dm : ℝ :=
      (1 / 10 : ℝ) / ε ^ 2 + (6 / 10 : ℝ) / (48 / 625 + ε) ^ 2 +
        (3 / 10 : ℝ) / (22 / 75 + ε) ^ 2
    set Nm : ℝ :=
      (6 / 10 : ℝ) / (48 / 625 + ε) ^ 2 * (2 / 25) +
        (3 / 10 : ℝ) / (22 / 75 + ε) ^ 2 * (1 / 30)
    have hDm : 0 < Dm := by positivity
    have hsum :
        ((6 / 10 : ℝ) / (48 / 625 + ε) ^ 2) / Dm * (2 / 25) +
          ((3 / 10 : ℝ) / (22 / 75 + ε) ^ 2) / Dm * (1 / 30) = Nm / Dm := by
      dsimp only [Nm]; ring
    rw [hsum, div_lt_iff₀ hDm]
    have hNm_le : Nm ≤ 10 := by
      have h1 : (6 / 10 : ℝ) / (48 / 625 + ε) ^ 2 ≤ (6 / 10 : ℝ) / (48 / 625) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      have h2 : (3 / 10 : ℝ) / (22 / 75 + ε) ^ 2 ≤ (3 / 10 : ℝ) / (22 / 75) ^ 2 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num)
          (pow_le_pow_left₀ (by norm_num) (by linarith) 2)
      dsimp only [Nm]; linarith
    have heps2 : ε ^ 2 ≤ (1 / 10 ^ 3 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hε1 2
    have hDm_ge : (10 ^ 5 : ℝ) ≤ (1 / 10 : ℝ) / ε ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
    have hDm_gt : (10 ^ 5 : ℝ) < Dm := by
      have hpos1 : 0 < (6 / 10 : ℝ) / (48 / 625 + ε) ^ 2 := by positivity
      have hpos2 : 0 < (3 / 10 : ℝ) / (22 / 75 + ε) ^ 2 := by positivity
      dsimp only [Dm]; linarith
    linarith
  have hstep_lt : advectionSchemeStep c (wenoJS5Recon ε) φ i < 0 := by
    rw [advectionSchemeStep_def, advectionStep_def]
    dsimp only [φ]
    rw [isolatedDiscontinuityProfile_self 0 (6 / 25) 1 i]
    nlinarith
  refine ⟨hstep_lt, fun hcb ↦ ?_⟩
  have hnec := (convectionBoundedness_necessary_of_finiteStencil (by linarith)
    (hasFiniteStencil_wenoJS5Recon ε) (isConstantConsistent_wenoJS5Recon hε) hφ hcb).1
  have hval : (12 / 25 : ℝ) < normalisedInterfaceVal φ (wenoJS5Recon ε φ i) i := by
    rw [normalisedInterfaceVal_def]; dsimp only [φ]
    rw [isolatedDiscontinuityProfile_of_le 0 (6 / 25) 1 le_rfl,
      isolatedDiscontinuityProfile_of_ge 0 (6 / 25) 1 le_rfl, sub_zero, sub_zero, div_one]
    linarith
  have h1c : 1 / c ≤ (2 : ℝ) := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [havg] at hnec; nlinarith

/-- Discrete CFL violation and cell-`i` undershoot of `WENOZ5` for any `0 < ε ≤ 1 / 10 ^ 3`
and any Courant number `49 / 100 ≤ c` across `isolatedDiscontinuityProfile 0 (6 / 25) 1 i`. -/
theorem wenoZ5_violates_convectionBoundedness_of_pos_eps {ε c : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 10 ^ 3) (hc0 : 49 / 100 ≤ c) (i : ℤ) :
    advectionSchemeStep c (wenoZ5Recon ε)
        (isolatedDiscontinuityProfile 0 (6 / 25) 1 i) i < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (6 / 25) 1 i)
        (advectionSchemeStep c (wenoZ5Recon ε)
          (isolatedDiscontinuityProfile 0 (6 / 25) 1 i)) i := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 (6 / 25) 1 i
  obtain ⟨hφ, havg, hS0, hS1, hS2, hP0, hP1, hP2⟩ := iso_6_25_1_data i
  have hRi_gt : (24 / 49 + 1 / 1000 : ℝ) < wenoZ5Recon ε φ i := by
    rw [wenoZ5Recon_def, Fin.sum_univ_three]
    simp only [wenoZ5Weights_eq, wenoZ5RawWeight_def, wenoZ5Tau_def, weno5IdealWeights_zero,
      weno5IdealWeights_one, weno5IdealWeights_two]
    rw [hS0, hS1, hS2, hP0, hP1, hP2]
    have htau : |(24 / 125 : ℝ) - 722 / 375| = 26 / 15 := by norm_num
    simp_rw [htau]
    set D : ℝ :=
      (1 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (24 / 125 + ε)) ^ 2) +
        (6 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (1018 / 1875 + ε)) ^ 2) +
        (3 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (722 / 375 + ε)) ^ 2)
    set N : ℝ :=
      (1 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (24 / 125 + ε)) ^ 2) * (11 / 25) +
        (6 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (1018 / 1875 + ε)) ^ 2) * (8 / 15) +
        (3 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (722 / 375 + ε)) ^ 2) * (56 / 75)
    have hD : 0 < D := by positivity
    have hsum :
        ((1 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (24 / 125 + ε)) ^ 2)) / D * (11 / 25) +
          ((6 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (1018 / 1875 + ε)) ^ 2)) / D * (8 / 15) +
          ((3 / 10 : ℝ) * (1 + ((26 / 15 : ℝ) / (722 / 375 + ε)) ^ 2)) / D * (56 / 75) =
          N / D := by
      dsimp only [N]; ring
    rw [hsum, lt_div_iff₀ hD]
    have h1 : (24 / 125 + ε : ℝ) ≠ 0 := by positivity
    have h2 : (1018 / 1875 + ε : ℝ) ≠ 0 := by positivity
    have h3 : (722 / 375 + ε : ℝ) ≠ 0 := by positivity
    have hdiff :
        N - (24 / 49 + 1 / 1000 : ℝ) * D =
          ((95373255088578284 / 425827503204345703125 : ℝ) +
            (154318091259462568 / 1135540008544921875) * ε +
            (783652269115297 / 1009368896484375) * ε ^ 2 +
            (11410710092177 / 8074951171875) * ε ^ 3 +
            (7846151819 / 6152343750) * ε ^ 4 + (5939461 / 11484375) * ε ^ 5 +
            (4763 / 49000) * ε ^ 6) /
            ((24 / 125 + ε) ^ 2 * (1018 / 1875 + ε) ^ 2 * (722 / 375 + ε) ^ 2) := by
      dsimp only [N, D]; field_simp [h1, h2, h3]; ring
    have hpos : (0 : ℝ) <
        ((95373255088578284 / 425827503204345703125 : ℝ) +
          (154318091259462568 / 1135540008544921875) * ε +
          (783652269115297 / 1009368896484375) * ε ^ 2 +
          (11410710092177 / 8074951171875) * ε ^ 3 +
          (7846151819 / 6152343750) * ε ^ 4 + (5939461 / 11484375) * ε ^ 5 +
          (4763 / 49000) * ε ^ 6) /
          ((24 / 125 + ε) ^ 2 * (1018 / 1875 + ε) ^ 2 * (722 / 375 + ε) ^ 2) := by positivity
    linarith
  obtain ⟨hmS0, hmS1, hmS2, hmP0, hmP1, hmP2⟩ := iso_6_25_1_prev_data i
  have hRm_lt : wenoZ5Recon ε φ (i - 1) < (1 / 1000 : ℝ) := by
    rw [wenoZ5Recon_def, Fin.sum_univ_three]
    simp only [wenoZ5Weights_eq, wenoZ5RawWeight_def, wenoZ5Tau_def, weno5IdealWeights_zero,
      weno5IdealWeights_one, weno5IdealWeights_two]
    rw [hmS0, hmS1, hmS2, hmP0, hmP1, hmP2, zero_add, mul_zero, zero_add]
    have htaum : |(0 : ℝ) - 22 / 75| = 22 / 75 := by norm_num
    simp_rw [htaum]
    set Dm : ℝ :=
      (1 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / ε) ^ 2) +
        (6 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (48 / 625 + ε)) ^ 2) +
        (3 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (22 / 75 + ε)) ^ 2)
    set Nm : ℝ :=
      (6 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (48 / 625 + ε)) ^ 2) * (2 / 25) +
        (3 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (22 / 75 + ε)) ^ 2) * (1 / 30)
    have hDm : 0 < Dm := by positivity
    have hsum :
        ((6 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (48 / 625 + ε)) ^ 2)) / Dm * (2 / 25) +
          ((3 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (22 / 75 + ε)) ^ 2)) / Dm * (1 / 30) =
          Nm / Dm := by
      dsimp only [Nm]; ring
    rw [hsum, div_lt_iff₀ hDm]
    have hdiv1 : (22 / 75 : ℝ) / (48 / 625 + ε) ≤ (22 / 75 : ℝ) / (48 / 625) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have hdiv2 : (22 / 75 : ℝ) / (22 / 75 + ε) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have hsq1 : ((22 / 75 : ℝ) / (48 / 625 + ε)) ^ 2 ≤ ((22 / 75 : ℝ) / (48 / 625)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hdiv1 2
    have hsq2 : ((22 / 75 : ℝ) / (22 / 75 + ε)) ^ 2 ≤ 1 := by
      nlinarith [show (0 : ℝ) ≤ (22 / 75 : ℝ) / (22 / 75 + ε) by positivity]
    have hNm_le : Nm ≤ 1 := by dsimp only [Nm]; linarith
    have heps2 : ε ^ 2 ≤ (1 / 10 ^ 3 : ℝ) ^ 2 := pow_le_pow_left₀ hε.le hε1 2
    have hfrac_ge : (8000 : ℝ) ≤ (1 / 10 : ℝ) * ((22 / 75 : ℝ) ^ 2 / ε ^ 2) := by
      rw [mul_div_assoc', le_div_iff₀ (sq_pos_of_pos hε)]; nlinarith
    have hDm_gt : (8000 : ℝ) < Dm := by
      have h0 : (1 / 10 : ℝ) * ((22 / 75 : ℝ) ^ 2 / ε ^ 2) <
          (1 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / ε) ^ 2) := by
        rw [← div_pow]; linarith
      have hpos1 : 0 < (6 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (48 / 625 + ε)) ^ 2) := by positivity
      have hpos2 : 0 < (3 / 10 : ℝ) * (1 + ((22 / 75 : ℝ) / (22 / 75 + ε)) ^ 2) := by positivity
      dsimp only [Dm]; linarith
    linarith
  have hstep_lt : advectionSchemeStep c (wenoZ5Recon ε) φ i < 0 := by
    rw [advectionSchemeStep_def, advectionStep_def]
    dsimp only [φ]
    rw [isolatedDiscontinuityProfile_self 0 (6 / 25) 1 i]
    nlinarith
  refine ⟨hstep_lt, fun hcb ↦ ?_⟩
  have hnec := (convectionBoundedness_necessary_of_finiteStencil (by linarith)
    (hasFiniteStencil_wenoZ5Recon ε) (isConstantConsistent_wenoZ5Recon hε) hφ hcb).1
  have hval : (24 / 49 : ℝ) < normalisedInterfaceVal φ (wenoZ5Recon ε φ i) i := by
    rw [normalisedInterfaceVal_def]; dsimp only [φ]
    rw [isolatedDiscontinuityProfile_of_le 0 (6 / 25) 1 le_rfl,
      isolatedDiscontinuityProfile_of_ge 0 (6 / 25) 1 le_rfl, sub_zero, sub_zero, div_one]
    linarith
  have h1c : 1 / c ≤ (100 / 49 : ℝ) := by rw [div_le_iff₀ (by linarith)]; linarith
  rw [havg] at hnec; nlinarith

/-- Concrete discrete CFL violation and cell-`0` undershoot of `WENOJS5` (`ε = 1 / 10 ^ 6`) at
Courant number `c = 1 / 2` across `isolatedDiscontinuityProfile 0 (6 / 25) 1 0`. -/
theorem wenoJS5_cfl05_violates_convectionBoundedness :
    advectionSchemeStep (1 / 2) (wenoJS5Recon (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (6 / 25) 1 0) 0 < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (6 / 25) 1 0)
        (advectionSchemeStep (1 / 2) (wenoJS5Recon (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (6 / 25) 1 0)) 0 :=
  wenoJS5_violates_convectionBoundedness_of_pos_eps (by norm_num) (by norm_num) le_rfl 0

/-- Concrete discrete CFL violation and cell-`0` undershoot of `WENOZ5` (`ε = 1 / 10 ^ 6`) at
Courant number `c = 1 / 2` across `isolatedDiscontinuityProfile 0 (6 / 25) 1 0`. -/
theorem wenoZ5_cfl05_violates_convectionBoundedness :
    advectionSchemeStep (1 / 2) (wenoZ5Recon (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (6 / 25) 1 0) 0 < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (6 / 25) 1 0)
        (advectionSchemeStep (1 / 2) (wenoZ5Recon (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (6 / 25) 1 0)) 0 :=
  wenoZ5_violates_convectionBoundedness_of_pos_eps (by norm_num) (by norm_num) (by norm_num) 0

/-- Concrete discrete CFL violation and cell-`0` undershoot of `WENOZ5` (`ε = 1 / 10 ^ 6`) at
Courant number `c = 49 / 100` across `isolatedDiscontinuityProfile 0 (6 / 25) 1 0`. -/
theorem wenoZ5_cfl049_violates_convectionBoundedness :
    advectionSchemeStep (49 / 100) (wenoZ5Recon (1 / 10 ^ 6))
        (isolatedDiscontinuityProfile 0 (6 / 25) 1 0) 0 < 0 ∧
      ¬ SatisfiesConvectionBoundedness (isolatedDiscontinuityProfile 0 (6 / 25) 1 0)
        (advectionSchemeStep (49 / 100) (wenoZ5Recon (1 / 10 ^ 6))
          (isolatedDiscontinuityProfile 0 (6 / 25) 1 0)) 0 :=
  wenoZ5_violates_convectionBoundedness_of_pos_eps (by norm_num) (by norm_num) le_rfl 0

private noncomputable def wenoZ5SubJSCore (t : ℝ) : ℝ :=
  128 - 1680 * t + 9808 * t ^ 2 - 33429 * t ^ 3 + 73750 * t ^ 4 - 108315 * t ^ 5 + 103036 * t ^ 6
  - 57552 * t ^ 7 + 14016 * t ^ 8 + 414 * t ^ 9

private lemma wenoZ5SubJSCore_pos {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < wenoZ5SubJSCore t := by
  refine bernstein_pos (by norm_num)
    ![128, 312, 340, (1739 / 8), (941 / 8), (4181 / 32), (1981 / 16), (131 / 2), (273 / 16),
    (455 / 256)] (fun k ↦ by fin_cases k <;> norm_num) (fun t ↦ by
      dsimp only [wenoZ5SubJSCore]; simp only [Fin.sum_univ_succ, Fin.sum_univ_zero,
        Fin.val_zero, Fin.val_succ, Matrix.cons_val_zero, Matrix.cons_val_succ,
        zero_add, add_zero]; ring) ht

/-- Strict NVD ordering `wenoJS5NVD t < wenoZ5NVD t` for every `t ∈ Set.Ioo (0 : ℝ) (1 / 2)`. -/
theorem wenoJS5NVD_lt_wenoZ5NVD {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    wenoJS5NVD t < wenoZ5NVD t := by
  set φ : ℤ → ℝ := isolatedDiscontinuityProfile 0 t 1 0
  set S0 : ℝ := weno5Smoothness φ 0 0; set S1 : ℝ := weno5Smoothness φ 0 1
  set S2 : ℝ := weno5Smoothness φ 0 2; set P0 : ℝ := weno5StencilRecon φ 0 0
  set P1 : ℝ := weno5StencilRecon φ 0 1; set P2 : ℝ := weno5StencilRecon φ 0 2
  set τ : ℝ := wenoZ5Tau φ 0
  have hS0 : S0 = (10 / 3 : ℝ) * t ^ 2 := weno5Smoothness_unit_zero t
  have hS1 : S1 = (1 / 3 : ℝ) * (13 * t ^ 2 - 13 * t + 4) := weno5Smoothness_unit_one t
  have hS2 : S2 = (10 / 3 : ℝ) * (1 - t) ^ 2 := weno5Smoothness_unit_two t
  have hP0 : P0 = (11 / 6 : ℝ) * t := weno5StencilRecon_unit_zero t
  have hP1 : P1 = (5 / 6 : ℝ) * t + 1 / 3 := weno5StencilRecon_unit_one t
  have hP2 : P2 = (1 / 3 : ℝ) * t + 2 / 3 := weno5StencilRecon_unit_two t
  have hS0_pos : 0 < S0 := by rw [hS0]; have := ht.1; positivity
  have hS1_pos : 0 < S1 := by
    have : S1 = (13 / 3 : ℝ) * (t - 1 / 2) ^ 2 + 1 / 4 := by rw [hS1]; ring
    rw [this]; positivity
  have hS2_pos : 0 < S2 := by
    have h1t : 0 < 1 - t := sub_pos.mpr (by linarith [ht.2]); rw [hS2]; positivity
  let aJS : Fin 3 → ℝ := fun k ↦ wenoJSRawWeight 2 0 weno5IdealWeights (weno5Smoothness φ 0) k
  let aZ : Fin 3 → ℝ := fun k ↦ wenoZ5RawWeight 0 φ 0 k
  have haZ_eq : ∀ k : Fin 3, aZ k = (weno5Smoothness φ 0 k ^ 2 + τ ^ 2) * aJS k := fun k ↦ by
    have hk_ne : weno5Smoothness φ 0 k ≠ 0 := by
      rcases fin3_eq k with rfl | rfl | rfl
      · exact hS0_pos.ne'
      · exact hS1_pos.ne'
      · exact hS2_pos.ne'
    dsimp only [aZ, aJS]; rw [wenoZ5RawWeight_def, wenoJSRawWeight_def]; simp only [add_zero]
    field_simp [hk_ne]; rfl
  have haJS_pos : ∀ k : Fin 3, 0 < aJS k := fun k ↦ by
    dsimp only [aJS]; rw [wenoJSRawWeight_def, add_zero]
    rcases fin3_eq k with rfl | rfl | rfl
    · exact div_pos (weno5IdealWeights_pos 0) (sq_pos_of_pos hS0_pos)
    · exact div_pos (weno5IdealWeights_pos 1) (sq_pos_of_pos hS1_pos)
    · exact div_pos (weno5IdealWeights_pos 2) (sq_pos_of_pos hS2_pos)
  have hdenJS_pos : 0 < aJS 0 + aJS 1 + aJS 2 := by
    have := haJS_pos 0; have := haJS_pos 1; have := haJS_pos 2; positivity
  have hdenZ_pos : 0 < aZ 0 + aZ 1 + aZ 2 := by
    have h0 : 0 < aZ 0 := by rw [haZ_eq 0]; have := haJS_pos 0; positivity
    have h1 : 0 < aZ 1 := by rw [haZ_eq 1]; have := haJS_pos 1; positivity
    have h2 : 0 < aZ 2 := by rw [haZ_eq 2]; have := haJS_pos 2; positivity
    positivity
  have hJS_eq :
      wenoJS5NVD t = (aJS 0 * P0 + aJS 1 * P1 + aJS 2 * P2) / (aJS 0 + aJS 1 + aJS 2) := by
    rw [wenoJS5NVD_def, normalisedInterfaceVal_def,
      isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl,
      isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl, sub_zero, sub_zero, div_one,
      wenoJS5Recon_def, Fin.sum_univ_three]
    simp only [wenoJS5Weights_def, wenoJSWeight_def]; rw [Fin.sum_univ_three]
    dsimp only [aJS, P0, P1, P2]; ring
  have hZ_eq :
      wenoZ5NVD t = (aZ 0 * P0 + aZ 1 * P1 + aZ 2 * P2) / (aZ 0 + aZ 1 + aZ 2) := by
    rw [wenoZ5NVD_def, normalisedInterfaceVal_def,
      isolatedDiscontinuityProfile_of_le 0 t 1 le_rfl,
      isolatedDiscontinuityProfile_of_ge 0 t 1 le_rfl, sub_zero, sub_zero, div_one,
      wenoZ5Recon_def, Fin.sum_univ_three]
    simp only [wenoZ5Weights_def]; rw [Fin.sum_univ_three]
    dsimp only [aZ, P0, P1, P2]; ring
  rw [hJS_eq, hZ_eq, div_lt_div_iff₀ hdenJS_pos hdenZ_pos]
  have hpair :
      (aZ 0 * P0 + aZ 1 * P1 + aZ 2 * P2) * (aJS 0 + aJS 1 + aJS 2) -
        (aJS 0 * P0 + aJS 1 * P1 + aJS 2 * P2) * (aZ 0 + aZ 1 + aZ 2) =
        aJS 0 * aJS 1 * (S0 + S1) * (S0 - S1) * (P0 - P1) +
        aJS 1 * aJS 2 * (S1 + S2) * (S1 - S2) * (P1 - P2) +
        aJS 0 * aJS 2 * (S0 + S2) * (S0 - S2) * (P0 - P2) := by
    rw [haZ_eq 0, haZ_eq 1, haZ_eq 2]
    change ((((S0 ^ 2 + τ ^ 2) * aJS 0 * P0 + (S1 ^ 2 + τ ^ 2) * aJS 1 * P1 +
          (S2 ^ 2 + τ ^ 2) * aJS 2 * P2) * (aJS 0 + aJS 1 + aJS 2) -
        (aJS 0 * P0 + aJS 1 * P1 + aJS 2 * P2) *
          ((S0 ^ 2 + τ ^ 2) * aJS 0 + (S1 ^ 2 + τ ^ 2) * aJS 1 +
            (S2 ^ 2 + τ ^ 2) * aJS 2))) = _
    ring
  have hS01 : S0 - S1 = -(1 / 3 : ℝ) * (1 - 3 * t) * (4 - t) := by rw [hS0, hS1]; ring
  have hP01 : P0 - P1 = -(1 / 3 : ℝ) * (1 - 3 * t) := by rw [hP0, hP1]; ring
  have hS12 : S1 - S2 = (1 / 3 : ℝ) * (3 * t - 2) * (t + 3) := by rw [hS1, hS2]; ring
  have hP12 : P1 - P2 = (1 / 6 : ℝ) * (3 * t - 2) := by rw [hP1, hP2]; ring
  have hcore_eq :
      aJS 0 * aJS 1 * (S0 + S1) * (S0 - S1) * (P0 - P1) +
        aJS 1 * aJS 2 * (S1 + S2) * (S1 - S2) * (P1 - P2) +
        aJS 0 * aJS 2 * (S0 + S2) * (S0 - S2) * (P0 - P2) =
        (1 / 162 : ℝ) * wenoZ5SubJSCore t / (S0 ^ 2 * S1 ^ 2 * S2 ^ 2) := by
    rw [hS01, hP01, hS12, hP12]; dsimp only [aJS, wenoZ5SubJSCore]
    rw [wenoJSRawWeight_def, wenoJSRawWeight_def, wenoJSRawWeight_def, add_zero, add_zero, add_zero,
      weno5IdealWeights_zero, weno5IdealWeights_one, weno5IdealWeights_two]
    change ((1 / 10 : ℝ) / S0 ^ 2) * ((6 / 10 : ℝ) / S1 ^ 2) * (S0 + S1) *
          (-(1 / 3 : ℝ) * (1 - 3 * t) * (4 - t)) * (-(1 / 3 : ℝ) * (1 - 3 * t)) +
        ((6 / 10 : ℝ) / S1 ^ 2) * ((3 / 10 : ℝ) / S2 ^ 2) * (S1 + S2) *
          ((1 / 3 : ℝ) * (3 * t - 2) * (t + 3)) * ((1 / 6 : ℝ) * (3 * t - 2)) +
        ((1 / 10 : ℝ) / S0 ^ 2) * ((3 / 10 : ℝ) / S2 ^ 2) * (S0 + S2) * (S0 - S2) * (P0 - P2) = _
    field_simp [hS0_pos.ne', hS1_pos.ne', hS2_pos.ne']
    rw [hS0, hS1, hS2, hP0, hP2]; ring
  have hcore_pos : 0 < wenoZ5SubJSCore t := wenoZ5SubJSCore_pos ⟨ht.1.le, ht.2.le⟩
  have hdiff_pos : 0 < (1 / 162 : ℝ) * wenoZ5SubJSCore t / (S0 ^ 2 * S1 ^ 2 * S2 ^ 2) := by
    positivity
  linarith

/-- `WENOZ5` requires a strictly stricter CFL condition than `WENOJS5`:
1. Every Courant number `0 < c` for which `wenoZ5NVD t ≤ (1 / c) * t` on `(0, 1)` strictly
   satisfies `wenoJS5NVD t ≤ (1 / c) * t` on `(0, 1)` (and `c < 1 / 2`);
2. At `c = 49 / 100`, `WENOJS5` satisfies `wenoJS5NVD t ≤ (1 / (49 / 100 : ℝ)) * t` on `(0, 1)`
   whereas `WENOZ5` violates it at `t = 6 / 25`. -/
theorem wenoZ5_stricter_cfl_than_wenoJS5 :
    (∀ c : ℝ, 0 < c → (∀ t ∈ Set.Ioo (0 : ℝ) 1, wenoZ5NVD t ≤ (1 / c) * t) →
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, wenoJS5NVD t ≤ (1 / c) * t) ∧ c < 1 / 2) ∧
    ((∀ t ∈ Set.Ioo (0 : ℝ) 1, wenoJS5NVD t ≤ (1 / (49 / 100 : ℝ)) * t) ∧
      (1 / (49 / 100 : ℝ)) * (6 / 25) < wenoZ5NVD (6 / 25)) := by
  refine ⟨?_, ⟨fun _ ht ↦ wenoJS5NVD_cfl049 ht, wenoZ5NVD_cfl049_violated⟩⟩
  intro c hc hZ
  have hZ6 : wenoZ5NVD (6 / 25) ≤ (1 / c) * (6 / 25) := hZ (6 / 25) (by norm_num)
  have hviol := wenoZ5NVD_cfl049_violated
  have h1c_lt : (1 / (49 / 100 : ℝ)) < 1 / c := by
    have : (1 / (49 / 100 : ℝ)) * (6 / 25) < (1 / c) * (6 / 25) := lt_of_lt_of_le hviol hZ6
    nlinarith
  have hc_lt_half : c < 1 / 2 := by rw [lt_div_iff₀ hc] at h1c_lt; linarith
  exact ⟨fun t ht ↦ (wenoJS5NVD_cfl049 ht).trans
    (mul_le_mul_of_nonneg_right h1c_lt.le ht.1.le), hc_lt_half⟩

end NVDBoundednessAndComparison

end Papers.arxiv_2411_06152

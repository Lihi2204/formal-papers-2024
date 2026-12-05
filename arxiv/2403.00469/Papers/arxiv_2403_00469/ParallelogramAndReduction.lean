module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dávid Tóth, "On an estimate on Götzky's
   domain", arXiv:2403.00469, https://arxiv.org/abs/2403.00469. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_00469.HilbertModularDomain
public import Papers.arxiv_2403_00469.EndpointEstimates
public import Papers.arxiv_2403_00469.MiddleIntervals

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Fundamental Parallelograms, Ratio Reduction, and Preliminary Height Bounds

This module formalizes the fundamental parallelograms $P_{a,d}^{s_1,s_2}$, the scaling
transformations $T_n : \mathbb{H}^2 \to \mathbb{H}^2$ reducing the imaginary-part ratio
$c = y_2 / y_1$ to the compact interval $[\varepsilon_d^{-1}, \varepsilon_d]$, and the
preliminary height lower bounds of Götzky and Gundlach for $d = 5$ and $d = 2$ from Dávid
Tóth's paper *"On an estimate on Götzky's domain"* (`arXiv:2403.00469`, Sections 2.1 and 2.3),
proved in Lean under standard Lean axioms.

## Main declarations

- `gotzkyParallelogram`, `mem_gotzkyParallelogram_iff`: the parallelogram $P_{a,d}^{s_1,s_2}$
  in $\mathbb{H}^2$.
- `exists_pslTransInt_mem_gotzkyParallelogram`, `exists_ringOfIntegers_mem_gotzkyParallelogram`:
  every point in $\mathbb{H}^2$ translates by $\mathcal{O}_K$ into $P_{a,d}^{y_1,y_2}$.
- `fundUnitConjReal`, `scaleMapT`, `mem_image_scaleMapT_gotzkyParallelogram`,
  `exists_pslTransInt_mem_image_scaleMapT`, `reduction_to_fundamental_ratio_strip`: the scaling
  maps $T_n$, characterization of $T_n P_{a,d}^{s_1,s_2}$, and reduction of $c = y_2 / y_1$ to
  $[\varepsilon_d^{-1}, \varepsilon_d]$.
- `parallelogram_x1x2_sq_le`, `parallelogram_quad_coeff_le`, `gotzky_lemma_five`,
  `gotzky_lemma_two`, `gotzky_lemma`: separate bounds on $x_1^2 x_2^2$ and
  $x_1^2 c + x_2^2 c^{-1}$ on $P_{a,d}$ with $a = (c^2 - 1)/(c^2 + 1)$, yielding Götzky's and
  Gundlach's lower bounds $y_1 y_2 \ge (-9 + \sqrt{312})/16 > 0.54$ for $d = 5$ and
  $y_1 y_2 \ge (-3 + \sqrt{21})/4 > 0.3956$ for $d = 2$.

## Source correspondence

- Section 2.1 (`2_1_main_result.tex`): Lemma `\ref{Gotzky_lemma}` and the parallelogram
  $P_{a,d}^{s_1,s_2}$.
- Section 2.3 (`2_3_restriction_of_c.tex`): the transformations $T_n$, shifted parallelograms
  $T_n P_{a,d}^{s_1,s_2}$, and reduction to $c \in [\varepsilon_d^{-1}, \varepsilon_d]$.
-/

@[expose] public section

noncomputable section

open Set UpperHalfPlane NumberField

namespace Papers.arxiv_2403_00469

/-! ### Fundamental parallelograms and lattice shifting -/

/-- The closed parallelogram $P_{a,d}^{s_1,s_2} \subset \mathbb{H}^2$ on the horocycle slice
$y_1 = s_1, y_2 = s_2$. -/
def gotzkyParallelogram (a : ℝ) (d : ℤ) (s₁ s₂ : ℝ) : Set (Fin 2 → ℍ) :=
  {z | (z 0).im = s₁ ∧ (z 1).im = s₂ ∧
    ((z 0).re, (z 1).re) ∈ parallelogramPlane a (fieldDiscrReal d)}

/-- Membership characterization for `gotzkyParallelogram`. -/
theorem mem_gotzkyParallelogram_iff (a : ℝ) (d : ℤ) (s₁ s₂ : ℝ) (z : Fin 2 → ℍ) :
    z ∈ gotzkyParallelogram a d s₁ s₂ ↔
      (z 0).im = s₁ ∧ (z 1).im = s₂ ∧
        ((z 0).re, (z 1).re) ∈ parallelogramPlane a (fieldDiscrReal d) :=
  Iff.rfl

private lemma exists_int_shift_into_half_interval {L : ℝ} (hL : 0 < L) (x : ℝ) :
    ∃ m : ℤ, -L / 2 ≤ x + (m : ℝ) * L ∧ x + (m : ℝ) * L ≤ L / 2 := by
  let k : ℤ := ⌊x / L + 1 / 2⌋
  have hle : (k : ℝ) ≤ x / L + 1 / 2 := Int.floor_le _
  have hlt : x / L + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 := mul_le_mul_of_nonneg_right hle hL.le
  have h2 := mul_lt_mul_of_pos_right hlt hL
  rw [add_mul, div_mul_cancel₀ _ hL.ne'] at h1 h2
  have hhalf : (1 / 2 : ℝ) * L = L / 2 := by ring
  refine ⟨-k, ?_, ?_⟩
  · push_cast; linarith
  · push_cast; linarith

/-- Every point `z ∈ ℍ²` translates by an element of `N_d` into `gotzkyParallelogram`. -/
theorem exists_pslTransInt_mem_gotzkyParallelogram {d : ℤ} (hd : 1 < d) (a : ℝ) (z : Fin 2 → ℍ) :
    ∃ n m : ℤ, pslTransInt d n m • z ∈ gotzkyParallelogram a d (z 0).im (z 1).im := by
  have hd0 : (0 : ℤ) ≤ d := by omega
  have hdisc_pos : 0 < √(fieldDiscrReal d) :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (fieldDiscrReal_ge_one (by omega)))
  obtain ⟨m, hm1, hm2⟩ := exists_int_shift_into_half_interval hdisc_pos ((z 0).re - (z 1).re)
  let S : ℝ := (1 + a) * ((z 0).re + (m : ℝ) * alphaReal d) +
    (1 - a) * ((z 1).re + (m : ℝ) * alphaConjReal d)
  obtain ⟨n, hn1, hn2⟩ := exists_int_shift_into_half_interval (by norm_num : (0 : ℝ) < 2) S
  refine ⟨n, m, im_pslTransInt_smul d n m z 0, im_pslTransInt_smul d n m z 1, ?_⟩
  rw [parallelogramPlane_def, re_pslTransInt_smul_zero, re_pslTransInt_smul_one]
  have hdiff :
      ((z 0).re + (n : ℝ) + (m : ℝ) * alphaReal d) -
        ((z 1).re + (n : ℝ) + (m : ℝ) * alphaConjReal d) =
      ((z 0).re - (z 1).re) + (m : ℝ) * √(fieldDiscrReal d) := by
    rw [← alphaReal_sub_alphaConjReal hd0]
    ring
  have hlin :
      (1 + a) * ((z 0).re + (n : ℝ) + (m : ℝ) * alphaReal d) +
        (1 - a) * ((z 1).re + (n : ℝ) + (m : ℝ) * alphaConjReal d) =
      S + (n : ℝ) * 2 := by
    dsimp [S]
    ring
  rw [hdiff, hlin]
  refine ⟨hm1, hm2, by linarith, by linarith⟩

/-- Reformulation of lattice translation into `parallelogramPlane` using `ν ∈ 𝓞 (ℚ(√d))`. -/
theorem exists_ringOfIntegers_mem_parallelogramPlane {d : ℤ} [Fact (¬ IsSquare d)]
    (hd : 1 < d) (a : ℝ) (z : Fin 2 → ℍ) :
    ∃ ν : 𝓞 (QuadField d),
      ((z 0).re + quadEmb₁ d (by omega) (ν : QuadField d),
        (z 1).re + quadEmb₂ d (by omega) (ν : QuadField d)) ∈
        parallelogramPlane a (fieldDiscrReal d) := by
  obtain ⟨n, m, _, _, hp⟩ := exists_pslTransInt_mem_gotzkyParallelogram hd a z
  obtain ⟨ν, h1, h2⟩ := exists_ringOfIntegers_of_int_coords (d := d) (by omega) n m
  refine ⟨ν, ?_⟩
  rw [re_pslTransInt_smul_zero, re_pslTransInt_smul_one] at hp
  have heq1 : (z 0).re + quadEmb₁ d (by omega) (ν : QuadField d) =
      (z 0).re + (n : ℝ) + (m : ℝ) * alphaReal d := by linarith
  have heq2 : (z 1).re + quadEmb₂ d (by omega) (ν : QuadField d) =
      (z 1).re + (n : ℝ) + (m : ℝ) * alphaConjReal d := by linarith
  rwa [heq1, heq2]

/-! ### Scaling maps `T_n` and reduction of `c = y₂ / y₁` to `[ε_d⁻¹, ε_d]` -/

/-- The conjugate real embedding `ε_d'` of the fundamental unit `ε_d` for squarefree `d > 1`, and
`1` otherwise. -/
def fundUnitConjReal (d : ℤ) : ℝ := by
  classical
  exact if h : 1 < d ∧ Squarefree d then
    let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one h.1 h.2⟩
    quadEmb₂ d (by omega) ((fundUnitInt h.1 h.2 : 𝓞 (QuadField d)) : QuadField d)
  else 1

/-- For `d = 5`, `fundUnitConjReal 5 = Real.goldenConj`. -/
@[simp] theorem fundUnitConjReal_five : fundUnitConjReal 5 = Real.goldenConj := by
  classical
  have h5 : (1 : ℤ) < 5 ∧ Squarefree (5 : ℤ) :=
    ⟨by norm_num, Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree⟩
  simp only [fundUnitConjReal, h5]
  exact quadEmb₂_fundUnitInt_five

/-- Norm relation `|ε_d * ε_d'| = 1` for squarefree `d > 1`. -/
theorem abs_fundUnitReal_mul_fundUnitConjReal {d : ℤ} (hd : 1 < d) (hsf : Squarefree d) :
    |fundUnitReal d * fundUnitConjReal d| = 1 := by
  classical
  have h : 1 < d ∧ Squarefree d := ⟨hd, hsf⟩
  let _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one hd hsf⟩
  have h1 : fundUnitReal d =
      quadEmb₁ d (by omega) ((fundUnitInt hd hsf : 𝓞 (QuadField d)) : QuadField d) :=
    (quadEmb₁_fundUnitInt hd hsf).symm
  have h2 : fundUnitConjReal d =
      quadEmb₂ d (by omega) ((fundUnitInt hd hsf : 𝓞 (QuadField d)) : QuadField d) := by
    rw [fundUnitConjReal]; split_ifs; rfl
  rw [h1, h2, quadEmb₁_mul_quadEmb₂]
  have hnorm : QuadraticAlgebra.norm ((fundUnitInt hd hsf : 𝓞 (QuadField d)) : QuadField d) =
      Algebra.norm ℚ ((fundUnitInt hd hsf : 𝓞 (QuadField d)) : QuadField d) := by
    rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]; rfl
  rw [hnorm, ← NumberField.RingOfIntegers.coe_norm ℚ, ← Rat.cast_abs,
    NumberField.isUnit_iff_norm.mp (fundUnitInt hd hsf).isUnit, Rat.cast_one]

/-- Identity `|ε_d' ^ n| = ε_d ^ (-n)` for squarefree `d > 1` and `n : ℤ`. -/
theorem abs_fundUnitConjReal_zpow {d : ℤ} (hd : 1 < d) (hsf : Squarefree d) (n : ℤ) :
    |fundUnitConjReal d ^ n| = fundUnitReal d ^ (-n) := by
  have hε_pos := fundUnitReal_pos d
  have hmul := abs_fundUnitReal_mul_fundUnitConjReal hd hsf
  rw [abs_mul, abs_of_pos hε_pos] at hmul
  have habs : |fundUnitConjReal d| = (fundUnitReal d)⁻¹ := eq_inv_of_mul_eq_one_right hmul
  rw [abs_zpow, habs, inv_zpow', zpow_neg]

/-- The scaling transformation
$T_n : (z_1, z_2) \mapsto (\varepsilon_d^n x_1 + i \varepsilon_d^n y_1,
(\varepsilon_d^n)' x_2 + i \varepsilon_d^{-n} y_2)$ on $\mathbb{H}^2$. -/
def scaleMapT (d n : ℤ) (z : Fin 2 → ℍ) : Fin 2 → ℍ :=
  ![⟨⟨fundUnitReal d ^ n * (z 0).re, fundUnitReal d ^ n * (z 0).im⟩,
      mul_pos (zpow_pos (fundUnitReal_pos d) n) (z 0).im_pos⟩,
    ⟨⟨fundUnitConjReal d ^ n * (z 1).re, fundUnitReal d ^ (-n) * (z 1).im⟩,
      mul_pos (zpow_pos (fundUnitReal_pos d) (-n)) (z 1).im_pos⟩]

@[simp] theorem re_scaleMapT_zero (d n : ℤ) (z : Fin 2 → ℍ) :
    (scaleMapT d n z 0).re = fundUnitReal d ^ n * (z 0).re := rfl
@[simp] theorem im_scaleMapT_zero (d n : ℤ) (z : Fin 2 → ℍ) :
    (scaleMapT d n z 0).im = fundUnitReal d ^ n * (z 0).im := rfl
@[simp] theorem re_scaleMapT_one (d n : ℤ) (z : Fin 2 → ℍ) :
    (scaleMapT d n z 1).re = fundUnitConjReal d ^ n * (z 1).re := rfl
@[simp] theorem im_scaleMapT_one (d n : ℤ) (z : Fin 2 → ℍ) :
    (scaleMapT d n z 1).im = fundUnitReal d ^ (-n) * (z 1).im := rfl

/-- `scaleMapT d n` preserves the height `y₁ * y₂`. -/
@[simp] theorem pointHeight_scaleMapT (d n : ℤ) (z : Fin 2 → ℍ) :
    pointHeight (scaleMapT d n z) = pointHeight z := by
  rw [pointHeight_def, pointHeight_def]
  simp only [im_scaleMapT_zero, im_scaleMapT_one, zpow_neg]
  rw [mul_mul_mul_comm, mul_inv_cancel₀ (zpow_ne_zero n (fundUnitReal_pos d).ne'), one_mul]

/-- `scaleMapT d n` scales the imaginary-part ratio `y₂ / y₁` by `ε_d ^ (-(2 * n))`. -/
@[simp] theorem imRatio_scaleMapT (d n : ℤ) (z : Fin 2 → ℍ) :
    imRatio (scaleMapT d n z) = fundUnitReal d ^ (-(2 * n)) * imRatio z := by
  rw [imRatio_def, imRatio_def]
  simp only [im_scaleMapT_zero, im_scaleMapT_one]
  rw [div_eq_mul_inv, div_eq_mul_inv ((z 1).im), mul_inv, mul_assoc, mul_left_comm (z 1).im,
    ← mul_assoc, ← zpow_neg, ← zpow_add₀ (fundUnitReal_pos d).ne',
    show -n + -n = -(2 * n) by ring]

/-- `scaleMapT d n` preserves `|z₁ z₂|²` for squarefree `d > 1`. -/
@[simp] theorem prodNormSq_scaleMapT {d : ℤ} (hd : 1 < d) (hsf : Squarefree d)
    (n : ℤ) (z : Fin 2 → ℍ) :
    prodNormSq (scaleMapT d n z) = prodNormSq z := by
  rw [prodNormSq_eq_re_im, prodNormSq_eq_re_im]
  simp only [re_scaleMapT_zero, im_scaleMapT_zero, re_scaleMapT_one, im_scaleMapT_one]
  have habs : |fundUnitConjReal d ^ n| = fundUnitReal d ^ (-n) :=
    abs_fundUnitConjReal_zpow hd hsf n
  have hsq : (fundUnitConjReal d ^ n) ^ 2 = (fundUnitReal d ^ (-n)) ^ 2 := by
    rw [← sq_abs, habs]
  have hε_ne : fundUnitReal d ≠ 0 := (fundUnitReal_pos d).ne'
  have hc1 : (fundUnitReal d ^ n * (z 0).re) ^ 2 * (fundUnitConjReal d ^ n * (z 1).re) ^ 2 =
      (z 0).re ^ 2 * (z 1).re ^ 2 := by
    calc
      (fundUnitReal d ^ n * (z 0).re) ^ 2 * (fundUnitConjReal d ^ n * (z 1).re) ^ 2
          = ((fundUnitReal d ^ n) ^ 2 * (fundUnitConjReal d ^ n) ^ 2) *
              ((z 0).re ^ 2 * (z 1).re ^ 2) := by ring
      _ = ((fundUnitReal d ^ n * fundUnitReal d ^ (-n)) ^ 2) *
              ((z 0).re ^ 2 * (z 1).re ^ 2) := by rw [hsq]; ring
      _ = (z 0).re ^ 2 * (z 1).re ^ 2 := by
              rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero n hε_ne)]; ring
  have hc2 : (fundUnitReal d ^ n * (z 0).re) ^ 2 * (fundUnitReal d ^ (-n) * (z 1).im) ^ 2 =
      (z 0).re ^ 2 * (z 1).im ^ 2 := by
    calc
      (fundUnitReal d ^ n * (z 0).re) ^ 2 * (fundUnitReal d ^ (-n) * (z 1).im) ^ 2
          = ((fundUnitReal d ^ n * fundUnitReal d ^ (-n)) ^ 2) *
              ((z 0).re ^ 2 * (z 1).im ^ 2) := by ring
      _ = (z 0).re ^ 2 * (z 1).im ^ 2 := by
              rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero n hε_ne)]; ring
  have hc3 : (fundUnitConjReal d ^ n * (z 1).re) ^ 2 * (fundUnitReal d ^ n * (z 0).im) ^ 2 =
      (z 1).re ^ 2 * (z 0).im ^ 2 := by
    calc
      (fundUnitConjReal d ^ n * (z 1).re) ^ 2 * (fundUnitReal d ^ n * (z 0).im) ^ 2
          = ((fundUnitReal d ^ n) ^ 2 * (fundUnitConjReal d ^ n) ^ 2) *
              ((z 1).re ^ 2 * (z 0).im ^ 2) := by ring
      _ = ((fundUnitReal d ^ n * fundUnitReal d ^ (-n)) ^ 2) *
              ((z 1).re ^ 2 * (z 0).im ^ 2) := by rw [hsq]; ring
      _ = (z 1).re ^ 2 * (z 0).im ^ 2 := by
              rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero n hε_ne)]; ring
  have hc4 : (fundUnitReal d ^ n * (z 0).im) ^ 2 * (fundUnitReal d ^ (-n) * (z 1).im) ^ 2 =
      (z 0).im ^ 2 * (z 1).im ^ 2 := by
    calc
      (fundUnitReal d ^ n * (z 0).im) ^ 2 * (fundUnitReal d ^ (-n) * (z 1).im) ^ 2
          = ((fundUnitReal d ^ n * fundUnitReal d ^ (-n)) ^ 2) *
              ((z 0).im ^ 2 * (z 1).im ^ 2) := by ring
      _ = (z 0).im ^ 2 * (z 1).im ^ 2 := by
              rw [zpow_neg, mul_inv_cancel₀ (zpow_ne_zero n hε_ne)]; ring
  linarith [hc1, hc2, hc3, hc4]

/-- `scaleMapT d (-n)` is the right inverse of `scaleMapT d n` when `d > 1` is squarefree. -/
theorem scaleMapT_scaleMapT_neg {d : ℤ} (hd : 1 < d) (hsf : Squarefree d)
    (n : ℤ) (z : Fin 2 → ℍ) :
    scaleMapT d n (scaleMapT d (-n) z) = z := by
  have hε_ne : fundUnitReal d ≠ 0 := (fundUnitReal_pos d).ne'
  have hc_ne : fundUnitConjReal d ≠ 0 := by
    intro h0
    have hmul := abs_fundUnitReal_mul_fundUnitConjReal hd hsf
    simp [h0] at hmul
  ext i
  · revert i
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · apply Complex.ext
      · simp only [UpperHalfPlane.coe_re, re_scaleMapT_zero, zpow_neg, ← mul_assoc,
          mul_inv_cancel₀ (zpow_ne_zero n hε_ne), one_mul]
      · simp only [UpperHalfPlane.coe_im, im_scaleMapT_zero, zpow_neg, ← mul_assoc,
          mul_inv_cancel₀ (zpow_ne_zero n hε_ne), one_mul]
    · apply Complex.ext
      · simp only [UpperHalfPlane.coe_re, re_scaleMapT_one, zpow_neg, ← mul_assoc,
          mul_inv_cancel₀ (zpow_ne_zero n hc_ne), one_mul]
      · simp only [UpperHalfPlane.coe_im, im_scaleMapT_one, neg_neg, zpow_neg, ← mul_assoc,
          inv_mul_cancel₀ (zpow_ne_zero n hε_ne), one_mul]

/-- `scaleMapT d (-n)` is the left inverse of `scaleMapT d n` when `d > 1` is squarefree. -/
theorem scaleMapT_neg_scaleMapT {d : ℤ} (hd : 1 < d) (hsf : Squarefree d)
    (n : ℤ) (z : Fin 2 → ℍ) :
    scaleMapT d (-n) (scaleMapT d n z) = z := by
  simpa using scaleMapT_scaleMapT_neg hd hsf (-n) z

/-- Explicit characterization of the image $T_n P_{a,d}^{s_1,s_2}$ (Section 2.3). -/
theorem mem_image_scaleMapT_gotzkyParallelogram {d : ℤ} (hd : 1 < d) (hsf : Squarefree d)
    (a s₁ s₂ : ℝ) (n : ℤ) (z : Fin 2 → ℍ) :
    z ∈ scaleMapT d n '' gotzkyParallelogram a d s₁ s₂ ↔
      (z 0).im = fundUnitReal d ^ n * s₁ ∧
        (z 1).im = fundUnitReal d ^ (-n) * s₂ ∧
        (fundUnitReal d ^ (-n) * (z 0).re, fundUnitConjReal d ^ (-n) * (z 1).re) ∈
          parallelogramPlane a (fieldDiscrReal d) := by
  constructor
  · rintro ⟨w, hw, rfl⟩
    have hε_ne : fundUnitReal d ≠ 0 := (fundUnitReal_pos d).ne'
    have hc_ne : fundUnitConjReal d ≠ 0 := by
      intro h0; have h := abs_fundUnitReal_mul_fundUnitConjReal hd hsf; simp [h0] at h
    rcases hw with ⟨hy1, hy2, hp⟩
    refine ⟨by simp [hy1], by simp [hy2], ?_⟩
    simp only [re_scaleMapT_zero, re_scaleMapT_one, zpow_neg, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero n hε_ne), inv_mul_cancel₀ (zpow_ne_zero n hc_ne), one_mul]
    exact hp
  · rintro ⟨hy1, hy2, hp⟩
    refine ⟨scaleMapT d (-n) z, ?_, scaleMapT_scaleMapT_neg hd hsf n z⟩
    have hε_ne : fundUnitReal d ≠ 0 := (fundUnitReal_pos d).ne'
    refine ⟨?_, ?_, hp⟩
    · simp only [im_scaleMapT_zero, hy1, zpow_neg, ← mul_assoc,
        inv_mul_cancel₀ (zpow_ne_zero n hε_ne), one_mul]
    · simp only [im_scaleMapT_one, hy2, neg_neg, zpow_neg, ← mul_assoc,
        mul_inv_cancel₀ (zpow_ne_zero n hε_ne), one_mul]

/-- Every point `z ∈ ℍ²` translates by `N_d` into $T_n P_{a,d}^{\varepsilon_d^{-n} y_1,
\varepsilon_d^n y_2}$. -/
theorem exists_pslTransInt_mem_image_scaleMapT {d : ℤ} (hd : 1 < d) (hsf : Squarefree d)
    (a : ℝ) (n : ℤ) (z : Fin 2 → ℍ) :
    ∃ p q : ℤ,
      pslTransInt d p q • z ∈
        scaleMapT d n ''
          gotzkyParallelogram a d (fundUnitReal d ^ (-n) * (z 0).im)
            (fundUnitReal d ^ n * (z 1).im) := by
  classical
  have _ : Fact (¬ IsSquare d) := ⟨not_isSquare_of_squarefree_gt_one hd hsf⟩
  have h : 1 < d ∧ Squarefree d := ⟨hd, hsf⟩
  obtain ⟨μ, hμ⟩ := exists_ringOfIntegers_mem_parallelogramPlane hd a (scaleMapT d (-n) z)
  let u : (𝓞 (QuadField d))ˣ := fundUnitInt hd hsf ^ (-n)
  let ν : 𝓞 (QuadField d) := ((u⁻¹ : (𝓞 (QuadField d))ˣ) : 𝓞 (QuadField d)) * μ
  obtain ⟨⟨p, q⟩, ⟨hpq1, hpq2⟩, -⟩ := existsUnique_int_coords_of_mem_ringOfIntegers hd hsf ν
  refine ⟨p, q, ?_⟩
  rw [mem_image_scaleMapT_gotzkyParallelogram hd hsf]
  have hε_ne : fundUnitReal d ≠ 0 := (fundUnitReal_pos d).ne'
  refine ⟨?_, ?_, ?_⟩
  · simp only [im_pslTransInt_smul, zpow_neg, ← mul_assoc,
      mul_inv_cancel₀ (zpow_ne_zero n hε_ne), one_mul]
  · simp only [im_pslTransInt_smul, zpow_neg, ← mul_assoc,
      inv_mul_cancel₀ (zpow_ne_zero n hε_ne), one_mul]
  · have hval : ((u : 𝓞 (QuadField d)) : QuadField d) =
        ((fundUnitInt hd hsf : 𝓞 (QuadField d)) : QuadField d) ^ (-n) := by
      dsimp [u]
      exact NumberField.Units.coe_zpow (fundUnitInt hd hsf) (-n)
    have hu1 : quadEmb₁ d (by omega) ((u : 𝓞 (QuadField d)) : QuadField d) =
        fundUnitReal d ^ (-n) := by
      rw [hval, map_zpow₀, quadEmb₁_fundUnitInt hd hsf]
    have hu2 : quadEmb₂ d (by omega) ((u : 𝓞 (QuadField d)) : QuadField d) =
        fundUnitConjReal d ^ (-n) := by
      have hc : fundUnitConjReal d =
          quadEmb₂ d (by omega) ((fundUnitInt hd hsf : 𝓞 (QuadField d)) : QuadField d) := by
        rw [fundUnitConjReal]; split_ifs; rfl
      rw [hval, map_zpow₀, hc]
    have hmul_ν : (u : 𝓞 (QuadField d)) * ν = μ := by
      dsimp [ν]
      exact Units.mul_inv_cancel_left u μ
    have hcoe_mul : ((u : 𝓞 (QuadField d)) : QuadField d) * (ν : QuadField d) =
        (μ : QuadField d) :=
      congrArg (fun x : 𝓞 (QuadField d) ↦ (x : QuadField d)) hmul_ν
    have hν1 : (p : ℝ) + (q : ℝ) * alphaReal d =
        quadEmb₁ d (by omega) (ν : QuadField d) := hpq1.symm
    have hν2 : (p : ℝ) + (q : ℝ) * alphaConjReal d =
        quadEmb₂ d (by omega) (ν : QuadField d) := hpq2.symm
    have h1 : fundUnitReal d ^ (-n) * ((pslTransInt d p q • z) 0).re =
        (scaleMapT d (-n) z 0).re + quadEmb₁ d (by omega) (μ : QuadField d) := by
      rw [re_pslTransInt_smul_zero, re_scaleMapT_zero, add_assoc, hν1, mul_add, ← hu1,
        ← map_mul, hcoe_mul]
    have h2 : fundUnitConjReal d ^ (-n) * ((pslTransInt d p q • z) 1).re =
        (scaleMapT d (-n) z 1).re + quadEmb₂ d (by omega) (μ : QuadField d) := by
      rw [re_pslTransInt_smul_one, re_scaleMapT_one, add_assoc, hν2, mul_add, ← hu2,
        ← map_mul, hcoe_mul]
    rw [h1, h2]
    exact hμ

/-- For any `ε > 1` and `c > 0`, there exists `k : ℤ` with `ε ^ (-(2 * k)) * c ∈ [ε⁻¹, ε]`. -/
theorem exists_zpow_imRatio_mem_Icc {ε c : ℝ} (hε : 1 < ε) (hc : 0 < c) :
    ∃ k : ℤ, ε ^ (-(2 * k)) * c ∈ Icc ε⁻¹ ε := by
  have hε_pos : 0 < ε := lt_trans zero_lt_one hε
  have hlog : 0 < Real.log ε := Real.log_pos hε
  let k : ℤ := ⌊(Real.log c / Real.log ε + 1) / 2⌋
  have hfk : (k : ℝ) ≤ (Real.log c / Real.log ε + 1) / 2 := Int.floor_le _
  have hfk' : (Real.log c / Real.log ε + 1) / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hexp_eq : ε ^ (-(2 * k)) * c = Real.exp (-(2 * (k : ℝ)) * Real.log ε + Real.log c) := by
    rw [← Real.rpow_intCast, Real.rpow_def_of_pos hε_pos]
    conv_lhs => rw [← Real.exp_log hc]
    rw [← Real.exp_add]
    congr 1; push_cast; ring
  refine ⟨k, ?_, ?_⟩
  · rw [hexp_eq, ← Real.rpow_neg_one, Real.rpow_def_of_pos hε_pos, Real.exp_le_exp]
    have h1 := mul_le_mul_of_nonneg_right (by linarith : 2 * (k : ℝ) ≤ Real.log c / Real.log ε + 1)
      hlog.le
    rw [add_mul, div_mul_cancel₀ _ hlog.ne'] at h1
    linarith
  · rw [hexp_eq]
    conv_rhs => rw [← Real.exp_log hε_pos]
    rw [Real.exp_le_exp]
    have h1 := mul_lt_mul_of_pos_right
      (by linarith : Real.log c / Real.log ε + 1 < 2 * ((k : ℝ) + 1)) hlog
    rw [add_mul, div_mul_cancel₀ _ hlog.ne'] at h1
    linarith

/-- Master Section 2.3 reduction: for any squarefree `d > 1` and `z ∈ S_d ∩ T`, there exists
`k : ℤ` such that the scaled heights `y₁' = ε_d^k * (z 0).im` and `y₂' = ε_d^(-k) * (z 1).im`
satisfy `0 < y₁'`, `0 < y₂'`, `y₁' * y₂' = pointHeight z`, `y₂' / y₁' ∈ [ε_d⁻¹, ε_d]`, and for
every `a : ℝ` there is `p ∈ P_{a,d}` with `1 ≤ normSqFunc y₁' y₂' p.1 p.2`. -/
theorem reduction_to_fundamental_ratio_strip {d : ℤ} (hd : 1 < d) (hsf : Squarefree d)
    {z : Fin 2 → ℍ} (hzS : z ∈ gotzkyS d) (hzT : z ∈ domainT) :
    ∃ k : ℤ,
      let y₁' := fundUnitReal d ^ k * (z 0).im
      let y₂' := fundUnitReal d ^ (-k) * (z 1).im
      0 < y₁' ∧ 0 < y₂' ∧
        y₁' * y₂' = pointHeight z ∧
        y₂' / y₁' ∈ Icc (fundUnitReal d)⁻¹ (fundUnitReal d) ∧
        ∀ a : ℝ, ∃ p ∈ parallelogramPlane a (fieldDiscrReal d),
          1 ≤ normSqFunc y₁' y₂' p.1 p.2 := by
  obtain ⟨k, hk⟩ := exists_zpow_imRatio_mem_Icc (one_lt_fundUnitReal hd hsf) (imRatio_pos z)
  let y₁' := fundUnitReal d ^ k * (z 0).im
  let y₂' := fundUnitReal d ^ (-k) * (z 1).im
  refine ⟨k, mul_pos (zpow_pos (fundUnitReal_pos d) k) (z 0).im_pos,
    mul_pos (zpow_pos (fundUnitReal_pos d) (-k)) (z 1).im_pos, ?_, ?_, ?_⟩
  · have hph := pointHeight_scaleMapT d k z
    rw [pointHeight_def, im_scaleMapT_zero, im_scaleMapT_one] at hph
    exact hph
  · have hrat := imRatio_scaleMapT d k z
    rw [imRatio_def, im_scaleMapT_zero, im_scaleMapT_one] at hrat
    change fundUnitReal d ^ (-k) * (z 1).im / (fundUnitReal d ^ k * (z 0).im) ∈
      Icc (fundUnitReal d)⁻¹ (fundUnitReal d)
    rw [hrat]
    exact hk
  · intro a
    obtain ⟨m, n, hmn⟩ := exists_pslTransInt_mem_image_scaleMapT hd hsf a (-k) z
    rw [neg_neg] at hmn
    rcases hmn with ⟨u, hu, hu_eq⟩
    have hw_eq : scaleMapT d k (pslTransInt d m n • z) = u := by
      rw [← hu_eq]
      exact scaleMapT_scaleMapT_neg hd hsf k u
    rcases hu with ⟨hu0, hu1, hup⟩
    have hnorm1 : 1 ≤ prodNormSq z := (mem_domainT_iff_prodNormSq z).mp hzT
    have hnorm_min : prodNormSq z ≤ prodNormSq (pslTransInt d m n • z) :=
      (isTranslationMinimal_iff_prodNormSq d z).mp (gotzkyS_subset_isTranslationMinimal d z hzS) m n
    have hnorm_u : 1 ≤ prodNormSq u := by
      rw [← hw_eq, prodNormSq_scaleMapT hd hsf]
      exact hnorm1.trans hnorm_min
    rw [prodNormSq_eq_re_im, hu0, hu1] at hnorm_u
    refine ⟨((u 0).re, (u 1).re), hup, ?_⟩
    rw [normSqFunc_def]
    linarith

/-! ### Götzky's and Gundlach's preliminary height bounds (Section 2.1, Lemma 2.2) -/

/-- Separate upper bound on $x_1^2 x_2^2$ on $P_{a,d}$ with $a = (c^2 - 1)/(c^2 + 1)$ whenever
`0 ≤ dK`, `0 < c`, and `c + c⁻¹ ≤ √dK`. -/
theorem parallelogram_x1x2_sq_le {dK c x₁ x₂ : ℝ} (hdK : 0 ≤ dK) (hc : 0 < c)
    (hsum : c + c⁻¹ ≤ √dK)
    (hp : (x₁, x₂) ∈ parallelogramPlane ((c ^ 2 - 1) / (c ^ 2 + 1)) dK) :
    x₁ ^ 2 * x₂ ^ 2 ≤ (dK / 16) ^ 2 := by
  set a := (c ^ 2 - 1) / (c ^ 2 + 1)
  set u := x₁ - x₂
  set v := (1 + a) * x₁ + (1 - a) * x₂
  rcases hp with ⟨hu1, hu2, hv1, hv2⟩
  have hden : (0 : ℝ) < c ^ 2 + 1 := by positivity
  have ha_sq : 1 - a ^ 2 = 4 * c ^ 2 / (c ^ 2 + 1) ^ 2 := by
    dsimp [a]; field_simp; ring
  have h1ma_pos : 0 < 1 - a ^ 2 := by rw [ha_sq]; positivity
  have hu_sq : u ^ 2 ≤ dK / 4 := by
    have habs : |u| ≤ √dK / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : u ^ 2 ≤ (√dK / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ √dK / 2)]; exact habs)
    calc u ^ 2 ≤ (√dK / 2) ^ 2 := hsq
      _ = √dK ^ 2 / 4 := by ring
      _ = dK / 4 := by rw [Real.sq_sqrt hdK]
  have hv_sq : v ^ 2 ≤ 1 := by
    have habs : |v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : v ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg zero_le_one]; exact habs)
    simpa using hsq
  have hx1 : x₁ = (v + (1 - a) * u) / 2 := by dsimp [u, v]; ring
  have hx2 : x₂ = (v - (1 + a) * u) / 2 := by dsimp [u, v]; ring
  have hlo : -(dK / 16) ≤ x₁ * x₂ := by
    have hid : x₁ * x₂ = ((x₁ + x₂) / 2) ^ 2 - u ^ 2 / 4 := by dsimp [u]; ring
    have hsq0 : 0 ≤ ((x₁ + x₂) / 2) ^ 2 := sq_nonneg _
    linarith
  have hhi : x₁ * x₂ ≤ dK / 16 := by
    have hid :
        4 * (1 - a ^ 2) * (x₁ * x₂) = v ^ 2 - ((1 - a ^ 2) * u + a * v) ^ 2 := by
      rw [hx1, hx2]; ring
    have hsq0 : 0 ≤ ((1 - a ^ 2) * u + a * v) ^ 2 := sq_nonneg _
    have hmul_le : 4 * (1 - a ^ 2) * (x₁ * x₂) ≤ 1 := by linarith
    have hquot : 1 / (4 * (1 - a ^ 2)) = ((c + c⁻¹) / 4) ^ 2 := by
      rw [ha_sq]; field_simp
    have hle1 : x₁ * x₂ ≤ ((c + c⁻¹) / 4) ^ 2 := by
      rw [← hquot, le_div_iff₀ (by positivity)]
      linarith
    have hle2 : ((c + c⁻¹) / 4) ^ 2 ≤ dK / 16 := by
      have hnonneg : 0 ≤ (c + c⁻¹) / 4 := by positivity
      calc ((c + c⁻¹) / 4) ^ 2 ≤ (√dK / 4) ^ 2 := by gcongr
        _ = √dK ^ 2 / 16 := by ring
        _ = dK / 16 := by rw [Real.sq_sqrt hdK]
    exact hle1.trans hle2
  have habs_prod : |x₁ * x₂| ≤ dK / 16 := abs_le.mpr ⟨hlo, hhi⟩
  have hsq_prod : (x₁ * x₂) ^ 2 ≤ (dK / 16) ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ dK / 16)]; exact habs_prod)
  linarith [show x₁ ^ 2 * x₂ ^ 2 = (x₁ * x₂) ^ 2 by ring]

/-- Separate upper bound on $x_1^2 c + x_2^2 c^{-1}$ on $P_{a,d}$ with $a = (c^2 - 1)/(c^2 + 1)$. -/
theorem parallelogram_quad_coeff_le {dK c x₁ x₂ : ℝ} (hdK : 0 ≤ dK) (hc : 0 < c)
    (hp : (x₁, x₂) ∈ parallelogramPlane ((c ^ 2 - 1) / (c ^ 2 + 1)) dK) :
    x₁ ^ 2 * c + x₂ ^ 2 * c⁻¹ ≤ (c + c⁻¹) / 4 + dK / (4 * (c + c⁻¹)) := by
  set a := (c ^ 2 - 1) / (c ^ 2 + 1)
  set u := x₁ - x₂
  set v := (1 + a) * x₁ + (1 - a) * x₂
  rcases hp with ⟨hu1, hu2, hv1, hv2⟩
  have hden : (0 : ℝ) < c ^ 2 + 1 := by positivity
  have hsum_pos : 0 < c + c⁻¹ := by positivity
  have hu_sq : u ^ 2 ≤ dK / 4 := by
    have habs : |u| ≤ √dK / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : u ^ 2 ≤ (√dK / 2) ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg (by positivity : 0 ≤ √dK / 2)]; exact habs)
    calc u ^ 2 ≤ (√dK / 2) ^ 2 := hsq
      _ = √dK ^ 2 / 4 := by ring
      _ = dK / 4 := by rw [Real.sq_sqrt hdK]
  have hv_sq : v ^ 2 ≤ 1 := by
    have habs : |v| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : v ^ 2 ≤ 1 ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg zero_le_one]; exact habs)
    simpa using hsq
  have hx1 : x₁ = (v + (1 - a) * u) / 2 := by dsimp [u, v]; ring
  have hx2 : x₂ = (v - (1 + a) * u) / 2 := by dsimp [u, v]; ring
  have hid :
      x₁ ^ 2 * c + x₂ ^ 2 * c⁻¹ =
        ((c + c⁻¹) / 4) * v ^ 2 + (1 / (c + c⁻¹)) * u ^ 2 := by
    rw [hx1, hx2]; dsimp [a]; field_simp; ring
  rw [hid]
  have h1 : ((c + c⁻¹) / 4) * v ^ 2 ≤ (c + c⁻¹) / 4 := by nlinarith
  have h2 : (1 / (c + c⁻¹)) * u ^ 2 ≤ dK / (4 * (c + c⁻¹)) := by
    calc (1 / (c + c⁻¹)) * u ^ 2 ≤ (1 / (c + c⁻¹)) * (dK / 4) := by gcongr
      _ = dK / (4 * (c + c⁻¹)) := by field_simp
  linarith

private lemma two_le_add_inv {c : ℝ} (hc : 0 < c) : 2 ≤ c + c⁻¹ := by
  have h0 : 0 ≤ (c - 1) ^ 2 / c := by positivity
  have h1 : (c - 1) ^ 2 / c = c + c⁻¹ - 2 := by field_simp; ring
  linarith

private lemma add_inv_le_of_Icc {ε c : ℝ} (hε : 0 < ε) (hc : c ∈ Icc ε⁻¹ ε) :
    c + c⁻¹ ≤ ε + ε⁻¹ := by
  have hc_pos : 0 < c := lt_of_lt_of_le (inv_pos.mpr hε) hc.1
  have hprod : 0 ≤ (ε - c) * (c - ε⁻¹) := mul_nonneg (by linarith [hc.2]) (by linarith [hc.1])
  have hid : (ε - c) * (c - ε⁻¹) / c = (ε + ε⁻¹) - (c + c⁻¹) := by field_simp; ring
  have hdiv : 0 ≤ (ε - c) * (c - ε⁻¹) / c := div_nonneg hprod hc_pos.le
  linarith

private lemma quad_root_lower_bound {b mu c0 r : ℝ} (hb : 0 < b) (hmu : 0 ≤ mu) (hr : 0 < r)
    (hquad : 0 ≤ b ^ 2 + mu * b - c0) (hroot : r ^ 2 + mu * r = c0) :
    r ≤ b := by
  have hfac : (b - r) * (b + r + mu) = b ^ 2 + mu * b - c0 := by
    rw [← hroot]; ring
  have hpos : 0 < b + r + mu := by linarith
  have hdiff : 0 ≤ b - r := nonneg_of_mul_nonneg_left (by linarith) hpos
  linarith

/-- Götzky's preliminary height lower bound (Section 2.1, Lemma 2.2, first part):
if $z \in \mathcal{S}_5 \cap \mathcal{T}$, then $y_1 y_2 \ge (-9 + \sqrt{312})/16 > 0.54$. -/
theorem gotzky_lemma_five {z : Fin 2 → ℍ} (hzS : z ∈ gotzkyS 5) (hzT : z ∈ domainT) :
    (-9 + √312) / 16 ≤ pointHeight z ∧ (54 / 100 : ℝ) < pointHeight z := by
  have hsf5 : Squarefree (5 : ℤ) :=
    Int.squarefree_natCast.mpr (by decide : Nat.Prime 5).squarefree
  obtain ⟨k, hy₁', hy₂', hprod, hratio, hpar⟩ :=
    reduction_to_fundamental_ratio_strip (d := 5) (by norm_num) hsf5 hzS hzT
  have hε5 : fundUnitReal 5 = Real.goldenRatio := fundUnitReal_five
  have hdisc5 : fieldDiscrReal 5 = 5 := by simp [fieldDiscrReal_def]
  rw [hε5] at hratio
  rw [hdisc5] at hpar
  set y₁ := fundUnitReal 5 ^ k * (z 0).im
  set y₂ := fundUnitReal 5 ^ (-k) * (z 1).im
  set b := y₁ * y₂
  set c := y₂ / y₁
  have hc_pos : 0 < c := div_pos hy₂' hy₁'
  have hb_pos : 0 < b := mul_pos hy₁' hy₂'
  have hφ_pos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hsum_le : c + c⁻¹ ≤ √5 := by
    have h1 := add_inv_le_of_Icc hφ_pos hratio
    have hφ_sum : Real.goldenRatio + Real.goldenRatio⁻¹ = √5 := by
      rw [Real.inv_goldenRatio, Real.goldenRatio, Real.goldenConj]; ring
    have hc_eq : c = Real.goldenRatio ^ (-k) * (z 1).im / (Real.goldenRatio ^ k * (z 0).im) := by
      dsimp [c, y₁, y₂]; rw [hε5]
    rw [hc_eq]; linarith
  have hsum_ge : 2 ≤ c + c⁻¹ := two_le_add_inv hc_pos
  set a := (c ^ 2 - 1) / (c ^ 2 + 1)
  obtain ⟨⟨x₁, x₂⟩, hp, hnorm⟩ := hpar a
  have h1 : x₁ ^ 2 * x₂ ^ 2 ≤ (5 / 16 : ℝ) ^ 2 :=
    parallelogram_x1x2_sq_le (by norm_num) hc_pos hsum_le hp
  have h2 : x₁ ^ 2 * c + x₂ ^ 2 * c⁻¹ ≤ 9 / 8 := by
    have hq := parallelogram_quad_coeff_le (by norm_num : (0 : ℝ) ≤ 5) hc_pos hp
    set s := c + c⁻¹
    have hs_pos : 0 < s := by linarith
    have hs5 : 2 * s < 5 := by
      have hs5_lt : √5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hdiff : 9 / 8 - (s / 4 + 5 / (4 * s)) = (s - 2) * (5 - 2 * s) / (8 * s) := by
      field_simp; ring
    have hnonneg : 0 ≤ (s - 2) * (5 - 2 * s) / (8 * s) := by
      have hnum : 0 ≤ (s - 2) * (5 - 2 * s) := mul_nonneg (by linarith) (by linarith)
      exact div_nonneg hnum (by linarith)
    linarith
  rw [normSqFunc_eq hy₁'.ne' hy₂'.ne'] at hnorm
  have hquad : 0 ≤ b ^ 2 + (9 / 8 : ℝ) * b - 231 / 256 := by nlinarith
  have hroot : ((-9 + √312) / 16) ^ 2 + (9 / 8 : ℝ) * ((-9 + √312) / 16) = 231 / 256 := by
    have hsq : √312 ^ 2 = 312 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 256 : ℝ) * hsq
  have hroot_pos : 0 < (-9 + √312) / 16 := by
    have h312 : (9 : ℝ) < √312 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hle : (-9 + √312) / 16 ≤ pointHeight z := by
    rw [← hprod]
    exact quad_root_lower_bound hb_pos (by norm_num) hroot_pos hquad hroot
  have hgt : (54 / 100 : ℝ) < pointHeight z := by
    have h312 : (1764 / 100 : ℝ) < √312 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨hle, hgt⟩

/-- Gundlach's preliminary height lower bound (Section 2.1, Lemma 2.2, second part):
if $z \in \mathcal{S}_2 \cap \mathcal{T}$, then $y_1 y_2 \ge (-3 + \sqrt{21})/4 > 0.3956$. -/
theorem gotzky_lemma_two {z : Fin 2 → ℍ} (hzS : z ∈ gotzkyS 2) (hzT : z ∈ domainT) :
    (-3 + √21) / 4 ≤ pointHeight z ∧ (3956 / 10000 : ℝ) < pointHeight z := by
  have hsf2 : Squarefree (2 : ℤ) :=
    Int.squarefree_natCast.mpr (by decide : Nat.Prime 2).squarefree
  obtain ⟨k, hy₁', hy₂', hprod, hratio, hpar⟩ :=
    reduction_to_fundamental_ratio_strip (d := 2) (by norm_num) hsf2 hzS hzT
  have hε2 : fundUnitReal 2 = 1 + √2 := fundUnitReal_two
  have hdisc2 : fieldDiscrReal 2 = 8 := by simp [fieldDiscrReal_def]; norm_num
  rw [hε2] at hratio
  rw [hdisc2] at hpar
  set y₁ := fundUnitReal 2 ^ k * (z 0).im
  set y₂ := fundUnitReal 2 ^ (-k) * (z 1).im
  set b := y₁ * y₂
  set c := y₂ / y₁
  have hc_pos : 0 < c := div_pos hy₂' hy₁'
  have hb_pos : 0 < b := mul_pos hy₁' hy₂'
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsum_le : c + c⁻¹ ≤ √8 := by
    have h1 := add_inv_le_of_Icc (by linarith : (0 : ℝ) < 1 + √2) hratio
    have hinv : (1 + √2)⁻¹ = √2 - 1 :=
      (eq_inv_of_mul_eq_one_right (by
        calc (1 + √2) * (√2 - 1) = √2 ^ 2 - 1 := by ring
          _ = 1 := by linarith)).symm
    have h8 : √8 = 2 * √2 := by
      rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hc_eq : c = (1 + √2) ^ (-k) * (z 1).im / ((1 + √2) ^ k * (z 0).im) := by
      dsimp [c, y₁, y₂]; rw [hε2]
    rw [hc_eq]; linarith
  have hsum_ge : 2 ≤ c + c⁻¹ := two_le_add_inv hc_pos
  set a := (c ^ 2 - 1) / (c ^ 2 + 1)
  obtain ⟨⟨x₁, x₂⟩, hp, hnorm⟩ := hpar a
  have h1 : x₁ ^ 2 * x₂ ^ 2 ≤ (8 / 16 : ℝ) ^ 2 :=
    parallelogram_x1x2_sq_le (by norm_num) hc_pos hsum_le hp
  have h2 : x₁ ^ 2 * c + x₂ ^ 2 * c⁻¹ ≤ 3 / 2 := by
    have hq := parallelogram_quad_coeff_le (by norm_num : (0 : ℝ) ≤ 8) hc_pos hp
    set s := c + c⁻¹
    have hs_pos : 0 < s := by linarith
    have hs4 : s < 4 := by
      have hs8_lt : √8 < 3 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hdiff : 3 / 2 - (s / 4 + 8 / (4 * s)) = (s - 2) * (4 - s) / (4 * s) := by
      field_simp; ring
    have hnonneg : 0 ≤ (s - 2) * (4 - s) / (4 * s) := by
      have hnum : 0 ≤ (s - 2) * (4 - s) := mul_nonneg (by linarith) (by linarith)
      exact div_nonneg hnum (by linarith)
    linarith
  rw [normSqFunc_eq hy₁'.ne' hy₂'.ne'] at hnorm
  have hquad : 0 ≤ b ^ 2 + (3 / 2 : ℝ) * b - 3 / 4 := by nlinarith
  have hroot : ((-3 + √21) / 4) ^ 2 + (3 / 2 : ℝ) * ((-3 + √21) / 4) = 3 / 4 := by
    have hsq : √21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
    linear_combination (1 / 16 : ℝ) * hsq
  have hroot_pos : 0 < (-3 + √21) / 4 := by
    have h21 : (3 : ℝ) < √21 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  have hle : (-3 + √21) / 4 ≤ pointHeight z := by
    rw [← hprod]
    exact quad_root_lower_bound hb_pos (by norm_num) hroot_pos hquad hroot
  have hgt : (3956 / 10000 : ℝ) < pointHeight z := by
    have h21 : (45824 / 10000 : ℝ) < √21 := Real.lt_sqrt_of_sq_lt (by norm_num)
    linarith
  exact ⟨hle, hgt⟩

/-- Combined preliminary height bounds of Götzky and Gundlach (Section 2.1, Lemma 2.2). -/
theorem gotzky_lemma :
    (∀ z ∈ gotzkyS 5 ∩ domainT,
      (-9 + √312) / 16 ≤ pointHeight z ∧ (54 / 100 : ℝ) < pointHeight z) ∧
    (∀ z ∈ gotzkyS 2 ∩ domainT,
      (-3 + √21) / 4 ≤ pointHeight z ∧ (3956 / 10000 : ℝ) < pointHeight z) :=
  ⟨fun _ hz ↦ gotzky_lemma_five hz.1 hz.2, fun _ hz ↦ gotzky_lemma_two hz.1 hz.2⟩

end Papers.arxiv_2403_00469

end

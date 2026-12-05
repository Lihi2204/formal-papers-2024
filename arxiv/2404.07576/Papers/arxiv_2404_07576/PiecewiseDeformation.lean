module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler, Bernadette N. Hahn,
   "GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576,
   https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mathias S. Feinler and Bernadette N. Hahn,
"GAN-based iterative motion estimation in HASTE MRI", arXiv:2404.07576 (arXiv:2404.07576v1),
https://arxiv.org/abs/2404.07576v1. Original paper copyright (c) 2024 Mathias S. Feinler and
Bernadette N. Hahn, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical models,
statements, and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2404_07576/README.md.
-/

public import PaperLib.Analysis.Fourier.RectangularDFT
public import Papers.arxiv_2404_07576.ForwardModel

import TauCeti.Analysis.Fourier.Continuous

/-!
# Piecewise-Linear Temporal Deformation Model and Discrete Shift Operators

Lean 4 formalization of the reduced-complexity piecewise-linear temporal deformation model,
evaluated-deformation forward approximation, and discrete bilinear vs. patch-wise Fourier/sinc
shift operators from Sections 3.3 and 3.4 of Mathias S. Feinler and Bernadette N. Hahn,
*GAN-based iterative motion estimation in HASTE MRI* (`arXiv:2404.07576v1`).

## Main declarations

* **Piecewise-linear temporal deformation model (Section 3.3)**: `pwlKnotIndex`, `pwlKnotFrac`,
  `pwlKnotTime`, `pwlKnotIndex_nonneg`, `pwlKnotIndex_toNat_add_one_lt`, `one_sub_pwlKnotFrac_add`,
  `pwlKnotFrac_mem_Icc`, `pwlKnotTime_mem_Icc`, `pwlKnotIndex_pwlKnotTime`,
  `pwlKnotFrac_pwlKnotTime`, `pwlTemporalField`, `pwlTemporalField_of_two_le`,
  `pwlTemporalField_pwlKnotTime`, `pwlTemporalField_const`, `pwlTemporalField_id`,
  `pwlTemporalField_zero`, `pwlTemporalField_add`, `pwlTemporalField_smul`,
  `pwlTemporalFieldLinearMap`, `continuous_pwlTemporalField`, `exists_warpImage_convex_ne`.
* **Approximative evaluated-deformation forward model (Section 3.3)**: `pwlSubsampledKnots`,
  `approxTemporalWarp`, `approxBatchelorForward`,
  `approxBatchelorForward_eq_fourier_approxTemporalWarp`, `approxTemporalWarp_pwlKnotTime`,
  `approxBatchelorForward_pwlKnotTime`, `approxBatchelorForward_const`,
  `norm_approxBatchelorForward_sub_batchelorForward_le`.
* **Discrete bilinear and sinc/Fourier shift operators (Section 3.4)**: `bilinearShift2D`,
  `bilinearShift2D_apply`, `bilinearShift2D_const`, `bilinearShift2D_intCast`,
  `bilinearShift2D_half_comp_neg_half`, `exists_bilinearShift_half_comp_ne`, `centeredFreq`,
  `intCast_centeredFreq`, `sincShift2D`, `sincShift2D_apply`, `sincShift2D_zero`,
  `sincShift2D_comp`, `sincShift2D_neg_comp`, `sincShift2D_half_comp_neg_half`,
  `sincShift2D_intCast`, `sum_norm_sincShift2D_sq_eq`, `extractPatch2D`, `patchSincShift2D`,
  `embedPatch2D`, `applyPatchSincShift2D`, `patchSincShift2D_neg_comp`,
  `sum_norm_patchSincShift2D_sq_eq`, `applyPatchSincShift2D_neg_comp`,
  `applyPatchSincShift2D_seven_neg_comp`.

## Source correspondence

* `templateArxiv.tex` (`arXiv:2404.07576v1`):
  - Section 3.3 (`lines 213–246`): `pwlKnotIndex`,
    `pwlKnotFrac`, `pwlKnotTime`, `pwlTemporalField`, `pwlTemporalField_pwlKnotTime`,
    `continuous_pwlTemporalField`, `exists_warpImage_convex_ne`, `pwlSubsampledKnots`,
    `approxTemporalWarp`, `approxBatchelorForward`, `approxBatchelorForward_pwlKnotTime`,
    `norm_approxBatchelorForward_sub_batchelorForward_le`.
  - Section 3.4 (`lines 253–281`): `bilinearShift2D`,
    `bilinearShift2D_half_comp_neg_half`, `exists_bilinearShift_half_comp_ne`, `centeredFreq`,
    `sincShift2D`, `sincShift2D_neg_comp`, `sincShift2D_half_comp_neg_half`, `sincShift2D_intCast`,
    `sum_norm_sincShift2D_sq_eq`, `patchSincShift2D`, `applyPatchSincShift2D`,
    `applyPatchSincShift2D_neg_comp`, `applyPatchSincShift2D_seven_neg_comp`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped BigOperators ENNReal FourierTransform Real Topology

namespace Papers.arxiv_2404_07576

/-! ### 1. Piecewise-Linear Temporal Deformation Model -/

section PiecewiseLinearTemporalModel

/-- Lower knot index $i = \lfloor \min(\max((t / T) N^U - 1/2, 0), N^U - 2) \rfloor$. -/
noncomputable def pwlKnotIndex (nU : ℕ) (t T : ℝ) : ℤ :=
  ⌊min (max ((t / T) * (nU : ℝ) - 1 / 2) 0) ((nU : ℝ) - 2)⌋
/-- Definitional formula for `pwlKnotIndex`. -/
theorem pwlKnotIndex_def (nU : ℕ) (t T : ℝ) :
    pwlKnotIndex nU t T = ⌊min (max ((t / T) * (nU : ℝ) - 1 / 2) 0) ((nU : ℝ) - 2)⌋ := by rfl
/-- Local interpolation fraction $d = ((t / T) N^U - 1/2) - i \in \mathbb{R}$. -/
noncomputable def pwlKnotFrac (nU : ℕ) (t T : ℝ) : ℝ :=
  ((t / T) * (nU : ℝ) - 1 / 2) - (pwlKnotIndex nU t T : ℝ)
/-- Definitional formula for `pwlKnotFrac`. -/
theorem pwlKnotFrac_def (nU : ℕ) (t T : ℝ) :
    pwlKnotFrac nU t T = ((t / T) * (nU : ℝ) - 1 / 2) - (pwlKnotIndex nU t T : ℝ) := by rfl
/-- Uniform temporal knot location $t_k = (2 k + 1) T / (2 N^U)$ ($0 \le k < N^U$). -/
noncomputable def pwlKnotTime (T : ℝ) (nU k : ℕ) : ℝ :=
  (2 * (k : ℝ) + 1) * T / (2 * (nU : ℝ))
/-- Definitional formula for `pwlKnotTime`. -/
theorem pwlKnotTime_def (T : ℝ) (nU k : ℕ) :
    pwlKnotTime T nU k = (2 * (k : ℝ) + 1) * T / (2 * (nU : ℝ)) := by rfl
private lemma floor_clamp_bounds {nU : ℕ} (hnU : 2 ≤ nU) (h : ℝ) :
    0 ≤ ⌊min (max h 0) ((nU : ℝ) - 2)⌋ ∧ ⌊min (max h 0) ((nU : ℝ) - 2)⌋.toNat + 1 < nU := by
  have hnU' : (2 : ℝ) ≤ (nU : ℝ) := by exact_mod_cast hnU
  have hle : min (max h 0) ((nU : ℝ) - 2) ≤ ((nU - 2 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnU, Nat.cast_ofNat]; exact min_le_right _ _
  have hfl : ⌊min (max h 0) ((nU : ℝ) - 2)⌋ ≤ ((nU - 2 : ℕ) : ℤ) := by
    rw [← Int.floor_natCast (R := ℝ) (nU - 2)]; exact Int.floor_mono hle
  exact ⟨Int.floor_nonneg.mpr (le_min (le_max_right _ _) (by linarith)), by omega⟩
/-- For $N^U \ge 2$, `pwlKnotIndex nU t T` is nonnegative. -/
theorem pwlKnotIndex_nonneg {nU : ℕ} (hnU : 2 ≤ nU) (t T : ℝ) : 0 ≤ pwlKnotIndex nU t T :=
  (floor_clamp_bounds hnU _).1
/-- For $N^U \ge 2$, `(pwlKnotIndex nU t T).toNat + 1 < nU`. -/
theorem pwlKnotIndex_toNat_add_one_lt {nU : ℕ} (hnU : 2 ≤ nU) (t T : ℝ) :
    (pwlKnotIndex nU t T).toNat + 1 < nU := (floor_clamp_bounds hnU _).2
/-- Partition of unity for the piecewise-linear temporal weights: `(1 - d) + d = 1`. -/
theorem one_sub_pwlKnotFrac_add (nU : ℕ) (t T : ℝ) :
    (1 - pwlKnotFrac nU t T) + pwlKnotFrac nU t T = 1 := sub_add_cancel 1 _
/-- For $T > 0$ and $t \in [T / (2 N^U), (2 N^U - 1) T / (2 N^U)]$, `pwlKnotFrac nU t T` lies in
$[0, 1]$. -/
theorem pwlKnotFrac_mem_Icc {nU : ℕ} (hnU : 2 ≤ nU) {t T : ℝ} (hT : 0 < T)
    (ht : t ∈ Set.Icc (T / (2 * (nU : ℝ))) ((2 * (nU : ℝ) - 1) * T / (2 * (nU : ℝ)))) :
    pwlKnotFrac nU t T ∈ Set.Icc (0 : ℝ) 1 := by
  have hnU_pos : (0 : ℝ) < (nU : ℝ) := by positivity
  set h : ℝ := (t / T) * (nU : ℝ) - 1 / 2
  have hh0 : 0 ≤ h := by
    have := (div_le_iff₀ (by positivity)).mp ht.1
    have : 1 / 2 ≤ (t / T) * (nU : ℝ) := by rw [div_mul_eq_mul_div, le_div_iff₀ hT]; linarith
    dsimp only [h]; linarith
  have hhend : h ≤ (nU : ℝ) - 1 := by
    have := (le_div_iff₀ (by positivity)).mp ht.2
    have : (t / T) * (nU : ℝ) ≤ (nU : ℝ) - 1 / 2 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hT]; linarith
    dsimp only [h]; linarith
  rw [pwlKnotFrac_def, pwlKnotIndex_def]
  change h - (⌊min (max h 0) ((nU : ℝ) - 2)⌋ : ℝ) ∈ Set.Icc 0 1
  rw [max_eq_left hh0]
  by_cases hle : h ≤ (nU : ℝ) - 2
  · rw [min_eq_left hle]
    exact ⟨sub_nonneg.mpr (Int.floor_le h), by linarith [Int.lt_floor_add_one h]⟩
  · push Not at hle; rw [min_eq_right hle.le]
    have hfl : ⌊(nU : ℝ) - 2⌋ = (nU : ℤ) - 2 := by
      have : (nU : ℝ) - 2 = (((nU : ℤ) - 2 : ℤ) : ℝ) := by push_cast; ring
      rw [this, Int.floor_intCast]
    rw [hfl]; push_cast; exact ⟨by linarith, by linarith⟩
/-- For $T > 0$ and $N^U \ge 1$, `pwlKnotTime T nU k` lies in
$[T / (2 N^U), (2 N^U - 1) T / (2 N^U)]$. -/
theorem pwlKnotTime_mem_Icc {T : ℝ} (hT : 0 < T) {nU : ℕ} (hnU : 1 ≤ nU) (k : Fin nU) :
    pwlKnotTime T nU k ∈
      Set.Icc (T / (2 * (nU : ℝ))) ((2 * (nU : ℝ) - 1) * T / (2 * (nU : ℝ))) := by
  have : (0 : ℝ) < (nU : ℝ) := by positivity
  have : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  have : (k : ℝ) + 1 ≤ (nU : ℝ) := by exact_mod_cast k.isLt
  rw [pwlKnotTime_def]
  exact ⟨div_le_div_of_nonneg_right (by nlinarith) (by positivity),
    div_le_div_of_nonneg_right (by nlinarith) (by positivity)⟩
private lemma pwlKnotCoord_pwlKnotTime {T : ℝ} (hT : T ≠ 0) (nU k : ℕ) (hnU : nU ≠ 0) :
    (pwlKnotTime T nU k / T) * (nU : ℝ) - 1 / 2 = (k : ℝ) := by
  have : (nU : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hnU; rw [pwlKnotTime_def]; field_simp; ring
/-- Exact knot index at `pwlKnotTime T nU k` for $T \neq 0$ and $N^U \ge 2$. -/
theorem pwlKnotIndex_pwlKnotTime {T : ℝ} (hT : T ≠ 0) {nU : ℕ} (hnU : 2 ≤ nU) (k : Fin nU) :
    pwlKnotIndex nU (pwlKnotTime T nU k) T =
      if k.val + 1 < nU then (k.val : ℤ) else (nU : ℤ) - 2 := by
  rw [pwlKnotIndex_def, pwlKnotCoord_pwlKnotTime hT nU k (by omega),
    max_eq_left (Nat.cast_nonneg _)]
  split_ifs with hk
  · have : (k.val : ℝ) + 2 ≤ (nU : ℝ) := by exact_mod_cast hk
    rw [min_eq_left (by linarith), Int.floor_natCast]
  · have : (nU : ℝ) ≤ (k.val : ℝ) + 1 := by exact_mod_cast (by omega : nU ≤ k.val + 1)
    rw [min_eq_right (by linarith), show (nU : ℝ) - 2 = (((nU : ℤ) - 2 : ℤ) : ℝ) by push_cast; ring,
      Int.floor_intCast]
/-- Exact local interpolation fraction at `pwlKnotTime T nU k`. -/
theorem pwlKnotFrac_pwlKnotTime {T : ℝ} (hT : T ≠ 0) {nU : ℕ} (hnU : 2 ≤ nU) (k : Fin nU) :
    pwlKnotFrac nU (pwlKnotTime T nU k) T = if k.val + 1 < nU then 0 else 1 := by
  rw [pwlKnotFrac_def, pwlKnotCoord_pwlKnotTime hT nU k (by omega),
    pwlKnotIndex_pwlKnotTime hT hnU k]
  split_ifs with hk
  · simp
  · push_cast; have : (k.val : ℝ) + 1 = (nU : ℝ) := by exact_mod_cast (by omega : k.val + 1 = nU)
    linarith
/-- Piecewise-linear temporal interpolation of $\{U^H_i\}_{i < N^U}$ at time $t$ over $T$. -/
noncomputable def pwlTemporalField {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (nU : ℕ) (UH : Fin nU → X → V) (t T : ℝ) (x : X) : V :=
  if hnU : 2 ≤ nU then
    let i := (pwlKnotIndex nU t T).toNat; let d := pwlKnotFrac nU t T
    (1 - d) • UH ⟨i, Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnU t T)⟩ x +
      d • UH ⟨i + 1, pwlKnotIndex_toNat_add_one_lt hnU t T⟩ x
  else if hnU₁ : nU = 1 then UH ⟨0, by omega⟩ x else 0
/-- Definitional formula for `pwlTemporalField`. -/
theorem pwlTemporalField_def {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (nU : ℕ) (UH : Fin nU → X → V) (t T : ℝ) (x : X) :
    pwlTemporalField nU UH t T x =
      if hnU : 2 ≤ nU then
        let i := (pwlKnotIndex nU t T).toNat; let d := pwlKnotFrac nU t T
        (1 - d) • UH ⟨i, Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnU t T)⟩ x +
          d • UH ⟨i + 1, pwlKnotIndex_toNat_add_one_lt hnU t T⟩ x
      else if hnU₁ : nU = 1 then UH ⟨0, by omega⟩ x else 0 := by rfl
/-- Unfolded formula for `pwlTemporalField` when $N^U \ge 2$. -/
theorem pwlTemporalField_of_two_le {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {nU : ℕ} (hnU : 2 ≤ nU) (UH : Fin nU → X → V) (t T : ℝ) (x : X) :
    pwlTemporalField nU UH t T x =
      (1 - pwlKnotFrac nU t T) • UH ⟨(pwlKnotIndex nU t T).toNat,
        Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnU t T)⟩ x +
      pwlKnotFrac nU t T •
        UH ⟨(pwlKnotIndex nU t T).toNat + 1, pwlKnotIndex_toNat_add_one_lt hnU t T⟩ x := by
  rw [pwlTemporalField_def, dite_eq_left hnU]
/-- Exact knot interpolation: `pwlTemporalField nU UH (pwlKnotTime T nU k) T = UH k`. -/
theorem pwlTemporalField_pwlKnotTime {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {T : ℝ} (hT : T ≠ 0) {nU : ℕ} (hnU : 2 ≤ nU) (UH : Fin nU → X → V) (k : Fin nU) :
    pwlTemporalField nU UH (pwlKnotTime T nU k) T = UH k := by
  ext x; rw [pwlTemporalField_of_two_le hnU, pwlKnotFrac_pwlKnotTime hT hnU k]
  have hidx := pwlKnotIndex_pwlKnotTime hT hnU k
  split_ifs with hk
  · rw [ite_eq_left hk] at hidx
    simp [show (pwlKnotIndex nU (pwlKnotTime T nU k) T).toNat = k.val by omega]
  · rw [ite_eq_right hk] at hidx
    simp [show (pwlKnotIndex nU (pwlKnotTime T nU k) T).toNat + 1 = k.val by omega]
/-- Stationary basis fields ($U^H_i = U_0$ for all $i$) are preserved for $N^U \ge 1$. -/
theorem pwlTemporalField_const {X V : Type*} [AddCommGroup V] [Module ℝ V]
    {nU : ℕ} (hnU : 1 ≤ nU) (U₀ : X → V) (t T : ℝ) :
    pwlTemporalField nU (fun _ ↦ U₀) t T = U₀ := by
  ext x; by_cases hnU₂ : 2 ≤ nU
  · rw [pwlTemporalField_of_two_le hnU₂, ← add_smul, one_sub_pwlKnotFrac_add, one_smul]
  · rw [pwlTemporalField_def, dite_eq_right hnU₂, dite_eq_left (by omega : nU = 1)]
/-- Identity basis fields ($U^H_i = \mathrm{id}$) are preserved for $N^U \ge 1$. -/
theorem pwlTemporalField_id {X : Type*} [AddCommGroup X] [Module ℝ X]
    {nU : ℕ} (hnU : 1 ≤ nU) (t T : ℝ) :
    pwlTemporalField nU (fun _ ↦ (id : X → X)) t T = id := pwlTemporalField_const hnU id t T
/-- `pwlTemporalField` vanishes on the zero family of basis fields. -/
@[simp]
theorem pwlTemporalField_zero {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (nU : ℕ) (t T : ℝ) : pwlTemporalField nU (0 : Fin nU → X → V) t T = 0 := by
  ext x; rw [pwlTemporalField_def (X := X) (V := V)]; split_ifs <;> simp
/-- `pwlTemporalField` is additive in the basis fields `UH`. -/
theorem pwlTemporalField_add {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (nU : ℕ) (UH₁ UH₂ : Fin nU → X → V) (t T : ℝ) :
    pwlTemporalField nU (UH₁ + UH₂) t T =
      pwlTemporalField nU UH₁ t T + pwlTemporalField nU UH₂ t T := by
  ext x; rw [Pi.add_apply, pwlTemporalField_def, pwlTemporalField_def, pwlTemporalField_def]
  split_ifs
  · simp only [Pi.add_apply, smul_add]; abel
  · rfl
  · simp
/-- `pwlTemporalField` commutes with real scalar multiplication of `UH`. -/
theorem pwlTemporalField_smul {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (nU : ℕ) (c : ℝ) (UH : Fin nU → X → V) (t T : ℝ) :
    pwlTemporalField nU (c • UH) t T = c • pwlTemporalField nU UH t T := by
  ext x; rw [pwlTemporalField_def, Pi.smul_apply, pwlTemporalField_def]
  split_ifs
  · simp only [Pi.smul_apply, smul_add, smul_comm c]
  · rfl
  · simp
/-- Piecewise-linear temporal interpolation bundled as an $\mathbb{R}$-linear map. -/
noncomputable def pwlTemporalFieldLinearMap (X V : Type*) [AddCommGroup V] [Module ℝ V]
    (nU : ℕ) (t T : ℝ) : (Fin nU → X → V) →ₗ[ℝ] (X → V) where
  toFun UH := pwlTemporalField nU UH t T
  map_add' UH₁ UH₂ := pwlTemporalField_add nU UH₁ UH₂ t T
  map_smul' c UH := pwlTemporalField_smul nU c UH t T

private noncomputable def pwlHatBasis (nU m : ℕ) (h : ℝ) : ℝ :=
  if nU = 2 then h else if m = 0 then min h 1
  else if m + 2 < nU then max 0 (min (h - (m : ℝ)) 1) else max 0 (h - (m : ℝ))

private lemma continuous_pwlHatBasis (nU m : ℕ) : Continuous (pwlHatBasis nU m) := by
  unfold pwlHatBasis; split_ifs
  · exact continuous_id
  · exact continuous_id.min continuous_const
  · exact continuous_const.max ((continuous_id.sub continuous_const).min continuous_const)
  · exact continuous_const.max (continuous_id.sub continuous_const)

private lemma pwlHatBasis_eq_piecewise {nU : ℕ} (hnU : 2 ≤ nU) (h : ℝ) {m : ℕ} (hm : m + 1 < nU) :
    let k : ℕ := ⌊min (max h 0) ((nU : ℝ) - 2)⌋.toNat
    pwlHatBasis nU m h = if m < k then (1 : ℝ) else if m = k then h - (k : ℝ) else 0 := by
  intro k; obtain ⟨hfl0, hfl_lt⟩ := floor_clamp_bounds hnU h
  have hk_cast : (⌊min (max h 0) ((nU : ℝ) - 2)⌋ : ℝ) = (k : ℝ) := by
    have : (k : ℤ) = ⌊min (max h 0) ((nU : ℝ) - 2)⌋ := by
      dsimp only [k]; rw [Int.ofNat_toNat, max_eq_left hfl0]
    exact_mod_cast this.symm
  have hge_of_pos : 0 < k → (k : ℝ) ≤ h := fun hk_pos ↦ by
    have hle_max : (k : ℝ) ≤ max h 0 :=
      (by rw [← hk_cast]; exact Int.floor_le _ : (k : ℝ) ≤ _).trans (min_le_left _ _)
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
    by_cases hh0 : 0 ≤ h
    · rwa [max_eq_left hh0] at hle_max
    · push Not at hh0; rw [max_eq_right hh0.le] at hle_max; linarith
  have hlt_of_room : k + 2 < nU → h < (k : ℝ) + 1 := fun hk2 ↦ by
    by_contra hge; push Not at hge
    have hk3 : (k : ℝ) + 3 ≤ (nU : ℝ) := by exact_mod_cast hk2
    have hmin : ((k + 1 : ℕ) : ℝ) ≤ min (max h 0) ((nU : ℝ) - 2) := by
      push_cast; exact le_min (le_max_of_le_left hge) (by linarith)
    have : ((k + 1 : ℕ) : ℤ) ≤ ⌊min (max h 0) ((nU : ℝ) - 2)⌋ := Int.le_floor.mpr hmin; omega
  by_cases hnU₂ : nU = 2
  · simp [pwlHatBasis, hnU₂, show m = 0 by omega, show k = 0 by omega]
  · by_cases hmk : m < k
    · rw [ite_eq_left hmk]
      have h1 : ((m + 1 : ℕ) : ℝ) ≤ min (max h 0) ((nU : ℝ) - 2) := Int.le_floor.mp (by omega)
      have hle_max : ((m + 1 : ℕ) : ℝ) ≤ max h 0 := h1.trans (min_le_left _ _)
      have : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m + 1)
      have hle_h : (m : ℝ) + 1 ≤ h := by
        push_cast at hle_max; by_cases hh0 : 0 ≤ h
        · rwa [max_eq_left hh0] at hle_max
        · push Not at hh0; rw [max_eq_right hh0.le] at hle_max; linarith
      unfold pwlHatBasis; rw [ite_eq_right hnU₂]; split_ifs with hm0
      · rw [hm0] at hle_h; simp only [Nat.cast_zero, zero_add] at hle_h; exact min_eq_right hle_h
      · rw [min_eq_right (by linarith), max_eq_right zero_le_one]
      · omega
    · rw [ite_eq_right hmk]; by_cases hmeq : m = k
      · rw [ite_eq_left hmeq, hmeq]; unfold pwlHatBasis; rw [ite_eq_right hnU₂]
        by_cases hk0 : k = 0
        · rw [ite_eq_left hk0]; have hlt1 := hlt_of_room (by omega)
          rw [hk0, Nat.cast_zero, zero_add] at hlt1; simp [hk0, min_eq_left hlt1.le]
        · rw [ite_eq_right hk0]; have := hge_of_pos (by omega)
          by_cases hk2 : k + 2 < nU
          · rw [ite_eq_left hk2]; have := hlt_of_room hk2
            rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          · rw [ite_eq_right hk2]; exact max_eq_right (by linarith)
      · rw [ite_eq_right hmeq]
        have hlt_m : h < (m : ℝ) := by
          by_contra hge; push Not at hge
          have hm2 : (m : ℝ) + 2 ≤ (nU : ℝ) := by exact_mod_cast (by omega : m + 2 ≤ nU)
          have hmin : (m : ℝ) ≤ min (max h 0) ((nU : ℝ) - 2) :=
            le_min (le_max_of_le_left hge) (by linarith)
          have : (m : ℤ) ≤ ⌊min (max h 0) ((nU : ℝ) - 2)⌋ := Int.le_floor.mpr hmin; omega
        unfold pwlHatBasis; rw [ite_eq_right hnU₂, ite_eq_right (by omega)]; split_ifs
        · rw [min_eq_left (by linarith), max_eq_left (by linarith)]
        · exact max_eq_left (by linarith)

private lemma pwlHatInterp_eq_step {V : Type*} [AddCommGroup V] [Module ℝ V]
    {nU : ℕ} (hnU : 2 ≤ nU) (w : Fin nU → V) (h : ℝ) :
    let k : ℕ := ⌊min (max h 0) ((nU : ℝ) - 2)⌋.toNat
    have hk_lt : k + 1 < nU := (floor_clamp_bounds hnU h).2
    w ⟨0, by omega⟩ + ∑ m : Fin (nU - 1),
        pwlHatBasis nU m.val h • (w ⟨m.val + 1, by omega⟩ - w ⟨m.val, by omega⟩) =
      (1 - (h - (k : ℝ))) • w ⟨k, Nat.lt_of_succ_lt hk_lt⟩ + (h - (k : ℝ)) • w ⟨k + 1, hk_lt⟩ := by
  intro k hk_lt
  let g : ℕ → V := fun m ↦ if hm : m + 1 < nU then
    pwlHatBasis nU m h • (w ⟨m + 1, hm⟩ - w ⟨m, Nat.lt_of_succ_lt hm⟩) else 0
  have hfin : ∑ m : Fin (nU - 1),
      pwlHatBasis nU m.val h • (w ⟨m.val + 1, by omega⟩ - w ⟨m.val, by omega⟩) =
      ∑ m ∈ Finset.range (nU - 1), g m := by
    rw [Finset.sum_fin_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ ↦ by dsimp only [g]; split_ifs <;> first | rfl | omega
  have hsub : ∑ m ∈ Finset.range (nU - 1), g m = ∑ m ∈ Finset.range (k + 1), g m := by
    symm; refine Finset.sum_subset (Finset.range_mono (by omega)) fun m hm₁ hm₂ ↦ ?_
    simp only [Finset.mem_range] at hm₁ hm₂; dsimp only [g]
    split_ifs with hm
    · rw [pwlHatBasis_eq_piecewise hnU h hm, ite_eq_right (by omega),
        ite_eq_right (by omega), zero_smul]
    · rfl
  have htele : ∀ (r : ℕ) (hr : r < nU), w ⟨0, by omega⟩ +
      ∑ m ∈ Finset.range r, (if hm : m + 1 < nU then
        w ⟨m + 1, hm⟩ - w ⟨m, Nat.lt_of_succ_lt hm⟩ else 0) = w ⟨r, hr⟩ := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr; rw [Finset.sum_range_succ, dite_eq_left hr, ← add_assoc, ih (by omega)]; abel
  rw [hfin, hsub, Finset.sum_range_succ]
  have hlt_sum : ∑ m ∈ Finset.range k, g m = ∑ m ∈ Finset.range k,
      (if hm : m + 1 < nU then w ⟨m + 1, hm⟩ - w ⟨m, Nat.lt_of_succ_lt hm⟩ else 0) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmk : m < k := Finset.mem_range.mp hm; dsimp only [g]
    split_ifs with hmn
    · rw [pwlHatBasis_eq_piecewise hnU h hmn, ite_eq_left hmk, one_smul]
    · rfl
  rw [← add_assoc, hlt_sum, htele k (Nat.lt_of_succ_lt hk_lt)]
  dsimp only [g]; rw [dite_eq_left hk_lt, pwlHatBasis_eq_piecewise hnU h hk_lt,
    ite_eq_right (lt_irrefl k), ite_eq_left rfl]; module

private lemma continuous_finset_sum_univ {α V : Type*} [Fintype α]
    [AddCommMonoid V] [TopologicalSpace V] [ContinuousAdd V]
    (f : α → ℝ → V) (hf : ∀ a, Continuous (f a)) :
    Continuous (fun h ↦ ∑ a : α, f a h) := by
  classical
  induction (Finset.univ : Finset α) using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih

/-- **Temporal continuity**: `t ↦ pwlTemporalField nU UH t T x` is continuous on $\mathbb{R}$. -/
theorem continuous_pwlTemporalField {X V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    (nU : ℕ) (UH : Fin nU → X → V) (T : ℝ) (x : X) :
    Continuous (fun t ↦ pwlTemporalField nU UH t T x) := by
  by_cases hnU₂ : 2 ≤ nU
  · have hsum_cont : Continuous (fun h : ℝ ↦ UH ⟨0, by omega⟩ x + ∑ m : Fin (nU - 1),
        pwlHatBasis nU m.val h • (UH ⟨m.val + 1, by omega⟩ x - UH ⟨m.val, by omega⟩ x)) :=
      continuous_const.add (continuous_finset_sum_univ _ fun m ↦
        (continuous_pwlHatBasis nU m.val).smul continuous_const)
    refine (hsum_cont.comp (by fun_prop : Continuous fun t : ℝ ↦
      (t / T) * (nU : ℝ) - 1 / 2)).congr fun t ↦ ?_
    rw [Function.comp_apply, pwlTemporalField_of_two_le hnU₂]
    set h : ℝ := (t / T) * (nU : ℝ) - 1 / 2
    have htoNat : ((pwlKnotIndex nU t T).toNat : ℤ) = pwlKnotIndex nU t T := by
      rw [Int.ofNat_toNat, max_eq_left (pwlKnotIndex_nonneg hnU₂ t T)]
    have hk_cast : (pwlKnotIndex nU t T : ℝ) = ((pwlKnotIndex nU t T).toNat : ℝ) := by
      exact_mod_cast htoNat.symm
    have hd : pwlKnotFrac nU t T = h - ((pwlKnotIndex nU t T).toNat : ℝ) := by
      rw [pwlKnotFrac_def, hk_cast]
    rw [pwlHatInterp_eq_step hnU₂ (fun i ↦ UH i x) h, hd]; rfl
  · have hconst : ∀ t, pwlTemporalField nU UH t T x =
        if hnU₁ : nU = 1 then UH ⟨0, by omega⟩ x else 0 := fun t ↦ by
      rw [pwlTemporalField_def, dite_eq_right hnU₂]
    simp_rw [hconst]; exact continuous_const

/-- **Nonlinearity of warping under convex combinations of deformations**: there exist $u_1, u_2$,
$d \in (0, 1)$, and $s \in C^\infty(\mathbb{R}^2, \mathbb{C}) \cap L^1(\mathbb{R}^2, \mathbb{C})$
with $((1 - d) u_1 + d u_2)[s] \neq (1 - d) u_1[s] + d u_2[s]$. -/
theorem exists_warpImage_convex_ne :
    ∃ (u₁ u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (d : ℝ)
      (s : EuclideanSpace ℝ (Fin 2) → ℂ),
      d ∈ Set.Ioo (0 : ℝ) 1 ∧ ContDiff ℝ ⊤ s ∧ Integrable s ∧
      warpImage ((1 - d) • u₁ + d • u₂) s ≠ (1 - d) • warpImage u₁ s + d • warpImage u₂ s := by
  let u₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![-1, 0]
  let u₂ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun _ ↦ WithLp.toLp 2 ![1, 0]
  refine ⟨u₁, u₂, 1 / 2, anisotropicGaussian, ⟨by norm_num, by norm_num⟩,
    contDiff_anisotropicGaussian, integrable_anisotropicGaussian, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  have hmid : ((1 - (1 / 2 : ℝ)) • u₁ + (1 / 2 : ℝ) • u₂) 0 = 0 := by
    ext i; fin_cases i <;> simp [u₁, u₂]; norm_num
  simp only [warpImage_apply, hmid, Pi.add_apply, Pi.smul_apply, Complex.real_smul,
    anisotropicGaussian_def, PiLp.zero_apply, u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_one,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, neg_zero,
    Real.exp_zero, Complex.ofReal_one, even_two, Even.neg_pow, one_pow] at h0
  norm_cast at h0; rw [mul_one] at h0
  have hlt : Real.exp (-Real.pi) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr Real.pi_pos)
  linarith

end PiecewiseLinearTemporalModel

/-! ### 2. Approximative Evaluated-Deformation Forward Model -/

section ApproximativeForwardModel

/-- Subsampled deformation fields $\{U^K_j\}_{j < \eta N^U}$ at `pwlKnotTime T (η * nU) j`. -/
noncomputable def pwlSubsampledKnots {X V : Type*} [AddCommGroup V] [Module ℝ V]
    (η nU : ℕ) (UH : Fin nU → X → V) (T : ℝ) (j : Fin (η * nU)) : X → V :=
  pwlTemporalField nU UH (pwlKnotTime T (η * nU) j) T

/-- Piecewise-linear interpolation $(1 - d_\eta) U^K_j[s] + d_\eta U^K_{j+1}[s]$. -/
noncomputable def approxTemporalWarp {X Y W : Type*} [AddCommGroup W] [Module ℝ W]
    (nK : ℕ) (UK : Fin nK → X → Y) (s : Y → W) (t T : ℝ) : X → W :=
  pwlTemporalField nK (fun j ↦ warpImage (UK j) s) t T

/-- Approximative multishot Batchelor forward operator $\tilde{y}_t^c(\xi)$. -/
noncomputable def approxBatchelorForward {nCoils : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
    (T : ℝ) (nK : ℕ) (UK : Fin nK → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  if hnK : 2 ≤ nK then
    let j := (pwlKnotIndex nK t T).toNat; let d := pwlKnotFrac nK t T
    (M t ξ : ℂ) * ((1 - (d : ℂ)) * 𝓕 (fun x ↦ S c x * warpImage
        (UK ⟨j, Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnK t T)⟩) s x) ξ +
      (d : ℂ) * 𝓕 (fun x ↦ S c x * warpImage
        (UK ⟨j + 1, pwlKnotIndex_toNat_add_one_lt hnK t T⟩) s x) ξ)
  else if hnK₁ : nK = 1 then
    (M t ξ : ℂ) * 𝓕 (fun x ↦ S c x * warpImage (UK ⟨0, by omega⟩) s x) ξ
  else 0

/-- Under integrability of $S_c \cdot U^K_j[s]$, `approxBatchelorForward` equals
$(M_t(\xi) : \mathbb{C}) \cdot \mathcal{F}[S_c \cdot \mathrm{approxTemporalWarp}\;\dots](\xi)$. -/
theorem approxBatchelorForward_eq_fourier_approxTemporalWarp {nCoils : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
    (T : ℝ) {nK : ℕ} (hnK : 2 ≤ nK)
    (UK : Fin nK → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils) (ξ : EuclideanSpace ℝ (Fin 2))
    (hInt : ∀ j : Fin nK, Integrable (fun x ↦ S c x * warpImage (UK j) s x)) :
    approxBatchelorForward M S T nK UK s t c ξ =
      (M t ξ : ℂ) * 𝓕 (fun x ↦ S c x * approxTemporalWarp nK UK s t T x) ξ := by
  rw [approxBatchelorForward, dite_eq_left hnK]
  set j := (pwlKnotIndex nK t T).toNat; set d := pwlKnotFrac nK t T
  have hj₀ : j < nK := Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnK t T)
  have hj₁ : j + 1 < nK := pwlKnotIndex_toNat_add_one_lt hnK t T
  have hfun : (fun x ↦ S c x * approxTemporalWarp nK UK s t T x) =
      ((1 - (d : ℂ)) • fun x ↦ S c x * warpImage (UK ⟨j, hj₀⟩) s x) +
        ((d : ℂ) • fun x ↦ S c x * warpImage (UK ⟨j + 1, hj₁⟩) s x) := by
    ext x; simp only [approxTemporalWarp, pwlTemporalField_of_two_le hnK, Pi.add_apply,
      Pi.smul_apply, Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]; ring
  change (M t ξ : ℂ) * ((1 - (d : ℂ)) * 𝓕 (fun x ↦ S c x * warpImage (UK ⟨j, hj₀⟩) s x) ξ +
      (d : ℂ) * 𝓕 (fun x ↦ S c x * warpImage (UK ⟨j + 1, hj₁⟩) s x) ξ) =
    (M t ξ : ℂ) * 𝓕 (fun x ↦ S c x * approxTemporalWarp nK UK s t T x) ξ
  rw [hfun, ((hInt ⟨j, hj₀⟩).smul (1 - (d : ℂ))).fourier_add ((hInt ⟨j + 1, hj₁⟩).smul (d : ℂ)),
    Real.fourier_const_smul, Real.fourier_const_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]

/-- Exact agreement of `approxTemporalWarp` with `warpImage` at all $\eta N^U$ sub-knots. -/
theorem approxTemporalWarp_pwlKnotTime {X V W : Type*} [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] {T : ℝ} (hT : T ≠ 0) {η nU : ℕ} (hηU : 2 ≤ η * nU)
    (UH : Fin nU → X → V) (s : V → W) (k : Fin (η * nU)) :
    approxTemporalWarp (η * nU) (pwlSubsampledKnots η nU UH T) s (pwlKnotTime T (η * nU) k) T =
      warpImage (pwlTemporalField nU UH (pwlKnotTime T (η * nU) k) T) s := by
  rw [approxTemporalWarp, pwlTemporalField_pwlKnotTime hT hηU]; rfl

/-- Exact agreement of `approxBatchelorForward` with `batchelorForward` at all $\eta N^U$
sub-knot times `pwlKnotTime T (η * nU) k`. -/
theorem approxBatchelorForward_pwlKnotTime {nCoils : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
    {T : ℝ} (hT : T ≠ 0) {η nU : ℕ} (hηU : 2 ≤ η * nU)
    (UH : Fin nU → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (k : Fin (η * nU)) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    approxBatchelorForward M S T (η * nU) (pwlSubsampledKnots η nU UH T) s
        (pwlKnotTime T (η * nU) k) c ξ =
      batchelorForward M S (fun t' ↦ pwlTemporalField nU UH t' T) s
        (pwlKnotTime T (η * nU) k) c ξ := by
  rw [approxBatchelorForward, dite_eq_left hηU]; dsimp only
  rw [batchelorForward_apply, pwlKnotFrac_pwlKnotTime hT hηU k]
  have hidx := pwlKnotIndex_pwlKnotTime hT hηU k
  split_ifs with hk
  · rw [ite_eq_left hk] at hidx
    simp [show (pwlKnotIndex (η * nU) (pwlKnotTime T (η * nU) k) T).toNat = k.val by omega,
      pwlSubsampledKnots]
  · rw [ite_eq_right hk] at hidx
    simp [show (pwlKnotIndex (η * nU) (pwlKnotTime T (η * nU) k) T).toNat + 1 = k.val by omega,
      pwlSubsampledKnots]

/-- Exact agreement of `approxBatchelorForward` with `batchelorForward` for stationary fields. -/
theorem approxBatchelorForward_const {nCoils : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
    (T : ℝ) {nK : ℕ} (hnK : 1 ≤ nK)
    (U₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils)
    (ξ : EuclideanSpace ℝ (Fin 2)) :
    approxBatchelorForward M S T nK (fun _ ↦ U₀) s t c ξ =
      batchelorForward M S (fun _ ↦ U₀) s t c ξ := by
  rw [approxBatchelorForward, batchelorForward_apply]; by_cases hnK₂ : 2 ≤ nK
  · rw [dite_eq_left hnK₂]; dsimp only; ring
  · rw [dite_eq_right hnK₂, dite_eq_left (by omega : nK = 1)]

private lemma norm_fourier_le_toReal_eLpNorm {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g) (ξ : EuclideanSpace ℝ (Fin 2)) :
    ‖𝓕 g ξ‖ ≤ (eLpNorm g 1 volume).toReal :=
  (Real.norm_fourier_le_integral_norm g ξ).trans_eq <| by
    rw [integral_norm_eq_lintegral_eNorm hg.aestronglyMeasurable,
      ← eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]
/-- **Quantitative pointwise error bound** between `approxBatchelorForward` and
`batchelorForward`. -/
theorem norm_approxBatchelorForward_sub_batchelorForward_le {nCoils : ℕ}
    (M : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ) (S : Fin nCoils → EuclideanSpace ℝ (Fin 2) → ℂ)
    (U : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (T : ℝ) {nK : ℕ} (hnK : 2 ≤ nK)
    (UK : Fin nK → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (s : EuclideanSpace ℝ (Fin 2) → ℂ) (t : ℝ) (c : Fin nCoils) (ξ : EuclideanSpace ℝ (Fin 2))
    (hInt₀ : Integrable (fun x ↦ S c x * warpImage (UK ⟨(pwlKnotIndex nK t T).toNat,
      Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnK t T)⟩) s x))
    (hInt₁ : Integrable (fun x ↦ S c x * warpImage (UK ⟨(pwlKnotIndex nK t T).toNat + 1,
      pwlKnotIndex_toNat_add_one_lt hnK t T⟩) s x))
    (hIntU : Integrable (fun x ↦ S c x * warpImage (U t) s x)) :
    ‖approxBatchelorForward M S T nK UK s t c ξ - batchelorForward M S U s t c ξ‖ ≤
      |M t ξ| * (|1 - pwlKnotFrac nK t T| * (eLpNorm (fun x ↦ S c x *
          warpImage (UK ⟨(pwlKnotIndex nK t T).toNat,
            Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnK t T)⟩) s x -
          S c x * warpImage (U t) s x) 1 volume).toReal +
        |pwlKnotFrac nK t T| * (eLpNorm (fun x ↦ S c x *
          warpImage (UK ⟨(pwlKnotIndex nK t T).toNat + 1,
            pwlKnotIndex_toNat_add_one_lt hnK t T⟩) s x -
          S c x * warpImage (U t) s x) 1 volume).toReal) := by
  rw [approxBatchelorForward, dite_eq_left hnK, batchelorForward_apply, ← mul_sub, norm_mul,
    Complex.norm_real, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  set d : ℝ := pwlKnotFrac nK t T
  set f₀ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ S c x * warpImage
    (UK ⟨(pwlKnotIndex nK t T).toNat,
      Nat.lt_of_succ_lt (pwlKnotIndex_toNat_add_one_lt hnK t T)⟩) s x
  set f₁ : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ S c x * warpImage
    (UK ⟨(pwlKnotIndex nK t T).toNat + 1, pwlKnotIndex_toNat_add_one_lt hnK t T⟩) s x
  set fU : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ S c x * warpImage (U t) s x
  have hdecomp : (1 - (d : ℂ)) * 𝓕 f₀ ξ + (d : ℂ) * 𝓕 f₁ ξ - 𝓕 fU ξ =
      (1 - (d : ℂ)) * 𝓕 (f₀ - fU) ξ + (d : ℂ) * 𝓕 (f₁ - fU) ξ := by
    rw [hInt₀.fourier_sub hIntU, hInt₁.fourier_sub hIntU, Pi.sub_apply, Pi.sub_apply]; ring
  rw [hdecomp]; refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (norm_fourier_le_toReal_eLpNorm (hInt₀.sub hIntU) ξ) (abs_nonneg _))
    (mul_le_mul_of_nonneg_left (norm_fourier_le_toReal_eLpNorm (hInt₁.sub hIntU) ξ) (abs_nonneg _))

end ApproximativeForwardModel

/-! ### 3. Discrete Bilinear and Sinc / Fourier Shift Operators -/

section DiscreteShifts

/-- Two-dimensional discrete bilinear pullback shift operator on $\mathbb{Z} \times \mathbb{Z}$. -/
noncomputable def bilinearShift2D (δx δy : ℝ) (s : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  let m₀ : ℤ := ⌊δx⌋; let n₀ : ℤ := ⌊δy⌋
  let α : ℂ := ((δx - (m₀ : ℝ) : ℝ) : ℂ); let β : ℂ := ((δy - (n₀ : ℝ) : ℝ) : ℂ)
  (1 - α) * (1 - β) * s (p.1 + m₀, p.2 + n₀) + α * (1 - β) * s (p.1 + m₀ + 1, p.2 + n₀) +
    (1 - α) * β * s (p.1 + m₀, p.2 + n₀ + 1) + α * β * s (p.1 + m₀ + 1, p.2 + n₀ + 1)
/-- Pointwise evaluation formula for `bilinearShift2D`. -/
@[simp, grind =]
theorem bilinearShift2D_apply (δx δy : ℝ) (s : ℤ × ℤ → ℂ) (p : ℤ × ℤ) :
    bilinearShift2D δx δy s p =
      let m₀ : ℤ := ⌊δx⌋; let n₀ : ℤ := ⌊δy⌋
      let α : ℂ := ((δx - (m₀ : ℝ) : ℝ) : ℂ); let β : ℂ := ((δy - (n₀ : ℝ) : ℝ) : ℂ)
      (1 - α) * (1 - β) * s (p.1 + m₀, p.2 + n₀) + α * (1 - β) * s (p.1 + m₀ + 1, p.2 + n₀) +
        (1 - α) * β * s (p.1 + m₀, p.2 + n₀ + 1) + α * β * s (p.1 + m₀ + 1, p.2 + n₀ + 1) := by rfl
/-- `bilinearShift2D` preserves constant images identically. -/
theorem bilinearShift2D_const (δx δy : ℝ) (c : ℂ) :
    bilinearShift2D δx δy (fun _ ↦ c) = fun _ ↦ c := by ext p; rw [bilinearShift2D_apply]; ring
/-- On integer shifts $(a, b) \in \mathbb{Z}^2$, `bilinearShift2D` agrees with translation. -/
theorem bilinearShift2D_intCast (a b : ℤ) (s : ℤ × ℤ → ℂ) (m n : ℤ) :
    bilinearShift2D (a : ℝ) (b : ℝ) s (m, n) = s (m + a, n + b) := by
  rw [bilinearShift2D_apply]; dsimp only; rw [Int.floor_intCast, Int.floor_intCast]
  simp only [sub_self, Complex.ofReal_zero, sub_zero, one_mul, zero_mul, add_zero]
private lemma floor_one_div_two : ⌊(1 / 2 : ℝ)⌋ = 0 := by rw [Int.floor_eq_iff]; norm_num
private lemma floor_neg_one_div_two : ⌊(-1 / 2 : ℝ)⌋ = -1 := by rw [Int.floor_eq_iff]; norm_num
/-- **Half-pixel forward-backward smoothing identity** ($[1/4, 1/2, 1/4]$ binomial filter). -/
theorem bilinearShift2D_half_comp_neg_half (s : ℤ × ℤ → ℂ) (m n : ℤ) :
    bilinearShift2D (-1 / 2) 0 (bilinearShift2D (1 / 2) 0 s) (m, n) =
      (1 / 4 : ℂ) * s (m - 1, n) + (1 / 2 : ℂ) * s (m, n) + (1 / 4 : ℂ) * s (m + 1, n) := by
  have hpos (x y : ℤ) : bilinearShift2D (1 / 2) 0 s (x, y) =
      (1 / 2 : ℂ) * s (x, y) + (1 / 2 : ℂ) * s (x + 1, y) := by
    rw [bilinearShift2D_apply]; dsimp only; rw [floor_one_div_two, Int.floor_zero]
    simp only [Int.cast_zero, sub_zero, add_zero]; push_cast; ring
  rw [bilinearShift2D_apply]; dsimp only; rw [floor_neg_one_div_two, Int.floor_zero]
  simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, sub_zero, add_zero, sub_neg_eq_add]
  rw [hpos (m + -1) n, hpos (m + -1 + 1) n, show m + -1 = m - 1 by ring,
    show m - 1 + 1 = m by ring]; push_cast; ring
/-- **Non-invertibility of discrete bilinear half-pixel shift** on the unit impulse. -/
theorem exists_bilinearShift_half_comp_ne :
    ∃ s : ℤ × ℤ → ℂ, bilinearShift2D (-1 / 2) 0 (bilinearShift2D (1 / 2) 0 s) ≠ s := by
  let s : ℤ × ℤ → ℂ := fun p ↦ if p = (0, 0) then 1 else 0
  refine ⟨s, fun heq ↦ ?_⟩
  have h00 := congrFun heq (0, 0); rw [bilinearShift2D_half_comp_neg_half] at h00
  simp only [s, zero_sub, zero_add, Prod.mk.injEq, neg_eq_zero, one_ne_zero, false_and, ↓reduceIte,
    mul_zero, mul_one, zero_add, add_zero] at h00; norm_num at h00
/-- Centered signed integer frequency in $[-N/2, N/2)$ for $k \in \mathbb{Z}/N\mathbb{Z}$. -/
def centeredFreq (N : ℕ) (k : ZMod N) : ℤ :=
  if 2 * k.val < N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ)
/-- Definitional formula for `centeredFreq`. -/
theorem centeredFreq_def (N : ℕ) (k : ZMod N) :
    centeredFreq N k = if 2 * k.val < N then (k.val : ℤ) else (k.val : ℤ) - (N : ℤ) := by rfl
/-- Casting `centeredFreq N k` back to `ZMod N` recovers `k`. -/
@[simp]
theorem intCast_centeredFreq {N : ℕ} [NeZero N] (k : ZMod N) :
    ((centeredFreq N k : ℤ) : ZMod N) = k := by
  rw [centeredFreq_def]; split_ifs
  · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val,
      ZMod.natCast_self, sub_zero]
/-- Two-dimensional discrete sinc / Fourier shift operator on $(\mathbb{Z}/N\mathbb{Z})^2$. -/
noncomputable def sincShift2D {N : ℕ} [NeZero N] (δx δy : ℝ)
    (s : ZMod N × ZMod N → ℂ) : ZMod N × ZMod N → ℂ :=
  ZMod.dft2D.symm (fun k ↦ Complex.exp (-2 * Real.pi * Complex.I *
    ((centeredFreq N k.1 : ℂ) * δx + (centeredFreq N k.2 : ℂ) * δy) / (N : ℂ)) * ZMod.dft2D s k)
/-- Pointwise evaluation formula for `sincShift2D`. -/
@[simp, grind =]
theorem sincShift2D_apply {N : ℕ} [NeZero N] (δx δy : ℝ) (s : ZMod N × ZMod N → ℂ)
    (p : ZMod N × ZMod N) :
    sincShift2D δx δy s p = ZMod.dft2D.symm (fun k ↦ Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredFreq N k.1 : ℂ) * δx + (centeredFreq N k.2 : ℂ) * δy) / (N : ℂ)) *
      ZMod.dft2D s k) p := by rfl
/-- Shifting by $(0, 0)$ via `sincShift2D` is the identity operator. -/
@[simp]
theorem sincShift2D_zero {N : ℕ} [NeZero N] (s : ZMod N × ZMod N → ℂ) :
    sincShift2D 0 0 s = s := by
  ext p; rw [sincShift2D_apply]
  have hfun : (fun k : ZMod N × ZMod N ↦ Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredFreq N k.1 : ℂ) * (0 : ℝ) + (centeredFreq N k.2 : ℂ) * (0 : ℝ)) / (N : ℂ)) *
      ZMod.dft2D s k) = ZMod.dft2D s := by ext k; simp
  rw [hfun]; exact congrFun (ZMod.dft2D.symm_apply_apply s) p
/-- **Semigroup composition law for `sincShift2D`**. -/
theorem sincShift2D_comp {N : ℕ} [NeZero N] (δx₁ δy₁ δx₂ δy₂ : ℝ)
    (s : ZMod N × ZMod N → ℂ) :
    sincShift2D δx₂ δy₂ (sincShift2D δx₁ δy₁ s) = sincShift2D (δx₁ + δx₂) (δy₁ + δy₂) s := by
  ext p; rw [sincShift2D_apply, sincShift2D_apply]
  refine congrFun (congrArg ZMod.dft2D.symm ?_) p; ext k
  have h1 : sincShift2D δx₁ δy₁ s = ZMod.dft2D.symm (fun j ↦ Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredFreq N j.1 : ℂ) * δx₁ + (centeredFreq N j.2 : ℂ) * δy₁) / (N : ℂ)) *
      ZMod.dft2D s j) := by ext q; rw [sincShift2D_apply]
  rw [h1, ZMod.dft2D.apply_symm_apply, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
/-- **Exact fractional shift invertibility** of `sincShift2D`. -/
theorem sincShift2D_neg_comp {N : ℕ} [NeZero N] (δx δy : ℝ) (s : ZMod N × ZMod N → ℂ) :
    sincShift2D (-δx) (-δy) (sincShift2D δx δy s) = s := by
  rw [sincShift2D_comp, add_neg_cancel, add_neg_cancel, sincShift2D_zero]
/-- **Exact half-pixel invertibility of `sincShift2D`**. -/
theorem sincShift2D_half_comp_neg_half {N : ℕ} [NeZero N] (s : ZMod N × ZMod N → ℂ) :
    sincShift2D (-1 / 2) 0 (sincShift2D (1 / 2) 0 s) = s := by
  have h := sincShift2D_neg_comp (1 / 2) 0 s
  rwa [show -(1 / 2 : ℝ) = -1 / 2 by norm_num, neg_zero] at h

private lemma phase_intCast_eq_stdAddChar {N : ℕ} [NeZero N] (a b : ℤ) (k : ZMod N × ZMod N) :
    Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredFreq N k.1 : ℂ) * (a : ℂ) + (centeredFreq N k.2 : ℂ) * (b : ℂ)) / (N : ℂ)) =
      (ZMod.stdAddChar (-((a : ZMod N) * k.1)) : ℂ) *
        (ZMod.stdAddChar (-((b : ZMod N) * k.2)) : ℂ) := by
  have ha : -((a : ZMod N) * k.1) = (((-(a * centeredFreq N k.1) : ℤ)) : ZMod N) := by
    push_cast; simp
  have hb : -((b : ZMod N) * k.2) = (((-(b * centeredFreq N k.2) : ℤ)) : ZMod N) := by
    push_cast; simp
  rw [ha, hb, ZMod.stdAddChar_coe, ZMod.stdAddChar_coe, ← Complex.exp_add]; congr 1; push_cast; ring

/-- **Exact integer-shift agreement with cyclic translation**. -/
theorem sincShift2D_intCast {N : ℕ} [NeZero N] (a b : ℤ) (s : ZMod N × ZMod N → ℂ)
    (p : ZMod N × ZMod N) :
    sincShift2D (a : ℝ) (b : ℝ) s p = s (p.1 - (a : ZMod N), p.2 - (b : ZMod N)) := by
  rw [sincShift2D_apply]
  let s' : ZMod N × ZMod N → ℂ := fun q ↦ s (q.1 - (a : ZMod N), q.2 - (b : ZMod N))
  suffices hspec : (fun k : ZMod N × ZMod N ↦ Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredFreq N k.1 : ℂ) * (a : ℝ) + (centeredFreq N k.2 : ℂ) * (b : ℝ)) / (N : ℂ)) *
      ZMod.dft2D s k) = ZMod.dft2D s' by
    rw [hspec]; exact congrFun (ZMod.dft2D.symm_apply_apply s') p
  ext k; rw [Complex.ofReal_intCast, Complex.ofReal_intCast, phase_intCast_eq_stdAddChar,
    ZMod.dft2D_apply, ZMod.dft2D_apply, Finset.mul_sum]
  refine Finset.sum_bij (fun q _ ↦ (q.1 + (a : ZMod N), q.2 + (b : ZMod N)))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Prod.ext (add_right_cancel (Prod.mk.inj h).1)
      (add_right_cancel (Prod.mk.inj h).2))
    (fun q' _ ↦
      ⟨(q'.1 - (a : ZMod N), q'.2 - (b : ZMod N)), Finset.mem_univ _, by ext <;> simp⟩)
    fun q _ ↦ ?_
  dsimp only [s']; rw [add_sub_cancel_right, add_sub_cancel_right, smul_eq_mul, smul_eq_mul,
    ← mul_assoc]; congr 1
  have hchar (c x y : ZMod N) : (ZMod.stdAddChar (-(c * y)) : ℂ) *
      (ZMod.stdAddChar (-(x * y)) : ℂ) = (ZMod.stdAddChar (-((x + c) * y)) : ℂ) := by
    rw [← AddChar.map_add_eq_mul]; congr 2; ring
  calc (ZMod.stdAddChar (-((a : ZMod N) * k.1)) : ℂ) *
        (ZMod.stdAddChar (-((b : ZMod N) * k.2)) : ℂ) *
        ((ZMod.stdAddChar (-(q.1 * k.1)) : ℂ) * (ZMod.stdAddChar (-(q.2 * k.2)) : ℂ))
      = ((ZMod.stdAddChar (-((a : ZMod N) * k.1)) : ℂ) * (ZMod.stdAddChar (-(q.1 * k.1)) : ℂ)) *
        ((ZMod.stdAddChar (-((b : ZMod N) * k.2)) : ℂ) * (ZMod.stdAddChar (-(q.2 * k.2)) : ℂ)) := by
          ring
    _ = _ := by rw [hchar, hchar]

/-- **Plancherel $\ell^2$-isometry of `sincShift2D`**. -/
theorem sum_norm_sincShift2D_sq_eq {N : ℕ} [NeZero N] (δx δy : ℝ) (s : ZMod N × ZMod N → ℂ) :
    ∑ p : ZMod N × ZMod N, ‖sincShift2D δx δy s p‖ ^ 2 = ∑ p : ZMod N × ZMod N, ‖s p‖ ^ 2 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  refine mul_left_cancel₀ (by positivity : (N * N : ℝ) ≠ 0) ?_
  rw [← ZMod.sum_norm_dft2D_sq_eq (sincShift2D δx δy s), ← ZMod.sum_norm_dft2D_sq_eq s]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : sincShift2D δx δy s = ZMod.dft2D.symm (fun j ↦ Complex.exp (-2 * Real.pi * Complex.I *
      ((centeredFreq N j.1 : ℂ) * δx + (centeredFreq N j.2 : ℂ) * δy) / (N : ℂ)) *
      ZMod.dft2D s j) := by ext q; rw [sincShift2D_apply]
  rw [h1, ZMod.dft2D.apply_symm_apply, norm_mul]
  have harg : -2 * Real.pi * Complex.I *
      ((centeredFreq N k.1 : ℂ) * δx + (centeredFreq N k.2 : ℂ) * δy) / (N : ℂ) =
      (((-2 * Real.pi * ((centeredFreq N k.1 : ℝ) * δx + (centeredFreq N k.2 : ℝ) * δy) /
        (N : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [harg, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Extract a $P \times P$ local patch anchored at `origin : ℤ × ℤ`. -/
def extractPatch2D (P : ℕ) (origin : ℤ × ℤ) (s : ℤ × ℤ → ℂ) (q : ZMod P × ZMod P) : ℂ :=
  s (origin.1 + (q.1.val : ℤ), origin.2 + (q.2.val : ℤ))
/-- Local patch-wise discrete sinc shift operator on $P \times P$ patches (e.g., $P = 7$). -/
noncomputable def patchSincShift2D {P : ℕ} [NeZero P] (origin : ℤ × ℤ) (δx δy : ℝ)
    (s : ℤ × ℤ → ℂ) : ZMod P × ZMod P → ℂ :=
  sincShift2D δx δy (extractPatch2D P origin s)
/-- Write a $P \times P$ patch back into $[o_1, o_1 + P) \times [o_2, o_2 + P)$, else `fallback`. -/
def embedPatch2D (P : ℕ) (origin : ℤ × ℤ)
    (patch : ZMod P × ZMod P → ℂ) (fallback : ℤ × ℤ → ℂ) (p : ℤ × ℤ) : ℂ :=
  if 0 ≤ p.1 - origin.1 ∧ p.1 - origin.1 < (P : ℤ) ∧
      0 ≤ p.2 - origin.2 ∧ p.2 - origin.2 < (P : ℤ) then
    patch (((p.1 - origin.1 : ℤ) : ZMod P), ((p.2 - origin.2 : ℤ) : ZMod P))
  else fallback p
/-- Full-grid local patch sinc shift operator on the $P \times P$ window at `origin`. -/
noncomputable def applyPatchSincShift2D {P : ℕ} [NeZero P] (origin : ℤ × ℤ) (δx δy : ℝ)
    (s : ℤ × ℤ → ℂ) : ℤ × ℤ → ℂ :=
  embedPatch2D P origin (patchSincShift2D origin δx δy s) s
private lemma extractPatch2D_embedPatch2D {P : ℕ} [NeZero P] (origin : ℤ × ℤ)
    (patch : ZMod P × ZMod P → ℂ) (fallback : ℤ × ℤ → ℂ) :
    extractPatch2D P origin (embedPatch2D P origin patch fallback) = patch := by
  ext ⟨q₁, q₂⟩; simp only [extractPatch2D, embedPatch2D, add_sub_cancel_left]
  rw [ite_eq_left ⟨Nat.cast_nonneg _, Int.ofNat_lt.mpr q₁.val_lt,
    Nat.cast_nonneg _, Int.ofNat_lt.mpr q₂.val_lt⟩,
    Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
/-- **Exact patch-wise invertibility of `patchSincShift2D`**. -/
theorem patchSincShift2D_neg_comp {P : ℕ} [NeZero P] (origin : ℤ × ℤ) (δx δy : ℝ)
    (s : ℤ × ℤ → ℂ) :
    sincShift2D (-δx) (-δy) (patchSincShift2D origin δx δy s) = extractPatch2D P origin s :=
  sincShift2D_neg_comp δx δy (extractPatch2D P origin s)
/-- **Patch-wise $\ell^2$-energy conservation** of `patchSincShift2D`. -/
theorem sum_norm_patchSincShift2D_sq_eq {P : ℕ} [NeZero P] (origin : ℤ × ℤ) (δx δy : ℝ)
    (s : ℤ × ℤ → ℂ) :
    ∑ q : ZMod P × ZMod P, ‖patchSincShift2D origin δx δy s q‖ ^ 2 =
      ∑ q : ZMod P × ZMod P, ‖extractPatch2D P origin s q‖ ^ 2 :=
  sum_norm_sincShift2D_sq_eq δx δy (extractPatch2D P origin s)
/-- **Exact global invertibility of `applyPatchSincShift2D`** on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem applyPatchSincShift2D_neg_comp {P : ℕ} [NeZero P] (origin : ℤ × ℤ) (δx δy : ℝ)
    (s : ℤ × ℤ → ℂ) :
    applyPatchSincShift2D (P := P) origin (-δx) (-δy)
        (applyPatchSincShift2D (P := P) origin δx δy s) = s := by
  ext p; rw [applyPatchSincShift2D, applyPatchSincShift2D, patchSincShift2D,
    extractPatch2D_embedPatch2D, patchSincShift2D_neg_comp (P := P), embedPatch2D]
  split_ifs with hp
  · simp only [extractPatch2D]
    have hcoord (z : ℤ) (hz0 : 0 ≤ z) (hzP : z < (P : ℤ)) : ((z : ZMod P).val : ℤ) = z := by
      have hcast : ((z : ZMod P)) = ((z.toNat : ℕ) : ZMod P) := by
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hz0]
      rw [hcast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega), Int.toNat_of_nonneg hz0]
    rw [hcoord _ hp.1 hp.2.1, hcoord _ hp.2.2.1 hp.2.2.2, add_sub_cancel, add_sub_cancel]
  · simp only [embedPatch2D, hp, ↓reduceIte]
/-- Specialization of `applyPatchSincShift2D_neg_comp` to $7 \times 7$ patches ($P = 7$). -/
theorem applyPatchSincShift2D_seven_neg_comp (origin : ℤ × ℤ) (δx δy : ℝ) (s : ℤ × ℤ → ℂ) :
    applyPatchSincShift2D (P := 7) origin (-δx) (-δy)
        (applyPatchSincShift2D (P := 7) origin δx δy s) = s :=
  applyPatchSincShift2D_neg_comp origin δx δy s

end DiscreteShifts

end Papers.arxiv_2404_07576

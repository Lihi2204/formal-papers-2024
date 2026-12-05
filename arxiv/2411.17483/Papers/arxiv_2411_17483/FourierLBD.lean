module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Schäfer, Jakob Brand, Ulf Leser,
   Botao Peng, Themis Palpanas, "Fast and Exact Similarity Search in less than a Blink of an
   Eye", arXiv:2411.17483, https://arxiv.org/abs/2411.17483. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17483.Defs

import CslibFrontier.Foundations.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unitary DFT, Feature-Selected DFT, and PAA Lower Bounding Distances (`arXiv:2411.17483`)

Formalizes the Discrete Fourier Transform Euclidean lower-bounding distance (Equation (1),
`eq:DFT`, `main.tex:296-305`), its extension to arbitrary variance-selected subsets of real and
imaginary Fourier coefficients (`main.tex:287-295, 394`), the vanishing of the DC coefficient for
z-normalized series (`main.tex:304, 312`), sharpness of the half-spectrum threshold `l < n / 2`
at the Nyquist frequency, and the Piecewise Aggregate Approximation (PAA) Euclidean lower bound
(`main.tex:139, 224-228, 234`).

The unitary DFT is defined directly from Mathlib's `ZMod.dft` (`Mathlib.Analysis.Fourier.ZMod`)
and Parseval's identity is proved via `CslibFrontier`'s unitary norm-preservation theorem
`Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self`.

## Main definitions

- `unitaryDft`: the `(√n)⁻¹`-normalized Discrete Fourier Transform on `DataSeries n`.
- `FourierPart`, `FourierFeature`, `featureWeight`, `featureVal`: real/imaginary half-spectrum
  Fourier features and their Parseval multiplicities (`1` at DC and Nyquist, `2` strictly inside
  the half-spectrum).
- `selectedDftLbdSq`, `selectedDftLbd`: squared and unsquared DFT LBD over any feature subset `F`.
- `dftLbdSq`, `dftLbd`: Equation (1) prefix DFT LBD (`main.tex:300-302`).
- `paa`, `paaLbdSq`, `paaLbd`: Piecewise Aggregate Approximation and its Euclidean LBD.

## Main results

- `unitaryDft_parseval`: Parseval's identity
  `∑ k, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 = edSq A B`.
- `unitaryDft_conj_symm`: conjugate symmetry for real data series.
- `unitaryDft_zero_zNormalize`: the DC coefficient of `zNormalize A` is `0` (`main.tex:304, 312`).
- `selectedDftLbdSq_allHalfSpectrum_eq_edSq` and `selectedDftLbdSq_le_edSq`: full half-spectrum
  real/imaginary Parseval identity and lower-bounding property for any subset `F` of features.
- `dftLbdSq_le_edSq`, `dftLbdSq_le_edSq_of_lt_half`, `dftLbd_le_ed`: Equation (1) (`main.tex:301`).
- `dftLbdSq_nyquist_sharpness`: concrete z-normalized counterexample in `DataSeries 4` showing that
  doubling the Nyquist term (`k = n / 2`) violates `d_{DFT}^2 ≤ d_{ED}^2`.
- `paaLbdSq_le_edSq`, `paaLbd_isLowerBoundingDistance`: PAA Euclidean lower bound (`main.tex:139`).
-/

public section

namespace Papers.arxiv_2411_17483

open scoped Matrix

/-! ### Unitary Discrete Fourier Transform (`Mathlib.Analysis.Fourier.ZMod`) -/

private noncomputable def seriesToZMod {n : ℕ} [NeZero n] (A : DataSeries n) : ZMod n → ℂ :=
  fun j ↦ (A ⟨j.val, ZMod.val_lt j⟩ : ℂ)

/-- Unitary (`(√n)⁻¹`-normalized) Discrete Fourier Transform of a real data series `A`,
built directly on Mathlib's `ZMod.dft`. -/
noncomputable def unitaryDft {n : ℕ} [NeZero n] (A : DataSeries n) (k : Fin n) : ℂ :=
  ((Real.sqrt n : ℂ)⁻¹) * ZMod.dft (seriesToZMod A) (k.val : ZMod n)

/-- Coordinate expansion of `unitaryDft` in terms of `ZMod.stdAddChar`. -/
private theorem unitaryDft_eq_sum {n : ℕ} [NeZero n] (A : DataSeries n) (k : Fin n) :
    unitaryDft A k =
      ((Real.sqrt n : ℂ)⁻¹) *
        ∑ t : Fin n,
          ZMod.stdAddChar (-((t.val : ZMod n) * (k.val : ZMod n))) * (A t : ℂ) := by
  rw [unitaryDft, ZMod.dft_apply]
  congr 1
  let e : Fin n ≃ ZMod n :=
    { toFun := fun t ↦ (t.val : ZMod n)
      invFun := fun j ↦ ⟨j.val, ZMod.val_lt j⟩
      left_inv := fun t ↦ Fin.ext (ZMod.val_natCast_of_lt t.isLt)
      right_inv := fun j ↦ ZMod.natCast_zmod_val j }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  have ht : (⟨(e t).val, ZMod.val_lt (e t)⟩ : Fin n) = t := Fin.ext (ZMod.val_natCast_of_lt t.isLt)
  change ZMod.stdAddChar (-(e t * (k.val : ZMod n))) •
      (A ⟨(e t).val, ZMod.val_lt (e t)⟩ : ℂ) = _
  rw [ht, smul_eq_mul]
  rfl

/-- Explicit textbook exponential formula for `unitaryDft`:
`unitaryDft A k = (√n)⁻¹ * ∑ t : Fin n, exp (-2πi * t * k / n) * A t`. -/
theorem unitaryDft_apply_exp {n : ℕ} [NeZero n] (A : DataSeries n) (k : Fin n) :
    unitaryDft A k =
      ((Real.sqrt n : ℂ)⁻¹) *
        ∑ t : Fin n,
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (t.val : ℂ) * (k.val : ℂ) / (n : ℂ)) *
            (A t : ℂ) := by
  rw [unitaryDft_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  congr 1
  have hcast : (-((t.val : ZMod n) * (k.val : ZMod n))) =
      (((-(t.val * k.val : ℤ)) : ℤ) : ZMod n) := by
    push_cast; ring
  rw [hcast, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

/-- The DC (`k = 0`) unitary DFT coefficient equals `(√n)⁻¹ * ∑ t, A t`. -/
theorem unitaryDft_zero {n : ℕ} [NeZero n] (A : DataSeries n) :
    unitaryDft A ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ =
      ((Real.sqrt n : ℂ)⁻¹) * ∑ t : Fin n, (A t : ℂ) := by
  rw [unitaryDft_eq_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  simp

/-- The DC coefficient vanishes whenever the series has zero mean. -/
theorem unitaryDft_zero_of_seriesMean_eq_zero {n : ℕ} [NeZero n] {A : DataSeries n}
    (hmean : seriesMean A = 0) :
    unitaryDft A ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 0 := by
  rw [unitaryDft_zero, ← Complex.ofReal_sum, sum_eq_card_mul_seriesMean, hmean, mul_zero,
    Complex.ofReal_zero, mul_zero]

/-- The DC coefficient of any z-normalized series is `0` (`main.tex:304, 312`). -/
theorem unitaryDft_zero_zNormalize {n : ℕ} [NeZero n] (A : DataSeries n) :
    unitaryDft (zNormalize A) ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ = 0 :=
  unitaryDft_zero_of_seriesMean_eq_zero (seriesMean_zNormalize A)

/-- Unitary DFT is additive under subtraction of data series. -/
theorem unitaryDft_sub {n : ℕ} [NeZero n] (A B : DataSeries n) (k : Fin n) :
    unitaryDft (A - B) k = unitaryDft A k - unitaryDft B k := by
  have hsub : seriesToZMod (A - B) = seriesToZMod A - seriesToZMod B := by
    ext j
    simp [seriesToZMod]
  rw [unitaryDft, unitaryDft, unitaryDft, hsub, map_sub, Pi.sub_apply, mul_sub]

private lemma star_stdAddChar {n : ℕ} [NeZero n] (x : ZMod n) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  rw [ZMod.stdAddChar_apply, ZMod.stdAddChar_apply, AddChar.map_neg_eq_inv]
  exact (Circle.coe_inv_eq_conj (ZMod.toCircle x)).symm

/-- Conjugate symmetry of the unitary DFT for real data series: for `0 < k`,
`unitaryDft A (n - k) = conj (unitaryDft A k)`. -/
theorem unitaryDft_conj_symm {n : ℕ} [NeZero n] (A : DataSeries n) {k : Fin n} (hk : 0 < k.val) :
    unitaryDft A ⟨n - k.val, by omega⟩ = starRingEnd ℂ (unitaryDft A k) := by
  rw [unitaryDft_eq_sum, unitaryDft_eq_sum, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [map_mul, Complex.conj_ofReal, star_stdAddChar]
  congr 2
  have hneg : ((n - k.val : ℕ) : ZMod n) = -(k.val : ZMod n) := by
    apply eq_neg_of_add_eq_zero_left
    rw [← Nat.cast_add, Nat.sub_add_cancel k.isLt.le, ZMod.natCast_self]
  rw [hneg]
  ring

/-- The unitary DFT is real-valued at DC (`k = 0`) and at the Nyquist frequency (`2 * k = n`). -/
theorem unitaryDft_im_eq_zero_of_dc_or_nyquist {n : ℕ} [NeZero n] (A : DataSeries n) {k : Fin n}
    (hk : k.val = 0 ∨ 2 * k.val = n) :
    (unitaryDft A k).im = 0 := by
  have hconj : starRingEnd ℂ (unitaryDft A k) = unitaryDft A k := by
    rcases hk with h0 | hnyq
    · have hk0 : k = ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ := Fin.ext h0
      rw [hk0, unitaryDft_zero, ← Complex.ofReal_sum, map_mul, map_inv₀, Complex.conj_ofReal,
        Complex.conj_ofReal]
    · have hpos : 0 < k.val := by omega
      have hself : (⟨n - k.val, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      have hsym := unitaryDft_conj_symm A hpos
      rw [hself] at hsym
      exact hsym.symm
  exact Complex.conj_eq_iff_im.mp hconj

/-- Squared norm equality for conjugate-symmetric DFT coefficients (`0 < k`). -/
theorem norm_unitaryDft_sub_sq_conj_symm {n : ℕ} [NeZero n] (A B : DataSeries n) {k : Fin n}
    (hk : 0 < k.val) :
    ‖unitaryDft A ⟨n - k.val, by omega⟩ - unitaryDft B ⟨n - k.val, by omega⟩‖ ^ 2 =
      ‖unitaryDft A k - unitaryDft B k‖ ^ 2 := by
  rw [unitaryDft_conj_symm A hk, unitaryDft_conj_symm B hk, ← map_sub, RCLike.norm_conj]

private noncomputable def unitaryDftMatrix (n : ℕ) [NeZero n] : Matrix (ZMod n) (ZMod n) ℂ :=
  Matrix.of fun k j ↦ ((Real.sqrt n : ℂ)⁻¹) * ZMod.stdAddChar (-(j * k))

private lemma sum_stdAddChar_mul_eq_ite {n : ℕ} [NeZero n] (d : ZMod n) :
    ∑ k : ZMod n, ZMod.stdAddChar (k * d) = if d = 0 then (n : ℂ) else 0 := by
  let δ : ZMod n → ℂ := Pi.single (0 : ZMod n) (1 : ℂ)
  have hdft1 : ZMod.dft δ = fun _ : ZMod n ↦ (1 : ℂ) := by
    ext k
    rw [ZMod.dft_apply, Finset.sum_eq_single (0 : ZMod n)]
    · simp [δ]
    · intro j _ hj; simp [δ, hj]
    · intro h0; exact absurd (Finset.mem_univ 0) h0
  have hdft2 := congrFun (ZMod.dft_dft δ) (-d)
  rw [hdft1, ZMod.dft_apply] at hdft2
  have hlhs : ∑ k : ZMod n, ZMod.stdAddChar (-(k * -d)) • (1 : ℂ) =
      ∑ k : ZMod n, ZMod.stdAddChar (k * d) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_neg]
  rw [hlhs, neg_neg] at hdft2
  rw [hdft2]
  by_cases hd : d = 0
  · subst hd; simp [δ]
  · simp [δ, hd]

private theorem unitaryDftMatrix_conjTranspose_mul_self (n : ℕ) [NeZero n] :
    (unitaryDftMatrix n)ᴴ * unitaryDftMatrix n = 1 := by
  have hNne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hsqrt_sq : ((Real.sqrt n : ℂ)⁻¹) * ((Real.sqrt n : ℂ)⁻¹) = (n : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg n),
      Complex.ofReal_natCast]
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm (k : ZMod n) :
      (unitaryDftMatrix n)ᴴ i k * unitaryDftMatrix n k j =
        (n : ℂ)⁻¹ * ZMod.stdAddChar (k * (i - j)) := by
    simp only [Matrix.conjTranspose_apply, unitaryDftMatrix, Matrix.of_apply, RCLike.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal, star_stdAddChar]
    rw [mul_mul_mul_comm, hsqrt_sq, ← AddChar.map_add_eq_mul]
    congr 2
    ring
  simp_rw [hterm, ← Finset.mul_sum, sum_stdAddChar_mul_eq_ite]
  by_cases hij : i = j
  · subst hij; simp [hNne]
  · have hsub : i - j ≠ 0 := sub_ne_zero.mpr hij
    simp [hij, hsub]

/-- Parseval's identity for `unitaryDft`: the unitary DFT preserves squared Euclidean distance
between real data series (`∑ k, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 = edSq A B`). -/
theorem unitaryDft_parseval {n : ℕ} [NeZero n] (A B : DataSeries n) :
    ∑ k : Fin n, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 = edSq A B := by
  let ψ : EuclideanSpace ℂ (ZMod n) := WithLp.toLp 2 (seriesToZMod (A - B))
  have hiso := Matrix.norm_toLp_mulVec_of_conjTranspose_mul_self
    (unitaryDftMatrix_conjTranspose_mul_self n) ψ
  have hsq :
      ‖(WithLp.toLp 2 (unitaryDftMatrix n *ᵥ ψ.ofLp) : EuclideanSpace ℂ (ZMod n))‖ ^ 2 =
      ‖ψ‖ ^ 2 := by
    rw [hiso]
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
  let e : Fin n ≃ ZMod n :=
    { toFun := fun t ↦ (t.val : ZMod n)
      invFun := fun j ↦ ⟨j.val, ZMod.val_lt j⟩
      left_inv := fun t ↦ Fin.ext (ZMod.val_natCast_of_lt t.isLt)
      right_inv := fun j ↦ ZMod.natCast_zmod_val j }
  have hlhs : ∑ k : Fin n, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 =
      ∑ k : ZMod n,
        ‖(WithLp.toLp 2 (unitaryDftMatrix n *ᵥ ψ.ofLp) : EuclideanSpace ℂ (ZMod n)) k‖ ^ 2 := by
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← unitaryDft_sub]
    congr 1
    have hmul : (unitaryDftMatrix n *ᵥ ψ.ofLp) (e k) = unitaryDft (A - B) k := by
      rw [Matrix.mulVec, dotProduct, unitaryDft, ZMod.dft_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [unitaryDftMatrix, ψ, e, smul_eq_mul, mul_assoc]
    change ‖unitaryDft (A - B) k‖ = ‖(unitaryDftMatrix n *ᵥ ψ.ofLp) (e k)‖
    rw [hmul]
  have hrhs : ∑ j : ZMod n, ‖ψ j‖ ^ 2 = edSq A B := by
    rw [← Equiv.sum_comp e, edSq_eq_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht : (⟨(e t).val, ZMod.val_lt (e t)⟩ : Fin n) = t :=
      Fin.ext (ZMod.val_natCast_of_lt t.isLt)
    change ‖((A - B) ⟨(e t).val, ZMod.val_lt (e t)⟩ : ℂ)‖ ^ 2 = (A t - B t) ^ 2
    rw [ht, PiLp.sub_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hlhs, hsq, hrhs]

/-! ### Half-Spectrum Real/Imaginary Fourier Features (`main.tex:266, 287-295, 394`) -/

/-- Selector for the real or imaginary component of a complex Fourier coefficient. -/
inductive FourierPart where
  /-- Real part `Re(DFT(A)_k)`. -/
  | re
  /-- Imaginary part `Im(DFT(A)_k)`. -/
  | im
  deriving DecidableEq

/-- A real-valued half-spectrum Fourier feature `(k, part)` with `2 * k ≤ n`, capturing the
real and imaginary Fourier values selected by SOFA's variance-based feature selection
(`main.tex:266, 290-292, 394`). -/
@[ext]
structure FourierFeature (n : ℕ) where
  /-- Frequency index `k ∈ Fin n`. -/
  freq : Fin n
  /-- Non-redundant half-spectrum bound `2 * k ≤ n`. -/
  half_bound : 2 * freq.val ≤ n
  /-- Real or imaginary component selector. -/
  part : FourierPart
  deriving DecidableEq

/-- Canonical Parseval multiplicity of a half-spectrum feature: `1` for self-conjugate frequencies
(`k = 0` or Nyquist `2 * k = n`), and `2` for strictly interior frequencies `0 < k < n / 2`. -/
def featureWeight (n : ℕ) (f : FourierFeature n) : ℝ :=
  if f.freq.val = 0 ∨ 2 * f.freq.val = n then 1 else 2

/-- `featureWeight` is always strictly positive (`1` or `2`). -/
theorem featureWeight_pos (n : ℕ) (f : FourierFeature n) : 0 < featureWeight n f := by
  unfold featureWeight
  split_ifs <;> norm_num

/-- `featureWeight` is always nonnegative. -/
theorem featureWeight_nonneg (n : ℕ) (f : FourierFeature n) : 0 ≤ featureWeight n f :=
  (featureWeight_pos n f).le

/-- `featureWeight` equals `2` for strictly interior frequencies (`0 < k` and `2 * k < n`). -/
theorem featureWeight_eq_two {n : ℕ} {f : FourierFeature n} (h0 : 0 < f.freq.val)
    (hlt : 2 * f.freq.val < n) :
    featureWeight n f = 2 := by
  unfold featureWeight
  split_ifs with h
  · omega
  · rfl

/-- Real-valued evaluation of a `FourierFeature` on a data series `A`. -/
noncomputable def featureVal {n : ℕ} [NeZero n] (A : DataSeries n) (f : FourierFeature n) : ℝ :=
  match f.part with
  | .re => (unitaryDft A f.freq).re
  | .im => (unitaryDft A f.freq).im

/-- Evaluation of a real-part `FourierFeature`. -/
theorem featureVal_re {n : ℕ} [NeZero n] (A : DataSeries n) (k : Fin n) (hk : 2 * k.val ≤ n) :
    featureVal A ⟨k, hk, .re⟩ = (unitaryDft A k).re := by
  rfl

/-- Evaluation of an imaginary-part `FourierFeature`. -/
theorem featureVal_im {n : ℕ} [NeZero n] (A : DataSeries n) (k : Fin n) (hk : 2 * k.val ≤ n) :
    featureVal A ⟨k, hk, .im⟩ = (unitaryDft A k).im := by
  rfl

/-- If the unitary DFT coefficient at `f.freq` vanishes, then `featureVal A f = 0`. -/
theorem featureVal_eq_zero_of_dft_eq_zero {n : ℕ} [NeZero n] {A : DataSeries n}
    {f : FourierFeature n} (h : unitaryDft A f.freq = 0) :
    featureVal A f = 0 := by
  unfold featureVal
  cases f.part <;> simp [h]

/-- Real and imaginary feature differences recover the complex squared norm. -/
theorem featureVal_re_sq_add_im_sq {n : ℕ} [NeZero n] (A B : DataSeries n) (k : Fin n)
    (hk : 2 * k.val ≤ n) :
    (featureVal A ⟨k, hk, .re⟩ - featureVal B ⟨k, hk, .re⟩) ^ 2 +
      (featureVal A ⟨k, hk, .im⟩ - featureVal B ⟨k, hk, .im⟩) ^ 2 =
      ‖unitaryDft A k - unitaryDft B k‖ ^ 2 := by
  simp only [featureVal]
  have h := Complex.sq_norm (unitaryDft A k - unitaryDft B k)
  rw [Complex.normSq_apply] at h
  simp only [Complex.sub_re, Complex.sub_im] at h
  linarith [sq (unitaryDft A k - unitaryDft B k).re, sq (unitaryDft A k - unitaryDft B k).im]

/-- All non-redundant half-spectrum real/imaginary Fourier features of length `n`. -/
def allHalfSpectrumFeatures (n : ℕ) : Finset (FourierFeature n) :=
  (Finset.univ.filter fun k : Fin n ↦ 2 * k.val ≤ n).attach.biUnion fun ⟨k, hk⟩ ↦
    let hbound : 2 * k.val ≤ n := (Finset.mem_filter.mp hk).2
    {⟨k, hbound, .re⟩, ⟨k, hbound, .im⟩}

/-- Every `FourierFeature n` belongs to `allHalfSpectrumFeatures n`. -/
theorem mem_allHalfSpectrumFeatures {n : ℕ} (f : FourierFeature n) :
    f ∈ allHalfSpectrumFeatures n := by
  rw [allHalfSpectrumFeatures, Finset.mem_biUnion]
  refine ⟨⟨f.freq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.half_bound⟩⟩,
    Finset.mem_attach _ _, ?_⟩
  cases hf : f.part
  · have : f = ⟨f.freq, f.half_bound, .re⟩ := by ext <;> simp [hf]
    rw [this]; exact Finset.mem_insert_self _ _
  · have : f = ⟨f.freq, f.half_bound, .im⟩ := by ext <;> simp [hf]
    rw [this]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

/-- Squared DFT lower-bounding distance computed over an arbitrary finset `F` of half-spectrum
real/imaginary Fourier features (`main.tex:287-305, 394`). -/
noncomputable def selectedDftLbdSq {n : ℕ} [NeZero n] (F : Finset (FourierFeature n))
    (A B : DataSeries n) : ℝ :=
  ∑ f ∈ F, featureWeight n f * (featureVal A f - featureVal B f) ^ 2

/-- Sum expansion of `selectedDftLbdSq`. -/
theorem selectedDftLbdSq_eq_sum {n : ℕ} [NeZero n] (F : Finset (FourierFeature n))
    (A B : DataSeries n) :
    selectedDftLbdSq F A B =
      ∑ f ∈ F, featureWeight n f * (featureVal A f - featureVal B f) ^ 2 := by
  rfl

/-- Unsquared DFT lower-bounding distance over feature set `F`. -/
noncomputable def selectedDftLbd {n : ℕ} [NeZero n] (F : Finset (FourierFeature n))
    (A B : DataSeries n) : ℝ :=
  Real.sqrt (selectedDftLbdSq F A B)

/-- `selectedDftLbdSq` is nonnegative. -/
theorem selectedDftLbdSq_nonneg {n : ℕ} [NeZero n] (F : Finset (FourierFeature n))
    (A B : DataSeries n) :
    0 ≤ selectedDftLbdSq F A B :=
  Finset.sum_nonneg fun f _ ↦ mul_nonneg (featureWeight_nonneg n f) (sq_nonneg _)

/-- Adding more Fourier features monotonically tightens `selectedDftLbdSq`. -/
@[gcongr]
theorem selectedDftLbdSq_mono {n : ℕ} [NeZero n] {F₁ F₂ : Finset (FourierFeature n)}
    (hsub : F₁ ⊆ F₂) (A B : DataSeries n) :
    selectedDftLbdSq F₁ A B ≤ selectedDftLbdSq F₂ A B :=
  Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦
    mul_nonneg (featureWeight_nonneg n f) (sq_nonneg _)

/-- Exact Parseval identity in real/imaginary half-spectrum coordinates: summing weighted squared
differences over `allHalfSpectrumFeatures n` recovers `edSq A B` identically. -/
theorem selectedDftLbdSq_allHalfSpectrum_eq_edSq {n : ℕ} [NeZero n] (A B : DataSeries n) :
    selectedDftLbdSq (allHalfSpectrumFeatures n) A B = edSq A B := by
  let S_half : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 2 * k.val ≤ n
  let S_self : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val = 0 ∨ 2 * k.val = n
  let S_int : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ 0 < k.val ∧ 2 * k.val < n
  let S_hi : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ n < 2 * k.val
  have hdisj_biUnion :
      ((S_half.attach : Finset {k // k ∈ S_half}) : Set {k // k ∈ S_half}).PairwiseDisjoint
        (fun x ↦ ({⟨x.1, (Finset.mem_filter.mp x.2).2, .re⟩,
          ⟨x.1, (Finset.mem_filter.mp x.2).2, .im⟩} : Finset (FourierFeature n))) := by
    intro x _ y _ hxy
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro f hfx hfy
    have hkx : f.freq = x.1 := by
      rcases Finset.mem_insert.mp hfx with rfl | hfx'
      · rfl
      · rw [Finset.mem_singleton.mp hfx']
    have hky : f.freq = y.1 := by
      rcases Finset.mem_insert.mp hfy with rfl | hfy'
      · rfl
      · rw [Finset.mem_singleton.mp hfy']
    exact hxy (Subtype.ext (hkx.symm.trans hky))
  have hstep1 : selectedDftLbdSq (allHalfSpectrumFeatures n) A B =
      ∑ k ∈ S_half, (if k.val = 0 ∨ 2 * k.val = n then (1 : ℝ) else 2) *
        ‖unitaryDft A k - unitaryDft B k‖ ^ 2 := by
    rw [selectedDftLbdSq, allHalfSpectrumFeatures, Finset.sum_biUnion hdisj_biUnion]
    have hattach : ∑ x ∈ S_half.attach,
        ∑ f ∈ ({⟨x.1, (Finset.mem_filter.mp x.2).2, .re⟩,
          ⟨x.1, (Finset.mem_filter.mp x.2).2, .im⟩} : Finset (FourierFeature n)),
          featureWeight n f * (featureVal A f - featureVal B f) ^ 2 =
        ∑ x ∈ S_half.attach, (if x.1.val = 0 ∨ 2 * x.1.val = n then (1 : ℝ) else 2) *
          ‖unitaryDft A x.1 - unitaryDft B x.1‖ ^ 2 := by
      refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
      have hne : (⟨k, (Finset.mem_filter.mp hk).2, .re⟩ : FourierFeature n) ≠
          ⟨k, (Finset.mem_filter.mp hk).2, .im⟩ := by
        intro h
        have hp := congrArg FourierFeature.part h
        simp at hp
      rw [Finset.sum_pair hne]
      simp only [featureWeight]
      rw [← mul_add, featureVal_re_sq_add_im_sq]
    rw [hattach]
    exact Finset.sum_attach S_half (fun k ↦
      (if k.val = 0 ∨ 2 * k.val = n then (1 : ℝ) else 2) * ‖unitaryDft A k - unitaryDft B k‖ ^ 2)
  have hhalf_eq : S_half = S_self ∪ S_int := by
    ext k
    simp only [S_half, S_self, S_int, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]
    omega
  have hdisj_si : Disjoint S_self S_int := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_self, S_int, Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    omega
  have hstep2 : ∑ k ∈ S_half, (if k.val = 0 ∨ 2 * k.val = n then (1 : ℝ) else 2) *
        ‖unitaryDft A k - unitaryDft B k‖ ^ 2 =
      (∑ k ∈ S_self, ‖unitaryDft A k - unitaryDft B k‖ ^ 2) +
        2 * ∑ k ∈ S_int, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 := by
    rw [hhalf_eq, Finset.sum_union hdisj_si, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcond := (Finset.mem_filter.mp hk).2
      split_ifs
      exact one_mul _
    · refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hcond := (Finset.mem_filter.mp hk).2
      split_ifs with h
      · omega
      · rfl
  have hhi_eq : ∑ k ∈ S_hi, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 =
      ∑ k ∈ S_int, ‖unitaryDft A k - unitaryDft B k‖ ^ 2 := by
    refine Finset.sum_bij (fun k hk ↦ ⟨n - k.val, by
        have h := (Finset.mem_filter.mp hk).2; omega⟩) ?_ ?_ ?_ ?_
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      simp only [S_int, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k₁ _ k₂ _ heq
      have hval := congrArg Fin.val heq
      dsimp at hval
      exact Fin.ext (by omega)
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      refine ⟨⟨n - k.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    · intro k hk
      have h := (Finset.mem_filter.mp hk).2
      have hpos : 0 < n - k.val := by omega
      have hsym := norm_unitaryDft_sub_sq_conj_symm A B (k := ⟨n - k.val, by omega⟩) hpos
      have hkk : (⟨n - (n - k.val), by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
      rw [hkk] at hsym
      exact hsym
  have huniv_eq : (Finset.univ : Finset (Fin n)) = (S_self ∪ S_int) ∪ S_hi := by
    ext k
    simp only [S_self, S_int, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, true_iff]
    omega
  have hdisj_hi : Disjoint (S_self ∪ S_int) S_hi := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [S_self, S_int, S_hi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at hk1 hk2
    omega
  rw [hstep1, hstep2, ← unitaryDft_parseval, huniv_eq, Finset.sum_union hdisj_hi,
    Finset.sum_union hdisj_si, hhi_eq]
  ring

/-- Lower-bounding property for any subset `F` of half-spectrum real/imaginary Fourier features
(covering both low-pass prefix selection and SOFA's variance-based feature selection,
`main.tex:287-305, 394`). -/
theorem selectedDftLbdSq_le_edSq {n : ℕ} [NeZero n] (F : Finset (FourierFeature n))
    (A B : DataSeries n) :
    selectedDftLbdSq F A B ≤ edSq A B := by
  calc selectedDftLbdSq F A B
      ≤ selectedDftLbdSq (allHalfSpectrumFeatures n) A B :=
        selectedDftLbdSq_mono (fun f _ ↦ mem_allHalfSpectrumFeatures f) A B
    _ = edSq A B := selectedDftLbdSq_allHalfSpectrum_eq_edSq A B

/-- Unsquared feature-selected DFT LBD lower-bounds Euclidean distance (`Definition 4`). -/
theorem selectedDftLbd_le_ed {n : ℕ} [NeZero n] (F : Finset (FourierFeature n))
    (A B : DataSeries n) :
    selectedDftLbd F A B ≤ ed A B := by
  rw [selectedDftLbd, ed_eq_sqrt_edSq]
  exact Real.sqrt_le_sqrt (selectedDftLbdSq_le_edSq F A B)

/-! ### Equation (1): Prefix DFT Lower Bounding Distance (`eq:DFT`, `main.tex:296-305`) -/

/-- Equation (1) (`eq:DFT`, `main.tex:301`): squared prefix DFT lower-bounding distance
`‖a'_0 - b'_0‖^2 + 2 ∑_{i=1}^{l-1} ‖a'_i - b'_i‖^2`. -/
noncomputable def dftLbdSq {n : ℕ} [NeZero n] (l : ℕ) (hl : l ≤ n) (A B : DataSeries n) : ℝ :=
  if 0 < l then
    ‖unitaryDft A ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ -
        unitaryDft B ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩‖ ^ 2 +
      2 * ∑ i : Fin (l - 1),
        ‖unitaryDft A ⟨i.1 + 1, by omega⟩ - unitaryDft B ⟨i.1 + 1, by omega⟩‖ ^ 2
  else 0

/-- Unsquared prefix DFT lower-bounding distance `d_{DFT}(A', B')`. -/
noncomputable def dftLbd {n : ℕ} [NeZero n] (l : ℕ) (hl : l ≤ n) (A B : DataSeries n) : ℝ :=
  Real.sqrt (dftLbdSq l hl A B)

/-- `dftLbdSq` is nonnegative. -/
theorem dftLbdSq_nonneg {n : ℕ} [NeZero n] (l : ℕ) (hl : l ≤ n) (A B : DataSeries n) :
    0 ≤ dftLbdSq l hl A B := by
  unfold dftLbdSq
  split_ifs
  · positivity
  · exact le_rfl

/-- For z-normalized (or zero-mean) series, the DC term `i = 0` vanishes (`main.tex:304`). -/
theorem dftLbdSq_eq_two_mul_of_seriesMean_zero {n : ℕ} [NeZero n] {l : ℕ} (hl0 : 0 < l)
    (hl : l ≤ n) {A B : DataSeries n} (hA : seriesMean A = 0) (hB : seriesMean B = 0) :
    dftLbdSq l hl A B =
      2 * ∑ i : Fin (l - 1),
        ‖unitaryDft A ⟨i.1 + 1, by omega⟩ - unitaryDft B ⟨i.1 + 1, by omega⟩‖ ^ 2 := by
  rw [dftLbdSq]
  split_ifs
  rw [unitaryDft_zero_of_seriesMean_eq_zero hA, unitaryDft_zero_of_seriesMean_eq_zero hB]
  simp

/-- Equation (1) (`eq:DFT`, `main.tex:301`) under the sharp half-spectrum condition
`2 * (l - 1) < n`: `d_{DFT}^2(A', B') ≤ d_{ED}^2(A, B)`. -/
theorem dftLbdSq_le_edSq {n : ℕ} [NeZero n] {l : ℕ} (hl : l ≤ n) (hhalf : 2 * (l - 1) < n)
    (A B : DataSeries n) :
    dftLbdSq l hl A B ≤ edSq A B := by
  unfold dftLbdSq
  split_ifs with h0
  · let S_l : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ k.val < l
    let pairOf (x : {k : Fin n // k ∈ S_l}) : Finset (FourierFeature n) :=
      have hbound : 2 * x.1.val ≤ n := by
        have hklt := (Finset.mem_filter.mp x.2).2
        omega
      {⟨x.1, hbound, .re⟩, ⟨x.1, hbound, .im⟩}
    let F : Finset (FourierFeature n) := S_l.attach.biUnion pairOf
    have hdisj :
        ((S_l.attach : Finset {k // k ∈ S_l}) : Set {k // k ∈ S_l}).PairwiseDisjoint pairOf := by
      intro x _ y _ hxy
      change Disjoint (pairOf x) (pairOf y)
      rw [Finset.disjoint_left]
      intro f hfx hfy
      have hkx : f.freq = x.1 := by
        rcases Finset.mem_insert.mp hfx with rfl | hfx'
        · rfl
        · rw [Finset.mem_singleton.mp hfx']
      have hky : f.freq = y.1 := by
        rcases Finset.mem_insert.mp hfy with rfl | hfy'
        · rfl
        · rw [Finset.mem_singleton.mp hfy']
      exact hxy (Subtype.ext (hkx.symm.trans hky))
    have hF_eq : selectedDftLbdSq F A B =
        ‖unitaryDft A ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩ -
            unitaryDft B ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩‖ ^ 2 +
          2 * ∑ i : Fin (l - 1),
            ‖unitaryDft A ⟨i.1 + 1, by omega⟩ - unitaryDft B ⟨i.1 + 1, by omega⟩‖ ^ 2 := by
      rw [selectedDftLbdSq, Finset.sum_biUnion hdisj]
      have hattach : ∑ x ∈ S_l.attach,
          ∑ f ∈ pairOf x, featureWeight n f * (featureVal A f - featureVal B f) ^ 2 =
          ∑ x ∈ S_l.attach,
            (if x.1.val = 0 then (1 : ℝ) else 2) * ‖unitaryDft A x.1 - unitaryDft B x.1‖ ^ 2 := by
        refine Finset.sum_congr rfl fun ⟨k, hk⟩ _ ↦ ?_
        have hklt := (Finset.mem_filter.mp hk).2
        have hbound : 2 * k.val ≤ n := by omega
        have hne : (⟨k, hbound, .re⟩ : FourierFeature n) ≠ ⟨k, hbound, .im⟩ := by
          intro h
          have hp := congrArg FourierFeature.part h
          simp at hp
        dsimp only [pairOf]
        rw [Finset.sum_pair hne]
        simp only [featureWeight]
        have hno_nyq : 2 * k.val ≠ n := by omega
        simp only [hno_nyq, or_false]
        rw [← mul_add, featureVal_re_sq_add_im_sq]
      rw [hattach, Finset.sum_attach S_l
        (fun k ↦ (if k.val = 0 then (1 : ℝ) else 2) * ‖unitaryDft A k - unitaryDft B k‖ ^ 2)]
      let k0 : Fin n := ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩
      have hk0_mem : k0 ∈ S_l := by simp [S_l, k0, h0]
      rw [← Finset.add_sum_erase _ _ hk0_mem]
      simp only [k0, ↓reduceIte, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_bij (fun k hk ↦ ⟨k.val - 1, by
        have hmem := Finset.mem_erase.mp hk
        have hne : k.val ≠ 0 := fun hz ↦ hmem.1 (Fin.ext hz)
        have hlt := (Finset.mem_filter.mp hmem.2).2
        omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro k₁ hk₁ k₂ hk₂ heq
        have h1ne : k₁.val ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hk₁).1 (Fin.ext hz)
        have h2ne : k₂.val ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hk₂).1 (Fin.ext hz)
        have hv := congrArg Fin.val heq
        dsimp at hv
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨i.1 + 1, by omega⟩, ?_, Fin.ext (by simp)⟩
        rw [Finset.mem_erase]
        refine ⟨by intro h; have hv := congrArg Fin.val h; simp at hv, ?_⟩
        simp only [S_l, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      · intro k hk
        have hne : k.val ≠ 0 := fun hz ↦ (Finset.mem_erase.mp hk).1 (Fin.ext hz)
        have hsub : (⟨k.val - 1 + 1, by omega⟩ : Fin n) = k := Fin.ext (by dsimp; omega)
        rw [hsub]
        split_ifs with hz
        · exact absurd hz hne
        · rfl
    rw [← hF_eq]
    exact selectedDftLbdSq_le_edSq F A B
  · exact edSq_nonneg A B

/-- Equation (1) (`eq:DFT`, `main.tex:299-302`) under the paper's exact stated hypothesis
`l < n / 2`: `d_{DFT}^2(A', B') ≤ d_{ED}^2(A, B)`. -/
theorem dftLbdSq_le_edSq_of_lt_half {n : ℕ} [NeZero n] {l : ℕ} (hl : l < n / 2)
    (A B : DataSeries n) :
    dftLbdSq l (by omega) A B ≤ edSq A B :=
  dftLbdSq_le_edSq (by omega) (by omega) A B

/-- Unsquared Equation (1) lower-bounding distance: `d_{DFT}(A', B') ≤ d_{ED}(A, B)`. -/
theorem dftLbd_le_ed {n : ℕ} [NeZero n] {l : ℕ} (hl : l ≤ n) (hhalf : 2 * (l - 1) < n)
    (A B : DataSeries n) :
    dftLbd l hl A B ≤ ed A B := by
  rw [dftLbd, ed_eq_sqrt_edSq]
  exact Real.sqrt_le_sqrt (dftLbdSq_le_edSq hl hhalf A B)

/-- Sharpness of the half-spectrum condition `2 * (l - 1) < n` (and `l < n / 2`, `main.tex:299`):
for `n = 4` and `l = 3` (which includes the Nyquist frequency `k = 2 = n / 2` with weight `2`),
there exist z-normalized data series `A, B ∈ DataSeries 4` with `dftLbdSq 3 _ A B = 32 > 16 =
edSq A B`. -/
theorem dftLbdSq_nyquist_sharpness :
    ∃ (A B : DataSeries 4),
      IsZNormalized A ∧ IsZNormalized B ∧
      edSq A B < dftLbdSq 3 (by omega) A B := by
  let A : DataSeries 4 := WithLp.toLp 2 ![1, -1, 1, -1]
  let B : DataSeries 4 := WithLp.toLp 2 ![-1, 1, -1, 1]
  have hmeanA : seriesMean A = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [A]
  have hmeanB : seriesMean B = 0 := by
    rw [seriesMean_eq_inv_mul_sum, Fin.sum_univ_four]; norm_num [B]
  have hzA : IsZNormalized A := (isZNormalized_iff A).mpr ⟨hmeanA, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmeanA, Fin.sum_univ_four]
    norm_num [A]⟩
  have hzB : IsZNormalized B := (isZNormalized_iff B).mpr ⟨hmeanB, by
    rw [seriesStd_eq_sqrt_seriesVar, seriesVar_eq_inv_mul_sum, hmeanB, Fin.sum_univ_four]
    norm_num [B]⟩
  have hed : edSq A B = 16 := by
    rw [edSq_eq_sum, Fin.sum_univ_four]; norm_num [A, B]
  have hdft2 : unitaryDft A ⟨2, by omega⟩ - unitaryDft B ⟨2, by omega⟩ = 4 := by
    rw [unitaryDft_eq_sum, unitaryDft_eq_sum, Fin.sum_univ_four, Fin.sum_univ_four]
    have h4 : (Real.sqrt ((4 : ℕ) : ℝ) : ℂ) = 2 := by
      have hsq : Real.sqrt ((4 : ℕ) : ℝ) = 2 := by
        rw [show ((4 : ℕ) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq]; norm_num
    have h0 : ZMod.stdAddChar (0 : ZMod 4) = 1 := AddChar.map_zero_eq_one _
    have h2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
      have hcast : (2 : ZMod 4) = ((2 : ℤ) : ZMod 4) := by decide
      rw [hcast, ZMod.stdAddChar_coe]
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (2 : ℤ) / (4 : ℕ) = Real.pi * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_mul_I]
    have hc0 : -(((0 : Fin 4).val : ZMod 4) * ((⟨2, by omega⟩ : Fin 4).val : ZMod 4)) = 0 := by
      decide
    have hc1 : -(((1 : Fin 4).val : ZMod 4) * ((⟨2, by omega⟩ : Fin 4).val : ZMod 4)) = 2 := by
      decide
    have hc2 : -(((2 : Fin 4).val : ZMod 4) * ((⟨2, by omega⟩ : Fin 4).val : ZMod 4)) = 0 := by
      decide
    have hc3 : -(((3 : Fin 4).val : ZMod 4) * ((⟨2, by omega⟩ : Fin 4).val : ZMod 4)) = 2 := by
      decide
    rw [hc0, hc1, hc2, hc3, h0, h2, h4]
    norm_num [A, B]
  refine ⟨A, B, hzA, hzB, ?_⟩
  rw [hed, dftLbdSq_eq_two_mul_of_seriesMean_zero (by omega) (by omega) hmeanA hmeanB,
    Fin.sum_univ_two]
  have hterm1_nonneg : 0 ≤ ‖unitaryDft A ⟨1, by omega⟩ - unitaryDft B ⟨1, by omega⟩‖ ^ 2 :=
    sq_nonneg _
  have hterm2 : ‖unitaryDft A ⟨2, by omega⟩ - unitaryDft B ⟨2, by omega⟩‖ ^ 2 = 16 := by
    rw [hdft2]; norm_num
  have hge : 32 ≤ 2 * (‖unitaryDft A ⟨1, by omega⟩ - unitaryDft B ⟨1, by omega⟩‖ ^ 2 +
      ‖unitaryDft A ⟨2, by omega⟩ - unitaryDft B ⟨2, by omega⟩‖ ^ 2) := by
    linarith
  exact lt_of_lt_of_le (by norm_num : (16 : ℝ) < 32) hge

/-! ### Piecewise Aggregate Approximation (PAA) LBD (`main.tex:139, 224-228, 234`) -/

/-- Piecewise Aggregate Approximation (PAA, `main.tex:224-225`): divides a data series of length
`l * w` into `l` equal segments of length `w` and records each segment's mean. -/
noncomputable def paa {l w : ℕ} (A : DataSeries (l * w)) : DataSeries l :=
  WithLp.toLp 2 (fun j : Fin l ↦
    (w : ℝ)⁻¹ * ∑ r : Fin w, A ⟨j.val * w + r.val, by
      have hj := j.isLt
      have hr := r.isLt
      calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left hr _
        _ = (j.val + 1) * w := by ring
        _ ≤ l * w := Nat.mul_le_mul_right w hj⟩)

/-- Squared PAA Euclidean lower-bounding distance `w * ∑_{j=1}^l (PAA(A)_j - PAA(B)_j)^2`. -/
noncomputable def paaLbdSq {l : ℕ} (w : ℕ) (A' B' : DataSeries l) : ℝ :=
  (w : ℝ) * edSq A' B'

/-- Unsquared PAA Euclidean lower-bounding distance `√w * d_{ED}(PAA(A), PAA(B))`. -/
noncomputable def paaLbd {l : ℕ} (w : ℕ) (A' B' : DataSeries l) : ℝ :=
  Real.sqrt (w : ℝ) * ed A' B'

/-- Squared PAA lower bound (`main.tex:139, 224-228`):
`w * edSq (paa A) (paa B) ≤ edSq A B` for every segment length `w > 0`. -/
theorem paaLbdSq_le_edSq {l w : ℕ} (hw : 0 < w) (A B : DataSeries (l * w)) :
    paaLbdSq w (paa A) (paa B) ≤ edSq A B := by
  have hw_pos : (0 : ℝ) < (w : ℝ) := Nat.cast_pos.mpr hw
  rw [paaLbdSq, edSq_eq_sum, Finset.mul_sum]
  have hseg (j : Fin l) :
      (w : ℝ) * (paa A j - paa B j) ^ 2 ≤
        ∑ r : Fin w, (A ⟨j.val * w + r.val, by
          calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left r.isLt _
            _ = (j.val + 1) * w := by ring
            _ ≤ l * w := Nat.mul_le_mul_right w j.isLt⟩ -
          B ⟨j.val * w + r.val, by
          calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left r.isLt _
            _ = (j.val + 1) * w := by ring
            _ ≤ l * w := Nat.mul_le_mul_right w j.isLt⟩) ^ 2 := by
    let d : Fin w → ℝ := fun r ↦
      A ⟨j.val * w + r.val, by
        calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left r.isLt _
          _ = (j.val + 1) * w := by ring
          _ ≤ l * w := Nat.mul_le_mul_right w j.isLt⟩ -
      B ⟨j.val * w + r.val, by
        calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left r.isLt _
          _ = (j.val + 1) * w := by ring
          _ ≤ l * w := Nat.mul_le_mul_right w j.isLt⟩
    let μ : ℝ := paa A j - paa B j
    have hμ : ∑ r : Fin w, d r = (w : ℝ) * μ := by
      have hdiff : μ = (w : ℝ)⁻¹ * ∑ r : Fin w, d r := by
        simp only [μ, paa, WithLp.ofLp_toLp, d, ← mul_sub, ← Finset.sum_sub_distrib]
      rw [hdiff, ← mul_assoc, mul_inv_cancel₀ hw_pos.ne', one_mul]
    have hnonneg : 0 ≤ ∑ r : Fin w, (d r - μ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hexpand : ∑ r : Fin w, (d r - μ) ^ 2 = (∑ r : Fin w, d r ^ 2) - (w : ℝ) * μ ^ 2 := by
      have hterm : ∀ r : Fin w, (d r - μ) ^ 2 = d r ^ 2 - 2 * μ * d r + μ ^ 2 := fun _ ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hμ]
      ring
    linarith
  calc ∑ j : Fin l, (w : ℝ) * (paa A j - paa B j) ^ 2
      ≤ ∑ j : Fin l, ∑ r : Fin w,
          (A ⟨j.val * w + r.val, by
            calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 1) * w := by ring
              _ ≤ l * w := Nat.mul_le_mul_right w j.isLt⟩ -
           B ⟨j.val * w + r.val, by
            calc j.val * w + r.val < j.val * w + w := Nat.add_lt_add_left r.isLt _
              _ = (j.val + 1) * w := by ring
              _ ≤ l * w := Nat.mul_le_mul_right w j.isLt⟩) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hseg j
    _ = edSq A B := by
        rw [edSq_eq_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun p _ ↦ ⟨p.1.val * w + p.2.val, by
            calc p.1.val * w + p.2.val < p.1.val * w + w := Nat.add_lt_add_left p.2.isLt _
              _ = (p.1.val + 1) * w := by ring
              _ ≤ l * w := Nat.mul_le_mul_right w p.1.isLt⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ heq
          have hv := congrArg Fin.val heq
          dsimp at hv
          have hq : p₁.1.val = p₂.1.val := by
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith [p₁.2.isLt, p₂.2.isLt]
          have hr : p₁.2.val = p₂.2.val := by
            rw [hq] at hv; exact Nat.add_left_cancel hv
          exact Prod.ext (Fin.ext hq) (Fin.ext hr)
        · intro t _
          have ht_lt : t.val < w * l := Nat.lt_of_lt_of_eq t.isLt (Nat.mul_comm l w)
          refine ⟨(⟨t.val / w, Nat.div_lt_of_lt_mul ht_lt⟩,
            ⟨t.val % w, Nat.mod_lt _ hw⟩), Finset.mem_univ _, ?_⟩
          apply Fin.ext
          dsimp
          rw [mul_comm, Nat.div_add_mod]
        · intro _ _; rfl

/-- PAA with `paaLbd` satisfies Definition 4 (`IsLowerBoundingDistance`) for Euclidean distance
(`main.tex:139, 224-228`). -/
theorem paaLbd_isLowerBoundingDistance {l w : ℕ} (hw : 0 < w) :
    IsLowerBoundingDistance (paa (l := l) (w := w)) ed (paaLbd w) := by
  rw [isLowerBoundingDistance_iff]
  intro A B
  rw [paaLbd, ed_eq_sqrt_edSq, ed_eq_sqrt_edSq, ← Real.sqrt_mul (Nat.cast_nonneg w)]
  exact Real.sqrt_le_sqrt (paaLbdSq_le_edSq hw A B)

end Papers.arxiv_2411_17483

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Mao, Anqi Dong, Ziqin He, Yidan Mei,
   Can Chen, "Data-driven Analysis of T-Product-based Dynamical Systems", arXiv:2410.20541 (v1),
   https://arxiv.org/abs/2410.20541v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20541.ControllabilityBridge

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Data Informativity for Controllability and Stabilizability of TPDSs

This module formalizes the data-informativity criteria for controllability and stabilizability in
Section 3.3 (`Controllability & Stabilizability`) of Mao–Dong–He–Mei–Chen (`arXiv:2410.20541v1`):

1. **Data informativity for controllability**:
   - `proposition_3_controllability`: under data consistency `IsDataConsistentControlled U₀ X₀ X₁`,
     `(U₀, X₀, X₁)` are informative for controllability if and only if
     `((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank = n * r`
     for every `lam : ℂ`.
   - `corollary_5_controllability_fourierSlices` and `corollary_5_controllability_svd`:
     equivalent Fourier block-diagonal rank and Fourier singular-value characterizations.
2. **Data informativity for stabilizability**:
   - `proposition_stabilizability`, `corollary_6_stabilizability_fourierSlices`, and
     `corollary_6_stabilizability_svd`: necessary and sufficient conditions requiring full row rank
     `n * r` for every `lam : ℂ` with `1 ≤ ‖lam‖`.

## Main declarations

- `Papers.arxiv_2410_20541.proposition_3_controllability`,
  `Papers.arxiv_2410_20541.corollary_5_controllability_fourierSlices`,
  `Papers.arxiv_2410_20541.corollary_5_controllability_svd`.
- `Papers.arxiv_2410_20541.proposition_stabilizability`,
  `Papers.arxiv_2410_20541.corollary_6_stabilizability_fourierSlices`,
  `Papers.arxiv_2410_20541.corollary_6_stabilizability_svd`.

## Source correspondence

Compiled source `manuscript.tex` (`arXiv:2410.20541v1`):
- `\label{prop:info_control}` (lines 361–371): `proposition_3_controllability`.
- `\label{coro:con1}` (lines 377–380): `corollary_5_controllability_svd` and
  `corollary_5_controllability_fourierSlices`.
- `\label{coro:con2}` and surrounding text (lines 383–390): `proposition_stabilizability`,
  `corollary_6_stabilizability_fourierSlices`, and `corollary_6_stabilizability_svd`.

## Formalization Notes

1. **Controlled data consistency hypothesis**: Propositions and Corollaries for controllability
   and stabilizability require `IsDataConsistentControlled U₀ X₀ X₁`
   (`∃ A₀ B₀, tProd A₀ X₀ + tProd B₀ U₀ = X₁`).
2. **Input data `U₀` and stability domain `1 ≤ ‖λ‖` in Corollary 6**:
   line 384 omits `U₀` from `(U₀, X₀, X₁)` and quantifies over all `λ ∈ ℂ` rather than `1 ≤ ‖λ‖`
   (noted separately at line 389).
3. **Dimension and all-entry nonvanishing in Corollary 5**: `n ≤ l * h` and
   all `n * r` entries of the first `n` Fourier singular tuples of `X₁ - λ X₀` must be nonzero.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2410_20541

open TubalTensor

section DataInformativityControl

variable {n m lh r : ℕ}

/-- Entrywise conjugation symmetry `star (fourierSlice T k i j) = fourierSlice T (-k) i j` for any
real third-order tensor `T : Tensor3 ℝ n m r`. -/
private lemma star_fourierSlice_apply_ctrl
    (T : Tensor3 ℝ n m r) (k : Fin r) (i : Fin n) (j : Fin m) :
    star (fourierSlice T k i j) = fourierSlice T (-k) i j := by
  rw [fourierSlice_def, fourierComplexSlice_eq_sum, fourierSlice_def, fourierComplexSlice_eq_sum]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, frontalSlice_apply,
    ofRealTensor_apply, star_sum, star_mul', star_pow, ← Matrix.circulantRoot_neg_eq_star,
    neg_neg, Complex.star_def, Complex.conj_ofReal]

/-- `k`-th complex Fourier slice of `ofRealTensor X₁ - λ • ofRealTensor X₀`. -/
private lemma fourierComplexSlice_sub_smul (X₀ X₁ : Tensor3 ℝ n lh r) (lam : ℂ) (k : Fin r) :
    fourierComplexSlice (ofRealTensor X₁ - lam • ofRealTensor X₀) k =
      fourierSlice X₁ k - lam • fourierSlice X₀ k := by
  ext i j
  rw [fourierComplexSlice_def, fourierSlice_def, fourierComplexSlice_def,
    fourierSlice_def, fourierComplexSlice_def]
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, frontalSlice_apply,
    mode3DFT_def, mode3Prod_apply, Pi.sub_apply, Pi.smul_apply, ofRealTensor_apply,
    Finset.mul_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

variable [NeZero r]

/-- Complex pencil `bcirc(X₁) - λ • bcirc(X₀)` equals
`bcirc(ofRealTensor X₁ - λ • ofRealTensor X₀)`. -/
private lemma bcirc_sub_smul_eq (X₀ X₁ : Tensor3 ℝ n lh r) (lam : ℂ) :
    (bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom =
      bcirc (ofRealTensor X₁ - lam • ofRealTensor X₀) := by
  ext ⟨t, i⟩ ⟨u, j⟩
  simp [bcirc_apply, ofRealTensor_apply, sub_eq_add_neg]

/-- Real rank-one perturbation when `w_real ≠ 0` is real and `X₀_rᵀ *ᵥ rA_r + U₀_rᵀ *ᵥ rB_r = 0`. -/
private lemma exists_real_perturbation_of_real_kernel
    (X₀_r : Matrix (Fin n) (Fin lh) ℝ) (U₀_r : Matrix (Fin m) (Fin lh) ℝ)
    {w_real : Fin n → ℝ} (hw : w_real ≠ 0) (rA_r : Fin n → ℝ) (rB_r : Fin m → ℝ)
    (horth : X₀_rᵀ *ᵥ rA_r + U₀_rᵀ *ᵥ rB_r = 0) :
    ∃ (ΔA_r : Matrix (Fin n) (Fin n) ℝ) (ΔB_r : Matrix (Fin n) (Fin m) ℝ),
      ΔA_r * X₀_r + ΔB_r * U₀_r = 0 ∧
      ΔA_rᵀ *ᵥ w_real = rA_r ∧
      ΔB_rᵀ *ᵥ w_real = rB_r := by
  have hw_coord : ∃ j₀ : Fin n, w_real j₀ ≠ 0 := by
    by_contra h; push Not at h; exact hw (funext h)
  obtain ⟨j₀, hj₀⟩ := hw_coord
  let x : Fin n → ℝ := Pi.single j₀ (w_real j₀)⁻¹
  have hx_dot : ∑ i : Fin n, x i * w_real i = 1 := by
    rw [Finset.sum_eq_single j₀ (fun i _ hi ↦ by simp [x, Pi.single_eq_of_ne hi])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
    simp [x, inv_mul_cancel₀ hj₀]
  refine ⟨Matrix.of fun i j ↦ x i * rA_r j, Matrix.of fun i j ↦ x i * rB_r j, ?_, ?_, ?_⟩
  · ext i c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have h1 : (∑ j : Fin n, x i * rA_r j * X₀_r j c) + (∑ j : Fin m, x i * rB_r j * U₀_r j c) =
        x i * ((X₀_rᵀ *ᵥ rA_r + U₀_rᵀ *ᵥ rB_r) c) := by
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
        Finset.mul_sum, mul_add]
      congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [h1, horth, Pi.zero_apply, mul_zero]
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (∑ i : Fin n, x i * rA_r j * w_real i) = (∑ i : Fin n, x i * w_real i) * rA_r j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hx_dot, one_mul]
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    have h1 : (∑ i : Fin n, x i * rB_r j * w_real i) = (∑ i : Fin n, x i * w_real i) * rB_r j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [h1, hx_dot, one_mul]

/-- Existence of real matrices `ΔA_r, ΔB_r` achieving `(ΔA_r.map ofReal)ᵀ *ᵥ w = rA` and
`(ΔB_r.map ofReal)ᵀ *ᵥ w = rB` when `w.re` and `w.im` are linearly independent over `ℝ`. -/
private lemma exists_real_perturbation_of_complex_kernel
    (X₀_r : Matrix (Fin n) (Fin lh) ℝ) (U₀_r : Matrix (Fin m) (Fin lh) ℝ)
    (w : Fin n → ℂ)
    (hdep : ¬ ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧ α • (fun i ↦ (w i).re) + β • (fun i ↦ (w i).im) = 0)
    (rA : Fin n → ℂ) (rB : Fin m → ℂ)
    (horth : (X₀_r.map Complex.ofRealHom)ᵀ *ᵥ rA + (U₀_r.map Complex.ofRealHom)ᵀ *ᵥ rB = 0) :
    ∃ (ΔA_r : Matrix (Fin n) (Fin n) ℝ) (ΔB_r : Matrix (Fin n) (Fin m) ℝ),
      ΔA_r * X₀_r + ΔB_r * U₀_r = 0 ∧
      (ΔA_r.map Complex.ofRealHom)ᵀ *ᵥ w = rA ∧
      (ΔB_r.map Complex.ofRealHom)ᵀ *ᵥ w = rB := by
  have horth_re : ∀ c : Fin lh,
      ∑ j : Fin n, (rA j).re * X₀_r j c + ∑ j : Fin m, (rB j).re * U₀_r j c = 0 := by
    intro c
    have hc := congrArg Complex.re (congrFun horth c)
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, mul_comm] using hc
  have horth_im : ∀ c : Fin lh,
      ∑ j : Fin n, (rA j).im * X₀_r j c + ∑ j : Fin m, (rB j).im * U₀_r j c = 0 := by
    intro c
    have hc := congrArg Complex.im (congrFun horth c)
    simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, mul_comm] using hc
  let wre : Fin n → ℝ := fun i ↦ (w i).re
  let wim : Fin n → ℝ := fun i ↦ (w i).im
  let a11 : ℝ := ∑ i : Fin n, wre i * wre i
  let a12 : ℝ := ∑ i : Fin n, wre i * wim i
  let a22 : ℝ := ∑ i : Fin n, wim i * wim i
  let detG : ℝ := a11 * a22 - a12 ^ 2
  have hdet_ne : detG ≠ 0 := by
    intro hdet0
    by_cases ha11 : a11 = 0
    · have hwre0 : wre = 0 := by
        ext i
        have hsq := Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_self_nonneg (wre j)) |>.mp
          ha11 i (Finset.mem_univ i)
        exact mul_self_eq_zero.mp hsq
      exact hdep ⟨1, 0, Or.inl one_ne_zero, by
        change (1 : ℝ) • wre + 0 • wim = 0; simp [hwre0]⟩
    · have hcomb0 : ∑ i : Fin n, (a11 * wim i - a12 * wre i) ^ 2 = 0 := by
        have hid : (∑ i : Fin n, (a11 * wim i - a12 * wre i) ^ 2) = a11 * detG := by
          have hterm : ∀ i : Fin n, (a11 * wim i - a12 * wre i) ^ 2 =
              a11 * a11 * (wim i * wim i) - 2 * a11 * a12 * (wre i * wim i) +
                a12 * a12 * (wre i * wre i) := fun i ↦ by ring
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          dsimp only [detG, a11, a12, a22]
          ring
        rw [hid, hdet0, mul_zero]
      have hlin : (-a12) • wre + a11 • wim = 0 := by
        ext i
        have hsq := Finset.sum_eq_zero_iff_of_nonneg
          (fun j _ ↦ sq_nonneg (a11 * wim j - a12 * wre j)) |>.mp hcomb0 i (Finset.mem_univ i)
        have h0 := sq_eq_zero_iff.mp hsq
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        linarith
      exact hdep ⟨-a12, a11, Or.inr ha11, hlin⟩
  let x : Fin n → ℝ := fun i ↦ (a22 * wre i - a12 * wim i) / detG
  let y : Fin n → ℝ := fun i ↦ (-a12 * wre i + a11 * wim i) / detG
  have hx_w : (∑ i : Fin n, (x i : ℂ) * w i) = 1 := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.one_re, x, div_mul_eq_mul_div, ← Finset.sum_div]
      have hnum : (∑ i : Fin n, (a22 * wre i - a12 * wim i) * wre i) = detG := by
        have hterm : ∀ i : Fin n, (a22 * wre i - a12 * wim i) * wre i =
            a22 * (wre i * wre i) - a12 * (wre i * wim i) := fun i ↦ by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [detG, a11, a12, a22]
        ring
      rw [hnum, div_self hdet_ne]
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.one_im, x, div_mul_eq_mul_div, ← Finset.sum_div]
      have hnum : (∑ i : Fin n, (a22 * wre i - a12 * wim i) * wim i) = 0 := by
        have hterm : ∀ i : Fin n, (a22 * wre i - a12 * wim i) * wim i =
            a22 * (wre i * wim i) - a12 * (wim i * wim i) := fun i ↦ by ring
        simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp only [a12, a22]
        ring
      rw [hnum, zero_div]
  have hy_w : (∑ i : Fin n, (y i : ℂ) * w i) = Complex.I := by
    apply Complex.ext
    · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, Complex.I_re, y, div_mul_eq_mul_div, ← Finset.sum_div]
      have hnum : (∑ i : Fin n, (-a12 * wre i + a11 * wim i) * wre i) = 0 := by
        have hterm : ∀ i : Fin n, (-a12 * wre i + a11 * wim i) * wre i =
            (-a12) * (wre i * wre i) + a11 * (wre i * wim i) := fun i ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [a11, a12]
        ring
      rw [hnum, zero_div]
    · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, Complex.I_im, y, div_mul_eq_mul_div, ← Finset.sum_div]
      have hnum : (∑ i : Fin n, (-a12 * wre i + a11 * wim i) * wim i) = detG := by
        have hterm : ∀ i : Fin n, (-a12 * wre i + a11 * wim i) * wim i =
            (-a12) * (wre i * wim i) + a11 * (wim i * wim i) := fun i ↦ by ring
        simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
        dsimp only [detG, a11, a12, a22]
        ring
      rw [hnum, div_self hdet_ne]
  refine ⟨Matrix.of fun i j ↦ x i * (rA j).re + y i * (rA j).im,
    Matrix.of fun i j ↦ x i * (rB j).re + y i * (rB j).im, ?_, ?_, ?_⟩
  · ext i c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    have h1 : (∑ j : Fin n, (x i * (rA j).re + y i * (rA j).im) * X₀_r j c) +
        (∑ j : Fin m, (x i * (rB j).re + y i * (rB j).im) * U₀_r j c) =
        x i * (∑ j : Fin n, (rA j).re * X₀_r j c + ∑ j : Fin m, (rB j).re * U₀_r j c) +
          y i * (∑ j : Fin n, (rA j).im * X₀_r j c + ∑ j : Fin m, (rB j).im * U₀_r j c) := by
      simp only [add_mul, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      have ha1 : (∑ j : Fin n, x i * (rA j).re * X₀_r j c) =
          ∑ j : Fin n, x i * ((rA j).re * X₀_r j c) :=
        Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      have ha2 : (∑ j : Fin n, y i * (rA j).im * X₀_r j c) =
          ∑ j : Fin n, y i * ((rA j).im * X₀_r j c) :=
        Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      have hb1 : (∑ j : Fin m, x i * (rB j).re * U₀_r j c) =
          ∑ j : Fin m, x i * ((rB j).re * U₀_r j c) :=
        Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      have hb2 : (∑ j : Fin m, y i * (rB j).im * U₀_r j c) =
          ∑ j : Fin m, y i * ((rB j).im * U₀_r j c) :=
        Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
      rw [ha1, ha2, hb1, hb2]
      abel
    rw [h1, horth_re c, horth_im c, mul_zero, mul_zero, add_zero]
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, map_add, map_mul, Complex.ofRealHom_eq_coe]
    have hsum : (∑ i : Fin n, ((x i : ℂ) * ((rA j).re : ℂ) +
        (y i : ℂ) * ((rA j).im : ℂ)) * w i) =
        (∑ i : Fin n, (x i : ℂ) * w i) * ((rA j).re : ℂ) +
          (∑ i : Fin n, (y i : ℂ) * w i) * ((rA j).im : ℂ) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hx_w, hy_w, one_mul, mul_comm Complex.I, Complex.re_add_im]
  · ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
      Matrix.of_apply, map_add, map_mul, Complex.ofRealHom_eq_coe]
    have hsum : (∑ i : Fin n, ((x i : ℂ) * ((rB j).re : ℂ) +
        (y i : ℂ) * ((rB j).im : ℂ)) * w i) =
        (∑ i : Fin n, (x i : ℂ) * w i) * ((rB j).re : ℂ) +
          (∑ i : Fin n, (y i : ℂ) * w i) * ((rB j).im : ℂ) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hx_w, hy_w, one_mul, mul_comm Complex.I, Complex.re_add_im]

/-- Construct a consistent pair `(A, B)` with left eigenvector `v ≠ 0` at eigenvalue `lam` in
the left kernel of `bcirc B` from a slice kernel vector `w₀ ≠ 0`. -/
private lemma exists_consistent_uncontrollable_mode_of_slice_ker
    {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r}
    {A₀ : Tensor3 ℝ n n r} {B₀ : Tensor3 ℝ n m r}
    (hdata : tProd A₀ X₀ + tProd B₀ U₀ = X₁)
    (k₀ : Fin r) (lam : ℂ) (w₀ : Fin n → ℂ) (hw₀_ne : w₀ ≠ 0)
    (hw₀_ker : (fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀)ᵀ *ᵥ w₀ = 0)
    (hreal_cond : k₀ = -k₀ →
      (¬ ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        α • (fun i ↦ (w₀ i).re) + β • (fun i ↦ (w₀ i).im) = 0) ∨
      (∃ w_real : Fin n → ℝ, w₀ = (fun i ↦ (w_real i : ℂ)) ∧ lam.im = 0)) :
    ∃ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) (v : Fin r × Fin n → ℂ),
      tProd A X₀ + tProd B U₀ = X₁ ∧ v ≠ 0 ∧
      ((bcirc A)ᵀ.map Complex.ofRealHom) *ᵥ v = lam • v ∧
      ((bcirc B)ᵀ.map Complex.ofRealHom) *ᵥ v = 0 := by
  have hslice_data : fourierSlice X₁ k₀ =
      fourierSlice A₀ k₀ * fourierSlice X₀ k₀ + fourierSlice B₀ k₀ * fourierSlice U₀ k₀ := by
    have h0 := fourierSlice_add_tProd (0 : Tensor3 ℝ n lh r) A₀ X₀ k₀
    have hz : fourierSlice (0 : Tensor3 ℝ n lh r) k₀ = 0 := by
      ext i j
      rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
        mode3Prod_apply]
      simp [ofRealTensor_apply]
    rw [zero_add, hz, zero_add] at h0
    rw [← hdata, fourierSlice_add_tProd, h0]
  let rA : Fin n → ℂ := lam • w₀ - (fourierSlice A₀ k₀)ᵀ *ᵥ w₀
  let rB : Fin m → ℂ := -((fourierSlice B₀ k₀)ᵀ *ᵥ w₀)
  have horth : (fourierSlice X₀ k₀)ᵀ *ᵥ rA + (fourierSlice U₀ k₀)ᵀ *ᵥ rB = 0 := by
    have h1 : (fourierSlice X₀ k₀)ᵀ *ᵥ rA + (fourierSlice U₀ k₀)ᵀ *ᵥ rB =
        -((fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀)ᵀ *ᵥ w₀) := by
      rw [hslice_data]
      dsimp only [rA, rB]
      simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_smul, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        Matrix.mulVec_sub, Matrix.mulVec_neg, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec]
      abel
    rw [h1, hw₀_ker, neg_zero]
  have hex_pert : ∃ (ΔA_k : Matrix (Fin n) (Fin n) ℂ) (ΔB_k : Matrix (Fin n) (Fin m) ℂ),
      (k₀ = -k₀ → ∀ i j, star (ΔA_k i j) = ΔA_k i j) ∧
      (k₀ = -k₀ → ∀ i j, star (ΔB_k i j) = ΔB_k i j) ∧
      ΔA_k * fourierSlice X₀ k₀ + ΔB_k * fourierSlice U₀ k₀ = 0 ∧
      (fourierSlice A₀ k₀ + ΔA_k)ᵀ *ᵥ w₀ = lam • w₀ ∧
      (fourierSlice B₀ k₀ + ΔB_k)ᵀ *ᵥ w₀ = 0 := by
    by_cases hneg : k₀ = -k₀
    · let X₀_r : Matrix (Fin n) (Fin lh) ℝ := (fourierSlice X₀ k₀).map Complex.re
      let U₀_r : Matrix (Fin m) (Fin lh) ℝ := (fourierSlice U₀ k₀).map Complex.re
      have hX₀_map : X₀_r.map Complex.ofRealHom = fourierSlice X₀ k₀ := by
        ext i j
        have him : (fourierSlice X₀ k₀ i j).im = 0 := by
          have hs := star_fourierSlice_apply_ctrl X₀ k₀ i j; rw [← hneg] at hs
          exact Complex.conj_eq_iff_im.mp hs
        exact Complex.ext rfl him.symm
      have hU₀_map : U₀_r.map Complex.ofRealHom = fourierSlice U₀ k₀ := by
        ext i j
        have him : (fourierSlice U₀ k₀ i j).im = 0 := by
          have hs := star_fourierSlice_apply_ctrl U₀ k₀ i j; rw [← hneg] at hs
          exact Complex.conj_eq_iff_im.mp hs
        exact Complex.ext rfl him.symm
      have horth_r : (X₀_r.map Complex.ofRealHom)ᵀ *ᵥ rA +
          (U₀_r.map Complex.ofRealHom)ᵀ *ᵥ rB = 0 := by
        rw [hX₀_map, hU₀_map]; exact horth
      rcases hreal_cond hneg with hdep | ⟨w_real, hw_eq, hlam_im⟩
      · obtain ⟨ΔA_r, ΔB_r, hAB_r, hAw_r, hBw_r⟩ :=
          exists_real_perturbation_of_complex_kernel X₀_r U₀_r w₀ hdep rA rB horth_r
        refine ⟨ΔA_r.map Complex.ofRealHom, ΔB_r.map Complex.ofRealHom,
          fun _ i j ↦ by simp [Matrix.map_apply], fun _ i j ↦ by simp [Matrix.map_apply],
          ?_, ?_, ?_⟩
        · rw [← hX₀_map, ← hU₀_map]
          ext i c
          have h := congrArg Complex.ofReal (congrFun (congrFun hAB_r i) c)
          simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply] using h
        · rw [Matrix.transpose_add, Matrix.add_mulVec, hAw_r]
          dsimp only [rA]; abel
        · rw [Matrix.transpose_add, Matrix.add_mulVec, hBw_r]
          dsimp only [rB]; abel
      · let A₀_r : Matrix (Fin n) (Fin n) ℝ := (fourierSlice A₀ k₀).map Complex.re
        let B₀_r : Matrix (Fin n) (Fin m) ℝ := (fourierSlice B₀ k₀).map Complex.re
        have hA₀_map : A₀_r.map Complex.ofRealHom = fourierSlice A₀ k₀ := by
          ext i j
          have him : (fourierSlice A₀ k₀ i j).im = 0 := by
            have hs := star_fourierSlice_apply_ctrl A₀ k₀ i j; rw [← hneg] at hs
            exact Complex.conj_eq_iff_im.mp hs
          exact Complex.ext rfl him.symm
        have hB₀_map : B₀_r.map Complex.ofRealHom = fourierSlice B₀ k₀ := by
          ext i j
          have him : (fourierSlice B₀ k₀ i j).im = 0 := by
            have hs := star_fourierSlice_apply_ctrl B₀ k₀ i j; rw [← hneg] at hs
            exact Complex.conj_eq_iff_im.mp hs
          exact Complex.ext rfl him.symm
        have hw_real_ne : w_real ≠ 0 := by
          intro h0; apply hw₀_ne; ext i; simp [hw_eq, h0]
        let rA_r : Fin n → ℝ := fun j ↦ (rA j).re
        let rB_r : Fin m → ℝ := fun j ↦ (rB j).re
        have hrA_map : rA = (fun j ↦ (rA_r j : ℂ)) := by
          ext j
          have him : (rA j).im = 0 := by
            dsimp only [rA]; rw [← hA₀_map, hw_eq]
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, hlam_im]
          exact Complex.ext rfl (by simpa using him)
        have hrB_map : rB = (fun j ↦ (rB_r j : ℂ)) := by
          ext j
          have him : (rB j).im = 0 := by
            dsimp only [rB]; rw [← hB₀_map, hw_eq]
            simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply]
          exact Complex.ext rfl (by simpa using him)
        have horth_real : X₀_rᵀ *ᵥ rA_r + U₀_rᵀ *ᵥ rB_r = 0 := by
          ext c
          have hc := congrArg Complex.re (congrFun horth_r c)
          simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply,
            mul_comm, rA_r, rB_r] using hc
        obtain ⟨ΔA_r, ΔB_r, hAB_r, hAw_r, hBw_r⟩ :=
          exists_real_perturbation_of_real_kernel X₀_r U₀_r hw_real_ne rA_r rB_r horth_real
        refine ⟨ΔA_r.map Complex.ofRealHom, ΔB_r.map Complex.ofRealHom,
          fun _ i j ↦ by simp [Matrix.map_apply], fun _ i j ↦ by simp [Matrix.map_apply],
          ?_, ?_, ?_⟩
        · rw [← hX₀_map, ← hU₀_map]
          ext i c
          have h := congrArg Complex.ofReal (congrFun (congrFun hAB_r i) c)
          simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply] using h
        · rw [Matrix.transpose_add, Matrix.add_mulVec]
          have h1 : (ΔA_r.map Complex.ofRealHom)ᵀ *ᵥ w₀ = rA := by
            ext j
            have hj := congrArg Complex.ofReal (congrFun hAw_r j)
            rw [hrA_map, hw_eq]
            simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply] using hj
          rw [h1]; dsimp only [rA]; abel
        · rw [Matrix.transpose_add, Matrix.add_mulVec]
          have h1 : (ΔB_r.map Complex.ofRealHom)ᵀ *ᵥ w₀ = rB := by
            ext j
            have hj := congrArg Complex.ofReal (congrFun hBw_r j)
            rw [hrB_map, hw_eq]
            simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply] using hj
          rw [h1]; dsimp only [rB]; abel
    · have hw_coord : ∃ j₀ : Fin n, w₀ j₀ ≠ 0 := by
        by_contra h; push Not at h; exact hw₀_ne (funext h)
      obtain ⟨j₀, hj₀⟩ := hw_coord
      let a_vec : Fin n → ℂ := Pi.single j₀ (w₀ j₀)⁻¹
      have ha_dot : ∑ i : Fin n, a_vec i * w₀ i = 1 := by
        simp [a_vec, Pi.single_apply, ite_mul, zero_mul, inv_mul_cancel₀ hj₀]
      let ΔA_k : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun i j ↦ a_vec i * rA j
      let ΔB_k : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun i j ↦ a_vec i * rB j
      refine ⟨ΔA_k, ΔB_k, fun h ↦ absurd h hneg, fun h ↦ absurd h hneg, ?_, ?_, ?_⟩
      · ext i c
        simp only [Matrix.add_apply, Matrix.mul_apply, ΔA_k, ΔB_k, Matrix.of_apply,
          Matrix.zero_apply]
        have h1 : (∑ j : Fin n, a_vec i * rA j * fourierSlice X₀ k₀ j c) +
            (∑ j : Fin m, a_vec i * rB j * fourierSlice U₀ k₀ j c) =
            a_vec i * (((fourierSlice X₀ k₀)ᵀ *ᵥ rA + (fourierSlice U₀ k₀)ᵀ *ᵥ rB) c) := by
          simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Finset.mul_sum, mul_add]
          congr 1 <;> refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h1, horth, Pi.zero_apply, mul_zero]
      · rw [Matrix.transpose_add, Matrix.add_mulVec]
        have hΔA : ΔA_kᵀ *ᵥ w₀ = rA := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ΔA_k, Matrix.of_apply]
          have h1 : (∑ i : Fin n, a_vec i * rA j * w₀ i) =
              (∑ i : Fin n, a_vec i * w₀ i) * rA j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, ha_dot, one_mul]
        rw [hΔA]; dsimp only [rA]; abel
      · rw [Matrix.transpose_add, Matrix.add_mulVec]
        have hΔB : ΔB_kᵀ *ᵥ w₀ = rB := by
          ext j
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ΔB_k, Matrix.of_apply]
          have h1 : (∑ i : Fin n, a_vec i * rB j * w₀ i) =
              (∑ i : Fin n, a_vec i * w₀ i) * rB j := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ by ring
          rw [h1, ha_dot, one_mul]
        rw [hΔB]; dsimp only [rB]; abel
  obtain ⟨ΔA_k, ΔB_k, hselfA, hselfB, hAB_k, hAw_k, hBw_k⟩ := hex_pert
  obtain ⟨ΔA, hΔA_k, hΔA_neg, hΔA_other⟩ :=
    exists_real_tensor_fourierSlice_pair k₀ ΔA_k hselfA
  obtain ⟨ΔB, hΔB_k, hΔB_neg, hΔB_other⟩ :=
    exists_real_tensor_fourierSlice_pair k₀ ΔB_k hselfB
  have hcons_pert : tProd (A₀ + ΔA) X₀ + tProd (B₀ + ΔB) U₀ = X₁ := by
    rw [add_tProd, add_tProd, ← add_assoc, add_right_comm (tProd A₀ X₀), hdata]
    suffices h0 : tProd ΔA X₀ + tProd ΔB U₀ = 0 by rw [add_assoc, h0, add_zero]
    apply bcirc_injective
    rw [bcirc_add, bcirc_tProd, bcirc_tProd, bcirc_zero]
    have hmap_inj : Function.Injective
        (Matrix.map · Complex.ofRealHom :
          Matrix (Fin r × Fin n) (Fin r × Fin lh) ℝ → _) := by
      intro M₁ M₂ hm
      ext p q
      exact Complex.ofReal_injective (congrFun (congrFun hm p) q)
    apply hmap_inj
    have hlhs : (bcirc ΔA * bcirc X₀ + bcirc ΔB * bcirc U₀).map Complex.ofRealHom =
        bcirc (ofRealTensor ΔA) * bcirc (ofRealTensor X₀) +
          bcirc (ofRealTensor ΔB) * bcirc (ofRealTensor U₀) := by
      ext ⟨t, i⟩ ⟨u, c⟩
      simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        map_add, Complex.ofRealHom_eq_coe, Complex.ofReal_sum, Complex.ofReal_mul, bcirc_apply,
        ofRealTensor_apply]
    have hzero : (0 : Matrix (Fin r × Fin n) (Fin r × Fin lh) ℝ).map Complex.ofRealHom = 0 := by
      ext p q; simp
    dsimp only
    rw [hlhs, hzero]
    let Dn := Matrix.blockCirculantDFT r (Fin n)
    let Dm := Matrix.blockCirculantDFT r (Fin m)
    let Dlh := Matrix.blockCirculantDFT r (Fin lh)
    have hDn_unit : IsUnit Dn.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin n))
    have hDm_unit : IsUnit Dm.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin m))
    have hDlh_unit : IsUnit Dlh.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin lh))
    have hconj0 : Dn⁻¹ * (bcirc (ofRealTensor ΔA) * bcirc (ofRealTensor X₀) +
        bcirc (ofRealTensor ΔB) * bcirc (ofRealTensor U₀)) * Dlh = 0 := by
      rw [Matrix.mul_add, Matrix.add_mul]
      have hterm1 : Dn⁻¹ * (bcirc (ofRealTensor ΔA) * bcirc (ofRealTensor X₀)) * Dlh =
          (Dn⁻¹ * bcirc (ofRealTensor ΔA) * Dn) * (Dn⁻¹ * bcirc (ofRealTensor X₀) * Dlh) := by
        calc Dn⁻¹ * (bcirc (ofRealTensor ΔA) * bcirc (ofRealTensor X₀)) * Dlh
            = Dn⁻¹ * bcirc (ofRealTensor ΔA) *
                (Dn * (Dn⁻¹ * bcirc (ofRealTensor X₀) * Dlh)) := by
              rw [← Matrix.mul_assoc Dn (Dn⁻¹ * bcirc (ofRealTensor X₀)),
                ← Matrix.mul_assoc Dn, Matrix.mul_nonsing_inv _ hDn_unit, Matrix.one_mul,
                Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      have hterm2 : Dn⁻¹ * (bcirc (ofRealTensor ΔB) * bcirc (ofRealTensor U₀)) * Dlh =
          (Dn⁻¹ * bcirc (ofRealTensor ΔB) * Dm) * (Dm⁻¹ * bcirc (ofRealTensor U₀) * Dlh) := by
        calc Dn⁻¹ * (bcirc (ofRealTensor ΔB) * bcirc (ofRealTensor U₀)) * Dlh
            = Dn⁻¹ * bcirc (ofRealTensor ΔB) *
                (Dm * (Dm⁻¹ * bcirc (ofRealTensor U₀) * Dlh)) := by
              rw [← Matrix.mul_assoc Dm (Dm⁻¹ * bcirc (ofRealTensor U₀)),
                ← Matrix.mul_assoc Dm, Matrix.mul_nonsing_inv _ hDm_unit, Matrix.one_mul,
                Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hterm1, hterm2,
        inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT,
        inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT,
        inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT,
        inv_blockCirculantDFT_mul_bcirc_mul_blockCirculantDFT]
      ext ⟨t, i⟩ ⟨u, c⟩
      simp only [Matrix.add_apply, Matrix.mul_apply, Fintype.sum_prod_type,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.blockDiagonal_apply, Matrix.zero_apply, ← fourierSlice_def]
      have hs1 : (∑ a : Fin r, ∑ j : Fin n,
          (if t = a then fourierSlice ΔA t i j else 0) *
            if a = u then fourierSlice X₀ a j c else 0) =
          if t = u then (fourierSlice ΔA t * fourierSlice X₀ t) i c else 0 := by
        by_cases htu : t = u
        · subst htu
          simp only [↓reduceIte, Matrix.mul_apply]
          rw [Finset.sum_eq_single t
            (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by simp [ha])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp
        · simp only [htu, ↓reduceIte]
          exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            by_cases hta : t = a
            · subst hta; simp [htu]
            · simp [hta]
      have hs2 : (∑ a : Fin r, ∑ j : Fin m,
          (if t = a then fourierSlice ΔB t i j else 0) *
            if a = u then fourierSlice U₀ a j c else 0) =
          if t = u then (fourierSlice ΔB t * fourierSlice U₀ t) i c else 0 := by
        by_cases htu : t = u
        · subst htu
          simp only [↓reduceIte, Matrix.mul_apply]
          rw [Finset.sum_eq_single t
            (fun a _ ha ↦ Finset.sum_eq_zero fun j _ ↦ by simp [ha])
            (fun hm ↦ absurd (Finset.mem_univ _) hm)]
          simp
        · simp only [htu, ↓reduceIte]
          exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ by
            by_cases hta : t = a
            · subst hta; simp [htu]
            · simp [hta]
      rw [hs1, hs2]
      by_cases htu : t = u
      · subst htu
        simp only [↓reduceIte]
        by_cases htk : t = k₀
        · subst htk; rw [hΔA_k, hΔB_k]; exact congrFun (congrFun hAB_k i) c
        · by_cases htneg : t = -k₀
          · subst htneg
            have hne : k₀ ≠ -k₀ := fun h ↦ htk h.symm
            rw [hΔA_neg hne, hΔB_neg hne]
            have hX₀_conj : fourierSlice X₀ (-k₀) = (fourierSlice X₀ k₀).map star := by
              ext a b; exact (star_fourierSlice_apply_ctrl X₀ k₀ a b).symm
            have hU₀_conj : fourierSlice U₀ (-k₀) = (fourierSlice U₀ k₀).map star := by
              ext a b; exact (star_fourierSlice_apply_ctrl U₀ k₀ a b).symm
            rw [hX₀_conj, hU₀_conj]
            have hstar0 := congrArg star (congrFun (congrFun hAB_k i) c)
            simpa [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, star_sum, star_mul']
              using hstar0
          · rw [hΔA_other t htk htneg, hΔB_other t htk htneg]
            simp
      · simp [htu]
    calc bcirc (ofRealTensor ΔA) * bcirc (ofRealTensor X₀) +
          bcirc (ofRealTensor ΔB) * bcirc (ofRealTensor U₀)
        = Dn * (Dn⁻¹ * (bcirc (ofRealTensor ΔA) * bcirc (ofRealTensor X₀) +
            bcirc (ofRealTensor ΔB) * bcirc (ofRealTensor U₀)) * Dlh) * Dlh⁻¹ := by
          rw [← Matrix.mul_assoc Dn, ← Matrix.mul_assoc Dn,
            Matrix.mul_nonsing_inv _ hDn_unit, Matrix.one_mul, Matrix.mul_assoc,
            Matrix.mul_nonsing_inv _ hDlh_unit, Matrix.mul_one]
      _ = 0 := by rw [hconj0, Matrix.mul_zero, Matrix.zero_mul]
  let Dn := Matrix.blockCirculantDFT r (Fin n)
  let Dm := Matrix.blockCirculantDFT r (Fin m)
  have hDnT_unit : IsUnit Dnᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin n))
  have hDmT_unit : IsUnit Dmᵀ.det := by
    rw [Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_blockCirculantDFT r (Fin m))
  let u : Fin r × Fin n → ℂ := fun p ↦ if p.1 = k₀ then w₀ p.2 else 0
  have hu_ne : u ≠ 0 := by
    intro hu0; apply hw₀_ne; ext i; simpa [u] using congrFun hu0 (k₀, i)
  let v : Fin r × Fin n → ℂ := (Dnᵀ)⁻¹ *ᵥ u
  have hv_ne : v ≠ 0 := by
    intro hv0; apply hu_ne
    have h1 : Dnᵀ *ᵥ v = u := by
      dsimp only [v]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDnT_unit, Matrix.one_mulVec]
    rw [hv0, Matrix.mulVec_zero] at h1; exact h1.symm
  have hDnTv : Dnᵀ *ᵥ v = u := by
    dsimp only [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hDnT_unit, Matrix.one_mulVec]
  refine ⟨A₀ + ΔA, B₀ + ΔB, v, hcons_pert, hv_ne, ?_, ?_⟩
  · have hA_slice : fourierSlice (A₀ + ΔA) k₀ = fourierSlice A₀ k₀ + ΔA_k := by
      have hlin : fourierSlice (A₀ + ΔA) k₀ = fourierSlice A₀ k₀ + fourierSlice ΔA k₀ := by
        ext i j
        rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
          mode3Prod_apply]
        simp only [Matrix.add_apply, fourierSlice_def, fourierComplexSlice_def,
          frontalSlice_apply, mode3DFT_def, mode3Prod_apply, ofRealTensor_apply, Pi.add_apply,
          Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      rw [hlin, hΔA_k]
    have hdiagA :
        ((Matrix.blockDiagonal (fourierSlice (A₀ + ΔA))).reindex
          (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin n) (Fin r)))ᵀ *ᵥ u =
          lam • u := by
      ext ⟨t, i⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.blockDiagonal_apply, u, Pi.smul_apply, smul_eq_mul]
      by_cases ht : t = k₀
      · subst ht
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single t
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        have hAw_i := congrFun hAw_k i
        rw [hA_slice]
        simpa [Matrix.mulVec, dotProduct] using hAw_i
      · simp only [ht, ↓reduceIte, mul_zero]
        exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          by_cases hak : a = k₀
          · simp [hak, Ne.symm ht]
          · simp [hak]
    have h1 := congrArg (fun x ↦ (Dnᵀ)⁻¹ *ᵥ x)
      (congrFun (congrArg Matrix.mulVec
        (transpose_blockCirculantDFT_mul_transpose_bcirc (A₀ + ΔA))) v)
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_mulVec _ (Matrix.blockCirculantDFT r (Fin n))ᵀ⁻¹
        (Matrix.blockCirculantDFT r (Fin n))ᵀ,
      Matrix.nonsing_inv_mul _ hDnT_unit, Matrix.one_mulVec, hDnTv, hdiagA,
      Matrix.mulVec_smul] at h1
    exact h1
  · have hB_slice : fourierSlice (B₀ + ΔB) k₀ = fourierSlice B₀ k₀ + ΔB_k := by
      have hlin : fourierSlice (B₀ + ΔB) k₀ = fourierSlice B₀ k₀ + fourierSlice ΔB k₀ := by
        ext i j
        rw [fourierSlice_def, fourierComplexSlice_def, frontalSlice_apply, mode3DFT_def,
          mode3Prod_apply]
        simp only [Matrix.add_apply, fourierSlice_def, fourierComplexSlice_def,
          frontalSlice_apply, mode3DFT_def, mode3Prod_apply, ofRealTensor_apply, Pi.add_apply,
          Complex.ofReal_add, mul_add, Finset.sum_add_distrib]
      rw [hlin, hΔB_k]
    have hdiagB :
        ((Matrix.blockDiagonal (fourierSlice (B₀ + ΔB))).reindex
          (Equiv.prodComm (Fin n) (Fin r)) (Equiv.prodComm (Fin m) (Fin r)))ᵀ *ᵥ u = 0 := by
      ext ⟨t, j⟩
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.transpose_apply,
        Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply,
        Prod.swap_prod_mk, Matrix.blockDiagonal_apply, u, Pi.zero_apply]
      by_cases ht : t = k₀
      · subst ht
        rw [Finset.sum_eq_single t
          (fun a _ ha ↦ Finset.sum_eq_zero fun b _ ↦ by simp [ha])
          (fun hm ↦ absurd (Finset.mem_univ _) hm)]
        have hBw_j := congrFun hBw_k j
        rw [hB_slice]
        simpa [Matrix.mulVec, dotProduct] using hBw_j
      · exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ by
          by_cases hak : a = k₀
          · simp [hak, Ne.symm ht]
          · simp [hak]
    have h2 := congrFun (congrArg Matrix.mulVec
      (transpose_blockCirculantDFT_mul_transpose_bcirc (B₀ + ΔB))) v
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h2
    dsimp only [Dn, Dm] at hDnTv
    rw [hDnTv, hdiagB] at h2
    have h3 := congrArg (fun x ↦ (Dmᵀ)⁻¹ *ᵥ x) h2
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hDmT_unit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h3
    exact h3

/-- Core necessity lemma: if `((bcirc X₁).map ofReal - lam • (bcirc X₀).map ofReal).rank < n * r`
and `tProd A₀ X₀ + tProd B₀ U₀ = X₁`, then there exists a consistent pair `(A, B)` with a left
eigenvector `v ≠ 0` in the left kernel of `bcirc B` either at eigenvalue `lam` or at eigenvalue
`1`. -/
private lemma exists_consistent_uncontrollable_mode_of_rank_lt
    {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r}
    {A₀ : Tensor3 ℝ n n r} {B₀ : Tensor3 ℝ n m r}
    (hdata : tProd A₀ X₀ + tProd B₀ U₀ = X₁) {lam : ℂ}
    (hrank : ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank <
      n * r) :
    (∃ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) (v : Fin r × Fin n → ℂ),
      tProd A X₀ + tProd B U₀ = X₁ ∧ v ≠ 0 ∧
      ((bcirc A)ᵀ.map Complex.ofRealHom) *ᵥ v = lam • v ∧
      ((bcirc B)ᵀ.map Complex.ofRealHom) *ᵥ v = 0) ∨
    (∃ (A : Tensor3 ℝ n n r) (B : Tensor3 ℝ n m r) (v : Fin r × Fin n → ℂ),
      tProd A X₀ + tProd B U₀ = X₁ ∧ v ≠ 0 ∧
      ((bcirc A)ᵀ.map Complex.ofRealHom) *ᵥ v = (1 : ℂ) • v ∧
      ((bcirc B)ᵀ.map Complex.ofRealHom) *ᵥ v = 0) := by
  rw [bcirc_sub_smul_eq, rank_bcirc_complex_eq_sum_rank_fourierComplexSlice] at hrank
  simp_rw [fourierComplexSlice_sub_smul] at hrank
  have hex_k : ∃ k₀ : Fin r, (fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀).rank < n := by
    by_contra h
    push Not at h
    have hge : n * r ≤ ∑ k : Fin r, (fourierSlice X₁ k - lam • fourierSlice X₀ k).rank := by
      calc n * r = ∑ _ : Fin r, n := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun k _ ↦ h k
    omega
  obtain ⟨k₀, hk₀_rank⟩ := hex_k
  have hnotinj : ¬ Function.Injective (fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀)ᵀ.mulVec := by
    rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, Fintype.card_fin]
    omega
  obtain ⟨w₀, hw₀_ne, hw₀_ker⟩ : ∃ w₀ : Fin n → ℂ, w₀ ≠ 0 ∧
      (fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀)ᵀ *ᵥ w₀ = 0 := by
    by_contra h
    push Not at h
    refine hnotinj fun w₁ w₂ hw ↦ ?_
    have h0 : (fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀)ᵀ.mulVec (w₁ - w₂) = 0 := by
      rw [Matrix.mulVec_sub, hw, sub_self]
    by_contra hne
    exact h (w₁ - w₂) (sub_ne_zero.mpr hne) h0
  by_cases hneg : k₀ = -k₀
  · by_cases hdep : ∃ α β : ℝ, (α ≠ 0 ∨ β ≠ 0) ∧
        α • (fun i ↦ (w₀ i).re) + β • (fun i ↦ (w₀ i).im) = 0
    · obtain ⟨α, β, hne, hlin⟩ := hdep
      let w_real : Fin n → ℝ := fun i ↦ β * (w₀ i).re - α * (w₀ i).im
      let z₀ : ℂ := (β : ℂ) + Complex.I * (α : ℂ)
      have hz₀_mul : ∀ i : Fin n, z₀ * w₀ i = (w_real i : ℂ) := by
        intro i
        have hi : α * (w₀ i).re + β * (w₀ i).im = 0 := congrFun hlin i
        apply Complex.ext
        · simp [z₀, w_real]
        · simp only [z₀, w_real, Complex.ofReal_im, Complex.add_im, Complex.mul_im,
            Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            zero_mul, mul_zero, sub_zero, add_zero, one_mul, zero_add]
          linear_combination hi
      have hw_real_c_ne : (fun i ↦ (w_real i : ℂ)) ≠ 0 := by
        intro h0
        have hw_coord : ∃ j₀ : Fin n, w₀ j₀ ≠ 0 := by
          by_contra h; push Not at h; exact hw₀_ne (funext h)
        obtain ⟨j₀, hj₀⟩ := hw_coord
        have hmul0 : z₀ * w₀ j₀ = 0 := by
          rw [hz₀_mul]; exact congrFun h0 j₀
        rcases mul_eq_zero.mp hmul0 with hz0 | hw0
        · have hre0 : z₀.re = 0 := by rw [hz0]; rfl
          have him0 : z₀.im = 0 := by rw [hz0]; rfl
          simp only [z₀, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero, add_zero,
            Complex.add_im, Complex.mul_im, one_mul, zero_add] at hre0 him0
          rcases hne with hα | hβ
          · exact hα him0
          · exact hβ hre0
        · exact hj₀ hw0
      have hw_eq_smul : (fun i ↦ (w_real i : ℂ)) = z₀ • w₀ := by
        ext i; exact (hz₀_mul i).symm
      have hw_real_ker :
          (fourierSlice X₁ k₀ - lam • fourierSlice X₀ k₀)ᵀ *ᵥ (fun i ↦ (w_real i : ℂ)) = 0 := by
        rw [hw_eq_smul, Matrix.mulVec_smul, hw₀_ker, smul_zero]
      by_cases hlam_im : lam.im = 0
      · exact Or.inl (exists_consistent_uncontrollable_mode_of_slice_ker hdata k₀ lam
          (fun i ↦ (w_real i : ℂ)) hw_real_c_ne hw_real_ker
          fun _ ↦ Or.inr ⟨w_real, rfl, hlam_im⟩)
      · let X₁_r : Matrix (Fin n) (Fin lh) ℝ := (fourierSlice X₁ k₀).map Complex.re
        let X₀_r : Matrix (Fin n) (Fin lh) ℝ := (fourierSlice X₀ k₀).map Complex.re
        have hX₁_map : X₁_r.map Complex.ofRealHom = fourierSlice X₁ k₀ := by
          ext i j
          have him : (fourierSlice X₁ k₀ i j).im = 0 := by
            have hs := star_fourierSlice_apply_ctrl X₁ k₀ i j; rw [← hneg] at hs
            exact Complex.conj_eq_iff_im.mp hs
          exact Complex.ext rfl him.symm
        have hX₀_map : X₀_r.map Complex.ofRealHom = fourierSlice X₀ k₀ := by
          ext i j
          have him : (fourierSlice X₀ k₀ i j).im = 0 := by
            have hs := star_fourierSlice_apply_ctrl X₀ k₀ i j; rw [← hneg] at hs
            exact Complex.conj_eq_iff_im.mp hs
          exact Complex.ext rfl him.symm
        have hker_r := hw_real_ker
        rw [← hX₁_map, ← hX₀_map] at hker_r
        have hX₀_w0 : ∀ c : Fin lh, ∑ i : Fin n, X₀_r i c * w_real i = 0 := by
          intro c
          have hc := congrArg Complex.im (congrFun hker_r c)
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
            Pi.zero_apply, Complex.zero_im, Complex.im_sum, Complex.sub_im, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero] at hc
          have hprod : -(lam.im * (∑ i : Fin n, X₀_r i c * w_real i)) = 0 := by
            simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
            refine (Finset.sum_congr rfl fun i _ ↦ ?_).trans hc
            ring
          exact (mul_eq_zero.mp (neg_eq_zero.mp hprod)).resolve_left hlam_im
        have hX₁_w0 : ∀ c : Fin lh, ∑ i : Fin n, X₁_r i c * w_real i = 0 := by
          intro c
          have hc := congrArg Complex.re (congrFun hker_r c)
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
            Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
            Pi.zero_apply, Complex.zero_re, Complex.re_sum, Complex.sub_re, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hc
          have hsum0 : (∑ i : Fin n, lam.re * X₀_r i c * w_real i) = 0 := by
            have hfac : (∑ i : Fin n, lam.re * X₀_r i c * w_real i) =
                lam.re * (∑ i : Fin n, X₀_r i c * w_real i) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [hfac, hX₀_w0 c, mul_zero]
          have hc_split : (∑ i : Fin n, X₁_r i c * w_real i) -
              (∑ i : Fin n, lam.re * X₀_r i c * w_real i) = 0 := by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.sum_congr rfl fun i _ ↦ by ring).trans hc
          linarith
        have hw_real_ker1 :
            (fourierSlice X₁ k₀ - (1 : ℂ) • fourierSlice X₀ k₀)ᵀ *ᵥ
              (fun i ↦ (w_real i : ℂ)) = 0 := by
          rw [← hX₁_map, ← hX₀_map]
          ext c
          apply Complex.ext
          · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
              Matrix.smul_apply, smul_eq_mul, one_mul, Matrix.map_apply, Complex.ofRealHom_eq_coe,
              Pi.zero_apply, Complex.zero_re, Complex.re_sum, Complex.sub_re, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, sub_mul,
              Finset.sum_sub_distrib, hX₁_w0 c, hX₀_w0 c, sub_self]
          · simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.sub_apply,
              Matrix.map_apply]
        exact Or.inr (exists_consistent_uncontrollable_mode_of_slice_ker hdata k₀ (1 : ℂ)
          (fun i ↦ (w_real i : ℂ)) hw_real_c_ne hw_real_ker1
          fun _ ↦ Or.inr ⟨w_real, rfl, Complex.one_im⟩)
    · exact Or.inl (exists_consistent_uncontrollable_mode_of_slice_ker hdata k₀ lam w₀ hw₀_ne
        hw₀_ker fun _ ↦ Or.inl hdep)
  · exact Or.inl (exists_consistent_uncontrollable_mode_of_slice_ker hdata k₀ lam w₀ hw₀_ne
      hw₀_ker fun h ↦ absurd h hneg)

/-- **Proposition 3**:
Assuming controlled data consistency `IsDataConsistentControlled U₀ X₀ X₁`, the data
`(U₀, X₀, X₁)` are informative for controllability if and only if
`((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank = n * r` for
every `lam : ℂ`. -/
theorem proposition_3_controllability {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentControlled U₀ X₀ X₁) :
    IsInformativeForControllability U₀ X₀ X₁ ↔
      ∀ lam : ℂ,
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank =
          n * r := by
  constructor
  · intro hinfo lam
    by_contra hne
    have hle :
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank ≤
          n * r := by
      have h := ((bcirc X₁).map Complex.ofRealHom -
        lam • (bcirc X₀).map Complex.ofRealHom).rank_le_card_height
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
      exact h
    obtain ⟨A₀, B₀, hdata⟩ := hcons
    rcases exists_consistent_uncontrollable_mode_of_rank_lt hdata (Nat.lt_of_le_of_ne hle hne) with
      ⟨A, B, v, hAB, hv_ne, hAv, hBv⟩ | ⟨A, B, v, hAB, hv_ne, hAv, hBv⟩
    · have hctrl : Matrix.IsControllable (bcirc A) (bcirc B) := hinfo A B hAB
      exact Matrix.isControllable_real_iff_pbh.mp hctrl lam v hv_ne hAv hBv
    · have hctrl : Matrix.IsControllable (bcirc A) (bcirc B) := hinfo A B hAB
      exact Matrix.isControllable_real_iff_pbh.mp hctrl 1 v hv_ne hAv hBv
  · intro hrank A B hAB
    rw [isControllableTPDS_iff, Matrix.isControllable_real_iff_pbh]
    intro lam v hv_ne hAv hBv
    have hAv' : ((bcirc A).map Complex.ofRealHom)ᵀ *ᵥ v = lam • v := by
      rw [← Matrix.transpose_map]; exact hAv
    have hBv' : ((bcirc B).map Complex.ofRealHom)ᵀ *ᵥ v = 0 := by
      rw [← Matrix.transpose_map]; exact hBv
    have hinj : Function.Injective
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom)ᵀ.mulVec := by
      rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hrank lam,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    have hker :
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom)ᵀ *ᵥ v = 0 := by
      have hX₁ : (bcirc X₁).map Complex.ofRealHom =
          (bcirc A).map Complex.ofRealHom * (bcirc X₀).map Complex.ofRealHom +
            (bcirc B).map Complex.ofRealHom * (bcirc U₀).map Complex.ofRealHom := by
        rw [← hAB, bcirc_add, bcirc_tProd, bcirc_tProd]
        ext p q
        simp [Matrix.add_apply, Matrix.mul_apply]
      rw [hX₁, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAv', hBv',
        Matrix.mulVec_zero, add_zero, Matrix.mulVec_smul, sub_self]
    exact hv_ne (hinj (hker.trans (Matrix.mulVec_zero _).symm))

/-- **Corollary 5 (`\label{coro:con1}`, Fourier block-diagonal rank form)**:
Assuming `IsDataConsistentControlled U₀ X₀ X₁`, `(U₀, X₀, X₁)` are informative for controllability
if and only if `∑ k : Fin r, (fourierSlice X₁ k - lam • fourierSlice X₀ k).rank = n * r` for every
`lam : ℂ`. -/
theorem corollary_5_controllability_fourierSlices {U₀ : Tensor3 ℝ m lh r}
    {X₀ X₁ : Tensor3 ℝ n lh r} (hcons : IsDataConsistentControlled U₀ X₀ X₁) :
    IsInformativeForControllability U₀ X₀ X₁ ↔
      ∀ lam : ℂ, ∑ k : Fin r, (fourierSlice X₁ k - lam • fourierSlice X₀ k).rank = n * r := by
  rw [proposition_3_controllability hcons]
  simp_rw [bcirc_sub_smul_eq, rank_bcirc_complex_eq_sum_rank_fourierComplexSlice,
    fourierComplexSlice_sub_smul]

/-- **Corollary 5 (`\label{coro:con1}`, Fourier singular-value form)**:
Assuming `IsDataConsistentControlled U₀ X₀ X₁`, `(U₀, X₀, X₁)` are informative for controllability
if and only if `n ≤ l * h` and all `n * r` entries of the first `n` Fourier singular tuples of
`X₁ - λ X₀` are nonzero for every `lam : ℂ`. -/
theorem corollary_5_controllability_svd {U₀ : Tensor3 ℝ m lh r}
    {X₀ X₁ : Tensor3 ℝ n lh r} (hcons : IsDataConsistentControlled U₀ X₀ X₁) :
    IsInformativeForControllability U₀ X₀ X₁ ↔
      n ≤ lh ∧ ∀ (lam : ℂ) (j : Fin n) (k : Fin r),
        (Matrix.toEuclideanLin (fourierSlice X₁ k - lam • fourierSlice X₀ k)).singularValues j ≠
          0 := by
  rw [proposition_3_controllability hcons]
  simp_rw [bcirc_sub_smul_eq,
    rank_bcirc_complex_eq_mul_iff_forall_fourierComplexSingularValue_ne_zero,
    fourierComplexSingularValue_def, fourierComplexSlice_sub_smul]
  constructor
  · intro hall
    exact ⟨(hall 0).1, fun lam j k ↦ (hall lam).2 j k⟩
  · rintro ⟨hnm, hsv⟩ lam
    exact ⟨hnm, fun j k ↦ hsv lam j k⟩

/-- **Data informativity for stabilizability (rank form)**:
Assuming `IsDataConsistentControlled U₀ X₀ X₁`, `(U₀, X₀, X₁)` are informative for stabilizability
if and only if
`((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank = n * r` for
every `lam : ℂ` with `1 ≤ ‖lam‖`. -/
theorem proposition_stabilizability {U₀ : Tensor3 ℝ m lh r} {X₀ X₁ : Tensor3 ℝ n lh r}
    (hcons : IsDataConsistentControlled U₀ X₀ X₁) :
    IsInformativeForStabilizability U₀ X₀ X₁ ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ →
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank =
          n * r := by
  constructor
  · intro hinfo lam hlam
    by_contra hne
    have hle :
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom).rank ≤
          n * r := by
      have h := ((bcirc X₁).map Complex.ofRealHom -
        lam • (bcirc X₀).map Complex.ofRealHom).rank_le_card_height
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm] at h
      exact h
    obtain ⟨A₀, B₀, hdata⟩ := hcons
    rcases exists_consistent_uncontrollable_mode_of_rank_lt hdata (Nat.lt_of_le_of_ne hle hne) with
      ⟨A, B, v, hAB, hv_ne, hAv, hBv⟩ | ⟨A, B, v, hAB, hv_ne, hAv, hBv⟩
    · have hstab : Matrix.IsStabilizable (bcirc A) (bcirc B) :=
        (isStabilizableTPDS_iff_isStabilizable_bcirc A B).mp (hinfo A B hAB)
      exact PaperLib.Matrix.isStabilizable_real_iff_pbh.mp hstab lam v hlam hv_ne hAv hBv
    · have hstab : Matrix.IsStabilizable (bcirc A) (bcirc B) :=
        (isStabilizableTPDS_iff_isStabilizable_bcirc A B).mp (hinfo A B hAB)
      exact PaperLib.Matrix.isStabilizable_real_iff_pbh.mp hstab 1 v (by simp) hv_ne hAv hBv
  · intro hrank A B hAB
    rw [isStabilizableTPDS_iff_isStabilizable_bcirc, PaperLib.Matrix.isStabilizable_real_iff_pbh]
    intro lam v hlam hv_ne hAv hBv
    have hAv' : ((bcirc A).map Complex.ofRealHom)ᵀ *ᵥ v = lam • v := by
      rw [← Matrix.transpose_map]; exact hAv
    have hBv' : ((bcirc B).map Complex.ofRealHom)ᵀ *ᵥ v = 0 := by
      rw [← Matrix.transpose_map]; exact hBv
    have hinj : Function.Injective
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom)ᵀ.mulVec := by
      rw [← Matrix.rank_eq_card_iff_mulVec_injective, Matrix.rank_transpose, hrank lam hlam,
        Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]
    have hker :
        ((bcirc X₁).map Complex.ofRealHom - lam • (bcirc X₀).map Complex.ofRealHom)ᵀ *ᵥ v = 0 := by
      have hX₁ : (bcirc X₁).map Complex.ofRealHom =
          (bcirc A).map Complex.ofRealHom * (bcirc X₀).map Complex.ofRealHom +
            (bcirc B).map Complex.ofRealHom * (bcirc U₀).map Complex.ofRealHom := by
        rw [← hAB, bcirc_add, bcirc_tProd, bcirc_tProd]
        ext p q
        simp [Matrix.add_apply, Matrix.mul_apply]
      rw [hX₁, Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_smul, Matrix.sub_mulVec, Matrix.add_mulVec,
        Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAv', hBv',
        Matrix.mulVec_zero, add_zero, Matrix.mulVec_smul, sub_self]
    exact hv_ne (hinj (hker.trans (Matrix.mulVec_zero _).symm))

/-- **Corollary 6 (`\label{coro:con2}`, Fourier block-diagonal rank form)**:
Assuming `IsDataConsistentControlled U₀ X₀ X₁`, `(U₀, X₀, X₁)` are informative for stabilizability
if and only if `∑ k : Fin r, (fourierSlice X₁ k - lam • fourierSlice X₀ k).rank = n * r` for every
`lam : ℂ` with `1 ≤ ‖lam‖`. -/
theorem corollary_6_stabilizability_fourierSlices {U₀ : Tensor3 ℝ m lh r}
    {X₀ X₁ : Tensor3 ℝ n lh r} (hcons : IsDataConsistentControlled U₀ X₀ X₁) :
    IsInformativeForStabilizability U₀ X₀ X₁ ↔
      ∀ lam : ℂ, 1 ≤ ‖lam‖ →
        ∑ k : Fin r, (fourierSlice X₁ k - lam • fourierSlice X₀ k).rank = n * r := by
  rw [proposition_stabilizability hcons]
  simp_rw [bcirc_sub_smul_eq, rank_bcirc_complex_eq_sum_rank_fourierComplexSlice,
    fourierComplexSlice_sub_smul]

/-- **Corollary 6 (`\label{coro:con2}`, Fourier singular-value form)**:
Assuming `IsDataConsistentControlled U₀ X₀ X₁`, `(U₀, X₀, X₁)` are informative for stabilizability
if and only if `n ≤ l * h` and all `n * r` entries of the first `n` Fourier singular tuples of
`X₁ - λ X₀` are nonzero for every `lam : ℂ` with `1 ≤ ‖lam‖`. -/
theorem corollary_6_stabilizability_svd {U₀ : Tensor3 ℝ m lh r}
    {X₀ X₁ : Tensor3 ℝ n lh r} (hcons : IsDataConsistentControlled U₀ X₀ X₁) :
    IsInformativeForStabilizability U₀ X₀ X₁ ↔
      n ≤ lh ∧ ∀ (lam : ℂ), 1 ≤ ‖lam‖ → ∀ (j : Fin n) (k : Fin r),
        (Matrix.toEuclideanLin (fourierSlice X₁ k - lam • fourierSlice X₀ k)).singularValues j ≠
          0 := by
  rw [proposition_stabilizability hcons]
  simp_rw [bcirc_sub_smul_eq,
    rank_bcirc_complex_eq_mul_iff_forall_fourierComplexSingularValue_ne_zero,
    fourierComplexSingularValue_def, fourierComplexSlice_sub_smul]
  constructor
  · intro hall
    exact ⟨(hall 1 (by simp)).1, fun lam hlam j k ↦ (hall lam hlam).2 j k⟩
  · rintro ⟨hnm, hsv⟩ lam hlam
    exact ⟨hnm, fun j k ↦ hsv lam hlam j k⟩

end DataInformativityControl

end Papers.arxiv_2410_20541

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerlind Plonka, Yannick Riebe, "MOCCA: A
   Fast Algorithm for Parallel MRI Reconstruction Using Model Based Coil Calibration",
   arXiv:2403.12611 (v2), https://arxiv.org/abs/2403.12611. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2403_12611.CenteredGrid

import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Centered 1D and 2D Discrete Fourier Transforms and Circular Convolution

Centered discrete Fourier transforms on `Grid1D N` and `Grid2D N`:

1. Primitive phase factor $\omega_N = e^{-2\pi i / N}$ (`dftOmega`), unit modulus, conjugation,
   and 1D/2D discrete character orthogonality.
2. Centered 1D and 2D DFT and IDFT matrices `centeredDFT1D`, `centeredIDFT1D`, `centeredDFT2D`,
   `centeredIDFT2D`, Kronecker decomposition $\mathcal{F} = \mathbf{F}_N \otimes \mathbf{F}_N$,
   scaled unitarity, inversion identities, and Plancherel's identity.
3. Two-dimensional $N$-periodic circular convolution `circConvGrid2D` and the 2D circular
   convolution theorem `centeredDFT2D_mulVec_mul`.

## Main declarations

- `Papers.«arxiv-2403.12611».dftOmega`,
  `Papers.«arxiv-2403.12611».sum_dftOmega_zpow_mul`,
  `Papers.«arxiv-2403.12611».dotInt2D`,
  `Papers.«arxiv-2403.12611».sum_dftOmega_zpow_dot`.
- `Papers.«arxiv-2403.12611».centeredDFT1D`, `Papers.«arxiv-2403.12611».centeredIDFT1D`,
  `Papers.«arxiv-2403.12611».centeredDFT2D`, `Papers.«arxiv-2403.12611».centeredIDFT2D`,
  `Papers.«arxiv-2403.12611».centeredDFT2D_eq_kronecker`,
  `Papers.«arxiv-2403.12611».conjTranspose_centeredDFT2D_mul_self`,
  `Papers.«arxiv-2403.12611».centeredDFT2D_mul_centeredIDFT2D`,
  `Papers.«arxiv-2403.12611».centeredIDFT2D_mul_centeredDFT2D`,
  `Papers.«arxiv-2403.12611».sum_norm_sq_centeredDFT2D_mulVec`,
  `Papers.«arxiv-2403.12611».sum_norm_sq_centeredIDFT2D_mulVec`.
- `Papers.«arxiv-2403.12611».circConvGrid2D`,
  `Papers.«arxiv-2403.12611».circConvGrid2D_comm`,
  `Papers.«arxiv-2403.12611».centeredDFT2D_mulVec_mul`.

## Source correspondence

- `Parallel-MRItrig_new.tex` Section 2 (`\label{sec1}`) and Section 4.3 (`\label{sec:ana3}`):
  primitive root $\omega_N$, centered 1D and 2D DFT operators $\mathbf{F}_N$ and
  $\mathcal{F} = \mathbf{F}_N \otimes \mathbf{F}_N$, scaled unitarity
  $\mathbf{F}_N^* = N \mathbf{F}_N^{-1}$, and 2D $N$-periodic circular convolution.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2403_12611

private lemma sum_Ico_int_add_nat {α : Type*} [AddCommMonoid α] (a : ℤ) (N : ℕ) (f : ℤ → α) :
    ∑ x ∈ Finset.Ico a (a + (N : ℤ)), f x = ∑ i ∈ Finset.range N, f (a + (i : ℤ)) := by
  symm
  refine Finset.sum_bij (fun (i : ℕ) _ ↦ a + (i : ℤ)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i hi; rw [Finset.mem_range] at hi; rw [Finset.mem_Ico]; omega
  · intro i₁ _ i₂ _ h; omega
  · intro b hb; rw [Finset.mem_Ico] at hb
    exact ⟨(b - a).toNat, Finset.mem_range.mpr (by omega), by omega⟩

/-! ### 1. Primitive Root $\omega_N$ and Discrete Character Orthogonality -/

section DiscreteCharacters

/-- Fundamental discrete Fourier phase factor $\omega_N = \exp(-2 \pi i / N)$. -/
noncomputable def dftOmega (N : ℕ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ))

lemma dftOmega_def (N : ℕ) : dftOmega N = Complex.exp (-2 * Real.pi * Complex.I / (N : ℂ)) := by rfl

/-- The Fourier phase factor $\omega_N$ is always nonzero. -/
@[simp] theorem dftOmega_ne_zero (N : ℕ) : dftOmega N ≠ 0 := Complex.exp_ne_zero _

/-- The Fourier phase factor $\omega_N$ has unit modulus. -/
@[simp, grind =] theorem norm_dftOmega (N : ℕ) : ‖dftOmega N‖ = 1 := by
  have hexp : (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      (((-2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [dftOmega_def, hexp]; exact Complex.norm_exp_ofReal_mul_I _

@[simp, grind =] lemma star_dftOmega (N : ℕ) : star (dftOmega N) = (dftOmega N)⁻¹ := by
  have hexp : (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      (((-2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  rw [dftOmega_def, hexp, RCLike.star_def, ← Complex.exp_conj, ← Complex.exp_neg]
  congr 1; simp [Complex.conj_ofReal, map_ofNat]

/-- Complex conjugation inverts integer powers of $\omega_N$. -/
@[grind =] theorem star_dftOmega_zpow (N : ℕ) (k : ℤ) :
    star ((dftOmega N) ^ k) = (dftOmega N) ^ (-k) := by
  rw [RCLike.star_def, map_zpow₀, ← RCLike.star_def, star_dftOmega, inv_zpow']

/-- Raising $\omega_N$ to the $N$-th power yields $1$ for nonzero $N$. -/
@[grind =] theorem dftOmega_zpow_natCast_self (N : ℕ) [NeZero N] :
    (dftOmega N) ^ (N : ℤ) = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dftOmega_def, ← Complex.exp_int_mul]
  have harg : ((N : ℤ) : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
      ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; field_simp [hN]
  rw [harg]; exact Complex.exp_int_mul_two_pi_mul_I (-1)

@[simp] lemma dftOmega_pow_self (N : ℕ) [NeZero N] : (dftOmega N) ^ N = 1 := by
  simpa using dftOmega_zpow_natCast_self N

/-- An integer power $\omega_N^m$ equals $1$ if and only if $N \mid m$. -/
theorem dftOmega_zpow_eq_one_iff {N : ℕ} [NeZero N] {m : ℤ} :
    (dftOmega N) ^ m = 1 ↔ (N : ℤ) ∣ m := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [dftOmega_def, ← Complex.exp_int_mul, Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    have hmul : -(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
        ((n : ℂ) * (N : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      have h1 := congrArg (· * (N : ℂ)) hn
      have h2 : (m : ℂ) * (-2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) * (N : ℂ) =
          -(m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by field_simp [hN]
      rw [h2] at h1; linear_combination h1
    have hcancel : -(m : ℂ) = (n : ℂ) * (N : ℂ) :=
      mul_right_cancel₀ Complex.two_pi_I_ne_zero hmul
    refine ⟨-n, Int.cast_injective (α := ℂ) ?_⟩
    push_cast; linear_combination -hcancel
  · rintro ⟨k, rfl⟩; refine ⟨-k, ?_⟩; push_cast; field_simp [hN]

/-- Powers of $\omega_N$ depend only on the exponent modulo $N$. -/
theorem dftOmega_zpow_eq_of_modEq {N : ℕ} [NeZero N] {a b : ℤ}
    (h : a ≡ b [ZMOD (N : ℤ)]) : (dftOmega N) ^ a = (dftOmega N) ^ b := by
  have hone : (dftOmega N) ^ (a - b) = 1 :=
    dftOmega_zpow_eq_one_iff.mpr (Int.modEq_iff_dvd.mp h.symm)
  rwa [zpow_sub₀ (dftOmega_ne_zero N),
    div_eq_one_iff_eq (zpow_ne_zero b (dftOmega_ne_zero N))] at hone

/-- One-dimensional discrete character orthogonality over `Grid1D N`:
$\sum_{k \in \Lambda_N^{(1)}} \omega_N^{m k} = N$ if $N \mid m$, and $0$ otherwise. -/
theorem sum_dftOmega_zpow_mul (N : ℕ) [NeZero N] (m : ℤ) :
    (∑ k : Grid1D N, (dftOmega N) ^ (m * (k : ℤ))) =
      if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  rw [Finset.sum_coe_sort (centeredGrid1D N) (fun x : ℤ ↦ (dftOmega N) ^ (m * x))]
  by_cases hdvd : (N : ℤ) ∣ m
  · simp only [hdvd, ↓reduceIte]
    have hterm : ∀ x : ℤ, (dftOmega N) ^ (m * x) = 1 := fun x ↦
      dftOmega_zpow_eq_one_iff.mpr (dvd_mul_of_dvd_left hdvd x)
    simp [hterm]
  · simp only [hdvd, ↓reduceIte]
    let ζ : ℂ := (dftOmega N) ^ m
    have hζ_ne_zero : ζ ≠ 0 := zpow_ne_zero m (dftOmega_ne_zero N)
    have hζ_ne_one : ζ ≠ 1 := fun h1 ↦ hdvd (dftOmega_zpow_eq_one_iff.mp h1)
    have hζ_pow : ζ ^ N = 1 := by
      calc ζ ^ N = ((dftOmega N) ^ m) ^ (N : ℤ) := (zpow_natCast ζ N).symm
        _ = ((dftOmega N) ^ (N : ℤ)) ^ m := by
          rw [← _root_.zpow_mul, mul_comm, _root_.zpow_mul]
        _ = 1 := by simp
    have hgrid : centeredGrid1D N =
        Finset.Ico (-((N : ℤ) / 2)) (-((N : ℤ) / 2) + (N : ℤ)) := by
      rw [centeredGrid1D_def]; congr 1; omega
    rw [hgrid, sum_Ico_int_add_nat]
    have hrew : (∑ i ∈ Finset.range N, (dftOmega N) ^ (m * (-((N : ℤ) / 2) + (i : ℤ)))) =
        ζ ^ (-((N : ℤ) / 2)) * ∑ i ∈ Finset.range N, ζ ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.zpow_mul, zpow_add₀ hζ_ne_zero, zpow_natCast]
    have hgeom : (∑ i ∈ Finset.range N, ζ ^ i) = 0 := by
      have hm := geom_sum_mul ζ N; rw [hζ_pow, sub_self] at hm
      exact (mul_eq_zero.mp hm).resolve_right (sub_ne_zero.mpr hζ_ne_one)
    rw [hrew, hgeom, mul_zero]

/-- Two-dimensional integer dot product $p_1 q_1 + p_2 q_2$. -/
def dotInt2D (p q : ℤ × ℤ) : ℤ := p.1 * q.1 + p.2 * q.2

lemma dotInt2D_def (p q : ℤ × ℤ) : dotInt2D p q = p.1 * q.1 + p.2 * q.2 := by rfl

@[simp, grind =] lemma dotInt2D_apply (p q : ℤ × ℤ) : dotInt2D p q = p.1 * q.1 + p.2 * q.2 := by rfl

/-- Two-dimensional discrete character orthogonality over `Grid2D N`. -/
theorem sum_dftOmega_zpow_dot (N : ℕ) [NeZero N] (p : ℤ × ℤ) :
    (∑ n : Grid2D N, (dftOmega N) ^ (p.1 * (n.1 : ℤ) + p.2 * (n.2 : ℤ))) =
      if (N : ℤ) ∣ p.1 ∧ (N : ℤ) ∣ p.2 then (N : ℂ) ^ 2 else 0 := by
  have hsplit : (∑ n : Grid2D N, (dftOmega N) ^ (p.1 * (n.1 : ℤ) + p.2 * (n.2 : ℤ))) =
      (∑ n₁ : Grid1D N, (dftOmega N) ^ (p.1 * (n₁ : ℤ))) *
        (∑ n₂ : Grid1D N, (dftOmega N) ^ (p.2 * (n₂ : ℤ))) := by
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun n₂ _ ↦ zpow_add₀ (dftOmega_ne_zero N) _ _
  rw [hsplit, sum_dftOmega_zpow_mul, sum_dftOmega_zpow_mul]
  by_cases h1 : (N : ℤ) ∣ p.1 <;> by_cases h2 : (N : ℤ) ∣ p.2 <;> simp [h1, h2, sq]

end DiscreteCharacters

/-! ### 2. Centered 1D/2D DFT Matrices, Unitarity, Plancherel & Circular Convolution -/

section CenteredDFTMatrices

/-- Centered 1D DFT matrix $\mathbf{F}_N = (\omega_N^{k \ell})_{k,\ell \in \Lambda_N^{(1)}}$. -/
noncomputable def centeredDFT1D (N : ℕ) : Matrix (Grid1D N) (Grid1D N) ℂ :=
  Matrix.of fun k l ↦ (dftOmega N) ^ ((k : ℤ) * (l : ℤ))

lemma centeredDFT1D_def (N : ℕ) :
    centeredDFT1D N = Matrix.of fun (k l : Grid1D N) ↦ (dftOmega N) ^ ((k : ℤ) * (l : ℤ)) := by rfl

@[simp, grind =] lemma centeredDFT1D_apply (N : ℕ) (k l : Grid1D N) :
    centeredDFT1D N k l = (dftOmega N) ^ ((k : ℤ) * (l : ℤ)) := by rfl

@[simp] lemma transpose_centeredDFT1D (N : ℕ) : (centeredDFT1D N)ᵀ = centeredDFT1D N := by
  ext k l; simp [mul_comm]

/-- Centered 1D inverse DFT matrix $\mathbf{F}_N^{-1} = \frac{1}{N} (\omega_N^{-k \ell})$. -/
noncomputable def centeredIDFT1D (N : ℕ) : Matrix (Grid1D N) (Grid1D N) ℂ :=
  Matrix.of fun k l ↦ (N : ℂ)⁻¹ * (dftOmega N) ^ (-((k : ℤ) * (l : ℤ)))

lemma centeredIDFT1D_def (N : ℕ) : centeredIDFT1D N =
    Matrix.of fun (k l : Grid1D N) ↦ (N : ℂ)⁻¹ * (dftOmega N) ^ (-((k : ℤ) * (l : ℤ))) := by rfl

@[simp, grind =] lemma centeredIDFT1D_apply (N : ℕ) (k l : Grid1D N) :
    centeredIDFT1D N k l = (N : ℂ)⁻¹ * (dftOmega N) ^ (-((k : ℤ) * (l : ℤ))) := by rfl

/-- The centered 1D IDFT matrix equals $\frac{1}{N} \mathbf{F}_N^*$. -/
theorem centeredIDFT1D_eq_smul_conjTranspose (N : ℕ) :
    centeredIDFT1D N = (N : ℂ)⁻¹ • (centeredDFT1D N)ᴴ := by
  ext k l; simp [mul_comm (k : ℤ) (l : ℤ)]

/-- Centered 2D DFT matrix $\mathcal{F} = (\omega_N^{\nu \cdot n})_{\nu, n \in \Lambda_N}$. -/
noncomputable def centeredDFT2D (N : ℕ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  Matrix.of fun ν n ↦ (dftOmega N) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ))

lemma centeredDFT2D_def (N : ℕ) : centeredDFT2D N = Matrix.of fun (ν n : Grid2D N) ↦
    (dftOmega N) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) := by rfl

@[simp, grind =] lemma centeredDFT2D_apply (N : ℕ) (ν n : Grid2D N) :
    centeredDFT2D N ν n = (dftOmega N) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) := by rfl

@[simp] lemma transpose_centeredDFT2D (N : ℕ) : (centeredDFT2D N)ᵀ = centeredDFT2D N := by
  ext ν n; simp [mul_comm]

/-- Centered 2D inverse DFT matrix $\mathcal{F}^{-1} = \frac{1}{N^2} (\omega_N^{-n \cdot \nu})$. -/
noncomputable def centeredIDFT2D (N : ℕ) : Matrix (Grid2D N) (Grid2D N) ℂ :=
  Matrix.of fun n ν ↦ ((N : ℂ) ^ 2)⁻¹ *
    (dftOmega N) ^ (-((n.1 : ℤ) * (ν.1 : ℤ) + (n.2 : ℤ) * (ν.2 : ℤ)))

lemma centeredIDFT2D_def (N : ℕ) : centeredIDFT2D N = Matrix.of fun (n ν : Grid2D N) ↦
    ((N : ℂ) ^ 2)⁻¹ * (dftOmega N) ^ (-((n.1 : ℤ) * (ν.1 : ℤ) + (n.2 : ℤ) * (ν.2 : ℤ))) := by rfl

@[simp, grind =] lemma centeredIDFT2D_apply (N : ℕ) (n ν : Grid2D N) :
    centeredIDFT2D N n ν = ((N : ℂ) ^ 2)⁻¹ *
      (dftOmega N) ^ (-((n.1 : ℤ) * (ν.1 : ℤ) + (n.2 : ℤ) * (ν.2 : ℤ))) := by rfl

/-- Kronecker decomposition $\mathcal{F} = \mathbf{F}_N \otimes \mathbf{F}_N$. -/
theorem centeredDFT2D_eq_kronecker (N : ℕ) :
    centeredDFT2D N = centeredDFT1D N ⊗ₖ centeredDFT1D N := by
  ext ν n; simp [Matrix.kroneckerMap_apply, zpow_add₀ (dftOmega_ne_zero N)]

/-- Kronecker decomposition $\mathcal{F}^{-1} = \mathbf{F}_N^{-1} \otimes \mathbf{F}_N^{-1}$. -/
theorem centeredIDFT2D_eq_kronecker (N : ℕ) :
    centeredIDFT2D N = centeredIDFT1D N ⊗ₖ centeredIDFT1D N := by
  ext n ν
  simp only [centeredIDFT2D_apply, Matrix.kroneckerMap_apply, centeredIDFT1D_apply]
  rw [neg_add, zpow_add₀ (dftOmega_ne_zero N), sq, mul_inv]; ring

/-- Scaled unitarity of the centered 1D DFT: $\mathbf{F}_N^* \mathbf{F}_N = N \mathbf{I}_N$. -/
@[simp, grind =] theorem conjTranspose_centeredDFT1D_mul_self (N : ℕ) [NeZero N] :
    (centeredDFT1D N)ᴴ * centeredDFT1D N = (N : ℂ) • 1 := by
  ext k l; rw [Matrix.mul_apply]
  have hsum : (∑ j : Grid1D N, ((centeredDFT1D N)ᴴ k j) * centeredDFT1D N j l) =
      ∑ j : Grid1D N, (dftOmega N) ^ (((l : ℤ) - (k : ℤ)) * (j : ℤ)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.conjTranspose_apply, centeredDFT1D_apply]
    rw [star_dftOmega_zpow, ← zpow_add₀ (dftOmega_ne_zero N)]; congr 1; ring
  rw [hsum, sum_dftOmega_zpow_mul]
  have hdvd_iff : ((N : ℤ) ∣ ((l : ℤ) - (k : ℤ))) ↔ k = l := by
    rw [← Int.modEq_iff_dvd, ← toGrid1D_eq_iff (N := N), toGrid1D_coe, toGrid1D_coe]
  by_cases hkl : k = l <;> simp [hdvd_iff, hkl]

@[simp] lemma centeredDFT1D_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    centeredDFT1D N * (centeredDFT1D N)ᴴ = (N : ℂ) • 1 := by
  calc centeredDFT1D N * (centeredDFT1D N)ᴴ
    _ = (centeredDFT1D N)ᵀ * ((centeredDFT1D N)ᵀ)ᴴ := by rw [transpose_centeredDFT1D]
    _ = ((centeredDFT1D N)ᴴ * centeredDFT1D N)ᵀ := by
        ext k l
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
          centeredDFT1D_apply, mul_comm]
    _ = ((N : ℂ) • (1 : Matrix (Grid1D N) (Grid1D N) ℂ))ᵀ := by
        rw [conjTranspose_centeredDFT1D_mul_self]
    _ = (N : ℂ) • 1 := by simp

/-- Right inversion identity $\mathbf{F}_N \mathbf{F}_N^{-1} = \mathbf{I}_N$ for the 1D DFT. -/
@[simp, grind =] theorem centeredDFT1D_mul_centeredIDFT1D (N : ℕ) [NeZero N] :
    centeredDFT1D N * centeredIDFT1D N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [centeredIDFT1D_eq_smul_conjTranspose, Matrix.mul_smul,
    centeredDFT1D_mul_conjTranspose_self, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Left inversion identity $\mathbf{F}_N^{-1} \mathbf{F}_N = \mathbf{I}_N$ for the 1D DFT. -/
@[simp, grind =] theorem centeredIDFT1D_mul_centeredDFT1D (N : ℕ) [NeZero N] :
    centeredIDFT1D N * centeredDFT1D N = 1 := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [centeredIDFT1D_eq_smul_conjTranspose, Matrix.smul_mul,
    conjTranspose_centeredDFT1D_mul_self, smul_smul, inv_mul_cancel₀ hN, one_smul]

/-- Scaled unitarity of the centered 2D DFT: $\mathcal{F}^* \mathcal{F} = N^2 \mathbf{I}_{N^2}$. -/
@[simp, grind =] theorem conjTranspose_centeredDFT2D_mul_self (N : ℕ) [NeZero N] :
    (centeredDFT2D N)ᴴ * centeredDFT2D N = ((N : ℂ) ^ 2) • 1 := by
  rw [centeredDFT2D_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    conjTranspose_centeredDFT1D_mul_self, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul, sq]

@[simp] lemma centeredDFT2D_mul_conjTranspose_self (N : ℕ) [NeZero N] :
    centeredDFT2D N * (centeredDFT2D N)ᴴ = ((N : ℂ) ^ 2) • 1 := by
  rw [centeredDFT2D_eq_kronecker, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    centeredDFT1D_mul_conjTranspose_self, Matrix.smul_kronecker, Matrix.kronecker_smul,
    Matrix.one_kronecker_one, smul_smul, sq]

/-- The centered 2D IDFT matrix equals $\frac{1}{N^2} \mathcal{F}^*$. -/
theorem centeredIDFT2D_eq_smul_conjTranspose (N : ℕ) :
    centeredIDFT2D N = ((N : ℂ) ^ 2)⁻¹ • (centeredDFT2D N)ᴴ := by
  ext n ν; simp [mul_comm (n.1 : ℤ) (ν.1 : ℤ), mul_comm (n.2 : ℤ) (ν.2 : ℤ)]

/-- Right inversion identity $\mathcal{F} \mathcal{F}^{-1} = \mathbf{I}_{N^2}$ for the 2D DFT. -/
@[simp, grind =] theorem centeredDFT2D_mul_centeredIDFT2D (N : ℕ) [NeZero N] :
    centeredDFT2D N * centeredIDFT2D N = 1 := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [centeredIDFT2D_eq_smul_conjTranspose, Matrix.mul_smul,
    centeredDFT2D_mul_conjTranspose_self, smul_smul, inv_mul_cancel₀ hN2, one_smul]

/-- Left inversion identity $\mathcal{F}^{-1} \mathcal{F} = \mathbf{I}_{N^2}$ for the 2D DFT. -/
@[simp, grind =] theorem centeredIDFT2D_mul_centeredDFT2D (N : ℕ) [NeZero N] :
    centeredIDFT2D N * centeredDFT2D N = 1 := by
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [centeredIDFT2D_eq_smul_conjTranspose, Matrix.smul_mul,
    conjTranspose_centeredDFT2D_mul_self, smul_smul, inv_mul_cancel₀ hN2, one_smul]

@[grind =] lemma centeredIDFT2D_mulVec_centeredDFT2D (N : ℕ) [NeZero N]
    (v : Grid2D N → ℂ) : centeredIDFT2D N *ᵥ (centeredDFT2D N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, centeredIDFT2D_mul_centeredDFT2D, Matrix.one_mulVec]

@[grind =] lemma centeredDFT2D_mulVec_centeredIDFT2D (N : ℕ) [NeZero N]
    (v : Grid2D N → ℂ) : centeredDFT2D N *ᵥ (centeredIDFT2D N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, centeredDFT2D_mul_centeredIDFT2D, Matrix.one_mulVec]

/-- The centered 2D DFT matrix is invertible whenever $N \ne 0$. -/
theorem isUnit_centeredDFT2D (N : ℕ) [NeZero N] : IsUnit (centeredDFT2D N) :=
  ⟨⟨centeredDFT2D N, centeredIDFT2D N,
    centeredDFT2D_mul_centeredIDFT2D N, centeredIDFT2D_mul_centeredDFT2D N⟩, rfl⟩

/-- Matrix-vector multiplication by `centeredDFT2D N` is injective whenever $N \ne 0$. -/
theorem centeredDFT2D_mulVec_injective (N : ℕ) [NeZero N] :
    Function.Injective (centeredDFT2D N *ᵥ ·) := by
  intro u v huv; dsimp only at huv; simpa using congrArg (centeredIDFT2D N *ᵥ ·) huv

@[simp] lemma centeredDFT2D_mulVec_eq_zero_iff {N : ℕ} [NeZero N] {v : Grid2D N → ℂ} :
    centeredDFT2D N *ᵥ v = 0 ↔ v = 0 :=
  ⟨fun h ↦ centeredDFT2D_mulVec_injective N (by simpa using h), fun h ↦ by simp [h]⟩

/-- Matrix-vector multiplication by `centeredIDFT2D N` is injective whenever $N \ne 0$. -/
theorem centeredIDFT2D_mulVec_injective (N : ℕ) [NeZero N] :
    Function.Injective (centeredIDFT2D N *ᵥ ·) := by
  intro u v huv; dsimp only at huv; simpa using congrArg (centeredDFT2D N *ᵥ ·) huv

@[simp] lemma centeredIDFT2D_mulVec_eq_zero_iff {N : ℕ} [NeZero N] {y : Grid2D N → ℂ} :
    centeredIDFT2D N *ᵥ y = 0 ↔ y = 0 :=
  ⟨fun h ↦ centeredIDFT2D_mulVec_injective N (by simpa using h), fun h ↦ by simp [h]⟩

/-- Plancherel's identity for the centered 2D DFT: $\|\mathcal{F} v\|_2^2 = N^2 \|v\|_2^2$. -/
theorem sum_norm_sq_centeredDFT2D_mulVec (N : ℕ) [NeZero N] (v : Grid2D N → ℂ) :
    (∑ ν : Grid2D N, ‖(centeredDFT2D N *ᵥ v) ν‖ ^ 2) =
      (N : ℝ) ^ 2 * ∑ n : Grid2D N, ‖v n‖ ^ 2 := by
  apply Complex.ofReal_injective
  have hnorm : ∀ z : ℂ, (‖z‖ : ℂ) ^ 2 = star z * z := fun z ↦ by
    rw [RCLike.star_def, RCLike.conj_mul]; rfl
  push_cast; simp_rw [hnorm]
  change star (centeredDFT2D N *ᵥ v) ⬝ᵥ (centeredDFT2D N *ᵥ v) = (N : ℂ) ^ 2 * (star v ⬝ᵥ v)
  rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    conjTranspose_centeredDFT2D_mul_self, ← Matrix.dotProduct_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]

/-- Plancherel's identity for the centered 2D IDFT:
$\|\mathcal{F}^{-1} y\|_2^2 = \frac{1}{N^2} \|y\|_2^2$. -/
theorem sum_norm_sq_centeredIDFT2D_mulVec (N : ℕ) [NeZero N] (y : Grid2D N → ℂ) :
    (∑ n : Grid2D N, ‖(centeredIDFT2D N *ᵥ y) n‖ ^ 2) =
      ((N : ℝ) ^ 2)⁻¹ * ∑ ν : Grid2D N, ‖y ν‖ ^ 2 := by
  have hN2 : (N : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (NeZero.ne N))
  have h := sum_norm_sq_centeredDFT2D_mulVec N (centeredIDFT2D N *ᵥ y)
  rw [centeredDFT2D_mulVec_centeredIDFT2D] at h; rw [h, inv_mul_cancel_left₀ hN2]

/-- Two-dimensional $N$-periodic circular convolution on `Grid2D N`. -/
def circConvGrid2D {N : ℕ} [NeZero N] (a b : Grid2D N → ℂ) : Grid2D N → ℂ :=
  fun ν ↦ ∑ r : Grid2D N, a (subModGrid2D N ν r) * b r

lemma circConvGrid2D_def {N : ℕ} [NeZero N] (a b : Grid2D N → ℂ) :
    circConvGrid2D a b = fun ν ↦ ∑ r : Grid2D N, a (subModGrid2D N ν r) * b r := by rfl

@[simp, grind =] lemma circConvGrid2D_apply {N : ℕ} [NeZero N] (a b : Grid2D N → ℂ)
    (ν : Grid2D N) : circConvGrid2D a b ν = ∑ r : Grid2D N, a (subModGrid2D N ν r) * b r := by rfl

/-- Commutativity of two-dimensional $N$-periodic circular convolution. -/
theorem circConvGrid2D_comm {N : ℕ} [NeZero N] (a b : Grid2D N → ℂ) :
    circConvGrid2D a b = circConvGrid2D b a := by
  funext ν
  let e : Grid2D N ≃ Grid2D N :=
    { toFun := fun r ↦ subModGrid2D N ν r
      invFun := fun r ↦ subModGrid2D N ν r
      left_inv := fun r ↦ subModGrid2D_self_cancel N ν r
      right_inv := fun r ↦ subModGrid2D_self_cancel N ν r }
  rw [circConvGrid2D_apply, circConvGrid2D_apply, ← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [e, mul_comm]

/-- Two-dimensional circular convolution theorem: the centered 2D DFT maps pointwise products in
image space to $\frac{1}{N^2}$ times periodic circular convolution in $k$-space. -/
theorem centeredDFT2D_mulVec_mul {N : ℕ} [NeZero N] (u v : Grid2D N → ℂ) :
    centeredDFT2D N *ᵥ (u * v) =
      ((N : ℂ) ^ 2)⁻¹ • circConvGrid2D (centeredDFT2D N *ᵥ u) (centeredDFT2D N *ᵥ v) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hN2 : (N : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hN
  funext ν; simp only [Pi.smul_apply, smul_eq_mul, circConvGrid2D_apply]
  have hshift : ∀ r : Grid2D N, (centeredDFT2D N *ᵥ u) (subModGrid2D N ν r) =
      ∑ n : Grid2D N, ((dftOmega N) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) * u n) *
        (dftOmega N) ^ (-((n.1 : ℤ) * (r.1 : ℤ) + (n.2 : ℤ) * (r.2 : ℤ))) := fun r ↦ by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [centeredDFT2D_apply]
    have hmod :
        ((subModGrid2D N ν r).1 : ℤ) * (n.1 : ℤ) + ((subModGrid2D N ν r).2 : ℤ) * (n.2 : ℤ) ≡
          ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) +
            (-((n.1 : ℤ) * (r.1 : ℤ) + (n.2 : ℤ) * (r.2 : ℤ))) [ZMOD (N : ℤ)] := by
      convert ((coe_fst_subModGrid2D_modEq N ν r).mul_right (n.1 : ℤ)).add
        ((coe_snd_subModGrid2D_modEq N ν r).mul_right (n.2 : ℤ)) using 1; ring
    rw [dftOmega_zpow_eq_of_modEq hmod, zpow_add₀ (dftOmega_ne_zero N)]; ring
  simp_rw [hshift, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hinner :
      (∑ r : Grid2D N, (dftOmega N) ^ (-((n.1 : ℤ) * (r.1 : ℤ) + (n.2 : ℤ) * (r.2 : ℤ))) *
        (centeredDFT2D N *ᵥ v) r) = (N : ℂ) ^ 2 * v n := by
    have hidft : (centeredIDFT2D N *ᵥ (centeredDFT2D N *ᵥ v)) n = v n := by
      rw [centeredIDFT2D_mulVec_centeredDFT2D]
    rw [← hidft, Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [centeredIDFT2D_apply, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hN2, one_mul]
  have hfac :
      (∑ r : Grid2D N, ((dftOmega N) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) * u n) *
        (dftOmega N) ^ (-((n.1 : ℤ) * (r.1 : ℤ) + (n.2 : ℤ) * (r.2 : ℤ))) *
        (centeredDFT2D N *ᵥ v) r) =
      ((dftOmega N) ^ ((ν.1 : ℤ) * (n.1 : ℤ) + (ν.2 : ℤ) * (n.2 : ℤ)) * u n) *
        ∑ r : Grid2D N, (dftOmega N) ^ (-((n.1 : ℤ) * (r.1 : ℤ) + (n.2 : ℤ) * (r.2 : ℤ))) *
          (centeredDFT2D N *ᵥ v) r := by simp_rw [mul_assoc, ← Finset.mul_sum]
  rw [hfac, hinner, centeredDFT2D_apply, Pi.mul_apply]; field_simp [hN]

end CenteredDFTMatrices

end Papers.arxiv_2403_12611

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akram Aldroubi, Carlos Cabrelli, Ursula
   Molter, "Periodic Source Detection in Discrete Dynamical Systems via space-time sampling",
   arXiv:2408.06934, https://arxiv.org/abs/2408.06934, DOI:
   https://doi.org/10.1016/j.exmath.2025.125730. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Field.GeomSum

/-!
# Discrete Fourier Transform in General Complex Hilbert Spaces

This module formalizes Appendix A of Aldroubi, Cabrelli, and Molter
(`arXiv:2408.06934`), establishing the unitary discrete Fourier transform $\mathcal{F}_N$ on
the finite $\ell^2$-product $H^N = \ell^2(\mathbb{Z}_N, H)$ for a complex Hilbert space $H$ and
an integer $N \ge 1$.

## Main declarations

- `HilbertPow`: the $\ell^2$-product `PiLp 2 (fun _ : Fin N ↦ H)`.
- `hilbertDFT`: the linear isometric equivalence $\mathcal{F}_N : H^N \simeq_{\mathrm{li}} H^N$.
- `hilbertDFT_apply` and `hilbertDFT_symm_apply`: explicit forward and inverse Fourier formulas.
- `inner_hilbertDFT` and `norm_hilbertDFT`: unitarity and norm preservation of $\mathcal{F}_N$.
- `riesz_fourier_coeff`: uniqueness and Riesz-representation characterization of Fourier
  coefficients via `InnerProductSpace.toDual`.
- `hilbertDFT_inner_basis` and `hasSum_hilbertDFT_basis`: componentwise Fourier expansion with
  respect to a `HilbertBasis`.
- `hilbertDFT_mem_submodule` and `hilbertDFT_symm_mem_submodule`: invariance of linear subspaces
  under $\mathcal{F}_N$ and $\mathcal{F}_N^{-1}$.
- `dftMatrix`, `dftMatrix_conjTranspose_mul_self`, and `hilbertDFT_eq_dftMatrix_action`: the
  unitary $N \times N$ DFT matrix $F_N$ and its matrix-vector action.

## Source correspondence

- Appendix A, Proposition A.1, Eq. (A.1), and Eq. (A.2) in `arXiv:2408.06934`. All proofs run
  under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2408_06934

open scoped InnerProductSpace Matrix

/-- The finite $\ell^2$-product `H^N` modeled as `PiLp 2 (fun _ : Fin N ↦ H)`. -/
abbrev HilbertPow (H : Type*) (N : ℕ) :=
  PiLp 2 (fun _ : Fin N ↦ H)

private noncomputable def dftWeight (N : ℕ) (n k : Fin N) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (n.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))

private noncomputable def idftWeight (N : ℕ) (k n : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ))

private lemma dftWeight_comm (N : ℕ) (n k : Fin N) :
    dftWeight N n k = dftWeight N k n := by
  unfold dftWeight
  congr 1
  ring

private lemma idftWeight_comm (N : ℕ) (k n : Fin N) :
    idftWeight N k n = idftWeight N n k := by
  unfold idftWeight
  congr 1
  ring

private lemma conj_dftWeight (N : ℕ) (n k : Fin N) :
    starRingEnd ℂ (dftWeight N n k) = idftWeight N k n := by
  unfold dftWeight idftWeight
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_div₀, map_mul, map_neg, map_ofNat, map_natCast, Complex.conj_ofReal,
    Complex.conj_I]
  ring

private lemma idftWeight_mul_dftWeight (N : ℕ) (k m n : Fin N) :
    idftWeight N k m * dftWeight N n k =
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((m.1 : ℂ) - (n.1 : ℂ)) / (N : ℂ)) := by
  unfold idftWeight dftWeight
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma sum_exp_two_pi_mul_I_sub_div (N : ℕ) [NeZero N] (a b : Fin N) :
    ∑ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((a.1 : ℂ) - (b.1 : ℂ)) / (N : ℂ)) =
      if a = b then (N : ℂ) else 0 := by
  have hN0 : N ≠ 0 := NeZero.ne N
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN0
  set z : ℂ :=
    Complex.exp (2 * Real.pi * Complex.I * ((a.1 : ℂ) - (b.1 : ℂ)) / (N : ℂ))
  have hz_pow : ∀ k : ℕ,
      z ^ k =
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * ((a.1 : ℂ) - (b.1 : ℂ)) / (N : ℂ)) := by
    intro k
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hsum :
      ∑ k : Fin N,
          Complex.exp
            (2 * Real.pi * Complex.I * (k.1 : ℂ) * ((a.1 : ℂ) - (b.1 : ℂ)) / (N : ℂ)) =
        ∑ k ∈ Finset.range N, z ^ k := by
    simp_rw [← hz_pow]
    exact Fin.sum_univ_eq_sum_range (fun k ↦ z ^ k) N
  rw [hsum]
  split_ifs with hab
  · subst hab
    have hz1 : z = 1 := by
      simp [z]
    simp [hz1]
  · have hzN : z ^ N = 1 := by
      rw [hz_pow N, Complex.exp_eq_one_iff]
      refine ⟨(a.1 : ℤ) - (b.1 : ℤ), ?_⟩
      push_cast
      field_simp
    have hz_ne_one : z ≠ 1 := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
      · set d : ℕ := b.1 - a.1
        have hd_pos : 0 < d := Nat.sub_pos_of_lt hlt
        have hd_lt : d < N := lt_of_le_of_lt (Nat.sub_le _ _) b.2
        have hd_ndvd : ¬ N ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
        have hpos_ne :
            Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) ≠ 1 := by
          rw [ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN0]
          exact hd_ndvd
        have hz_inv :
            z = (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)))⁻¹ := by
          rw [← Complex.exp_neg]
          dsimp [z, d]
          rw [Nat.cast_sub hlt.le]
          congr 1
          ring
        rw [hz_inv]
        exact inv_ne_one.mpr hpos_ne
      · set d : ℕ := a.1 - b.1
        have hd_pos : 0 < d := Nat.sub_pos_of_lt hgt
        have hd_lt : d < N := lt_of_le_of_lt (Nat.sub_le _ _) a.2
        have hd_ndvd : ¬ N ∣ d := Nat.not_dvd_of_pos_of_lt hd_pos hd_lt
        have hz_eq :
            z = Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) := by
          dsimp [z, d]
          rw [Nat.cast_sub hgt.le]
        rw [hz_eq, ne_eq, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN0]
        exact hd_ndvd
    rw [geom_sum_eq hz_ne_one N, hzN, sub_self, zero_div]

private lemma sum_idftWeight_mul_dftWeight (N : ℕ) [NeZero N] (m n : Fin N) :
    ∑ k : Fin N, idftWeight N k m * dftWeight N n k = if m = n then (N : ℂ) else 0 := by
  simp_rw [idftWeight_mul_dftWeight]
  exact sum_exp_two_pi_mul_I_sub_div N m n

private lemma sum_dftWeight_mul_idftWeight (N : ℕ) [NeZero N] (j k : Fin N) :
    ∑ n : Fin N, dftWeight N n k * idftWeight N j n = if j = k then (N : ℂ) else 0 := by
  have h : ∀ n : Fin N,
      dftWeight N n k * idftWeight N j n = idftWeight N n j * dftWeight N k n := by
    intro n
    rw [dftWeight_comm N n k, idftWeight_comm N j n, mul_comm]
  simp_rw [h]
  exact sum_idftWeight_mul_dftWeight N j k

private lemma inv_sqrt_mul_inv_sqrt_mul_nat (N : ℕ) [NeZero N] :
    ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (N : ℂ) = 1 := by
  have hNC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hsq : (Real.sqrt N : ℂ) * (Real.sqrt N : ℂ) = (N : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [← mul_inv, hsq, inv_mul_cancel₀ hNC]

private lemma dft_inner_sum_eq {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] (q₁ q₂ : HilbertPow H N) :
    ∑ k : Fin N,
      ⟪((Real.sqrt N : ℂ)⁻¹) • ∑ n : Fin N, dftWeight N n k • q₁ n,
        ((Real.sqrt N : ℂ)⁻¹) • ∑ m : Fin N, dftWeight N m k • q₂ m⟫_ℂ =
      ∑ n : Fin N, ⟪q₁ n, q₂ n⟫_ℂ := by
  have hterm : ∀ k : Fin N,
      ⟪((Real.sqrt N : ℂ)⁻¹) • ∑ n : Fin N, dftWeight N n k • q₁ n,
        ((Real.sqrt N : ℂ)⁻¹) • ∑ m : Fin N, dftWeight N m k • q₂ m⟫_ℂ =
      ∑ n : Fin N, ∑ m : Fin N,
        (((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          (idftWeight N k n * dftWeight N m k)) * ⟪q₁ n, q₂ m⟫_ℂ := by
    intro k
    simp only [inner_smul_left, inner_smul_right, sum_inner, inner_sum, Finset.mul_sum,
      conj_dftWeight]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    have hconj : starRingEnd ℂ ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ := by
      simp
    rw [hconj]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ m : Fin N,
      (∑ k : Fin N,
        (((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) *
          (idftWeight N k n * dftWeight N m k)) * ⟪q₁ n, q₂ m⟫_ℂ) =
      if n = m then ⟪q₁ n, q₂ m⟫_ℂ else 0 := by
    intro m
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_idftWeight_mul_dftWeight]
    split_ifs with hnm
    · rw [inv_sqrt_mul_inv_sqrt_mul_nat, one_mul]
    · simp
  simp_rw [hinner]
  simp

private lemma scaled_double_sum_inv {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N] (a : Fin N)
    (w₁ : Fin N → ℂ) (w₂ : Fin N → Fin N → ℂ)
    (hw : ∀ j : Fin N, ∑ k : Fin N, w₁ k * w₂ j k = if a = j then (N : ℂ) else 0)
    (q : Fin N → H) :
    ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N, w₁ k •
        (((Real.sqrt N : ℂ)⁻¹) • ∑ j : Fin N, w₂ j k • q j) = q a := by
  have hsummand : ∀ k : Fin N,
      ((Real.sqrt N : ℂ)⁻¹) • w₁ k •
        (((Real.sqrt N : ℂ)⁻¹) • ∑ j : Fin N, w₂ j k • q j) =
      ∑ j : Fin N,
        (((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (w₁ k * w₂ j k)) • q j := by
    intro k
    rw [Finset.smul_sum, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  rw [Finset.smul_sum]
  simp_rw [hsummand]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin N,
      (∑ k : Fin N,
        (((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (w₁ k * w₂ j k)) • q j) =
      if a = j then q j else 0 := by
    intro j
    rw [← Finset.sum_smul, ← Finset.mul_sum, hw j]
    split_ifs with haj
    · rw [inv_sqrt_mul_inv_sqrt_mul_nat, one_smul]
    · simp
  simp_rw [hinner]
  simp

/-- The unitary discrete Fourier transform $\mathcal{F}_N : H^N \simeq_{\mathrm{li}} H^N$ on a
complex inner product space $H$ for $N \ge 1$. -/
noncomputable def hilbertDFT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] : HilbertPow H N ≃ₗᵢ[ℂ] HilbertPow H N where
  toFun q := WithLp.toLp 2 fun k : Fin N ↦
    ((Real.sqrt N : ℂ)⁻¹) • ∑ n : Fin N,
      Complex.exp (-2 * Real.pi * Complex.I * (n.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) • q n
  invFun qHat := WithLp.toLp 2 fun n : Fin N ↦
    ((Real.sqrt N : ℂ)⁻¹) • ∑ k : Fin N,
      Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ)) • qHat k
  map_add' q₁ q₂ := by
    ext k
    simp [smul_add, Finset.sum_add_distrib]
  map_smul' c q := by
    ext k
    simp only [PiLp.smul_apply, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [smul_smul]
    congr 1
    ring
  left_inv q := by
    ext m
    exact scaled_double_sum_inv N m (fun k ↦ idftWeight N k m) (fun j k ↦ dftWeight N j k)
      (sum_idftWeight_mul_dftWeight N m) q
  right_inv qHat := by
    ext k
    exact scaled_double_sum_inv N k (fun n ↦ dftWeight N n k) (fun j n ↦ idftWeight N j n)
      (fun j ↦ (sum_dftWeight_mul_idftWeight N j k).trans (by simp only [eq_comm])) qHat
  norm_map' q := by
    have hsq :
        ‖WithLp.toLp 2 (fun k : Fin N ↦
          ((Real.sqrt N : ℂ)⁻¹) • ∑ n : Fin N,
            Complex.exp (-2 * Real.pi * Complex.I * (n.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) • q n)‖ ^ 2 =
        ‖q‖ ^ 2 := by
      rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
        PiLp.inner_apply, PiLp.inner_apply]
      congr 1
      exact dft_inner_sum_eq N q q
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Explicit formula for the `k`-th component of the discrete Fourier transform. -/
@[simp]
theorem hilbertDFT_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] (q : HilbertPow H N) (k : Fin N) :
    hilbertDFT H N q k = ((Real.sqrt N : ℂ)⁻¹) •
      ∑ n : Fin N,
        Complex.exp (-2 * Real.pi * Complex.I * (n.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) • q n :=
  rfl

/-- Explicit formula for the `n`-th component of the inverse discrete Fourier transform. -/
@[simp]
theorem hilbertDFT_symm_apply (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] (qHat : HilbertPow H N) (n : Fin N) :
    (hilbertDFT H N).symm qHat n = ((Real.sqrt N : ℂ)⁻¹) •
      ∑ k : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (k.1 : ℂ) * (n.1 : ℂ) / (N : ℂ)) • qHat k :=
  rfl

/-- The discrete Fourier transform on `H^N` preserves the `ℓ²` inner product. -/
theorem inner_hilbertDFT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] (q₁ q₂ : HilbertPow H N) :
    ⟪hilbertDFT H N q₁, hilbertDFT H N q₂⟫_ℂ = ⟪q₁, q₂⟫_ℂ :=
  (hilbertDFT H N).inner_map_map q₁ q₂

/-- The discrete Fourier transform on `H^N` is an isometry. -/
theorem norm_hilbertDFT (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] (q : HilbertPow H N) :
    ‖hilbertDFT H N q‖ = ‖q‖ :=
  (hilbertDFT H N).norm_map q

/-- Riesz-representation characterization of the `k`-th Fourier coefficient:
`hilbertDFT H N (WithLp.toLp 2 q) k` is the unique vector `z : H` satisfying the dual pairing
identity for all `v : H`. -/
theorem riesz_fourier_coeff (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (N : ℕ) [NeZero N] (q : Fin N → H) (k : Fin N) :
    ∀ z : H,
      (∀ v : H, ⟪z, v⟫_ℂ = ((Real.sqrt N : ℂ)⁻¹) *
        ∑ s : Fin N, ⟪q s, v⟫_ℂ *
          Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) ↔
      z = hilbertDFT H N (WithLp.toLp 2 q) k := by
  let L : StrongDual ℂ H :=
    ((Real.sqrt N : ℂ)⁻¹) •
      ∑ s : Fin N,
        Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) •
          innerSL ℂ (q s)
  have hL : ∀ v : H,
      L v = ((Real.sqrt N : ℂ)⁻¹) *
        ∑ s : Fin N, ⟪q s, v⟫_ℂ *
          Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := by
    intro v
    simp only [L, smul_apply, sum_apply, innerSL_apply_apply, smul_eq_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ mul_comm _ _
  have hz0 : ∀ v : H, ⟪hilbertDFT H N (WithLp.toLp 2 q) k, v⟫_ℂ = L v := by
    intro v
    rw [hilbertDFT_apply, inner_smul_left, sum_inner, hL]
    have hconj : starRingEnd ℂ ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ := by
      simp
    rw [hconj]
    congr 1
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [inner_smul_left]
    have hexp :
        starRingEnd ℂ
            (Complex.exp (-2 * Real.pi * Complex.I * (s.1 : ℂ) * (k.1 : ℂ) / (N : ℂ))) =
          Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)) := by
      have hc := conj_dftWeight N s k
      dsimp [dftWeight, idftWeight] at hc
      rw [hc]
      congr 1
      ring
    rw [hexp, mul_comm]
  have hdual0 : (InnerProductSpace.toDual ℂ H).symm L = hilbertDFT H N (WithLp.toLp 2 q) k := by
    apply (InnerProductSpace.toDual ℂ H).injective
    ext v
    rw [LinearIsometryEquiv.apply_symm_apply, InnerProductSpace.toDual_apply_apply, hz0 v]
  intro z
  calc
    (∀ v : H, ⟪z, v⟫_ℂ = ((Real.sqrt N : ℂ)⁻¹) *
        ∑ s : Fin N, ⟪q s, v⟫_ℂ *
          Complex.exp (2 * Real.pi * Complex.I * (s.1 : ℂ) * (k.1 : ℂ) / (N : ℂ)))
      ↔ ∀ v : H, InnerProductSpace.toDual ℂ H z v = L v := by
        simp_rw [hL, InnerProductSpace.toDual_apply_apply]
    _ ↔ InnerProductSpace.toDual ℂ H z = L := ContinuousLinearMap.ext_iff.symm
    _ ↔ z = (InnerProductSpace.toDual ℂ H).symm L :=
        ((InnerProductSpace.toDual ℂ H).eq_symm_apply).symm
    _ ↔ z = hilbertDFT H N (WithLp.toLp 2 q) k := by rw [hdual0]

/-- Componentwise inner-product formula for the discrete Fourier transform along an orthonormal
basis `b : HilbertBasis ι ℂ H`. -/
theorem hilbertDFT_inner_basis {ι : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N]
    (b : HilbertBasis ι ℂ H) (q : HilbertPow H N) (k : Fin N) (i : ι) :
    ⟪b i, hilbertDFT H N q k⟫_ℂ =
      hilbertDFT ℂ N (WithLp.toLp 2 fun n ↦ ⟪b i, q n⟫_ℂ) k := by
  rw [hilbertDFT_apply, hilbertDFT_apply, inner_smul_right, inner_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [inner_smul_right, smul_eq_mul]

/-- Series expansion of `hilbertDFT H N q k` in an orthonormal basis `b : HilbertBasis ι ℂ H` via
scalar discrete Fourier transforms of the coordinate sequences. -/
theorem hasSum_hilbertDFT_basis {ι : Type*} (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N]
    (b : HilbertBasis ι ℂ H) (q : HilbertPow H N) (k : Fin N) :
    HasSum
      (fun i : ι ↦ hilbertDFT ℂ N (WithLp.toLp 2 fun n ↦ ⟪b i, q n⟫_ℂ) k • b i)
      (hilbertDFT H N q k) := by
  convert b.hasSum_repr (hilbertDFT H N q k) using 2 with i
  rw [b.repr_apply_apply, hilbertDFT_inner_basis]

/-- Invariance of any `ℂ`-submodule `W ≤ H` under the discrete Fourier transform. -/
theorem hilbertDFT_mem_submodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) (q : HilbertPow H N)
    (hq : ∀ n : Fin N, q n ∈ W) (k : Fin N) :
    hilbertDFT H N q k ∈ W := by
  rw [hilbertDFT_apply]
  exact W.smul_mem _ (W.sum_mem fun n _ ↦ W.smul_mem _ (hq n))

/-- Invariance of any `ℂ`-submodule `W ≤ H` under the inverse discrete Fourier transform. -/
theorem hilbertDFT_symm_mem_submodule (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : ℕ) [NeZero N] (W : Submodule ℂ H) (qHat : HilbertPow H N)
    (hqHat : ∀ k : Fin N, qHat k ∈ W) (n : Fin N) :
    (hilbertDFT H N).symm qHat n ∈ W := by
  rw [hilbertDFT_symm_apply]
  exact W.smul_mem _ (W.sum_mem fun k _ ↦ W.smul_mem _ (hqHat k))

/-- The $N \times N$ unitary discrete Fourier transform matrix
$F_N = \bigl(\frac{1}{\sqrt{N}} e^{-2\pi i k s / N}\bigr)_{k, s}$. -/
noncomputable def dftMatrix (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun k s ↦
    ((Real.sqrt N : ℂ)⁻¹) *
      Complex.exp (-2 * Real.pi * Complex.I * (k.1 : ℂ) * (s.1 : ℂ) / (N : ℂ))

private lemma dftMatrix_apply_eq (N : ℕ) (k s : Fin N) :
    dftMatrix N k s = ((Real.sqrt N : ℂ)⁻¹) * dftWeight N k s :=
  rfl

private lemma dftMatrix_conjTranspose_apply_eq (N : ℕ) (n k : Fin N) :
    (dftMatrix N)ᴴ n k = ((Real.sqrt N : ℂ)⁻¹) * idftWeight N k n := by
  rw [Matrix.conjTranspose_apply, dftMatrix_apply_eq, star_mul, RCLike.star_def,
    conj_dftWeight, idftWeight_comm, mul_comm]
  have hconj : starRingEnd ℂ ((Real.sqrt N : ℂ)⁻¹) = (Real.sqrt N : ℂ)⁻¹ := by
    simp
  rw [hconj]

/-- Left unitarity $F_N^* F_N = 1$ of the discrete Fourier transform matrix. -/
theorem dftMatrix_conjTranspose_mul_self (N : ℕ) [NeZero N] :
    (dftMatrix N)ᴴ * dftMatrix N = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin N,
      (dftMatrix N)ᴴ i k * dftMatrix N k j =
        ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (idftWeight N k i * dftWeight N k j) := by
    intro k
    rw [dftMatrix_conjTranspose_apply_eq, dftMatrix_apply_eq]
    ring
  have hweight : ∀ k : Fin N,
      idftWeight N k i * dftWeight N k j = idftWeight N k i * dftWeight N j k := by
    intro k
    rw [dftWeight_comm N k j]
  simp_rw [hterm, hweight]
  rw [← Finset.mul_sum, sum_idftWeight_mul_dftWeight]
  split_ifs with hij
  · exact inv_sqrt_mul_inv_sqrt_mul_nat N
  · simp

/-- Right unitarity $F_N F_N^* = 1$ of the discrete Fourier transform matrix. -/
theorem dftMatrix_mul_conjTranspose (N : ℕ) [NeZero N] :
    dftMatrix N * (dftMatrix N)ᴴ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin N,
      dftMatrix N i k * (dftMatrix N)ᴴ k j =
        ((Real.sqrt N : ℂ)⁻¹ * (Real.sqrt N : ℂ)⁻¹) * (dftWeight N k i * idftWeight N j k) := by
    intro k
    rw [dftMatrix_apply_eq, dftMatrix_conjTranspose_apply_eq, dftWeight_comm N i k]
    ring
  simp_rw [hterm]
  rw [← Finset.mul_sum, sum_dftWeight_mul_idftWeight]
  by_cases hij : i = j
  · subst hij
    simp [inv_sqrt_mul_inv_sqrt_mul_nat]
  · simp [hij, Ne.symm hij]

/-- Matrix-vector representation $\widehat{q} = F_N q$ of the discrete Fourier transform. -/
theorem hilbertDFT_eq_dftMatrix_action (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N]
    (q : HilbertPow H N) (k : Fin N) :
    hilbertDFT H N q k = ∑ s : Fin N, dftMatrix N k s • q s := by
  rw [hilbertDFT_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [dftMatrix_apply_eq, mul_smul]
  congr 1
  exact congrArg (fun z : ℂ ↦ Complex.exp z • q s) (by ring)

/-- Matrix-vector representation $q = F_N^* \widehat{q}$ of the inverse discrete Fourier
transform. -/
theorem hilbertDFT_symm_eq_conjTranspose_action (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (N : ℕ) [NeZero N]
    (qHat : HilbertPow H N) (n : Fin N) :
    (hilbertDFT H N).symm qHat n = ∑ k : Fin N, (dftMatrix N)ᴴ n k • qHat k := by
  rw [hilbertDFT_symm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [dftMatrix_conjTranspose_apply_eq, mul_smul]
  rfl

end Papers.arxiv_2408_06934

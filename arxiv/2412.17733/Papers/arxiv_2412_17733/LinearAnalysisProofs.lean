module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy E. Faver, Hermen Jan Hupkes, J.
   Douglas Wright, "Small-amplitude periodic traveling waves in dimer Fermi-Pasta-Ulam-Tsingou
   lattices", arXiv:2412.17733, https://arxiv.org/abs/2412.17733v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_17733.LinearAnalysis
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Linear Spectral Proofs and Transversality for Dimer FPUT Waves

This module establishes the uniform coefficient bounds, kernel and cokernel eigenbasis
characterizations, and Crandall–Rabinowitz–Zeidler transversality identities for periodic
traveling waves in general heterogeneous dimer Fermi–Pasta–Ulam–Tsingou lattices
(`arXiv:2412.17733v1`), building on `Papers.arxiv-2412.17733.LinearAnalysis`.

## Main declarations

* `Papers.arxiv_2412_17733.eigvalPlus_pi_div_two_gt_one_add`,
  `one_add_sub_c_sq_mul_criticalFreq_sq_eq`, `one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero`,
  `abs_one_add_sub_c_sq_mul_criticalFreq_sq_le`,
  `exists_pos_le_abs_one_add_sub_c_sq_mul_criticalFreq_sq`, `Nu_c_pos`, `exists_pos_le_Nu_c`,
  `exists_Nu_c_le`: uniform wave-speed-independent bounds on `1 + κ - c² ω_c²` and the kernel
  normalization factor `Nu_c`.
* `Papers.arxiv_2412_17733.linL_nub0`, `linL_nub1`, `linL_nub2`, `orthonormal_nubBasis`,
  `ker_linL_eq_span`, `ker_adjoint_linL_eq_span`: orthonormal eigenbasis and characterization of
  the three-dimensional kernel and cokernel of `L_c[ω_c]`.
* `Papers.arxiv_2412_17733.inner_linLPrime_nub1_self_eq`,
  `inner_linLPrime_nub1_self_lt_zero`, `exists_pos_le_abs_inner_linLPrime_nub1`,
  `sInf_abs_inner_linLPrime_nub1_pos`, `inner_linLPrime_nub2_self_eq_nub1`,
  `inner_linLPrime_nub1_nub2_eq_zero`, `inner_linLPrime_mem_span_nub1_nub2`: exact spectral
  transversality formula, uniform lower bound, and orthogonality identities on the oscillatory
  kernel.

## Source correspondence

* `arXiv:2412.17733v1`, `cor: eigenfunctions` and Appendix B.1 (`app: ker coker Lc-omegac`,
  `app: the thing is nonzero`): `one_add_sub_c_sq_mul_criticalFreq_sq_eq`,
  `orthonormal_nubBasis`, `ker_linL_eq_span`, `ker_adjoint_linL_eq_span`.
* `arXiv:2412.17733v1`, `cor: transversality`, `lem: other transverse`, `eqn: transverse on nub2`,
  and Appendices B.2 and B.5 (`app: transversality`, `app: other transverse`):
  `inner_linLPrime_nub1_self_eq`, `sInf_abs_inner_linLPrime_nub1_pos`,
  `inner_linLPrime_nub2_self_eq_nub1`, `inner_linLPrime_nub1_nub2_eq_zero`,
  `inner_linLPrime_mem_span_nub1_nub2`.

## Formalization Notes

* Uses the corrected normalization factor `Nu_c` established in
  `Papers.arxiv-2412.17733.LinearAnalysis` so that `nub0`, `nub1`, and `nub2` are unit-norm in the
  periodic `L²` inner product.
-/

public section

noncomputable section

open Complex Filter Real Sobolev Topology TauCeti
open scoped InnerProductSpace Matrix Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Uniform coefficient and normalization bounds -/

section UniformBounds

/-- Strict lower bound `1 + κ < λ̃_+(π / 2)` for general heterogeneous dimers. -/
theorem eigvalPlus_pi_div_two_gt_one_add {κ w : ℝ} (hκ : 0 < κ) (hw : 0 < w)
    (hhet : 1 < w ∨ 1 < κ) :
    1 + κ < eigvalPlus κ w (π / 2) := by
  have hlt : (1 + κ) * (1 - w) < rhoTilde κ w (π / 2) := by
    rcases hhet with hw1 | hκ1
    · linarith [mul_neg_of_pos_of_neg (by positivity : 0 < 1 + κ) (by linarith : 1 - w < 0),
        rhoTilde_pos hκ hw (Or.inl hw1) (π / 2)]
    · have hsq : ((1 + κ) * (1 - w)) ^ 2 < rhoTilde κ w (π / 2) ^ 2 := by
        rw [rhoTilde_sq_diff hκ hw (π / 2), Real.cos_pi_div_two]
        linarith [mul_pos (by positivity : 0 < 4 * w) (sq_pos_iff.mpr (by linarith : 1 - κ ≠ 0))]
      refine (le_abs_self _).trans_lt ?_
      nlinarith [sq_abs ((1 + κ) * (1 - w)), abs_nonneg ((1 + κ) * (1 - w)),
        rhoTilde_pos hκ hw (Or.inr hκ1) (π / 2)]
  rw [eigvalPlus_def]
  linarith

/-- Explicit algebraic expansion of `1 + κ - c² ω_c²` in terms of `ρ̃(ω_c)`. -/
theorem one_add_sub_c_sq_mul_criticalFreq_sq_eq {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    1 + κ - c ^ 2 * criticalFreq κ m c ^ 2 =
      -(((1 + κ) * (1 / m - 1) + rhoTilde κ (1 / m) (criticalFreq κ m c)) / 2) := by
  rw [c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc, eigvalPlus_def]; ring

/-- Negativity `1 + κ - c² ω_c² < 0` above the speed of sound. -/
theorem one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    1 + κ - c ^ 2 * criticalFreq κ m c ^ 2 < 0 := by
  have hw : 0 < 1 / m := one_div_pos.2 hm
  rw [c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]
  linarith [eigvalPlus_pi_div_two_gt_one_add hκ hw hhet,
    eigvalPlus_pi_div_two_le hκ hw (criticalFreq κ m c)]

/-- Uniform upper bound `|1 + κ - c² ω_c²| ≤ (1 + κ)(2 + 1 / m)` above the speed of sound. -/
theorem abs_one_add_sub_c_sq_mul_criticalFreq_sq_le {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    |1 + κ - c ^ 2 * criticalFreq κ m c ^ 2| ≤ (1 + κ) * (2 + 1 / m) := by
  rw [abs_of_neg (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc),
    c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]
  nlinarith [eigvalPlus_le hκ (one_div_pos.2 hm) (criticalFreq κ m c)]

/-- Uniform wave-speed-independent positive lower bound on `|1 + κ - c² ω_c²|`. -/
theorem exists_pos_le_abs_one_add_sub_c_sq_mul_criticalFreq_sq {κ m : ℝ} (hκ : 0 < κ)
    (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ δ > 0, ∀ c : ℝ, speedOfSound κ (1 / m) < |c| →
      δ ≤ |1 + κ - c ^ 2 * criticalFreq κ m c ^ 2| := by
  have hw : 0 < 1 / m := one_div_pos.2 hm
  refine ⟨eigvalPlus κ (1 / m) (π / 2) - (1 + κ),
    sub_pos.2 (eigvalPlus_pi_div_two_gt_one_add hκ hw hhet), fun c hc ↦ ?_⟩
  rw [abs_of_neg (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc),
    c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]
  linarith [eigvalPlus_pi_div_two_le hκ hw (criticalFreq κ m c)]

/-- Strict positivity `0 < Nu_c κ c ω_c` of the kernel normalization factor. -/
theorem Nu_c_pos {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    0 < Nu_c κ c (criticalFreq κ m c) := by
  have hsq : 0 < (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2) ^ 2 :=
    sq_pos_iff.2 (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc).ne
  rw [Nu_c_def]
  refine mul_pos (Real.sqrt_pos.2 zero_lt_two) (Real.sqrt_pos.2 ?_)
  nlinarith [sq_nonneg (1 - κ), sq_nonneg (Real.cos (criticalFreq κ m c))]

/-- Uniform wave-speed-independent positive lower bound on `Nu_c κ c ω_c`. -/
theorem exists_pos_le_Nu_c {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ δ_N > 0, ∀ c : ℝ, speedOfSound κ (1 / m) < |c| →
      δ_N ≤ Nu_c κ c (criticalFreq κ m c) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_one_add_sub_c_sq_mul_criticalFreq_sq hκ hm hhet
  refine ⟨√2 * δ, mul_pos (Real.sqrt_pos.2 zero_lt_two) hδ_pos, fun c hc ↦ ?_⟩
  rw [Nu_c_def]
  refine mul_le_mul_of_nonneg_left ((hδ c hc).trans ?_) (Real.sqrt_nonneg 2)
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by
    nlinarith [sq_nonneg (1 - κ), sq_nonneg (Real.cos (criticalFreq κ m c))])

/-- Uniform wave-speed-independent upper bound on `Nu_c κ c ω_c`. -/
theorem exists_Nu_c_le {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ M_N > 0, ∀ c : ℝ, speedOfSound κ (1 / m) < |c| →
      Nu_c κ c (criticalFreq κ m c) ≤ M_N := by
  let M_N := √2 * √((1 + κ) ^ 2 + ((1 + κ) * (2 + 1 / m)) ^ 2)
  refine ⟨M_N, mul_pos (Real.sqrt_pos.2 zero_lt_two) (Real.sqrt_pos.2 (by positivity)),
    fun c hc ↦ ?_⟩
  rw [Nu_c_def]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg 2)
  have hsq : (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2) ^ 2 ≤ ((1 + κ) * (2 + 1 / m)) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (abs_one_add_sub_c_sq_mul_criticalFreq_sq_le hκ hm hhet hc) 2
  nlinarith [Real.cos_sq_le_one (criticalFreq κ m c)]

end UniformBounds

/-! ### Kernel and cokernel eigenbasis -/

section Eigenfunctions

private theorem toEuclideanLin_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    A.toEuclideanLin v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem toEuclideanLin_one (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    A.toEuclideanLin v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem eq_zero_of_toEuclideanLin_eq_zero {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.det ≠ 0) {v : EuclideanSpace ℂ (Fin 2)} (hv : A.toEuclideanLin v = 0) :
    v = 0 := by
  have h0 : A 0 0 * v 0 + A 0 1 * v 1 = 0 := by
    simpa [toEuclideanLin_zero] using congrArg (fun u ↦ u 0) hv
  have h1 : A 1 0 * v 0 + A 1 1 * v 1 = 0 := by
    simpa [toEuclideanLin_one] using congrArg (fun u ↦ u 1) hv
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  have hv0 : A.det * v 0 = 0 := by rw [hdet]; linear_combination A 1 1 * h0 - A 0 1 * h1
  have hv1 : A.det * v 1 = 0 := by rw [hdet]; linear_combination A 0 0 * h1 - A 1 0 * h0
  ext i; fin_cases i
  · exact (mul_eq_zero.1 hv0).resolve_left hA
  · exact (mul_eq_zero.1 hv1).resolve_left hA

private theorem det_symbolL_ne_zero {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) {n : ℤ}
    (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    (symbolL κ m c (criticalFreq κ m c * n)).det ≠ 0 := by
  have hω : 0 < criticalFreq κ m c := criticalFreq_pos hκ hm hhet hc
  rw [det_symbolL_eq hκ hm c (criticalFreq κ m c * n)]
  have hm0 : (m : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hm.ne'
  have hp : ((c ^ 2 * (criticalFreq κ m c * n) ^ 2 -
      eigvalPlus κ (1 / m) (criticalFreq κ m c * n) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, sub_ne_zero]
    intro heq
    rcases (criticalFreq_unique hκ hm hhet hc (criticalFreq κ m c * n)).1 heq with hpos | hneg
    · exact hn1 (by exact_mod_cast (mul_left_cancel₀ hω.ne' (by linarith) : (n : ℝ) = 1))
    · exact hnm1 (Int.cast_injective (α := ℝ) (by
        simpa using (mul_left_cancel₀ hω.ne' (by linarith) : (n : ℝ) = -1)))
  have hm_eig : ((c ^ 2 * (criticalFreq κ m c * n) ^ 2 -
      eigvalMinus κ (1 / m) (criticalFreq κ m c * n) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, sub_ne_zero]
    intro heq
    exact (mul_ne_zero hω.ne' (Int.cast_ne_zero.2 hn0))
      ((c_sq_mul_sq_eq_eigvalMinus_iff hκ hm hhet hc (criticalFreq κ m c * n)).1 heq)
  exact mul_ne_zero (mul_ne_zero hm0 hp) hm_eig

private theorem inner_hermitian_eq {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : Aᴴ = A)
    (x y : EuclideanSpace ℂ (Fin 2)) :
    inner ℂ (A.toEuclideanLin x) y = inner ℂ x (A.toEuclideanLin y) := by
  have h00 : star (A 0 0) = A 0 0 := congrFun (congrFun hA 0) 0
  have h01 : star (A 1 0) = A 0 1 := congrFun (congrFun hA 0) 1
  have h10 : star (A 0 1) = A 1 0 := congrFun (congrFun hA 1) 0
  have h11 : star (A 1 1) = A 1 1 := congrFun (congrFun hA 1) 1
  simp only [PiLp.inner_apply, Fin.sum_univ_two, toEuclideanLin_zero, toEuclideanLin_one,
    RCLike.inner_apply, map_add, map_mul]
  simp only [← star_def, h00, h01, h10, h11]; ring

private theorem symbolL_nub0_zero (κ m c : ℝ) :
    (symbolL κ m c 0).toEuclideanLin (coeffPair (nub0 (s := 0)) 0) = 0 := by
  ext i; fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.zero_apply, toEuclideanLin_zero,
      toEuclideanLin_one, nub0_def, coeffPair_pairConstMode, Matrix.cons_val_zero,
      Matrix.cons_val_one, Pi.single_eq_same, symbolL_zero_zero, symbolL_zero_one,
      symbolL_one_zero, symbolL_one_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] <;>
    push_cast <;> ring

private theorem symbolL_muVec_eq_zero (κ m c : ℝ) :
    (symbolL κ m c (criticalFreq κ m c)).toEuclideanLin
        (muVec κ c (criticalFreq κ m c)) = 0 := by
  set ω := criticalFreq κ m c
  have h0 : (symbolL κ m c ω).toEuclideanLin (muVec κ c ω) 0 = 0 := by
    rw [toEuclideanLin_zero, symbolL_zero_zero, symbolL_zero_one, muVec_zero, muVec_one]
    push_cast; ring
  have h1_det : (symbolL κ m c ω).toEuclideanLin (muVec κ c ω) 1 = (symbolL κ m c ω).det := by
    rw [toEuclideanLin_one, Matrix.det_fin_two, symbolL_zero_zero, symbolL_zero_one,
      symbolL_one_zero, symbolL_one_one, muVec_zero, muVec_one]
    push_cast; ring
  ext i; fin_cases i
  · simpa using h0
  · simp only [Fin.mk_one, Fin.isValue, PiLp.zero_apply]
    rw [h1_det]
    by_cases h : 0 < κ ∧ 0 < m ∧ (1 < 1 / m ∨ 1 < κ) ∧ speedOfSound κ (1 / m) < |c|
    · rw [det_symbolL_eq h.1 h.2.1 c ω, show ω = criticalFreq κ m c from rfl,
        c_sq_mul_criticalFreq_sq_eq h.1 h.2.1 h.2.2.1 h.2.2.2]
      simp
    · have hω0 : ω = 0 := dite_eq_right h
      rw [hω0, Matrix.det_fin_two, symbolL_zero_zero, symbolL_zero_one, symbolL_one_zero,
        symbolL_one_one]
      simp only [Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, neg_zero, zero_add, Complex.exp_zero]
      push_cast; ring

/-- The constant eigenmode `nub0` lies in the kernel of `linL` at every wave speed and frequency. -/
@[simp]
theorem linL_nub0 (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) :
    linL r s h κ m c ω nub0 = 0 := by
  apply ext_coeffPair; intro n
  rw [coeffPair_linL, coeffPair_zero]
  rcases eq_or_ne n 0 with rfl | hn
  · have hc0 : coeffPair (nub0 (s := s)) 0 = coeffPair (nub0 (s := 0)) 0 := by
      rw [nub0_def, coeffPair_pairConstMode, ← coeffPair_pairConstMode (s := 0), ← nub0_def]
    simpa [hc0] using symbolL_nub0_zero κ m c
  · have hcn : coeffPair (nub0 (s := s)) n = 0 := by
      rw [nub0_def]; ext i; fin_cases i <;> simp [hn]
    rw [hcn, map_zero]

/-- The first oscillatory eigenmode `nub1` lies in the kernel of `linL` at `ω_c`. -/
@[simp]
theorem linL_nub1 (r s : ℝ) (h : r + 2 ≤ s) (κ m c : ℝ) :
    linL r s h κ m c (criticalFreq κ m c) (nub1 κ m c) = 0 := by
  set ω := criticalFreq κ m c
  have h1 : coeffPair (linL r s h κ m c ω (nub1 κ m c)) 1 = 0 := by
    rw [coeffPair_linL]
    have hc1 : coeffPair (nub1 (s := s) κ m c) 1 =
        (((Nu_c κ c ω)⁻¹ : ℝ) : ℂ) • muVec κ c ω := by
      ext i; rw [nub1_def, coeffPair_pairRealMode_self one_ne_zero]
      fin_cases i <;> simp [ω, div_eq_mul_inv, mul_comm]
    rw [Int.cast_one, mul_one, hc1, map_smul, symbolL_muVec_eq_zero, smul_zero]
  apply ext_coeffPair; intro n
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [h1, coeffPair_zero]
  · rcases eq_or_ne n (-1) with rfl | hnm1
    · ext i; rw [coeffPair_neg_coord, h1, PiLp.zero_apply, star_zero, coeffPair_zero,
        PiLp.zero_apply]
    · rw [coeffPair_linL, coeffPair_zero, nub1_def, coeffPair_pairRealMode_of_ne hn1 hnm1,
        map_zero]

/-- The second oscillatory eigenmode `nub2` lies in the kernel of `linL` at `ω_c`. -/
@[simp]
theorem linL_nub2 (r s : ℝ) (h : r + 2 ≤ s) (κ m c : ℝ) :
    linL r s h κ m c (criticalFreq κ m c) (nub2 κ m c) = 0 := by
  rw [← pairShift_neg_pi_div_two_nub1, linL_pairShift, linL_nub1, map_zero]

/-- Orthonormality of the periodic `L²` eigenbasis `(nub0, nub1, nub2)` above the speed of sound. -/
theorem orthonormal_nubBasis {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    Orthonormal ℝ ![nub0 (s := 0), nub1 κ m c, nub2 κ m c] := by
  obtain ⟨h00, h11, h22, h01, h02, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  rw [orthonormal_iff_ite]; intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, ↓reduceIte, one_ne_zero, zero_ne_one,
      (by decide : (0 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 0),
      (by decide : (1 : Fin 3) ≠ 2), (by decide : (2 : Fin 3) ≠ 1)]
  all_goals first | exact h00 | exact h11 | exact h22 | exact h01 | exact h02 | exact h12 |
    (rw [real_inner_comm]; first | exact h01 | exact h02 | exact h12)

private theorem mem_span_nub_iff_forall_symbolL_eq_zero {s κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (φ : SobolevPair s) :
    (∀ n : ℤ, (symbolL κ m c (criticalFreq κ m c * n)).toEuclideanLin (coeffPair φ n) = 0) ↔
      φ ∈ Submodule.span ℝ ({nub0, nub1 κ m c, nub2 κ m c} : Set (SobolevPair s)) := by
  set ω := criticalFreq κ m c
  set N := Nu_c κ c ω
  constructor
  · intro hker
    have hN_c : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Nu_c_pos hκ hm hhet hc).ne'
    have hv2_ne : (muVec κ c ω 1 : ℂ) ≠ 0 := by
      rw [muVec_one, Complex.ofReal_ne_zero]
      exact (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc).ne
    have h0_eq : coeffPair φ 0 0 = coeffPair φ 0 1 := by
      have h0 := congrArg (fun u ↦ u 0) (hker 0)
      simp only [Fin.isValue, PiLp.zero_apply, Int.cast_zero, mul_zero, toEuclideanLin_zero,
        symbolL_zero_zero, symbolL_zero_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, Complex.ofReal_zero, neg_zero, zero_add, Complex.exp_zero] at h0
      have h1k : ((1 + κ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by positivity)
      have hsub : ((1 + κ : ℝ) : ℂ) * (coeffPair φ 0 0 - coeffPair φ 0 1) = 0 := by
        push_cast at h0 ⊢; linear_combination h0
      exact sub_eq_zero.1 ((mul_eq_zero.1 hsub).resolve_left h1k)
    have h1_rel : muVec κ c ω 1 * coeffPair φ 1 0 = muVec κ c ω 0 * coeffPair φ 1 1 := by
      have h1 := congrArg (fun u ↦ u 0) (hker 1)
      simp only [Fin.isValue, PiLp.zero_apply, Int.cast_one, mul_one, toEuclideanLin_zero,
        symbolL_zero_zero, symbolL_zero_one] at h1
      rw [muVec_zero, muVec_one]; push_cast at h1 ⊢; linear_combination h1
    set z : ℂ := coeffPair φ 1 1 / muVec κ c ω 1
    have hz1 : coeffPair φ 1 1 = z * muVec κ c ω 1 := (div_mul_cancel₀ _ hv2_ne).symm
    have hz0 : coeffPair φ 1 0 = z * muVec κ c ω 0 :=
      mul_left_cancel₀ hv2_ne (by rw [h1_rel, hz1]; ring)
    let a₀ : ℝ := √2 * (coeffPair φ 0 0).re
    let a₁ : ℝ := N * z.re
    let a₂ : ℝ := -(N * z.im)
    let ψ : SobolevPair s := a₀ • nub0 + a₁ • nub1 κ m c + a₂ • nub2 κ m c
    have hψ_mem : ψ ∈ Submodule.span ℝ ({nub0, nub1 κ m c, nub2 κ m c} : Set (SobolevPair s)) :=
      add_mem (add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    suffices hφψ : φ = ψ from hφψ ▸ hψ_mem
    have hc1_eq : coeffPair φ 1 = coeffPair ψ 1 := by
      have hz_decomp : ((z.re : ℂ) + (z.im : ℂ) * I) = z := Complex.re_add_im z
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ψ, nub0_def, nub1_def, nub2_def,
          coeffPair_add, coeffPair_smul, coeffPair_pairConstMode,
          coeffPair_pairRealMode_self one_ne_zero, PiLp.add_apply, PiLp.smul_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_of_ne one_ne_zero,
          Complex.real_smul, a₁, a₂, Complex.ofReal_neg, Complex.ofReal_mul]
      · change coeffPair φ 1 0 = ↑a₀ * 0 + ↑N * ↑z.re * (muVec κ c ω 0 / ↑N) +
          -(↑N * ↑z.im) * (-I * muVec κ c ω 0 / ↑N)
        rw [hz0]; field_simp [hN_c]; linear_combination -muVec κ c ω 0 * hz_decomp
      · change coeffPair φ 1 1 = ↑a₀ * 0 + ↑N * ↑z.re * (muVec κ c ω 1 / ↑N) +
          -(↑N * ↑z.im) * (-I * muVec κ c ω 1 / ↑N)
        rw [hz1]; field_simp [hN_c]; linear_combination -muVec κ c ω 1 * hz_decomp
    apply ext_coeffPair; intro n
    rcases eq_or_ne n 0 with rfl | hn0
    · have hc0_real : coeffPair φ 0 0 = ((coeffPair φ 0 0).re : ℂ) :=
        Complex.ext (by simp) (by simpa using im_coeffPair_zero φ 0)
      have hsqrt2 : (√2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 zero_lt_two).ne'
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ψ, nub0_def, nub1_def, nub2_def,
          coeffPair_add, coeffPair_smul, coeffPair_pairConstMode,
          coeffPair_pairRealMode_of_ne zero_ne_one (by norm_num : (0 : ℤ) ≠ -1),
          PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Pi.single_eq_same, Complex.real_smul, a₀, Complex.ofReal_mul,
          Complex.ofReal_div, Complex.ofReal_one]
      · change coeffPair φ 0 0 = ↑√2 * ↑(coeffPair φ 0 0).re * (1 / ↑√2) + ↑a₁ * 0 + ↑a₂ * 0
        rw [hc0_real]; simp only [Complex.ofReal_re]; field_simp [hsqrt2]; ring
      · change coeffPair φ 0 1 = ↑√2 * ↑(coeffPair φ 0 0).re * (1 / ↑√2) + ↑a₁ * 0 + ↑a₂ * 0
        rw [← h0_eq, hc0_real]; simp only [Complex.ofReal_re]; field_simp [hsqrt2]; ring
    · rcases eq_or_ne n 1 with rfl | hn1
      · exact hc1_eq
      · rcases eq_or_ne n (-1) with rfl | hnm1
        · ext i; rw [coeffPair_neg_coord, coeffPair_neg_coord, hc1_eq]
        · have hφn : coeffPair φ n = 0 :=
            eq_zero_of_toEuclideanLin_eq_zero (det_symbolL_ne_zero hκ hm hhet hc hn0 hn1 hnm1)
              (hker n)
          have hψn : coeffPair ψ n = 0 := by
            ext i; fin_cases i <;>
              simp [ψ, nub0_def, nub1_def, nub2_def, hn0, coeffPair_pairRealMode_of_ne hn1 hnm1]
          rw [hφn, hψn]
  · intro hmem
    have h0 (n : ℤ) : (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair (nub0 (s := s)) n) = 0 := by
      have h := congrArg (fun u ↦ coeffPair u n) (linL_nub0 (s - 2) s (by linarith) κ m c ω)
      rwa [coeffPair_linL, coeffPair_zero] at h
    have h1 (n : ℤ) :
        (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair (nub1 (s := s) κ m c) n) = 0 := by
      have h := congrArg (fun u ↦ coeffPair u n) (linL_nub1 (s - 2) s (by linarith) κ m c)
      rwa [coeffPair_linL, coeffPair_zero, show criticalFreq κ m c = ω from rfl] at h
    have h2 (n : ℤ) :
        (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair (nub2 (s := s) κ m c) n) = 0 := by
      have h := congrArg (fun u ↦ coeffPair u n) (linL_nub2 (s - 2) s (by linarith) κ m c)
      rwa [coeffPair_linL, coeffPair_zero, show criticalFreq κ m c = ω from rfl] at h
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hmem
    · intro x hx n
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl
      · exact h0 n
      · exact h1 n
      · exact h2 n
    · intro n; rw [coeffPair_zero, map_zero]
    · intro x y _ _ hx hy n; rw [coeffPair_add, map_add, hx n, hy n, add_zero]
    · intro a x _ hx n
      rw [coeffPair_smul, show a • coeffPair x n = (a : ℂ) • coeffPair x n by
        ext i; simp [Complex.real_smul], map_smul, hx n, smul_zero]

/-- Characterization of the kernel of `linL 0 s` (`s ≥ 2`) at the critical frequency `ω_c`. -/
theorem ker_linL_eq_span {s : ℝ} (hs : 2 ≤ s) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (φ : SobolevPair s) :
    linL 0 s (by linarith) κ m c (criticalFreq κ m c) φ = 0 ↔
      φ ∈ Submodule.span ℝ ({nub0, nub1 κ m c, nub2 κ m c} : Set (SobolevPair s)) := by
  rw [← mem_span_nub_iff_forall_symbolL_eq_zero hκ hm hhet hc]
  exact ⟨fun h n ↦ by
      have hn := congrArg (fun u ↦ coeffPair u n) h
      rwa [coeffPair_linL, coeffPair_zero] at hn,
    fun h ↦ ext_coeffPair fun n ↦ by rw [coeffPair_linL, coeffPair_zero, h n]⟩

private theorem linL_pairRealMode (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω : ℝ) {k : ℤ} (hk : k ≠ 0)
    (w : EuclideanSpace ℂ (Fin 2)) :
    linL r s h κ m c ω (pairRealMode k (w 0) (w 1)) =
      pairRealMode k ((symbolL κ m c (ω * k)).toEuclideanLin w 0)
        ((symbolL κ m c (ω * k)).toEuclideanLin w 1) := by
  set u := (symbolL κ m c (ω * k)).toEuclideanLin w
  have hc_k : coeffPair (linL r s h κ m c ω (pairRealMode k (w 0) (w 1))) k =
      WithLp.toLp 2 ![u 0, u 1] := by
    rw [coeffPair_linL, coeffPair_pairRealMode_self hk,
      show WithLp.toLp 2 ![w 0, w 1] = w by ext i; fin_cases i <;> rfl]
    ext i; fin_cases i <;> rfl
  apply ext_coeffPair; intro n
  by_cases h1 : n = k
  · subst h1; rw [hc_k, coeffPair_pairRealMode_self hk]
  · by_cases h2 : n = -k
    · subst h2; ext i; rw [coeffPair_neg_coord, hc_k, coeffPair_pairRealMode_neg hk]
      fin_cases i <;> rfl
    · rw [coeffPair_linL, coeffPair_pairRealMode_of_ne h1 h2, map_zero,
        coeffPair_pairRealMode_of_ne h1 h2]

/-- Characterization of the kernel of the Hilbert-space adjoint `(linL 0 2)†` at `ω_c`. -/
theorem ker_adjoint_linL_eq_span {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (η : SobolevPair 0) :
    ContinuousLinearMap.adjoint
        (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)) η = 0 ↔
      η ∈ Submodule.span ℝ ({nub0, nub1 κ m c, nub2 κ m c} : Set (SobolevPair 0)) := by
  set ω := criticalFreq κ m c
  set L := linL 0 2 (by norm_num) κ m c ω
  rw [← mem_span_nub_iff_forall_symbolL_eq_zero hκ hm hhet hc]
  constructor
  · intro hadj n
    have hortho : ∀ φ : SobolevPair 2, inner ℝ (L φ) η = 0 := fun φ ↦ by
      rw [← ContinuousLinearMap.adjoint_inner_right, hadj, inner_zero_right]
    rcases eq_or_ne n 0 with rfl | hn
    · have hL10 : L (pairConstMode 1 0) = pairConstMode (1 + κ) (-(1 + κ)) := by
        apply ext_coeffPair; intro k
        rcases eq_or_ne k 0 with rfl | hk
        · ext i; fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, L, coeffPair_linL,
              coeffPair_pairConstMode, Int.cast_zero, mul_zero, toEuclideanLin_zero,
              toEuclideanLin_one, symbolL_zero_zero, symbolL_zero_one, symbolL_one_zero,
              symbolL_one_one, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_eq_same,
              Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              neg_zero, Complex.exp_zero] <;>
            push_cast <;> ring
        · have hc_zero : coeffPair (pairConstMode (s := 2) 1 0) k = 0 := by
            ext i; fin_cases i <;> simp [hk]
          have hc_rhs : coeffPair (pairConstMode (s := 0) (1 + κ) (-(1 + κ))) k = 0 := by
            ext i; fin_cases i <;> simp [hk]
          rw [show L (pairConstMode 1 0) = linL 0 2 (by norm_num) κ m c ω (pairConstMode 1 0)
            from rfl, coeffPair_linL, hc_zero, map_zero, hc_rhs]
      have h0 := hortho (pairConstMode 1 0)
      rw [hL10, real_inner_comm, inner_pairConstMode_right] at h0
      have heq : coeffPair η 0 0 = coeffPair η 0 1 :=
        Complex.ext (by nlinarith) (by rw [im_coeffPair_zero, im_coeffPair_zero])
      ext i; fin_cases i <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.zero_apply, Int.cast_zero, mul_zero,
          toEuclideanLin_zero, toEuclideanLin_one, symbolL_zero_zero, symbolL_zero_one,
          symbolL_one_zero, symbolL_one_one, heq, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, neg_zero, Complex.exp_zero] <;>
        push_cast <;> ring
    · set u := (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair η n)
      have htest := hortho (pairRealMode n (u 0) (u 1))
      rw [linL_pairRealMode 0 2 (by norm_num) κ m c ω hn u, real_inner_comm,
        inner_pairRealMode_right η hn] at htest
      set v := (symbolL κ m c (ω * n)).toEuclideanLin u
      have hv_inner : coeffPair η n 0 * star (v 0) + coeffPair η n 1 * star (v 1) =
          inner ℂ v (coeffPair η n) := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, Complex.star_def]
      have hu_norm : inner ℂ v (coeffPair η n) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_hermitian_eq (symbolL_conjTranspose κ m c (ω * n)), inner_self_eq_norm_sq_to_K]
        simp
      rw [hv_inner, hu_norm, Complex.ofReal_re] at htest
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by linarith))
  · intro hker
    refine inner_self_eq_zero (𝕜 := ℝ) |>.1 ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    refine (hasSum_inner (L _) η).unique (hasSum_zero.congr_fun fun n ↦ ?_)
    rw [coeffPair_linL, inner_hermitian_eq (symbolL_conjTranspose κ m c (ω * n)), hker n,
      inner_zero_right, Complex.zero_re, mul_zero]

end Eigenfunctions

/-! ### Transversality and kernel orthogonality identities -/

section Transversality

/-- Equivariance of the frequency derivative `linLPrime` with respect to spatial shifts. -/
theorem linLPrime_pairShift (r s : ℝ) (h : r + 2 ≤ s) (κ m c ω θ : ℝ) (φ : SobolevPair s) :
    linLPrime r s h κ m c ω (pairShift θ φ) = pairShift θ (linLPrime r s h κ m c ω φ) :=
  ext_coeffPair fun n ↦ by
    rw [coeffPair_linLPrime, coeffPair_pairShift, coeffPair_pairShift, coeffPair_linLPrime,
      map_smul, smul_comm]

private theorem inner_linLPrime_eq (s : ℝ) (h : 2 ≤ s) (κ m c ω : ℝ) (φ ψ : SobolevPair s) :
    inner ℝ (linLPrime 0 s (by linarith) κ m c ω φ) (pairInclusion (by linarith) ψ) =
      inner ℝ (pairInclusion (by linarith) φ) (linLPrime 0 s (by linarith) κ m c ω ψ) := by
  refine (hasSum_inner (linLPrime 0 s (by linarith) κ m c ω φ)
    (pairInclusion (by linarith) ψ)).unique ?_
  refine (hasSum_inner (pairInclusion (by linarith) φ)
    (linLPrime 0 s (by linarith) κ m c ω ψ)).congr_fun fun n ↦ ?_
  simp only [coeffPair_linLPrime, coeffPair_pairInclusion, inner_smul_left, inner_smul_right,
    map_intCast, inner_hermitian_eq (symbolLPrime_conjTranspose κ m c (ω * n))]

/-- Exact spectral formula for `⟨L_c'[ω_c] ν₁^c, ν₁^c⟩` above the speed of sound. -/
theorem inner_linLPrime_nub1_self_eq {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
        (nub1 κ m c) =
      (2 * m * rhoTilde κ (1 / m) (criticalFreq κ m c) *
        (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2) /
        Nu_c κ c (criticalFreq κ m c) ^ 2) *
      (2 * c ^ 2 * criticalFreq κ m c -
        deriv (eigvalPlus κ (1 / m)) (criticalFreq κ m c)) := by
  set ω := criticalFreq κ m c
  set w := 1 / m
  set N := Nu_c κ c ω
  set ρ := rhoTilde κ w ω
  set v₂ := 1 + κ - c ^ 2 * ω ^ 2
  have hw : 0 < w := one_div_pos.2 hm
  have hρ_pos : 0 < ρ := rhoTilde_pos hκ hw hhet ω
  have hN_ne : N ≠ 0 := (Nu_c_pos hκ hm hhet hc).ne'
  have hc1 : coeffPair (nub1 (s := 2) κ m c) 1 = (((N⁻¹ : ℝ) : ℂ)) • muVec κ c ω := by
    ext i; rw [nub1_def, coeffPair_pairRealMode_self one_ne_zero]
    fin_cases i <;> simp [ω, N, div_eq_mul_inv, mul_comm]
  rw [nub1_def (s := 0), inner_pairRealMode_right _ one_ne_zero]
  simp only [coeffPair_linLPrime, Int.cast_one, one_smul, mul_one, hc1, map_smul, PiLp.smul_apply,
    smul_eq_mul, star_div₀, Complex.star_def, Complex.conj_ofReal]
  have hexp1 : Complex.exp (I * ω) = (Real.cos ω : ℂ) + (Real.sin ω : ℂ) * I := by
    rw [mul_comm I (ω : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp2 : Complex.exp (-I * ω) = (Real.cos ω : ℂ) - (Real.sin ω : ℂ) * I := by
    rw [show (-I * ω : ℂ) = ((-ω : ℝ) : ℂ) * I by simp only [Complex.ofReal_neg]; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
    ring
  set q : ℂ :=
    (symbolLPrime κ m c ω).toEuclideanLin (muVec κ c ω) 0 * star (muVec κ c ω 0) +
      (symbolLPrime κ m c ω).toEuclideanLin (muVec κ c ω) 1 * star (muVec κ c ω 1)
  have hfactor :
      (↑N⁻¹ * (symbolLPrime κ m c ω).toEuclideanLin (muVec κ c ω) 0 *
          ((starRingEnd ℂ) (muVec κ c ω 0) / ↑N) +
        ↑N⁻¹ * (symbolLPrime κ m c ω).toEuclideanLin (muVec κ c ω) 1 *
          ((starRingEnd ℂ) (muVec κ c ω 1) / ↑N)).re = q.re / N ^ 2 := by
    have hq_div :
        ↑N⁻¹ * (symbolLPrime κ m c ω).toEuclideanLin (muVec κ c ω) 0 *
            ((starRingEnd ℂ) (muVec κ c ω 0) / ↑N) +
          ↑N⁻¹ * (symbolLPrime κ m c ω).toEuclideanLin (muVec κ c ω) 1 *
            ((starRingEnd ℂ) (muVec κ c ω 1) / ↑N) = q * (((N ^ 2)⁻¹ : ℝ) : ℂ) := by
      simp only [q, Complex.star_def, Complex.ofReal_inv, Complex.ofReal_pow]; ring
    rw [hq_div, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      div_eq_mul_inv]
  rw [show ω = criticalFreq κ m c from rfl] at hfactor
  rw [show Nu_c κ c (criticalFreq κ m c) = N from rfl,
    show criticalFreq κ m c = ω from rfl, hfactor]
  have hq_re : q.re =
      -2 * c ^ 2 * ω * ((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + m * v₂ ^ 2) +
        8 * κ * Real.sin ω * Real.cos ω * v₂ := by
    simp only [q, toEuclideanLin_zero, toEuclideanLin_one, symbolLPrime_zero_zero,
      symbolLPrime_zero_one, symbolLPrime_one_zero, symbolLPrime_one_one, muVec_zero, muVec_one,
      hexp1, hexp2, show 1 + κ - c ^ 2 * ω ^ 2 = v₂ from rfl]
    simp only [map_add, map_sub, map_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.add_im,
      Complex.sub_im, Complex.mul_im, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    linear_combination -2 * c ^ 2 * ω * (1 - κ) ^ 2 * Real.sin_sq_add_cos_sq ω
  have hv2_eq : v₂ = ((1 + κ) * (1 - w) - ρ) / 2 := by
    have h := one_add_sub_c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc
    dsimp only [ω, w, ρ, v₂] at h ⊢; linarith
  have hw_quad : w * ((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2) + v₂ ^ 2 = -ρ * v₂ := by
    have hρ2 := rhoTilde_sq_diff hκ hw ω
    change ρ ^ 2 = ((1 + κ) * (1 - w)) ^ 2 + 4 * w * (1 - κ) ^ 2 + 16 * κ * w * Real.cos ω ^ 2
      at hρ2
    rw [hv2_eq]; linear_combination -hρ2 / 4
  have hmw : m * w = 1 := mul_one_div_cancel hm.ne'
  have hm_quad : (1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2 + m * v₂ ^ 2 = -m * ρ * v₂ := by
    linear_combination m * hw_quad - ((1 - κ) ^ 2 + 4 * κ * Real.cos ω ^ 2) * hmw
  have hsin_cos : 8 * κ * Real.sin ω * Real.cos ω = -m * ρ * deriv (eigvalPlus κ w) ω := by
    rw [deriv_eigvalPlus hκ hw hhet ω]
    have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
    have hm0 : m ≠ 0 := hm.ne'
    change 8 * κ * Real.sin ω * Real.cos ω =
      -m * ρ * (-8 * κ * (1 / m) * Real.sin ω * Real.cos ω / ρ)
    field_simp [hρ_ne, hm0]
  rw [hq_re, hm_quad, hsin_cos]
  field_simp [hN_ne]; ring

/-- Strict negativity `⟨L_c'[ω_c] ν₁^c, ν₁^c⟩ < 0` above the speed of sound. -/
theorem inner_linLPrime_nub1_self_lt_zero {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
      (nub1 κ m c) < 0 := by
  rw [inner_linLPrime_nub1_self_eq hκ hm hhet hc]
  have hρ : 0 < rhoTilde κ (1 / m) (criticalFreq κ m c) :=
    rhoTilde_pos hκ (one_div_pos.2 hm) hhet (criticalFreq κ m c)
  have hv₂ := one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc
  have hN2 : 0 < Nu_c κ c (criticalFreq κ m c) ^ 2 := sq_pos_iff.2 (Nu_c_pos hκ hm hhet hc).ne'
  have h1 : 1 < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have htr_gt := two_mul_c_sq_mul_sub_deriv_eigvalPlus_gt hκ hm hhet hc
    (criticalFreq_pos hκ hm hhet hc) (c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc)
  have htr : 0 < 2 * c ^ 2 * criticalFreq κ m c -
      deriv (eigvalPlus κ (1 / m)) (criticalFreq κ m c) :=
    lt_trans (mul_pos (by linarith) (Real.sqrt_pos.2 (by positivity))) htr_gt
  exact mul_neg_of_neg_of_pos
    (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hv₂) hN2) htr

/-- Uniform wave-speed-independent positive lower bound on `|⟨L_c'[ω_c] ν₁^c, ν₁^c⟩|`. -/
theorem exists_pos_le_abs_inner_linLPrime_nub1 {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ δ > 0, ∀ c : ℝ, speedOfSound κ (1 / m) < |c| →
      δ ≤ |inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
        (nub1 κ m c)| := by
  have hw : 0 < 1 / m := one_div_pos.2 hm
  obtain ⟨δ_v, hδ_v_pos, hδ_v⟩ := exists_pos_le_abs_one_add_sub_c_sq_mul_criticalFreq_sq hκ hm hhet
  obtain ⟨M_N, hM_N_pos, hM_N⟩ := exists_Nu_c_le hκ hm hhet
  obtain ⟨δ_t, hδ_t_pos, hδ_t⟩ := exists_pos_le_two_mul_c_sq_mul_criticalFreq_sub_deriv hκ hm hhet
  have hρ₀_pos : 0 < rhoTilde κ (1 / m) (π / 2) := rhoTilde_pos hκ hw hhet (π / 2)
  refine ⟨(2 * m * rhoTilde κ (1 / m) (π / 2) * δ_v / M_N ^ 2) * δ_t, by positivity,
    fun c hc ↦ ?_⟩
  rw [inner_linLPrime_nub1_self_eq hκ hm hhet hc, abs_mul, abs_div]
  have hρ_ge : rhoTilde κ (1 / m) (π / 2) ≤ rhoTilde κ (1 / m) (criticalFreq κ m c) := by
    have hle := eigvalPlus_pi_div_two_le hκ hw (criticalFreq κ m c)
    rw [eigvalPlus_def, eigvalPlus_def] at hle; linarith
  have hN_pos : 0 < Nu_c κ c (criticalFreq κ m c) := Nu_c_pos hκ hm hhet hc
  have hnum_ge : 2 * m * rhoTilde κ (1 / m) (π / 2) * δ_v ≤
      |2 * m * rhoTilde κ (1 / m) (criticalFreq κ m c) *
        (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2)| := by
    rw [abs_mul, abs_of_pos (mul_pos (by positivity) (hρ₀_pos.trans_le hρ_ge))]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hρ_ge (by positivity)) (hδ_v c hc) hδ_v_pos.le
      (mul_nonneg (by positivity) (hρ₀_pos.trans_le hρ_ge).le)
  have hfac1_ge : 2 * m * rhoTilde κ (1 / m) (π / 2) * δ_v / M_N ^ 2 ≤
      |2 * m * rhoTilde κ (1 / m) (criticalFreq κ m c) *
        (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2)| / |Nu_c κ c (criticalFreq κ m c) ^ 2| := by
    rw [abs_of_pos (sq_pos_iff.2 hN_pos.ne')]
    exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_iff.2 hN_pos.ne')
      (pow_le_pow_left₀ hN_pos.le (hM_N c hc) 2)).trans
      (div_le_div_of_nonneg_right hnum_ge (sq_nonneg _))
  exact mul_le_mul hfac1_ge ((hδ_t c hc).trans (le_abs_self _)) hδ_t_pos.le (by positivity)

/-- Positivity of the infimum `inf_{|c| > c_⋆} |⟨L_c'[ω_c] ν₁^c, ν₁^c⟩| > 0`. -/
theorem sInf_abs_inner_linLPrime_nub1_pos {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) :
    0 < sInf ((fun c ↦
        |inner ℝ (linLPrime 0 2 (by norm_num) κ m c (criticalFreq κ m c) (nub1 κ m c))
          (nub1 κ m c)|) '' {c : ℝ | speedOfSound κ (1 / m) < |c|}) := by
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_pos_le_abs_inner_linLPrime_nub1 hκ hm hhet
  let c₀ : ℝ := speedOfSound κ (1 / m) + 1
  have hc₀ : c₀ ∈ {c : ℝ | speedOfSound κ (1 / m) < |c|} := by
    change speedOfSound κ (1 / m) < |c₀|; linarith [le_abs_self c₀]
  refine hδ_pos.trans_le (le_csInf ⟨_, ⟨c₀, hc₀, rfl⟩⟩ ?_)
  rintro _ ⟨c, hc, rfl⟩
  exact hδ c hc

/-- Equality `⟨L_c'[ω] ν₂^c, ν₂^c⟩ = ⟨L_c'[ω] ν₁^c, ν₁^c⟩` via phase-shift invariance. -/
theorem inner_linLPrime_nub2_self_eq_nub1 (κ m c ω : ℝ) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub2 κ m c)) (nub2 κ m c) =
      inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c)) (nub1 κ m c) := by
  rw [← pairShift_neg_pi_div_two_nub1, ← pairShift_neg_pi_div_two_nub1,
    linLPrime_pairShift, inner_pairShift_pairShift]

/-- Cross-orthogonality `⟨L_c'[ω] ν₁^c, ν₂^c⟩ = 0` on the two-dimensional oscillatory kernel. -/
theorem inner_linLPrime_nub1_nub2_eq_zero (κ m c ω : ℝ) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c)) (nub2 κ m c) = 0 := by
  have heq : linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c) =
      linLPrime 0 3 (by norm_num) κ m c ω (nub1 κ m c) :=
    ext_coeffPair fun n ↦ by
      rw [coeffPair_linLPrime, coeffPair_linLPrime,
        ← pairInclusion_nub1 (by norm_num : (2 : ℝ) ≤ 3), coeffPair_pairInclusion]
  have hd : nub2 (s := 0) κ m c = -pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 3) (nub1 κ m c) := by
    rw [pairDeriv_nub1, neg_neg]
  rw [heq, hd, inner_neg_right, inner_linLPrime_pairDeriv_eq_zero 3 le_rfl κ m c ω, neg_zero]

/-- Quadratic-form identity `⟨L_c'[ω] ν, ν⟩ = ‖ν‖_{L²}² ⟨L_c'[ω] ν₁^c, ν₁^c⟩` for every
`ν ∈ span {ν₁^c, ν₂^c}`. -/
theorem inner_linLPrime_mem_span_nub1_nub2 {κ m c ω : ℝ} {ν : SobolevPair 2}
    (hν : ν ∈ Submodule.span ℝ ({nub1 κ m c, nub2 κ m c} : Set (SobolevPair 2))) :
    inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω ν) (pairInclusion (by norm_num) ν) =
      ‖pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ν‖ ^ 2 *
        inner ℝ (linLPrime 0 2 (by norm_num) κ m c ω (nub1 κ m c)) (nub1 κ m c) := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hν
  by_cases hNu : Nu_c κ c (criticalFreq κ m c) = 0
  · have hn1 : nub1 (s := 2) κ m c = 0 := by
      rw [nub1_def, hNu, Complex.ofReal_zero, div_zero, div_zero]
      apply ext_coeffPair; intro n
      rcases eq_or_ne n 1 with rfl | h1
      · ext i; fin_cases i <;> simp
      · rcases eq_or_ne n (-1) with rfl | h2
        · ext i; fin_cases i <;> simp
        · simp [coeffPair_pairRealMode_of_ne h1 h2]
    have hn2 : nub2 (s := 2) κ m c = 0 := by
      rw [← pairShift_neg_pi_div_two_nub1, hn1, map_zero]
    rw [hn1, hn2]; simp
  · obtain ⟨_, h11, h22, _, _, h12⟩ := nub0_orthonormal_nub1_nub2 (m := m) hNu
    set L' := linLPrime 0 2 (by norm_num) κ m c ω
    have hinc : pairInclusion (by norm_num : (0 : ℝ) ≤ 2)
        (a • nub1 (s := 2) κ m c + b • nub2 κ m c) =
        a • nub1 (s := 0) κ m c + b • nub2 κ m c := by simp [map_add, map_smul]
    have h21_zero : inner ℝ (L' (nub2 κ m c)) (nub1 κ m c) = 0 := by
      have hsym := inner_linLPrime_eq 2 le_rfl κ m c ω (nub2 κ m c) (nub1 κ m c)
      rw [pairInclusion_nub2, pairInclusion_nub1] at hsym
      rw [hsym, real_inner_comm, inner_linLPrime_nub1_nub2_eq_zero]
    have hnorm : ‖a • nub1 (s := 0) κ m c + b • nub2 κ m c‖ ^ 2 = a ^ 2 + b ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        conj_trivial, h11, h22, h12]
      rw [real_inner_comm (nub1 (s := 0) κ m c), h12]; ring
    rw [hinc, hnorm]
    simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, conj_trivial]
    rw [inner_linLPrime_nub1_nub2_eq_zero, h21_zero, inner_linLPrime_nub2_self_eq_nub1]
    ring

end Transversality

end Papers.arxiv_2412_17733

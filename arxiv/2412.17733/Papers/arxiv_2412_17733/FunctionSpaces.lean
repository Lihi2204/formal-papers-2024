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

public import Papers.arxiv_2412_17733.LinearAnalysisProofs
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Coercivity, Bootstrapping, and Lyapunov–Schmidt Spaces for Dimer FPUT Waves

This module establishes the wave-speed- and regularity-uniform coercive estimate, periodic Sobolev
regularity bootstrapping, Lyapunov–Schmidt function spaces, spectral kernel projections, derivative
commutation, and the continuous linear equivalence on the infinite-dimensional complement for
traveling waves in general heterogeneous dimer Fermi–Pasta–Ulam–Tsingou lattices
(`arXiv:2412.17733v1`).

## Main declarations

* `Papers.arxiv_2412_17733.coercive_estimate`, `linL_bootstrapping`: wave-speed- and
  regularity-uniform elliptic coercivity on the orthogonal complement of `{ν₀, ν₁^c, ν₂^c}` and
  periodic Sobolev regularity bootstrapping.
* `Papers.arxiv_2412_17733.XScale`, `YSpace`, `XSpace`, `ZcSpace`: translation-reduced periodic
  Sobolev spaces and the two-dimensional oscillatory kernel subspace.
* `Papers.arxiv_2412_17733.projPiCLM`, `projPi`, `projPiCLM_pairDeriv`, `projPi_pairDeriv`:
  bounded spectral projection onto `ZcSpace`, self-adjointness, idempotence, and commutation with
  spatial differentiation.
* `Papers.arxiv_2412_17733.XcScale`, `XcInfty`, `YcInfty`, `linLRestr`, `linLEquiv`,
  `exists_opNorm_linLEquiv_symm_le`: infinite-dimensional Lyapunov–Schmidt complement spaces and
  topological linear isomorphism `XcInfty κ m c ≃L[ℝ] YcInfty κ m c` with uniform inverse bound.

## Source correspondence

* `arXiv:2412.17733v1`, `cor: coercive` and Appendix B.3 (`app: coercive`): `coercive_estimate`,
  `linL_bootstrapping`.
* `arXiv:2412.17733v1`, Section 3.2 (`sec: function spaces`, `lem: Pi partial commute`) and
  Section 3.3 (`sec: LS ID`): `XScale`, `YSpace`, `XSpace`, `ZcSpace`, `projPiCLM`, `projPi`,
  `projPi_pairDeriv`, `XcScale`, `XcInfty`, `YcInfty`, `linLRestr`, `linLEquiv`.
-/

public section

noncomputable section

open Complex Filter Real Sobolev Topology TauCeti
open scoped InnerProductSpace Matrix Sobolev.CircleRealSobolev

namespace Papers.arxiv_2412_17733

/-! ### Uniform coercivity and elliptic regularity bootstrapping -/

section CoercivityAndBootstrapping

private theorem toEuclideanLin_zero (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    A.toEuclideanLin v 0 = A 0 0 * v 0 + A 0 1 * v 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private theorem toEuclideanLin_one (A : Matrix (Fin 2) (Fin 2) ℂ)
    (v : EuclideanSpace ℂ (Fin 2)) :
    A.toEuclideanLin v 1 = A 1 0 * v 0 + A 1 1 * v 1 := by
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

private def cramerVec (A : Matrix (Fin 2) (Fin 2) ℂ)
    (f : EuclideanSpace ℂ (Fin 2)) : EuclideanSpace ℂ (Fin 2) :=
  WithLp.toLp 2 ![(A 1 1 * f 0 - A 0 1 * f 1) / A.det, (-A 1 0 * f 0 + A 0 0 * f 1) / A.det]

private theorem toEuclideanLin_cramerVec {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    (f : EuclideanSpace ℂ (Fin 2)) :
    A.toEuclideanLin (cramerVec A f) = f := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = A.det := (Matrix.det_fin_two A).symm
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toEuclideanLin_zero, cramerVec, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change A 0 0 * ((A 1 1 * f 0 - A 0 1 * f 1) / A.det) +
      A 0 1 * ((-A 1 0 * f 0 + A 0 0 * f 1) / A.det) = f 0
    field_simp [hA]; linear_combination f 0 * hdet
  · simp only [Fin.mk_one, Fin.isValue, toEuclideanLin_one, cramerVec, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    change A 1 0 * ((A 1 1 * f 0 - A 0 1 * f 1) / A.det) +
      A 1 1 * ((-A 1 0 * f 0 + A 0 0 * f 1) / A.det) = f 1
    field_simp [hA]; linear_combination f 1 * hdet

private theorem eq_cramerVec_of_toEuclideanLin {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.det ≠ 0)
    {u f : EuclideanSpace ℂ (Fin 2)} (hu : A.toEuclideanLin u = f) :
    u = cramerVec A f := by
  have h0 : A 0 0 * u 0 + A 0 1 * u 1 = f 0 := by
    simpa [toEuclideanLin_zero] using congrArg (fun v ↦ v 0) hu
  have h1 : A 1 0 * u 0 + A 1 1 * u 1 = f 1 := by
    simpa [toEuclideanLin_one] using congrArg (fun v ↦ v 1) hu
  have hdet : A.det = A 0 0 * A 1 1 - A 0 1 * A 1 0 := Matrix.det_fin_two A
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, cramerVec, Matrix.cons_val_zero]
    change u 0 = (A 1 1 * f 0 - A 0 1 * f 1) / A.det
    rw [eq_div_iff hA, hdet]; linear_combination A 1 1 * h0 - A 0 1 * h1
  · simp only [Fin.mk_one, Fin.isValue, cramerVec, Matrix.cons_val_one]
    change u 1 = (-A 1 0 * f 0 + A 0 0 * f 1) / A.det
    rw [eq_div_iff hA, hdet]; linear_combination A 0 0 * h1 - A 1 0 * h0

private theorem cramerVec_map_star (A : Matrix (Fin 2) (Fin 2) ℂ)
    (f : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    cramerVec (A.map star) (WithLp.toLp 2 ![star (f 0), star (f 1)]) i =
      star (cramerVec A f i) := by
  have hdet : (A.map (starRingEnd ℂ)).det = starRingEnd ℂ A.det := by
    rw [Matrix.det_fin_two, Matrix.det_fin_two]; simp
  fin_cases i <;>
    simp [cramerVec, hdet, star_div₀]

private theorem norm_coord_le (v : EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : ‖v i‖ ≤ ‖v‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] <;>
    nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖]

private theorem norm_euclidean_le_of_coords {v : EuclideanSpace ℂ (Fin 2)} {B : ℝ} (hB : 0 ≤ B)
    (h0 : ‖v 0‖ ≤ B) (h1 : ‖v 1‖ ≤ B) : ‖v‖ ≤ 2 * B := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) h0 2, pow_le_pow_left₀ (norm_nonneg _) h1 2,
    sq_nonneg B]

private theorem inner_nub0_eq_zero_iff (φ : SobolevPair 0) :
    inner ℝ φ nub0 = 0 ↔ coeffPair φ 0 1 = -coeffPair φ 0 0 := by
  rw [nub0_def, inner_pairConstMode_right]
  have hsqrt : (1 / √2 : ℝ) ≠ 0 := one_div_ne_zero (Real.sqrt_pos.2 zero_lt_two).ne'
  have him0 := im_coeffPair_zero φ 0
  have him1 := im_coeffPair_zero φ 1
  constructor
  · intro h
    have hsum : ((coeffPair φ 0 0).re + (coeffPair φ 0 1).re) * (1 / √2) = 0 := by linarith
    have hre := (mul_eq_zero.1 hsum).resolve_right hsqrt
    exact Complex.ext (by simp only [Complex.neg_re]; linarith)
      (by simp only [Complex.neg_im, him0, him1, neg_zero])
  · intro h
    have hre : (coeffPair φ 0 1).re = -(coeffPair φ 0 0).re := by
      simpa using congrArg Complex.re h
    rw [hre]; ring

private theorem symbolL_on_muVec_orth {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {u : EuclideanSpace ℂ (Fin 2)}
    (hu : u 0 * star (muVec κ c (criticalFreq κ m c) 0) +
      u 1 * star (muVec κ c (criticalFreq κ m c) 1) = 0) :
    (symbolL κ m c (criticalFreq κ m c)).toEuclideanLin u =
      ((‖muVec κ c (criticalFreq κ m c)‖ ^ 2 /
        (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2) : ℝ) : ℂ) • u := by
  set ω := criticalFreq κ m c
  set μ := muVec κ c ω
  set v₂ : ℝ := 1 + κ - c ^ 2 * ω ^ 2
  have hv₂_ne : (v₂ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc).ne
  have hμ1 : μ 1 = (v₂ : ℂ) := muVec_one κ c ω
  have horth : (v₂ : ℂ) * u 1 = -star (μ 0) * u 0 := by
    have h' := hu
    rw [hμ1, Complex.star_def, Complex.conj_ofReal] at h'
    change u 0 * star (μ 0) + u 1 * ↑v₂ = 0 at h'
    linear_combination h'
  have hμ0_prod : μ 0 * star (μ 0) + (v₂ : ℂ) ^ 2 = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hμ1, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Complex.ofReal_add, Complex.ofReal_pow, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
    push_cast; ring
  have hdet0 : (symbolL κ m c ω).det = 0 := by
    rw [det_symbolL_eq hκ hm c ω, show ω = criticalFreq κ m c from rfl,
      c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]; simp
  have hA01 : symbolL κ m c ω 0 1 = -μ 0 := by rw [symbolL_zero_one, muVec_zero]
  have hA10 : symbolL κ m c ω 1 0 = -star (μ 0) := by
    rw [symbolL_one_zero, muVec_zero]; simp [← Complex.exp_conj, Complex.conj_ofReal, add_comm]
  have hA00 : symbolL κ m c ω 0 0 = (v₂ : ℂ) := by
    rw [symbolL_zero_zero]; simp only [v₂]; push_cast; ring
  have hA11_rel : (v₂ : ℂ) * symbolL κ m c ω 1 1 = μ 0 * star (μ 0) := by
    rw [Matrix.det_fin_two, hA00, hA01, hA10] at hdet0; linear_combination hdet0
  ext i; fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, toEuclideanLin_zero, PiLp.smul_apply, smul_eq_mul,
      hA00, hA01, Complex.ofReal_div]
    apply mul_left_cancel₀ hv₂_ne
    calc (v₂ : ℂ) * (↑v₂ * u 0 + -μ 0 * u 1)
        = (v₂ : ℂ) ^ 2 * u 0 - μ 0 * ((v₂ : ℂ) * u 1) := by ring
      _ = (μ 0 * star (μ 0) + (v₂ : ℂ) ^ 2) * u 0 := by rw [horth]; ring
      _ = (v₂ : ℂ) * (↑(‖μ‖ ^ 2) / ↑v₂ * u 0) := by rw [hμ0_prod]; field_simp [hv₂_ne]
  · simp only [Fin.mk_one, Fin.isValue, toEuclideanLin_one, PiLp.smul_apply, smul_eq_mul,
      hA10, Complex.ofReal_div]
    apply mul_left_cancel₀ hv₂_ne
    calc (v₂ : ℂ) * (-star (μ 0) * u 0 + symbolL κ m c ω 1 1 * u 1)
        = (v₂ : ℂ) * (-star (μ 0) * u 0) + ((v₂ : ℂ) * symbolL κ m c ω 1 1) * u 1 := by ring
      _ = (μ 0 * star (μ 0) + (v₂ : ℂ) ^ 2) * u 1 := by rw [← horth, hA11_rel]; ring
      _ = (v₂ : ℂ) * (↑(‖μ‖ ^ 2) / ↑v₂ * u 1) := by rw [hμ0_prod]; field_simp [hv₂_ne]

private theorem norm_exp_I_mul_ofReal (x : ℝ) : ‖Complex.exp (I * (x : ℂ))‖ = 1 := by
  rw [mul_comm I (x : ℂ), Complex.norm_exp_ofReal_mul_I]

private theorem norm_exp_neg_I_mul_ofReal (x : ℝ) : ‖Complex.exp (-I * (x : ℂ))‖ = 1 := by
  rw [show (-I * (x : ℂ)) = ((-x : ℝ) : ℂ) * I by simp only [Complex.ofReal_neg]; ring,
    Complex.norm_exp_ofReal_mul_I]

private theorem two_le_abs_cast {n : ℤ} (hn0 : n ≠ 0) (hn1 : n ≠ 1) (hnm1 : n ≠ -1) :
    (2 : ℝ) ≤ |(n : ℝ)| := by
  exact_mod_cast (by
    rcases le_or_gt 0 n with h | h
    · rw [abs_of_nonneg h]; omega
    · rw [abs_of_neg h]; omega : (2 : ℤ) ≤ |n|)

private theorem cramerVec_symbolL_high_bound {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) {n : ℤ}
    (hn : 2 ≤ |(n : ℝ)|) (f : EuclideanSpace ℂ (Fin 2)) :
    (symbolL κ m c (criticalFreq κ m c * n)).det ≠ 0 ∧
      ‖cramerVec (symbolL κ m c (criticalFreq κ m c * n)) f‖ ≤
        (16 * max 1 m / (m * eigvalPlus κ (1 / m) (π / 2))) / (n : ℝ) ^ 2 * ‖f‖ := by
  set w := 1 / m
  set ω := criticalFreq κ m c
  set K := ω * n
  set A := symbolL κ m c K
  set lam0 := eigvalPlus κ w (π / 2)
  have hw : 0 < w := one_div_pos.2 hm
  have hlam0_ge := eigvalPlus_pi_div_two_ge_one_add hκ hw
  have hlam0_pos : 0 < lam0 := by linarith [hlam0_ge.1]
  have hn2 : 4 ≤ (n : ℝ) ^ 2 := by
    have hsq := pow_le_pow_left₀ zero_le_two hn 2
    rw [sq_abs] at hsq
    linarith
  have hcK_ge : lam0 * (n : ℝ) ^ 2 ≤ c ^ 2 * K ^ 2 := by
    have hcK_eq : c ^ 2 * K ^ 2 = eigvalPlus κ w ω * (n : ℝ) ^ 2 := by
      calc c ^ 2 * K ^ 2 = (c ^ 2 * ω ^ 2) * (n : ℝ) ^ 2 := by dsimp [K]; ring
        _ = eigvalPlus κ w ω * (n : ℝ) ^ 2 := by rw [c_sq_mul_criticalFreq_sq_eq hκ hm hhet hc]
    rw [hcK_eq]; exact mul_le_mul_of_nonneg_right (eigvalPlus_pi_div_two_le hκ hw ω) (sq_nonneg _)
  have hcK_pos : 0 < c ^ 2 * K ^ 2 := lt_of_lt_of_le (by positivity) hcK_ge
  have hsum_le : (1 + κ) * (1 + w) ≤ c ^ 2 * K ^ 2 / 2 := by
    have h2lam0 : (1 + κ) * (1 + w) ≤ 2 * lam0 := by
      have hρ := rhoTilde_pos hκ hw hhet (π / 2)
      change (1 + κ) * (1 + w) ≤ 2 * eigvalPlus κ w (π / 2); rw [eigvalPlus_def]; linarith
    calc (1 + κ) * (1 + w) ≤ 2 * lam0 := h2lam0
      _ = lam0 * 4 / 2 := by ring
      _ ≤ lam0 * (n : ℝ) ^ 2 / 2 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hn2 hlam0_pos.le) zero_le_two
      _ ≤ c ^ 2 * K ^ 2 / 2 := div_le_div_of_nonneg_right hcK_ge zero_le_two
  have hep_le : eigvalPlus κ w K ≤ c ^ 2 * K ^ 2 / 2 := (eigvalPlus_le hκ hw K).trans hsum_le
  have hem_le : eigvalMinus κ w K ≤ c ^ 2 * K ^ 2 / 2 := by
    refine (?_ : eigvalMinus κ w K ≤ eigvalPlus κ w K).trans hep_le
    rw [eigvalMinus_def, eigvalPlus_def]
    linarith [(rhoTilde_pos hκ hw hhet K).le]
  have hdet_norm : m / 4 * (c ^ 2 * K ^ 2) ^ 2 ≤ ‖A.det‖ := by
    rw [show A = symbolL κ m c K from rfl, det_symbolL_eq hκ hm c K]
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_pos hm, abs_of_pos (by linarith : 0 < c ^ 2 * K ^ 2 - eigvalPlus κ w K),
      abs_of_pos (by linarith : 0 < c ^ 2 * K ^ 2 - eigvalMinus κ w K)]
    have hprod := mul_le_mul (by linarith : c ^ 2 * K ^ 2 / 2 ≤ c ^ 2 * K ^ 2 - eigvalPlus κ w K)
      (by linarith : c ^ 2 * K ^ 2 / 2 ≤ c ^ 2 * K ^ 2 - eigvalMinus κ w K)
      (by positivity) (by linarith)
    calc m / 4 * (c ^ 2 * K ^ 2) ^ 2
        = m * ((c ^ 2 * K ^ 2 / 2) * (c ^ 2 * K ^ 2 / 2)) := by ring
      _ ≤ m * ((c ^ 2 * K ^ 2 - eigvalPlus κ w K) * (c ^ 2 * K ^ 2 - eigvalMinus κ w K)) :=
          mul_le_mul_of_nonneg_left hprod hm.le
      _ = m * (c ^ 2 * K ^ 2 - eigvalPlus κ w K) * (c ^ 2 * K ^ 2 - eigvalMinus κ w K) := by
          ring
  have hdet_pos : 0 < ‖A.det‖ := lt_of_lt_of_le (by positivity) hdet_norm
  refine ⟨norm_ne_zero_iff.1 hdet_pos.ne', ?_⟩
  set M_A := max (1 : ℝ) m
  have hM1 : 1 ≤ M_A := le_max_left 1 m
  have hMm : m ≤ M_A := le_max_right 1 m
  have hM1_mul : c ^ 2 * K ^ 2 ≤ M_A * (c ^ 2 * K ^ 2) := le_mul_of_one_le_left hcK_pos.le hM1
  have hMm_mul : m * (c ^ 2 * K ^ 2) ≤ M_A * (c ^ 2 * K ^ 2) :=
    mul_le_mul_of_nonneg_right hMm hcK_pos.le
  have h1k_le : 1 + κ ≤ c ^ 2 * K ^ 2 := by
    calc 1 + κ ≤ lam0 := hlam0_ge.1
      _ ≤ lam0 * (n : ℝ) ^ 2 := le_mul_of_one_le_right hlam0_pos.le (by linarith)
      _ ≤ c ^ 2 * K ^ 2 := hcK_ge
  have h1km_le : 1 + κ ≤ m * (c ^ 2 * K ^ 2) := by
    have hmw : (1 + κ) * w * m = 1 + κ := by dsimp [w]; field_simp [hm.ne']
    calc 1 + κ = ((1 + κ) * w) * m := hmw.symm
      _ ≤ lam0 * m := mul_le_mul_of_nonneg_right hlam0_ge.2 hm.le
      _ ≤ (lam0 * (n : ℝ) ^ 2) * m :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hlam0_pos.le (by linarith)) hm.le
      _ ≤ (c ^ 2 * K ^ 2) * m := mul_le_mul_of_nonneg_right hcK_ge hm.le
      _ = m * (c ^ 2 * K ^ 2) := mul_comm _ _
  have hA00 : ‖A 0 0‖ ≤ M_A * (c ^ 2 * K ^ 2) := by
    rw [show A = symbolL κ m c K from rfl, symbolL_zero_zero,
      show -((c ^ 2 * K ^ 2 : ℝ) : ℂ) + (1 + κ : ℝ) =
        ((-(c ^ 2 * K ^ 2) + (1 + κ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hA11 : ‖A 1 1‖ ≤ M_A * (c ^ 2 * K ^ 2) := by
    rw [show A = symbolL κ m c K from rfl, symbolL_one_one,
      show -((c ^ 2 * K ^ 2 : ℝ) : ℂ) * m + (1 + κ : ℝ) =
        ((-(c ^ 2 * K ^ 2) * m + (1 + κ) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hA01 : ‖A 0 1‖ ≤ M_A * (c ^ 2 * K ^ 2) := by
    rw [show A = symbolL κ m c K from rfl, symbolL_zero_one, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, norm_exp_I_mul_ofReal,
      norm_exp_neg_I_mul_ofReal, mul_one]
    linarith
  have hA10 : ‖A 1 0‖ ≤ M_A * (c ^ 2 * K ^ 2) := by
    rw [show A = symbolL κ m c K from rfl, symbolL_one_zero, norm_neg]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκ, norm_exp_I_mul_ofReal,
      norm_exp_neg_I_mul_ofReal, mul_one]
    linarith
  let B := (8 * M_A / (m * lam0)) / (n : ℝ) ^ 2 * ‖f‖
  have hM_pos : 0 < M_A := lt_of_lt_of_le zero_lt_one hM1
  have hcoord {x y : ℂ} (hx : ‖x‖ ≤ M_A * (c ^ 2 * K ^ 2)) (hy : ‖y‖ ≤ M_A * (c ^ 2 * K ^ 2)) :
      ‖(x * f 0 + y * f 1) / A.det‖ ≤ B := by
    rw [norm_div]
    have hnum : ‖x * f 0 + y * f 1‖ ≤ M_A * (c ^ 2 * K ^ 2) * (2 * ‖f‖) := by
      have htri : ‖x * f 0 + y * f 1‖ ≤ ‖x‖ * ‖f 0‖ + ‖y‖ * ‖f 1‖ := by
        simpa [norm_mul] using norm_add_le (x * f 0) (y * f 1)
      have hxf := mul_le_mul hx (norm_coord_le f 0) (norm_nonneg _) (by positivity)
      have hyf := mul_le_mul hy (norm_coord_le f 1) (norm_nonneg _) (by positivity)
      linarith
    calc ‖x * f 0 + y * f 1‖ / ‖A.det‖
        ≤ (M_A * (c ^ 2 * K ^ 2) * (2 * ‖f‖)) / (m / 4 * (c ^ 2 * K ^ 2) ^ 2) :=
          (div_le_div_of_nonneg_right hnum hdet_pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by positivity) hdet_norm)
      _ = (8 * M_A / m) * ‖f‖ / (c ^ 2 * K ^ 2) := by field_simp [hm.ne', hcK_pos.ne']; ring
      _ ≤ (8 * M_A / m) * ‖f‖ / (lam0 * (n : ℝ) ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hcK_ge
      _ = B := by dsimp [B]; field_simp [hm.ne', hlam0_pos.ne', (by linarith : (n : ℝ) ^ 2 ≠ 0)]
  refine (norm_euclidean_le_of_coords (B := B) (by positivity) ?_ ?_).trans_eq
    (by dsimp [B, M_A, lam0, w]; ring)
  · simp only [cramerVec, PiLp.toLp_apply, Matrix.cons_val_zero, sub_eq_add_neg, ← neg_mul]
    exact hcoord hA11 (by rwa [norm_neg])
  · simp only [cramerVec, PiLp.toLp_apply, Matrix.cons_val_one]
    exact hcoord (by rwa [norm_neg]) hA00

private theorem coercive_coeff_bound {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ C > 0, ∀ {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (h : r + 2 ≤ s), s = r + 2 → ∀ (c : ℝ),
      speedOfSound κ (1 / m) < |c| →
      ∀ (ψ : SobolevPair s) (η : SobolevPair r),
        linL r s h κ m c (criticalFreq κ m c) ψ = η →
        inner ℝ (pairInclusion hs ψ) nub0 = 0 →
        inner ℝ (pairInclusion hs ψ) (nub1 κ m c) = 0 →
        inner ℝ (pairInclusion hs ψ) (nub2 κ m c) = 0 →
        inner ℝ (pairInclusion hr η) nub0 = 0 →
        ∀ n : ℤ, CircleSobolev.weight s n * ‖coeffPair ψ n‖ ≤
          C * (CircleSobolev.weight r n * ‖coeffPair η n‖) := by
  obtain ⟨δ_v, hδ_v_pos, hδ_v⟩ := exists_pos_le_abs_one_add_sub_c_sq_mul_criticalFreq_sq hκ hm hhet
  have hlam0_pos : 0 < eigvalPlus κ (1 / m) (π / 2) := eigvalPlus_pos hκ (one_div_pos.2 hm) (π / 2)
  let C₀ : ℝ := 1 / (2 * (1 + κ))
  let C₁ : ℝ := 4 / δ_v
  let C₂ : ℝ := 64 * max 1 m / (m * eigvalPlus κ (1 / m) (π / 2))
  let C : ℝ := max C₀ (max C₁ C₂)
  refine ⟨C, lt_max_of_lt_left (by positivity),
    fun {r s} hr hs h hs_eq c hc ψ η hL hψ0 hψ1 hψ2 hη0 n ↦ ?_⟩
  have hn_eq : (symbolL κ m c (criticalFreq κ m c * n)).toEuclideanLin (coeffPair ψ n) =
      coeffPair η n := by
    have h' := congrArg (fun u ↦ coeffPair u n) hL; rwa [coeffPair_linL] at h'
  rw [show CircleSobolev.weight s n = CircleSobolev.weight (r + 2) n by rw [hs_eq]]
  rw [CircleSobolev.weight_add r 2 n, CircleSobolev.weight_def 2 n, Real.rpow_two]
  rcases eq_or_ne n 0 with rfl | hn0
  · have hψ_z : coeffPair ψ 0 1 = -coeffPair ψ 0 0 := by
      have h' := (inner_nub0_eq_zero_iff _).1 hψ0; rwa [coeffPair_pairInclusion] at h'
    have hη_z : coeffPair η 0 1 = -coeffPair η 0 0 := by
      have h' := (inner_nub0_eq_zero_iff _).1 hη0; rwa [coeffPair_pairInclusion] at h'
    have hrow0 := congrArg (fun u ↦ u 0) hn_eq
    simp only [Int.cast_zero, mul_zero, toEuclideanLin_zero, symbolL_zero_zero, symbolL_zero_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Complex.ofReal_zero, neg_zero,
      zero_add, Complex.exp_zero, hψ_z] at hrow0
    have h2k_c : ((2 * (1 + κ) : ℝ) : ℂ) * coeffPair ψ 0 0 = coeffPair η 0 0 := by
      push_cast at hrow0 ⊢; linear_combination hrow0
    have hsmul : (2 * (1 + κ) : ℝ) • coeffPair ψ 0 = coeffPair η 0 := by
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.smul_apply, Complex.real_smul, h2k_c]
      · simp only [Fin.mk_one, Fin.isValue, PiLp.smul_apply, Complex.real_smul, hψ_z, hη_z]
        linear_combination -h2k_c
    have hnorm0 : ‖coeffPair ψ 0‖ = C₀ * ‖coeffPair η 0‖ := by
      have h' := congrArg norm hsmul
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)] at h'
      dsimp [C₀]; field_simp; linarith
    simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one, hnorm0]
    calc CircleSobolev.weight r 0 * (C₀ * ‖coeffPair η 0‖)
        = C₀ * (CircleSobolev.weight r 0 * ‖coeffPair η 0‖) := by ring
      _ ≤ C * (CircleSobolev.weight r 0 * ‖coeffPair η 0‖) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ (max C₁ C₂))
            (mul_nonneg (CircleSobolev.weight_nonneg r 0) (norm_nonneg _))
  · have h1_bound : ‖coeffPair ψ 1‖ ≤ (1 / δ_v) * ‖coeffPair η 1‖ := by
      have horth := (inner_nub1_nub2_iff _ (Nu_c_pos hκ hm hhet hc).ne').1 ⟨hψ1, hψ2⟩
      rw [coeffPair_pairInclusion] at horth
      have h1_eq : (symbolL κ m c (criticalFreq κ m c)).toEuclideanLin (coeffPair ψ 1) =
          coeffPair η 1 := by
        simpa [coeffPair_linL] using congrArg (fun u ↦ coeffPair u 1) hL
      rw [symbolL_on_muVec_orth hκ hm hhet hc horth] at h1_eq
      set v₂ := 1 + κ - c ^ 2 * criticalFreq κ m c ^ 2
      set μ := muVec κ c (criticalFreq κ m c)
      have hv₂_abs : δ_v ≤ |v₂| := hδ_v c hc
      have hμ_ge : v₂ ^ 2 ≤ ‖μ‖ ^ 2 := by
        rw [norm_sq_muVec]
        have hcos : 0 ≤ 4 * κ * Real.cos (criticalFreq κ m c) ^ 2 := by positivity
        linarith [sq_nonneg (1 - κ), hcos]
      have hμ_pos : 0 < ‖μ‖ ^ 2 := lt_of_lt_of_le (sq_pos_iff.2
        (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc).ne) hμ_ge
      have hnorm1 := congrArg norm h1_eq
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hμ_pos] at hnorm1
      have hdiv_ge : δ_v ≤ ‖μ‖ ^ 2 / |v₂| := by
        rw [le_div_iff₀ (hδ_v_pos.trans_le hv₂_abs)]
        calc δ_v * |v₂| ≤ |v₂| * |v₂| := mul_le_mul_of_nonneg_right hv₂_abs (abs_nonneg _)
          _ = v₂ ^ 2 := by rw [← sq, sq_abs]
          _ ≤ ‖μ‖ ^ 2 := hμ_ge
      rw [one_div_mul_eq_div, le_div_iff₀' hδ_v_pos]
      calc δ_v * ‖coeffPair ψ 1‖
          ≤ (‖μ‖ ^ 2 / |v₂|) * ‖coeffPair ψ 1‖ :=
            mul_le_mul_of_nonneg_right hdiv_ge (norm_nonneg _)
        _ = ‖coeffPair η 1‖ := hnorm1
    have hnorm_neg {t : ℝ} (φ : SobolevPair t) : ‖coeffPair φ (-1)‖ = ‖coeffPair φ 1‖ :=
      (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, coeffPair_neg_coord])
    by_cases hn1 : n = 1 ∨ n = -1
    · have hC₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
      have hw_nn := CircleSobolev.weight_nonneg r n
      have hψ_n : ‖coeffPair ψ n‖ = ‖coeffPair ψ 1‖ := by
        rcases hn1 with rfl | rfl <;> first | rfl | exact hnorm_neg ψ
      have hη_n : ‖coeffPair η n‖ = ‖coeffPair η 1‖ := by
        rcases hn1 with rfl | rfl <;> first | rfl | exact hnorm_neg η
      have habs1 : (1 + |(n : ℝ)|) ^ 2 = 4 := by rcases hn1 with rfl | rfl <;> norm_num
      rw [habs1, hψ_n]
      calc CircleSobolev.weight r n * 4 * ‖coeffPair ψ 1‖
          ≤ CircleSobolev.weight r n * 4 * ((1 / δ_v) * ‖coeffPair η 1‖) :=
            mul_le_mul_of_nonneg_left h1_bound (by positivity)
        _ = C₁ * (CircleSobolev.weight r n * ‖coeffPair η n‖) := by rw [hη_n]; dsimp [C₁]; ring
        _ ≤ C * (CircleSobolev.weight r n * ‖coeffPair η n‖) :=
            mul_le_mul_of_nonneg_right hC₁ (mul_nonneg hw_nn (norm_nonneg _))
    · have hn_ge2 := two_le_abs_cast hn0 (fun h ↦ hn1 (.inl h)) (fun h ↦ hn1 (.inr h))
      obtain ⟨hdet, hcr_le⟩ := cramerVec_symbolL_high_bound hκ hm hhet hc hn_ge2 (coeffPair η n)
      rw [eq_cramerVec_of_toEuclideanLin hdet hn_eq]
      have hw2_le : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
        calc (1 + |(n : ℝ)|) ^ 2 ≤ (2 * |(n : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * (n : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := by
        have : (4 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
        linarith
      have hC₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
      have hw_nn := CircleSobolev.weight_nonneg r n
      calc CircleSobolev.weight r n * (1 + |(n : ℝ)|) ^ 2 *
            ‖cramerVec (symbolL κ m c (criticalFreq κ m c * n)) (coeffPair η n)‖
          ≤ CircleSobolev.weight r n * (4 * (n : ℝ) ^ 2) *
              ((16 * max 1 m / (m * eigvalPlus κ (1 / m) (π / 2))) /
                (n : ℝ) ^ 2 * ‖coeffPair η n‖) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw2_le hw_nn) hcr_le (norm_nonneg _)
              (by positivity)
        _ = C₂ * (CircleSobolev.weight r n * ‖coeffPair η n‖) := by
            dsimp [C₂]; field_simp [hn2_ne]; ring
        _ ≤ C * (CircleSobolev.weight r n * ‖coeffPair η n‖) :=
            mul_le_mul_of_nonneg_right hC₂ (mul_nonneg hw_nn (norm_nonneg _))

/-- Uniform elliptic coercivity of `L_c[ω_c]` across all supersonic wave speeds `|c| > c_⋆` and
all periodic Sobolev orders `r ≥ 0` on the orthogonal complement of `{ν₀, ν₁^c, ν₂^c}`. -/
theorem coercive_estimate {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ C > 0, ∀ (r : ℝ) (hr : 0 ≤ r) (c : ℝ), speedOfSound κ (1 / m) < |c| →
      ∀ (ψ : SobolevPair (r + 2)) (η : SobolevPair r),
        linL r (r + 2) le_rfl κ m c (criticalFreq κ m c) ψ = η →
        inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) nub0 = 0 →
        inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) (nub1 κ m c) = 0 →
        inner ℝ (pairInclusion (by linarith : (0 : ℝ) ≤ r + 2) ψ) (nub2 κ m c) = 0 →
        inner ℝ (pairInclusion hr η) nub0 = 0 →
        inner ℝ (pairInclusion hr η) (nub1 κ m c) = 0 →
        inner ℝ (pairInclusion hr η) (nub2 κ m c) = 0 →
        ‖ψ‖ ≤ C * ‖η‖ := by
  obtain ⟨C, hC_pos, hC⟩ := coercive_coeff_bound hκ hm hhet
  exact ⟨C, hC_pos, fun r hr c hc ψ η hL hψ0 hψ1 hψ2 hη0 _ _ ↦
    norm_le_of_forall_le (hC hr (by linarith) le_rfl rfl c hc ψ η hL hψ0 hψ1 hψ2 hη0)⟩

private theorem linL_bootstrapping_step {t r : ℝ} (htr : t ≤ r) {κ m c ω : ℝ} (hm : m ≠ 0)
    (hc : c ≠ 0) (hω : ω ≠ 0) (φ : SobolevPair t) (η : SobolevPair r)
    (heq : ∀ n : ℤ, (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair φ n) = coeffPair η n) :
    ∃ ψ : SobolevPair (t + 2), ∀ n : ℤ, coeffPair ψ n = coeffPair φ n := by
  let α : ℝ := c ^ 2 * ω ^ 2
  have hα_pos : 0 < α := mul_pos (sq_pos_iff.2 hc) (sq_pos_iff.2 hω)
  let μ₀ : ℝ := min α (|m| * α)
  have hμ₀_pos : 0 < μ₀ := lt_min hα_pos (mul_pos (abs_pos.2 hm) hα_pos)
  let K₀ : ℝ := max 1 (16 * (1 + |κ|) / μ₀)
  have hK₀_pos : 0 < K₀ := lt_max_of_lt_left zero_lt_one
  have hpt (n : ℤ) : CircleSobolev.weight (t + 2) n * ‖coeffPair φ n‖ ≤
      K₀ * (CircleSobolev.weight t n * ‖coeffPair φ n‖ +
        CircleSobolev.weight t n * ‖coeffPair η n‖) := by
    rw [CircleSobolev.weight_add t 2 n, CircleSobolev.weight_def 2 n, Real.rpow_two]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Int.cast_zero, abs_zero, add_zero, one_pow, mul_one]
      have hK1 : 1 ≤ K₀ := le_max_left _ _
      have hwφ : 0 ≤ CircleSobolev.weight t 0 * ‖coeffPair φ 0‖ :=
        mul_nonneg (CircleSobolev.weight_nonneg t 0) (norm_nonneg _)
      have hwη : 0 ≤ CircleSobolev.weight t 0 * ‖coeffPair η 0‖ :=
        mul_nonneg (CircleSobolev.weight_nonneg t 0) (norm_nonneg _)
      calc CircleSobolev.weight t 0 * ‖coeffPair φ 0‖
          ≤ CircleSobolev.weight t 0 * ‖coeffPair φ 0‖ +
              CircleSobolev.weight t 0 * ‖coeffPair η 0‖ := le_add_of_nonneg_right hwη
        _ ≤ K₀ * (CircleSobolev.weight t 0 * ‖coeffPair φ 0‖ +
              CircleSobolev.weight t 0 * ‖coeffPair η 0‖) :=
            le_mul_of_one_le_left (add_nonneg hwφ hwη) hK1
    · have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
      have hn2_pos : 0 < (n : ℝ) ^ 2 := by nlinarith [sq_abs (n : ℝ)]
      have h0 := congrArg (fun u ↦ u 0) (heq n)
      have h1 := congrArg (fun u ↦ u 1) (heq n)
      simp only [toEuclideanLin_zero, toEuclideanLin_one, symbolL_zero_zero, symbolL_one_one]
        at h0 h1
      have hc0 : -((c ^ 2 * (ω * (n : ℝ)) ^ 2 : ℝ) : ℂ) + ((1 + κ : ℝ) : ℂ) =
          -((α * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((1 + κ : ℝ) : ℂ) := by
        dsimp [α]; push_cast; ring
      have hc1 : -((c ^ 2 * (ω * (n : ℝ)) ^ 2 : ℝ) : ℂ) * (m : ℂ) + ((1 + κ : ℝ) : ℂ) =
          -((m * α * (n : ℝ) ^ 2 : ℝ) : ℂ) + ((1 + κ : ℝ) : ℂ) := by
        dsimp [α]; push_cast; ring
      rw [hc0] at h0
      rw [hc1] at h1
      have hr0 : ((α * (n : ℝ) ^ 2 : ℝ) : ℂ) * (coeffPair φ n).ofLp 0 =
          ((1 + κ : ℝ) : ℂ) * (coeffPair φ n).ofLp 0 +
            symbolL κ m c (ω * n) 0 1 * (coeffPair φ n).ofLp 1 - (coeffPair η n).ofLp 0 := by
        linear_combination -h0
      have hr1 : ((m * α * (n : ℝ) ^ 2 : ℝ) : ℂ) * (coeffPair φ n).ofLp 1 =
          symbolL κ m c (ω * n) 1 0 * (coeffPair φ n).ofLp 0 +
            ((1 + κ : ℝ) : ℂ) * (coeffPair φ n).ofLp 1 - (coeffPair η n).ofLp 1 := by
        linear_combination -h1
      have h01 : ‖symbolL κ m c (ω * n) 0 1‖ ≤ 1 + |κ| := by
        rw [symbolL_zero_one, norm_neg]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_ofReal,
          norm_exp_neg_I_mul_ofReal, mul_one]
      have h10 : ‖symbolL κ m c (ω * n) 1 0‖ ≤ 1 + |κ| := by
        rw [symbolL_one_zero, norm_neg]; refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_ofReal,
          norm_exp_neg_I_mul_ofReal, mul_one]; linarith
      have h1k : ‖((1 + κ : ℝ) : ℂ)‖ ≤ 1 + |κ| := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_add_le 1 κ).trans (by simp)
      have h1k_ge : 1 ≤ 2 * (1 + |κ|) := by linarith [abs_nonneg κ]
      let S := 2 * (1 + |κ|) * (‖coeffPair φ n‖ + ‖coeffPair η n‖)
      have htri_bound {a b x y z : ℂ} (ha : ‖a‖ ≤ 1 + |κ|) (hb : ‖b‖ ≤ 1 + |κ|)
          (hx : ‖x‖ ≤ ‖coeffPair φ n‖) (hy : ‖y‖ ≤ ‖coeffPair φ n‖)
          (hz : ‖z‖ ≤ ‖coeffPair η n‖) : ‖a * x + b * y - z‖ ≤ S := by
        refine ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        rw [norm_mul, norm_mul]; dsimp [S]
        have h1 := mul_le_mul ha hx (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul hb hy (norm_nonneg _) (by positivity)
        have h3 := hz.trans (le_mul_of_one_le_left (norm_nonneg _) h1k_ge)
        linarith
      have hB0 : ‖coeffPair φ n 0‖ ≤ S / (μ₀ * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (mul_pos hμ₀_pos hn2_pos)]
        have hμ_le := mul_le_mul_of_nonneg_right (min_le_left α (|m| * α)) hn2_pos.le
        have hbd : ‖(coeffPair φ n).ofLp 0‖ * (α * (n : ℝ) ^ 2) ≤ S := by
          rw [mul_comm, ← abs_of_pos (mul_pos hα_pos hn2_pos), ← Real.norm_eq_abs,
            ← Complex.norm_real, ← norm_mul, hr0]
          exact htri_bound h1k h01 (norm_coord_le _ 0) (norm_coord_le _ 1) (norm_coord_le _ 0)
        exact (mul_le_mul_of_nonneg_left hμ_le (norm_nonneg _)).trans hbd
      have hB1 : ‖coeffPair φ n 1‖ ≤ S / (μ₀ * (n : ℝ) ^ 2) := by
        rw [le_div_iff₀ (mul_pos hμ₀_pos hn2_pos)]
        have hμ_le := mul_le_mul_of_nonneg_right (min_le_right α (|m| * α)) hn2_pos.le
        have hbd : ‖(coeffPair φ n).ofLp 1‖ * (|m| * α * (n : ℝ) ^ 2) ≤ S := by
          rw [mul_comm, ← abs_of_pos hn2_pos, ← abs_of_pos hα_pos, ← abs_mul, ← abs_mul,
            ← Real.norm_eq_abs, ← Complex.norm_real, ← norm_mul, hr1]
          exact htri_bound h10 h1k (norm_coord_le _ 0) (norm_coord_le _ 1) (norm_coord_le _ 1)
        exact (mul_le_mul_of_nonneg_left hμ_le (norm_nonneg _)).trans hbd
      have hφ_le := norm_euclidean_le_of_coords (div_nonneg (by dsimp [S]; positivity)
        (by positivity)) hB0 hB1
      have hw2_le : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
        calc (1 + |(n : ℝ)|) ^ 2 ≤ (2 * |(n : ℝ)|) ^ 2 :=
              pow_le_pow_left₀ (by positivity) (by linarith) 2
          _ = 4 * (n : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
      have hK2 : 16 * (1 + |κ|) / μ₀ ≤ K₀ := le_max_right _ _
      have hw_nn := CircleSobolev.weight_nonneg t n
      calc CircleSobolev.weight t n * (1 + |(n : ℝ)|) ^ 2 * ‖coeffPair φ n‖
          ≤ CircleSobolev.weight t n * (4 * (n : ℝ) ^ 2) * (2 * (S / (μ₀ * (n : ℝ) ^ 2))) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hw2_le hw_nn) hφ_le (norm_nonneg _)
              (by positivity)
        _ = (16 * (1 + |κ|) / μ₀) * (CircleSobolev.weight t n * ‖coeffPair φ n‖ +
              CircleSobolev.weight t n * ‖coeffPair η n‖) := by
            dsimp [S]; field_simp [hμ₀_pos.ne', hn2_pos.ne']; ring
        _ ≤ K₀ * (CircleSobolev.weight t n * ‖coeffPair φ n‖ +
              CircleSobolev.weight t n * ‖coeffPair η n‖) :=
            mul_le_mul_of_nonneg_right hK2 (by positivity)
  have hsum : Summable fun n : ℤ ↦ (CircleSobolev.weight (t + 2) n * ‖coeffPair φ n‖) ^ 2 := by
    have hsum_rhs : Summable fun n : ℤ ↦
        2 * K₀ ^ 2 * (CircleSobolev.weight (2 * t) n * ‖coeffPair φ n‖ ^ 2 +
          CircleSobolev.weight (2 * t) n * ‖coeffPair (pairInclusion htr η) n‖ ^ 2) :=
      ((hasSum_norm_sq φ).summable.add (hasSum_norm_sq (pairInclusion htr η)).summable).mul_left _
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hsum_rhs
    rw [coeffPair_pairInclusion]
    have hsq := pow_le_pow_left₀
      (mul_nonneg (CircleSobolev.weight_nonneg (t + 2) n) (norm_nonneg _)) (hpt n) 2
    have hw2t : CircleSobolev.weight (2 * t) n = CircleSobolev.weight t n ^ 2 := by
      rw [two_mul, CircleSobolev.weight_add, sq]
    rw [hw2t]
    nlinarith [sq_nonneg (CircleSobolev.weight t n * ‖coeffPair φ n‖ -
      CircleSobolev.weight t n * ‖coeffPair η n‖)]
  exact ⟨ofPairCoeffOfSummable (coeffPair φ) (coeffPair_neg_coord φ) hsum, fun n ↦ by simp⟩

/-- Elliptic regularity bootstrapping for `L_c[ω]`: if `φ ∈ H²_per`, `η ∈ H^r_per` (`r ≥ 0`), and
`L_c[ω] φ = η` in `L²_per` with `m ≠ 0`, `c ≠ 0`, `ω ≠ 0`, then `φ` lifts to `H^{r+2}_per` with
`L_c[ω] ψ = η` in `H^r_per`. -/
theorem linL_bootstrapping {r : ℝ} (hr : 0 ≤ r) {κ m c ω : ℝ} (hm : m ≠ 0) (hc : c ≠ 0)
    (hω : ω ≠ 0) {φ : SobolevPair 2} {η : SobolevPair r}
    (hL : linL 0 2 (by norm_num) κ m c ω φ = pairInclusion hr η) :
    ∃ ψ : SobolevPair (r + 2),
      pairInclusion (by linarith : (2 : ℝ) ≤ r + 2) ψ = φ ∧
        linL r (r + 2) le_rfl κ m c ω ψ = η := by
  have heq0 (n : ℤ) : (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair φ n) = coeffPair η n := by
    have h := congrArg (fun u ↦ coeffPair u n) hL
    rwa [coeffPair_linL, coeffPair_pairInclusion] at h
  have hind : ∀ k : ℕ, ∃ ψ_k : SobolevPair (min r (2 * k) + 2),
      ∀ n : ℤ, coeffPair ψ_k n = coeffPair φ n := by
    intro k
    induction k with
    | zero =>
      have hmin : min r (2 * (0 : ℕ)) + 2 = 2 := by simp [min_eq_right hr]
      refine ⟨pairInclusion (by linarith : min r (2 * (0 : ℕ)) + 2 ≤ 2) φ, fun n ↦ by simp⟩
    | succ k ih =>
      obtain ⟨ψ_k, hψ_k⟩ := ih
      obtain ⟨ψ_next, hψ_next⟩ := linL_bootstrapping_step
        (show min (min r (2 * (k : ℝ)) + 2) r ≤ r from min_le_right _ _) hm hc hω
        (pairInclusion (show min (min r (2 * (k : ℝ)) + 2) r ≤ min r (2 * (k : ℝ)) + 2 from
          min_le_left _ _) ψ_k) η
        (fun n ↦ by rw [coeffPair_pairInclusion, hψ_k]; exact heq0 n)
      have hle_next : min r (2 * ((k + 1 : ℕ) : ℝ)) + 2 ≤
          min (min r (2 * (k : ℝ)) + 2) r + 2 := by
        push_cast
        refine add_le_add (le_min ?_ (min_le_left _ _)) le_rfl
        rcases min_cases r (2 * (k : ℝ)) with ⟨hm_eq, _⟩ | ⟨hm_eq, _⟩
        · rw [hm_eq]; exact (min_le_left _ _).trans (by linarith)
        · rw [hm_eq]; exact (min_le_right _ _).trans (by linarith)
      refine ⟨pairInclusion hle_next ψ_next, fun n ↦ ?_⟩
      rw [coeffPair_pairInclusion, hψ_next, coeffPair_pairInclusion, hψ_k]
  obtain ⟨ψ_top, hψ_top⟩ := hind (Nat.ceil (r / 2))
  have hle_r : r ≤ 2 * (Nat.ceil (r / 2) : ℝ) := by
    have := Nat.le_ceil (r / 2); linarith
  have hmin_eq : r + 2 ≤ min r (2 * (Nat.ceil (r / 2) : ℝ)) + 2 := by
    rw [min_eq_left hle_r]
  let ψ : SobolevPair (r + 2) := pairInclusion hmin_eq ψ_top
  refine ⟨ψ, ext_coeffPair fun n ↦ by simp [ψ, hψ_top], ext_coeffPair fun n ↦ ?_⟩
  rw [coeffPair_linL, show coeffPair ψ n = coeffPair φ n by simp [ψ, hψ_top], heq0]

end CoercivityAndBootstrapping

/-! ### Lyapunov–Schmidt function spaces, spectral projection, and isomorphism -/

section FunctionSpaces

/-- Translation-reduced periodic Sobolev subspace `{φ ∈ H^r_per(ℝ²) | ⟨φ, ν₀⟩_{L²} = 0}`. -/
def XScale (r : ℝ) (hr : 0 ≤ r) : Submodule ℝ (SobolevPair r) where
  carrier := {φ | inner ℝ (pairInclusion hr φ) nub0 = 0}
  add_mem' {a b} ha hb := by
    change inner ℝ (pairInclusion hr (a + b)) nub0 = 0
    change inner ℝ (pairInclusion hr a) nub0 = 0 at ha
    change inner ℝ (pairInclusion hr b) nub0 = 0 at hb
    rw [map_add, inner_add_left, ha, hb, add_zero]
  zero_mem' := by change inner ℝ (pairInclusion hr 0) nub0 = 0; simp
  smul_mem' c {x} hx := by
    change inner ℝ (pairInclusion hr (c • x)) nub0 = 0
    change inner ℝ (pairInclusion hr x) nub0 = 0 at hx
    rw [map_smul, inner_smul_left, conj_trivial, hx, mul_zero]

@[simp]
theorem mem_XScale_iff {r : ℝ} (hr : 0 ≤ r) (φ : SobolevPair r) :
    φ ∈ XScale r hr ↔ inner ℝ (pairInclusion hr φ) nub0 = 0 := by
  rfl

theorem isClosed_XScale (r : ℝ) (hr : 0 ≤ r) : IsClosed (XScale r hr : Set (SobolevPair r)) := by
  have heq : (XScale r hr : Set (SobolevPair r)) =
      ((innerSL ℝ (nub0 (s := 0))).comp (pairInclusion hr)) ⁻¹' {0} := by
    ext φ; simp [real_inner_comm]
  rw [heq]
  exact isClosed_singleton.preimage
    ((innerSL ℝ (nub0 (s := 0))).comp (pairInclusion hr)).continuous

instance instCompleteSpaceXScale (r : ℝ) (hr : 0 ≤ r) : CompleteSpace (XScale r hr) :=
  (isClosed_XScale r hr).completeSpace_coe

/-- Translation-reduced target space `Y = {η ∈ L²_per(ℝ²) | ⟨η, ν₀⟩ = 0}`. -/
def YSpace : Submodule ℝ (SobolevPair 0) :=
  XScale 0 le_rfl

theorem YSpace_def : YSpace = XScale 0 le_rfl := by
  rfl

@[simp]
theorem mem_YSpace_iff (η : SobolevPair 0) : η ∈ YSpace ↔ inner ℝ η nub0 = 0 := by
  rw [YSpace_def, mem_XScale_iff, pairInclusion_refl]

theorem isClosed_YSpace : IsClosed (YSpace : Set (SobolevPair 0)) := by
  rw [YSpace_def]; exact isClosed_XScale 0 le_rfl

instance instCompleteSpaceYSpace : CompleteSpace YSpace :=
  isClosed_YSpace.completeSpace_coe

/-- Translation-reduced domain space `X = H²_per(ℝ²) ∩ Y`. -/
def XSpace : Submodule ℝ (SobolevPair 2) :=
  XScale 2 (by norm_num)

theorem XSpace_def : XSpace = XScale 2 (by norm_num) := by
  rfl

@[simp]
theorem mem_XSpace_iff (φ : SobolevPair 2) :
    φ ∈ XSpace ↔ inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) φ) nub0 = 0 := by
  rw [XSpace_def, mem_XScale_iff]

theorem isClosed_XSpace : IsClosed (XSpace : Set (SobolevPair 2)) := by
  rw [XSpace_def]; exact isClosed_XScale 2 (by norm_num)

instance instCompleteSpaceXSpace : CompleteSpace XSpace :=
  isClosed_XSpace.completeSpace_coe

/-- Two-dimensional oscillatory kernel subspace `Z_c = span {ν₁^c, ν₂^c}`. -/
def ZcSpace {s : ℝ} (κ m c : ℝ) : Submodule ℝ (SobolevPair s) :=
  Submodule.span ℝ ({nub1 κ m c, nub2 κ m c} : Set (SobolevPair s))

theorem ZcSpace_def {s : ℝ} (κ m c : ℝ) :
    ZcSpace (s := s) κ m c =
      Submodule.span ℝ ({nub1 κ m c, nub2 κ m c} : Set (SobolevPair s)) := by
  rfl

@[simp]
theorem mem_ZcSpace_iff {s : ℝ} (κ m c : ℝ) (φ : SobolevPair s) :
    φ ∈ ZcSpace κ m c ↔
      φ ∈ Submodule.span ℝ ({nub1 κ m c, nub2 κ m c} : Set (SobolevPair s)) := by
  rfl

theorem nub1_mem_ZcSpace {s : ℝ} (κ m c : ℝ) : nub1 (s := s) κ m c ∈ ZcSpace κ m c := by
  rw [mem_ZcSpace_iff]; exact Submodule.subset_span (by simp)

theorem nub2_mem_ZcSpace {s : ℝ} (κ m c : ℝ) : nub2 (s := s) κ m c ∈ ZcSpace κ m c := by
  rw [mem_ZcSpace_iff]; exact Submodule.subset_span (by simp)

instance instFiniteDimensionalZcSpace {s : ℝ} (κ m c : ℝ) :
    FiniteDimensional ℝ (ZcSpace (s := s) κ m c) := by
  rw [ZcSpace_def]; exact FiniteDimensional.span_of_finite ℝ (Set.toFinite _)

theorem isClosed_ZcSpace {s : ℝ} (κ m c : ℝ) :
    IsClosed (ZcSpace (s := s) κ m c : Set (SobolevPair s)) :=
  Submodule.isClosed_of_finiteDimensional _

instance instCompleteSpaceZcSpace {s : ℝ} (κ m c : ℝ) : CompleteSpace (ZcSpace (s := s) κ m c) :=
  (isClosed_ZcSpace κ m c).completeSpace_coe

theorem ZcSpace_le_XScale (r : ℝ) (hr : 0 ≤ r) (κ m c : ℝ) :
    ZcSpace (s := r) κ m c ≤ XScale r hr := by
  rw [ZcSpace_def, Submodule.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · rw [SetLike.mem_coe, mem_XScale_iff, pairInclusion_nub1, real_inner_comm, nub0_def, nub1_def]
    exact inner_pairConstMode_pairRealMode _ _ one_ne_zero _ _
  · rw [SetLike.mem_coe, mem_XScale_iff, pairInclusion_nub2, real_inner_comm, nub0_def, nub2_def]
    exact inner_pairConstMode_pairRealMode _ _ one_ne_zero _ _

/-- Equality `ker L_c[ω_c] ∩ X = Z_c` above the speed of sound. -/
theorem ker_linL_inter_XSpace_eq_ZcSpace {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    LinearMap.ker (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)).toLinearMap ⊓ XSpace =
      ZcSpace κ m c := by
  ext φ
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ker_linL_eq_span le_rfl hκ hm hhet hc, mem_XSpace_iff, mem_ZcSpace_iff]
  constructor
  · rintro ⟨hspan, h0⟩
    obtain ⟨a, v, hv, rfl⟩ := Submodule.mem_span_insert.1 hspan
    have hv0 : inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) v) nub0 = 0 :=
      ZcSpace_le_XScale 2 (by norm_num) κ m c (by rwa [mem_ZcSpace_iff])
    obtain ⟨h00, _, _, _, _, _⟩ :=
      nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
    rw [map_add, map_smul, pairInclusion_nub0, inner_add_left, inner_smul_left, conj_trivial,
      h00, hv0, mul_one, add_zero] at h0
    subst h0; simpa using hv
  · intro hv
    exact ⟨Submodule.span_mono (Set.subset_insert _ _) hv,
      ZcSpace_le_XScale 2 (by norm_num) κ m c (by rwa [mem_ZcSpace_iff])⟩

/-- Equality `ker L_c[ω_c]* ∩ Y = Z_c` above the speed of sound. -/
theorem ker_adjoint_linL_inter_YSpace_eq_ZcSpace {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    LinearMap.ker
        (ContinuousLinearMap.adjoint
          (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c))).toLinearMap ⊓ YSpace =
      ZcSpace κ m c := by
  ext η
  simp only [Submodule.mem_inf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    ker_adjoint_linL_eq_span hκ hm hhet hc, mem_YSpace_iff, mem_ZcSpace_iff]
  constructor
  · rintro ⟨hspan, h0⟩
    obtain ⟨a, v, hv, rfl⟩ := Submodule.mem_span_insert.1 hspan
    have hv0 : inner ℝ v nub0 = 0 := by
      simpa using ZcSpace_le_XScale 0 le_rfl κ m c (by rwa [mem_ZcSpace_iff])
    obtain ⟨h00, _, _, _, _, _⟩ :=
      nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
    rw [inner_add_left, inner_smul_left, conj_trivial, h00, hv0, mul_one, add_zero] at h0
    subst h0; simpa using hv
  · intro hv
    exact ⟨Submodule.span_mono (Set.subset_insert _ _) hv, by
      simpa using ZcSpace_le_XScale 0 le_rfl κ m c (by rwa [mem_ZcSpace_iff])⟩

/-- Continuous spectral projection `Π_c : SobolevPair s →L[ℝ] SobolevPair s` (`s ≥ 0`) onto
`Z_c`. -/
def projPiCLM {s : ℝ} (hs : 0 ≤ s) (κ m c : ℝ) : SobolevPair s →L[ℝ] SobolevPair s :=
  ((innerSL ℝ (nub1 (s := 0) κ m c)).comp (pairInclusion hs)).smulRight (nub1 (s := s) κ m c) +
    ((innerSL ℝ (nub2 (s := 0) κ m c)).comp (pairInclusion hs)).smulRight (nub2 (s := s) κ m c)

theorem projPiCLM_def {s : ℝ} (hs : 0 ≤ s) (κ m c : ℝ) :
    projPiCLM hs κ m c =
      ((innerSL ℝ (nub1 (s := 0) κ m c)).comp (pairInclusion hs)).smulRight
          (nub1 (s := s) κ m c) +
        ((innerSL ℝ (nub2 (s := 0) κ m c)).comp (pairInclusion hs)).smulRight
          (nub2 (s := s) κ m c) := by
  rfl

@[simp]
theorem projPiCLM_apply {s : ℝ} (hs : 0 ≤ s) (κ m c : ℝ) (φ : SobolevPair s) :
    projPiCLM hs κ m c φ =
      inner ℝ (pairInclusion hs φ) (nub1 κ m c) • nub1 κ m c +
        inner ℝ (pairInclusion hs φ) (nub2 κ m c) • nub2 κ m c := by
  simp [projPiCLM_def, real_inner_comm]

/-- Periodic `L²` orthogonal projection `Π_c : SobolevPair 0 →L[ℝ] SobolevPair 0` onto `Z_c`. -/
def projPi (κ m c : ℝ) : SobolevPair 0 →L[ℝ] SobolevPair 0 :=
  projPiCLM le_rfl κ m c

theorem projPi_def (κ m c : ℝ) : projPi κ m c = projPiCLM le_rfl κ m c := by
  rfl

@[simp]
theorem projPi_apply (κ m c : ℝ) (φ : SobolevPair 0) :
    projPi κ m c φ =
      inner ℝ φ (nub1 κ m c) • nub1 κ m c + inner ℝ φ (nub2 κ m c) • nub2 κ m c := by
  rw [projPi_def, projPiCLM_apply, pairInclusion_refl]

theorem pairInclusion_projPiCLM {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (κ m c : ℝ)
    (φ : SobolevPair s) :
    pairInclusion hrs (projPiCLM (hr.trans hrs) κ m c φ) =
      projPiCLM hr κ m c (pairInclusion hrs φ) := by
  simp [map_add, map_smul]

theorem projPiCLM_mem_ZcSpace {s : ℝ} (hs : 0 ≤ s) (κ m c : ℝ) (φ : SobolevPair s) :
    projPiCLM hs κ m c φ ∈ ZcSpace κ m c := by
  rw [projPiCLM_apply]
  exact add_mem (Submodule.smul_mem _ _ (nub1_mem_ZcSpace κ m c))
    (Submodule.smul_mem _ _ (nub2_mem_ZcSpace κ m c))

theorem projPiCLM_nub0 {s : ℝ} (hs : 0 ≤ s) (κ m c : ℝ) :
    projPiCLM hs κ m c nub0 = 0 := by
  rw [projPiCLM_apply, pairInclusion_nub0]
  have h1 : inner ℝ (nub0 (s := 0)) (nub1 κ m c) = 0 := by
    rw [nub0_def, nub1_def]; exact inner_pairConstMode_pairRealMode _ _ one_ne_zero _ _
  have h2 : inner ℝ (nub0 (s := 0)) (nub2 κ m c) = 0 := by
    rw [nub0_def, nub2_def]; exact inner_pairConstMode_pairRealMode _ _ one_ne_zero _ _
  rw [h1, h2, zero_smul, zero_smul, add_zero]

theorem projPi_nub0 (κ m c : ℝ) : projPi κ m c nub0 = 0 := by
  rw [projPi_def]; exact projPiCLM_nub0 le_rfl κ m c

theorem projPiCLM_nub1 {s : ℝ} (hs : 0 ≤ s) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    projPiCLM hs κ m c (nub1 κ m c) = nub1 κ m c := by
  obtain ⟨_, h11, _, _, _, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  rw [projPiCLM_apply, pairInclusion_nub1, h11, h12, one_smul, zero_smul, add_zero]

theorem projPi_nub1 {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    projPi κ m c (nub1 κ m c) = nub1 κ m c := by
  rw [projPi_def]; exact projPiCLM_nub1 le_rfl hκ hm hhet hc

theorem projPiCLM_nub2 {s : ℝ} (hs : 0 ≤ s) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    projPiCLM hs κ m c (nub2 κ m c) = nub2 κ m c := by
  obtain ⟨_, _, h22, _, _, h12⟩ :=
    nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
  rw [projPiCLM_apply, pairInclusion_nub2, real_inner_comm (nub1 (s := 0) κ m c), h12, h22,
    zero_smul, one_smul, zero_add]

theorem projPi_nub2 {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    projPi κ m c (nub2 κ m c) = nub2 κ m c := by
  rw [projPi_def]; exact projPiCLM_nub2 le_rfl hκ hm hhet hc

theorem projPiCLM_eq_self_of_mem_ZcSpace {s : ℝ} (hs : 0 ≤ s) {κ m c : ℝ} (hκ : 0 < κ)
    (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|)
    {φ : SobolevPair s} (hφ : φ ∈ ZcSpace κ m c) :
    projPiCLM hs κ m c φ = φ := by
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 (by rwa [← mem_ZcSpace_iff])
  rw [map_add, map_smul, map_smul, projPiCLM_nub1 hs hκ hm hhet hc,
    projPiCLM_nub2 hs hκ hm hhet hc]

theorem projPiCLM_idem {s : ℝ} (hs : 0 ≤ s) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (φ : SobolevPair s) :
    projPiCLM hs κ m c (projPiCLM hs κ m c φ) = projPiCLM hs κ m c φ :=
  projPiCLM_eq_self_of_mem_ZcSpace hs hκ hm hhet hc (projPiCLM_mem_ZcSpace hs κ m c φ)

theorem projPi_idem {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (φ : SobolevPair 0) :
    projPi κ m c (projPi κ m c φ) = projPi κ m c φ := by
  rw [projPi_def]; exact projPiCLM_idem le_rfl hκ hm hhet hc φ

theorem range_projPiCLM_eq_ZcSpace {s : ℝ} (hs : 0 ≤ s) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    LinearMap.range (projPiCLM hs κ m c).toLinearMap = ZcSpace κ m c := by
  ext φ
  exact ⟨fun ⟨ψ, hψ⟩ ↦ hψ ▸ projPiCLM_mem_ZcSpace hs κ m c ψ,
    fun hφ ↦ ⟨φ, projPiCLM_eq_self_of_mem_ZcSpace hs hκ hm hhet hc hφ⟩⟩

theorem inner_projPi_left (κ m c : ℝ) (φ η : SobolevPair 0) :
    inner ℝ (projPi κ m c φ) η = inner ℝ φ (projPi κ m c η) := by
  simp only [projPi_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial]
  rw [real_inner_comm (nub1 (s := 0) κ m c) η, real_inner_comm (nub2 (s := 0) κ m c) η]; ring

theorem projPi_linL_eq_zero (κ m c : ℝ) (φ : SobolevPair 2) :
    projPi κ m c (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ) = 0 := by
  have h1 : inner ℝ (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ) (nub1 κ m c) = 0 := by
    have h := inner_linL_eq 2 le_rfl κ m c (criticalFreq κ m c) φ (nub1 κ m c)
    rw [pairInclusion_nub1, linL_nub1, inner_zero_right] at h; exact h
  have h2 : inner ℝ (linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ) (nub2 κ m c) = 0 := by
    have h := inner_linL_eq 2 le_rfl κ m c (criticalFreq κ m c) φ (nub2 κ m c)
    rw [pairInclusion_nub2, linL_nub2, inner_zero_right] at h; exact h
  rw [projPi_apply, h1, h2, zero_smul, zero_smul, add_zero]

/-- Commutation `Π_c ∂_x φ = ∂_x Π_c φ` across general periodic Sobolev orders (`0 ≤ r`,
`r + 1 ≤ s`). -/
theorem projPiCLM_pairDeriv {r s : ℝ} (hr : 0 ≤ r) (h : r + 1 ≤ s) (κ m c : ℝ)
    (φ : SobolevPair s) :
    projPiCLM hr κ m c (pairDeriv h φ) =
      pairDeriv h (projPiCLM (by linarith : 0 ≤ s) κ m c φ) := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs1 : (0 : ℝ) + 1 ≤ s := by linarith
  have h1 : inner ℝ (pairInclusion hr (pairDeriv h φ)) (nub1 κ m c) =
      inner ℝ (pairInclusion hs0 φ) (nub2 κ m c) := by
    rw [pairInclusion_pairDeriv hr h, ← pairInclusion_nub1 hs0 κ m c,
      inner_pairDeriv_eq_neg hs1 hs0, pairDeriv_nub1, inner_neg_right, neg_neg]
  have h2 : inner ℝ (pairInclusion hr (pairDeriv h φ)) (nub2 κ m c) =
      -inner ℝ (pairInclusion hs0 φ) (nub1 κ m c) := by
    rw [pairInclusion_pairDeriv hr h, ← pairInclusion_nub2 hs0 κ m c,
      inner_pairDeriv_eq_neg hs1 hs0, pairDeriv_nub2]
  rw [projPiCLM_apply, projPiCLM_apply, h1, h2, map_add, map_smul, map_smul,
    pairDeriv_nub1, pairDeriv_nub2, smul_neg, neg_smul, add_comm]

/-- Commutation `Π_c ∂_x φ = ∂_x Π_c φ` for `φ ∈ H¹_per(ℝ²)`. -/
theorem projPi_pairDeriv (κ m c : ℝ) (φ : SobolevPair 1) :
    projPi κ m c (pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1) φ) =
      pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 1)
        (projPiCLM (by norm_num : (0 : ℝ) ≤ 1) κ m c φ) := by
  rw [projPi_def]; exact projPiCLM_pairDeriv le_rfl (by norm_num) κ m c φ

/-- Infinite-dimensional Lyapunov–Schmidt complement scale orthogonal to `{ν₀, ν₁^c, ν₂^c}`. -/
def XcScale (r : ℝ) (hr : 0 ≤ r) (κ m c : ℝ) : Submodule ℝ (SobolevPair r) where
  carrier := {ψ | inner ℝ (pairInclusion hr ψ) nub0 = 0 ∧
    inner ℝ (pairInclusion hr ψ) (nub1 κ m c) = 0 ∧
    inner ℝ (pairInclusion hr ψ) (nub2 κ m c) = 0}
  add_mem' {a b} ha hb := by
    change _ ∧ _ ∧ _ at ha hb ⊢
    simp only [map_add, inner_add_left, ha.1, ha.2.1, ha.2.2, hb.1, hb.2.1, hb.2.2, add_zero,
      and_self]
  zero_mem' := by change _ ∧ _ ∧ _; simp
  smul_mem' a {x} hx := by
    change _ ∧ _ ∧ _ at hx ⊢
    simp only [map_smul, inner_smul_left, conj_trivial, hx.1, hx.2.1, hx.2.2, mul_zero, and_self]

@[simp]
theorem mem_XcScale_iff {r : ℝ} (hr : 0 ≤ r) (κ m c : ℝ) (ψ : SobolevPair r) :
    ψ ∈ XcScale r hr κ m c ↔
      inner ℝ (pairInclusion hr ψ) nub0 = 0 ∧
        inner ℝ (pairInclusion hr ψ) (nub1 κ m c) = 0 ∧
        inner ℝ (pairInclusion hr ψ) (nub2 κ m c) = 0 := by
  rfl

theorem isClosed_XcScale (r : ℝ) (hr : 0 ≤ r) (κ m c : ℝ) :
    IsClosed (XcScale r hr κ m c : Set (SobolevPair r)) := by
  let f₀ := (innerSL ℝ (nub0 (s := 0))).comp (pairInclusion hr)
  let f₁ := (innerSL ℝ (nub1 (s := 0) κ m c)).comp (pairInclusion hr)
  let f₂ := (innerSL ℝ (nub2 (s := 0) κ m c)).comp (pairInclusion hr)
  have heq : (XcScale r hr κ m c : Set (SobolevPair r)) =
      (f₀ ⁻¹' {0}) ∩ ((f₁ ⁻¹' {0}) ∩ (f₂ ⁻¹' {0})) := by
    ext ψ; simp [f₀, f₁, f₂, real_inner_comm]
  rw [heq]
  exact (isClosed_singleton.preimage f₀.continuous).inter
    ((isClosed_singleton.preimage f₁.continuous).inter
      (isClosed_singleton.preimage f₂.continuous))

instance instCompleteSpaceXcScale (r : ℝ) (hr : 0 ≤ r) (κ m c : ℝ) :
    CompleteSpace (XcScale r hr κ m c) :=
  (isClosed_XcScale r hr κ m c).completeSpace_coe

/-- Infinite-dimensional domain space `X_c^∞ = (1 - Π_c)(X) ⊆ H²_per(ℝ²)`. -/
def XcInfty (κ m c : ℝ) : Submodule ℝ (SobolevPair 2) :=
  XcScale 2 (by norm_num) κ m c

theorem XcInfty_def (κ m c : ℝ) : XcInfty κ m c = XcScale 2 (by norm_num) κ m c := by
  rfl

@[simp]
theorem mem_XcInfty_iff (κ m c : ℝ) (ψ : SobolevPair 2) :
    ψ ∈ XcInfty κ m c ↔
      inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) nub0 = 0 ∧
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) (nub1 κ m c) = 0 ∧
        inner ℝ (pairInclusion (by norm_num : (0 : ℝ) ≤ 2) ψ) (nub2 κ m c) = 0 := by
  rw [XcInfty_def, mem_XcScale_iff]

theorem isClosed_XcInfty (κ m c : ℝ) : IsClosed (XcInfty κ m c : Set (SobolevPair 2)) := by
  rw [XcInfty_def]; exact isClosed_XcScale 2 (by norm_num) κ m c

instance instCompleteSpaceXcInfty (κ m c : ℝ) : CompleteSpace (XcInfty κ m c) :=
  (isClosed_XcInfty κ m c).completeSpace_coe

/-- Infinite-dimensional target space `Y_c^∞ = (1 - Π_c)(Y) ⊆ L²_per(ℝ²)`. -/
def YcInfty (κ m c : ℝ) : Submodule ℝ (SobolevPair 0) :=
  XcScale 0 le_rfl κ m c

theorem YcInfty_def (κ m c : ℝ) : YcInfty κ m c = XcScale 0 le_rfl κ m c := by
  rfl

@[simp]
theorem mem_YcInfty_iff (κ m c : ℝ) (η : SobolevPair 0) :
    η ∈ YcInfty κ m c ↔
      inner ℝ η nub0 = 0 ∧ inner ℝ η (nub1 κ m c) = 0 ∧ inner ℝ η (nub2 κ m c) = 0 := by
  rw [YcInfty_def, mem_XcScale_iff, pairInclusion_refl]

theorem isClosed_YcInfty (κ m c : ℝ) : IsClosed (YcInfty κ m c : Set (SobolevPair 0)) := by
  rw [YcInfty_def]; exact isClosed_XcScale 0 le_rfl κ m c

instance instCompleteSpaceYcInfty (κ m c : ℝ) : CompleteSpace (YcInfty κ m c) :=
  (isClosed_YcInfty κ m c).completeSpace_coe

theorem mem_XcScale_iff_projPiCLM {r : ℝ} (hr : 0 ≤ r) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (ψ : SobolevPair r) :
    ψ ∈ XcScale r hr κ m c ↔ ψ ∈ XScale r hr ∧ projPiCLM hr κ m c ψ = 0 := by
  rw [mem_XcScale_iff, mem_XScale_iff]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨h0, by rw [projPiCLM_apply, h1, h2, zero_smul, zero_smul, add_zero]⟩
  · rintro ⟨h0, hpi⟩
    obtain ⟨_, h11, h22, _, _, h12⟩ :=
      nub0_orthonormal_nub1_nub2 (m := m) (Nu_c_pos hκ hm hhet hc).ne'
    have hpi0 := congrArg (pairInclusion hr) hpi
    rw [projPiCLM_apply, map_add, map_smul, map_smul, map_zero, pairInclusion_nub1,
      pairInclusion_nub2] at hpi0
    have hi1 := congrArg (fun u ↦ inner ℝ u (nub1 κ m c)) hpi0
    have hi2 := congrArg (fun u ↦ inner ℝ u (nub2 κ m c)) hpi0
    simp only [inner_add_left, inner_smul_left, conj_trivial, inner_zero_left, h11, h22, h12]
      at hi1 hi2
    have h21 : inner ℝ (nub2 (s := 0) κ m c) (nub1 κ m c) = 0 := by
      rw [real_inner_comm]; exact h12
    rw [h21] at hi1
    exact ⟨h0, by linarith, by linarith⟩

/-- Image characterization `(1 - Π_c)(XScale r) = XcScale r` above the speed of sound. -/
theorem XcScale_eq_map_sub_projPiCLM {r : ℝ} (hr : 0 ≤ r) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    (XScale r hr).map
        (ContinuousLinearMap.id ℝ (SobolevPair r) - projPiCLM hr κ m c).toLinearMap =
      XcScale r hr κ m c := by
  ext ψ
  simp only [Submodule.mem_map, ContinuousLinearMap.toLinearMap_sub, LinearMap.sub_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.id_apply,
    mem_XcScale_iff_projPiCLM hr hκ hm hhet hc]
  constructor
  · rintro ⟨φ, hφ, rfl⟩
    refine ⟨sub_mem hφ (ZcSpace_le_XScale r hr κ m c (projPiCLM_mem_ZcSpace hr κ m c φ)), ?_⟩
    rw [map_sub, projPiCLM_idem hr hκ hm hhet hc, sub_self]
  · rintro ⟨hψ, hpi⟩
    exact ⟨ψ, hψ, by rw [hpi, sub_zero]⟩

theorem XcInfty_eq_map_sub_projPi {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    XSpace.map
        (ContinuousLinearMap.id ℝ (SobolevPair 2) - projPiCLM (by norm_num) κ m c).toLinearMap =
      XcInfty κ m c := by
  rw [XSpace_def, XcInfty_def]; exact XcScale_eq_map_sub_projPiCLM (by norm_num) hκ hm hhet hc

theorem YcInfty_eq_map_sub_projPi {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    YSpace.map (ContinuousLinearMap.id ℝ (SobolevPair 0) - projPi κ m c).toLinearMap =
      YcInfty κ m c := by
  rw [YSpace_def, YcInfty_def, projPi_def]
  exact XcScale_eq_map_sub_projPiCLM le_rfl hκ hm hhet hc

theorem ZcSpace_inf_XcScale_eq_bot {r : ℝ} (hr : 0 ≤ r) {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ZcSpace κ m c ⊓ XcScale r hr κ m c = ⊥ := by
  rw [eq_bot_iff]
  intro ψ ⟨hZ, hX⟩
  rw [Submodule.mem_bot]
  exact (projPiCLM_eq_self_of_mem_ZcSpace hr hκ hm hhet hc hZ).symm.trans
    ((mem_XcScale_iff_projPiCLM hr hκ hm hhet hc ψ).1 hX).2

theorem ZcSpace_inf_XcInfty_eq_bot {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ZcSpace κ m c ⊓ XcInfty κ m c = ⊥ := by
  rw [XcInfty_def]; exact ZcSpace_inf_XcScale_eq_bot (by norm_num) hκ hm hhet hc

theorem ZcSpace_inf_YcInfty_eq_bot {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) :
    ZcSpace κ m c ⊓ YcInfty κ m c = ⊥ := by
  rw [YcInfty_def]; exact ZcSpace_inf_XcScale_eq_bot le_rfl hκ hm hhet hc

/-- Spatial shift invariance of `XcScale r hr κ m c`. -/
theorem pairShift_mem_XcScale {r : ℝ} (hr : 0 ≤ r) (κ m c θ : ℝ) {ψ : SobolevPair r}
    (hψ : ψ ∈ XcScale r hr κ m c) :
    pairShift θ ψ ∈ XcScale r hr κ m c := by
  rw [mem_XcScale_iff] at hψ ⊢
  obtain ⟨h0, h1, h2⟩ := hψ
  rw [pairInclusion_pairShift]
  have hshift0 : pairShift (-θ) (nub0 (s := 0)) = nub0 := by
    apply ext_coeffPair; intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [nub0_def]
    · ext i; fin_cases i <;> simp [nub0_def, hn]
  refine ⟨by rw [inner_pairShift, hshift0, h0], ?_⟩
  by_cases hNu : Nu_c κ c (criticalFreq κ m c) = 0
  · have hn1 : nub1 (s := 0) κ m c = 0 := by
      rw [nub1_def, hNu, Complex.ofReal_zero, div_zero, div_zero]
      apply ext_coeffPair; intro n
      rcases eq_or_ne n 1 with rfl | k1
      · ext i; fin_cases i <;> simp
      · rcases eq_or_ne n (-1) with rfl | k2
        · ext i; fin_cases i <;> simp
        · simp [coeffPair_pairRealMode_of_ne k1 k2]
    have hn2 : nub2 (s := 0) κ m c = 0 := by
      rw [← pairShift_neg_pi_div_two_nub1, hn1, map_zero]
    simp [hn1, hn2]
  · rw [inner_nub1_nub2_iff _ hNu]
    have horth := (inner_nub1_nub2_iff _ hNu).1 ⟨h1, h2⟩
    simp only [coeffPair_pairShift, Int.cast_one, mul_one, PiLp.smul_apply, smul_eq_mul]
    calc Complex.exp (I * θ) * coeffPair (pairInclusion hr ψ) 1 0 *
            star (muVec κ c (criticalFreq κ m c) 0) +
          Complex.exp (I * θ) * coeffPair (pairInclusion hr ψ) 1 1 *
            star (muVec κ c (criticalFreq κ m c) 1)
        = Complex.exp (I * θ) * (coeffPair (pairInclusion hr ψ) 1 0 *
            star (muVec κ c (criticalFreq κ m c) 0) +
            coeffPair (pairInclusion hr ψ) 1 1 *
            star (muVec κ c (criticalFreq κ m c) 1)) := by ring
      _ = 0 := by rw [horth, mul_zero]

/-- Spatial differentiation maps `XcScale` into `XcScale` (and in particular
`XcInfty → YcInfty`). -/
theorem pairDeriv_mem_XcScale {r s : ℝ} (hr : 0 ≤ r) (h : r + 1 ≤ s) (κ m c : ℝ)
    {ψ : SobolevPair s} (hψ : ψ ∈ XcScale s (by linarith) κ m c) :
    pairDeriv h ψ ∈ XcScale r hr κ m c := by
  have hs0 : (0 : ℝ) ≤ s := by linarith
  have hs1 : (0 : ℝ) + 1 ≤ s := by linarith
  rw [mem_XcScale_iff] at hψ ⊢
  obtain ⟨_, h1, h2⟩ := hψ
  rw [pairInclusion_pairDeriv hr h]
  have hd0 : pairDeriv hs1 (nub0 (s := s)) = 0 := by
    apply ext_coeffPair; intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [nub0_def]
    · ext i; fin_cases i <;> simp [nub0_def, hn]
  refine ⟨?_, ?_, ?_⟩
  · rw [← pairInclusion_nub0 hs0, inner_pairDeriv_eq_neg hs1 hs0, hd0, inner_zero_right, neg_zero]
  · rw [← pairInclusion_nub1 hs0, inner_pairDeriv_eq_neg hs1 hs0, pairDeriv_nub1,
      inner_neg_right, neg_neg, h2]
  · rw [← pairInclusion_nub2 hs0, inner_pairDeriv_eq_neg hs1 hs0, pairDeriv_nub2, h1, neg_zero]

theorem pairDeriv_mem_YcInfty (κ m c : ℝ) {ψ : SobolevPair 2} (hψ : ψ ∈ XcInfty κ m c) :
    pairDeriv (by norm_num : (0 : ℝ) + 1 ≤ 2) ψ ∈ YcInfty κ m c := by
  rw [YcInfty_def]; rw [XcInfty_def] at hψ
  exact pairDeriv_mem_XcScale le_rfl (by norm_num) κ m c hψ

theorem linL_mem_YcInfty (κ m c : ℝ) (φ : SobolevPair 2) :
    linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) φ ∈ YcInfty κ m c := by
  rw [mem_YcInfty_iff]
  refine ⟨?_, ?_, ?_⟩
  · have h := inner_linL_eq 2 le_rfl κ m c (criticalFreq κ m c) φ nub0
    rwa [pairInclusion_nub0, linL_nub0, inner_zero_right] at h
  · have h := inner_linL_eq 2 le_rfl κ m c (criticalFreq κ m c) φ (nub1 κ m c)
    rwa [pairInclusion_nub1, linL_nub1, inner_zero_right] at h
  · have h := inner_linL_eq 2 le_rfl κ m c (criticalFreq κ m c) φ (nub2 κ m c)
    rwa [pairInclusion_nub2, linL_nub2, inner_zero_right] at h

/-- Restriction of `L_c[ω_c]` as a bounded linear operator `XcInfty κ m c →L[ℝ] YcInfty κ m c`. -/
def linLRestr (κ m c : ℝ) : XcInfty κ m c →L[ℝ] YcInfty κ m c :=
  ((linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)).comp
    (XcInfty κ m c).subtypeL).codRestrict (YcInfty κ m c) fun ψ ↦ linL_mem_YcInfty κ m c ψ.1

theorem linLRestr_def (κ m c : ℝ) :
    linLRestr κ m c =
      ((linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)).comp
        (XcInfty κ m c).subtypeL).codRestrict (YcInfty κ m c) fun ψ ↦
          linL_mem_YcInfty κ m c ψ.1 := by
  rfl

@[simp]
theorem coe_linLRestr_apply (κ m c : ℝ) (ψ : XcInfty κ m c) :
    (linLRestr κ m c ψ : SobolevPair 0) =
      linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ψ.1 := by
  rfl

theorem ker_linLRestr {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    LinearMap.ker (linLRestr κ m c).toLinearMap = ⊥ := by
  rw [eq_bot_iff]; intro ψ hψ; rw [Submodule.mem_bot]; ext1
  have hL0 : linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ψ.1 = 0 := by
    have h := congrArg Subtype.val hψ; rwa [ContinuousLinearMap.coe_coe, coe_linLRestr_apply] at h
  have hψ2 := (mem_XcInfty_iff κ m c ψ.1).1 ψ.2
  have hmemZ : ψ.1 ∈ ZcSpace κ m c := by
    rw [← ker_linL_inter_XSpace_eq_ZcSpace hκ hm hhet hc]
    exact ⟨hL0, (mem_XSpace_iff ψ.1).2 hψ2.1⟩
  have hbot : ψ.1 ∈ (⊥ : Submodule ℝ (SobolevPair 2)) := by
    rw [← ZcSpace_inf_XcInfty_eq_bot hκ hm hhet hc]; exact ⟨hmemZ, ψ.2⟩
  simpa using hbot

theorem range_linLRestr {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    LinearMap.range (linLRestr κ m c).toLinearMap = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨η, hη_mem⟩ -
  obtain ⟨hη0, hη1, hη2⟩ := (mem_YcInfty_iff κ m c η).1 hη_mem
  set ω := criticalFreq κ m c
  set μ := muVec κ c ω
  set v₂ : ℝ := 1 + κ - c ^ 2 * ω ^ 2
  have hv₂_ne : v₂ ≠ 0 := (one_add_sub_c_sq_mul_criticalFreq_sq_lt_zero hκ hm hhet hc).ne
  have hNu : Nu_c κ c ω ≠ 0 := (Nu_c_pos hκ hm hhet hc).ne'
  have hμ_pos : 0 < ‖μ‖ ^ 2 := by
    rw [norm_sq_muVec]
    have : 0 < v₂ ^ 2 := sq_pos_iff.2 hv₂_ne
    nlinarith [sq_nonneg (1 - κ), sq_nonneg (Real.cos ω)]
  let seq : ℤ → EuclideanSpace ℂ (Fin 2) := fun n ↦
    if n = 0 then ((1 / (2 * (1 + κ)) : ℝ) : ℂ) • coeffPair η 0
    else if n = 1 ∨ n = -1 then ((v₂ / ‖μ‖ ^ 2 : ℝ) : ℂ) • coeffPair η n
    else cramerVec (symbolL κ m c (ω * n)) (coeffPair η n)
  have hseq_neg (n : ℤ) (i : Fin 2) : seq (-n) i = star (seq n i) := by
    by_cases hn0 : n = 0
    · subst hn0
      rw [Int.neg_zero]
      simp only [seq, ↓reduceIte, PiLp.smul_apply, smul_eq_mul, star_mul, Complex.star_def,
        Complex.conj_ofReal]
      rw [← Complex.star_def, ← coeffPair_neg_coord η 0 i, Int.neg_zero, mul_comm]
    · have hmn0 : -n ≠ 0 := neg_ne_zero.2 hn0
      by_cases hn1 : n = 1 ∨ n = -1
      · have hmn1 : -n = 1 ∨ -n = -1 := by omega
        simp only [seq, hn0, hmn0, hn1, hmn1, ↓reduceIte, PiLp.smul_apply, smul_eq_mul,
          coeffPair_neg_coord, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      · have hmn1 : ¬(-n = 1 ∨ -n = -1) := by omega
        simp only [seq, hn0, hmn0, hn1, hmn1, ↓reduceIte]
        have hK : ω * ((-n : ℤ) : ℝ) = -(ω * n) := by simp
        have hη_neg_vec : coeffPair η (-n) =
            WithLp.toLp 2 ![star (coeffPair η n 0), star (coeffPair η n 1)] := by
          ext j; fin_cases j <;> exact coeffPair_neg_coord η n _
        rw [hK, symbolL_neg, hη_neg_vec, cramerVec_map_star]
  let C_hi : ℝ := 64 * max 1 m / (m * eigvalPlus κ (1 / m) (π / 2))
  let C_all : ℝ := max (1 / (2 * (1 + κ))) (max (4 * |v₂| / ‖μ‖ ^ 2) C_hi)
  have hseq_sum : Summable fun n : ℤ ↦ (CircleSobolev.weight 2 n * ‖seq n‖) ^ 2 := by
    have hη_sum : Summable fun n : ℤ ↦ C_all ^ 2 * ‖coeffPair η n‖ ^ 2 := by
      refine ((hasSum_norm_sq η).summable.mul_left (C_all ^ 2)).congr fun n ↦ ?_
      simp [CircleSobolev.weight_zero_left]
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hη_sum
    have hpt : CircleSobolev.weight 2 n * ‖seq n‖ ≤ C_all * ‖coeffPair η n‖ := by
      rw [CircleSobolev.weight_def 2 n, Real.rpow_two]
      by_cases hn0 : n = 0
      · subst hn0
        simp only [seq, ↓reduceIte, Int.cast_zero, abs_zero, add_zero, one_pow, one_mul,
          norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity :
            0 < 1 / (2 * (1 + κ)))]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      · by_cases hn1 : n = 1 ∨ n = -1
        · have habs : (1 + |(n : ℝ)|) ^ 2 = 4 := by rcases hn1 with rfl | rfl <;> norm_num
          simp only [seq, hn0, hn1, ↓reduceIte, habs, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, abs_div, abs_of_pos hμ_pos]
          have hle : 4 * |v₂| / ‖μ‖ ^ 2 ≤ C_all := (le_max_left _ _).trans (le_max_right _ _)
          calc 4 * (|v₂| / ‖μ‖ ^ 2 * ‖coeffPair η n‖)
              = (4 * |v₂| / ‖μ‖ ^ 2) * ‖coeffPair η n‖ := by ring
            _ ≤ C_all * ‖coeffPair η n‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
        · have hn_ge2 := two_le_abs_cast hn0 (fun h ↦ hn1 (.inl h)) (fun h ↦ hn1 (.inr h))
          obtain ⟨_, hcr⟩ := cramerVec_symbolL_high_bound hκ hm hhet hc hn_ge2 (coeffPair η n)
          simp only [seq, hn0, hn1, ↓reduceIte]
          have hw2 : (1 + |(n : ℝ)|) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
            calc (1 + |(n : ℝ)|) ^ 2 ≤ (2 * |(n : ℝ)|) ^ 2 :=
                  pow_le_pow_left₀ (by positivity) (by linarith) 2
              _ = 4 * (n : ℝ) ^ 2 := by rw [mul_pow, sq_abs]; ring
          have hn2_ne : (n : ℝ) ^ 2 ≠ 0 := by nlinarith [sq_abs (n : ℝ)]
          have hle : C_hi ≤ C_all := (le_max_right _ _).trans (le_max_right _ _)
          calc (1 + |(n : ℝ)|) ^ 2 * ‖cramerVec (symbolL κ m c (ω * n)) (coeffPair η n)‖
              ≤ (4 * (n : ℝ) ^ 2) *
                  ((16 * max 1 m / (m * eigvalPlus κ (1 / m) (π / 2))) /
                    (n : ℝ) ^ 2 * ‖coeffPair η n‖) :=
                mul_le_mul hw2 hcr (norm_nonneg _) (by positivity)
            _ = C_hi * ‖coeffPair η n‖ := by dsimp [C_hi]; field_simp [hn2_ne]; ring
            _ ≤ C_all * ‖coeffPair η n‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
    have hsq := pow_le_pow_left₀ (mul_nonneg (CircleSobolev.weight_nonneg 2 n) (norm_nonneg _))
      hpt 2
    linarith [hsq]
  let ψ : SobolevPair 2 := ofPairCoeffOfSummable seq hseq_neg hseq_sum
  have hη0_rel : coeffPair η 0 1 = -coeffPair η 0 0 := (inner_nub0_eq_zero_iff η).1 hη0
  have hη1_orth : coeffPair η 1 0 * star (μ 0) + coeffPair η 1 1 * star (μ 1) = 0 :=
    (inner_nub1_nub2_iff η hNu).1 ⟨hη1, hη2⟩
  have hψ_mem : ψ ∈ XcInfty κ m c := by
    rw [mem_XcInfty_iff]
    refine ⟨?_, (inner_nub1_nub2_iff _ hNu).2 ?_⟩
    · rw [inner_nub0_eq_zero_iff]; simp [ψ, seq, hη0_rel]
    · simp only [coeffPair_pairInclusion, ψ, coeffPair_ofPairCoeffOfSummable, seq,
        one_ne_zero, true_or, ↓reduceIte, PiLp.smul_apply, smul_eq_mul]
      calc ↑(v₂ / ‖μ‖ ^ 2) * coeffPair η 1 0 * star (μ 0) +
            ↑(v₂ / ‖μ‖ ^ 2) * coeffPair η 1 1 * star (μ 1)
          = ↑(v₂ / ‖μ‖ ^ 2) * (coeffPair η 1 0 * star (μ 0) + coeffPair η 1 1 * star (μ 1)) := by
            ring
        _ = 0 := by rw [hη1_orth, mul_zero]
  refine ⟨⟨ψ, hψ_mem⟩, Subtype.ext (ext_coeffPair fun n ↦ ?_)⟩
  rw [ContinuousLinearMap.coe_coe, coe_linLRestr_apply, coeffPair_linL]
  change (symbolL κ m c (ω * n)).toEuclideanLin (coeffPair ψ n) = coeffPair η n
  rw [show coeffPair ψ n = seq n by simp [ψ]]
  rcases eq_or_ne n 0 with rfl | hn0
  · simp only [seq, ↓reduceIte, Int.cast_zero, mul_zero, map_smul]
    have hk1_ne : (1 + (κ : ℂ)) ≠ 0 := by
      exact_mod_cast (by positivity : (1 + κ : ℝ) ≠ 0)
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_zero, toEuclideanLin_one, symbolL_zero_zero, symbolL_zero_one,
        symbolL_one_zero, symbolL_one_one, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero, neg_zero, zero_add, Complex.exp_zero, hη0_rel,
        Complex.ofReal_div, Complex.ofReal_one] <;>
      push_cast <;> field_simp [hk1_ne] <;> ring
  · have hμ_ne : ‖μ‖ ≠ 0 := sq_pos_iff.1 hμ_pos
    have h1_eq : (symbolL κ m c (ω * (1 : ℤ))).toEuclideanLin (seq 1) = coeffPair η 1 := by
      simp only [seq, one_ne_zero, true_or, ↓reduceIte, Int.cast_one, mul_one, map_smul]
      rw [symbolL_on_muVec_orth hκ hm hhet hc hη1_orth, smul_smul, ← Complex.ofReal_mul,
        show v₂ / ‖μ‖ ^ 2 * (‖muVec κ c (criticalFreq κ m c)‖ ^ 2 /
            (1 + κ - c ^ 2 * criticalFreq κ m c ^ 2)) = 1 by
          change v₂ / ‖μ‖ ^ 2 * (‖μ‖ ^ 2 / v₂) = 1
          field_simp [hv₂_ne, hμ_ne],
        Complex.ofReal_one, one_smul]
    rcases eq_or_ne n 1 with rfl | hn1
    · exact h1_eq
    · rcases eq_or_ne n (-1) with rfl | hnm1
      · ext i
        have hsym := symbolL_neg κ m c ω
        have hentry (a b : Fin 2) : symbolL κ m c (-ω) a b = star (symbolL κ m c ω a b) := by
          rw [hsym]; rfl
        have h1_i := congrArg (fun v ↦ star (v i)) h1_eq
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, toEuclideanLin_zero, Complex.star_def, map_add,
            map_mul] at h1_i
          simpa only [Fin.zero_eta, Fin.isValue, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
            toEuclideanLin_zero, hentry, hseq_neg 1, coeffPair_neg_coord, Complex.star_def]
            using h1_i
        · simp only [Fin.mk_one, Fin.isValue, toEuclideanLin_one, Complex.star_def, map_add,
            map_mul] at h1_i
          simpa only [Fin.mk_one, Fin.isValue, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
            toEuclideanLin_one, hentry, hseq_neg 1, coeffPair_neg_coord, Complex.star_def]
            using h1_i
      · obtain ⟨hdet, _⟩ := cramerVec_symbolL_high_bound hκ hm hhet hc
          (two_le_abs_cast hn0 hn1 hnm1) (coeffPair η n)
        simp only [seq, hn0, hn1, hnm1, or_self, ↓reduceIte]
        exact toEuclideanLin_cramerVec hdet (coeffPair η n)

/-- Topological linear isomorphism `L_c[ω_c] : XcInfty κ m c ≃L[ℝ] YcInfty κ m c` above the speed
of sound. -/
def linLEquiv {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) :
    XcInfty κ m c ≃L[ℝ] YcInfty κ m c :=
  ContinuousLinearEquiv.ofBijective (linLRestr κ m c)
    (ker_linLRestr hκ hm hhet hc) (range_linLRestr hκ hm hhet hc)

@[simp]
theorem linLEquiv_apply {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (ψ : XcInfty κ m c) :
    linLEquiv hκ hm hhet hc ψ = linLRestr κ m c ψ := by
  rfl

theorem coe_linLEquiv_apply {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m) (hhet : 1 < 1 / m ∨ 1 < κ)
    (hc : speedOfSound κ (1 / m) < |c|) (ψ : XcInfty κ m c) :
    ((linLEquiv hκ hm hhet hc ψ : YcInfty κ m c) : SobolevPair 0) =
      linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ψ.1 := by
  rfl

@[simp]
theorem linL_coe_linLEquiv_symm {κ m c : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) (hc : speedOfSound κ (1 / m) < |c|) (η : YcInfty κ m c) :
    linL 0 2 (by norm_num) κ m c (criticalFreq κ m c)
        ((linLEquiv hκ hm hhet hc).symm η : SobolevPair 2) =
      η.1 := by
  have h := congrArg Subtype.val ((linLEquiv hκ hm hhet hc).apply_symm_apply η)
  rwa [coe_linLEquiv_apply] at h

/-- Wave-speed-uniform operator norm bound on the inverse `(linLEquiv hκ hm hhet hc).symm`. -/
theorem exists_opNorm_linLEquiv_symm_le {κ m : ℝ} (hκ : 0 < κ) (hm : 0 < m)
    (hhet : 1 < 1 / m ∨ 1 < κ) :
    ∃ C > 0, ∀ (c : ℝ) (hc : speedOfSound κ (1 / m) < |c|),
      ‖(linLEquiv hκ hm hhet hc).symm.toContinuousLinearMap‖ ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := coercive_coeff_bound hκ hm hhet
  refine ⟨C, hC_pos, fun c hc ↦ ContinuousLinearMap.opNorm_le_bound _ hC_pos.le fun η ↦ ?_⟩
  let ψ := (linLEquiv hκ hm hhet hc).symm η
  obtain ⟨hψ0, hψ1, hψ2⟩ := (mem_XcInfty_iff κ m c ψ.1).1 ψ.2
  obtain ⟨hη0, _, _⟩ := (mem_YcInfty_iff κ m c η.1).1 η.2
  have hL : linL 0 2 (by norm_num) κ m c (criticalFreq κ m c) ψ.1 = η.1 :=
    linL_coe_linLEquiv_symm hκ hm hhet hc η
  exact norm_le_of_forall_le
    (hC le_rfl (by norm_num) (by norm_num) (by norm_num) c hc ψ.1 η.1 hL hψ0 hψ1 hψ2
      (by rwa [pairInclusion_refl]))

end FunctionSpaces

end Papers.arxiv_2412_17733

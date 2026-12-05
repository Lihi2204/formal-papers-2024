module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Needham, Clayton Shonkwiler, "Geometric
   approaches to matrix normalization and graph balancing", arXiv:2405.06190,
   https://arxiv.org/abs/2405.06190, DOI: https://doi.org/10.1017/fms.2025.10105. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_06190/README.md.
-/

public import Papers.arxiv_2405_06190.Defs
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.SpecialUnitary
public import TauCeti.Geometry.Symplectic.Hamiltonian.EquivariantMomentMap.Linear
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Dual.Lemmas
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Henrici's Bound and the $\mathrm{SU}(d)$ Conjugation Momentum Map

This module formalizes §2.1 of Needham and Shonkwiler, *Geometric Approaches to Matrix
Normalization and Graph Balancing* (`arXiv:2405.06190`, `main.tex:203-248`), under standard Lean
axioms.

## Main declarations

* Henrici's normal-matrix approximation bound:
  `henrici_exists_normal_dist_le`, `henrici_dist_normal_le`.
* Canonical symplectic form on $\mathbb{C}^{d \times d}$:
  `matrixRealComplexEquiv`, `complexMatrixSymplecticForm`,
  `complexMatrixSymplecticForm_eq_stdSymplecticForm`, `complexMatrixSymplecticForm_apply`.
* Lie subgroup and Lie algebra structure of $\mathrm{SU}(d)$ and traceless Hermitian dual pairing:
  `suLieSubalgebra`, `suEmbeddedLieSubgroupData`, `suGroupLieAlgebraToMatrix`,
  `suGroupLieAlgebraToMatrix_mem_su`, `suGroupLieAlgebraToMatrix_bijective`,
  `tracelessHermitianSubmodule`, `su_tracelessHermitian_trace_im_eq_zero`,
  `tracelessHermitianLinearEquivSuDual`.
* Hamiltonian conjugation action and momentum map:
  `suConjDistribMulAction`, `complexMatrixSymplecticForm_su_invariant`,
  `suConjContMDiffSMul`, `su_conjugation_isEquivariantMomentMap`,
  `su_conjugation_fundamentalLinearMap_apply`, `su_conjugation_momentMap_eq_trace`,
  `su_conjugation_momentMap_eq_tracelessHermitian`.

## Source correspondence

* §2.1 (`prop:henrici bound`): `henrici_exists_normal_dist_le`, `henrici_dist_normal_le`.
* §2.1 (`prop:momentum_map`, `eqn:momentum_map`): `complexMatrixSymplecticForm`,
  `complexMatrixSymplecticForm_apply`, `tracelessHermitianLinearEquivSuDual`,
  `su_conjugation_isEquivariantMomentMap`, `su_conjugation_momentMap_eq_trace`,
  `su_conjugation_momentMap_eq_tracelessHermitian`.

## Formalization Notes

None in §2.1.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_06190

open Matrix
open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace Topology

/-! ### Henrici's Normal-Matrix Approximation Bound -/

section Henrici

open scoped Matrix.Norms.Frobenius

/-- **Henrici's closest-normal-matrix bound (witness form)**: for every complex $d \times d$
matrix $A$, taking a unitary Schur factor $U$ with $T = U^{\mathrm{H}} A U$ upper triangular and
$M = U \mathrm{diag}(T) U^{\mathrm{H}}$ yields a normal matrix $M$ satisfying
$\|A - M\|_{\mathrm{F}} \le \left(\frac{d^3 - d}{12} E(A)\right)^{1/4}$. -/
theorem henrici_exists_normal_dist_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ M ∈ normalMatrices d,
      ‖A - M‖ ≤ (((d : ℝ) ^ 3 - d) / 12 * nonNormalEnergy A) ^ (1 / 4 : ℝ) := by
  obtain ⟨U, hU, hT⟩ := Matrix.exists_mem_unitaryGroup_isUpperTriangular A
  let T : Matrix (Fin d) (Fin d) ℂ := star U * A * U
  let M : Matrix (Fin d) (Fin d) ℂ := U * Matrix.diagonal T.diag * star U
  have hM_norm : M ∈ normalMatrices d := by
    rw [mem_normalMatrices_iff,
      Matrix.isStarNormal_iff_exists_mem_unitaryGroup_eq_mul_diagonal_mul_star]
    exact ⟨U, hU, T.diag, rfl⟩
  have hU_mul : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  have hstarU_mem : star U ∈ unitaryGroup (Fin d) ℂ := Unitary.star_mem hU
  have hA_eq : A = U * T * star U := by
    calc A = (U * star U) * A * (U * star U) := by rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
      _ = U * (star U * A * U) * star U := by simp only [Matrix.mul_assoc]
  have hnorm_diff : ‖A - M‖ ^ 2 = A.normalityDepartureSq := by
    have hsub : A - M = (star U)ᴴ * (T - Matrix.diagonal T.diag) * star U := by
      rw [star_eq_conjTranspose, conjTranspose_conjTranspose, hA_eq]
      simp only [M, star_eq_conjTranspose, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub, Matrix.frobenius_norm_sq_conj_unitary (star U) _ hstarU_mem,
      Matrix.normalityDepartureSq_eq_sum_strictUpper hU hT,
      Matrix.frobenius_norm_sq_eq_sum_normSq]
    change ∑ i : Fin d, ∑ j : Fin d, Complex.normSq ((T - Matrix.diagonal T.diag) i j) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d ↦ p.1 < p.2), ‖T p.1 p.2‖ ^ 2
    rw [(Fintype.sum_prod_type (fun p : Fin d × Fin d ↦
      Complex.normSq ((T - Matrix.diagonal T.diag) p.1 p.2))).symm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hT' : T.IsUpperTriangular := hT
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, Matrix.sub_apply,
        Matrix.diagonal_apply_ne _ hlt.ne, sub_zero, Complex.normSq_eq_norm_sq]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd heq h.ne, heq, Matrix.sub_apply,
        Matrix.diagonal_apply_eq, Matrix.diag_apply, sub_self, Complex.normSq_zero]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt_of_gt hgt), Matrix.sub_apply,
        hT' hgt, Matrix.diagonal_apply_ne _ hgt.ne', sub_self, Complex.normSq_zero]
  have h12 := Matrix.twelve_mul_sq_normalityDepartureSq_le A
  rw [Fintype.card_fin, ← hnorm_diff, ← nonNormalEnergy_eq_norm_sq_selfCommutator] at h12
  have hpow4 : ‖A - M‖ ^ 4 ≤ ((d : ℝ) ^ 3 - d) / 12 * nonNormalEnergy A := by
    have hsq : (‖A - M‖ ^ 2) ^ 2 = ‖A - M‖ ^ 4 := by ring
    linarith
  have hdist : ‖A - M‖ ≤ (((d : ℝ) ^ 3 - d) / 12 * nonNormalEnergy A) ^ (1 / 4 : ℝ) := by
    have hlhs : ‖A - M‖ = (‖A - M‖ ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast ‖A - M‖ 4, ← Real.rpow_mul (norm_nonneg _)]
      norm_num
    rw [hlhs]
    exact Real.rpow_le_rpow (pow_nonneg (norm_nonneg _) 4) hpow4 (by norm_num)
  exact ⟨M, hM_norm, hdist⟩

/-- **Henrici's closest-normal-matrix bound**: for every $A \in \mathbb{C}^{d \times d}$,
$\inf_{M \in \mathcal{N}_d} \|A - M\|_{\mathrm{F}} \le
\left(\frac{d^3 - d}{12} E(A)\right)^{1/4}$. -/
theorem henrici_dist_normal_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) :
    Metric.infDist A (normalMatrices d) ≤
      (((d : ℝ) ^ 3 - d) / 12 * nonNormalEnergy A) ^ (1 / 4 : ℝ) := by
  obtain ⟨M, hM, hle⟩ := henrici_exists_normal_dist_le A
  exact (Metric.infDist_le_dist_of_mem hM).trans (by rwa [dist_eq_norm])

end Henrici

/-! ### Symplectic Structure and Algebraic $\mathrm{SU}(d)$ Action -/

section ComplexSymplectic

open scoped Matrix.Norms.Frobenius

/-- The canonical $\mathbb{R}$-linear equivalence between $d \times d$ complex matrices and pairs
of real and imaginary parts $M_d(\mathbb{R}) \times M_d(\mathbb{R})$. -/
def matrixRealComplexEquiv (d : ℕ) :
    Matrix (Fin d) (Fin d) ℂ ≃ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ where
  toFun A := (A.map Complex.re, A.map Complex.im)
  invFun p := p.1.map Complex.ofReal + Complex.I • p.2.map Complex.ofReal
  left_inv A := by ext i j; apply Complex.ext <;> simp
  right_inv p := by ext i j <;> simp
  map_add' A B := by ext i j <;> simp
  map_smul' r A := by ext i j <;> simp [Complex.real_smul]

/-- Evaluation of `matrixRealComplexEquiv` into real and imaginary part matrices. -/
@[simp]
theorem matrixRealComplexEquiv_apply (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    matrixRealComplexEquiv d A = (A.map Complex.re, A.map Complex.im) := by
  rfl

/-- Inverse evaluation of `matrixRealComplexEquiv` from real and imaginary part matrices. -/
@[simp]
theorem matrixRealComplexEquiv_symm_apply (d : ℕ)
    (p : Matrix (Fin d) (Fin d) ℝ × Matrix (Fin d) (Fin d) ℝ) :
    (matrixRealComplexEquiv d).symm p =
      p.1.map Complex.ofReal + Complex.I • p.2.map Complex.ofReal := by
  rfl

private theorem stdSymplecticForm_matrixRealComplexEquiv (d : ℕ)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    TauCeti.stdSymplecticForm (matrixRealComplexEquiv d X) (matrixRealComplexEquiv d Y) =
      ((Xᴴ * Y).trace).im := by
  rw [TauCeti.stdSymplecticForm_apply, matrixRealComplexEquiv_apply,
    matrixRealComplexEquiv_apply, Matrix.frobenius_real_inner_eq_sum_mul,
    Matrix.frobenius_real_inner_eq_sum_mul, ← Finset.sum_sub_distrib]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.im_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.map_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- The canonical symplectic form on $\mathbb{C}^{d \times d}$, transported from
`TauCeti.stdSymplecticForm` along `matrixRealComplexEquiv`. -/
def complexMatrixSymplecticForm (d : ℕ) :
    TauCeti.SymplecticForm (Matrix (Fin d) (Fin d) ℂ) where
  toBilinForm :=
    LinearMap.mk₂ ℝ
      (fun X Y ↦
        TauCeti.stdSymplecticForm (matrixRealComplexEquiv d X) (matrixRealComplexEquiv d Y))
      (fun X₁ X₂ Y ↦ by
        simp only [stdSymplecticForm_matrixRealComplexEquiv, Matrix.conjTranspose_add,
          Matrix.add_mul, Matrix.trace_add, Complex.add_im])
      (fun r X Y ↦ by
        simp only [stdSymplecticForm_matrixRealComplexEquiv]
        have hct : (r • X)ᴴ = r • Xᴴ := by
          ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
        rw [hct, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.real_smul,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero])
      (fun X Y₁ Y₂ ↦ by
        simp only [stdSymplecticForm_matrixRealComplexEquiv, Matrix.mul_add, Matrix.trace_add,
          Complex.add_im])
      (fun r X Y ↦ by
        simp only [stdSymplecticForm_matrixRealComplexEquiv, Matrix.mul_smul, Matrix.trace_smul,
          smul_eq_mul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, add_zero])
  isAlt X := by
    change TauCeti.stdSymplecticForm (matrixRealComplexEquiv d X)
      (matrixRealComplexEquiv d X) = 0
    rw [TauCeti.stdSymplecticForm_apply,
      real_inner_comm (matrixRealComplexEquiv d X).2 (matrixRealComplexEquiv d X).1, sub_self]
  nondegenerate := by
    refine (LinearMap.IsAlt.isRefl (B := _) fun X ↦ by
      change TauCeti.stdSymplecticForm (matrixRealComplexEquiv d X)
        (matrixRealComplexEquiv d X) = 0
      rw [TauCeti.stdSymplecticForm_apply,
        real_inner_comm (matrixRealComplexEquiv d X).2 (matrixRealComplexEquiv d X).1,
        sub_self]).nondegenerate_iff_separatingLeft.mpr ?_
    intro X hX
    have hnorm : ∀ Y : Matrix (Fin d) (Fin d) ℂ,
        TauCeti.stdSymplecticForm (matrixRealComplexEquiv d X)
          (matrixRealComplexEquiv d Y) = 0 := hX
    have hself := hnorm (Complex.I • X)
    rw [stdSymplecticForm_matrixRealComplexEquiv] at hself
    have him : ((Xᴴ * (Complex.I • X)).trace).im = ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2 := by
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_im,
        Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_add]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Matrix.conjTranspose_apply, RCLike.star_def, Complex.conj_mul',
        ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [him] at hself
    have hzero : ∀ i j : Fin d, ‖X i j‖ ^ 2 = 0 := fun i j ↦
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ sq_nonneg _)).mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
          Finset.sum_nonneg fun l _ ↦ sq_nonneg _)).mp hself i (Finset.mem_univ i))
        j (Finset.mem_univ j)
    ext i j
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero i j))

/-- Identification of `complexMatrixSymplecticForm` with `TauCeti.stdSymplecticForm` via
`matrixRealComplexEquiv`. -/
theorem complexMatrixSymplecticForm_eq_stdSymplecticForm (d : ℕ)
    (X Y : Matrix (Fin d) (Fin d) ℂ) :
    complexMatrixSymplecticForm d X Y =
      TauCeti.stdSymplecticForm (matrixRealComplexEquiv d X) (matrixRealComplexEquiv d Y) := by
  rfl

/-- Explicit imaginary-trace formula for `complexMatrixSymplecticForm`:
$\omega(X, Y) = \mathrm{Im}\,\mathrm{tr}(X^{\mathrm{H}} Y)$. -/
@[simp]
theorem complexMatrixSymplecticForm_apply (d : ℕ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    complexMatrixSymplecticForm d X Y = ((Xᴴ * Y).trace).im := by
  exact stdSymplecticForm_matrixRealComplexEquiv d X Y

end ComplexSymplectic

section TracelessHermitianPairing

/-- The real vector space $\mathscr{H}_0(d)$ of $d \times d$ traceless Hermitian matrices. -/
def tracelessHermitianSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℂ) where
  carrier := {Y | Y.IsHermitian ∧ Y.trace = 0}
  zero_mem' := ⟨Matrix.isHermitian_zero, Matrix.trace_zero (Fin d) ℂ⟩
  add_mem' ha hb := ⟨ha.1.add hb.1, by rw [Matrix.trace_add, ha.2, hb.2, add_zero]⟩
  smul_mem' r Y hY := by
    refine ⟨?_, by rw [Matrix.trace_smul, hY.2, smul_zero]⟩
    rw [Matrix.IsHermitian]
    have hct : (r • Y)ᴴ = r • Yᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply, Complex.real_smul]
    rw [hct, hY.1.eq]

/-- Membership in `tracelessHermitianSubmodule` means Hermitian and traceless. -/
@[simp]
theorem mem_tracelessHermitianSubmodule_iff {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℂ} :
    Y ∈ tracelessHermitianSubmodule d ↔ Y.IsHermitian ∧ Y.trace = 0 := by
  rfl

/-- For skew-Hermitian $X$ and Hermitian $Y$, the complex number $\frac{i}{2}\mathrm{tr}(XY)$ is
purely real. -/
theorem su_tracelessHermitian_trace_im_eq_zero {d : ℕ}
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hX : Xᴴ = -X) (hY : Y.IsHermitian) :
    ((Complex.I / 2) * (X * Y).trace).im = 0 := by
  have hconj : star (X * Y).trace = -(X * Y).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hY.eq, hX, Matrix.mul_neg,
      Matrix.trace_neg, Matrix.trace_mul_comm]
  have hre : (X * Y).trace.re = 0 := by
    have h := congrArg Complex.re hconj
    rw [RCLike.star_def, Complex.conj_re, Complex.neg_re] at h
    linarith
  rw [Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.I_re, Complex.I_im, hre]
  ring

private def tracelessHermitianLinearEquivDualOfBijective (d : ℕ)
    {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤]
    (toMat : 𝔤 →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ)
    (hsu : ∀ ξ, (toMat ξ)ᴴ = -toMat ξ ∧ (toMat ξ).trace = 0)
    (hinj_toMat : Function.Injective toMat)
    (hsurj_toMat :
      ∀ X : Matrix (Fin d) (Fin d) ℂ, Xᴴ = -X → X.trace = 0 → ∃ ξ, toMat ξ = X) :
    tracelessHermitianSubmodule d ≃ₗ[ℝ] Module.Dual ℝ 𝔤 :=
  let pairMap : tracelessHermitianSubmodule d →ₗ[ℝ] Module.Dual ℝ 𝔤 :=
    { toFun := fun Y ↦
        { toFun := fun ξ ↦ ((Complex.I / 2) * (toMat ξ * Y.1).trace).re
          map_add' := fun ξ₁ ξ₂ ↦ by
            rw [map_add, Matrix.add_mul, Matrix.trace_add, mul_add, Complex.add_re]
          map_smul' := fun r ξ ↦ by
            rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, RingHom.id_apply, smul_eq_mul,
              Complex.real_smul, mul_left_comm, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero] }
      map_add' := fun Y₁ Y₂ ↦ by
        ext ξ
        change ((Complex.I / 2) * (toMat ξ * (Y₁.1 + Y₂.1)).trace).re = _
        rw [Matrix.mul_add, Matrix.trace_add, mul_add, Complex.add_re]
        rfl
      map_smul' := fun r Y ↦ by
        ext ξ
        change ((Complex.I / 2) * (toMat ξ * (r • Y.1)).trace).re = _
        rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, mul_left_comm, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rfl }
  LinearEquiv.ofBijective pairMap <| by
    have hinj : Function.Injective pairMap := by
      intro Y₁ Y₂ hY
      apply Subtype.ext
      rw [← sub_eq_zero]
      let Y := Y₁ - Y₂
      have hpair0 : pairMap Y = 0 := by rw [map_sub, hY, sub_self]
      have hIY_skew : (Complex.I • Y.1)ᴴ = -(Complex.I • Y.1) := by
        have hct : (Complex.I • Y.1)ᴴ = (-Complex.I) • Y.1ᴴ := by
          ext i j; simp [Matrix.conjTranspose_apply]
        rw [hct, Y.2.1.eq, neg_smul]
      have hIY_tr : (Complex.I • Y.1).trace = 0 := by
        rw [Matrix.trace_smul, Y.2.2, smul_zero]
      obtain ⟨ξ, hξ⟩ := hsurj_toMat (Complex.I • Y.1) hIY_skew hIY_tr
      have heval : ((Complex.I / 2) * (toMat ξ * Y.1).trace).re = 0 :=
        DFunLike.congr_fun hpair0 ξ
      rw [hξ, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, ← mul_assoc,
        show Complex.I / 2 * Complex.I = (-1 / 2 : ℂ) by
          rw [div_mul_eq_mul_div, Complex.I_mul_I]] at heval
      nth_rw 1 [← Y.2.1.eq] at heval
      have htr_re : (Y.1ᴴ * Y.1).trace.re = ∑ i : Fin d, ∑ j : Fin d, ‖Y.1 j i‖ ^ 2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          RCLike.star_def, Complex.conj_mul', Complex.re_sum, ← Complex.ofReal_pow,
          Complex.ofReal_re]
      have hsum0 : ∑ i : Fin d, ∑ j : Fin d, ‖Y.1 j i‖ ^ 2 = 0 := by
        rw [Complex.mul_re, show (-1 / 2 : ℂ).re = -1 / 2 by norm_num,
          show (-1 / 2 : ℂ).im = 0 by norm_num, zero_mul, sub_zero, htr_re] at heval
        linarith
      ext i j
      have hij : ‖Y.1 i j‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp
          ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 j (Finset.mem_univ j))
          i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hij)
    let toSuMap : 𝔤 →ₗ[ℝ] tracelessHermitianSubmodule d :=
      { toFun := fun ξ ↦ ⟨(-Complex.I) • toMat ξ, by
          have h := hsu ξ
          refine ⟨?_, by rw [Matrix.trace_smul, h.2, smul_zero]⟩
          rw [Matrix.IsHermitian]
          have hct : ((-Complex.I) • toMat ξ)ᴴ = Complex.I • (toMat ξ)ᴴ := by
            ext i j; simp [Matrix.conjTranspose_apply]
          rw [hct, h.1, smul_neg, neg_smul]⟩
        map_add' := fun ξ₁ ξ₂ ↦ Subtype.ext (by
          change (-Complex.I) • toMat (ξ₁ + ξ₂) =
            (-Complex.I) • toMat ξ₁ + (-Complex.I) • toMat ξ₂
          rw [map_add, smul_add])
        map_smul' := fun r ξ ↦ Subtype.ext (by
          change (-Complex.I) • toMat (r • ξ) = r • ((-Complex.I) • toMat ξ)
          rw [map_smul, smul_comm]) }
    have hequiv_su : 𝔤 ≃ₗ[ℝ] tracelessHermitianSubmodule d :=
      LinearEquiv.ofBijective toSuMap
        ⟨fun ξ₁ ξ₂ h ↦ by
          have h1 : Complex.I • ((-Complex.I) • toMat ξ₁) =
              Complex.I • ((-Complex.I) • toMat ξ₂) :=
            congrArg (fun Y : tracelessHermitianSubmodule d ↦ Complex.I • Y.1) h
          rw [smul_smul, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul, one_smul] at h1
          exact hinj_toMat h1,
        fun Y ↦ by
          have hskew : (Complex.I • Y.1)ᴴ = -(Complex.I • Y.1) := by
            have hct : (Complex.I • Y.1)ᴴ = (-Complex.I) • Y.1ᴴ := by
              ext i j; simp [Matrix.conjTranspose_apply]
            rw [hct, Y.2.1.eq, neg_smul]
          have htr : (Complex.I • Y.1).trace = 0 := by
            rw [Matrix.trace_smul, Y.2.2, smul_zero]
          obtain ⟨ξ, hξ⟩ := hsurj_toMat (Complex.I • Y.1) hskew htr
          refine ⟨ξ, Subtype.ext ?_⟩
          change (-Complex.I) • toMat ξ = Y.1
          rw [hξ, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]⟩
    have hfin_g : FiniteDimensional ℝ 𝔤 := Module.Finite.equiv hequiv_su.symm
    have hrank :
        Module.finrank ℝ (tracelessHermitianSubmodule d) = Module.finrank ℝ (Module.Dual ℝ 𝔤) := by
      rw [← hequiv_su.finrank_eq, Subspace.dual_finrank_eq]
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hinj⟩

/-- Conjugation action of $\mathrm{SU}(d)$ on $M_d(\mathbb{C})$:
$g \cdot A = g A g^{-1}$. Registered only as a `local instance` where needed. -/
@[expose, instance_reducible]
def suConjDistribMulAction (d : ℕ) :
    DistribMulAction (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) where
  smul g A :=
    ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
      (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
  one_smul A := by
    change ((1 : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((1⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) = A
    simp
  mul_smul g h A := by
    change (((g * h : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) * A *
        ((((g * h)⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) =
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) *
        (((h : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
          (((h⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ)) *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, _root_.mul_inv_rev, Units.val_mul,
      Matrix.mul_assoc]
  smul_zero g := by
    change ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * 0 *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) = 0
    simp
  smul_add g A B := by
    change ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * (A + B) *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) =
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) +
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * B *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ)
    simp [Matrix.mul_add, Matrix.add_mul]

/-- Formula for the $\mathrm{SU}(d)$ conjugation action. -/
@[simp]
theorem suConjDistribMulAction_smul (d : ℕ) (g : TauCeti.GLSpecialUnitary (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    let _ := suConjDistribMulAction d
    g • A =
      ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) := by
  rfl

/-- Real scalar multiplication commutes with $\mathrm{SU}(d)$ conjugation. -/
theorem suConjSMulCommClass (d : ℕ) :
    let _ := suConjDistribMulAction d
    SMulCommClass (TauCeti.GLSpecialUnitary (Fin d) ℂ) ℝ (Matrix (Fin d) (Fin d) ℂ) := by
  let _ := suConjDistribMulAction d
  exact ⟨fun g r A ↦ by simp only [suConjDistribMulAction_smul, Matrix.mul_smul, Matrix.smul_mul]⟩

/-- The conjugation action of $\mathrm{SU}(d)$ preserves `complexMatrixSymplecticForm`. -/
theorem complexMatrixSymplecticForm_su_invariant (d : ℕ)
    (g : TauCeti.GLSpecialUnitary (Fin d) ℂ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    let _ := suConjDistribMulAction d
    complexMatrixSymplecticForm d (g • X) (g • Y) = complexMatrixSymplecticForm d X Y := by
  let _ := suConjDistribMulAction d
  dsimp only
  simp only [complexMatrixSymplecticForm_apply, suConjDistribMulAction_smul]
  let U : Matrix (Fin d) (Fin d) ℂ := ((g : GL (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ)
  have hU_mem : U ∈ unitaryGroup (Fin d) ℂ :=
    Matrix.specialUnitaryGroup_le_unitaryGroup
      (TauCeti.GLSpecialUnitary.mem_iff_mem_specialUnitaryGroup.mp g.2)
  have hUU : Uᴴ * U = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU_mem
  have hUU' : U * Uᴴ = 1 := by
    simpa only [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU_mem
  have hU_inv :
      (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) = Uᴴ := by
    have hinv_mul :
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
          Matrix (Fin d) (Fin d) ℂ) * U = 1 := by
      change (((g⁻¹ * g : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
        Matrix (Fin d) (Fin d) ℂ) = 1
      simp
    calc (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : GL (Fin d) ℂ) :
            Matrix (Fin d) (Fin d) ℂ)
        = _ * (U * Uᴴ) := by rw [hUU', Matrix.mul_one]
      _ = (_ * U) * Uᴴ := by rw [Matrix.mul_assoc]
      _ = Uᴴ := by rw [hinv_mul, Matrix.one_mul]
  have hprod : (U * X * Uᴴ)ᴴ * (U * Y * Uᴴ) = U * (Xᴴ * Y) * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hUU, Matrix.one_mul]
  rw [hU_inv, hprod, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]

end TracelessHermitianPairing

/-! ### Lie Subgroup Structure and Hamiltonian Momentum Map of $\mathrm{SU}(d)$ -/

section SmoothConjugation

open Manifold
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] Matrix.linftyOpTopologicalSpace Matrix.linftyOpContinuousStar
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

local instance instT2SpaceUnitsMatrixSU (d : ℕ) : T2Space (Matrix (Fin d) (Fin d) ℂ)ˣ :=
  (𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)).t2Space_of_lieGroup ∞

/-- The Lie subalgebra of $\mathrm{GL}_d(\mathbb{C})$ corresponding to $\mathrm{SU}(d)$. -/
def suLieSubalgebra (d : ℕ) :
    LieSubalgebra ℝ
      (LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ)ˣ) :=
  TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
    (TauCeti.GLSpecialUnitary (Fin d) ℂ : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ)

local instance instFinDimSuLieSubalgebra (d : ℕ) :
    FiniteDimensional ℝ (suLieSubalgebra d).toSubmodule :=
  TauCeti.Lie.finiteDimensional_lieSubalgebraOfSubgroup _

local instance instCompleteSpaceSuLieSubalgebra (d : ℕ) :
    CompleteSpace (suLieSubalgebra d).toSubmodule :=
  FiniteDimensional.completeSpace ℝ _

/-- Closed-subgroup Lie structure on $\mathrm{SU}(d) \subset \mathrm{GL}_d(\mathbb{C})$. -/
def suEmbeddedLieSubgroupData (d : ℕ) :
    TauCeti.Lie.EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ : Subgroup (Matrix (Fin d) (Fin d) ℂ)ˣ)
      (suLieSubalgebra d).toSubmodule :=
  TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed
    (I := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ))
    (TauCeti.isClosed_GLSpecialUnitary (Fin d) ℂ)

/-- Local charted-space structure on $\mathrm{SU}(d)$ induced by `suEmbeddedLieSubgroupData`. -/
local instance instChartedSpaceSU (d : ℕ) :
    ChartedSpace (suLieSubalgebra d).toSubmodule (TauCeti.GLSpecialUnitary (Fin d) ℂ) :=
  (suEmbeddedLieSubgroupData d).chartedSpace

local instance instLieGroupSU (d : ℕ) :
    LieGroup 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) ∞ (TauCeti.GLSpecialUnitary (Fin d) ℂ) :=
  (suEmbeddedLieSubgroupData d).lieGroup

local instance instLieGroupMinSmoothSU (d : ℕ) :
    LieGroup 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) (minSmoothness ℝ 3)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) :=
  LieGroup.of_le (m := minSmoothness ℝ 3) (n := ∞)
    (by simp [minSmoothness_of_isRCLikeNormedField])

/-- Local distributive action of $\mathrm{SU}(d)$ on $M_d(\mathbb{C})$ by conjugation. -/
local instance instDistribMulActionSU (d : ℕ) :
    DistribMulAction (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) :=
  suConjDistribMulAction d

/-- Local multiplicative action of $\mathrm{SU}(d)$ on $M_d(\mathbb{C})$ by conjugation. -/
local instance instMulActionSU (d : ℕ) :
    MulAction (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) :=
  (suConjDistribMulAction d).toMulAction

local instance instSMulCommClassSU (d : ℕ) :
    SMulCommClass (TauCeti.GLSpecialUnitary (Fin d) ℂ) ℝ (Matrix (Fin d) (Fin d) ℂ) :=
  suConjSMulCommClass d

/-- Matrix coordinates of an element of the tangent Lie algebra of $\mathrm{SU}(d)$ in
$M_d(\mathbb{C})$. -/
def suGroupLieAlgebraToMatrix (d : ℕ) :
    GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℂ :=
  (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).toLinearMap.comp
    ((suEmbeddedLieSubgroupData d).lieMapSubtypeVal.toLinearMap.comp
      (leftInvariantDerivationLieEquivGroupLieAlgebra
        (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
        (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
        BoundarylessManifold.isInteriorPoint).symm.toLinearMap)

/-- Unfolded evaluation formula for `suGroupLieAlgebraToMatrix`. -/
theorem suGroupLieAlgebraToMatrix_apply (d : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ)) :
    suGroupLieAlgebraToMatrix d ξ =
      TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)
        ((suEmbeddedLieSubgroupData d).lieMapSubtypeVal
          ((leftInvariantDerivationLieEquivGroupLieAlgebra
            (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
            (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
            BoundarylessManifold.isInteriorPoint).symm ξ)) := by
  rfl

/-- Every Lie algebra element of $\mathrm{SU}(d)$ maps into $\mathfrak{su}(d)$: skew-Hermitian
and traceless matrices. -/
theorem suGroupLieAlgebraToMatrix_mem_su (d : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ)) :
    (suGroupLieAlgebraToMatrix d ξ)ᴴ = -suGroupLieAlgebraToMatrix d ξ ∧
      (suGroupLieAlgebraToMatrix d ξ).trace = 0 := by
  let X_deriv := (leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
    (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
    BoundarylessManifold.isInteriorPoint).symm ξ
  have hmem := (suEmbeddedLieSubgroupData d).lieMapSubtypeVal_mem_lieSubalgebraOfSubgroup X_deriv
  change (suEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv ∈ suLieSubalgebra d at hmem
  rw [← (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).symm_apply_apply
    ((suEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv)] at hmem
  exact (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff
    (suGroupLieAlgebraToMatrix d ξ)).mp hmem

/-- `suGroupLieAlgebraToMatrix` is injective and surjects onto the traceless skew-Hermitian
matrices $\mathfrak{su}(d)$. -/
theorem suGroupLieAlgebraToMatrix_bijective (d : ℕ) :
    Function.Injective (suGroupLieAlgebraToMatrix d) ∧
      ∀ X : Matrix (Fin d) (Fin d) ℂ, Xᴴ = -X → X.trace = 0 →
        ∃ ξ, suGroupLieAlgebraToMatrix d ξ = X := by
  constructor
  · have hinj1 := (TauCeti.Lie.unitsLieAlgebraLieEquiv
      (R := Matrix (Fin d) (Fin d) ℂ)).injective
    have hinj2 := (suEmbeddedLieSubgroupData d).injective_lieMapSubtypeVal
    have hinj3 := (leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
      (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
      BoundarylessManifold.isInteriorPoint).symm.injective
    exact hinj1.comp (hinj2.comp hinj3)
  · intro X hXh hXtr
    have hmem : (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).symm X ∈
        suLieSubalgebra d :=
      (TauCeti.Lie.unitsLieAlgebraLieEquiv_symm_mem_GLSpecialUnitary_lieSubalgebra_iff X).mpr
        ⟨hXh, hXtr⟩
    rw [suLieSubalgebra, ← (suEmbeddedLieSubgroupData d).range_lieMapSubtypeVal_eq] at hmem
    obtain ⟨X_deriv, hX_deriv⟩ := hmem
    have hX_deriv' : (suEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv =
        (TauCeti.Lie.unitsLieAlgebraLieEquiv (R := Matrix (Fin d) (Fin d) ℂ)).symm X :=
      hX_deriv
    refine ⟨leftInvariantDerivationLieEquivGroupLieAlgebra
      (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
      (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
      BoundarylessManifold.isInteriorPoint X_deriv, ?_⟩
    rw [suGroupLieAlgebraToMatrix_apply, LieEquiv.symm_apply_apply, hX_deriv',
      LieEquiv.apply_symm_apply]

/-- The $\mathbb{R}$-linear isomorphism $\mathscr{H}_0(d) \xrightarrow{\sim} \mathfrak{su}(d)^\ast$
given by $Y \mapsto \left(\xi \mapsto \mathrm{Re}\left(\frac{i}{2}\mathrm{tr}(X_\xi Y)\right)
\right)$. -/
def tracelessHermitianLinearEquivSuDual (d : ℕ) :
    tracelessHermitianSubmodule d ≃ₗ[ℝ]
      Module.Dual ℝ
        (GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
          (TauCeti.GLSpecialUnitary (Fin d) ℂ)) :=
  tracelessHermitianLinearEquivDualOfBijective d
    (suGroupLieAlgebraToMatrix d)
    (suGroupLieAlgebraToMatrix_mem_su d)
    (suGroupLieAlgebraToMatrix_bijective d).1
    (suGroupLieAlgebraToMatrix_bijective d).2

/-- Evaluation formula for `tracelessHermitianLinearEquivSuDual`. -/
@[simp]
theorem tracelessHermitianLinearEquivSuDual_apply (d : ℕ)
    (Y : tracelessHermitianSubmodule d)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ)) :
    tracelessHermitianLinearEquivSuDual d Y ξ =
      ((Complex.I / 2) * (suGroupLieAlgebraToMatrix d ξ * Y.1).trace).re := by
  rfl

/-- Smoothness of the conjugation action of $\mathrm{SU}(d)$ on $M_d(\mathbb{C})$. -/
theorem suConjContMDiffSMul (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) where
  contMDiff_smul := by
    let mulCLM : Matrix (Fin d) (Fin d) ℂ →L[ℝ] Matrix (Fin d) (Fin d) ℂ →L[ℝ]
        Matrix (Fin d) (Fin d) ℂ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ LinearMap.toContinuousLinearMap
            { toFun := fun B ↦ A * B
              map_add' := Matrix.mul_add A
              map_smul' := fun r B ↦ by simp }
          map_add' := fun A₁ A₂ ↦ by ext B i j; simp [Matrix.add_mul]
          map_smul' := fun r A ↦ by ext B i j; simp }
    have hval : ContMDiff 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
        (fun g : TauCeti.GLSpecialUnitary (Fin d) ℂ ↦
          ((g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)) :=
      Units.contMDiff_val.comp (suEmbeddedLieSubgroupData d).contMDiff_subtypeVal
    have hinv : ContMDiff 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
        (fun g : TauCeti.GLSpecialUnitary (Fin d) ℂ ↦
          (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
            Matrix (Fin d) (Fin d) ℂ)) :=
      hval.comp contMDiff_id.inv
    have hleft : ContMDiff (𝓘(ℝ, (suLieSubalgebra d).toSubmodule).prod
        𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
        (fun p : TauCeti.GLSpecialUnitary (Fin d) ℂ × Matrix (Fin d) (Fin d) ℂ ↦
          ((p.1 : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) * p.2) :=
      (mulCLM.contDiff.contMDiff.comp (hval.comp contMDiff_fst)).clm_apply contMDiff_snd
    exact (mulCLM.contDiff.contMDiff.comp hleft).clm_apply (hinv.comp contMDiff_fst)

local instance instContMDiffSMulInftySU (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) :=
  suConjContMDiffSMul d

/-- Smoothness of the conjugation action of $\mathrm{SU}(d)$ on $M_d(\mathbb{C})$ using the
topology induced directly from `Matrix.linftyOpNormedAddCommGroup` (as used by `constSmooth`). -/
theorem suConjContMDiffSMul_normedTop (d : ℕ) :
    @ContMDiffSMul ℝ _ (suLieSubalgebra d).toSubmodule _ _ _ _
      𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (Matrix (Fin d) (Fin d) ℂ) Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) _ (suEmbeddedLieSubgroupData d).chartedSpace
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@chartedSpaceSelf _
        Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
      (suConjDistribMulAction d).toSMul := by
  exact suConjContMDiffSMul d

local instance instContMDiffSMulNormedTopSU (d : ℕ) :
    @ContMDiffSMul ℝ _ (suLieSubalgebra d).toSubmodule _ _ _ _
      𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (Matrix (Fin d) (Fin d) ℂ) Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
      𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) ∞
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) _ (suEmbeddedLieSubgroupData d).chartedSpace
      (Matrix (Fin d) (Fin d) ℂ)
      Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace
      (@chartedSpaceSelf _
        Matrix.linftyOpNormedAddCommGroup.toUniformSpace.toTopologicalSpace)
      (suConjDistribMulAction d).toSMul :=
  suConjContMDiffSMul_normedTop d

/-- $C^1$-smoothness of the conjugation action of $\mathrm{SU}(d)$ on $M_d(\mathbb{C})$. -/
theorem suConjContMDiffSMulOne (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) 1
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) := by
  exact ContMDiffSMul.of_le (M := Matrix (Fin d) (Fin d) ℂ) ENat.LEInfty.out

local instance instContMDiffSMulOneSU (d : ℕ) :
    ContMDiffSMul 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ) 1
      (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) :=
  suConjContMDiffSMulOne d

/-- **Equivariant momentum map for $\mathrm{SU}(d)$ conjugation**:
the conjugation action of $\mathrm{SU}(d)$ on $\mathbb{C}^{d \times d}$ is Hamiltonian with
coadjoint-equivariant quadratic moment map `linearActionMomentMap`. -/
theorem su_conjugation_isEquivariantMomentMap (d : ℕ) :
    (complexMatrixSymplecticForm d).constSmooth.IsEquivariantMomentMap
      (TauCeti.SymplecticForm.linearActionMomentMap
        𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        (TauCeti.GLSpecialUnitary (Fin d) ℂ)
        (complexMatrixSymplecticForm d)) := by
  exact (complexMatrixSymplecticForm d).isEquivariantMomentMap_linearActionMomentMap
    (complexMatrixSymplecticForm_su_invariant d)

private theorem coe_lieExp_smul_val {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [FiniteDimensional ℝ R] {K : Subgroup Rˣ} {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    (d : TauCeti.Lie.EmbeddedLieSubgroupData (modelWithCornersSelf ℝ R) K E') :
    let _ := d.chartedSpace
    let _ := d.lieGroup
    ∀ (X : LeftInvariantDerivation (modelWithCornersSelf ℝ E') K) (t : ℝ),
      (((lieExp (t • X) : K) : Rˣ) : R) =
        NormedSpace.exp (t • unitsLieAlgebraEquiv (d.lieMapSubtypeVal X)) := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  dsimp only
  intro X t
  have h := d.coe_lieExp_smul X t
  dsimp only at h
  have hsub := d.subtypeVal_apply (lieExp (t • X))
  dsimp only at hsub
  rw [hsub] at h
  exact h

private theorem su_coe_lieExp_smul (d : ℕ)
    (X : LeftInvariantDerivation 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ)) (t : ℝ) :
    (((lieExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)) (t • X) :
        TauCeti.GLSpecialUnitary (Fin d) ℂ) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
        Matrix (Fin d) (Fin d) ℂ) =
      NormedSpace.exp (t • unitsLieAlgebraEquiv
        ((suEmbeddedLieSubgroupData d).lieMapSubtypeVal X)) :=
  coe_lieExp_smul_val (suEmbeddedLieSubgroupData d) X t

private lemma suConj_smul_eq (d : ℕ) (g : TauCeti.GLSpecialUnitary (Fin d) ℂ)
    (A : Matrix (Fin d) (Fin d) ℂ) :
    g • A =
      ((g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ) * A *
        (((g⁻¹ : TauCeti.GLSpecialUnitary (Fin d) ℂ) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
          Matrix (Fin d) (Fin d) ℂ) :=
  rfl

/-- The infinitesimal generator of the $\mathrm{SU}(d)$ conjugation action on
$M_d(\mathbb{C})$ at $\xi \in \mathfrak{su}(d)$ is the commutator $A \mapsto [X, A]$. -/
theorem su_conjugation_fundamentalLinearMap_apply (d : ℕ)
    (ξ : GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
      (TauCeti.GLSpecialUnitary (Fin d) ℂ))
    (A : Matrix (Fin d) (Fin d) ℂ) :
    TauCeti.fundamentalLinearMap 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) ξ A =
      suGroupLieAlgebraToMatrix d ξ * A - A * suGroupLieAlgebraToMatrix d ξ := by
  let horbit : HasMFDerivAt 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
      (fun g : TauCeti.GLSpecialUnitary (Fin d) ℂ ↦ g • A) 1
      (mfderiv 𝓘(ℝ, (suLieSubalgebra d).toSubmodule) 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)
        (fun g : TauCeti.GLSpecialUnitary (Fin d) ℂ ↦ g • A) 1) :=
    ((ContMDiffSMul.contMDiff_smul_const
      (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
      (I' := 𝓘(ℝ, Matrix (Fin d) (Fin d) ℂ)) (n := 1) A).mdifferentiableAt
      one_ne_zero).hasMFDerivAt
  have hd1 := horbit.hasDerivAt_comp_mulInvariantExp_smul_zero ξ
  have hderiv1 : HasDerivAt
      (fun t : ℝ ↦ (mulInvariantExp
        (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
        (G := TauCeti.GLSpecialUnitary (Fin d) ℂ) (t • ξ)) • A)
      (TauCeti.fundamentalLinearMap 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        (TauCeti.GLSpecialUnitary (Fin d) ℂ) (Matrix (Fin d) (Fin d) ℂ) ξ A) 0 := by
    refine hd1.congr_deriv ?_
    rw [TauCeti.fundamentalLinearMap_apply, mvfderiv_apply_eq_mfderiv_apply]
    rfl
  let e := leftInvariantDerivationLieEquivGroupLieAlgebra
    (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
    (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
    BoundarylessManifold.isInteriorPoint
  let X_deriv := e.symm ξ
  let X : Matrix (Fin d) (Fin d) ℂ := suGroupLieAlgebraToMatrix d ξ
  have hX_eq : X = unitsLieAlgebraEquiv
      ((suEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv) := by
    rw [← TauCeti.Lie.unitsLieAlgebraLieEquiv_apply]
    rfl
  have hcurve :
      (fun t : ℝ ↦ (mulInvariantExp
        (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
        (G := TauCeti.GLSpecialUnitary (Fin d) ℂ) (t • ξ)) • A) =
      fun t : ℝ ↦ NormedSpace.exp (t • X) * A * NormedSpace.exp (t • (-X)) := by
    funext t
    have hexp_pos :
        mulInvariantExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
          (G := TauCeti.GLSpecialUnitary (Fin d) ℂ) (t • ξ) =
        lieExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)) (t • X_deriv) := by
      have hback : leftInvariantDerivationEquivGroupLieAlgebra
          (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule))
          (G := TauCeti.GLSpecialUnitary (Fin d) ℂ)
          BoundarylessManifold.isInteriorPoint X_deriv = ξ := by
        rw [← leftInvariantDerivationLieEquivGroupLieAlgebra_apply]
        exact e.apply_symm_apply ξ
      rw [lieExp_eq_mulInvariantExp, map_smul, hback]
    have hinv_exp :
        (lieExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)) (t • X_deriv))⁻¹ =
        lieExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)) ((-t) • X_deriv) := by
      rw [neg_smul, lieExp_neg]
    have hcoe_pos :
        (((lieExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)) (t • X_deriv) :
          TauCeti.GLSpecialUnitary (Fin d) ℂ) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
          Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • X) := by
      rw [hX_eq]
      exact su_coe_lieExp_smul d X_deriv t
    have hcoe_neg :
        ((((lieExp (I := 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)) (t • X_deriv))⁻¹ :
          TauCeti.GLSpecialUnitary (Fin d) ℂ) : (Matrix (Fin d) (Fin d) ℂ)ˣ) :
          Matrix (Fin d) (Fin d) ℂ) = NormedSpace.exp (t • (-X)) := by
      have hsc : (-t) • unitsLieAlgebraEquiv
          ((suEmbeddedLieSubgroupData d).lieMapSubtypeVal X_deriv) = t • (-X) := by
        rw [← hX_eq, neg_smul, smul_neg]
      exact (congrArg (fun g : TauCeti.GLSpecialUnitary (Fin d) ℂ ↦
        ((g : (Matrix (Fin d) (Fin d) ℂ)ˣ) : Matrix (Fin d) (Fin d) ℂ)) hinv_exp).trans
        ((su_coe_lieExp_smul d X_deriv (-t)).trans (congrArg NormedSpace.exp hsc))
    exact (congrArg (· • A) hexp_pos).trans
      ((suConj_smul_eq d _ A).trans (congrArg₂ (fun U V ↦ U * A * V) hcoe_pos hcoe_neg))
  have hd2 := (TauCeti.hasDerivAt_exp_mul_const_mul_exp_neg X A).congr_of_eventuallyEq
    (Filter.Eventually.of_forall (congrFun hcurve))
  exact hderiv1.unique hd2

/-- **Trace-pairing identification of the momentum map**: under the identification
$\mathfrak{su}(d)^\ast \simeq \mathscr{H}_0(d)$ given by
$Y \mapsto \left(X \mapsto \frac{i}{2}\mathrm{tr}(XY)\right)$, the quadratic moment map satisfies
$\mu(A)(\xi) = \mathrm{Re}\left(\frac{i}{2}\,
  \mathrm{tr}\!\big(X(A A^{\mathrm{H}} - A^{\mathrm{H}} A)\big)\right)$,
and $E(A) = \|A A^{\mathrm{H}} - A^{\mathrm{H}} A\|_{\mathrm{F}}^2$ with
$A A^{\mathrm{H}} - A^{\mathrm{H}} A \in \mathscr{H}_0(d)$. -/
theorem su_conjugation_momentMap_eq_trace (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (∀ ξ : GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        (TauCeti.GLSpecialUnitary (Fin d) ℂ),
      TauCeti.SymplecticForm.linearActionMomentMap
        𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
        (TauCeti.GLSpecialUnitary (Fin d) ℂ)
        (complexMatrixSymplecticForm d) A ξ =
      ((Complex.I / 2) *
        (suGroupLieAlgebraToMatrix d ξ * (A * Aᴴ - Aᴴ * A)).trace).re) ∧
    (A * Aᴴ - Aᴴ * A).IsHermitian ∧
    (A * Aᴴ - Aᴴ * A).trace = 0 ∧
    (let _ : NormedRing (Matrix (Fin d) (Fin d) ℂ) := Matrix.frobeniusNormedRing;
      nonNormalEnergy A = ‖A * Aᴴ - Aᴴ * A‖ ^ 2) := by
  refine ⟨fun ξ ↦ ?_, ?_, ?_, nonNormalEnergy_def A⟩
  · rw [TauCeti.SymplecticForm.linearActionMomentMap_apply,
      su_conjugation_fundamentalLinearMap_apply, complexMatrixSymplecticForm_apply]
    let X : Matrix (Fin d) (Fin d) ℂ := suGroupLieAlgebraToMatrix d ξ
    have hXh : Xᴴ = -X := (suGroupLieAlgebraToMatrix_mem_su d ξ).1
    have htr : ((X * A - A * X)ᴴ * A).trace = -(X * (A * Aᴴ - Aᴴ * A)).trace := by
      have hct : (X * A - A * X)ᴴ * A = X * (Aᴴ * A) - Aᴴ * X * A := by
        rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hXh]
        noncomm_ring
      rw [hct, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub, neg_sub]
      congr 1
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm Aᴴ (X * A), Matrix.mul_assoc]
    rw [htr, Complex.neg_im, Complex.mul_re, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.I_re, Complex.I_im]
    ring
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  · rw [Matrix.trace_sub, Matrix.trace_mul_comm A Aᴴ, sub_self]

/-- For every $A \in \mathbb{C}^{d \times d}$, the self-commutator $[A, A^{\mathrm{H}}]$ lies in
`tracelessHermitianSubmodule d` and maps under `tracelessHermitianLinearEquivSuDual` to the
$\mathrm{SU}(d)$ conjugation moment map $\mu(A)$, with complex-valued equality
$\mu(A)(\xi) = \frac{i}{2}\mathrm{tr}(X_\xi [A, A^{\mathrm{H}}])$. -/
theorem su_conjugation_momentMap_eq_tracelessHermitian (d : ℕ) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∃ hmem : A * Aᴴ - Aᴴ * A ∈ tracelessHermitianSubmodule d,
      tracelessHermitianLinearEquivSuDual d ⟨A * Aᴴ - Aᴴ * A, hmem⟩ =
        TauCeti.SymplecticForm.linearActionMomentMap
          𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
          (TauCeti.GLSpecialUnitary (Fin d) ℂ)
          (complexMatrixSymplecticForm d) A ∧
      ∀ ξ : GroupLieAlgebra 𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
          (TauCeti.GLSpecialUnitary (Fin d) ℂ),
        ((TauCeti.SymplecticForm.linearActionMomentMap
          𝓘(ℝ, (suLieSubalgebra d).toSubmodule)
          (TauCeti.GLSpecialUnitary (Fin d) ℂ)
          (complexMatrixSymplecticForm d) A ξ : ℝ) : ℂ) =
        (Complex.I / 2) * (suGroupLieAlgebraToMatrix d ξ * (A * Aᴴ - Aᴴ * A)).trace := by
  obtain ⟨hμ, hherm, htr, _⟩ := su_conjugation_momentMap_eq_trace d A
  refine ⟨⟨hherm, htr⟩, ?_, fun ξ ↦ ?_⟩
  · ext ξ
    exact (hμ ξ).symm
  · rw [hμ ξ]
    apply Complex.ext
    · simp
    · simpa using (su_tracelessHermitian_trace_im_eq_zero
        (suGroupLieAlgebraToMatrix_mem_su d ξ).1 hherm).symm

end SmoothConjugation

end Papers.arxiv_2405_06190

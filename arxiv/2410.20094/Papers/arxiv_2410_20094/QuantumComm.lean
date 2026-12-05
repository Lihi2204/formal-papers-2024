module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander A. Sherstov, Andrey A.
   Storozhenko, "The Communication Complexity of Approximating Matrix Rank", arXiv:2410.20094,
   https://arxiv.org/abs/2410.20094. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_2410_20094.MatrixNorms
public import Papers.arxiv_2410_20094.QuantumProtocol

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Linial–Shraibman Factorization and the Approximate Trace Norm Method

Formalization of `thm:protocol2matrix` and `thm:approx-trace-norm-method` from Section 2.8 of
Alexander A. Sherstov and Andrey A. Storozhenko, *The Communication Complexity of Approximating
Matrix Rank* (`arXiv:2410.20094`), proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2410_20094.qcc`: `ε`-error entangled quantum communication complexity
  `Q*_ε(F) : ℕ∞`.
* `Papers.arxiv_2410_20094.CommReduces`: communication-free reduction `F' ⪰ F`.

## Main results

* `thm:protocol2matrix` (`QuantumProtocol.acceptProb_factorization`): Frobenius factorization
  `[Pr[P(x, y) = 1]] = A * B` with `‖A‖_F ≤ 2^C √|X|` and `‖B‖_F ≤ 2^C √|Y|`.
* `thm:approx-trace-norm-method` (`four_pow_cost_ge_approxTraceNorm`,
  `four_pow_qcc_ge_approxTraceNorm`): `4^{Q*_ε(F)} ≥ ‖F‖_{Σ, 2ε} / (3 √(|X| |Y|))`.
* `qcc_le_of_reduction`, `qcc_neg`, `one_le_qcc_of_flips`.
-/

public section

namespace Papers.arxiv_2410_20094

open Finset Module Matrix

namespace QuantumProtocol

variable {X Y : Type*}

private theorem factorization_of_operator_decomp [Fintype X] [Fintype Y]
    [DecidableEq Y]
    {dA dB : ℕ} {H : Type*} [Fintype H]
    (init : EuclideanSpace ℂ (Fin dA × Fin dB)) (hinit : ‖init‖ = 1)
    (Aop : X → H → Matrix (Fin dA) (Fin dA) ℂ)
    (Bop : Y → H → Matrix (Fin dB) (Fin dB) ℂ)
    (Pmat : Matrix X Y ℝ)
    (hrep : ∀ x y, (Pmat x y : ℂ) =
      ∑ a : Fin dA, ∑ b : Fin dB,
        star (∑ h : H, ∑ a' : Fin dA, ∑ b' : Fin dB,
            Aop x h a a' * Bop y h b b' * init.ofLp (a', b')) *
          (∑ h : H, ∑ a' : Fin dA, ∑ b' : Fin dB,
            Aop x h a a' * Bop y h b b' * init.ofLp (a', b')))
    {cA1 cA2 cB1 cB2 : ℝ} (hcA1 : 0 ≤ cA1) (hcA2 : 0 ≤ cA2) (hcB1 : 0 ≤ cB1) (hcB2 : 0 ≤ cB2)
    (hA1 : ∀ x (u : EuclideanSpace ℂ (Fin dA)),
      ∑ h : H, ‖(Aop x h).toEuclideanLin u‖ ^ 2 ≤ cA1 * ‖u‖ ^ 2)
    (hA2 : ∀ x (u : EuclideanSpace ℂ (Fin dA)),
      ∑ h : H, ‖(Aop x h)ᴴ.toEuclideanLin u‖ ^ 2 ≤ cA2 * ‖u‖ ^ 2)
    (hB1 : ∀ y (v : EuclideanSpace ℂ (Fin dB)),
      ∑ h : H, ‖(Bop y h).toEuclideanLin v‖ ^ 2 ≤ cB1 * ‖v‖ ^ 2)
    (hB2 : ∀ y (v : EuclideanSpace ℂ (Fin dB)),
      ∑ h : H, ‖(Bop y h)ᴴ.toEuclideanLin v‖ ^ 2 ≤ cB2 * ‖v‖ ^ 2) :
    ∃ (N : ℕ) (M₁ : Matrix X (Fin N) ℝ) (M₂ : Matrix (Fin N) Y ℝ),
      M₁ * M₂ = Pmat ∧
      frobNorm M₁ ≤ √(cA1 * cA2) * √(Fintype.card X : ℝ) ∧
      frobNorm M₂ ≤ √(cB1 * cB2) * √(Fintype.card Y : ℝ) := by
  classical
  let initMat : Matrix (Fin dA) (Fin dB) ℂ := Matrix.of fun a b ↦ init.ofLp (a, b)
  set p := min (finrank ℂ (EuclideanSpace ℂ (Fin dB))) (finrank ℂ (EuclideanSpace ℂ (Fin dA)))
  obtain ⟨v, w, hv, hw, hSVD⟩ :=
    initMat.toEuclideanLin.exists_orthonormal_eq_sum_singularValues_smul_rankOne
  let σ : Fin p → ℝ := fun k ↦ initMat.toEuclideanLin.singularValues k
  let eA : Fin p → EuclideanSpace ℂ (Fin dA) := w
  let eB : Fin p → EuclideanSpace ℂ (Fin dB) := fun k ↦ WithLp.toLp 2 fun b ↦ star ((v k).ofLp b)
  have heB_orth : Orthonormal ℂ eB := by
    rw [orthonormal_iff_ite]
    intro k k'
    have hvv := orthonormal_iff_ite.mp hv k' k
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at hvv ⊢
    simp only [eB, Pi.star_apply, star_star] at hvv ⊢
    have hcomm : ∑ b : Fin dB, star ((v k').ofLp b) * (v k).ofLp b =
        ∑ b : Fin dB, (v k).ofLp b * star ((v k').ofLp b) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, hvv]
    by_cases h : k = k'
    · subst h; simp
    · simp [h, Ne.symm h]
  have hschmidt (a : Fin dA) (b : Fin dB) :
      init.ofLp (a, b) = ∑ k : Fin p, (σ k : ℂ) * (eA k).ofLp a * (eB k).ofLp b := by
    have hval := congrFun (congrArg WithLp.ofLp
      (congrArg (fun f : EuclideanSpace ℂ (Fin dB) →ₗ[ℂ] EuclideanSpace ℂ (Fin dA) ↦
        f (EuclideanSpace.basisFun (Fin dB) ℂ b)) hSVD)) a
    have hlhs : (initMat.toEuclideanLin (EuclideanSpace.basisFun (Fin dB) ℂ b)).ofLp a =
        init.ofLp (a, b) := by
      simp [initMat, toEuclideanLin_apply_ofLp, EuclideanSpace.basisFun_apply,
        PiLp.ofLp_single, Matrix.mulVec_single]
    rw [hlhs] at hval
    rw [hval]
    simp only [LinearMap.coe_sum, LinearMap.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.coe_coe, InnerProductSpace.rankOne_apply,
      WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul, eA, eB, σ]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hinner : inner ℂ (v k) (EuclideanSpace.basisFun (Fin dB) ℂ b) = star ((v k).ofLp b) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp [EuclideanSpace.basisFun_apply, dotProduct, Finset.sum_ite_eq']
    rw [hinner]
    exact (by ring : (σ k : ℂ) * (star ((v k).ofLp b) * (w k).ofLp a) =
      (σ k : ℂ) * (w k).ofLp a * star ((v k).ofLp b))
  have hsum_σ_sq : ∑ k : Fin p, σ k ^ 2 = 1 := by
    have hnormC : ∑ a : Fin dA, ∑ b : Fin dB,
        star (init.ofLp (a, b)) * init.ofLp (a, b) = (1 : ℂ) := by
      have h1 : ‖init‖ ^ 2 = 1 := by rw [hinit]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
      have hC := congrArg Complex.ofReal h1
      simp only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_one] at hC
      rw [← hC]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Complex.star_def, Complex.conj_mul']
    have hexp :
        ∑ a : Fin dA, ∑ b : Fin dB, star (init.ofLp (a, b)) * init.ofLp (a, b) =
        ∑ k : Fin p, ((σ k : ℂ) ^ 2) := by
      simp_rw [hschmidt]
      have hpt (a : Fin dA) (b : Fin dB) :
          star (∑ k : Fin p, (σ k : ℂ) * (eA k).ofLp a * (eB k).ofLp b) *
            (∑ k' : Fin p, (σ k' : ℂ) * (eA k').ofLp a * (eB k').ofLp b) =
          ∑ k : Fin p, ∑ k' : Fin p,
            ((σ k : ℂ) * (σ k' : ℂ)) *
              (star ((eA k).ofLp a) * (eA k').ofLp a) *
              (star ((eB k).ofLp b) * (eB k').ofLp b) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hpt]
      calc ∑ a : Fin dA, ∑ b : Fin dB, ∑ k : Fin p, ∑ k' : Fin p,
              ((σ k : ℂ) * (σ k' : ℂ)) *
                (star ((eA k).ofLp a) * (eA k').ofLp a) *
                (star ((eB k).ofLp b) * (eB k').ofLp b)
          = ∑ k : Fin p, ∑ k' : Fin p, ((σ k : ℂ) * (σ k' : ℂ)) *
              (∑ a : Fin dA, star ((eA k).ofLp a) * (eA k').ofLp a) *
              (∑ b : Fin dB, star ((eB k).ofLp b) * (eB k').ofLp b) := by
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
            rw [Finset.sum_comm]
        _ = ∑ k : Fin p, ∑ k' : Fin p,
              ((σ k : ℂ) * (σ k' : ℂ)) * (if k = k' then 1 else 0) * (if k = k' then 1 else 0) := by
            refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
            have hA : ∑ a : Fin dA, star ((eA k).ofLp a) * (eA k').ofLp a =
                if k = k' then 1 else 0 := by
              have h := orthonormal_iff_ite.mp hw k k'
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
              rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            have hB : ∑ b : Fin dB, star ((eB k).ofLp b) * (eB k').ofLp b =
                if k = k' then 1 else 0 := by
              have h := orthonormal_iff_ite.mp heB_orth k k'
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at h
              rw [← h]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
            rw [hA, hB]
        _ = ∑ k : Fin p, (σ k : ℂ) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [Finset.sum_eq_single k]
            · simp [sq]
            · intro k' _ hne; simp [Ne.symm hne]
            · intro h; exact absurd (Finset.mem_univ k) h
    have hre := congrArg Complex.re (hexp.symm.trans hnormC)
    simpa [Complex.re_sum, ← Complex.ofReal_pow, Complex.ofReal_re] using hre
  let Idx := H × H × Fin p × Fin p
  let U : Matrix X Idx ℂ := Matrix.of fun x ⟨h, h', k, k'⟩ ↦
    (σ k : ℂ) * inner ℂ ((Aop x h).toEuclideanLin (eA k)) ((Aop x h').toEuclideanLin (eA k'))
  let V : Matrix Idx Y ℂ := Matrix.of fun ⟨h, h', k, k'⟩ y ↦
    (σ k' : ℂ) * inner ℂ ((Bop y h).toEuclideanLin (eB k)) ((Bop y h').toEuclideanLin (eB k'))
  have hUV (x : X) (y : Y) : (U * V) x y = (Pmat x y : ℂ) := by
    rw [hrep x y]
    have hvec (a : Fin dA) (b : Fin dB) :
        ∑ h : H, ∑ a' : Fin dA, ∑ b' : Fin dB,
          Aop x h a a' * Bop y h b b' * init.ofLp (a', b') =
        ∑ h : H, ∑ k : Fin p, (σ k : ℂ) *
          ((Aop x h).toEuclideanLin (eA k)).ofLp a * ((Bop y h).toEuclideanLin (eB k)).ofLp b := by
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      simp_rw [hschmidt, Finset.mul_sum]
      calc ∑ a' : Fin dA, ∑ b' : Fin dB, ∑ k : Fin p,
              Aop x h a a' * Bop y h b b' * ((σ k : ℂ) * (eA k).ofLp a' * (eB k).ofLp b')
          = ∑ k : Fin p, (σ k : ℂ) *
              (∑ a' : Fin dA, Aop x h a a' * (eA k).ofLp a') *
              (∑ b' : Fin dB, Bop y h b b' * (eB k).ofLp b') := by
            rw [Finset.sum_comm]
            calc ∑ b' : Fin dB, ∑ a' : Fin dA, ∑ k : Fin p,
                    Aop x h a a' * Bop y h b b' * ((σ k : ℂ) * (eA k).ofLp a' * (eB k).ofLp b')
                = ∑ k : Fin p, ∑ a' : Fin dA, ∑ b' : Fin dB,
                    (σ k : ℂ) * (Aop x h a a' * (eA k).ofLp a') *
                      (Bop y h b b' * (eB k).ofLp b') := by
                  rw [Finset.sum_comm]
                  refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
                    Finset.sum_congr rfl fun _ _ ↦ by ring
              _ = _ := by
                  refine Finset.sum_congr rfl fun k _ ↦ ?_
                  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
                  rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp [toEuclideanLin_apply_ofLp, Matrix.mulVec, dotProduct]
    simp_rw [hvec]
    simp only [Matrix.mul_apply, U, V, Matrix.of_apply, Idx, Fintype.sum_prod_type]
    have hinnerA (h h' : H) (k k' : Fin p) :
        inner ℂ ((Aop x h).toEuclideanLin (eA k)) ((Aop x h').toEuclideanLin (eA k')) =
          ∑ a : Fin dA, star (((Aop x h).toEuclideanLin (eA k)).ofLp a) *
            ((Aop x h').toEuclideanLin (eA k')).ofLp a := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    have hinnerB (h h' : H) (k k' : Fin p) :
        inner ℂ ((Bop y h).toEuclideanLin (eB k)) ((Bop y h').toEuclideanLin (eB k')) =
          ∑ b : Fin dB, star (((Bop y h).toEuclideanLin (eB k)).ofLp b) *
            ((Bop y h').toEuclideanLin (eB k')).ofLp b := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp_rw [hinnerA, hinnerB]
    have hrhs :
        ∑ a : Fin dA, ∑ b : Fin dB,
          star (∑ h : H, ∑ k : Fin p, (σ k : ℂ) *
              ((Aop x h).toEuclideanLin (eA k)).ofLp a * ((Bop y h).toEuclideanLin (eB k)).ofLp b) *
          (∑ h' : H, ∑ k' : Fin p, (σ k' : ℂ) *
              ((Aop x h').toEuclideanLin (eA k')).ofLp a *
              ((Bop y h').toEuclideanLin (eB k')).ofLp b) =
        ∑ h : H, ∑ h' : H, ∑ k : Fin p, ∑ k' : Fin p,
          (σ k : ℂ) * (∑ a : Fin dA, star (((Aop x h).toEuclideanLin (eA k)).ofLp a) *
              ((Aop x h').toEuclideanLin (eA k')).ofLp a) *
          ((σ k' : ℂ) * (∑ b : Fin dB, star (((Bop y h).toEuclideanLin (eB k)).ofLp b) *
              ((Bop y h').toEuclideanLin (eB k')).ofLp b)) := by
      have hexp (a : Fin dA) (b : Fin dB) :
          star (∑ h : H, ∑ k : Fin p, (σ k : ℂ) *
              ((Aop x h).toEuclideanLin (eA k)).ofLp a * ((Bop y h).toEuclideanLin (eB k)).ofLp b) *
          (∑ h' : H, ∑ k' : Fin p, (σ k' : ℂ) *
              ((Aop x h').toEuclideanLin (eA k')).ofLp a *
              ((Bop y h').toEuclideanLin (eB k')).ofLp b) =
          ∑ h : H, ∑ h' : H, ∑ k : Fin p, ∑ k' : Fin p,
            ((σ k : ℂ) * (star (((Aop x h).toEuclideanLin (eA k)).ofLp a) *
              ((Aop x h').toEuclideanLin (eA k')).ofLp a)) *
            ((σ k' : ℂ) * (star (((Bop y h).toEuclideanLin (eB k)).ofLp b) *
              ((Bop y h').toEuclideanLin (eB k')).ofLp b)) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [star_sum, Finset.sum_mul]
        conv_lhs => arg 2; ext k; rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h' _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k' _ ↦ ?_
        simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
        ring
      simp_rw [hexp]
      rw [Finset.sum_comm]
      calc ∑ b : Fin dB, ∑ a : Fin dA, ∑ h : H, ∑ h' : H, ∑ k : Fin p, ∑ k' : Fin p,
              ((σ k : ℂ) * (star (((Aop x h).toEuclideanLin (eA k)).ofLp a) *
                ((Aop x h').toEuclideanLin (eA k')).ofLp a)) *
              ((σ k' : ℂ) * (star (((Bop y h).toEuclideanLin (eB k)).ofLp b) *
                ((Bop y h').toEuclideanLin (eB k')).ofLp b))
          = ∑ h : H, ∑ h' : H, ∑ k : Fin p, ∑ k' : Fin p, ∑ a : Fin dA, ∑ b : Fin dB,
              ((σ k : ℂ) * (star (((Aop x h).toEuclideanLin (eA k)).ofLp a) *
                ((Aop x h').toEuclideanLin (eA k')).ofLp a)) *
              ((σ k' : ℂ) * (star (((Bop y h).toEuclideanLin (eB k)).ofLp b) *
                ((Bop y h').toEuclideanLin (eB k')).ofLp b)) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h _ ↦ ?_
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun h' _ ↦ ?_
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
        _ = _ := by
            refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun h' _ ↦
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun k' _ ↦ ?_
            simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    exact hrhs.symm
  have hUfrob : frobNorm U ^ 2 ≤ cA1 * cA2 * (Fintype.card X : ℝ) := by
    rw [frobNorm_sq]
    have hrow (x : X) : ∑ idx : Idx, ‖U x idx‖ ^ 2 ≤ cA1 * cA2 := by
      simp only [Idx, Fintype.sum_prod_type, U, Matrix.of_apply, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hinner_le (h : H) (k : Fin p) :
          ∑ h' : H, ∑ k' : Fin p,
            ‖inner ℂ ((Aop x h).toEuclideanLin (eA k)) ((Aop x h').toEuclideanLin (eA k'))‖ ^ 2 ≤
          cA2 * ‖(Aop x h).toEuclideanLin (eA k)‖ ^ 2 := by
        have hstep (h' : H) :
            ∑ k' : Fin p,
              ‖inner ℂ ((Aop x h).toEuclideanLin (eA k)) ((Aop x h').toEuclideanLin (eA k'))‖ ^ 2 ≤
            ‖(Aop x h')ᴴ.toEuclideanLin ((Aop x h).toEuclideanLin (eA k))‖ ^ 2 := by
          have heq (k' : Fin p) :
              ‖inner ℂ ((Aop x h).toEuclideanLin (eA k)) ((Aop x h').toEuclideanLin (eA k'))‖ =
              ‖inner ℂ (eA k') ((Aop x h')ᴴ.toEuclideanLin ((Aop x h).toEuclideanLin (eA k)))‖ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
              norm_inner_symm]
          simp_rw [heq]
          exact hw.sum_inner_products_le _
        calc ∑ h' : H, ∑ k' : Fin p,
                ‖inner ℂ ((Aop x h).toEuclideanLin (eA k)) ((Aop x h').toEuclideanLin (eA k'))‖ ^ 2
            ≤ ∑ h' : H, ‖(Aop x h')ᴴ.toEuclideanLin ((Aop x h).toEuclideanLin (eA k))‖ ^ 2 :=
              Finset.sum_le_sum fun h' _ ↦ hstep h'
          _ ≤ cA2 * ‖(Aop x h).toEuclideanLin (eA k)‖ ^ 2 := hA2 x _
      calc ∑ h : H, ∑ h' : H, ∑ k : Fin p, ∑ k' : Fin p,
              σ k ^ 2 * ‖inner ℂ ((Aop x h).toEuclideanLin (eA k))
                ((Aop x h').toEuclideanLin (eA k'))‖ ^ 2
          = ∑ k : Fin p, σ k ^ 2 * ∑ h : H, ∑ h' : H, ∑ k' : Fin p,
              ‖inner ℂ ((Aop x h).toEuclideanLin (eA k))
                ((Aop x h').toEuclideanLin (eA k'))‖ ^ 2 := by
            conv_lhs => arg 2; ext h; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            simp_rw [← Finset.mul_sum]
        _ ≤ ∑ k : Fin p, σ k ^ 2 * ∑ h : H, (cA2 * ‖(Aop x h).toEuclideanLin (eA k)‖ ^ 2) := by
            refine Finset.sum_le_sum fun k _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hinner_le h k) (sq_nonneg _)
        _ ≤ ∑ k : Fin p, σ k ^ 2 * (cA2 * (cA1 * ‖eA k‖ ^ 2)) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hA1 x (eA k)) hcA2) (sq_nonneg _)
        _ = cA1 * cA2 := by
            have h1 (k : Fin p) : ‖eA k‖ ^ 2 = 1 := by rw [hw.1 k]; norm_num
            simp_rw [h1, mul_one, ← Finset.sum_mul, hsum_σ_sq, one_mul, mul_comm cA2 cA1]
    calc ∑ x : X, ∑ idx : Idx, ‖U x idx‖ ^ 2
        ≤ ∑ _x : X, cA1 * cA2 := Finset.sum_le_sum fun x _ ↦ hrow x
      _ = cA1 * cA2 * (Fintype.card X : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hVfrob : frobNorm V ^ 2 ≤ cB1 * cB2 * (Fintype.card Y : ℝ) := by
    rw [frobNorm_sq, Finset.sum_comm]
    have hcol (y : Y) : ∑ idx : Idx, ‖V idx y‖ ^ 2 ≤ cB1 * cB2 := by
      simp only [Idx, Fintype.sum_prod_type, V, Matrix.of_apply, norm_mul, mul_pow,
        Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have hinner_le (h' : H) (k' : Fin p) :
          ∑ h : H, ∑ k : Fin p,
            ‖inner ℂ ((Bop y h).toEuclideanLin (eB k)) ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2 ≤
          cB2 * ‖(Bop y h').toEuclideanLin (eB k')‖ ^ 2 := by
        have hstep (h : H) :
            ∑ k : Fin p,
              ‖inner ℂ ((Bop y h).toEuclideanLin (eB k)) ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2 ≤
            ‖(Bop y h)ᴴ.toEuclideanLin ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2 := by
          have heq (k : Fin p) :
              ‖inner ℂ ((Bop y h).toEuclideanLin (eB k)) ((Bop y h').toEuclideanLin (eB k'))‖ =
              ‖inner ℂ (eB k) ((Bop y h)ᴴ.toEuclideanLin ((Bop y h').toEuclideanLin (eB k')))‖ := by
            rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
          simp_rw [heq]
          exact heB_orth.sum_inner_products_le _
        calc ∑ h : H, ∑ k : Fin p,
                ‖inner ℂ ((Bop y h).toEuclideanLin (eB k)) ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2
            ≤ ∑ h : H, ‖(Bop y h)ᴴ.toEuclideanLin ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2 :=
              Finset.sum_le_sum fun h _ ↦ hstep h
          _ ≤ cB2 * ‖(Bop y h').toEuclideanLin (eB k')‖ ^ 2 := hB2 y _
      calc ∑ h : H, ∑ h' : H, ∑ k : Fin p, ∑ k' : Fin p,
              σ k' ^ 2 * ‖inner ℂ ((Bop y h).toEuclideanLin (eB k))
                ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2
          = ∑ k' : Fin p, σ k' ^ 2 * ∑ h' : H, ∑ h : H, ∑ k : Fin p,
              ‖inner ℂ ((Bop y h).toEuclideanLin (eB k))
                ((Bop y h').toEuclideanLin (eB k'))‖ ^ 2 := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext h'; arg 2; ext h; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext h'; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k' _ ↦ ?_
            simp_rw [← Finset.mul_sum]
        _ ≤ ∑ k' : Fin p, σ k' ^ 2 * ∑ h' : H, (cB2 * ‖(Bop y h').toEuclideanLin (eB k')‖ ^ 2) := by
            refine Finset.sum_le_sum fun k' _ ↦
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h' _ ↦ hinner_le h' k') (sq_nonneg _)
        _ ≤ ∑ k' : Fin p, σ k' ^ 2 * (cB2 * (cB1 * ‖eB k'‖ ^ 2)) := by
            refine Finset.sum_le_sum fun k' _ ↦ ?_
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hB1 y (eB k')) hcB2) (sq_nonneg _)
        _ = cB1 * cB2 := by
            have h1 (k' : Fin p) : ‖eB k'‖ ^ 2 = 1 := by rw [heB_orth.1 k']; norm_num
            simp_rw [h1, mul_one, ← Finset.sum_mul, hsum_σ_sq, one_mul, mul_comm cB2 cB1]
    calc ∑ y : Y, ∑ idx : Idx, ‖V idx y‖ ^ 2
        ≤ ∑ _y : Y, cB1 * cB2 := Finset.sum_le_sum fun y _ ↦ hcol y
      _ = cB1 * cB2 * (Fintype.card Y : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  let eIdx : Fin (Fintype.card (Idx ⊕ Idx)) ≃ Idx ⊕ Idx := (Fintype.equivFin (Idx ⊕ Idx)).symm
  let M₁ : Matrix X (Fin (Fintype.card (Idx ⊕ Idx))) ℝ := Matrix.of fun x j ↦
    match eIdx j with
    | Sum.inl idx => (U x idx).re
    | Sum.inr idx => -(U x idx).im
  let M₂ : Matrix (Fin (Fintype.card (Idx ⊕ Idx))) Y ℝ := Matrix.of fun j y ↦
    match eIdx j with
    | Sum.inl idx => (V idx y).re
    | Sum.inr idx => (V idx y).im
  refine ⟨Fintype.card (Idx ⊕ Idx), M₁, M₂, ?_, ?_, ?_⟩
  · ext x y
    have hre := congrArg Complex.re (hUV x y)
    simp only [Complex.ofReal_re, Matrix.mul_apply] at hre ⊢
    rw [← hre]
    rw [Fintype.sum_equiv eIdx _ (fun s ↦ match s with
        | Sum.inl idx => (U x idx).re * (V idx y).re
        | Sum.inr idx => -(U x idx).im * (V idx y).im) (fun j ↦ by
      cases h : eIdx j <;> simp [M₁, M₂, h])]
    rw [Fintype.sum_sum_type, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp [Complex.mul_re]; ring
  · have hM1_sq : frobNorm M₁ ^ 2 = frobNorm U ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Fintype.sum_equiv eIdx _ (fun s ↦ match s with
          | Sum.inl idx => ‖(U x idx).re‖ ^ 2
          | Sum.inr idx => ‖-(U x idx).im‖ ^ 2) (fun j ↦ by
        cases h : eIdx j <;> simp [M₁, h])]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hsq : frobNorm M₁ ^ 2 ≤ (√(cA1 * cA2) * √(Fintype.card X : ℝ)) ^ 2 := by
      rw [hM1_sq, mul_pow, Real.sq_sqrt (mul_nonneg hcA1 hcA2), Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hUfrob
    exact le_of_sq_le_sq hsq (by positivity)
  · have hM2_sq : frobNorm M₂ ^ 2 = frobNorm V ^ 2 := by
      rw [frobNorm_sq, frobNorm_sq, Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [Fintype.sum_equiv eIdx _ (fun s ↦ match s with
          | Sum.inl idx => ‖(V idx y).re‖ ^ 2
          | Sum.inr idx => ‖(V idx y).im‖ ^ 2) (fun j ↦ by
        cases h : eIdx j <;> simp [M₂, h])]
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun idx _ ↦ ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [sq]
    have hsq : frobNorm M₂ ^ 2 ≤ (√(cB1 * cB2) * √(Fintype.card Y : ℝ)) ^ 2 := by
      rw [hM2_sq, mul_pow, Real.sq_sqrt (mul_nonneg hcB1 hcB2), Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hVfrob
    exact le_of_sq_le_sq hsq (by positivity)

private theorem acceptProb_factorization_of_outputByBob [Fintype X] [Fintype Y]
    [DecidableEq Y] (P : QuantumProtocol X Y) (hout : P.outputByBob = true) :
    ∃ (N : ℕ) (A : Matrix X (Fin N) ℝ) (B : Matrix (Fin N) Y ℝ),
      A * B = Matrix.of P.acceptProb ∧
      frobNorm A ≤ (2 : ℝ) ^ P.cost * √(Fintype.card X : ℝ) ∧
      frobNorm B ≤ (2 : ℝ) ^ P.cost * √(Fintype.card Y : ℝ) := by
  classical
  have hsumAB := countAlice_add_countBob P P.cost le_rfl
  by_cases hcA : countAlice P P.cost le_rfl = 0
  · by_cases hX : IsEmpty X
    · refine ⟨0, Matrix.of fun x _ ↦ hX.elim x, Matrix.of fun i _ ↦ Fin.elim0 i, ?_, ?_, ?_⟩
      · ext x; exact hX.elim x
      · simp [frobNorm_eq_sqrt]
      · simp [frobNorm_eq_sqrt]
    · rw [not_isEmpty_iff] at hX
      obtain ⟨x₀⟩ := hX
      have hind (x : X) (y : Y) : P.acceptProb x y = P.acceptProb x₀ y := by
        have hst : P.finalState x y = P.finalState x₀ y := by
          simp only [finalState_eq, hout, ↓reduceIte]
          congr 1
          ext ⟨a, m, b⟩
          rw [stateAt_eq_sum_opA_opB, stateAt_eq_sum_opA_opB]
          refine Finset.sum_congr rfl fun h _ ↦ ?_
          simp_rw [opA_eq_one_of_countAlice_zero P x P.cost le_rfl hcA h,
            opA_eq_one_of_countAlice_zero P x₀ P.cost le_rfl hcA h]
        simp [acceptProb_eq_sum, hst]
      let A : Matrix X (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
      let B : Matrix (Fin 1) Y ℝ := Matrix.of fun _ y ↦ P.acceptProb x₀ y
      refine ⟨1, A, B, ?_, ?_, ?_⟩
      · ext x y; simp [A, B, Matrix.mul_apply, hind x y]
      · have hA : frobNorm A = √(Fintype.card X : ℝ) := by rw [frobNorm_eq_sqrt]; simp [A]
        rw [hA]
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ P.cost := one_le_pow₀ (by norm_num)
        nlinarith [Real.sqrt_nonneg (Fintype.card X : ℝ)]
      · have hBsq : frobNorm B ^ 2 ≤ (Fintype.card Y : ℝ) := by
          rw [frobNorm_sq]
          simp only [B, Matrix.of_apply, Fintype.sum_unique, Real.norm_eq_abs, sq_abs]
          calc ∑ y : Y, P.acceptProb x₀ y ^ 2
              ≤ ∑ _y : Y, (1 : ℝ) := Finset.sum_le_sum fun y _ ↦ by
                have h0 := P.acceptProb_nonneg x₀ y
                have h1 := P.acceptProb_le_one x₀ y
                nlinarith
            _ = (Fintype.card Y : ℝ) := by simp
        have hB : frobNorm B ≤ √(Fintype.card Y : ℝ) :=
          le_of_sq_le_sq (by rwa [Real.sq_sqrt (Nat.cast_nonneg _)]) (Real.sqrt_nonneg _)
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ P.cost := one_le_pow₀ (by norm_num)
        nlinarith [frobNorm_nonneg B, Real.sqrt_nonneg (Fintype.card Y : ℝ)]
  · let Aop : X → (Fin P.cost → Bool) → Matrix (Fin P.dA) (Fin P.dA) ℂ :=
      fun x h ↦ opA P x P.cost le_rfl h
    let Bop : Y → (Fin P.cost → Bool) → Matrix (Fin P.dB) (Fin P.dB) ℂ :=
      fun y h ↦ bobBlock (P.finalBob y) true (lastBit h) * opB P y P.cost le_rfl h
    have hrep (x : X) (y : Y) :
        (P.acceptProb x y : ℂ) =
          ∑ a : Fin P.dA, ∑ b : Fin P.dB,
            star (∑ h : Fin P.cost → Bool, ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                Aop x h a a' * Bop y h b b' * P.init.ofLp (a', b')) *
              (∑ h : Fin P.cost → Bool, ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                Aop x h a a' * Bop y h b b' * P.init.ofLp (a', b')) := by
      simp only [acceptProb_eq_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hfin : (P.finalState x y).ofLp (a, true, b) =
          ∑ h : Fin P.cost → Bool, ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
            Aop x h a a' * Bop y h b b' * P.init.ofLp (a', b') := by
        simp only [finalState_eq, hout, ↓reduceIte, liftBob_ofLp]
        simp_rw [stateAt_eq_sum_opA_opB]
        simp_rw [Finset.mul_sum]
        calc ∑ m' : Bool, ∑ b₁ : Fin P.dB, ∑ h : Fin P.cost → Bool,
                P.finalBob y (true, b) (m', b₁) *
                  (if lastBit h = m' then
                    ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                      opA P x P.cost le_rfl h a a' *
                        opB P y P.cost le_rfl h b₁ b' * P.init.ofLp (a', b')
                  else 0)
            = ∑ h : Fin P.cost → Bool, ∑ b₁ : Fin P.dB, ∑ m' : Bool,
                if lastBit h = m' then
                  P.finalBob y (true, b) (m', b₁) *
                    ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                      opA P x P.cost le_rfl h a a' *
                        opB P y P.cost le_rfl h b₁ b' * P.init.ofLp (a', b')
                else 0 := by
              conv_lhs => arg 2; ext m'; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b₁ _ ↦ Finset.sum_congr rfl fun m' _ ↦ by
                split_ifs <;> simp
          _ = ∑ h : Fin P.cost → Bool, ∑ b₁ : Fin P.dB,
                P.finalBob y (true, b) (lastBit h, b₁) *
                  ∑ a' : Fin P.dA, ∑ b' : Fin P.dB,
                    opA P x P.cost le_rfl h a a' *
                      opB P y P.cost le_rfl h b₁ b' * P.init.ofLp (a', b') := by
              refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun b₁ _ ↦ ?_
              rw [Finset.sum_eq_single (lastBit h)]
              · simp
              · intro m' _ hm'; simp [Ne.symm hm']
              · intro h'; exact absurd (Finset.mem_univ _) h'
          _ = _ := by
              refine Finset.sum_congr rfl fun h _ ↦ ?_
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a' _ ↦ ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b' _ ↦ ?_
              simp only [Aop, Bop, Matrix.mul_apply, bobBlock_apply,
                Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun b₁ _ ↦ by ring
      rw [← hfin, Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
    have hA1 (x : X) (u : EuclideanSpace ℂ (Fin P.dA)) :
        ∑ h : Fin P.cost → Bool, ‖(Aop x h).toEuclideanLin u‖ ^ 2 ≤
          (2 : ℝ) ^ countBob P P.cost le_rfl * ‖u‖ ^ 2 := by
      have hsum_inner :
          ∑ h : Fin P.cost → Bool,
            inner ℂ ((Aop x h).toEuclideanLin u) ((Aop x h).toEuclideanLin u) =
          (((2 : ℝ) ^ countBob P P.cost le_rfl : ℝ) : ℂ) * inner ℂ u u := by
        have hterm (h : Fin P.cost → Bool) :
            inner ℂ ((Aop x h).toEuclideanLin u) ((Aop x h).toEuclideanLin u) =
            inner ℂ u (((Aop x h)ᴴ * Aop x h).toEuclideanLin u) := by
          rw [toEuclideanLin_mul_eq, LinearMap.comp_apply,
            Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
        simp_rw [hterm, Aop, ← inner_sum, ← LinearMap.sum_apply, ← map_sum,
          sum_opA_conjTranspose_mul, map_smul, LinearMap.smul_apply, toEuclideanLin_one_eq,
          LinearMap.id_apply, inner_smul_right]
        simp
      have hre := congrArg Complex.re hsum_inner
      have heq : ∑ h : Fin P.cost → Bool, ‖(Aop x h).toEuclideanLin u‖ ^ 2 =
          (2 : ℝ) ^ countBob P P.cost le_rfl * ‖u‖ ^ 2 := by
        simpa [Complex.re_sum, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
          Complex.re_ofReal_mul, Complex.ofReal_re] using hre
      exact heq.le
    have hA2 (x : X) (u : EuclideanSpace ℂ (Fin P.dA)) :
        ∑ h : Fin P.cost → Bool, ‖(Aop x h)ᴴ.toEuclideanLin u‖ ^ 2 ≤
          (2 * (2 : ℝ) ^ countBob P P.cost le_rfl) * ‖u‖ ^ 2 := by
      have hsplit :
          ∑ h : Fin P.cost → Bool, ‖(Aop x h)ᴴ.toEuclideanLin u‖ ^ 2 =
          (∑ h : Fin P.cost → Bool,
              if lastBit h = true then ‖(Aop x h)ᴴ.toEuclideanLin u‖ ^ 2 else 0) +
          (∑ h : Fin P.cost → Bool,
              if lastBit h = false then ‖(Aop x h)ᴴ.toEuclideanLin u‖ ^ 2 else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun h _ ↦ by cases lastBit h <;> simp
      rw [hsplit]
      linarith [sum_norm_sq_opA_adjoint_le P x P.cost le_rfl true u,
        sum_norm_sq_opA_adjoint_le P x P.cost le_rfl false u]
    have hB1 (y : Y) (v : EuclideanSpace ℂ (Fin P.dB)) :
        ∑ h : Fin P.cost → Bool, ‖(Bop y h).toEuclideanLin v‖ ^ 2 ≤
          (2 : ℝ) ^ countAlice P P.cost le_rfl * ‖v‖ ^ 2 := by
      have hpt (h : Fin P.cost → Bool) :
          ‖(Bop y h).toEuclideanLin v‖ ^ 2 ≤
            ‖(opB P y P.cost le_rfl h).toEuclideanLin v‖ ^ 2 := by
        let w := (opB P y P.cost le_rfl h).toEuclideanLin v
        have hsum_w :
            ‖(bobBlock (P.finalBob y) true (lastBit h)).toEuclideanLin w‖ ^ 2 +
            ‖(bobBlock (P.finalBob y) false (lastBit h)).toEuclideanLin w‖ ^ 2 = ‖w‖ ^ 2 := by
          have h1 :
              ∑ mNew : Bool,
                inner ℂ ((bobBlock (P.finalBob y) mNew (lastBit h)).toEuclideanLin w)
                  ((bobBlock (P.finalBob y) mNew (lastBit h)).toEuclideanLin w) =
              inner ℂ w w := by
            have ht (mNew : Bool) :
                inner ℂ ((bobBlock (P.finalBob y) mNew (lastBit h)).toEuclideanLin w)
                  ((bobBlock (P.finalBob y) mNew (lastBit h)).toEuclideanLin w) =
                inner ℂ w (((bobBlock (P.finalBob y) mNew (lastBit h))ᴴ *
                  bobBlock (P.finalBob y) mNew (lastBit h)).toEuclideanLin w) := by
              rw [toEuclideanLin_mul_eq, LinearMap.comp_apply,
                Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
            simp_rw [ht, ← inner_sum, ← LinearMap.sum_apply, ← map_sum,
              sum_bobBlock_conjTranspose_mul (P.finalBob_unitary y),
              toEuclideanLin_one_eq, LinearMap.id_apply]
          have hre := congrArg Complex.re h1
          simpa [Fintype.sum_bool, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
            Complex.ofReal_re] using hre
        have : (Bop y h).toEuclideanLin v =
            (bobBlock (P.finalBob y) true (lastBit h)).toEuclideanLin w := by
          simp [Bop, w]
        rw [this]
        linarith [sq_nonneg ‖(bobBlock (P.finalBob y) false (lastBit h)).toEuclideanLin w‖]
      have hsumB :
          ∑ h : Fin P.cost → Bool, ‖(opB P y P.cost le_rfl h).toEuclideanLin v‖ ^ 2 =
            (2 : ℝ) ^ countAlice P P.cost le_rfl * ‖v‖ ^ 2 := by
        have h1 :
            ∑ h : Fin P.cost → Bool,
              inner ℂ ((opB P y P.cost le_rfl h).toEuclideanLin v)
                ((opB P y P.cost le_rfl h).toEuclideanLin v) =
            (((2 : ℝ) ^ countAlice P P.cost le_rfl : ℝ) : ℂ) * inner ℂ v v := by
          have ht (h : Fin P.cost → Bool) :
              inner ℂ ((opB P y P.cost le_rfl h).toEuclideanLin v)
                ((opB P y P.cost le_rfl h).toEuclideanLin v) =
              inner ℂ v (((opB P y P.cost le_rfl h)ᴴ *
                opB P y P.cost le_rfl h).toEuclideanLin v) := by
            rw [toEuclideanLin_mul_eq, LinearMap.comp_apply,
              Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
          simp_rw [ht, ← inner_sum, ← LinearMap.sum_apply, ← map_sum,
            sum_opB_conjTranspose_mul, map_smul, LinearMap.smul_apply, toEuclideanLin_one_eq,
            LinearMap.id_apply, inner_smul_right]
          simp
        have hre := congrArg Complex.re h1
        simpa [Complex.re_sum, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
          Complex.re_ofReal_mul, Complex.ofReal_re] using hre
      calc ∑ h : Fin P.cost → Bool, ‖(Bop y h).toEuclideanLin v‖ ^ 2
          ≤ ∑ h : Fin P.cost → Bool, ‖(opB P y P.cost le_rfl h).toEuclideanLin v‖ ^ 2 :=
            Finset.sum_le_sum fun h _ ↦ hpt h
        _ = (2 : ℝ) ^ countAlice P P.cost le_rfl * ‖v‖ ^ 2 := hsumB
    have hB2 (y : Y) (v : EuclideanSpace ℂ (Fin P.dB)) :
        ∑ h : Fin P.cost → Bool, ‖(Bop y h)ᴴ.toEuclideanLin v‖ ^ 2 ≤
          (2 : ℝ) ^ countAlice P P.cost le_rfl * ‖v‖ ^ 2 := by
      have hsplit :
          ∑ h : Fin P.cost → Bool, ‖(Bop y h)ᴴ.toEuclideanLin v‖ ^ 2 =
          ∑ mOld : Bool, ∑ h : Fin P.cost → Bool,
            if lastBit h = mOld then
              ‖(opB P y P.cost le_rfl h)ᴴ.toEuclideanLin
                ((bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v)‖ ^ 2
            else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        rw [Finset.sum_eq_single (lastBit h)]
        · simp [Bop, Matrix.conjTranspose_mul]
        · intro mOld _ hm; simp [Ne.symm hm]
        · intro h'; exact absurd (Finset.mem_univ _) h'
      rw [hsplit]
      calc ∑ mOld : Bool, ∑ h : Fin P.cost → Bool,
              (if lastBit h = mOld then
                ‖(opB P y P.cost le_rfl h)ᴴ.toEuclideanLin
                  ((bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v)‖ ^ 2
              else 0)
          ≤ ∑ mOld : Bool, (2 : ℝ) ^ countAlice P P.cost le_rfl *
              ‖(bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v‖ ^ 2 :=
            Finset.sum_le_sum fun mOld _ ↦ sum_norm_sq_opB_adjoint_le P y P.cost le_rfl mOld _
        _ = (2 : ℝ) ^ countAlice P P.cost le_rfl *
              ∑ mOld : Bool, ‖(bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v‖ ^ 2 := by
            rw [← Finset.mul_sum]
        _ = (2 : ℝ) ^ countAlice P P.cost le_rfl * ‖v‖ ^ 2 := by
            congr 1
            have h1 :
                ∑ mOld : Bool,
                  inner ℂ ((bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v)
                    ((bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v) =
                inner ℂ v v := by
              have ht (mOld : Bool) :
                  inner ℂ ((bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v)
                    ((bobBlock (P.finalBob y) true mOld)ᴴ.toEuclideanLin v) =
                  inner ℂ v ((bobBlock (P.finalBob y) true mOld *
                    (bobBlock (P.finalBob y) true mOld)ᴴ).toEuclideanLin v) := by
                rw [toEuclideanLin_mul_eq, LinearMap.comp_apply,
                  ← LinearMap.adjoint_inner_left
                    (bobBlock (P.finalBob y) true mOld).toEuclideanLin,
                  ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
              simp_rw [ht, ← inner_sum, ← LinearMap.sum_apply, ← map_sum,
                sum_bobBlock_mul_conjTranspose (P.finalBob_unitary y),
                toEuclideanLin_one_eq, LinearMap.id_apply]
            have hre := congrArg Complex.re h1
            simpa [Complex.re_sum, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow,
              Complex.ofReal_re] using hre
    obtain ⟨N, M₁, M₂, hmul, hM1, hM2⟩ := factorization_of_operator_decomp P.init P.init_norm
      Aop Bop (Matrix.of P.acceptProb) hrep (by positivity) (by positivity) (by positivity)
      (by positivity) hA1 hA2 hB1 hB2
    refine ⟨N, M₁, M₂, hmul, ?_, ?_⟩
    · have hleA : √((2 : ℝ) ^ countBob P P.cost le_rfl *
          (2 * (2 : ℝ) ^ countBob P P.cost le_rfl)) ≤ (2 : ℝ) ^ P.cost := by
        have hcB : countBob P P.cost le_rfl + 1 ≤ P.cost := by omega
        have hsq : (2 : ℝ) ^ countBob P P.cost le_rfl *
            (2 * (2 : ℝ) ^ countBob P P.cost le_rfl) ≤ ((2 : ℝ) ^ P.cost) ^ 2 := by
          have : (2 : ℝ) ^ (2 * countBob P P.cost le_rfl + 1) ≤ (2 : ℝ) ^ (2 * P.cost) :=
            pow_le_pow_right₀ (by norm_num) (by omega)
          calc (2 : ℝ) ^ countBob P P.cost le_rfl * (2 * (2 : ℝ) ^ countBob P P.cost le_rfl)
              = (2 : ℝ) ^ (2 * countBob P P.cost le_rfl + 1) := by
                rw [pow_succ (2 : ℝ), show 2 * countBob P P.cost le_rfl =
                  countBob P P.cost le_rfl + countBob P P.cost le_rfl by ring, pow_add]; ring
            _ ≤ (2 : ℝ) ^ (2 * P.cost) := this
            _ = ((2 : ℝ) ^ P.cost) ^ 2 := by rw [two_mul, pow_add, sq]
        exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
      exact hM1.trans (mul_le_mul_of_nonneg_right hleA (Real.sqrt_nonneg _))
    · have hleB : √((2 : ℝ) ^ countAlice P P.cost le_rfl *
          (2 : ℝ) ^ countAlice P P.cost le_rfl) ≤ (2 : ℝ) ^ P.cost := by
        rw [← sq, Real.sqrt_sq (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      exact hM2.trans (mul_le_mul_of_nonneg_right hleB (Real.sqrt_nonneg _))

/-- **Linial–Shraibman Frobenius factorization of quantum communication protocols**
(`thm:protocol2matrix`, `ff-rank.tex:2329`): for any finite sets `X, Y` and any `C`-qubit
entangled quantum protocol `P`, there exist real matrices `A, B` with `A * B = [Pr[P(x, y) = 1]]`,
`‖A‖_F ≤ 2^C √|X|`, and `‖B‖_F ≤ 2^C √|Y|`. -/
theorem acceptProb_factorization [Fintype X] [Fintype Y] [DecidableEq Y]
    (P : QuantumProtocol X Y) :
    ∃ (N : ℕ) (A : Matrix X (Fin N) ℝ) (B : Matrix (Fin N) Y ℝ),
      A * B = Matrix.of P.acceptProb ∧
      frobNorm A ≤ (2 : ℝ) ^ P.cost * √(Fintype.card X : ℝ) ∧
      frobNorm B ≤ (2 : ℝ) ^ P.cost * √(Fintype.card Y : ℝ) := by
  classical
  by_cases hout : P.outputByBob = true
  · exact acceptProb_factorization_of_outputByBob P hout
  · have hout' : P.swap.outputByBob = true := by
      simp [swap_outputByBob, Bool.eq_false_iff.mpr hout]
    obtain ⟨N, A', B', hmul', hA', hB'⟩ := acceptProb_factorization_of_outputByBob P.swap hout'
    have hBtr : frobNorm B'ᵀ = frobNorm B' := by
      have hsq : frobNorm B'ᵀ ^ 2 = frobNorm B' ^ 2 := by
        rw [frobNorm_sq, frobNorm_sq, Finset.sum_comm]; rfl
      exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq
    have hAtr : frobNorm A'ᵀ = frobNorm A' := by
      have hsq : frobNorm A'ᵀ ^ 2 = frobNorm A' ^ 2 := by
        rw [frobNorm_sq, frobNorm_sq, Finset.sum_comm]; rfl
      exact (sq_eq_sq₀ (frobNorm_nonneg _) (frobNorm_nonneg _)).mp hsq
    refine ⟨N, B'ᵀ, A'ᵀ, ?_, ?_, ?_⟩
    · ext x y
      have h := congrFun (congrFun hmul' y) x
      rw [← Matrix.transpose_mul, Matrix.transpose_apply, h, Matrix.of_apply, acceptProb_swap]
      rfl
    · rw [hBtr]; simpa [swap_cost] using hB'
    · rw [hAtr]; simpa [swap_cost] using hA'

end QuantumProtocol

/-! ### Quantum communication complexity and the approximate trace norm method -/

section QuantumComplexity

variable {X Y X' Y' : Type*}

/-- The `ε`-error quantum communication complexity `Q*_ε(F) : ℕ∞` of a partial Boolean function
`F : X → Y → Option Bool` in Yao's model with arbitrary prior entanglement (`ff-rank.tex:2315`). -/
noncomputable def qcc (ε : ℝ) (F : X → Y → Option Bool) : ℕ∞ :=
  ⨅ (P : QuantumProtocol X Y) (_ : P.Solves ε F), (P.cost : ℕ∞)

/-- Upper bound on `qcc` from any valid quantum protocol. -/
theorem qcc_le_cost {ε : ℝ} {F : X → Y → Option Bool} {P : QuantumProtocol X Y}
    (hP : P.Solves ε F) :
    qcc ε F ≤ P.cost :=
  iInf₂_le P hP

/-- Lower bound on `qcc` from a uniform lower bound on all valid quantum protocols. -/
theorem le_qcc_of_forall {ε : ℝ} {F : X → Y → Option Bool} {k : ℕ∞}
    (h : ∀ P : QuantumProtocol X Y, P.Solves ε F → k ≤ P.cost) :
    k ≤ qcc ε F :=
  le_iInf₂ h

/-- Antitonicity of `qcc` in the error parameter `ε`. -/
theorem qcc_anti {ε ε' : ℝ} (hε : ε ≤ ε') (F : X → Y → Option Bool) :
    qcc ε' F ≤ qcc ε F :=
  le_iInf₂ fun _P hP ↦ qcc_le_cost (hP.mono hε)

/-- Communication-free reduction `F' ⪰ F` (`ff-rank.tex:2553`):
there exist `α : X → X'` and `β : Y → Y'` with `F(x, y) = F'(α x, β y)` whenever
`F(x, y) ≠ none`. -/
@[expose] def CommReduces (F : X → Y → Option Bool) (F' : X' → Y' → Option Bool) : Prop :=
  ∃ (α : X → X') (β : Y → Y'), ∀ x y b, F x y = some b → F' (α x) (β y) = some b

/-- A communication-free reduction `F ⪯ F'` implies `Q*_ε(F) ≤ Q*_ε(F')`. -/
theorem qcc_le_of_reduction {ε : ℝ} {F : X → Y → Option Bool} {F' : X' → Y' → Option Bool}
    (hred : CommReduces F F') :
    qcc ε F ≤ qcc ε F' := by
  obtain ⟨α, β, hαβ⟩ := hred
  refine le_iInf₂ fun P' hP' ↦ ?_
  let P : QuantumProtocol X Y :=
    { dA := P'.dA
      dB := P'.dB
      cost := P'.cost
      who := P'.who
      init := P'.init
      init_norm := P'.init_norm
      aliceStep := fun t h x ↦ P'.aliceStep t h (α x)
      aliceStep_unitary := fun t h x ↦ P'.aliceStep_unitary t h (α x)
      bobStep := fun t h y ↦ P'.bobStep t h (β y)
      bobStep_unitary := fun t h y ↦ P'.bobStep_unitary t h (β y)
      outputByBob := P'.outputByBob
      finalBob := fun y ↦ P'.finalBob (β y)
      finalBob_unitary := fun y ↦ P'.finalBob_unitary (β y)
      finalAlice := fun x ↦ P'.finalAlice (α x)
      finalAlice_unitary := fun x ↦ P'.finalAlice_unitary (α x) }
  have hst (x : X) (y : Y) : ∀ (t : ℕ) (ht : t ≤ P.cost),
      P.stateAt x y t ht = P'.stateAt (α x) (β y) t ht := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [QuantumProtocol.stateAt_succ, P]
      rw [ih (Nat.le_of_succ_le ht)]
  have hacc (x : X) (y : Y) : P.acceptProb x y = P'.acceptProb (α x) (β y) := by
    simp only [QuantumProtocol.acceptProb_eq_sum, QuantumProtocol.finalState_eq, P,
      hst x y P'.cost le_rfl]
  have hsol : P.Solves ε F := fun x y b hF ↦ by
    rw [hacc x y]; exact hP' (α x) (β y) b (hαβ x y b hF)
  exact qcc_le_cost hsol

/-- Negating the output of a partial Boolean function preserves `Q*_ε(F)`. -/
theorem qcc_neg (ε : ℝ) (F : X → Y → Option Bool) :
    qcc ε (fun x y ↦ (F x y).map (! ·)) = qcc ε F := by
  have hle (G : X → Y → Option Bool) :
      qcc ε (fun x y ↦ (G x y).map (! ·)) ≤ qcc ε G := by
    refine le_iInf₂ fun P hP ↦ ?_
    let swapA : Matrix (Fin P.dA × Bool) (Fin P.dA × Bool) ℂ :=
      Matrix.of fun ⟨a₁, m₁⟩ ⟨a₂, m₂⟩ ↦ if a₁ = a₂ ∧ m₁ = !m₂ then 1 else 0
    let swapB : Matrix (Bool × Fin P.dB) (Bool × Fin P.dB) ℂ :=
      Matrix.of fun ⟨m₁, b₁⟩ ⟨m₂, b₂⟩ ↦ if m₁ = !m₂ ∧ b₁ = b₂ then 1 else 0
    have hswapA_u : swapAᴴ * swapA = 1 := by
      ext ⟨a₁, m₁⟩ ⟨a₂, m₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapA, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type, Fintype.sum_bool]
      cases m₁ <;> cases m₂ <;> by_cases ha : a₁ = a₂ <;> simp [ha, eq_comm]
    have hswapB_u : swapBᴴ * swapB = 1 := by
      ext ⟨m₁, b₁⟩ ⟨m₂, b₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, swapB, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, Fintype.sum_prod_type, Fintype.sum_bool]
      cases m₁ <;> cases m₂ <;> by_cases hb : b₁ = b₂ <;> simp [hb, eq_comm]
    let Q : QuantumProtocol X Y :=
      { P with
        finalBob := fun y ↦ swapB * P.finalBob y
        finalBob_unitary := fun y ↦ by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc swapBᴴ,
            hswapB_u, Matrix.one_mul, P.finalBob_unitary y]
        finalAlice := fun x ↦ swapA * P.finalAlice x
        finalAlice_unitary := fun x ↦ by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc swapAᴴ,
            hswapA_u, Matrix.one_mul, P.finalAlice_unitary x] }
    have hacc (x : X) (y : Y) : Q.acceptProb x y = 1 - P.acceptProb x y := by
      have hst : Q.stateAt x y Q.cost le_rfl = P.stateAt x y P.cost le_rfl := by
        suffices ∀ (t : ℕ) (ht : t ≤ P.cost), Q.stateAt x y t ht = P.stateAt x y t ht from
          this P.cost le_rfl
        intro t ht
        induction t with
        | zero => rfl
        | succ t ih =>
          simp only [QuantumProtocol.stateAt_succ, Q]
          rw [ih (Nat.le_of_succ_le ht)]
      have hflip (a : Fin P.dA) (b : Fin P.dB) :
          (Q.finalState x y).ofLp (a, true, b) = (P.finalState x y).ofLp (a, false, b) := by
        simp only [QuantumProtocol.finalState_eq, Q, hst]
        split_ifs with hout
        · simp only [QuantumProtocol.liftBob_ofLp, Matrix.mul_apply, swapB, Matrix.of_apply,
            Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.not_false,
            reduceCtorEq, false_and, ↓reduceIte, zero_mul, true_and]
          simp
        · simp only [QuantumProtocol.liftAlice_ofLp, Matrix.mul_apply, swapA, Matrix.of_apply,
            Fintype.sum_prod_type, Fintype.sum_bool, Bool.not_true, Bool.not_false,
            reduceCtorEq, and_false, ↓reduceIte, zero_mul, and_true]
          simp
      have h1 := P.norm_sq_finalState x y
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type] at h1
      simp only [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib] at h1
      have hQ : Q.acceptProb x y =
          ∑ a : Fin P.dA, ∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, false, b)‖ ^ 2 := by
        simp only [QuantumProtocol.acceptProb_eq_sum, Q, hflip]
      have hPacc : P.acceptProb x y =
          ∑ a : Fin P.dA, ∑ b : Fin P.dB, ‖(P.finalState x y).ofLp (a, true, b)‖ ^ 2 := rfl
      linarith [h1, hQ, hPacc]
    have hsol : Q.Solves ε (fun x y ↦ (G x y).map (! ·)) := by
      intro x y b hG
      cases h : G x y with
      | none => simp [h] at hG
      | some b₀ =>
        simp only [h, Option.map_some, Option.some.injEq] at hG
        subst hG
        have hPb := hP x y b₀ h
        rw [hacc x y]
        cases b₀ <;> simp at hPb ⊢ <;> linarith
    exact qcc_le_cost (P := Q) hsol
  apply le_antisymm (hle F)
  have hinv : (fun x y ↦ ((F x y).map (! ·)).map (! ·)) = F := by
    ext x y; cases F x y <;> simp
  simpa only [hinv] using hle (fun x y ↦ (F x y).map (! ·))

/-- **Approximate trace norm method for quantum communication protocols**
(`thm:approx-trace-norm-method`, `ff-rank.tex:2348`): for any `ε ≥ 0` and any `ε`-error quantum
protocol `P` solving `F`, `4^{P.cost} ≥ ‖F‖_{Σ, 2ε} / (3 √(|X| |Y|))`. -/
theorem four_pow_cost_ge_approxTraceNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    {F : X → Y → Option Bool} {ε : ℝ} (hε : 0 ≤ ε)
    {P : QuantumProtocol X Y} (hP : P.Solves ε F) :
    approxTraceNorm F (2 * ε) / (3 * √((Fintype.card X : ℝ) * Fintype.card Y)) ≤
      (4 : ℝ) ^ P.cost := by
  classical
  by_cases hXY : Fintype.card X = 0 ∨ Fintype.card Y = 0
  · have hden : 3 * √((Fintype.card X : ℝ) * Fintype.card Y) = 0 := by
      rcases hXY with hX | hY
      · simp [hX]
      · simp [hY]
    rw [hden, div_zero]
    positivity
  · push Not at hXY
    have hXYpos : 0 < √((Fintype.card X : ℝ) * Fintype.card Y) :=
      Real.sqrt_pos.mpr (mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hXY.1)
        (by exact_mod_cast Nat.pos_of_ne_zero hXY.2))
    rw [div_le_iff₀ (by positivity)]
    let Pmat : Matrix X Y ℝ := Matrix.of P.acceptProb
    let J : Matrix X Y ℝ := Matrix.of fun _ _ ↦ 1
    let Mtilde : Matrix X Y ℝ := (2 : ℝ) • Pmat - J
    have happrox : IsApproxSign F (2 * ε) Mtilde := by
      constructor
      · intro x y b hF
        have hPb := hP x y b hF
        have h0 := P.acceptProb_nonneg x y
        have h1 := P.acceptProb_le_one x y
        simp only [Mtilde, Pmat, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul, signVal_eq_ite]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hPb ⊢
          rw [abs_le]; constructor <;> linarith
        · simp only [↓reduceIte] at hPb ⊢
          rw [abs_le]; constructor <;> linarith
      · intro x y _
        have h0 := P.acceptProb_nonneg x y
        have h1 := P.acceptProb_le_one x y
        simp only [Mtilde, Pmat, J, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply,
          smul_eq_mul]
        rw [abs_le]; constructor <;> linarith
    have hstep1 : approxTraceNorm F (2 * ε) ≤ traceNorm Mtilde :=
      approxTraceNorm_le_of_isApproxSign happrox
    obtain ⟨N, A, B, hAB, hAfrob, hBfrob⟩ := P.acceptProb_factorization
    have htr_le : traceNorm Mtilde ≤
        (2 * (4 : ℝ) ^ P.cost + 1) * √((Fintype.card X : ℝ) * Fintype.card Y) := by
      have hsub : traceNorm ((2 : ℝ) • Pmat - J) ≤ 2 * traceNorm Pmat + traceNorm J := by
        calc traceNorm ((2 : ℝ) • Pmat - J)
            = traceNorm ((2 : ℝ) • Pmat + (-J)) := by rw [sub_eq_add_neg]
          _ ≤ traceNorm ((2 : ℝ) • Pmat) + traceNorm (-J) := traceNorm_add_le _ _
          _ = 2 * traceNorm Pmat + traceNorm J := by
              rw [traceNorm_smul, traceNorm_neg, Real.norm_of_nonneg (by norm_num)]
      have hPi_le :
          traceNorm Pmat ≤ (4 : ℝ) ^ P.cost * √((Fintype.card X : ℝ) * Fintype.card Y) := by
        have hprod : traceNorm Pmat ≤ frobNorm A * frobNorm B := by
          change traceNorm (Matrix.of P.acceptProb) ≤ frobNorm A * frobNorm B
          rw [← hAB]; exact traceNorm_mul_le_frobNorm_mul_frobNorm A B
        have h4 : (2 : ℝ) ^ P.cost * (2 : ℝ) ^ P.cost = (4 : ℝ) ^ P.cost := by
          rw [← mul_pow]; norm_num
        calc traceNorm Pmat ≤ frobNorm A * frobNorm B := hprod
          _ ≤ ((2 : ℝ) ^ P.cost * √(Fintype.card X : ℝ)) *
                ((2 : ℝ) ^ P.cost * √(Fintype.card Y : ℝ)) :=
              mul_le_mul hAfrob hBfrob (frobNorm_nonneg B) (by positivity)
          _ = ((2 : ℝ) ^ P.cost * (2 : ℝ) ^ P.cost) *
                (√(Fintype.card X : ℝ) * √(Fintype.card Y : ℝ)) := by ring
          _ = (4 : ℝ) ^ P.cost * √((Fintype.card X : ℝ) * Fintype.card Y) := by
              rw [h4, ← Real.sqrt_mul (Nat.cast_nonneg _)]
      have hJ : traceNorm J = √((Fintype.card X : ℝ) * Fintype.card Y) := traceNorm_allOnes
      calc traceNorm Mtilde ≤ 2 * traceNorm Pmat + traceNorm J := hsub
        _ ≤ 2 * ((4 : ℝ) ^ P.cost * √((Fintype.card X : ℝ) * Fintype.card Y)) +
              √((Fintype.card X : ℝ) * Fintype.card Y) := by rw [hJ]; linarith
        _ = (2 * (4 : ℝ) ^ P.cost + 1) * √((Fintype.card X : ℝ) * Fintype.card Y) := by ring
    have h4ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ P.cost := one_le_pow₀ (by norm_num)
    calc approxTraceNorm F (2 * ε)
        ≤ (2 * (4 : ℝ) ^ P.cost + 1) * √((Fintype.card X : ℝ) * Fintype.card Y) :=
          hstep1.trans htr_le
      _ ≤ (4 : ℝ) ^ P.cost * (3 * √((Fintype.card X : ℝ) * Fintype.card Y)) := by
          nlinarith [hXYpos]

/-- **Approximate trace norm method** (`thm:approx-trace-norm-method`, `ff-rank.tex:2348`)
stated directly on `qcc ε F`: whenever `qcc ε F ≠ ⊤`,
`4^{(qcc ε F).toNat} ≥ ‖F‖_{Σ, 2ε} / (3 √(|X| |Y|))`. -/
theorem four_pow_qcc_ge_approxTraceNorm [Fintype X] [Fintype Y] [DecidableEq Y]
    {F : X → Y → Option Bool} {ε : ℝ} (hε : 0 ≤ ε)
    (hfin : qcc ε F ≠ ⊤) :
    approxTraceNorm F (2 * ε) / (3 * √((Fintype.card X : ℝ) * Fintype.card Y)) ≤
      (4 : ℝ) ^ (qcc ε F).toNat := by
  have hex : ∃ P : QuantumProtocol X Y, P.Solves ε F ∧ (P.cost : ℕ∞) = qcc ε F := by
    by_contra hnone
    push Not at hnone
    obtain ⟨c, hc⟩ := ENat.ne_top_iff_exists.mp hfin
    have hle : ((c + 1 : ℕ) : ℕ∞) ≤ qcc ε F := le_iInf₂ fun P hP ↦ by
      have hge : (c : ℕ∞) ≤ P.cost := hc ▸ qcc_le_cost hP
      have hne : (P.cost : ℕ∞) ≠ (c : ℕ∞) := fun heq ↦ hnone P hP (heq.trans hc)
      have hgt : c < P.cost := lt_of_le_of_ne (Nat.cast_le.mp hge) (fun h ↦ hne (by simp [h.symm]))
      exact_mod_cast hgt
    rw [← hc] at hle
    exact absurd (Nat.cast_le.mp hle) (by omega)
  obtain ⟨P, hP, hcost⟩ := hex
  have htoNat : (qcc ε F).toNat = P.cost := by rw [← hcost]; simp
  rw [htoNat]
  exact four_pow_cost_ge_approxTraceNorm hε hP

/-- Any partial Boolean function with both a horizontal flip and a vertical flip requires at
least `1` qubit of quantum communication for error `ε < 1/2` (no-signaling lower bound). -/
theorem one_le_qcc_of_flips {F : X → Y → Option Bool} {ε : ℝ} (hε : ε < 1 / 2)
    {x₁ x₂ : X} {y₁ y₂ : Y} {y₀ : Y} {x₀ : X}
    (hx : F x₁ y₀ = some false ∧ F x₂ y₀ = some true)
    (hy : F x₀ y₁ = some false ∧ F x₀ y₂ = some true) :
    (1 : ℕ∞) ≤ qcc ε F := by
  refine le_qcc_of_forall fun P hP ↦ ?_
  by_contra hlt
  have hcost : P.cost = 0 := by
    have : P.cost < 1 := by exact_mod_cast not_le.mp hlt
    omega
  by_cases hout : P.outputByBob = true
  · have hcA : QuantumProtocol.countAlice P P.cost le_rfl = 0 := by
      have := QuantumProtocol.countAlice_add_countBob P P.cost le_rfl
      omega
    have heq : P.acceptProb x₁ y₀ = P.acceptProb x₂ y₀ := by
      have hst : P.finalState x₁ y₀ = P.finalState x₂ y₀ := by
        simp only [QuantumProtocol.finalState_eq, hout, ↓reduceIte]
        congr 1
        ext ⟨a, m, b⟩
        rw [QuantumProtocol.stateAt_eq_sum_opA_opB, QuantumProtocol.stateAt_eq_sum_opA_opB]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp_rw [QuantumProtocol.opA_eq_one_of_countAlice_zero P x₁ P.cost le_rfl hcA h,
          QuantumProtocol.opA_eq_one_of_countAlice_zero P x₂ P.cost le_rfl hcA h]
      simp [QuantumProtocol.acceptProb_eq_sum, hst]
    have h1 := hP x₁ y₀ false hx.1
    have h2 := hP x₂ y₀ true hx.2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    simp only [↓reduceIte] at h2
    linarith
  · have hout' : P.outputByBob = false := Bool.eq_false_iff.mpr hout
    have hcB : QuantumProtocol.countBob P P.cost le_rfl = 0 := by
      have := QuantumProtocol.countAlice_add_countBob P P.cost le_rfl
      omega
    have heq : P.acceptProb x₀ y₁ = P.acceptProb x₀ y₂ := by
      have hst : P.finalState x₀ y₁ = P.finalState x₀ y₂ := by
        simp only [QuantumProtocol.finalState_eq, hout', Bool.false_eq_true, ↓reduceIte]
        congr 1
        ext ⟨a, m, b⟩
        rw [QuantumProtocol.stateAt_eq_sum_opA_opB, QuantumProtocol.stateAt_eq_sum_opA_opB]
        refine Finset.sum_congr rfl fun h _ ↦ ?_
        simp_rw [QuantumProtocol.opB_eq_one_of_countBob_zero P y₁ P.cost le_rfl hcB h,
          QuantumProtocol.opB_eq_one_of_countBob_zero P y₂ P.cost le_rfl hcB h]
      simp [QuantumProtocol.acceptProb_eq_sum, hst]
    have h1 := hP x₀ y₁ false hy.1
    have h2 := hP x₀ y₂ true hy.2
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    simp only [↓reduceIte] at h2
    linarith

end QuantumComplexity

end Papers.arxiv_2410_20094

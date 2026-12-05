module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huda Mahdi, Jan Sieber, Krasimira
   Tsaneva-Atanasova, "Alpha-Delta Transitions in Cortical Rhythms as grazing bifurcations",
   arXiv:2411.16449, https://arxiv.org/abs/2411.16449. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.LocalStability
public import Papers.arxiv_2411_16449.EquilibriumBranches

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linearized Jacobian, Characteristic Polynomial, and Singular-Limit Stability

This module formalizes the linearized Jacobian, characteristic polynomial, Index `0` Hurwitz
stability, and decoupled singular-limit eigenvalue counts of the six-dimensional dimensionless
Jansen–Rit ODE system (`\eqref{nondimwitheps}` and Table 3 of Mahdi, Sieber, and
Tsaneva-Atanasova, `arXiv:2411.16449`):
1. Exact `6 × 6` Jacobian `jacobian6D` and Fréchet derivative `hasFDerivAt_nondimPhaseField` of the
   phase-space vector field `nondimPhaseField Q ε`.
2. Closed-form characteristic polynomial
   `(λ + 1)^4 (λ + b*)^2 + k₁ k₂ (λ + 1)^2 - k₁ k₃ (λ + b*)^2`
   (`charpoly_secondOrderJacMatrix`, `charpoly_jacobian6D`).
3. **Index `0` (Hurwitz & local exponential stability)**: `isHurwitzStable_secondOrderJacMatrix`,
   asymptotic Hurwitz stability `eventually_isHurwitzStable_jacobian6D_off_threshold` off the
   switching hyperplanes as `ε → 0⁺`, and nonlinear Poincaré–Lyapunov exponential decay
   `localExpDecay_smoothEquilibrium` and `localExpDecay_smoothEquilibrium_off_threshold`.
4. **Decoupled singular-limit Index `1` & Index `2` and Hopf boundary**:
   `unstableRootCount_saddle_limit` (`K₁₂ = 0`, `K₁₃ > 1`),
   `unstableRootCount_hopfPseudo_limit` (`K₁₃ = 0`, `K₁₂ > b* (1 + b*)^2`), and the purely
   imaginary eigenvalue pair `λ = ± i √b*` at `K₁₂ = b* (1 + b*)^2`
   (`exists_purelyImaginary_root_hopf_boundary`).

## Main declarations

* `Papers.arxiv_2411_16449.secondOrderJacMatrix`, `Papers.arxiv_2411_16449.jacobian6D`,
  `Papers.arxiv_2411_16449.jacobianCharpolyPoly`.
* `Papers.arxiv_2411_16449.charpoly_secondOrderJacMatrix`,
  `Papers.arxiv_2411_16449.charpoly_jacobian6D`,
  `Papers.arxiv_2411_16449.hasFDerivAt_nondimPhaseField`.
* `Papers.arxiv_2411_16449.isHurwitzStable_secondOrderJacMatrix`,
  `Papers.arxiv_2411_16449.eventually_isHurwitzStable_jacobian6D_along`,
  `Papers.arxiv_2411_16449.eventually_isHurwitzStable_jacobian6D_off_threshold`,
  `Papers.arxiv_2411_16449.localExpDecay_smoothEquilibrium`,
  `Papers.arxiv_2411_16449.localExpDecay_smoothEquilibrium_off_threshold`.
* `Papers.arxiv_2411_16449.unstableRootCount_saddle_limit`,
  `Papers.arxiv_2411_16449.unstableRootCount_hopfPseudo_limit`,
  `Papers.arxiv_2411_16449.exists_purelyImaginary_root_hopf_boundary`.

## Source correspondence

* `main.tex`, Section 3.3 (`\label{subsec:Equilibria in the  limit}`,
  Table 3 `\label{tab:xeqresults}`).

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Polynomial Topology
open scoped Matrix

namespace Papers.arxiv_2411_16449

/-! ### 1. Six-Dimensional Jacobian and Characteristic Polynomial -/

/-- Second-order coupled linear-oscillator Jacobian matrix `J(b*, k₁, k₂, k₃)` on `Fin 6 → ℝ`. -/
def secondOrderJacMatrix (b k1 k2 k3 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![0, 0, 0, 1, 0, 0;
     0, 0, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1;
     -1, -k1, k1, -2, 0, 0;
     k2, -(b ^ 2), 0, 0, -(2 * b), 0;
     k3, 0, -1, 0, 0, -2]

/-- Pyramidal activation derivative gain `k₁ = (2 / G) S'_{ε/a₁}(y₃ - y₂ - y_{0,1})`. -/
noncomputable def gainK1 (Q : NondimParams) (ε y2 y3 : ℝ) : ℝ :=
  (2 / Q.G) * deriv (dimlessSigm (ε / Q.a1)) (y3 - y2 - Q.y01)

theorem gainK1_def (Q : NondimParams) (ε y2 y3 : ℝ) :
    gainK1 Q ε y2 y3 = (2 / Q.G) * deriv (dimlessSigm (ε / Q.a1)) (y3 - y2 - Q.y01) := rfl

/-- Inhibitory interneuron derivative gain `k₂ = 2 b* α₄ S'_{ε/a₂}(y₁ - y_{0,2})`. -/
noncomputable def gainK2 (Q : NondimParams) (ε y1 : ℝ) : ℝ :=
  2 * Q.bStar * Q.alpha4 * deriv (dimlessSigm (ε / Q.a2)) (y1 - Q.y02)

theorem gainK2_def (Q : NondimParams) (ε y1 : ℝ) :
    gainK2 Q ε y1 = 2 * Q.bStar * Q.alpha4 * deriv (dimlessSigm (ε / Q.a2)) (y1 - Q.y02) := rfl

/-- Excitatory interneuron derivative gain `k₃ = (2 α₂ / G) S'_{ε/a₃}(y₁ - y_{0,3})`. -/
noncomputable def gainK3 (Q : NondimParams) (ε y1 : ℝ) : ℝ :=
  (2 * Q.alpha2 / Q.G) * deriv (dimlessSigm (ε / Q.a3)) (y1 - Q.y03)

theorem gainK3_def (Q : NondimParams) (ε y1 : ℝ) :
    gainK3 Q ε y1 = (2 * Q.alpha2 / Q.G) * deriv (dimlessSigm (ε / Q.a3)) (y1 - Q.y03) := rfl

/-- Exact `6 × 6` Jacobian matrix of `nondimPhaseField Q ε` at `(y₁, y₂, y₃, v₁, v₂, v₃)`. -/
noncomputable def jacobian6D (Q : NondimParams) (ε y1 y2 y3 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  secondOrderJacMatrix Q.bStar (gainK1 Q ε y2 y3) (gainK2 Q ε y1) (gainK3 Q ε y1)

theorem jacobian6D_def (Q : NondimParams) (ε y1 y2 y3 : ℝ) :
    jacobian6D Q ε y1 y2 y3 =
      secondOrderJacMatrix Q.bStar (gainK1 Q ε y2 y3) (gainK2 Q ε y1) (gainK3 Q ε y1) := rfl

/-- Closed-form characteristic polynomial
`(X + 1)^4 (X + b*)^2 + K₁₂ (X + 1)^2 - K₁₃ (X + b*)^2`. -/
noncomputable def jacobianCharpolyPoly (b K12 K13 : ℝ) : ℝ[X] :=
  (X + 1) ^ 4 * (X + C b) ^ 2 + C K12 * (X + 1) ^ 2 - C K13 * (X + C b) ^ 2

theorem jacobianCharpolyPoly_def (b K12 K13 : ℝ) :
    jacobianCharpolyPoly b K12 K13 =
      (X + 1) ^ 4 * (X + C b) ^ 2 + C K12 * (X + 1) ^ 2 - C K13 * (X + C b) ^ 2 := rfl

private lemma det_fromBlocks_zero_one_neg_one_zero (S : Type*) [CommRing S] :
    (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) S) (1 : Matrix (Fin 3) (Fin 3) S) (-1) 0).det =
      1 := by
  let M : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) S :=
    Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) S) 1 (-1) 0
  let σ : Equiv.Perm (Fin 3 ⊕ Fin 3) := Equiv.sumComm (Fin 3) (Fin 3)
  have hσ : σ =
      Equiv.swap (Sum.inl (0 : Fin 3)) (Sum.inr 0) *
      Equiv.swap (Sum.inl (1 : Fin 3)) (Sum.inr 1) *
      Equiv.swap (Sum.inl (2 : Fin 3)) (Sum.inr 2) := by
    ext x
    rcases x with i | i <;> fin_cases i <;> rfl
  have hsign : Equiv.Perm.sign σ = -1 := by
    rw [hσ, map_mul, map_mul,
      Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide),
      Equiv.Perm.sign_swap (by decide)]
    norm_num
  have hsub : M.submatrix σ id =
      Matrix.fromBlocks (-1 : Matrix (Fin 3) (Fin 3) S) 0 0 (1 : Matrix (Fin 3) (Fin 3) S) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;> simp [M, σ, Matrix.one_apply]
  have hdet := congrArg Matrix.det hsub
  rw [Matrix.det_permute, hsign, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one,
    neg_mul, one_mul, Matrix.det_fromBlocks_zero₁₂, Matrix.det_neg, Matrix.det_one,
    Fintype.card_fin, mul_one] at hdet
  norm_num at hdet
  exact hdet

private lemma det_fromBlocks_neg_one {S : Type*} [CommRing S]
    (P Q R : Matrix (Fin 3) (Fin 3) S) :
    (Matrix.fromBlocks P (-1) Q R).det = (R * P + Q).det := by
  have hJ : (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) S) 1 (-1) P).det = 1 := by
    have hmul : Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) S) 1 (-1) 0 *
        Matrix.fromBlocks 1 (-P) 0 1 = Matrix.fromBlocks 0 1 (-1) P := by
      rw [Matrix.fromBlocks_multiply]
      simp
    rw [← hmul, Matrix.det_mul, det_fromBlocks_zero_one_neg_one_zero S,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one, mul_one]
  have hprod : Matrix.fromBlocks P (-1) Q R * Matrix.fromBlocks 0 1 (-1) P =
      Matrix.fromBlocks 1 0 (-R) (R * P + Q) := by
    rw [Matrix.fromBlocks_multiply]
    simp [add_comm]
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, hJ, mul_one, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at hdet
  exact hdet

/-- Exact `6 × 6` characteristic polynomial of `secondOrderJacMatrix b k1 k2 k3`. -/
theorem charpoly_secondOrderJacMatrix (b k1 k2 k3 : ℝ) :
    (secondOrderJacMatrix b k1 k2 k3).charpoly =
      jacobianCharpolyPoly b (k1 * k2) (k1 * k3) := by
  let K : Matrix (Fin 3) (Fin 3) ℝ :=
    !![-1, -k1, k1; k2, -(b ^ 2), 0; k3, 0, -1]
  let D : Matrix (Fin 3) (Fin 3) ℝ :=
    !![2, 0, 0; 0, 2 * b, 0; 0, 0, 2]
  have hs0 : finSumFinEquiv.symm (0 : Fin (3 + 3)) = Sum.inl 0 := rfl
  have hs1 : finSumFinEquiv.symm (1 : Fin (3 + 3)) = Sum.inl 1 := rfl
  have hs2 : finSumFinEquiv.symm (2 : Fin (3 + 3)) = Sum.inl 2 := rfl
  have hs3 : finSumFinEquiv.symm (3 : Fin (3 + 3)) = Sum.inr 0 := rfl
  have hs4 : finSumFinEquiv.symm (4 : Fin (3 + 3)) = Sum.inr 1 := rfl
  have hs5 : finSumFinEquiv.symm (5 : Fin (3 + 3)) = Sum.inr 2 := rfl
  have hreidx : Matrix.reindex finSumFinEquiv finSumFinEquiv
      (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 K (-D)) =
      secondOrderJacMatrix b k1 k2 k3 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.reindex_apply, hs0, hs1, hs2, hs3, hs4, hs5, K, D, secondOrderJacMatrix]
  rw [← hreidx, Matrix.charpoly_reindex, Matrix.charpoly]
  have hcm : (Matrix.fromBlocks (0 : Matrix (Fin 3) (Fin 3) ℝ) 1 K (-D)).charmatrix =
      Matrix.fromBlocks (Matrix.scalar (Fin 3) (X : ℝ[X])) (-1)
        (-(C : ℝ →+* ℝ[X]).mapMatrix K)
        (Matrix.scalar (Fin 3) (X : ℝ[X]) + (C : ℝ →+* ℝ[X]).mapMatrix D) := by
    refine Matrix.ext fun i j ↦ ?_
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, Matrix.one_apply]
  rw [hcm, det_fromBlocks_neg_one, jacobianCharpolyPoly_def]
  have hmat : ((Matrix.scalar (Fin 3) (X : ℝ[X]) + (C : ℝ →+* ℝ[X]).mapMatrix D) *
      Matrix.scalar (Fin 3) (X : ℝ[X]) + -(C : ℝ →+* ℝ[X]).mapMatrix K) =
      !![(X + 1) ^ 2, C k1, -C k1;
         -C k2, (X + C b) ^ 2, 0;
         -C k3, 0, (X + 1) ^ 2] := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [K, D, map_ofNat] <;>
      ring
  rw [hmat]
  simp [Matrix.det_fin_three]
  ring

/-- Exact `6 × 6` characteristic polynomial of `jacobian6D Q ε y1 y2 y3`. -/
theorem charpoly_jacobian6D (Q : NondimParams) (ε y1 y2 y3 : ℝ) :
    (jacobian6D Q ε y1 y2 y3).charpoly =
      jacobianCharpolyPoly Q.bStar
        (gainK1 Q ε y2 y3 * gainK2 Q ε y1)
        (gainK1 Q ε y2 y3 * gainK3 Q ε y1) :=
  charpoly_secondOrderJacMatrix Q.bStar _ _ _

/-- Fréchet derivative of `nondimPhaseField Q ε` at any `x : Fin 6 → ℝ` for `ε ≠ 0` and
valid `Q`. -/
theorem hasFDerivAt_nondimPhaseField {Q : NondimParams} (hQ : Q.IsValid) {ε : ℝ}
    (hε : ε ≠ 0) (x : Fin 6 → ℝ) :
    HasFDerivAt (nondimPhaseField Q ε)
      (jacobian6D Q ε (x 0) (x 1) (x 2)).mulVecLin.toContinuousLinearMap x := by
  have ha1 : ε / Q.a1 ≠ 0 := div_ne_zero hε hQ.2.2.2.2.2.2.2.2.1.ne'
  have ha2 : ε / Q.a2 ≠ 0 := div_ne_zero hε hQ.2.2.2.2.2.2.2.2.2.1.ne'
  have ha3 : ε / Q.a3 ≠ 0 := div_ne_zero hε hQ.2.2.2.2.2.2.2.2.2.2.ne'
  let p : Fin 6 → (Fin 6 → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i
  have hp : ∀ i : Fin 6, HasFDerivAt (fun z : Fin 6 → ℝ ↦ z i) (p i) x :=
    fun i ↦ (p i).hasFDerivAt
  have hd1 : HasDerivAt (dimlessSigm (ε / Q.a1))
      (deriv (dimlessSigm (ε / Q.a1)) (x 2 - x 1 - Q.y01)) (x 2 - x 1 - Q.y01) :=
    (hasDerivAt_dimlessSigm ha1 _).deriv ▸ hasDerivAt_dimlessSigm ha1 _
  have hd2 : HasDerivAt (dimlessSigm (ε / Q.a2))
      (deriv (dimlessSigm (ε / Q.a2)) (x 0 - Q.y02)) (x 0 - Q.y02) :=
    (hasDerivAt_dimlessSigm ha2 _).deriv ▸ hasDerivAt_dimlessSigm ha2 _
  have hd3 : HasDerivAt (dimlessSigm (ε / Q.a3))
      (deriv (dimlessSigm (ε / Q.a3)) (x 0 - Q.y03)) (x 0 - Q.y03) :=
    (hasDerivAt_dimlessSigm ha3 _).deriv ▸ hasDerivAt_dimlessSigm ha3 _
  have hf3 : HasFDerivAt (fun z : Fin 6 → ℝ ↦ nondimPhaseField Q ε z 3)
      ((2 / Q.G) • (deriv (dimlessSigm (ε / Q.a1)) (x 2 - x 1 - Q.y01) • (p 2 - p 1)) -
        (2 : ℝ) • p 3 - p 0) x := by
    have hcomp := hd1.comp_hasFDerivAt x (((hp 2).sub (hp 1)).sub_const Q.y01)
    exact ((hcomp.const_mul (2 / Q.G)).sub ((hp 3).const_mul 2)).sub (hp 0)
  have hf4 : HasFDerivAt (fun z : Fin 6 → ℝ ↦ nondimPhaseField Q ε z 4)
      ((2 * Q.bStar * Q.alpha4) • (deriv (dimlessSigm (ε / Q.a2)) (x 0 - Q.y02) • p 0) -
        (2 * Q.bStar) • p 4 - (Q.bStar ^ 2) • p 1) x := by
    have hcomp := hd2.comp_hasFDerivAt x ((hp 0).sub_const Q.y02)
    exact ((hcomp.const_mul (2 * Q.bStar * Q.alpha4)).sub
      ((hp 4).const_mul (2 * Q.bStar))).sub ((hp 1).const_mul (Q.bStar ^ 2))
  have hf5 : HasFDerivAt (fun z : Fin 6 → ℝ ↦ nondimPhaseField Q ε z 5)
      ((2 * Q.alpha2 / Q.G) • (deriv (dimlessSigm (ε / Q.a3)) (x 0 - Q.y03) • p 0) -
        (2 : ℝ) • p 5 - p 2) x := by
    have hcomp := hd3.comp_hasFDerivAt x ((hp 0).sub_const Q.y03)
    exact ((hcomp.const_mul (2 * Q.alpha2 / Q.G)).sub ((hp 5).const_mul 2)).sub (hp 2)
  have hpi : HasFDerivAt (fun z : Fin 6 → ℝ ↦ fun i : Fin 6 ↦ nondimPhaseField Q ε z i)
      (ContinuousLinearMap.pi fun i : Fin 6 ↦ match i with
        | 0 => p 3
        | 1 => p 4
        | 2 => p 5
        | 3 => (2 / Q.G) • (deriv (dimlessSigm (ε / Q.a1)) (x 2 - x 1 - Q.y01) • (p 2 - p 1)) -
            (2 : ℝ) • p 3 - p 0
        | 4 => (2 * Q.bStar * Q.alpha4) • (deriv (dimlessSigm (ε / Q.a2)) (x 0 - Q.y02) • p 0) -
            (2 * Q.bStar) • p 4 - (Q.bStar ^ 2) • p 1
        | 5 => (2 * Q.alpha2 / Q.G) • (deriv (dimlessSigm (ε / Q.a3)) (x 0 - Q.y03) • p 0) -
            (2 : ℝ) • p 5 - p 2) x := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hp 3
    · exact hp 4
    · exact hp 5
    · exact hf3
    · exact hf4
    · exact hf5
  refine hpi.congr_fderiv ?_
  ext v i
  fin_cases i <;>
    simp [jacobian6D, secondOrderJacMatrix, gainK1, gainK2, gainK3, p,
      Matrix.mulVec, dotProduct, Fin.sum_univ_six] <;> ring

/-! ### 2. Index `0`: Hurwitz Stability and Local Exponential Decay Off Thresholds -/

/-- **Index `0` (Hurwitz stability criterion)**: whenever `b* > 0`, `k₁, k₂, k₃ ≥ 0`, and
`k₁ k₃ (b*)^2 + k₁ k₂ < (b*)^2`, all six eigenvalues of `secondOrderJacMatrix b k1 k2 k3` have
strictly negative real part (`Matrix.IsHurwitzStable`). -/
theorem isHurwitzStable_secondOrderJacMatrix {b k1 k2 k3 : ℝ} (hb : 0 < b)
    (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3)
    (hsmall : k1 * k3 * b ^ 2 + k1 * k2 < b ^ 2) :
    (secondOrderJacMatrix b k1 k2 k3).IsHurwitzStable := by
  rw [Matrix.isHurwitzStable_iff]
  intro z hz
  rw [charpoly_secondOrderJacMatrix, jacobianCharpolyPoly_def] at hz
  by_contra hge
  have hzre : 0 ≤ z.re := not_lt.mp hge
  have h1 : 1 ≤ ‖z + 1‖ := by
    have hre : (1 : ℝ) ≤ (z + 1).re := by simp [hzre]
    exact hre.trans (Complex.re_le_norm _)
  have hb' : b ≤ ‖z + (b : ℂ)‖ := by
    have hre : b ≤ (z + (b : ℂ)).re := by simp [hzre]
    exact hre.trans (Complex.re_le_norm _)
  have h1sq : 1 ≤ ‖z + 1‖ ^ 2 := by nlinarith
  have hbsq : b ^ 2 ≤ ‖z + (b : ℂ)‖ ^ 2 := by nlinarith
  have hnorm_b_pos : 0 < ‖z + (b : ℂ)‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le hb hb')
  have hnorm_1_pos : 0 < ‖z + 1‖ ^ 2 := sq_pos_of_pos (lt_of_lt_of_le zero_lt_one h1)
  have heq : (z + 1) ^ 4 * (z + (b : ℂ)) ^ 2 =
      ((k1 * k3 : ℝ) : ℂ) * (z + (b : ℂ)) ^ 2 - ((k1 * k2 : ℝ) : ℂ) * (z + 1) ^ 2 := by
    simp only [map_sub, map_add, map_mul, map_pow, map_one,
      Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap, Complex.ofReal_mul] at hz ⊢
    linear_combination hz
  have hnorm : ‖z + 1‖ ^ 4 * ‖z + (b : ℂ)‖ ^ 2 ≤
      k1 * k3 * ‖z + (b : ℂ)‖ ^ 2 + k1 * k2 * ‖z + 1‖ ^ 2 := by
    have hL : ‖(z + 1) ^ 4 * (z + (b : ℂ)) ^ 2‖ = ‖z + 1‖ ^ 4 * ‖z + (b : ℂ)‖ ^ 2 := by
      simp
    rw [← hL, heq]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_pow, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hk1 hk3), abs_of_nonneg (mul_nonneg hk1 hk2)]
  have hmul : b ^ 2 * (‖z + 1‖ ^ 4 * ‖z + (b : ℂ)‖ ^ 2) ≤
      (k1 * k3 * b ^ 2 + k1 * k2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) := by
    have h1' := mul_le_mul_of_nonneg_left hnorm (sq_nonneg b)
    have h2' : b ^ 2 * (k1 * k3 * ‖z + (b : ℂ)‖ ^ 2) ≤
        (k1 * k3 * b ^ 2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) := by
      calc b ^ 2 * (k1 * k3 * ‖z + (b : ℂ)‖ ^ 2)
          = (k1 * k3 * b ^ 2 * ‖z + (b : ℂ)‖ ^ 2) * 1 := by ring
        _ ≤ (k1 * k3 * b ^ 2 * ‖z + (b : ℂ)‖ ^ 2) * ‖z + 1‖ ^ 2 :=
            mul_le_mul_of_nonneg_left h1sq (by positivity)
        _ = (k1 * k3 * b ^ 2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) := by ring
    have h3' : b ^ 2 * (k1 * k2 * ‖z + 1‖ ^ 2) ≤
        (k1 * k2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) := by
      calc b ^ 2 * (k1 * k2 * ‖z + 1‖ ^ 2)
          = (k1 * k2 * ‖z + 1‖ ^ 2) * b ^ 2 := by ring
        _ ≤ (k1 * k2 * ‖z + 1‖ ^ 2) * ‖z + (b : ℂ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hbsq (by positivity)
        _ = (k1 * k2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) := by ring
    linarith
  have hle1 : b ^ 2 * ‖z + 1‖ ^ 2 ≤ k1 * k3 * b ^ 2 + k1 * k2 := by
    have hmul' : (b ^ 2 * ‖z + 1‖ ^ 2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) ≤
        (k1 * k3 * b ^ 2 + k1 * k2) * (‖z + 1‖ ^ 2 * ‖z + (b : ℂ)‖ ^ 2) := by
      linarith
    exact le_of_mul_le_mul_right hmul' (mul_pos hnorm_1_pos hnorm_b_pos)
  nlinarith

private lemma exp_div_one_add_exp_sq_le (x : ℝ) :
    Real.exp x / (1 + Real.exp x) ^ 2 ≤ Real.exp (-|x|) := by
  rcases le_total x 0 with hx | hx
  · rw [abs_of_nonpos hx, neg_neg]
    refine div_le_of_le_mul₀ (by positivity) (Real.exp_pos x).le ?_
    have h1 : (1 : ℝ) ≤ (1 + Real.exp x) ^ 2 := by nlinarith [Real.exp_pos x]
    simpa using mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
  · rw [abs_of_nonneg hx]
    have hmul : Real.exp x ≤ Real.exp (-x) * (1 + Real.exp x) ^ 2 := by
      calc Real.exp x
          = Real.exp x * (Real.exp x * Real.exp (-x)) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ = Real.exp (-x) * (Real.exp x * Real.exp x) := by ring
        _ ≤ Real.exp (-x) * (1 + Real.exp x) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos (-x)).le
            nlinarith [Real.exp_pos x]
    exact (div_le_iff₀ (by positivity)).mpr hmul

/-- Exponential tail bound on `deriv (dimlessSigm (ε / a)) c` when `|c| ≥ d > 0`. -/
theorem deriv_dimlessSigm_le_of_le_abs {a d c ε : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hε : 0 < ε) (hcd : d ≤ |c|) :
    deriv (dimlessSigm (ε / a)) c ≤ (1 / d) * ((d * a / ε) ^ 1 * Real.exp (-(d * a / ε))) := by
  have hεa : 0 < ε / a := div_pos hε ha
  rw [(hasDerivAt_dimlessSigm hεa.ne' c).deriv]
  set x : ℝ := -c / (ε / a)
  have hx_ge : d * a / ε ≤ |x| := by
    have habs : |x| = |c| * a / ε := by
      simp only [x, abs_div, abs_neg, abs_of_pos ha, abs_of_pos hε]
      field_simp [ha.ne', hε.ne']
    rw [habs]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcd ha.le) hε.le
  have hexp_le : Real.exp x / (1 + Real.exp x) ^ 2 ≤ Real.exp (-(d * a / ε)) :=
    (exp_div_one_add_exp_sq_le x).trans (Real.exp_le_exp.mpr (neg_le_neg hx_ge))
  have hdiv : Real.exp x / ((ε / a) * (1 + Real.exp x) ^ 2) =
      (a / ε) * (Real.exp x / (1 + Real.exp x) ^ 2) := by
    field_simp [ha.ne', hε.ne']
  have hrhs : (a / ε) * Real.exp (-(d * a / ε)) =
      (1 / d) * ((d * a / ε) ^ 1 * Real.exp (-(d * a / ε))) := by
    field_simp [hd.ne', hε.ne']
  rw [hdiv, ← hrhs]
  exact mul_le_mul_of_nonneg_left hexp_le (by positivity)

/-- Sigmoid derivative vanishes as `ε → 0⁺` along any family `c(ε)` bounded away from `0`. -/
theorem tendsto_deriv_dimlessSigm_nhdsGT_zero {a : ℝ} {c : ℝ → ℝ} {d : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hc : ∀ᶠ ε : ℝ in 𝓝[>] 0, d ≤ |c ε|) :
    Tendsto (fun ε : ℝ ↦ deriv (dimlessSigm (ε / a)) (c ε)) (𝓝[>] 0) (𝓝 0) := by
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have h_le : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      deriv (dimlessSigm (ε / a)) (c ε) ≤
        (1 / d) * ((d * a / ε) ^ 1 * Real.exp (-(d * a / ε))) :=
    (hc.and hpos_eps).mono fun ε ⟨hcd, hε⟩ ↦ deriv_dimlessSigm_le_of_le_abs ha hd hε hcd
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ deriv (dimlessSigm (ε / a)) (c ε) := by
    refine hpos_eps.mono fun ε hε ↦ ?_
    rw [(hasDerivAt_dimlessSigm (div_pos hε ha).ne' (c ε)).deriv]
    positivity
  have hu : Tendsto (fun ε : ℝ ↦ d * a / ε) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < d * a))
  have hlim : Tendsto
      (fun ε : ℝ ↦ (1 / d) * ((d * a / ε) ^ 1 * Real.exp (-(d * a / ε))))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul (1 / d)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim hnonneg h_le

/-- **Asymptotic Hurwitz stability along families off the three switching hyperplanes**: whenever
`(y₁(ε), y₂(ε), y₃(ε)) → (y₁*, y₂*, y₃*)` as `ε → 0⁺` with `(y₁*, y₂*, y₃*)` strictly off the
switching hyperplanes `y₃ - y₂ = y_{0,1}`, `y₁ = y_{0,2}`, and `y₁ = y_{0,3}`, all six
eigenvalues of `jacobian6D Q ε (y₁ ε) (y₂ ε) (y₃ ε)` have strictly negative real part for
sufficiently small `ε > 0`. -/
theorem eventually_isHurwitzStable_jacobian6D_along {Q : NondimParams} (hQ : Q.IsValid)
    {y1 y2 y3 : ℝ → ℝ} {y1Star y2Star y3Star : ℝ}
    (ht1 : Tendsto y1 (𝓝[>] 0) (𝓝 y1Star))
    (ht2 : Tendsto y2 (𝓝[>] 0) (𝓝 y2Star))
    (ht3 : Tendsto y3 (𝓝[>] 0) (𝓝 y3Star))
    (h1 : y3Star - y2Star ≠ Q.y01) (h2 : y1Star ≠ Q.y02) (h3 : y1Star ≠ Q.y03) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) * Q.bStar ^ 2 +
        gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) < Q.bStar ^ 2 ∧
      (jacobian6D Q ε (y1 ε) (y2 ε) (y3 ε)).IsHurwitzStable := by
  have hb := hQ.bStar_pos
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  have hc1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |y3Star - y2Star - Q.y01| / 2 ≤ |y3 ε - y2 ε - Q.y01| :=
    ((ht3.sub ht2).sub_const Q.y01).norm.eventually
      (Ici_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr h1))))
  have hc2 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |y1Star - Q.y02| / 2 ≤ |y1 ε - Q.y02| :=
    (ht1.sub_const Q.y02).norm.eventually
      (Ici_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr h2))))
  have hc3 : ∀ᶠ ε : ℝ in 𝓝[>] 0, |y1Star - Q.y03| / 2 ≤ |y1 ε - Q.y03| :=
    (ht1.sub_const Q.y03).norm.eventually
      (Ici_mem_nhds (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr h3))))
  have hk1 : Tendsto (fun ε : ℝ ↦ gainK1 Q ε (y2 ε) (y3 ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [gainK1] using (tendsto_deriv_dimlessSigm_nhdsGT_zero ha1
      (half_pos (abs_pos.mpr (sub_ne_zero.mpr h1))) hc1).const_mul (2 / Q.G)
  have hk2 : Tendsto (fun ε : ℝ ↦ gainK2 Q ε (y1 ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [gainK2] using (tendsto_deriv_dimlessSigm_nhdsGT_zero ha2
      (half_pos (abs_pos.mpr (sub_ne_zero.mpr h2))) hc2).const_mul (2 * Q.bStar * Q.alpha4)
  have hk3 : Tendsto (fun ε : ℝ ↦ gainK3 Q ε (y1 ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa [gainK3] using (tendsto_deriv_dimlessSigm_nhdsGT_zero ha3
      (half_pos (abs_pos.mpr (sub_ne_zero.mpr h3))) hc3).const_mul (2 * Q.alpha2 / Q.G)
  have hcomb : Tendsto (fun ε : ℝ ↦
      gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) * Q.bStar ^ 2 +
      gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε)) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((hk1.mul hk3).mul_const (Q.bStar ^ 2)).add (hk1.mul hk2)
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      gainK1 Q ε (y2 ε) (y3 ε) * gainK3 Q ε (y1 ε) * Q.bStar ^ 2 +
      gainK1 Q ε (y2 ε) (y3 ε) * gainK2 Q ε (y1 ε) < Q.bStar ^ 2 :=
    hcomb.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Q.bStar ^ 2))
  have hnonneg : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      0 ≤ gainK1 Q ε (y2 ε) (y3 ε) ∧ 0 ≤ gainK2 Q ε (y1 ε) ∧ 0 ≤ gainK3 Q ε (y1 ε) := by
    refine Filter.Eventually.mono self_mem_nhdsWithin fun ε (hε : 0 < ε) ↦ ?_
    have hG := hQ.G_pos; have hα2 := hQ.alpha2_pos; have hα4 := hQ.alpha4_pos
    have hd1 : 0 ≤ deriv (dimlessSigm (ε / Q.a1)) (y3 ε - y2 ε - Q.y01) := by
      rw [(hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv]
      positivity
    have hd2 : 0 ≤ deriv (dimlessSigm (ε / Q.a2)) (y1 ε - Q.y02) := by
      rw [(hasDerivAt_dimlessSigm (div_pos hε ha2).ne' _).deriv]
      positivity
    have hd3 : 0 ≤ deriv (dimlessSigm (ε / Q.a3)) (y1 ε - Q.y03) := by
      rw [(hasDerivAt_dimlessSigm (div_pos hε ha3).ne' _).deriv]
      positivity
    exact ⟨mul_nonneg (by positivity) hd1, mul_nonneg (by positivity) hd2,
      mul_nonneg (by positivity) hd3⟩
  refine (hnonneg.and hsmall).mono fun ε ⟨⟨h1n, h2n, h3n⟩, hs⟩ ↦
    ⟨hs, isHurwitzStable_secondOrderJacMatrix hb h1n h2n h3n hs⟩

/-- **Asymptotic Hurwitz stability at fixed points off all three switching hyperplanes**:
whenever `(y₁, y₂, y₃)` avoids the switching surfaces `y₃ - y₂ = y_{0,1}`, `y₁ = y_{0,2}`,
and `y₁ = y_{0,3}`, all six eigenvalues of `jacobian6D Q ε y1 y2 y3` have strictly negative real
part for sufficiently small `ε > 0`. -/
theorem eventually_isHurwitzStable_jacobian6D_off_threshold {Q : NondimParams} (hQ : Q.IsValid)
    {y1 y2 y3 : ℝ} (h1 : y3 - y2 ≠ Q.y01) (h2 : y1 ≠ Q.y02) (h3 : y1 ≠ Q.y03) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, (jacobian6D Q ε y1 y2 y3).IsHurwitzStable :=
  (eventually_isHurwitzStable_jacobian6D_along hQ tendsto_const_nhds tendsto_const_nhds
    tendsto_const_nhds h1 h2 h3).mono fun _ h ↦ h.2

/-- **Poincaré–Lyapunov local exponential stability of smooth equilibria (Index `0`)**:
for any smooth equilibrium state `x₀ = ![y₁, y₂, y₃, 0, 0, 0]` of `nondimPhaseField Q ε` with
`ε > 0` satisfying `k₁ k₃ (b*)^2 + k₁ k₂ < (b*)^2`, solutions starting sufficiently close to
`x₀` remain in the prescribed `r`-ball and decay exponentially to `x₀`. -/
theorem localExpDecay_smoothEquilibrium {Q : NondimParams} (hQ : Q.IsValid)
    {ε r y1 y2 y3 : ℝ} (hε : 0 < ε) (hr : 0 < r)
    (heq : IsSmoothEquilibrium Q ε y1 y2 y3)
    (hsmall : gainK1 Q ε y2 y3 * gainK3 Q ε y1 * Q.bStar ^ 2 +
      gainK1 Q ε y2 y3 * gainK2 Q ε y1 < Q.bStar ^ 2) :
    let x₀ : Fin 6 → ℝ := ![y1, y2, y3, 0, 0, 0]
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ x : ℝ → Fin 6 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt x (nondimPhaseField Q ε (x t)) (Set.Ici 0) t) →
        ‖x 0 - x₀‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
          ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  intro x₀
  have hf0 : nondimPhaseField Q ε x₀ = 0 :=
    (nondimPhaseField_eq_zero_iff hQ ε x₀).mpr ⟨rfl, rfl, rfl, heq⟩
  have hfderiv : HasFDerivAt (nondimPhaseField Q ε)
      (LinearMap.toContinuousLinearMap (jacobian6D Q ε y1 y2 y3).mulVecLin) x₀ := by
    simpa [x₀] using hasFDerivAt_nondimPhaseField hQ hε.ne' x₀
  have hb := hQ.bStar_pos; have hG := hQ.G_pos
  have hα2 := hQ.alpha2_pos; have hα4 := hQ.alpha4_pos
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  have hd1 : 0 ≤ deriv (dimlessSigm (ε / Q.a1)) (y3 - y2 - Q.y01) := by
    rw [(hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv]
    positivity
  have hd2 : 0 ≤ deriv (dimlessSigm (ε / Q.a2)) (y1 - Q.y02) := by
    rw [(hasDerivAt_dimlessSigm (div_pos hε ha2).ne' _).deriv]
    positivity
  have hd3 : 0 ≤ deriv (dimlessSigm (ε / Q.a3)) (y1 - Q.y03) := by
    rw [(hasDerivAt_dimlessSigm (div_pos hε ha3).ne' _).deriv]
    positivity
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr hf0 hfderiv
    (isHurwitzStable_secondOrderJacMatrix hb
      (mul_nonneg (by positivity) hd1)
      (mul_nonneg (by positivity) hd2)
      (mul_nonneg (by positivity) hd3)
      hsmall)

/-- **Uniform Poincaré–Lyapunov local exponential stability off switching hyperplanes**:
whenever `(y₁*, y₂*, y₃*)` avoids the three switching surfaces, for all sufficiently small
`ε > 0`, every smooth equilibrium `(y₁, y₂, y₃)` in the corresponding off-threshold box admits a
uniform radius `r`-ball exponential decay rate. -/
theorem localExpDecay_smoothEquilibrium_off_threshold {Q : NondimParams} (hQ : Q.IsValid)
    {y1Star y2Star y3Star r : ℝ} (hr : 0 < r)
    (h1 : y3Star - y2Star ≠ Q.y01) (h2 : y1Star ≠ Q.y02) (h3 : y1Star ≠ Q.y03) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y1 y2 y3 : ℝ,
      IsSmoothEquilibrium Q ε y1 y2 y3 →
      |y1 - y1Star| ≤ min (|y1Star - Q.y02| / 2) (|y1Star - Q.y03| / 2) →
      |y2 - y2Star| ≤ |y3Star - y2Star - Q.y01| / 4 →
      |y3 - y3Star| ≤ |y3Star - y2Star - Q.y01| / 4 →
      let x₀ : Fin 6 → ℝ := ![y1, y2, y3, 0, 0, 0]
      ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
        ∀ x : ℝ → Fin 6 → ℝ, ContinuousOn x (Set.Ici 0) →
          (∀ t ∈ Set.Ici (0 : ℝ),
            HasDerivWithinAt x (nondimPhaseField Q ε (x t)) (Set.Ici 0) t) →
          ‖x 0 - x₀‖ < δ →
          ∀ t ≥ (0 : ℝ), ‖x t - x₀‖ < r ∧
            ‖x t - x₀‖ ≤ K * Real.exp (-α * t) * ‖x 0 - x₀‖ := by
  have hb := hQ.bStar_pos; have hG := hQ.G_pos
  have hα2 := hQ.alpha2_pos; have hα4 := hQ.alpha4_pos
  have ha1 := hQ.a1_pos; have ha2 := hQ.a2_pos; have ha3 := hQ.a3_pos
  set d1 : ℝ := |y3Star - y2Star - Q.y01| / 2
  set d2 : ℝ := |y1Star - Q.y02| / 2
  set d3 : ℝ := |y1Star - Q.y03| / 2
  have hd1_pos : 0 < d1 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h1))
  have hd2_pos : 0 < d2 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h2))
  have hd3_pos : 0 < d3 := half_pos (abs_pos.mpr (sub_ne_zero.mpr h3))
  let B : ℝ → ℝ → ℝ → ℝ := fun a d ε ↦
    (1 / d) * ((d * a / ε) ^ 1 * Real.exp (-(d * a / ε)))
  have hB_lim : ∀ a d : ℝ, 0 < a → 0 < d → Tendsto (B a d) (𝓝[>] 0) (𝓝 0) := fun a d ha hd ↦ by
    have hu : Tendsto (fun ε : ℝ ↦ d * a / ε) (𝓝[>] 0) atTop := by
      simpa [div_eq_mul_inv] using
        (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < d * a))
    simpa [B] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hu).const_mul (1 / d)
  let M : ℝ → ℝ := fun ε ↦
    ((2 / Q.G) * B Q.a1 d1 ε) * ((2 * Q.alpha2 / Q.G) * B Q.a3 d3 ε) * Q.bStar ^ 2 +
    ((2 / Q.G) * B Q.a1 d1 ε) * ((2 * Q.bStar * Q.alpha4) * B Q.a2 d2 ε)
  have hM_lim : Tendsto M (𝓝[>] 0) (𝓝 0) := by
    have hB1 := hB_lim Q.a1 d1 ha1 hd1_pos
    have hB2 := hB_lim Q.a2 d2 ha2 hd2_pos
    have hB3 := hB_lim Q.a3 d3 ha3 hd3_pos
    simpa [M] using
      (((hB1.const_mul (2 / Q.G)).mul (hB3.const_mul (2 * Q.alpha2 / Q.G))).mul_const
        (Q.bStar ^ 2)).add
        ((hB1.const_mul (2 / Q.G)).mul (hB2.const_mul (2 * Q.bStar * Q.alpha4)))
  have hpos_eps : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have hM_small : ∀ᶠ ε : ℝ in 𝓝[>] 0, M ε < Q.bStar ^ 2 :=
    hM_lim.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < Q.bStar ^ 2))
  refine (hpos_eps.and hM_small).mono
      fun ε ⟨hε, hMε⟩ y1 y2 y3 heq hy1b hy2b hy3b ↦ ?_
  have hc1 : d1 ≤ |y3 - y2 - Q.y01| := by
    have hdiff : |(y3Star - y2Star - Q.y01) - (y3 - y2 - Q.y01)| ≤ d1 := by
      have heq' : (y3Star - y2Star - Q.y01) - (y3 - y2 - Q.y01) =
          (y3Star - y3) - (y2Star - y2) := by ring
      rw [heq']
      calc |(y3Star - y3) - (y2Star - y2)|
          ≤ |y3Star - y3| + |y2Star - y2| := abs_sub _ _
        _ = |y3 - y3Star| + |y2 - y2Star| := by rw [abs_sub_comm y3Star y3, abs_sub_comm y2Star y2]
        _ ≤ d1 / 2 + d1 / 2 := add_le_add (by dsimp [d1]; linarith) (by dsimp [d1]; linarith)
        _ = d1 := add_halves d1
    have hsub := abs_sub_abs_le_abs_sub (y3Star - y2Star - Q.y01) (y3 - y2 - Q.y01)
    have hd1_eq : |y3Star - y2Star - Q.y01| = 2 * d1 := by dsimp [d1]; ring
    linarith
  have hc2 : d2 ≤ |y1 - Q.y02| := by
    have hdiff : |(y1Star - Q.y02) - (y1 - Q.y02)| ≤ d2 := by
      have heq' : (y1Star - Q.y02) - (y1 - Q.y02) = -(y1 - y1Star) := by ring
      rw [heq', abs_neg]
      exact hy1b.trans (min_le_left _ _)
    have hsub := abs_sub_abs_le_abs_sub (y1Star - Q.y02) (y1 - Q.y02)
    have hd2_eq : |y1Star - Q.y02| = 2 * d2 := by dsimp [d2]; ring
    linarith
  have hc3 : d3 ≤ |y1 - Q.y03| := by
    have hdiff : |(y1Star - Q.y03) - (y1 - Q.y03)| ≤ d3 := by
      have heq' : (y1Star - Q.y03) - (y1 - Q.y03) = -(y1 - y1Star) := by ring
      rw [heq', abs_neg]
      exact hy1b.trans (min_le_right _ _)
    have hsub := abs_sub_abs_le_abs_sub (y1Star - Q.y03) (y1 - Q.y03)
    have hd3_eq : |y1Star - Q.y03| = 2 * d3 := by dsimp [d3]; ring
    linarith
  have hk1_0 : 0 ≤ gainK1 Q ε y2 y3 := by
    rw [gainK1, (hasDerivAt_dimlessSigm (div_pos hε ha1).ne' _).deriv]
    positivity
  have hk2_0 : 0 ≤ gainK2 Q ε y1 := by
    rw [gainK2, (hasDerivAt_dimlessSigm (div_pos hε ha2).ne' _).deriv]
    positivity
  have hk3_0 : 0 ≤ gainK3 Q ε y1 := by
    rw [gainK3, (hasDerivAt_dimlessSigm (div_pos hε ha3).ne' _).deriv]
    positivity
  have hk1_le : gainK1 Q ε y2 y3 ≤ (2 / Q.G) * B Q.a1 d1 ε :=
    mul_le_mul_of_nonneg_left (deriv_dimlessSigm_le_of_le_abs ha1 hd1_pos hε hc1) (by positivity)
  have hk2_le : gainK2 Q ε y1 ≤ (2 * Q.bStar * Q.alpha4) * B Q.a2 d2 ε :=
    mul_le_mul_of_nonneg_left (deriv_dimlessSigm_le_of_le_abs ha2 hd2_pos hε hc2) (by positivity)
  have hk3_le : gainK3 Q ε y1 ≤ (2 * Q.alpha2 / Q.G) * B Q.a3 d3 ε :=
    mul_le_mul_of_nonneg_left (deriv_dimlessSigm_le_of_le_abs ha3 hd3_pos hε hc3) (by positivity)
  have hprod13 : gainK1 Q ε y2 y3 * gainK3 Q ε y1 * Q.bStar ^ 2 ≤
      ((2 / Q.G) * B Q.a1 d1 ε) * ((2 * Q.alpha2 / Q.G) * B Q.a3 d3 ε) * Q.bStar ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul hk1_le hk3_le hk3_0 (by positivity)) (sq_nonneg _)
  have hprod12 : gainK1 Q ε y2 y3 * gainK2 Q ε y1 ≤
      ((2 / Q.G) * B Q.a1 d1 ε) * ((2 * Q.bStar * Q.alpha4) * B Q.a2 d2 ε) :=
    mul_le_mul hk1_le hk2_le hk2_0 (by positivity)
  exact localExpDecay_smoothEquilibrium hQ hε hr heq (by linarith)

/-! ### 3. Unstable Eigenvalue Indices `1` and `2` on Pseudo-Equilibria -/

/-- Root predicate count for a monic degree-six polynomial factored into six linear terms. -/
theorem roots_countP_linear_six (p : ℂ → Prop) [DecidablePred p]
    (z₁ z₂ z₃ z₄ z₅ z₆ : ℂ) :
    ((X - C z₁) * (X - C z₂) * (X - C z₃) * (X - C z₄) * (X - C z₅) * (X - C z₆)).roots.countP p =
      (if p z₁ then 1 else 0) + (if p z₂ then 1 else 0) + (if p z₃ then 1 else 0) +
      (if p z₄ then 1 else 0) + (if p z₅ then 1 else 0) + (if p z₆ then 1 else 0) := by
  have hne : ∀ w : ℂ, (X - C w : ℂ[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hne z₁) (hne z₂)) (hne z₃)) (hne z₄)) (hne z₅)) (hne z₆))]
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hne z₁) (hne z₂)) (hne z₃)) (hne z₄)) (hne z₅))]
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (hne z₁) (hne z₂)) (hne z₃)) (hne z₄))]
  rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero (hne z₁) (hne z₂)) (hne z₃))]
  rw [Polynomial.roots_mul (mul_ne_zero (hne z₁) (hne z₂))]
  have hs : ∀ w : ℂ, ({w} : Multiset ℂ).countP p = if p w then 1 else 0 := fun w ↦ by
    change (w ::ₘ (0 : Multiset ℂ)).countP p = _
    rw [Multiset.countP_cons, Multiset.countP_zero, zero_add]
  simp only [Polynomial.roots_X_sub_C, Multiset.countP_add, hs]

/-- **Index `1` (`y_{eq₂}` saddle pseudo-equilibrium)**: in the decoupled limit `K₁₂ = 0` with
`K₁₃ > 1` and `b* > 0`, the `6 × 6` characteristic polynomial has strictly `1` eigenvalue with
positive real part (`(K₁₃)^{1/4} - 1 > 0`) and `5` eigenvalues with negative real part. -/
theorem unstableRootCount_saddle_limit {b K13 : ℝ} (hb : 0 < b) (hK : 1 < K13) :
    ((jacobianCharpolyPoly b 0 K13).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 1 ∧
    ((jacobianCharpolyPoly b 0 K13).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 5 := by
  set r1 : ℝ := Real.sqrt K13
  have hr1 : 1 < r1 := (Real.lt_sqrt zero_le_one).mpr (by simpa using hK)
  set m : ℝ := Real.sqrt r1
  have hm : 1 < m := (Real.lt_sqrt zero_le_one).mpr (by simpa using hr1)
  have hm4 : m ^ 4 = K13 := by
    calc m ^ 4 = (m ^ 2) ^ 2 := by ring
      _ = r1 ^ 2 := by rw [Real.sq_sqrt (by positivity)]
      _ = K13 := Real.sq_sqrt (by positivity)
  let B : ℂ := (b : ℂ)
  let M : ℂ := (m : ℂ)
  have hM4 : M ^ 4 = (K13 : ℂ) := by
    dsimp [M]
    exact_mod_cast hm4
  have hreal : (X - C (M - 1)) * (X - C (-M - 1)) = (X + 1) ^ 2 - C (M ^ 2) := by
    simp only [map_sub, map_neg, map_one, map_pow]
    ring
  have himag : (X - C (-1 + M * Complex.I)) * (X - C (-1 - M * Complex.I)) =
      (X + 1) ^ 2 + C (M ^ 2) := by
    have hmi : (M * Complex.I) ^ 2 = -(M ^ 2) := by
      rw [mul_pow, Complex.I_sq]
      ring
    calc (X - C (-1 + M * Complex.I)) * (X - C (-1 - M * Complex.I))
        = (X + 1 - C (M * Complex.I)) * (X + 1 + C (M * Complex.I)) := by
          simp only [map_neg, map_add, map_sub, map_one]
          ring
      _ = (X + 1) ^ 2 - C ((M * Complex.I) ^ 2) := by
          simp only [map_pow]
          ring
      _ = (X + 1) ^ 2 + C (M ^ 2) := by
          rw [hmi, map_neg, sub_neg_eq_add]
  have hpoly : (jacobianCharpolyPoly b 0 K13).map (algebraMap ℝ ℂ) =
      (X - C (-B)) * (X - C (-B)) * (X - C (M - 1)) * (X - C (-M - 1)) *
        (X - C (-1 + M * Complex.I)) * (X - C (-1 - M * Complex.I)) := by
    rw [jacobianCharpolyPoly_def]
    simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Complex.coe_algebraMap,
      C_0, zero_mul, add_zero]
    calc (X + 1) ^ 4 * (X + C B) ^ 2 - C (K13 : ℂ) * (X + C B) ^ 2
        = (X + C B) ^ 2 * (((X + 1) ^ 2 - C (M ^ 2)) * ((X + 1) ^ 2 + C (M ^ 2))) := by
          rw [← hM4]
          simp only [map_pow]
          ring
      _ = (X - C (-B)) * (X - C (-B)) *
            ((X - C (M - 1)) * (X - C (-M - 1))) *
            ((X - C (-1 + M * Complex.I)) * (X - C (-1 - M * Complex.I))) := by
          rw [hreal, himag]
          simp only [map_neg]
          ring
      _ = (X - C (-B)) * (X - C (-B)) * (X - C (M - 1)) * (X - C (-M - 1)) *
            (X - C (-1 + M * Complex.I)) * (X - C (-1 - M * Complex.I)) := by
          ring
  rw [hpoly, roots_countP_linear_six, roots_countP_linear_six]
  have hre1 : ¬ (0 < (-B).re) := by simp [B, hb.le]
  have hre2 : 0 < (M - 1).re := by simp [M, hm]
  have hre3 : ¬ (0 < (-M - 1).re) := by simp [M]; linarith
  have hre4 : ¬ (0 < (-1 + M * Complex.I).re) := by simp [M]
  have hre5 : ¬ (0 < (-1 - M * Complex.I).re) := by simp [M]
  have hlt1 : (-B).re < 0 := by simp [B, hb]
  have hlt2 : ¬ ((M - 1).re < 0) := by simp [M]; linarith
  have hlt3 : (-M - 1).re < 0 := by simp [M]; linarith
  have hlt4 : (-1 + M * Complex.I).re < 0 := by simp [M]
  have hlt5 : (-1 - M * Complex.I).re < 0 := by simp [M]
  simp only [hre1, hre2, hre3, hre4, hre5, hlt1, hlt2, hlt3, hlt4, hlt5, ↓reduceIte]
  norm_num

/-- **Index `2` (`y_{eq₄}^{(I₂)}` Hopf pseudo-equilibrium)**: in the decoupled limit `K₁₃ = 0` with
`K₁₂ > b* (1 + b*)^2` and `b* > 0`, the `6 × 6` characteristic polynomial has strictly `2`
eigenvalues with positive real part (a complex conjugate unstable pair) and `4` eigenvalues with
negative real part. -/
theorem unstableRootCount_hopfPseudo_limit {b K12 : ℝ} (hb : 0 < b)
    (hK : b * (1 + b) ^ 2 < K12) :
    ((jacobianCharpolyPoly b K12 0).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ 0 < z.re) = 2 ∧
    ((jacobianCharpolyPoly b K12 0).map (algebraMap ℝ ℂ)).roots.countP
        (fun z : ℂ ↦ z.re < 0) = 4 := by
  have hKpos : 0 < K12 := lt_trans (by positivity) hK
  set kappa : ℝ := Real.sqrt K12
  have hkappa : 0 < kappa := Real.sqrt_pos.mpr hKpos
  have hkappasq : kappa ^ 2 = K12 := Real.sq_sqrt hKpos.le
  set disc : ℝ := Real.sqrt ((1 - b) ^ 4 + 16 * kappa ^ 2)
  have hdisc_pos : 0 < disc := Real.sqrt_pos.mpr (by positivity)
  have hdiscsq : disc ^ 2 = (1 - b) ^ 4 + 16 * kappa ^ 2 := Real.sq_sqrt (by positivity)
  have hdisc_gt : (1 + b) ^ 2 + 4 * b < disc := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ (1 + b) ^ 2 + 4 * b)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hexpand : ((1 + b) ^ 2 + 4 * b) ^ 2 = (1 - b) ^ 4 + 16 * (b * (1 + b) ^ 2) := by ring
    rw [hexpand, hkappasq]
    nlinarith
  set u : ℝ := Real.sqrt (((1 - b) ^ 2 + disc) / 2)
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (by positivity)
  have husq : u ^ 2 = ((1 - b) ^ 2 + disc) / 2 := Real.sq_sqrt (by positivity)
  have hu_gt : 1 + b < u := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 + b)]
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have hexp2 : 2 * (1 + b) ^ 2 = (1 - b) ^ 2 + ((1 + b) ^ 2 + 4 * b) := by ring
    linarith
  set v : ℝ := 2 * kappa / u
  have hv_pos : 0 < v := div_pos (by positivity) hu_pos
  have huv : u * v = 2 * kappa := by
    simp only [v]
    field_simp [hu_pos.ne']
  have huv_diff : u ^ 2 - v ^ 2 = (1 - b) ^ 2 := by
    have hvsq : v ^ 2 = 4 * kappa ^ 2 / u ^ 2 := by simp [v]; ring
    have hu4 : u ^ 4 = ((1 - b) ^ 2 + disc) ^ 2 / 4 := by
      calc u ^ 4 = (u ^ 2) ^ 2 := by ring
        _ = ((1 - b) ^ 2 + disc) ^ 2 / 4 := by rw [husq]; ring
    have hkey : u ^ 4 - 4 * kappa ^ 2 = (1 - b) ^ 2 * u ^ 2 := by
      rw [hu4, husq]
      nlinarith [hdiscsq]
    rw [hvsq]
    field_simp [hu_pos.ne']
    linarith
  let B : ℂ := (b : ℂ)
  let U : ℂ := (u : ℂ)
  let V : ℂ := (v : ℂ)
  let K : ℂ := (kappa : ℂ)
  let z3 : ℂ := (-(1 + B) + U + V * Complex.I) / 2
  let z4 : ℂ := (-(1 + B) + U - V * Complex.I) / 2
  let z5 : ℂ := (-(1 + B) - U - V * Complex.I) / 2
  let z6 : ℂ := (-(1 + B) - U + V * Complex.I) / 2
  have hUV_sq : (U + V * Complex.I) ^ 2 = (1 - B) ^ 2 + 4 * K * Complex.I := by
    have h1 : U ^ 2 - V ^ 2 = (1 - B) ^ 2 := by
      dsimp [U, V, B]
      exact_mod_cast huv_diff
    have h2 : U * V = 2 * K := by
      dsimp [U, V, K]
      exact_mod_cast huv
    calc (U + V * Complex.I) ^ 2
        = U ^ 2 + 2 * U * V * Complex.I + V ^ 2 * Complex.I ^ 2 := by ring
      _ = (U ^ 2 - V ^ 2) + 2 * (U * V) * Complex.I := by rw [Complex.I_sq]; ring
      _ = (1 - B) ^ 2 + 4 * K * Complex.I := by rw [h1, h2]; ring
  have hUV_conj_sq : (U - V * Complex.I) ^ 2 = (1 - B) ^ 2 - 4 * K * Complex.I := by
    have h1 : U ^ 2 - V ^ 2 = (1 - B) ^ 2 := by
      dsimp [U, V, B]
      exact_mod_cast huv_diff
    have h2 : U * V = 2 * K := by
      dsimp [U, V, K]
      exact_mod_cast huv
    calc (U - V * Complex.I) ^ 2
        = U ^ 2 - 2 * U * V * Complex.I + V ^ 2 * Complex.I ^ 2 := by ring
      _ = (U ^ 2 - V ^ 2) - 2 * (U * V) * Complex.I := by rw [Complex.I_sq]; ring
      _ = (1 - B) ^ 2 - 4 * K * Complex.I := by rw [h1, h2]; ring
  have hfactor : ∀ a c : ℂ, (X - C a) * (X - C c) = X ^ 2 - C (a + c) * X + C (a * c) := by
    intro a c
    simp only [map_add, map_mul]
    ring
  have hz35_sum : z3 + z5 = -(1 + B) := by
    dsimp [z3, z5]
    ring
  have hz35_prod : z3 * z5 = B - K * Complex.I := by
    calc z3 * z5
        = ((1 + B) ^ 2 - (U + V * Complex.I) ^ 2) / 4 := by dsimp [z3, z5]; ring
      _ = ((1 + B) ^ 2 - ((1 - B) ^ 2 + 4 * K * Complex.I)) / 4 := by rw [hUV_sq]
      _ = B - K * Complex.I := by ring
  have hz46_sum : z4 + z6 = -(1 + B) := by
    dsimp [z4, z6]
    ring
  have hz46_prod : z4 * z6 = B + K * Complex.I := by
    calc z4 * z6
        = ((1 + B) ^ 2 - (U - V * Complex.I) ^ 2) / 4 := by dsimp [z4, z6]; ring
      _ = ((1 + B) ^ 2 - ((1 - B) ^ 2 - 4 * K * Complex.I)) / 4 := by rw [hUV_conj_sq]
      _ = B + K * Complex.I := by ring
  have hq1 : (X - C z3) * (X - C z5) = (X + 1) * (X + C B) - C (K * Complex.I) := by
    rw [hfactor z3 z5, hz35_sum, hz35_prod]
    simp only [map_neg, map_add, map_sub, map_one]
    ring
  have hq2 : (X - C z4) * (X - C z6) = (X + 1) * (X + C B) + C (K * Complex.I) := by
    rw [hfactor z4 z6, hz46_sum, hz46_prod]
    simp only [map_neg, map_add, map_one]
    ring
  have hI2 : C (K * Complex.I) * C (K * Complex.I) = -C (K ^ 2) := by
    rw [← map_mul, ← map_neg]
    congr 1
    calc (K * Complex.I) * (K * Complex.I)
        = K ^ 2 * Complex.I ^ 2 := by ring
      _ = K ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = -(K ^ 2) := by ring
  have hpoly : (jacobianCharpolyPoly b K12 0).map (algebraMap ℝ ℂ) =
      (X - C (-1 : ℂ)) * (X - C (-1 : ℂ)) * (X - C z3) * (X - C z4) *
        (X - C z5) * (X - C z6) := by
    rw [jacobianCharpolyPoly_def]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_C, Complex.coe_algebraMap,
      C_0, zero_mul, sub_zero]
    have hK_c : (K12 : ℂ) = K ^ 2 := by
      dsimp [K]
      exact_mod_cast hkappasq.symm
    rw [hK_c]
    calc (X + 1) ^ 4 * (X + C B) ^ 2 + C (K ^ 2) * (X + 1) ^ 2
        = (X + 1) ^ 2 * (((X + 1) * (X + C B)) ^ 2 -
            (C (K * Complex.I) * C (K * Complex.I))) := by
          rw [hI2, sub_neg_eq_add]
          ring
      _ = (X - C (-1 : ℂ)) * (X - C (-1 : ℂ)) *
            ((X + 1) * (X + C B) - C (K * Complex.I)) *
            ((X + 1) * (X + C B) + C (K * Complex.I)) := by
          simp only [map_neg, map_one]
          ring
      _ = (X - C (-1 : ℂ)) * (X - C (-1 : ℂ)) * ((X - C z3) * (X - C z5)) *
            ((X - C z4) * (X - C z6)) := by
          rw [← hq1, ← hq2]
      _ = (X - C (-1 : ℂ)) * (X - C (-1 : ℂ)) * (X - C z3) * (X - C z4) *
            (X - C z5) * (X - C z6) := by
          ring
  rw [hpoly, roots_countP_linear_six, roots_countP_linear_six]
  have hz3_re : z3.re = (u - (1 + b)) / 2 := by simp [z3, B, U, V]; ring
  have hz4_re : z4.re = (u - (1 + b)) / 2 := by simp [z4, B, U, V]; ring
  have hz5_re : z5.re = (-(1 + b) - u) / 2 := by simp [z5, B, U, V]
  have hz6_re : z6.re = (-(1 + b) - u) / 2 := by simp [z6, B, U, V]
  have hre1 : ¬ (0 < (-1 : ℂ).re) := by simp
  have hre3 : 0 < z3.re := by linarith
  have hre4 : 0 < z4.re := by linarith
  have hre5 : ¬ (0 < z5.re) := by linarith
  have hre6 : ¬ (0 < z6.re) := by linarith
  have hlt1 : (-1 : ℂ).re < 0 := by simp
  have hlt3 : ¬ (z3.re < 0) := by linarith
  have hlt4 : ¬ (z4.re < 0) := by linarith
  have hlt5 : z5.re < 0 := by linarith
  have hlt6 : z6.re < 0 := by linarith
  simp only [hre1, hre3, hre4, hre5, hre6, hlt1, hlt3, hlt4, hlt5, hlt6, ↓reduceIte]
  norm_num

/-- **Hopf bifurcation boundary eigenvalue pair**: at `K₁₃ = 0` and `K₁₂ = b* (1 + b*)^2` with
`b* > 0`, the characteristic polynomial has the nonzero purely imaginary conjugate eigenvalue
pair `λ = ± i √b*`. -/
theorem exists_purelyImaginary_root_hopf_boundary {b : ℝ} (hb : 0 < b) :
    let ω : ℂ := Complex.I * ((Real.sqrt b : ℝ) : ℂ)
    ω ≠ 0 ∧ ω.re = 0 ∧
      aeval ω (jacobianCharpolyPoly b (b * (1 + b) ^ 2) 0) = 0 := by
  intro ω
  have hsqrt : (Real.sqrt b : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hb).ne'
  have hω_ne : ω ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt)
  have hω_re : ω.re = 0 := by simp [ω]
  have hω2 : ω ^ 2 = -(b : ℂ) := by
    calc ω ^ 2
        = Complex.I ^ 2 * (((Real.sqrt b : ℝ) ^ 2 : ℝ) : ℂ) := by
          simp only [ω, mul_pow, Complex.ofReal_pow]
      _ = (-1) * (b : ℂ) := by rw [Complex.I_sq, Real.sq_sqrt hb.le]
      _ = -(b : ℂ) := by ring
  have hq : (ω + 1) * (ω + (b : ℂ)) = (1 + (b : ℂ)) * ω := by
    calc (ω + 1) * (ω + (b : ℂ))
        = ω ^ 2 + (1 + (b : ℂ)) * ω + (b : ℂ) := by ring
      _ = -(b : ℂ) + (1 + (b : ℂ)) * ω + (b : ℂ) := by rw [hω2]
      _ = (1 + (b : ℂ)) * ω := by ring
  have hq2 : (ω + 1) ^ 2 * (ω + (b : ℂ)) ^ 2 = -((b * (1 + b) ^ 2 : ℝ) : ℂ) := by
    calc (ω + 1) ^ 2 * (ω + (b : ℂ)) ^ 2
        = ((ω + 1) * (ω + (b : ℂ))) ^ 2 := by ring
      _ = (1 + (b : ℂ)) ^ 2 * ω ^ 2 := by rw [hq]; ring
      _ = (1 + (b : ℂ)) ^ 2 * (-(b : ℂ)) := by rw [hω2]
      _ = -((b * (1 + b) ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hroot : aeval ω (jacobianCharpolyPoly b (b * (1 + b) ^ 2) 0) = 0 := by
    rw [jacobianCharpolyPoly_def]
    calc aeval ω ((X + 1) ^ 4 * (X + C b) ^ 2 +
            C (b * (1 + b) ^ 2) * (X + 1) ^ 2 - C 0 * (X + C b) ^ 2)
        = (ω + 1) ^ 4 * (ω + (b : ℂ)) ^ 2 + ((b * (1 + b) ^ 2 : ℝ) : ℂ) * (ω + 1) ^ 2 := by
          simp only [map_add, map_mul, map_pow, map_one, map_zero,
            Polynomial.aeval_X, Polynomial.aeval_C, Complex.coe_algebraMap, zero_mul, sub_zero]
          push_cast
          rfl
      _ = (ω + 1) ^ 2 * ((ω + 1) ^ 2 * (ω + (b : ℂ)) ^ 2 +
            ((b * (1 + b) ^ 2 : ℝ) : ℂ)) := by ring
      _ = (ω + 1) ^ 2 * (-((b * (1 + b) ^ 2 : ℝ) : ℂ) +
            ((b * (1 + b) ^ 2 : ℝ) : ℂ)) := by rw [hq2]
      _ = 0 := by ring
  exact ⟨hω_ne, hω_re, hroot⟩

end Papers.arxiv_2411_16449

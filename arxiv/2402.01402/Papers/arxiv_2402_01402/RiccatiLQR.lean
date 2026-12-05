module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Oster, Luca Saluzzi, and Tizian
   Wenzel, "A comparison study of supervised learning techniques for the approximation of high
   dimensional functions and feedback control", arXiv:2402.01402 (v1, 2024-02-02),
   https://arxiv.org/abs/2402.01402. Original paper copyright (c) 2024 Mathias Oster, Luca Saluzzi,
   and Tizian Wenzel, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (Section 5 of CC BY 4.0; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Hautus
public import PaperLib.Optimization.Control.Riccati.ContinuousAlgebraic
public import Papers.arxiv_2402_01402.HJBVerification

import PaperLib.Analysis.ODE.LocalStability
import Mathlib.Analysis.Calculus.Deriv.Pi
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Continuous-Time Hurwitz Stabilizability, Detectability, and Kleinman LQR CARE

Lean 4 formalization of the linear-quadratic regulator (LQR) stabilizability/detectability
duality, Kleinman continuous-time algebraic Riccati equation (CARE) existence/uniqueness,
closed-loop cost optimality, and observability positive-definiteness theory from Subsection 2.1 of
Mathias Oster, Luca Saluzzi, and Tizian Wenzel, *A comparison study of supervised learning
techniques for the approximation of high dimensional functions and feedback control*
(`arXiv:2402.01402v1`).

## Main declarations

* `Papers.arxiv_2402_01402.LQR.IsHurwitzStabilizable`,
  `Papers.arxiv_2402_01402.LQR.IsHurwitzDetectable`,
  `Papers.arxiv_2402_01402.LQR.isHurwitzDetectable_iff_isHurwitzStabilizable_transpose`,
  `Papers.arxiv_2402_01402.LQR.isHurwitzStabilizable_iff_isHurwitzDetectable_transpose`,
  `Papers.arxiv_2402_01402.LQR.IsHurwitzStable.isHurwitzStabilizable`,
  `Papers.arxiv_2402_01402.LQR.IsHurwitzStable.isHurwitzDetectable`,
  `Papers.arxiv_2402_01402.LQR.IsControllable.isHurwitzStabilizable`,
  `Papers.arxiv_2402_01402.LQR.IsObservable.isHurwitzDetectable`,
  `Papers.arxiv_2402_01402.LQR.isHurwitzStable_of_posSemidef_lyapunov_of_isHurwitzDetectable`,
  `Papers.arxiv_2402_01402.LQR.isStabilizingCARE_of_posSemidef_isContinuousARE`,
  `Papers.arxiv_2402_01402.LQR.existsUnique_posSemidef_isContinuousARE`,
  `Papers.arxiv_2402_01402.LQR.existsUnique_isStabilizingCARE`,
  `Papers.arxiv_2402_01402.LQR.lqr_closedLoop_infiniteHorizon_eq`,
  `Papers.arxiv_2402_01402.LQR.lqr_infiniteHorizon_le`,
  `Papers.arxiv_2402_01402.LQR.posDef_of_isStabilizingCARE_of_isObservable_factor`,
  `Papers.arxiv_2402_01402.LQR.posDef_of_isStabilizingCARE_of_isObservable`,
  `Papers.arxiv_2402_01402.LQR.lqr_detectable_not_posDef_counterexample`.

## Source correspondence

* `main.tex` (`arXiv:2402.01402v1`, Subsection 2.1, lines 250–261):
  `IsHurwitzStabilizable` through `lqr_detectable_not_posDef_counterexample`.

## Formalization Notes

* Subsection 2.1 (lines 251–260) states positive definiteness of the CARE solution under
  detectability of `(A, Q^{1/2})`; detectability yields positive semidefiniteness
  (`existsUnique_posSemidef_isContinuousARE`), full observability yields `PosDef`
  (`posDef_of_isStabilizingCARE_of_isObservable`), and an unobservable stable mode in `ker Q`
  yields a singular PSD solution (`lqr_detectable_not_posDef_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2402_01402.LQR

open Filter _root_.Matrix MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix MatrixOrder Topology

section EigenHelpers
private lemma dotProduct_self_nonneg_real {p : Type*} [Fintype p] (x : p → ℝ) : 0 ≤ x ⬝ᵥ x :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (x i)

private lemma real_imag_eigen_split' {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    {z : ℂ} {w : n → ℂ} (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    M *ᵥ (fun i ↦ (w i).re) = z.re • (fun i ↦ (w i).re) - z.im • (fun i ↦ (w i).im) ∧
      M *ᵥ (fun i ↦ (w i).im) = z.im • (fun i ↦ (w i).re) + z.re • (fun i ↦ (w i).im) := by
  constructor <;> ext i
  · have hre := congrArg Complex.re (congrFun hw i)
    simpa only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Pi.sub_apply] using hre
  · have him := congrArg Complex.im (congrFun hw i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap, Pi.smul_apply,
      smul_eq_mul, Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Pi.add_apply] at him ⊢
    linarith

private lemma quad_sum_eigen_rate {n : Type*} [Fintype n] {M P : Matrix n n ℝ}
    (hP : P.IsHermitian) {z : ℂ} {w : n → ℂ} (hw : (M.map (algebraMap ℝ ℂ)) *ᵥ w = z • w) :
    let u : n → ℝ := fun i ↦ (w i).re
    let v : n → ℝ := fun i ↦ (w i).im
    u ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ u) + v ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ v) =
      2 * z.re * (u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v)) := by
  intro u v
  have hsplit := real_imag_eigen_split' hw
  have hPsym : P.IsSymm := hP.isSymm
  have hquad : ∀ x : n → ℝ, x ⬝ᵥ ((Mᵀ * P + P * M) *ᵥ x) = 2 * (x ⬝ᵥ (P *ᵥ (M *ᵥ x))) := fun x ↦ by
    have h1 : x ⬝ᵥ ((Mᵀ * P) *ᵥ x) = x ⬝ᵥ (P *ᵥ (M *ᵥ x)) := by
      calc x ⬝ᵥ ((Mᵀ * P) *ᵥ x)
          = (M *ᵥ x) ⬝ᵥ (P *ᵥ x) := by rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
        _ = ((M *ᵥ x) ᵥ* P) ⬝ᵥ x := dotProduct_mulVec (M *ᵥ x) P x
        _ = (P *ᵥ (M *ᵥ x)) ⬝ᵥ x := by rw [← hPsym.eq, vecMul_transpose, hPsym.eq]
        _ = x ⬝ᵥ (P *ᵥ (M *ᵥ x)) := dotProduct_comm _ _
    rw [add_mulVec, dotProduct_add, h1, ← mulVec_mulVec, two_mul]
  have hcross : u ⬝ᵥ (P *ᵥ v) = v ⬝ᵥ (P *ᵥ u) := by
    rw [dotProduct_mulVec, ← vecMul_transpose, hPsym.eq, dotProduct_comm]
  rw [hquad u, hquad v, hsplit.1, hsplit.2, mulVec_sub, mulVec_add, mulVec_smul, mulVec_smul,
    mulVec_smul, mulVec_smul, dotProduct_sub, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcross]
  ring

private lemma map_mulVec_eq_zero_of_re_im {q n : Type*} [Fintype n] (D : Matrix q n ℝ)
    {w : n → ℂ} (hre : D *ᵥ (fun i ↦ (w i).re) = 0) (him : D *ᵥ (fun i ↦ (w i).im) = 0) :
    (D.map (algebraMap ℝ ℂ)) *ᵥ w = 0 := by
  ext s; exact Complex.ext
    (by simpa [Matrix.mulVec, dotProduct, Complex.re_sum, Complex.mul_re] using congrFun hre s)
    (by simpa [Matrix.mulVec, dotProduct, Complex.im_sum, Complex.mul_im] using congrFun him s)
end EigenHelpers

section StabilizableDetectable
variable {n m p : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix pair `(A, B)` is **Hurwitz stabilizable** if there exists `K : Matrix m n ℝ`
such that `(A - B * K).IsHurwitzStable`. -/
def IsHurwitzStabilizable [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) : Prop :=
  ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable

/-- Definitional formula for `Matrix.IsHurwitzStabilizable`. -/
theorem isHurwitzStabilizable_def [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    IsHurwitzStabilizable A B = (∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable) := rfl

@[simp, grind =]
theorem isHurwitzStabilizable_iff [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsHurwitzStabilizable A B ↔ ∃ K : Matrix m n ℝ, (A - B * K).IsHurwitzStable := Iff.rfl

/-- Every Hurwitz-stable matrix `A` is Hurwitz stabilizable with any input matrix `B`. -/
theorem IsHurwitzStable.isHurwitzStabilizable [Fintype m] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B : Matrix n m ℝ) : IsHurwitzStabilizable A B :=
  ⟨0, by simpa using hA⟩

/-- A real matrix pair `(A, C)` is **Hurwitz detectable** if there exists `L : Matrix n p ℝ`
such that `(A - L * C).IsHurwitzStable`. -/
def IsHurwitzDetectable [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) : Prop :=
  ∃ L : Matrix n p ℝ, (A - L * C).IsHurwitzStable

/-- Definitional formula for `Matrix.IsHurwitzDetectable`. -/
theorem isHurwitzDetectable_def [Fintype p] (A : Matrix n n ℝ) (C : Matrix p n ℝ) :
    IsHurwitzDetectable A C = (∃ L : Matrix n p ℝ, (A - L * C).IsHurwitzStable) := rfl

@[simp, grind =]
theorem isHurwitzDetectable_iff [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsHurwitzDetectable A C ↔ ∃ L : Matrix n p ℝ, (A - L * C).IsHurwitzStable := Iff.rfl

/-- Every Hurwitz-stable matrix `A` is Hurwitz detectable with any output matrix `C`. -/
theorem IsHurwitzStable.isHurwitzDetectable [Fintype p] {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (C : Matrix p n ℝ) : IsHurwitzDetectable A C := ⟨0, by simpa using hA⟩

/-- **Transpose duality between Hurwitz detectability and Hurwitz stabilizability**: `(A, C)` is
Hurwitz detectable if and only if `(Aᵀ, Cᵀ)` is Hurwitz stabilizable. -/
theorem isHurwitzDetectable_iff_isHurwitzStabilizable_transpose [Fintype p]
    {A : Matrix n n ℝ} {C : Matrix p n ℝ} :
    IsHurwitzDetectable A C ↔ IsHurwitzStabilizable Aᵀ Cᵀ :=
  ⟨fun ⟨L, hL⟩ ↦ ⟨Lᵀ, (show (A - L * C)ᵀ = Aᵀ - Cᵀ * Lᵀ by
    rw [transpose_sub, transpose_mul]) ▸ hL.transpose⟩,
   fun ⟨K, hK⟩ ↦ ⟨Kᵀ, (show (Aᵀ - Cᵀ * K)ᵀ = A - Kᵀ * C by
    rw [transpose_sub, transpose_mul, transpose_transpose, transpose_transpose]) ▸ hK.transpose⟩⟩

/-- **Transpose duality between Hurwitz stabilizability and Hurwitz detectability**: `(A, B)` is
Hurwitz stabilizable if and only if `(Aᵀ, Bᵀ)` is Hurwitz detectable. -/
theorem isHurwitzStabilizable_iff_isHurwitzDetectable_transpose [Fintype m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} :
    IsHurwitzStabilizable A B ↔ IsHurwitzDetectable Aᵀ Bᵀ := by
  rw [isHurwitzDetectable_iff_isHurwitzStabilizable_transpose, transpose_transpose,
    transpose_transpose]

private lemma isControllable_neg_sub_smul_one [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) (α : ℝ) : IsControllable (-A - α • (1 : Matrix n n ℝ)) B := by
  rw [isControllable_real_iff_pbh] at hctrl ⊢
  intro lam v hv heig
  have hAv : (Aᵀ.map (algebraMap ℝ ℂ)) *ᵥ v = (-lam - (α : ℂ)) • v := by
    have hmap : ((-A - α • (1 : Matrix n n ℝ))ᵀ).map (algebraMap ℝ ℂ) =
        -(Aᵀ.map (algebraMap ℝ ℂ)) - (α : ℂ) • (1 : Matrix n n ℂ) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    rw [hmap, sub_mulVec, neg_mulVec, smul_mulVec, one_mulVec] at heig
    ext i
    have hi := congrFun heig i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linear_combination -hi
  exact hctrl (-lam - (α : ℂ)) v hv hAv

private lemma exists_pos_isHurwitzStable_neg_sub_smul_one (A : Matrix n n ℝ) :
    ∃ α > (0 : ℝ), (-A - α • (1 : Matrix n n ℝ)).IsHurwitzStable := by
  let g : n → ℝ := fun k ↦ |A k k| + A.offDiagRowSum k
  have hg_nn : ∀ k : n, 0 ≤ g k := fun k ↦ add_nonneg (abs_nonneg _)
    (by rw [offDiagRowSum_def]; exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let α : ℝ := (∑ k : n, g k) + 1
  refine ⟨α, add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k _ ↦ hg_nn k) one_pos,
    isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ ?_⟩
  have hoff : (-A - α • (1 : Matrix n n ℝ)).offDiagRowSum i = A.offDiagRowSum i := by
    rw [offDiagRowSum_def, offDiagRowSum_def]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp [Matrix.one_apply_ne (Finset.mem_erase.mp hj).1.symm]
  have hi_le : g i ≤ ∑ k : n, g k := Finset.single_le_sum (fun k _ ↦ hg_nn k) (Finset.mem_univ i)
  have hdiag : (-A - α • (1 : Matrix n n ℝ)) i i = -A i i - α := by simp
  rw [hdiag, hoff]; dsimp only [α, g] at hi_le ⊢; linarith [neg_abs_le (A i i)]

/-- **Bass–Kleinman Gramian stabilization**: every Kalman-controllable real pair `(A, B)` is
Hurwitz stabilizable. -/
theorem IsControllable.isHurwitzStabilizable [Fintype m] {A : Matrix n n ℝ} {B : Matrix n m ℝ}
    (hctrl : IsControllable A B) : IsHurwitzStabilizable A B := by
  obtain ⟨α, hα, hHurw⟩ := exists_pos_isHurwitzStable_neg_sub_smul_one A
  let Aα := -A - α • (1 : Matrix n n ℝ)
  let W := infiniteControllabilityGramian Aα B
  have hW_pd : W.PosDef := hHurw.posDef_infiniteControllabilityGramian
    (isControllable_neg_sub_smul_one hctrl α)
  have hW_lyap : Aα * W + W * Aαᵀ = -(B * Bᵀ) :=
    hHurw.mul_infiniteControllabilityGramian_add_mul_transpose B
  let P := W⁻¹
  have hP_pd : P.PosDef := hW_pd.inv
  have hWP : W * P = 1 := mul_nonsing_inv W ((isUnit_iff_isUnit_det W).mp hW_pd.isUnit)
  have hPW : P * W = 1 := nonsing_inv_mul W ((isUnit_iff_isUnit_det W).mp hW_pd.isUnit)
  let K : Matrix m n ℝ := (1 / 2 : ℝ) • (Bᵀ * P)
  refine ⟨K, (isHurwitzStable_iff_forall_eigenvector (A - B * K)).mpr fun z w hw hMw ↦ ?_⟩
  have hlyap_P : (A - B * K)ᵀ * P + P * (A - B * K) = -(2 * α) • P := by
    have hmul : P * (Aα * W + W * Aαᵀ) * P = -(P * B * Bᵀ * P) := by
      rw [hW_lyap, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc P B Bᵀ,
        Matrix.mul_assoc P (B * Bᵀ) P]
    have hlhs : P * (Aα * W + W * Aαᵀ) * P = -(P * A) - Aᵀ * P - (2 * α) • P := by
      dsimp only [Aα]
      have h1 : P * ((-A - α • 1) * W) * P = -(P * A) - α • P := by
        rw [Matrix.sub_mul, Matrix.neg_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_sub,
          Matrix.sub_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc P (A * W) P, Matrix.mul_assoc A W P, hWP, Matrix.mul_one, hPW,
          Matrix.one_mul]
      have h2 : P * (W * (-A - α • 1)ᵀ) * P = -(Aᵀ * P) - α • P := by
        rw [transpose_sub, transpose_neg, transpose_smul, transpose_one, Matrix.mul_sub,
          Matrix.mul_neg, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_smul, Matrix.smul_mul,
          ← Matrix.mul_assoc P W Aᵀ, hPW, Matrix.one_mul, Matrix.one_mul]
      rw [Matrix.mul_add, Matrix.add_mul, h1, h2]; ext i j; simp; ring
    have hrhs : (A - B * K)ᵀ * P + P * (A - B * K) = Aᵀ * P + P * A - P * B * Bᵀ * P := by
      dsimp only [K]
      have hBK : B * ((1 / 2 : ℝ) • (Bᵀ * P)) = (1 / 2 : ℝ) • (B * Bᵀ * P) := by
        rw [Matrix.mul_smul, Matrix.mul_assoc]
      have hBKtP : (B * ((1 / 2 : ℝ) • (Bᵀ * P)))ᵀ * P = (1 / 2 : ℝ) • (P * B * Bᵀ * P) := by
        rw [hBK, transpose_smul, transpose_mul, transpose_mul, transpose_transpose,
          hP_pd.isHermitian.isSymm.eq, Matrix.smul_mul]; simp only [Matrix.mul_assoc]
      have hPBK : P * (B * ((1 / 2 : ℝ) • (Bᵀ * P))) = (1 / 2 : ℝ) • (P * B * Bᵀ * P) := by
        rw [hBK, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
      rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, hBKtP, hPBK]; ext i j; simp; ring
    ext i j
    have hij := congrFun (congrFun (hlhs.symm.trans hmul) i) j
    have hij2 := congrFun (congrFun hrhs i) j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply, Matrix.smul_apply,
      smul_eq_mul] at hij hij2 ⊢
    linarith
  set u : n → ℝ := fun i ↦ (w i).re; set v : n → ℝ := fun i ↦ (w i).im
  have huv_ne : u ≠ 0 ∨ v ≠ 0 := by
    by_contra h; push Not at h; apply hw; ext i
    exact Complex.ext (by simpa [u] using congrFun h.1 i) (by simpa [v] using congrFun h.2 i)
  have hE_pos : 0 < u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v) := by
    rcases huv_ne with hu | hv
    · exact add_pos_of_pos_of_nonneg (by simpa [star_trivial] using hP_pd.dotProduct_mulVec_pos hu)
        (by simpa [star_trivial] using hP_pd.posSemidef.dotProduct_mulVec_nonneg v)
    · exact add_pos_of_nonneg_of_pos
        (by simpa [star_trivial] using hP_pd.posSemidef.dotProduct_mulVec_nonneg u)
        (by simpa [star_trivial] using hP_pd.dotProduct_mulVec_pos hv)
  have hrate := quad_sum_eigen_rate hP_pd.isHermitian hMw
  dsimp only at hrate
  rw [hlyap_P, neg_smul, neg_mulVec, neg_mulVec, smul_mulVec, smul_mulVec, dotProduct_neg,
    dotProduct_neg, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul] at hrate
  nlinarith

/-- **Kalman observability implies Hurwitz detectability**: every Kalman-observable real pair
`(A, C)` is Hurwitz detectable. -/
theorem IsObservable.isHurwitzDetectable [Fintype p] {A : Matrix n n ℝ} {C : Matrix p n ℝ}
    (hobs : IsObservable A C) : IsHurwitzDetectable A C :=
  isHurwitzDetectable_iff_isHurwitzStabilizable_transpose.mpr
    (IsControllable.isHurwitzStabilizable (isObservable_iff_isControllable_transpose_field.mp hobs))

/-- **Detectable semidefinite continuous Lyapunov stability**: if `P.PosSemidef`, `R.PosDef`,
`M.PosSemidef`, `(A, C)` is Hurwitz detectable, and
`(A - B * K)ᵀ * P + P * (A - B * K) + Cᵀ * C + Kᵀ * R * K + M = 0`, then `A - B * K` is Hurwitz
stable. -/
theorem isHurwitzStable_of_posSemidef_lyapunov_of_isHurwitzDetectable [Fintype m] [Fintype p]
    {A P M : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ}
    {R : Matrix m m ℝ} {K : Matrix m n ℝ}
    (hP : P.PosSemidef) (hR : R.PosDef) (hM : M.PosSemidef) (hdet : IsHurwitzDetectable A C)
    (hlyap : (A - B * K)ᵀ * P + P * (A - B * K) + Cᵀ * C + Kᵀ * R * K + M = 0) :
    (A - B * K).IsHurwitzStable := by
  obtain ⟨L, hL⟩ := hdet
  rw [isHurwitzStable_iff_forall_eigenvector]; intro z w hw hMw
  by_contra hz_not_neg; have hz : 0 ≤ z.re := not_lt.mp hz_not_neg
  set u : n → ℝ := fun i ↦ (w i).re; set v : n → ℝ := fun i ↦ (w i).im
  have hrate := quad_sum_eigen_rate hP.isHermitian hMw; dsimp only at hrate
  have hlyap_eq : (A - B * K)ᵀ * P + P * (A - B * K) = -(Cᵀ * C + Kᵀ * R * K + M) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hlyap)
  have hquad_neg : ∀ x : n → ℝ, x ⬝ᵥ (((A - B * K)ᵀ * P + P * (A - B * K)) *ᵥ x) =
      -((C *ᵥ x) ⬝ᵥ (C *ᵥ x) + (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) + x ⬝ᵥ (M *ᵥ x)) := fun x ↦ by
    rw [hlyap_eq, neg_mulVec, dotProduct_neg, add_mulVec, add_mulVec, dotProduct_add,
      dotProduct_add, show x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = (C *ᵥ x) ⬝ᵥ (C *ᵥ x) by
        rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose],
      show x ⬝ᵥ ((Kᵀ * R * K) *ᵥ x) = (K *ᵥ x) ⬝ᵥ (R *ᵥ (K *ᵥ x)) by
        rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
          vecMul_transpose]]
  rw [hquad_neg u, hquad_neg v] at hrate
  have hP_nn : 0 ≤ u ⬝ᵥ (P *ᵥ u) + v ⬝ᵥ (P *ᵥ v) :=
    add_nonneg (by simpa [star_trivial] using hP.dotProduct_mulVec_nonneg u)
      (by simpa [star_trivial] using hP.dotProduct_mulVec_nonneg v)
  have hCu_nn := dotProduct_self_nonneg_real (C *ᵥ u)
  have hCv_nn := dotProduct_self_nonneg_real (C *ᵥ v)
  have hKu_nn : 0 ≤ (K *ᵥ u) ⬝ᵥ (R *ᵥ (K *ᵥ u)) := by
    simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ u)
  have hKv_nn : 0 ≤ (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) := by
    simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (K *ᵥ v)
  have hMu_nn : 0 ≤ u ⬝ᵥ (M *ᵥ u) := by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg u
  have hMv_nn : 0 ≤ v ⬝ᵥ (M *ᵥ v) := by simpa [star_trivial] using hM.dotProduct_mulVec_nonneg v
  have hCu0 : C *ᵥ u = 0 := dotProduct_self_eq_zero.mp (by nlinarith)
  have hCv0 : C *ᵥ v = 0 := dotProduct_self_eq_zero.mp (by nlinarith)
  have hKu0 : K *ᵥ u = 0 := hR.mulVec_injective <| by
    simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp
      (by rw [star_trivial]; nlinarith : star (K *ᵥ u) ⬝ᵥ (R *ᵥ (K *ᵥ u)) = 0)
  have hKv0 : K *ᵥ v = 0 := hR.mulVec_injective <| by
    simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp
      (by rw [star_trivial]; nlinarith : star (K *ᵥ v) ⬝ᵥ (R *ᵥ (K *ᵥ v)) = 0)
  have hLw : ((A - L * C).map (algebraMap ℝ ℂ)) *ᵥ w = z • w := by
    have h1 : (A - B * K).map (algebraMap ℝ ℂ) =
        A.map (algebraMap ℝ ℂ) - B.map (algebraMap ℝ ℂ) * K.map (algebraMap ℝ ℂ) := by
      ext i j; simp [Matrix.mul_apply]
    have h2 : (A - L * C).map (algebraMap ℝ ℂ) =
        A.map (algebraMap ℝ ℂ) - L.map (algebraMap ℝ ℂ) * C.map (algebraMap ℝ ℂ) := by
      ext i j; simp [Matrix.mul_apply]
    rw [h1, sub_mulVec, ← mulVec_mulVec, map_mulVec_eq_zero_of_re_im K hKu0 hKv0, mulVec_zero,
      sub_zero] at hMw
    rw [h2, sub_mulVec, ← mulVec_mulVec, map_mulVec_eq_zero_of_re_im C hCu0 hCv0, mulVec_zero,
      sub_zero, hMw]
  linarith [(isHurwitzStable_iff_forall_eigenvector (A - L * C)).mp hL z w hw hLw]
end StabilizableDetectable

section KleinmanAlgebraic
private lemma lyapunov_rearrangement_careGain {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    (A Q P : Matrix n n ℝ) (B : Matrix n m ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) (hP : P.IsSymm) (K : Matrix m n ℝ) :
    (A - B * K)ᵀ * P + P * (A - B * K) + Q + Kᵀ * R * K -
        (K - careGain B R P)ᵀ * R * (K - careGain B R P) =
      careResidual A B R⁻¹ Q P := by
  set Kstar := careGain B R P
  have hRKstar : R * Kstar = Bᵀ * P := by
    dsimp only [Kstar]
    rw [careGain_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      mul_nonsing_inv R ((isUnit_iff_isUnit_det R).mp hR.isUnit), Matrix.one_mul]
  have hKstarR : Kstarᵀ * R = P * B := by
    have htr := congrArg Matrix.transpose hRKstar
    rwa [transpose_mul, hR.isHermitian.isSymm.eq, transpose_mul, hP.eq, transpose_transpose] at htr
  have hquad : P * B * Kstar = P * B * R⁻¹ * Bᵀ * P := by
    dsimp only [Kstar]; rw [careGain_def]; simp only [Matrix.mul_assoc]
  have hdiff : (K - Kstar)ᵀ * R * (K - Kstar) =
      Kᵀ * R * K - Kᵀ * (Bᵀ * P) - (P * B) * K + P * B * R⁻¹ * Bᵀ * P := by
    rw [transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul,
      Matrix.mul_assoc Kᵀ R Kstar, hRKstar, hKstarR, hquad]
    abel
  rw [hdiff, careResidual_def, transpose_sub, transpose_mul, Matrix.sub_mul, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]; abel

/-- **Infinite-horizon LQR cost optimality lower bound**: for any CARE solution `P` with `R.PosDef`
and any trajectory `y' t = A *ᵥ y t + B *ᵥ u t` (`t ≥ 0`), `y 0 = x` with `y t → 0` as `t → +∞`
and integrable stage cost on `[0, +∞)`, one has
`x ⬝ᵥ (P *ᵥ x) ≤ ∫ t in Set.Ici 0, (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t))`. -/
theorem lqr_infiniteHorizon_le {n m : Type*} [Fintype n] [Fintype m] [DecidableEq m]
    {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hR : R.PosDef) (hcare : IsContinuousARE A B R Q P)
    {x : n → ℝ} {y : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hy0 : y 0 = x) (hy : ∀ t ≥ (0 : ℝ), HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t)
    (hylim : Tendsto y atTop (𝓝 0))
    (hint : IntegrableOn (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0) volume) :
    x ⬝ᵥ (P *ᵥ x) ≤ ∫ t in Set.Ici (0 : ℝ), (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) := by
  let f : (n → ℝ) → (n → ℝ) := fun z ↦ A *ᵥ z
  let B_fn : (n → ℝ) → Matrix n m ℝ := fun _ ↦ B
  let r : (n → ℝ) → ℝ := fun z ↦ z ⬝ᵥ (Q *ᵥ z)
  let V : (n → ℝ) → ℝ := fun z ↦ z ⬝ᵥ (P *ᵥ z)
  let gradV : (n → ℝ) → (n → ℝ) := fun z ↦ (2 : ℝ) • (P *ᵥ z)
  have hhjb : ∀ z : n → ℝ, OptimalControl.hjbResidual f B_fn r R gradV z = 0 := fun z ↦ by
    rw [OptimalControl.hjbResidual_def]; dsimp only [f, B_fn, r, gradV]
    rw [reducedHamiltonian_two_smul_eq_careResidual A B R Q hcare.1 z, hcare.2, zero_mulVec,
      dotProduct_zero]
  have hVderiv : ∀ s ≥ (0 : ℝ),
      HasDerivAt (V ∘ y) (gradV (y s) ⬝ᵥ (f (y s) + B_fn (y s) *ᵥ u s)) s := fun s hs ↦ by
    have hd := hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hcare.1 hR (hy s hs)
    have hcomp := quadAffineHamiltonian_eq_completion_of_squares
      (A *ᵥ y s) B (y s ⬝ᵥ (Q *ᵥ y s)) hR ((2 : ℝ) • (P *ᵥ y s)) (u s)
    rw [quadAffineHamiltonian_apply, quadAffineMinimizer_two_smul_mulVec, sub_neg_eq_add,
      reducedHamiltonian_two_smul_eq_careResidual A B R Q hcare.1 (y s)] at hcomp
    exact hd.congr_deriv (by
      dsimp only [gradV, f, B_fn]; rw [dotProduct_comm ((2 : ℝ) • (P *ᵥ y s))]; linarith)
  have hVlim : Tendsto (V ∘ y) atTop (𝓝 0) := by
    have hq_cont : Continuous V :=
      continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
    simpa [V, Function.comp_def] using hq_cont.continuousAt.tendsto.comp hylim
  simpa only [OptimalControl.infiniteHorizonCost_def, OptimalControl.stageCost_def, V, r] using
    OptimalControl.le_infiniteHorizonCost_of_hjbResidual hR hhjb ⟨hy0, hy⟩ hVderiv hVlim hint

end KleinmanAlgebraic

section KleinmanLQR
variable {n m : Type*} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

private noncomputable def lyapunovIntegral (M S : Matrix n n ℝ) : Matrix n n ℝ :=
  open scoped Matrix.Norms.L2Operator in
  ∫ t in Set.Ici (0 : ℝ), NormedSpace.exp (t • Mᵀ) * S * NormedSpace.exp (t • M)

private lemma lyapunovIntegral_properties {M S : Matrix n n ℝ} (hM : M.IsHurwitzStable)
    (hS : S.PosSemidef) :
    (lyapunovIntegral M S).PosSemidef ∧
      Mᵀ * lyapunovIntegral M S + lyapunovIntegral M S * M = -S := by
  let C := CFC.sqrt S
  have hCC : C * Cᵀ = S := by
    rw [((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian).isSymm.eq,
      CFC.sqrt_mul_sqrt_self S hS.nonneg]
  have heq : lyapunovIntegral M S = infiniteControllabilityGramian Mᵀ C := by
    rw [lyapunovIntegral, infiniteControllabilityGramian_def, transpose_transpose, hCC]
  rw [heq]
  refine ⟨posSemidef_infiniteControllabilityGramian Mᵀ C, ?_⟩
  have hlyap := hM.transpose.mul_infiniteControllabilityGramian_add_mul_transpose C
  rwa [transpose_transpose, hCC] at hlyap

private lemma posSemidef_of_lyapunov_neg_posSemidef {M X S : Matrix n n ℝ}
    (hM : M.IsHurwitzStable) (hS : S.PosSemidef) (hlyap : Mᵀ * X + X * M = -S) :
    X.PosSemidef := by
  obtain ⟨hP_psd, hP_lyap⟩ := lyapunovIntegral_properties hM hS
  have heq : X = lyapunovIntegral M S := hM.transpose.eq_of_mul_add_mul_transpose_eq
    (by rw [transpose_transpose, hlyap, hP_lyap])
  exact heq ▸ hP_psd

/-- **Automatic Hurwitz stabilization of positive semidefinite CARE solutions under
detectability**: if `Q.PosSemidef`, `R.PosDef`, `(A, CFC.sqrt Q)` is Hurwitz detectable, and `P` is
a positive semidefinite solution of `IsContinuousARE A B R Q P`, then `IsStabilizingCARE A B R Q P`.
-/
theorem isStabilizingCARE_of_posSemidef_isContinuousARE {A Q P : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hdet : IsHurwitzDetectable A (CFC.sqrt Q))
    (hP : P.PosSemidef) (hcare : IsContinuousARE A B R Q P) :
    IsStabilizingCARE A B R Q P := by
  refine ⟨hcare, ?_⟩
  set K := careGain B R P
  have hid := lyapunov_rearrangement_careGain A Q P B hR hcare.1 K
  have hsqrtQ_sq : (CFC.sqrt Q)ᵀ * CFC.sqrt Q = Q := by
    rw [((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian).isSymm.eq,
      CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  rw [sub_self, Matrix.mul_zero, sub_zero, hcare.2, ← hsqrtQ_sq] at hid
  exact isHurwitzStable_of_posSemidef_lyapunov_of_isHurwitzDetectable hP hR PosSemidef.zero hdet
    (by rw [add_zero]; exact hid)

private noncomputable def kleinmanGainP (A Q : Matrix n n ℝ) (B : Matrix n m ℝ)
    (R : Matrix m m ℝ) (K₀ : Matrix m n ℝ) : ℕ → Matrix m n ℝ × Matrix n n ℝ
  | 0 => (K₀, lyapunovIntegral (A - B * K₀) (Q + K₀ᵀ * R * K₀))
  | k + 1 =>
    let K_next := careGain B R (kleinmanGainP A Q B R K₀ k).2
    (K_next, lyapunovIntegral (A - B * K_next) (Q + K_nextᵀ * R * K_next))

private lemma tendsto_matrix_of_antitone_posSemidef {ι : Type*} [Finite ι]
    {P : ℕ → Matrix ι ι ℝ} (hpsd : ∀ k, (P k).PosSemidef)
    (hanti : ∀ k, (P k - P (k + 1)).PosSemidef) :
    ∃ P_lim : Matrix ι ι ℝ, Tendsto P atTop (𝓝 P_lim) ∧ P_lim.PosSemidef := by
  classical
  let _ : Fintype ι := Fintype.ofFinite ι
  have hquad_anti : ∀ v : ι → ℝ, Antitone (fun k ↦ v ⬝ᵥ (P k *ᵥ v)) := fun v ↦
    antitone_nat_of_succ_le fun k ↦ by
      have hnn : 0 ≤ v ⬝ᵥ ((P k - P (k + 1)) *ᵥ v) := by
        simpa [star_trivial] using (hanti k).dotProduct_mulVec_nonneg v
      rwa [sub_mulVec, dotProduct_sub, sub_nonneg] at hnn
  have hquad_bdd : ∀ v : ι → ℝ, BddBelow (Set.range fun k ↦ v ⬝ᵥ (P k *ᵥ v)) := fun v ↦
    ⟨0, by rintro _ ⟨k, rfl⟩; simpa [star_trivial] using (hpsd k).dotProduct_mulVec_nonneg v⟩
  choose q hq using fun v : ι → ℝ ↦
    (⟨_, tendsto_atTop_ciInf (hquad_anti v) (hquad_bdd v)⟩ :
      ∃ q : ℝ, Tendsto (fun k ↦ v ⬝ᵥ (P k *ᵥ v)) atTop (𝓝 q))
  let e : ι → ι → ℝ := fun i ↦ Pi.single i 1
  let P_lim : Matrix ι ι ℝ :=
    Matrix.of fun i j ↦ (1 / 2 : ℝ) * (q (e i + e j) - q (e i) - q (e j))
  have hpol : ∀ (M : Matrix ι ι ℝ) (i j : ι), M.IsSymm →
      M i j = (1 / 2 : ℝ) *
        ((e i + e j) ⬝ᵥ (M *ᵥ (e i + e j)) - e i ⬝ᵥ (M *ᵥ e i) - e j ⬝ᵥ (M *ᵥ e j)) := by
    intro M i j hMsym
    have hei : ∀ a b : ι, e a ⬝ᵥ (M *ᵥ e b) = M a b := fun a b ↦ by
      simp [e, mulVec_single, single_dotProduct]
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hei i i, hei i j, hei j i,
      hei j j, hMsym.apply j i]; ring
  have hconv : Tendsto P atTop (𝓝 P_lim) :=
    tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
      rw [show (fun k ↦ P k i j) = fun k ↦ (1 / 2 : ℝ) *
        ((e i + e j) ⬝ᵥ (P k *ᵥ (e i + e j)) - e i ⬝ᵥ (P k *ᵥ e i) - e j ⬝ᵥ (P k *ᵥ e j)) from
        funext fun k ↦ hpol (P k) i j (hpsd k).isHermitian.isSymm]
      exact (((hq (e i + e j)).sub (hq (e i))).sub (hq (e j))).const_mul (1 / 2 : ℝ)
  exact ⟨P_lim, hconv,
    isClosed_setOfPred_posSemidef.mem_of_tendsto hconv (Eventually.of_forall hpsd)⟩

private lemma tendsto_matrix_mul {α ι κ μ : Type*} [Fintype κ] {l : Filter α}
    {M : α → Matrix ι κ ℝ} {N : α → Matrix κ μ ℝ} {M₀ : Matrix ι κ ℝ} {N₀ : Matrix κ μ ℝ}
    (hM : Tendsto M l (𝓝 M₀)) (hN : Tendsto N l (𝓝 N₀)) :
    Tendsto (fun a ↦ M a * N a) l (𝓝 (M₀ * N₀)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ by
    classical
    have hsum : ∀ s : Finset κ,
        Tendsto (fun a ↦ ∑ c ∈ s, M a i c * N a c j) l (𝓝 (∑ c ∈ s, M₀ i c * N₀ c j)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using tendsto_const_nhds
      | insert c s hcs ih =>
        simp only [Finset.sum_insert hcs]
        exact ((tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hM i) c).mul
          (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN c) j)).add ih
    simpa only [Matrix.mul_apply] using hsum Finset.univ

/-- **Kleinman LQR CARE existence and uniqueness theorem (positive semidefinite form)**: if
`Q.PosSemidef`, `R.PosDef`, `(A, B)` is Hurwitz stabilizable, and `(A, CFC.sqrt Q)` is Hurwitz
detectable, there exists a unique positive semidefinite CARE solution `P`, and `P` is automatically
Hurwitz stabilizing. -/
theorem existsUnique_posSemidef_isContinuousARE {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : IsHurwitzStabilizable A B) (hdet : IsHurwitzDetectable A (CFC.sqrt Q)) :
    ∃! P : Matrix n n ℝ, P.PosSemidef ∧ IsContinuousARE A B R Q P := by
  obtain ⟨K₀, hK₀⟩ := hstab
  let KP := kleinmanGainP A Q B R K₀
  let K : ℕ → Matrix m n ℝ := fun k ↦ (KP k).1
  let P : ℕ → Matrix n n ℝ := fun k ↦ (KP k).2
  have hLRL_psd : ∀ L : Matrix m n ℝ, (Lᵀ * R * L).PosSemidef := fun L ↦ by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.posSemidef.conjTranspose_mul_mul_same L
  have hrearr_diff : ∀ (X : Matrix n n ℝ) (L : Matrix m n ℝ), X.IsSymm →
      (A - B * careGain B R X)ᵀ * X + X * (A - B * careGain B R X) +
        Q + (careGain B R X)ᵀ * R * careGain B R X =
        ((A - B * L)ᵀ * X + X * (A - B * L) + Q + Lᵀ * R * L) -
          (L - careGain B R X)ᵀ * R * (L - careGain B R X) := fun X L hXsym ↦ by
    have h1 := lyapunov_rearrangement_careGain A Q X B hR hXsym L
    have h2 := lyapunov_rearrangement_careGain A Q X B hR hXsym (careGain B R X)
    rw [sub_self, Matrix.mul_zero, sub_zero] at h2; rw [h2, ← h1]
  have hstep : ∀ k : ℕ, (A - B * K k).IsHurwitzStable ∧ (P k).PosSemidef ∧
      (A - B * K k)ᵀ * P k + P k * (A - B * K k) = -(Q + (K k)ᵀ * R * K k) := fun k ↦ by
    induction k with
    | zero =>
      obtain ⟨hpsd0, hlyap0⟩ := lyapunovIntegral_properties hK₀ (hQ.add (hLRL_psd K₀))
      exact ⟨hK₀, hpsd0, hlyap0⟩
    | succ k ih =>
      obtain ⟨_, hPk_psd, hPk_lyap⟩ := ih
      have hK_next : K (k + 1) = careGain B R (P k) := rfl
      set ΔK := K k - K (k + 1)
      have hr := hrearr_diff (P k) (K k) hPk_psd.isHermitian.isSymm
      rw [← hK_next, show (A - B * K k)ᵀ * P k + P k * (A - B * K k) + Q + (K k)ᵀ * R * K k = 0
        by rw [hPk_lyap]; abel, zero_sub] at hr
      have hlyap_next : (A - B * K (k + 1))ᵀ * P k + P k * (A - B * K (k + 1)) +
          (CFC.sqrt Q)ᵀ * CFC.sqrt Q + (K (k + 1))ᵀ * R * K (k + 1) + ΔKᵀ * R * ΔK = 0 := by
        rw [((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian).isSymm.eq,
          CFC.sqrt_mul_sqrt_self Q hQ.nonneg]; dsimp only [ΔK]; rw [hr, neg_add_cancel]
      have hH_next := isHurwitzStable_of_posSemidef_lyapunov_of_isHurwitzDetectable hPk_psd hR
        (hLRL_psd ΔK) hdet hlyap_next
      obtain ⟨hpsd_next, hlyap_Pnext⟩ :=
        lyapunovIntegral_properties hH_next (hQ.add (hLRL_psd (K (k + 1))))
      exact ⟨hH_next, hpsd_next, hlyap_Pnext⟩
  have hanti : ∀ k : ℕ, (P k - P (k + 1)).PosSemidef := fun k ↦ by
    obtain ⟨_, hPk_psd, hPk_lyap⟩ := hstep k
    obtain ⟨hH_next, _, hPnext_lyap⟩ := hstep (k + 1)
    have hK_next : K (k + 1) = careGain B R (P k) := rfl
    set ΔK := K k - K (k + 1)
    have hr := hrearr_diff (P k) (K k) hPk_psd.isHermitian.isSymm
    rw [← hK_next, show (A - B * K k)ᵀ * P k + P k * (A - B * K k) + Q + (K k)ᵀ * R * K k = 0
      by rw [hPk_lyap]; abel, zero_sub] at hr
    have h1 : (A - B * K (k + 1))ᵀ * P k + P k * (A - B * K (k + 1)) =
        -(Q + (K (k + 1))ᵀ * R * K (k + 1)) - ΔKᵀ * R * ΔK := by
      ext i j; have hij := congrFun (congrFun hr i) j
      simp only [ΔK, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply] at hij ⊢; linarith
    refine posSemidef_of_lyapunov_neg_posSemidef hH_next (hLRL_psd ΔK) ?_
    calc (A - B * K (k + 1))ᵀ * (P k - P (k + 1)) + (P k - P (k + 1)) * (A - B * K (k + 1))
        = ((A - B * K (k + 1))ᵀ * P k + P k * (A - B * K (k + 1))) -
            ((A - B * K (k + 1))ᵀ * P (k + 1) + P (k + 1) * (A - B * K (k + 1))) := by
              rw [Matrix.mul_sub, Matrix.sub_mul]; abel
      _ = -(ΔKᵀ * R * ΔK) := by rw [h1, hPnext_lyap]; abel
  obtain ⟨P_star, hP_lim, hPstar_psd⟩ :=
    tendsto_matrix_of_antitone_posSemidef (fun k ↦ (hstep k).2.1) hanti
  have hK_lim : Tendsto (fun k ↦ K (k + 1)) atTop (𝓝 (careGain B R P_star)) :=
    tendsto_matrix_mul tendsto_const_nhds hP_lim
  have hcare_star : IsContinuousARE A B R Q P_star := by
    refine ⟨hPstar_psd.isHermitian.isSymm, ?_⟩
    have hP_shift : Tendsto (fun k ↦ P (k + 1)) atTop (𝓝 P_star) :=
      (tendsto_add_atTop_iff_nat 1).mpr hP_lim
    have hA_lim : Tendsto (fun k ↦ A - B * K (k + 1)) atTop (𝓝 (A - B * careGain B R P_star)) :=
      tendsto_const_nhds.sub (tendsto_matrix_mul tendsto_const_nhds hK_lim)
    have hAt_lim : Tendsto (fun k ↦ (A - B * K (k + 1))ᵀ) atTop
        (𝓝 (A - B * careGain B R P_star)ᵀ) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hA_lim j) i
    have hKt_lim : Tendsto (fun k ↦ (K (k + 1))ᵀ) atTop (𝓝 (careGain B R P_star)ᵀ) :=
      tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hK_lim j) i
    have hlhs_lim : Tendsto
        (fun k ↦ (A - B * K (k + 1))ᵀ * P (k + 1) + P (k + 1) * (A - B * K (k + 1)) +
          Q + (K (k + 1))ᵀ * R * K (k + 1)) atTop
        (𝓝 ((A - B * careGain B R P_star)ᵀ * P_star + P_star * (A - B * careGain B R P_star) +
          Q + (careGain B R P_star)ᵀ * R * careGain B R P_star)) :=
      (((tendsto_matrix_mul hAt_lim hP_shift).add (tendsto_matrix_mul hP_shift hA_lim)).add
        tendsto_const_nhds).add
        (tendsto_matrix_mul (tendsto_matrix_mul hKt_lim tendsto_const_nhds) hK_lim)
    have hseq_eq : ∀ k : ℕ, (A - B * K (k + 1))ᵀ * P (k + 1) + P (k + 1) * (A - B * K (k + 1)) +
        Q + (K (k + 1))ᵀ * R * K (k + 1) = 0 := fun k ↦ by rw [(hstep (k + 1)).2.2]; abel
    have hlim0 := tendsto_nhds_unique hlhs_lim
      ((tendsto_const_nhds (x := (0 : Matrix n n ℝ))).congr fun k ↦ (hseq_eq k).symm)
    have hrearr_star := lyapunov_rearrangement_careGain A Q P_star B hR
      hPstar_psd.isHermitian.isSymm (careGain B R P_star)
    rw [sub_self, Matrix.mul_zero, sub_zero, hlim0] at hrearr_star; exact hrearr_star.symm
  have hstab_star := isStabilizingCARE_of_posSemidef_isContinuousARE hQ hR hdet hPstar_psd
    hcare_star
  exact ⟨P_star, ⟨hPstar_psd, hcare_star⟩, fun P' ⟨hP'_psd, hP'_care⟩ ↦
    eq_of_isStabilizingCARE hR.isHermitian.isSymm
      (isStabilizingCARE_of_posSemidef_isContinuousARE hQ hR hdet hP'_psd hP'_care) hstab_star⟩

/-- **Kleinman LQR CARE existence and uniqueness theorem (Hurwitz-stabilizing form)**: if
`Q.PosSemidef`, `R.PosDef`, `(A, B)` is Hurwitz stabilizable, and `(A, CFC.sqrt Q)` is Hurwitz
detectable, there exists a unique Hurwitz-stabilizing CARE solution `P`, and `P` is positive
semidefinite. -/
theorem existsUnique_isStabilizingCARE {A Q : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : IsHurwitzStabilizable A B) (hdet : IsHurwitzDetectable A (CFC.sqrt Q)) :
    (∃! P : Matrix n n ℝ, IsStabilizingCARE A B R Q P) ∧
      ∀ P : Matrix n n ℝ, IsStabilizingCARE A B R Q P → P.PosSemidef := by
  obtain ⟨P_star, ⟨hP_psd, hP_care⟩, _⟩ := existsUnique_posSemidef_isContinuousARE hQ hR hstab hdet
  have hP_stab := isStabilizingCARE_of_posSemidef_isContinuousARE hQ hR hdet hP_psd hP_care
  refine ⟨⟨P_star, hP_stab, fun P' hP' ↦
    eq_of_isStabilizingCARE hR.isHermitian.isSymm hP' hP_stab⟩, fun P' hP' ↦ ?_⟩
  rwa [eq_of_isStabilizingCARE hR.isHermitian.isSymm hP' hP_stab]

private lemma hasDerivAt_exp_smul_mulVec (M : Matrix n n ℝ) (x : n → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M) *ᵥ x)
      ((M * NormedSpace.exp (t • M)) *ᵥ x) t := by
  open scoped Matrix.Norms.L2Operator in
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • M))
      (M * NormedSpace.exp (t • M)) t := by
    let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
    exact hasDerivAt_exp_smul_const' M t
  let L : Matrix n n ℝ →L[ℝ] (n → ℝ) :=
    { toFun := fun N ↦ N *ᵥ x
      map_add' := fun N₁ N₂ ↦ add_mulVec N₁ N₂ x
      map_smul' := fun c N ↦ smul_mulVec c N x
      cont := continuous_id.matrix_mulVec continuous_const }
  exact L.hasFDerivAt.comp_hasDerivAt t hexp

/-- **Infinite-horizon LQR closed-loop cost evaluation**: for a
stabilizing CARE solution `P` with `Q.PosSemidef` and `R.PosDef`, along
`y t = exp (t • careClosedLoop A B R P) *ᵥ x` and `u t = -(careGain B R P *ᵥ y t)`, `y t → 0` as
`t → +∞`, the stage cost is integrable on `[0, +∞)`, and its integral equals `x ⬝ᵥ (P *ᵥ x)`. -/
theorem lqr_closedLoop_infiniteHorizon_eq {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ}
    {R : Matrix m m ℝ} (hQ : Q.PosSemidef) (hR : R.PosDef)
    (hstab : IsStabilizingCARE A B R Q P) (x : n → ℝ) :
    let y : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • careClosedLoop A B R P) *ᵥ x
    let u : ℝ → m → ℝ := fun t ↦ -(careGain B R P *ᵥ y t)
    Tendsto y atTop (𝓝 0) ∧
      IntegrableOn (fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) (Set.Ici 0) volume ∧
      (∫ t in Set.Ici (0 : ℝ), (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t))) = x ⬝ᵥ (P *ᵥ x) := by
  intro y u
  set Acl := careClosedLoop A B R P
  have hy_deriv : ∀ t : ℝ, HasDerivAt y (A *ᵥ y t + B *ᵥ u t) t := fun t ↦ by
    refine (hasDerivAt_exp_smul_mulVec Acl x t).congr_deriv ?_
    dsimp only [y, u, Acl]
    rw [← mulVec_mulVec, careClosedLoop_def, sub_mulVec, mulVec_neg, ← mulVec_mulVec,
      sub_eq_add_neg]
  have hy_lim : Tendsto y atTop (𝓝 0) := by
    have hcont : Continuous (fun M : Matrix n n ℝ ↦ M *ᵥ x) :=
      continuous_id.matrix_mulVec continuous_const
    simpa [y, Function.comp_def, zero_mulVec] using
      hcont.continuousAt.tendsto.comp hstab.2.tendsto_exp_smul_atTop_zero
  have hV_lim : Tendsto (fun t ↦ -(y t ⬝ᵥ (P *ᵥ y t))) atTop (𝓝 0) := by
    have hq_cont : Continuous (fun z : n → ℝ ↦ -(z ⬝ᵥ (P *ᵥ z))) :=
      (continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)).neg
    simpa [Function.comp_def] using hq_cont.continuousAt.tendsto.comp hy_lim
  have hV_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun τ ↦ -(y τ ⬝ᵥ (P *ᵥ y τ))) (y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)) t := by
    intro t _
    have hd := hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hstab.1.1 hR (hy_deriv t)
    have hu_cancel : u t + careGain B R P *ᵥ y t = 0 := neg_add_cancel _
    rw [hstab.1.2, zero_mulVec, dotProduct_zero, hu_cancel, mulVec_zero, dotProduct_zero] at hd
    exact hd.neg.congr_deriv (by ring)
  have hstage_nn : ∀ t ∈ Set.Ioi (0 : ℝ), 0 ≤ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t) :=
    fun t _ ↦ add_nonneg (by simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (y t))
      (by simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t))
  have hint_ioi := integrableOn_Ioi_deriv_of_nonneg' hV_deriv hstage_nn hV_lim
  have hftc := integral_Ioi_of_hasDerivAt_of_nonneg' hV_deriv hstage_nn hV_lim
  refine ⟨hy_lim, (integrableOn_Ici_iff_integrableOn_Ioi).mpr hint_ioi, ?_⟩
  rw [integral_Ici_eq_integral_Ioi, hftc, show y 0 = x by simp [y], zero_sub, neg_neg]

/-- **Positive definiteness of stabilizing CARE solutions under factor observability**: if
`Q = Cᵀ * C`, `R.PosDef`, `P.PosSemidef`, `IsStabilizingCARE A B R Q P`, and `IsObservable A C`,
then `P.PosDef`. -/
theorem posDef_of_isStabilizingCARE_of_isObservable_factor {p : Type*} [Fintype p]
    {A Q P : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix p n ℝ} {R : Matrix m m ℝ}
    (hQ_eq : Q = Cᵀ * C) (hR : R.PosDef) (hP : P.PosSemidef)
    (hstab : IsStabilizingCARE A B R Q P) (hobs : IsObservable A C) : P.PosDef := by
  have hQ : Q.PosSemidef := by
    rw [hQ_eq]
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self C
  refine hP.posDef_iff_mulVec_injective.mpr fun v₁ v₂ hv₁₂ ↦ ?_
  rw [← sub_eq_zero]; set v : n → ℝ := v₁ - v₂
  have hqv : v ⬝ᵥ (P *ᵥ v) = 0 := by
    have hPv : P *ᵥ v = 0 := by dsimp only [v]; rw [mulVec_sub, hv₁₂, sub_self]
    rw [hPv, dotProduct_zero]
  obtain ⟨_, hint, hint_eq⟩ := lqr_closedLoop_infiniteHorizon_eq hQ hR hstab v
  dsimp only at hint hint_eq; rw [hqv] at hint_eq
  set Acl := careClosedLoop A B R P
  let y : ℝ → n → ℝ := fun t ↦ NormedSpace.exp (t • Acl) *ᵥ v
  let u : ℝ → m → ℝ := fun t ↦ -(careGain B R P *ᵥ y t)
  let φ : ℝ → ℝ := fun t ↦ y t ⬝ᵥ (Q *ᵥ y t) + u t ⬝ᵥ (R *ᵥ u t)
  have hφ_nn : ∀ t : ℝ, 0 ≤ φ t := fun t ↦
    add_nonneg (by simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (y t))
      (by simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t))
  have hy_cont : Continuous y :=
    continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_mulVec Acl v t).continuousAt
  have hu_cont : Continuous u := (continuous_const.matrix_mulVec hy_cont).neg
  have hφ_cont : Continuous φ :=
    (hy_cont.dotProduct (continuous_const.matrix_mulVec hy_cont)).add
      (hu_cont.dotProduct (continuous_const.matrix_mulVec hu_cont))
  have hφ_Icc_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := fun t ht ↦ by
    by_contra hne
    have hlt1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one continuousOn_const hφ_cont.continuousOn (fun s _ ↦ hφ_nn s)
      ⟨t, ht, lt_of_le_of_ne (hφ_nn t) (Ne.symm hne)⟩
    have hle_inf : (∫ s in (0 : ℝ)..1, φ s) ≤ ∫ s in Set.Ici (0 : ℝ), φ s := by
      rw [intervalIntegral.integral_of_le zero_le_one]
      exact setIntegral_mono_set hint (Eventually.of_forall hφ_nn)
        (Eventually.of_forall fun s (hs : s ∈ Set.Ioc 0 1) ↦ hs.1.le)
    change (∫ s in Set.Ici (0 : ℝ), φ s) = 0 at hint_eq
    linarith [show (∫ s in (0 : ℝ)..1, (0 : ℝ)) = 0 by simp]
  have hCy_u_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, C *ᵥ y t = 0 ∧ u t = 0 := fun t ht ↦ by
    have hφt : φ t = 0 := hφ_Icc_zero t ⟨ht.1.le, ht.2.le⟩
    have hQy_nn : 0 ≤ y t ⬝ᵥ (Q *ᵥ y t) := by
      simpa [star_trivial] using hQ.dotProduct_mulVec_nonneg (y t)
    have hRu_nn : 0 ≤ u t ⬝ᵥ (R *ᵥ u t) := by
      simpa [star_trivial] using hR.posSemidef.dotProduct_mulVec_nonneg (u t)
    dsimp only [φ] at hφt
    have hCy_sq : (C *ᵥ y t) ⬝ᵥ (C *ᵥ y t) = 0 := by
      have hQ_eq' : y t ⬝ᵥ (Q *ᵥ y t) = (C *ᵥ y t) ⬝ᵥ (C *ᵥ y t) := by
        rw [hQ_eq, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
      linarith
    have hRu_zero : star (u t) ⬝ᵥ (R *ᵥ u t) = 0 := by rw [star_trivial]; linarith
    exact ⟨dotProduct_self_eq_zero.mp hCy_sq,
      hR.mulVec_injective (by simpa using hR.posSemidef.dotProduct_mulVec_zero_iff.mp hRu_zero)⟩
  have hy_deriv_A : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt y (A *ᵥ y t) t := fun t ht ↦ by
    refine (hasDerivAt_exp_smul_mulVec Acl v t).congr_deriv ?_
    have hKy0 : careGain B R P *ᵥ y t = 0 := neg_eq_zero.mp (hCy_u_zero t ht).2
    dsimp only [y, Acl]; rw [← mulVec_mulVec, careClosedLoop_def, sub_mulVec, ← mulVec_mulVec]
    change A *ᵥ y t - B *ᵥ (careGain B R P *ᵥ y t) = A *ᵥ y t
    rw [hKy0, mulVec_zero, sub_zero]
  have hpow : ∀ (k : ℕ), ∀ t ∈ Set.Ioo (0 : ℝ) 1, (C * A ^ k) *ᵥ y t = 0 := fun k ↦ by
    induction k with
    | zero => intro t ht; simpa [Matrix.mul_one] using (hCy_u_zero t ht).1
    | succ k ih =>
      intro t ht; ext r_idx
      have hcoord : HasDerivAt (fun s ↦ ((C * A ^ k) *ᵥ y s) r_idx)
          (((C * A ^ k) *ᵥ (A *ᵥ y t)) r_idx) t := by
        simpa only [Matrix.mulVec, dotProduct, Function.comp_def, ContinuousLinearMap.proj_apply]
          using HasDerivAt.fun_sum fun j _ ↦
            (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : n ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt
              t (hy_deriv_A t ht))).const_mul ((C * A ^ k) r_idx j)
      have hev : (fun s ↦ ((C * A ^ k) *ᵥ y s) r_idx) =ᶠ[𝓝 t] 0 :=
        Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs ↦ congrFun (ih s hs) r_idx
      have hz := hcoord.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev)
      simpa [pow_succ, Matrix.mul_assoc, mulVec_mulVec] using hz
  have hy_half : y (1 / 2) = 0 := isObservable_iff_forall_eq_zero.mp hobs (y (1 / 2))
    fun k ↦ hpow k (1 / 2) ⟨by norm_num, by norm_num⟩
  exact (Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_exp ((1 / 2 : ℝ) • Acl)))
    (hy_half.trans (mulVec_zero _).symm)

/-- **Positive definiteness of stabilizing CARE solutions under `CFC.sqrt Q` observability**: if
`Q.PosSemidef`, `R.PosDef`, `P.PosSemidef`, `IsStabilizingCARE A B R Q P`, and
`IsObservable A (CFC.sqrt Q)`, then `P.PosDef`. -/
theorem posDef_of_isStabilizingCARE_of_isObservable {A Q P : Matrix n n ℝ}
    {B : Matrix n m ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosDef) (hP : P.PosSemidef)
    (hstab : IsStabilizingCARE A B R Q P) (hobs : IsObservable A (CFC.sqrt Q)) : P.PosDef := by
  have hsqrtQ_sq : Q = (CFC.sqrt Q)ᵀ * CFC.sqrt Q := by
    rw [((Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Q)).isHermitian).isSymm.eq,
      CFC.sqrt_mul_sqrt_self Q hQ.nonneg]
  exact posDef_of_isStabilizingCARE_of_isObservable_factor hsqrtQ_sq hR hP hstab hobs

end KleinmanLQR

section Counterexamples

/-- **Detectability vs. positive definiteness sharpness counterexample (`Fin 2`)**: for
`A = diag(-1, 1)`, `B = I₂`, `R = I₂`, and `Q = diag(0, 3) ≠ 0`, all LQR standing hypotheses hold
(`Q.PosSemidef`, `R.PosDef`, `IsControllable A B`, `IsHurwitzStabilizable A B`, and
`IsHurwitzDetectable A (CFC.sqrt Q)`), yet the unique positive semidefinite and stabilizing CARE
solution `P = diag(0, 3)` is singular (`¬ P.PosDef`), and no positive definite CARE solution exists
at all (`¬ ∃ P, P.PosDef ∧ IsContinuousARE A B R Q P`). -/
theorem lqr_detectable_not_posDef_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![-1, 1]
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let R : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 3]
    Q ≠ 0 ∧ Q.PosSemidef ∧ R.PosDef ∧
      IsControllable A B ∧ IsHurwitzStabilizable A B ∧ IsHurwitzDetectable A (CFC.sqrt Q) ∧
      P₀.PosSemidef ∧ IsStabilizingCARE A B R Q P₀ ∧ ¬ P₀.PosDef ∧
      (∀ P, (P.PosSemidef ∧ IsContinuousARE A B R Q P) ↔ P = P₀) ∧
      ¬ (∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ IsContinuousARE A B R Q P) := by
  intro A B R Q P₀
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by have h11 := congrFun (congrFun h0 1) 1; simp [Q] at h11
  have hQ_psd : Q.PosSemidef := posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hR_pd : R.PosDef := PosDef.one
  have hctrl : IsControllable A B :=
    isControllable_real_iff_pbh.mpr fun _ _ hv _ hBv ↦ hv (by simpa [B] using hBv)
  have hstab : IsHurwitzStabilizable A B := IsControllable.isHurwitzStabilizable hctrl
  have hsqrtQ : CFC.sqrt Q = Matrix.diagonal ![0, Real.sqrt 3] := by
    have hpsd_sq : (Matrix.diagonal ![0, Real.sqrt 3]).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> simp
    refine CFC.sqrt_unique ?_ hpsd_sq.nonneg
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hdet : IsHurwitzDetectable A (CFC.sqrt Q) := by
    refine ⟨Matrix.diagonal ![0, Real.sqrt 3], ?_⟩
    rw [show A - Matrix.diagonal ![0, Real.sqrt 3] * CFC.sqrt Q = Matrix.diagonal ![-1, -2] by
      rw [hsqrtQ]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]; norm_num]
    exact isHurwitzStable_of_add_offDiagRowSum_neg fun i ↦ by
      fin_cases i <;> simp [offDiagRowSum_def, Fin.sum_univ_two]
  have hP₀_care : IsContinuousARE A B R Q P₀ := by
    refine ⟨isSymm_diagonal _, ?_⟩
    rw [careResidual_def, show R⁻¹ = (1 : Matrix (Fin 2) (Fin 2) ℝ) from inv_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Q, P₀]; norm_num
  have hP₀_stab := isStabilizingCARE_of_posSemidef_isContinuousARE hQ_psd hR_pd hdet hQ_psd hP₀_care
  have hP₀_not_pd : ¬ P₀.PosDef := by rw [posDef_diagonal_iff]; push Not; exact ⟨0, by simp⟩
  obtain ⟨P_u, _, hPu_uniq⟩ := existsUnique_posSemidef_isContinuousARE hQ_psd hR_pd hstab hdet
  have hPu_eq : P_u = P₀ := (hPu_uniq P₀ ⟨hQ_psd, hP₀_care⟩).symm
  have huniq_iff : ∀ P, (P.PosSemidef ∧ IsContinuousARE A B R Q P) ↔ P = P₀ := fun P ↦
    ⟨fun hP ↦ (hPu_uniq P hP).trans hPu_eq, fun h ↦ h ▸ ⟨hQ_psd, hP₀_care⟩⟩
  exact ⟨hQ_ne, hQ_psd, hR_pd, hctrl, hstab, hdet, hQ_psd, hP₀_stab, hP₀_not_pd, huniq_iff,
    fun ⟨P, hP_pd, hP_care⟩ ↦ hP₀_not_pd (((huniq_iff P).mp ⟨hP_pd.posSemidef, hP_care⟩) ▸ hP_pd)⟩
end Counterexamples

end Papers.arxiv_2402_01402.LQR

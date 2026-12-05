module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Serry, Haocheng Chang, Jun Liu,
   "Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees",
   arXiv:2405.20502 (v1), https://arxiv.org/abs/2405.20502. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Dynamics.RigidBody.EulerAngles
public import PaperLib.Dynamics.RigidBody.FrameMotion
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Papers.arxiv_2405_20502.PositiveDefinite
public import TauCeti.Analysis.SpecialFunctions.Trigonometric.UnitInterval

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Special Orthogonal Matrices, the Hat/Vee Maps, and Rodrigues' Formula

This module formalizes Section II-B (Lemmas 2 and 3, together with $\mathrm{SO}(3)$ kinematic
invariance and hat-map norm bounds) of Mohamed Serry, Haocheng Chang, and Jun Liu,
*"Reach-Avoid Control Synthesis for a Quadrotor UAV with Formal Safety Guarantees"*,
arXiv:2405.20502v1, under standard Lean axioms.
-/

namespace Papers.arxiv_2405_20502

open PaperLib
open scoped Matrix Matrix.Norms.L2Operator

public section

/-! ### 1. The Hat and Vee Maps on $\mathbb{R}^3$ and $\mathfrak{so}(3)$ (Section II-B, Lemma 2) -/

/-- The hat map $\wedge : \mathbb{R}^3 \to \mathfrak{so}(3)$ sending $x = (x_1, x_2, x_3)$ to the
$3 \times 3$ skew-symmetric cross-product matrix $\hat{x}$. -/
def hatMap (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ x

theorem hatMap_def (x : Fin 3 → ℝ) : hatMap x = TauCeti.crossProductMatrix ℝ x := by rfl

theorem hatMap_apply (x : Fin 3 → ℝ) :
    hatMap x = Matrix.of ![![0, -x 2, x 1], ![x 2, 0, -x 0], ![-x 1, x 0, 0]] :=
  TauCeti.crossProductMatrix_apply x

/-- The vee map $\vee : \mathfrak{so}(3) \to \mathbb{R}^3$, inverse to `hatMap`. -/
def veeMap (A : Matrix (Fin 3) (Fin 3) ℝ) : Fin 3 → ℝ := Dynamics.skewAxialVec A

theorem veeMap_def (A : Matrix (Fin 3) (Fin 3) ℝ) : veeMap A = Dynamics.skewAxialVec A := by rfl

@[simp, grind =] theorem veeMap_zero_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    veeMap A 0 = -A 1 2 := by rfl

@[simp, grind =] theorem veeMap_one_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    veeMap A 1 = A 0 2 := by rfl

@[simp, grind =] theorem veeMap_two_apply (A : Matrix (Fin 3) (Fin 3) ℝ) :
    veeMap A 2 = -A 0 1 := by rfl

/-- The vee map is left-inverse to the hat map: $(\hat{x})^\vee = x$. -/
@[simp] theorem veeMap_hatMap (x : Fin 3 → ℝ) : veeMap (hatMap x) = x :=
  Dynamics.skewAxialVec_crossProductMatrix x

/-- On skew-symmetric matrices $A^\intercal = -A$, the hat map is right-inverse to the vee map:
$\widehat{A^\vee} = A$. -/
theorem hatMap_veeMap {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) : hatMap (veeMap A) = A :=
  (Dynamics.crossProductMatrix_skewAxialVec_of_transpose_eq_neg hA).symm

theorem hatMap_injective : Function.Injective hatMap := Dynamics.crossProductMatrix_injective

@[simp] theorem hatMap_zero : hatMap 0 = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [hatMap_apply]

theorem hatMap_add (x y : Fin 3 → ℝ) : hatMap (x + y) = hatMap x + hatMap y :=
  map_add (TauCeti.crossProductMatrix ℝ) x y

theorem hatMap_sub (x y : Fin 3 → ℝ) : hatMap (x - y) = hatMap x - hatMap y :=
  map_sub (TauCeti.crossProductMatrix ℝ) x y

theorem hatMap_neg (x : Fin 3 → ℝ) : hatMap (-x) = -hatMap x :=
  map_neg (TauCeti.crossProductMatrix ℝ) x

theorem hatMap_smul (c : ℝ) (x : Fin 3 → ℝ) : hatMap (c • x) = c • hatMap x :=
  map_smul (TauCeti.crossProductMatrix ℝ) c x

@[simp] theorem veeMap_zero : veeMap 0 = 0 := Dynamics.skewAxialVec_zero_matrix

theorem veeMap_add (A B : Matrix (Fin 3) (Fin 3) ℝ) : veeMap (A + B) = veeMap A + veeMap B :=
  Dynamics.skewAxialVec_add A B

theorem veeMap_neg (A : Matrix (Fin 3) (Fin 3) ℝ) : veeMap (-A) = -veeMap A :=
  Dynamics.skewAxialVec_neg A

theorem veeMap_sub (A B : Matrix (Fin 3) (Fin 3) ℝ) : veeMap (A - B) = veeMap A - veeMap B := by
  ext i; fin_cases i <;> simp [sub_eq_add_neg, add_comm]

theorem veeMap_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) : veeMap (c • A) = c • veeMap A := by
  ext i; fin_cases i <;> simp

/-- Skew-symmetry of the hat map: $\hat{x}^\intercal = -\hat{x}$. -/
theorem hatMap_transpose (x : Fin 3 → ℝ) : (hatMap x)ᵀ = -hatMap x :=
  TauCeti.transpose_crossProductMatrix x

/-- Action of $\hat{x}$ on a vector $y \in \mathbb{R}^3$: $\hat{x} y = x \times y$. -/
theorem hatMap_mulVec_eq_cross (x y : Fin 3 → ℝ) : hatMap x *ᵥ y = x ⨯₃ y :=
  TauCeti.crossProductMatrix_mulVec x y

/-- Skew-symmetry orthogonality: $y^\intercal (\hat{x} y) = 0$. -/
theorem dotProduct_hatMap_mulVec_self (x y : Fin 3 → ℝ) : y ⬝ᵥ (hatMap x *ᵥ y) = 0 := by
  simp only [dotProduct, Matrix.mulVec, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Lagrange's cross-product norm identity in hat-map form:
$\|\hat{x} y\|^2 + (x^\intercal y)^2 = \|x\|^2 \|y\|^2$. -/
theorem euclideanNorm_hatMap_mulVec_sq_add_dotProduct_sq (x y : Fin 3 → ℝ) :
    euclideanNorm (hatMap x *ᵥ y) ^ 2 + (x ⬝ᵥ y) ^ 2 =
      euclideanNorm x ^ 2 * euclideanNorm y ^ 2 := by
  simp only [euclideanNorm_sq, dotProduct, Matrix.mulVec, hatMap_apply, Matrix.of_apply,
    Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- Submultiplicative Euclidean norm bound $\|\hat{x} y\| \le \|x\| \|y\|$. -/
theorem euclideanNorm_hatMap_mulVec_le (x y : Fin 3 → ℝ) :
    euclideanNorm (hatMap x *ᵥ y) ≤ euclideanNorm x * euclideanNorm y := by
  have hsq : euclideanNorm (hatMap x *ᵥ y) ^ 2 ≤ (euclideanNorm x * euclideanNorm y) ^ 2 := by
    rw [mul_pow, ← euclideanNorm_hatMap_mulVec_sq_add_dotProduct_sq x y]
    linarith [sq_nonneg (x ⬝ᵥ y)]
  have hnonneg : 0 ≤ euclideanNorm x * euclideanNorm y :=
    mul_nonneg (euclideanNorm_nonneg x) (euclideanNorm_nonneg y)
  rwa [← Real.sqrt_sq (euclideanNorm_nonneg _), ← Real.sqrt_sq hnonneg,
    Real.sqrt_le_sqrt_iff (sq_nonneg _)]

/-- Operator norm bound $\|\hat{x}\| \le \|x\|$. -/
theorem l2_opNorm_hatMap_le (x : Fin 3 → ℝ) : ‖hatMap x‖ ≤ euclideanNorm x :=
  l2_opNorm_le_of_forall_euclideanNorm_le (euclideanNorm_nonneg x)
    (euclideanNorm_hatMap_mulVec_le x)

/-- **Section II-B, Lemma 2(1)**:
$\hat{x} y = x \times y = -y \times x = -\hat{y} x$. -/
theorem hatMap_mulVec (x y : Fin 3 → ℝ) :
    hatMap x *ᵥ y = x ⨯₃ y ∧ x ⨯₃ y = -(y ⨯₃ x) ∧ -(y ⨯₃ x) = -(hatMap y *ᵥ x) :=
  ⟨hatMap_mulVec_eq_cross x y, neg_eq_iff_eq_neg.mp (cross_anticomm x y),
    by rw [hatMap_mulVec_eq_cross]⟩

/-- **Section II-B, Lemma 2(2)**:
$\mathrm{tr}[A \hat{x}] = \frac{1}{2}\mathrm{tr}[\hat{x}(A - A^\intercal)] =
-x^\intercal (A - A^\intercal)^\vee$. -/
theorem trace_mul_hatMap (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    (A * hatMap x).trace = (1 / 2 : ℝ) * (hatMap x * (A - Aᵀ)).trace ∧
      (1 / 2 : ℝ) * (hatMap x * (A - Aᵀ)).trace = -(x ⬝ᵥ veeMap (A - Aᵀ)) := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.transpose_apply, hatMap_apply, Matrix.of_apply, dotProduct, veeMap_def,
      Dynamics.skewAxialVec_def, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    ring

/-- **Section II-B, Lemma 2(3)**:
$\hat{x} A + A^\intercal \hat{x} = ((\mathrm{tr}[A] I - A) x)^\wedge$. -/
theorem hatMap_mul_add_transpose_mul_hatMap (A : Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    hatMap x * A + Aᵀ * hatMap x =
      hatMap ((A.trace • (1 : Matrix (Fin 3) (Fin 3) ℝ) - A) *ᵥ x) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply, Matrix.trace, Matrix.diag_apply, Matrix.mulVec,
      dotProduct, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, smul_eq_mul, ite_true,
      Fin.reduceEq, ite_false] <;>
    ring

/-- **Section II-B, Lemma 2(4)**:
$R \hat{x} R^\intercal = \widehat{R x}$ for all $R \in \mathrm{SO}(3)$ and $x \in \mathbb{R}^3$. -/
theorem conj_hatMap_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    R * hatMap x * Rᵀ = hatMap (R *ᵥ x) :=
  Dynamics.crossProductMatrix_conj_of_mem_specialOrthogonalGroup hR x

/-! ### 2. Rodrigues' Rotation Formula (Section II-B, Lemma 3) -/

/-- The Euler–Rodrigues rotation matrix associated to an axis-angle vector $x \in \mathbb{R}^3$:
$I_3 + \frac{\sin(\|x\|)}{\|x\|}\hat{x} + \frac{1 - \cos(\|x\|)}{\|x\|^2}\hat{x}^2$ for
$x \neq 0$, and $I_3$ for $x = 0$. -/
noncomputable def rodriguesMatrix (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  if x = 0 then 1
  else
    1 + (Real.sin (euclideanNorm x) / euclideanNorm x) • hatMap x +
      ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2) • (hatMap x ^ 2)

theorem rodriguesMatrix_def (x : Fin 3 → ℝ) :
    rodriguesMatrix x =
      if x = 0 then 1
      else
        1 + (Real.sin (euclideanNorm x) / euclideanNorm x) • hatMap x +
          ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2) • (hatMap x ^ 2) := by rfl

@[simp] theorem rodriguesMatrix_zero : rodriguesMatrix 0 = 1 := by simp [rodriguesMatrix_def]

theorem rodriguesMatrix_of_ne_zero {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    rodriguesMatrix x =
      1 + (Real.sin (euclideanNorm x) / euclideanNorm x) • hatMap x +
        ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2) • (hatMap x ^ 2) := by
  simp [rodriguesMatrix_def, hx]

/-- Unconditional form of `rodriguesMatrix`: at $x = 0$, $\hat{x} = 0$, so the formula evaluates
to $I_3$ without branching. -/
theorem rodriguesMatrix_eq_unconditional (x : Fin 3 → ℝ) :
    rodriguesMatrix x =
      1 + (Real.sin (euclideanNorm x) / euclideanNorm x) • hatMap x +
        ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2) • (hatMap x ^ 2) := by
  by_cases hx : x = 0
  · subst hx; simp [sq]
  · exact rodriguesMatrix_of_ne_zero hx

/-- Cubic identity for the hat matrix: $\hat{x}^3 = -\|x\|^2 \hat{x}$. -/
theorem hatMap_pow_three (x : Fin 3 → ℝ) :
    hatMap x ^ 3 = -(euclideanNorm x ^ 2) • hatMap x := by
  rw [euclideanNorm_sq, pow_three']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Matrix.smul_apply, dotProduct, hatMap_apply, Matrix.of_apply,
      Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, smul_eq_mul] <;>
    ring

/-- The matrix exponential of $\hat{x}$ equals the Euler–Rodrigues matrix `rodriguesMatrix x`. -/
theorem exp_hatMap_eq_rodriguesMatrix (x : Fin 3 → ℝ) :
    NormedSpace.exp (hatMap x) = rodriguesMatrix x := by
  by_cases hx : x = 0
  · subst hx; simp
  · set r : ℝ := euclideanNorm x
    have hr_pos : 0 < r := euclideanNorm_pos_iff.mpr hx
    have hr : r ≠ 0 := hr_pos.ne'
    have hr2 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr
    let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun t ↦
      1 + (Real.sin (t * r) / r) • hatMap x +
        ((1 - Real.cos (t * r)) / r ^ 2) • (hatMap x ^ 2)
    have hR0 : R 0 = 1 := by simp [R]
    have hR1 : R 1 = rodriguesMatrix x := by simp [R, rodriguesMatrix_of_ne_zero hx, r]
    have hderiv : ∀ t ∈ Set.univ, ∀ i j,
        HasDerivAt (fun s ↦ R s i j) ((R t * hatMap x) i j) t := by
      intro t _ i j
      have hmul : HasDerivAt (fun s : ℝ ↦ s * r) r t :=
        ((hasDerivAt_id' t).mul_const r).congr_deriv (one_mul r)
      have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s * r) / r) (Real.cos (t * r)) t := by
        refine (((Real.hasDerivAt_sin (t * r)).comp t hmul).div_const r).congr_deriv ?_
        exact mul_div_cancel_right₀ (Real.cos (t * r)) hr
      have hcos : HasDerivAt (fun s : ℝ ↦ (1 - Real.cos (s * r)) / r ^ 2)
          (Real.sin (t * r) / r) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ 1 - Real.cos (s * r)) (Real.sin (t * r) * r) t := by
          simpa using ((Real.hasDerivAt_cos (t * r)).comp t hmul).const_sub 1
        refine (h1.div_const (r ^ 2)).congr_deriv ?_
        rw [sq, mul_div_mul_right _ _ hr]
      have hR_ij : HasDerivAt (fun s ↦ R s i j)
          (Real.cos (t * r) * hatMap x i j +
            (Real.sin (t * r) / r) * (hatMap x ^ 2) i j) t := by
        simp only [R, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have hsum := ((hasDerivAt_const t ((1 : Matrix (Fin 3) (Fin 3) ℝ) i j)).fun_add
          (hsin.mul_const (hatMap x i j))).fun_add (hcos.mul_const ((hatMap x ^ 2) i j))
        exact hsum.congr_deriv (by ring)
      have hprod : R t * hatMap x =
          Real.cos (t * r) • hatMap x + (Real.sin (t * r) / r) • (hatMap x ^ 2) := by
        calc R t * hatMap x
            = (1 + (Real.sin (t * r) / r) • hatMap x +
                ((1 - Real.cos (t * r)) / r ^ 2) • (hatMap x ^ 2)) * hatMap x := rfl
          _ = hatMap x + (Real.sin (t * r) / r) • (hatMap x ^ 2) +
                ((1 - Real.cos (t * r)) / r ^ 2) • (hatMap x ^ 3) := by
              simp only [Matrix.add_mul, one_mul, Matrix.smul_mul, pow_succ, pow_zero]
          _ = hatMap x + (Real.sin (t * r) / r) • (hatMap x ^ 2) +
                (-(1 - Real.cos (t * r))) • hatMap x := by
              rw [hatMap_pow_three x]
              congr 1
              change ((1 - Real.cos (t * r)) / r ^ 2) • ((-r ^ 2) • hatMap x) = _
              rw [smul_smul]
              congr 1
              calc (1 - Real.cos (t * r)) / r ^ 2 * (-r ^ 2)
                  = -((1 - Real.cos (t * r)) / r ^ 2 * r ^ 2) := by ring
                _ = -(1 - Real.cos (t * r)) := by rw [div_mul_cancel₀ _ hr2]
          _ = Real.cos (t * r) • hatMap x + (Real.sin (t * r) / r) • (hatMap x ^ 2) := by
              ext a b; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      refine hR_ij.congr_deriv ?_
      rw [hprod]; simp [Matrix.add_apply, Matrix.smul_apply]
    have hexp := Dynamics.eq_mul_exp_of_deriv_eq_mul_const isOpen_univ isPreconnected_univ
      (Set.mem_univ (0 : ℝ)) hderiv 1 (Set.mem_univ 1)
    rw [hR1, hR0, one_mul, sub_zero, one_smul] at hexp
    exact hexp.symm

private lemma exists_fixed_unit_vec_of_mem_specialOrthogonalGroup
    {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ v : Fin 3 → ℝ, v ≠ 0 ∧ R *ᵥ v = v := by
  have hRRt : R * Rᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hR.1
  by_cases hw : veeMap (R - Rᵀ) ≠ 0
  · refine ⟨veeMap (R - Rᵀ), hw, ?_⟩
    apply hatMap_injective
    have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    rw [← conj_hatMap_of_mem_specialOrthogonalGroup hR, hatMap_veeMap hskew]
    calc R * (R - Rᵀ) * Rᵀ = R * (R * Rᵀ) - (R * Rᵀ) * Rᵀ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
      _ = R - Rᵀ := by rw [hRRt, mul_one, one_mul]
  · push Not at hw
    have hskew : (R - Rᵀ)ᵀ = -(R - Rᵀ) := by
      rw [Matrix.transpose_sub, Matrix.transpose_transpose, neg_sub]
    have hsub : R - Rᵀ = 0 := by rw [← hatMap_veeMap hskew, hw, hatMap_zero]
    have hsymm : Rᵀ = R := (sub_eq_zero.mp hsub).symm
    have hR2 : R * R = 1 := by nth_rw 2 [← hsymm]; exact hRRt
    have hne : ∃ i : Fin 3, (R + 1) *ᵥ Pi.single i 1 ≠ 0 := by
      by_contra! hall
      have hR1 : R + 1 = 0 := by
        ext j i
        have hij := congrFun (hall i) j
        simpa only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply,
          Matrix.zero_apply] using hij
      have hdet : R.det = -1 := by
        rw [eq_neg_of_add_eq_zero_left hR1, Matrix.det_neg, Fintype.card_fin, Matrix.det_one]
        norm_num
      have hRdet1 : R.det = 1 := hR.2
      linarith
    obtain ⟨i, hi⟩ := hne
    refine ⟨(R + 1) *ᵥ Pi.single i 1, hi, ?_⟩
    rw [Matrix.mulVec_mulVec, Matrix.mul_add, hR2, mul_one, add_comm]

private lemma eq_rotMatX_of_mem_specialOrthogonalGroup_of_mulVec_e0
    {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (h0 : M *ᵥ ![1, 0, 0] = ![1, 0, 0]) :
    ∃ θ : ℝ, Dynamics.rotMatX θ = M := by
  have hM00 : M 0 0 = 1 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun h0 0
  have hrow0 : M 0 0 ^ 2 + M 0 1 ^ 2 + M 0 2 ^ 2 = 1 := by
    have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff _ _).mp hM.1) 0 0
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, sq] using h
  have hM01 : M 0 1 = 0 := by
    rw [hM00] at hrow0; nlinarith [sq_nonneg (M 0 1), sq_nonneg (M 0 2)]
  have hcol1 : M 0 1 ^ 2 + M 1 1 ^ 2 + M 2 1 ^ 2 = 1 := by
    have h := congrFun₂ ((Matrix.mem_orthogonalGroup_iff' _ _).mp hM.1) 1 1
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply_eq, sq] using h
  have h11_21 : M 1 1 ^ 2 + M 2 1 ^ 2 = 1 := by rw [hM01] at hcol1; linarith
  obtain ⟨t, hcos, hsin⟩ := TauCeti.exists_cos_sin_two_pi_mul_eq h11_21
  set θ : ℝ := 2 * Real.pi * t
  refine ⟨θ, ?_⟩
  set N : Matrix (Fin 3) (Fin 3) ℝ := (Dynamics.rotMatX θ)ᵀ * M
  have hN_SO : N ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _
      (Dynamics.transpose_mem_specialOrthogonalGroup
        (Dynamics.rotMatX_mem_specialOrthogonalGroup θ))
      hM
  have hMe1 : M *ᵥ ![0, 1, 0] = Dynamics.rotMatX θ *ᵥ ![0, 1, 0] := by
    ext i
    fin_cases i <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, hM01, ← hcos, ← hsin, θ]
  have hRe0 : Dynamics.rotMatX θ *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hNe0 : N *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    calc N *ᵥ ![1, 0, 0]
        = (Dynamics.rotMatX θ)ᵀ *ᵥ (M *ᵥ ![1, 0, 0]) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (Dynamics.rotMatX θ)ᵀ *ᵥ (Dynamics.rotMatX θ *ᵥ ![1, 0, 0]) := by rw [h0, hRe0]
      _ = ((Dynamics.rotMatX θ)ᵀ * Dynamics.rotMatX θ) *ᵥ ![1, 0, 0] :=
          Matrix.mulVec_mulVec _ _ _
      _ = ![1, 0, 0] := by rw [Dynamics.transpose_mul_rotMatX, Matrix.one_mulVec]
  have hNe1 : N *ᵥ ![0, 1, 0] = ![0, 1, 0] := by
    rw [← Matrix.mulVec_mulVec, hMe1, Matrix.mulVec_mulVec,
      Dynamics.transpose_mul_rotMatX, Matrix.one_mulVec]
  have he2_cross : (![0, 0, 1] : Fin 3 → ℝ) = ![1, 0, 0] ⨯₃ ![0, 1, 0] := by
    ext i; fin_cases i <;> simp
  have hNe2 : N *ᵥ ![0, 0, 1] = ![0, 0, 1] := by
    rw [he2_cross, ← Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup hN_SO, hNe0, hNe1]
  have hN1 : N = 1 := by
    have hs0 : (Pi.single 0 1 : Fin 3 → ℝ) = ![1, 0, 0] := by ext k; fin_cases k <;> simp
    have hs1 : (Pi.single 1 1 : Fin 3 → ℝ) = ![0, 1, 0] := by ext k; fin_cases k <;> simp
    have hs2 : (Pi.single 2 1 : Fin 3 → ℝ) = ![0, 0, 1] := by ext k; fin_cases k <;> simp
    ext i j
    have hj : (N *ᵥ Pi.single j 1) i = ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ Pi.single j 1) i := by
      rw [Matrix.one_mulVec]
      fin_cases j
      · simp only [Fin.zero_eta, hs0, hNe0]
      · simp only [Fin.mk_one, hs1, hNe1]
      · simp only [Fin.reduceFinMk, hs2, hNe2]
    simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using hj
  calc Dynamics.rotMatX θ = Dynamics.rotMatX θ * N := by rw [hN1, mul_one]
    _ = (Dynamics.rotMatX θ * (Dynamics.rotMatX θ)ᵀ) * M := (Matrix.mul_assoc _ _ _).symm
    _ = M := by rw [Dynamics.rotMatX_mul_transpose, one_mul]

/-- **Euler–Rodrigues theorem (Section II-B, Lemma 3)**: for every $R \in \mathrm{SO}(3)$, there
exists $x \in \mathbb{R}^3$ such that $R = \exp(\hat{x}) = \mathrm{rodriguesMatrix}(x)$. -/
theorem exists_exp_hatMap_eq_of_mem_specialOrthogonalGroup {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ x : Fin 3 → ℝ, R = NormedSpace.exp (hatMap x) ∧
      NormedSpace.exp (hatMap x) = rodriguesMatrix x := by
  obtain ⟨v, hv_ne, hRv⟩ := exists_fixed_unit_vec_of_mem_specialOrthogonalGroup hR
  let u : Fin 3 → ℝ := if v ⨯₃ ![1, 0, 0] ≠ 0 then ![1, 0, 0] else ![0, 1, 0]
  have hvu : v ⨯₃ u ≠ 0 := by
    dsimp only [u]
    split_ifs with h1
    · exact h1
    · push Not at h1
      intro h2
      apply hv_ne
      have hv1 : v 1 = 0 := by simpa using congrFun h1 2
      have hv2 : v 2 = 0 := by simpa using congrFun h1 1
      have hv0 : v 0 = 0 := by simpa using congrFun h2 2
      ext i; fin_cases i <;> simp [hv0, hv1, hv2]
  set Q : Matrix (Fin 3) (Fin 3) ℝ := Dynamics.frameOfNoncollinear v u
  have hQ_SO : Q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Dynamics.frameOfNoncollinear_mem_specialOrthogonalGroup hvu
  have hQ_inv : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff _ _).mp hQ_SO.1
  have hQ_inv' : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' _ _).mp hQ_SO.1
  have hQe0 : Q *ᵥ ![1, 0, 0] = (Real.sqrt (v ⬝ᵥ v))⁻¹ • v := by
    ext i
    simp [Q, Dynamics.frameOfNoncollinear_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply]
  have hRQe0 : R *ᵥ (Q *ᵥ ![1, 0, 0]) = Q *ᵥ ![1, 0, 0] := by rw [hQe0, Matrix.mulVec_smul, hRv]
  set M : Matrix (Fin 3) (Fin 3) ℝ := Qᵀ * R * Q
  have hM_SO : M ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    Submonoid.mul_mem _
      (Submonoid.mul_mem _ (Dynamics.transpose_mem_specialOrthogonalGroup hQ_SO) hR) hQ_SO
  have hMe0 : M *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
    dsimp only [M]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hRQe0,
      Matrix.mulVec_mulVec, hQ_inv', Matrix.one_mulVec]
  obtain ⟨θ, hθ⟩ := eq_rotMatX_of_mem_specialOrthogonalGroup_of_mulVec_e0 hM_SO hMe0
  let x : Fin 3 → ℝ := θ • (Q *ᵥ ![1, 0, 0])
  refine ⟨x, ?_, exp_hatMap_eq_rodriguesMatrix x⟩
  have hR_conj : R = Q * M * Qᵀ := by
    dsimp only [M]
    calc R = 1 * R * 1 := by rw [one_mul, mul_one]
      _ = (Q * Qᵀ) * R * (Q * Qᵀ) := by rw [hQ_inv]
      _ = Q * (Qᵀ * R * Q) * Qᵀ := by simp only [Matrix.mul_assoc]
  rw [hR_conj, ← hθ, Dynamics.rotMatX_eq_exp]
  have hconj_exp :
      Q * NormedSpace.exp (θ • TauCeti.crossProductMatrix ℝ ![1, 0, 0]) * Qᵀ =
        NormedSpace.exp (Q * (θ • TauCeti.crossProductMatrix ℝ ![1, 0, 0]) * Qᵀ) :=
    (Matrix.exp_units_conj ⟨Q, Qᵀ, hQ_inv, hQ_inv'⟩ _).symm
  rw [hconj_exp, Matrix.mul_smul, Matrix.smul_mul]
  change NormedSpace.exp (θ • (Q * hatMap ![1, 0, 0] * Qᵀ)) = NormedSpace.exp (hatMap x)
  rw [conj_hatMap_of_mem_specialOrthogonalGroup hQ_SO, ← hatMap_smul]

/-- Trace of the Euler–Rodrigues matrix:
$\mathrm{tr}(\mathrm{rodriguesMatrix}(x)) = 1 + 2\cos(\|x\|)$. -/
theorem trace_rodriguesMatrix (x : Fin 3 → ℝ) :
    (rodriguesMatrix x).trace = 1 + 2 * Real.cos (euclideanNorm x) := by
  by_cases hx : x = 0
  · subst hx; simp [Matrix.trace]; norm_num
  · rw [rodriguesMatrix_of_ne_zero hx]
    have htr1 : (hatMap x).trace = 0 := by simp [Matrix.trace, Fin.sum_univ_three, hatMap_apply]
    have htr2 : (hatMap x ^ 2).trace = -2 * euclideanNorm x ^ 2 := by
      rw [euclideanNorm_sq, pow_two]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, hatMap_apply,
        Matrix.of_apply, Fin.sum_univ_three, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      ring
    have hr2 : euclideanNorm x ^ 2 ≠ 0 := pow_ne_zero 2 (euclideanNorm_pos_iff.mpr hx).ne'
    simp only [Matrix.trace_add, Matrix.trace_smul, htr1, htr2, smul_eq_mul, mul_zero, add_zero]
    have htr_one : (1 : Matrix (Fin 3) (Fin 3) ℝ).trace = 3 := by simp [Matrix.trace]
    rw [htr_one]
    calc (3 : ℝ) + (1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2 *
          (-2 * euclideanNorm x ^ 2)
        = 3 - 2 * ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2 *
            euclideanNorm x ^ 2) := by ring
      _ = 3 - 2 * (1 - Real.cos (euclideanNorm x)) := by rw [div_mul_cancel₀ _ hr2]
      _ = 1 + 2 * Real.cos (euclideanNorm x) := by ring

/-- Skew-symmetric part of the Euler–Rodrigues matrix:
$\frac{1}{2}(\mathrm{rodriguesMatrix}(x) - \mathrm{rodriguesMatrix}(x)^\intercal)^\vee =
\frac{\sin(\|x\|)}{\|x\|} x$ (and $0$ at $x = 0$). -/
theorem veeMap_sub_transpose_rodriguesMatrix (x : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • veeMap (rodriguesMatrix x - (rodriguesMatrix x)ᵀ) =
      if x = 0 then 0 else (Real.sin (euclideanNorm x) / euclideanNorm x) • x := by
  by_cases hx : x = 0
  · subst hx; simp
  · simp only [hx, ↓reduceIte, rodriguesMatrix_of_ne_zero hx]
    have hsq_symm : (hatMap x ^ 2)ᵀ = hatMap x ^ 2 := by
      rw [sq, Matrix.transpose_mul, hatMap_transpose, neg_mul_neg]
    have hsub :
        1 + (Real.sin (euclideanNorm x) / euclideanNorm x) • hatMap x +
          ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2) • (hatMap x ^ 2) -
        (1 + (Real.sin (euclideanNorm x) / euclideanNorm x) • hatMap x +
          ((1 - Real.cos (euclideanNorm x)) / euclideanNorm x ^ 2) • (hatMap x ^ 2))ᵀ =
        (2 * (Real.sin (euclideanNorm x) / euclideanNorm x)) • hatMap x := by
      rw [Matrix.transpose_add, Matrix.transpose_add, Matrix.transpose_one,
        Matrix.transpose_smul, Matrix.transpose_smul, hatMap_transpose, hsq_symm]
      ext i j
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply,
        smul_eq_mul]
      ring
    rw [hsub, veeMap_smul, veeMap_hatMap, smul_smul]
    congr 1; ring

/-! ### 3. Kinematic ODE Invariance of $\mathrm{SO}(3)$ -/

private lemma eq_const_of_hasDerivWithinAt_zero {I : Set ℝ} [I.OrdConnected] {t₀ : ℝ}
    (ht₀ : t₀ ∈ I) {f : ℝ → ℝ} (hf : ∀ t ∈ I, HasDerivWithinAt f 0 I t) {t : ℝ} (ht : t ∈ I) :
    f t = f t₀ := by
  set a : ℝ := min t₀ t
  set b : ℝ := max t₀ t
  have hab : a ≤ b := min_le_max
  have hIcc : Set.Icc a b ⊆ I := by
    simpa only [Set.uIcc, a, b] using Set.OrdConnected.uIcc_subset inferInstance ht₀ ht
  have hcont : ContinuousOn f (Set.Icc a b) :=
    fun s hs ↦ (hf s (hIcc hs)).continuousWithinAt.mono hIcc
  have hmono : MonotoneOn f (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont
      (fun s hs ↦ (hf s (hIcc (interior_subset hs))).mono (interior_subset.trans hIcc))
      (fun _ _ ↦ le_rfl)
  have hmono_neg : MonotoneOn (-f) (Set.Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hcont.neg
      (fun s hs ↦
        (((hf s (hIcc (interior_subset hs))).mono (interior_subset.trans hIcc)).neg).congr_deriv
          neg_zero)
      (fun _ _ ↦ le_rfl)
  have ha_mem : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hb_mem : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  have hfab : f a = f b := le_antisymm (hmono ha_mem hb_mem hab)
    (neg_le_neg_iff.mp (hmono_neg ha_mem hb_mem hab))
  rcases le_total t₀ t with hle | hle
  · have ha_eq : a = t₀ := min_eq_left hle
    have hb_eq : b = t := max_eq_right hle
    rw [← hb_eq, ← ha_eq, hfab]
  · have ha_eq : a = t := min_eq_right hle
    have hb_eq : b = t₀ := max_eq_left hle
    rw [← ha_eq, ← hb_eq, hfab]

/-- Any differentiable matrix trajectory $R : \mathbb{R} \to \mathbb{R}^{3 \times 3}$ on an
interval $I$ satisfying $R(t_0) \in \mathrm{SO}(3)$ and $\dot{R}(t) = R(t) \widehat{\omega(t)}$
remains in $\mathrm{SO}(3)$ for all $t \in I$. -/
theorem mem_specialOrthogonalGroup_of_hasDerivWithinAt {I : Set ℝ} [I.OrdConnected]
    {t₀ : ℝ} (ht₀ : t₀ ∈ I) {R : ℝ → Matrix (Fin 3) (Fin 3) ℝ}
    {ω : ℝ → Fin 3 → ℝ} (hR₀ : R t₀ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hderiv : ∀ t ∈ I, ∀ i j,
      HasDerivWithinAt (fun s ↦ R s i j) ((R t * hatMap (ω t)) i j) I t) :
    ∀ t ∈ I, R t ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have horth : ∀ t ∈ I, R t * (R t)ᵀ = 1 := by
    intro t ht
    ext i k
    have hg_deriv : ∀ s ∈ I, HasDerivWithinAt (fun u ↦ (R u * (R u)ᵀ) i k) 0 I s := by
      intro s hs
      have hsum : HasDerivWithinAt (fun u ↦ ∑ j : Fin 3, R u i j * R u k j)
          (∑ j : Fin 3, ((R s * hatMap (ω s)) i j * R s k j +
            R s i j * (R s * hatMap (ω s)) k j)) I s :=
        HasDerivWithinAt.fun_sum fun j _ ↦ (hderiv s hs i j).mul (hderiv s hs k j)
      have hzero : (∑ j : Fin 3, ((R s * hatMap (ω s)) i j * R s k j +
          R s i j * (R s * hatMap (ω s)) k j)) = 0 := by
        simp only [Matrix.mul_apply, hatMap_apply, Matrix.of_apply, Fin.sum_univ_three,
          Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        ring
      rw [hzero] at hsum
      simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hsum
    rw [eq_const_of_hasDerivWithinAt_zero ht₀ hg_deriv ht,
      (Matrix.mem_orthogonalGroup_iff _ _).mp hR₀.1]
  have hdet_sq : ∀ s ∈ I, (R s).det * (R s).det = 1 := by
    intro s hs
    calc (R s).det * (R s).det
        = (R s).det * (R s)ᵀ.det := by rw [Matrix.det_transpose]
      _ = (R s * (R s)ᵀ).det := (Matrix.det_mul _ _).symm
      _ = 1 := by rw [horth s hs, Matrix.det_one]
  intro t ht
  refine ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr (horth t ht), ?_⟩
  rcases mul_self_eq_one_iff.mp (hdet_sq t ht) with h1 | hm1
  · exact h1
  · exfalso
    have huIcc : Set.uIcc t₀ t ⊆ I := Set.OrdConnected.uIcc_subset inferInstance ht₀ ht
    have hcont_entry : ∀ i j, ContinuousOn (fun s ↦ R s i j) (Set.uIcc t₀ t) :=
      fun i j s hs ↦ (hderiv s (huIcc hs) i j).continuousWithinAt.mono huIcc
    have hdet_cont : ContinuousOn (fun s ↦ (R s).det) (Set.uIcc t₀ t) := by
      have hdet_eq : (fun s ↦ (R s).det) = fun s ↦
          R s 0 0 * (R s 1 1 * R s 2 2 - R s 1 2 * R s 2 1) -
            R s 0 1 * (R s 1 0 * R s 2 2 - R s 1 2 * R s 2 0) +
            R s 0 2 * (R s 1 0 * R s 2 1 - R s 1 1 * R s 2 0) := by
        ext s; rw [Matrix.det_fin_three (R s)]; ring
      rw [hdet_eq]
      exact (((hcont_entry 0 0).mul
          (((hcont_entry 1 1).mul (hcont_entry 2 2)).sub
            ((hcont_entry 1 2).mul (hcont_entry 2 1)))).sub
        ((hcont_entry 0 1).mul
          (((hcont_entry 1 0).mul (hcont_entry 2 2)).sub
            ((hcont_entry 1 2).mul (hcont_entry 2 0))))).add
        ((hcont_entry 0 2).mul
          (((hcont_entry 1 0).mul (hcont_entry 2 1)).sub
            ((hcont_entry 1 1).mul (hcont_entry 2 0))))
    have hR0_det : (R t₀).det = 1 := hR₀.2
    have h0_mem : (0 : ℝ) ∈ Set.uIcc (R t₀).det (R t).det := by
      rw [hR0_det, hm1, Set.uIcc_of_ge (by norm_num : (-1 : ℝ) ≤ 1)]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨c, hc_mem, hc_zero⟩ := intermediate_value_uIcc hdet_cont h0_mem
    dsimp only at hc_zero
    have hc1 := hdet_sq c (huIcc hc_mem)
    rw [hc_zero, mul_zero] at hc1
    norm_num at hc1

end

end Papers.arxiv_2405_20502

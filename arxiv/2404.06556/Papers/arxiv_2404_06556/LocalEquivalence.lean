module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony M. Bloch, Peter E. Crouch, Tudor S.
   Ratiu, "Symmetric Discrete Optimal Control and Deep Learning", arXiv:2404.06556,
   https://arxiv.org/abs/2404.06556v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Papers.arxiv_2404_06556.Defs
public import TauCeti.Geometry.Symplectic.AlmostComplex
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import TauCeti.Analysis.SpecialFunctions.Exponential

/-!
# Local Equivalence, `C`/`S` Invariance, and `gl(n) × gl(n)` Hamiltonian Form (§3.3)

Formalization of Section 3.3 of Anthony M. Bloch, Peter E. Crouch, and Tudor S. Ratiu,
*Symmetric Discrete Optimal Control and Deep Learning* (`arXiv:2404.06556`,
`OptDeep_2024m2.tex`, lines 978–1118).

## Main declarations

- **Operator norm necessary condition and critical set `C`**:
  `matOpNorm_sub_le_two_of_mem_SO`, `mem_setC_of_skew_orth`.
- **Matrix `sinh` and `arsinh` on `so(n)` and Proposition `Pequ`**:
  `matSinh`, `isSkewMatrix_matSinh`, `exp_mem_SO_of_skew`, `arsinhCoeff`, `matArsinh`,
  `summable_matArsinh`, `isSkewMatrix_matArsinh`, `matSinh_matArsinh`,
  `exists_sym_lift_of_opNorm_lt_two`, `sym_rigid_body_of_classical_rigid_body_on_SM`.
- **Invariance of `SO(n) × SO(n)`, `C`, and `S`**:
  `mem_SO_of_isSymRigidBodySol`, `matOpNorm_momentum_const_of_isSymRigidBodySol`,
  `setC_invariant_of_isSymRigidBodySol`, `setS_invariant_of_isSymRigidBodySol`.
- **Hamiltonian form on `gl(n) × gl(n)`**:
  `glnSymplecticForm`, `symRigidBodyHam`, `symRigidBodyHam_eq_classical`,
  `hamiltonianVectorField_symRigidBodyHam`, `symRigidBody_hamiltonian_flow_invariant_SO`.
- **Non-vacuity witnesses**:
  `setC_witness_fin_two`, `setS_witness_fin_two`, `symRigidBody_hamiltonian_witness_fin_two`.

## Source correspondence

Compiled source: `OptDeep_2024m2.tex` (`arXiv:2404.06556`):
- Necessary condition `‖M‖_op ≤ 2` (L1000–1007): `matOpNorm_sub_le_two_of_mem_SO`.
- Remark on `C` (L1023–1024): `mem_setC_of_skew_orth`.
- Matrix `sinh` and `arsinh` on `so(n)` (L1026–1045): `matSinh`, `isSkewMatrix_matSinh`,
  `arsinhCoeff`, `matArsinh`, `summable_matArsinh`, `isSkewMatrix_matArsinh`, `matSinh_matArsinh`.
- Proposition `\label{Pequ}` (L1047–1057): `exists_sym_lift_of_opNorm_lt_two`,
  `sym_rigid_body_of_classical_rigid_body_on_SM`.
- Proposition on invariance of `C` and `S` (L1062–1079): `mem_SO_of_isSymRigidBodySol`,
  `matOpNorm_momentum_const_of_isSymRigidBodySol`, `setC_invariant_of_isSymRigidBodySol`,
  `setS_invariant_of_isSymRigidBodySol`.
- Proposition `\label{gln_symp}` / `\label{ourHam}` (L1089–1117): `glnSymplecticForm`,
  `symRigidBodyHam`, `symRigidBodyHam_eq_classical`, `hamiltonianVectorField_symRigidBodyHam`,
  `symRigidBody_hamiltonian_flow_invariant_SO`.
-/

public section

noncomputable section

open scoped BigOperators InnerProductSpace Matrix RightActions

namespace Papers.arxiv_2404_06556

/-! ### 1. Operator Norm Necessary Condition and Critical Set `C` (L1000–1024) -/

section OperatorNormCondition

/-- If `Q, P ∈ SO(n)`, then `‖Qᵀ P - Pᵀ Q‖_op ≤ 2`, giving a necessary condition for solving
`M = Qᵀ P - Pᵀ Q` on `SO(n) × SO(n)`. -/
theorem matOpNorm_sub_le_two_of_mem_SO {n : ℕ} {Q P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hP : P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    matOpNorm (Qᵀ * P - Pᵀ * Q) ≤ 2 := by
  have hQ_le : matOpNorm Q ≤ 1 := matOpNorm_le_one_of_mem_SO hQ
  have hP_le : matOpNorm P ≤ 1 := matOpNorm_le_one_of_mem_SO hP
  have h1 : matOpNorm (Qᵀ * P) ≤ 1 :=
    (matOpNorm_mul_le Qᵀ P).trans <| by
      rw [matOpNorm_transpose]
      exact (mul_le_mul hQ_le hP_le (matOpNorm_nonneg P) zero_le_one).trans_eq (one_mul 1)
  have h2 : matOpNorm (Pᵀ * Q) ≤ 1 :=
    (matOpNorm_mul_le Pᵀ Q).trans <| by
      rw [matOpNorm_transpose]
      exact (mul_le_mul hP_le hQ_le (matOpNorm_nonneg Q) zero_le_one).trans_eq (one_mul 1)
  linarith [matOpNorm_sub_le (Qᵀ * P) (Pᵀ * Q)]

/-- If `n > 0`, `Q, P ∈ SO(n)`, and `Qᵀ P` is skew-symmetric, then `(Q, P) ∈ C`. -/
theorem mem_setC_of_skew_orth {n : ℕ} [NeZero n] {Q P : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hP : P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hskew : IsSkewMatrix (Qᵀ * P)) :
    (Q, P) ∈ setC n := by
  rw [mem_setC_iff]
  refine ⟨hQ, hP, ?_⟩
  have hPQ : Pᵀ * Q = -(Qᵀ * P) := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using (isSkewMatrix_iff _).mp hskew
  have hU : Qᵀ * P ∈ Matrix.unitaryGroup (Fin n) ℝ := by
    have hQt : Qᵀ ∈ Matrix.unitaryGroup (Fin n) ℝ := by
      simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
        Unitary.star_mem hQ.1
    exact mul_mem hQt hP.1
  have hnorm1 : matOpNorm (Qᵀ * P) = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [matOpNorm_eq_norm]
    exact Matrix.l2_opNorm_unitary_eq_one (⟨Qᵀ * P, hU⟩ : Matrix.unitaryGroup (Fin n) ℝ)
  rw [hPQ, sub_neg_eq_add, ← two_smul ℝ (Qᵀ * P), matOpNorm_smul, hnorm1]
  norm_num

end OperatorNormCondition

/-! ### 2. Matrix `sinh`, `arsinh`, and Proposition `Pequ` (L1026–1057) -/

section MatrixSinhArsinh

/-- Matrix hyperbolic sine `sinh ξ = (1 / 2) • (exp ξ - exp (-ξ))`. -/
def matSinh {n : ℕ} (ξ : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (1 / 2 : ℝ) • (NormedSpace.exp ξ - NormedSpace.exp (-ξ))

/-- Definitional expansion of `matSinh`. -/
lemma matSinh_def {n : ℕ} :
    (matSinh (n := n)) = fun ξ ↦ (1 / 2 : ℝ) • (NormedSpace.exp ξ - NormedSpace.exp (-ξ)) := by
  rfl

/-- Pointwise formula for `matSinh`. -/
@[simp]
lemma matSinh_apply {n : ℕ} (ξ : Matrix (Fin n) (Fin n) ℝ) :
    matSinh ξ = (1 / 2 : ℝ) • (NormedSpace.exp ξ - NormedSpace.exp (-ξ)) := by
  rfl

/-- The matrix hyperbolic sine maps `so(n)` into `so(n)`. -/
theorem isSkewMatrix_matSinh {n : ℕ} {ξ : Matrix (Fin n) (Fin n) ℝ}
    (hξ : IsSkewMatrix ξ) : IsSkewMatrix (matSinh ξ) := by
  have hξ' : ξᵀ = -ξ := (isSkewMatrix_iff ξ).mp hξ
  rw [isSkewMatrix_iff, matSinh_apply, Matrix.transpose_smul, Matrix.transpose_sub,
    ← Matrix.exp_transpose, ← Matrix.exp_transpose, Matrix.transpose_neg, hξ', neg_neg,
    ← neg_sub, smul_neg]

/-- The matrix exponential maps every skew-symmetric matrix `ξ ∈ so(n)` into `SO(n)`. -/
theorem exp_mem_SO_of_skew {n : ℕ} {ξ : Matrix (Fin n) (Fin n) ℝ}
    (hξ : IsSkewMatrix ξ) : NormedSpace.exp ξ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hξ' : ξᵀ = -ξ := (isSkewMatrix_iff ξ).mp hξ
  have horth : NormedSpace.exp ξ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.exp_transpose, hξ']
    exact Matrix.exp_mul_exp_neg ξ
  have htrace : ξ.trace = 0 := by
    have htr : ξ.trace = -ξ.trace := by
      calc
        ξ.trace = ξᵀ.trace := (Matrix.trace_transpose ξ).symm
        _ = (-ξ).trace := by rw [hξ']
        _ = -ξ.trace := Matrix.trace_neg ξ
    linarith
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨horth, by rw [Matrix.det_exp, htrace, NormedSpace.exp_zero]⟩

/-- Power-series coefficient `(-1)^k (2k)! / (4^k (k!)^2 (2k + 1))` of `arsinh`. -/
def arsinhCoeff (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) /
    (4 ^ k * (k.factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ))

/-- Definitional expansion of `arsinhCoeff`. -/
lemma arsinhCoeff_def (k : ℕ) :
    arsinhCoeff k =
      (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) /
        (4 ^ k * (k.factorial : ℝ) ^ 2 * (2 * k + 1 : ℝ)) := by
  rfl

/-- Matrix inverse hyperbolic sine `arsinh A = ∑' k, arsinhCoeff k • A ^ (2k + 1)`. -/
def matArsinh {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ∑' k : ℕ, arsinhCoeff k • A ^ (2 * k + 1)

/-- Definitional expansion of `matArsinh`. -/
lemma matArsinh_def {n : ℕ} :
    (matArsinh (n := n)) = fun A ↦ ∑' k : ℕ, arsinhCoeff k • A ^ (2 * k + 1) := by
  rfl

/-- Pointwise power-series formula for `matArsinh`. -/
@[simp]
lemma matArsinh_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matArsinh A = ∑' k : ℕ, arsinhCoeff k • A ^ (2 * k + 1) := by
  rfl

private def binomCoeff (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * ((2 * k).factorial : ℝ) / (4 ^ k * (k.factorial : ℝ) ^ 2)

private lemma binomCoeff_zero : binomCoeff 0 = 1 := by
  simp [binomCoeff]

private lemma arsinhCoeff_eq_binomCoeff_div (k : ℕ) :
    arsinhCoeff k = binomCoeff k / (2 * k + 1 : ℝ) := by
  rw [arsinhCoeff_def, binomCoeff, div_div]

private lemma arsinhCoeff_mul_odd (k : ℕ) :
    arsinhCoeff k * (2 * k + 1 : ℝ) = binomCoeff k := by
  rw [arsinhCoeff_eq_binomCoeff_div]
  exact div_mul_cancel₀ _ (by positivity)

private lemma binomCoeff_succ (k : ℕ) :
    binomCoeff (k + 1) * (2 * (k + 1) : ℝ) = -(2 * k + 1 : ℝ) * binomCoeff k := by
  have h2k : (2 * (k + 1)).factorial = (2 * k + 2) * ((2 * k + 1) * (2 * k).factorial) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simp only [binomCoeff, h2k, Nat.factorial_succ, pow_succ, Nat.cast_mul, Nat.cast_add,
    Nat.cast_ofNat, Nat.cast_one]
  field_simp [hfac_ne, (by positivity : (k + 1 : ℝ) ≠ 0), (by positivity : (4 : ℝ) ^ k ≠ 0)]
  ring

private lemma abs_binomCoeff_le_one (k : ℕ) : |binomCoeff k| ≤ 1 := by
  induction k with
  | zero => simp [binomCoeff_zero]
  | succ k ih =>
    have hpos : (0 : ℝ) < 2 * (k + 1 : ℝ) := by positivity
    have hrec := congrArg abs (binomCoeff_succ k)
    rw [abs_mul, abs_of_pos hpos, abs_mul, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 2 * k + 1)] at hrec
    have hle : (2 * k + 1 : ℝ) * |binomCoeff k| ≤ 2 * (k + 1 : ℝ) :=
      (mul_le_mul_of_nonneg_left ih (by positivity)).trans (by linarith)
    nlinarith

private lemma abs_arsinhCoeff_le_one (k : ℕ) : |arsinhCoeff k| ≤ 1 := by
  rw [arsinhCoeff_eq_binomCoeff_div, abs_div,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * k + 1)]
  exact (div_le_one (by positivity)).mpr
    ((abs_binomCoeff_le_one k).trans (by linarith [Nat.cast_nonneg (α := ℝ) k]))

private lemma eq_of_hasDerivAt_zero_on {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsPreconnected s) {f : ℝ → E}
    (hf : ∀ t ∈ s, HasDerivAt f 0 t) {t₀ t : ℝ} (ht₀ : t₀ ∈ s) (ht : t ∈ s) :
    f t = f t₀ := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := fun _ ↦ 0)
    (C := 0) (fun x hx ↦ (hf x hx).hasDerivWithinAt) (fun _ _ ↦ by simp)
    (isPreconnected_iff_ordConnected.1 hs).convex ht₀ ht
  simpa [sub_eq_zero] using h

section L2OpSeriesProofs

open scoped Matrix.Norms.L2Operator

private lemma l2_opNorm_pow_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    ‖A ^ m‖ ≤ ‖A‖ ^ m := by
  cases m with
  | zero => simpa using (Matrix.l2_opNorm_one_le (n := Fin n) (𝕜 := ℝ))
  | succ k => exact norm_pow_le' A (Nat.succ_pos k)

/-- The `matArsinh` power series converges for every matrix with `matOpNorm A < 1`. -/
theorem summable_matArsinh {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : matOpNorm A < 1) :
    Summable (fun k : ℕ ↦ arsinhCoeff k • A ^ (2 * k + 1)) := by
  have hAnorm : ‖A‖ < 1 := by rwa [← matOpNorm_eq_norm]
  have hu : Summable (fun k : ℕ ↦ ‖A‖ * (‖A‖ ^ 2) ^ k) :=
    (summable_geometric_of_lt_one (sq_nonneg ‖A‖) (by nlinarith [norm_nonneg A])).mul_left ‖A‖
  refine Summable.of_norm_bounded hu fun k ↦ ?_
  rw [norm_smul, Real.norm_eq_abs]
  calc
    |arsinhCoeff k| * ‖A ^ (2 * k + 1)‖ ≤ 1 * ‖A‖ ^ (2 * k + 1) :=
      mul_le_mul (abs_arsinhCoeff_le_one k) (l2_opNorm_pow_le A _) (norm_nonneg _) zero_le_one
    _ = ‖A‖ * (‖A‖ ^ 2) ^ k := by rw [one_mul, pow_succ, pow_mul, mul_comm]

/-- For skew-symmetric `A` with `matOpNorm A < 1`, `matArsinh A` is skew-symmetric. -/
theorem isSkewMatrix_matArsinh {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hskew : IsSkewMatrix A) (hA : matOpNorm A < 1) :
    IsSkewMatrix (matArsinh A) := by
  have hA' : Aᵀ = -A := (isSkewMatrix_iff A).mp hskew
  rw [isSkewMatrix_iff, matArsinh_apply]
  have hcont : Continuous
      (Matrix.transpose : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦ (continuous_apply i).comp (continuous_apply j)
  have hsum := ((summable_matArsinh hA).hasSum).map
    (AddMonoidHom.mk' Matrix.transpose Matrix.transpose_add) hcont
  have hterm : ∀ k : ℕ,
      (arsinhCoeff k • A ^ (2 * k + 1))ᵀ = -(arsinhCoeff k • A ^ (2 * k + 1)) := fun k ↦ by
    rw [Matrix.transpose_smul, Matrix.transpose_pow, hA', Odd.neg_pow ⟨k, rfl⟩, smul_neg]
  have hsum' : HasSum (fun k : ℕ ↦ -(arsinhCoeff k • A ^ (2 * k + 1)))
      (∑' k : ℕ, arsinhCoeff k • A ^ (2 * k + 1))ᵀ := by
    simpa only [Function.comp_def, AddMonoidHom.mk'_apply, hterm] using hsum
  exact hsum'.unique ((summable_matArsinh hA).hasSum.neg)

private lemma commute_tsum_pow {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hAB : Commute A B) {c : ℕ → ℝ} {p : ℕ → ℕ}
    (hs : Summable fun k ↦ c k • A ^ p k) :
    Commute (∑' k, c k • A ^ p k) B := by
  change (∑' k, c k • A ^ p k) * B = B * ∑' k, c k • A ^ p k
  let mulR := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip B
  let mulL := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) B
  have h1 : (∑' k, c k • A ^ p k) * B = ∑' k, c k • (A ^ p k * B) := by
    simpa [mulR, smul_mul_assoc] using mulR.map_tsum hs
  have h2 : B * ∑' k, c k • A ^ p k = ∑' k, c k • (B * A ^ p k) := by
    simpa [mulL, mul_smul_comm] using mulL.map_tsum hs
  rw [h1, h2]
  exact tsum_congr fun k ↦ by rw [(hAB.pow_left (p k)).eq]

private lemma hasDerivAt_exp_of_commute {n : ℕ} {ξ : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {ξ' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hξ : HasDerivAt ξ ξ' t) (hcomm : Commute (ξ t) ξ') :
    HasDerivAt (fun s ↦ NormedSpace.exp (ξ s)) (ξ' * NormedSpace.exp (ξ t)) t := by
  have hf := (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) (ξ t)).comp_hasDerivAt t hξ
  have hint : TauCeti.expFDeriv ℝ (ξ t) ξ' = ξ' * NormedSpace.exp (ξ t) := by
    rw [TauCeti.expFDeriv_apply_eq_integral]
    have hconst : ∀ u : ℝ,
        NormedSpace.exp ((1 - u) • ξ t) * ξ' * NormedSpace.exp (u • ξ t) =
          ξ' * NormedSpace.exp (ξ t) := fun u ↦ by
      have hc1 : Commute (NormedSpace.exp ((1 - u) • ξ t)) ξ' :=
        (hcomm.smul_left (1 - u)).exp_left
      have hc2 : Commute ((1 - u) • ξ t) (u • ξ t) :=
        ((Commute.refl (ξ t)).smul_left (1 - u)).smul_right u
      rw [hc1.eq, Matrix.mul_assoc, ← Matrix.exp_add_of_commute _ _ hc2, ← add_smul,
        sub_add_cancel, one_smul]
    simp only [hconst, intervalIntegral.integral_const, sub_zero, one_smul]
  simpa [Function.comp_def, hint] using hf

/-- For every matrix `A` with `matOpNorm A < 1`, `matSinh (matArsinh A) = A`. -/
theorem matSinh_matArsinh {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : matOpNorm A < 1) :
    matSinh (matArsinh A) = A := by
  let r : ℝ := ‖A‖
  have hr_nonneg : 0 ≤ r := norm_nonneg A
  have hr_lt : r < 1 := by simpa [r, matOpNorm_eq_norm] using hA
  let R : ℝ := 1 + (1 - r) / 2
  have hR_gt : 1 < R := by dsimp only [R]; linarith
  have hR_pos : 0 < R := by linarith
  let q : ℝ := R * r
  have hq_nonneg : 0 ≤ q := mul_nonneg hR_pos.le hr_nonneg
  have hq_lt : q < 1 := by
    have : 1 - q = (1 - r) * (1 - r / 2) := by dsimp only [q, R]; ring
    nlinarith
  have hq2_nonneg : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  let I : Set ℝ := Set.Ioo (-R) R
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_pre : IsPreconnected I := (convex_Ioo (-R) R).isPreconnected
  have h0_mem : (0 : ℝ) ∈ I := ⟨by linarith, by linarith⟩
  have h1_mem : (1 : ℝ) ∈ I := ⟨by linarith, hR_gt⟩
  let gξ : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t ↦ (arsinhCoeff k * t ^ (2 * k + 1)) • A ^ (2 * k + 1)
  let gξ' : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t ↦ (binomCoeff k * t ^ (2 * k)) • A ^ (2 * k + 1)
  let ξ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ∑' k, gξ k t
  let gS : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t ↦ (binomCoeff k * t ^ (2 * k)) • A ^ (2 * k)
  let gS' : ℕ → ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun k t ↦ (binomCoeff k * ((2 * k : ℕ) : ℝ) * t ^ (2 * k - 1)) • A ^ (2 * k)
  let S : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ∑' k, gS k t
  let S' : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ ∑' k, gS' k t
  -- Shared uniform bounds and summability on `I`.
  have hu_S' : Summable (fun k : ℕ ↦ (2 : ℝ) * ((k : ℝ) * (q ^ 2) ^ k)) := by
    have h1 : Summable (fun k : ℕ ↦ (k : ℝ) * (q ^ 2) ^ k) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hq2_nonneg] using
        summable_pow_mul_geometric_of_norm_lt_one (r := q ^ 2) 1
          (by simpa [Real.norm_eq_abs, abs_of_nonneg hq2_nonneg] using hq2_lt)
    exact h1.mul_left 2
  have hgS'_bd : ∀ k y, y ∈ I → ‖gS' k y‖ ≤ (2 : ℝ) * ((k : ℝ) * (q ^ 2) ^ k) := by
    intro k y hy
    have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
    cases k with
    | zero => simp [gS']
    | succ k =>
      simp only [gS', norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      have hpow_le : |y| ^ (2 * (k + 1) - 1) ≤ R ^ (2 * (k + 1)) :=
        (pow_le_pow_left₀ (abs_nonneg y) hyR _).trans (pow_le_pow_right₀ hR_gt.le (Nat.sub_le _ 1))
      calc
        |binomCoeff (k + 1)| * |((2 * (k + 1) : ℕ) : ℝ)| * |y| ^ (2 * (k + 1) - 1) *
            ‖A ^ (2 * (k + 1))‖
            ≤ 1 * ((2 * (k + 1) : ℕ) : ℝ) * R ^ (2 * (k + 1)) * r ^ (2 * (k + 1)) := by
              rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (2 * (k + 1)))]
              gcongr
              · exact abs_binomCoeff_le_one (k + 1)
              · exact l2_opNorm_pow_le A (2 * (k + 1))
        _ = 2 * (((k + 1 : ℕ) : ℝ) * (q ^ 2) ^ (k + 1)) := by
              rw [one_mul, mul_assoc ((2 * (k + 1) : ℕ) : ℝ), ← mul_pow, pow_mul]
              push_cast
              ring
  have hgS_sum : ∀ t ∈ I, Summable (fun k ↦ gS k t) := fun t ht ↦ by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hq2_nonneg hq2_lt) fun k ↦ ?_
    have htR : |t| ≤ R := le_of_lt (abs_lt.mpr ht)
    simp only [gS, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |binomCoeff k| * |t| ^ (2 * k) * ‖A ^ (2 * k)‖ ≤ 1 * R ^ (2 * k) * r ^ (2 * k) := by
        gcongr
        · exact abs_binomCoeff_le_one k
        · exact l2_opNorm_pow_le A (2 * k)
      _ = (q ^ 2) ^ k := by rw [one_mul, ← mul_pow, pow_mul]
  have hgS'_sum : ∀ t ∈ I, Summable (fun k ↦ gS' k t) := fun t ht ↦
    Summable.of_norm_bounded hu_S' fun k ↦ hgS'_bd k t ht
  have hgξ_sum : ∀ t ∈ I, Summable (fun k ↦ gξ k t) := fun t ht ↦ by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hq2_nonneg hq2_lt).mul_left q) fun k ↦ ?_
    have htR : |t| ≤ R := le_of_lt (abs_lt.mpr ht)
    simp only [gξ, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
    calc
      |arsinhCoeff k| * |t| ^ (2 * k + 1) * ‖A ^ (2 * k + 1)‖
          ≤ 1 * R ^ (2 * k + 1) * r ^ (2 * k + 1) := by
            gcongr
            · exact abs_arsinhCoeff_le_one k
            · exact l2_opNorm_pow_le A (2 * k + 1)
      _ = q * (q ^ 2) ^ k := by rw [one_mul, ← mul_pow, pow_succ, pow_mul, mul_comm]
  -- Term-by-term derivatives of `ξ` and `S` on `I`.
  have hξ_deriv : ∀ t ∈ I, HasDerivAt ξ (S t * A) t := by
    intro t ht
    have hterm : ∀ k y, y ∈ I → HasDerivAt (gξ k) (gξ' k y) y := fun k y _ ↦ by
      have hp : HasDerivAt (fun s : ℝ ↦ arsinhCoeff k * s ^ (2 * k + 1))
          (arsinhCoeff k * ((2 * k + 1 : ℕ) : ℝ) * y ^ (2 * k)) y := by
        simpa [mul_assoc] using (hasDerivAt_pow (2 * k + 1) y).const_mul (arsinhCoeff k)
      have hc : arsinhCoeff k * ((2 * k + 1 : ℕ) : ℝ) = binomCoeff k := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using
          arsinhCoeff_mul_odd k
      rw [hc] at hp
      exact hp.smul_const (A ^ (2 * k + 1))
    have hbd : ∀ k y, y ∈ I → ‖gξ' k y‖ ≤ r * (q ^ 2) ^ k := fun k y hy ↦ by
      have hyR : |y| ≤ R := le_of_lt (abs_lt.mpr hy)
      simp only [gξ', norm_smul, Real.norm_eq_abs, abs_mul, abs_pow]
      calc
        |binomCoeff k| * |y| ^ (2 * k) * ‖A ^ (2 * k + 1)‖
            ≤ 1 * R ^ (2 * k) * r ^ (2 * k + 1) := by
              gcongr
              · exact abs_binomCoeff_le_one k
              · exact l2_opNorm_pow_le A (2 * k + 1)
        _ = r * (q ^ 2) ^ k := by
              rw [one_mul, pow_succ, ← mul_assoc, ← mul_pow, pow_mul, mul_comm]
    have hts := hasDerivAt_tsum_of_isPreconnected
      ((summable_geometric_of_lt_one hq2_nonneg hq2_lt).mul_left r) hI_open hI_pre hterm hbd
      h0_mem (hgξ_sum 0 h0_mem) ht
    have heq : ∑' k, gξ' k t = S t * A := by
      let mulR := (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip A
      simpa [mulR, S, gS, gξ', smul_mul_assoc, pow_succ] using (mulR.map_tsum (hgS_sum t ht)).symm
    rwa [heq] at hts
  have hS_deriv : ∀ t ∈ I, HasDerivAt S (S' t) t := fun t ht ↦
    hasDerivAt_tsum_of_isPreconnected hu_S' hI_open hI_pre
      (fun k y _ ↦
        (by simpa [mul_assoc] using (hasDerivAt_pow (2 * k) y).const_mul (binomCoeff k) :
          HasDerivAt (fun s : ℝ ↦ binomCoeff k * s ^ (2 * k))
            (binomCoeff k * ((2 * k : ℕ) : ℝ) * y ^ (2 * k - 1)) y).smul_const (A ^ (2 * k)))
      hgS'_bd h0_mem (hgS_sum 0 h0_mem) ht
  -- ODE `(1 + t² A²) S'(t) + t A² S(t) = 0`.
  have hS_ode : ∀ t ∈ I, (1 + t ^ 2 • A ^ 2) * S' t + (t • A ^ 2) * S t = 0 := by
    intro t ht
    have hshift : S' t = ∑' k : ℕ, gS' (k + 1) t := by
      change ∑' k, gS' k t = _
      rw [(hgS'_sum t ht).tsum_eq_zero_add]
      simp [gS']
    have hsum1 : Summable (fun k : ℕ ↦ gS' (k + 1) t) :=
      (summable_nat_add_iff 1).mpr (hgS'_sum t ht)
    let mulL2 := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (t ^ 2 • A ^ 2)
    let mulL1 := ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) (t • A ^ 2)
    have hmul2 : (t ^ 2 • A ^ 2) * S' t = ∑' k : ℕ, (t ^ 2 • A ^ 2) * gS' k t := by
      simpa [mulL2, S'] using mulL2.map_tsum (hgS'_sum t ht)
    have hmul1 : (t • A ^ 2) * S t = ∑' k : ℕ, (t • A ^ 2) * gS k t := by
      simpa [mulL1, S] using mulL1.map_tsum (hgS_sum t ht)
    have hsum2 : Summable (fun k : ℕ ↦ (t ^ 2 • A ^ 2) * gS' k t) :=
      (hgS'_sum t ht).mapL mulL2
    have hsum3 : Summable (fun k : ℕ ↦ (t • A ^ 2) * gS k t) :=
      (hgS_sum t ht).mapL mulL1
    rw [add_mul, one_mul, hmul2, hmul1, hshift,
      ← hsum1.tsum_add hsum2, ← (hsum1.add hsum2).tsum_add hsum3]
    suffices h0 : ∀ k : ℕ, gS' (k + 1) t + (t ^ 2 • A ^ 2) * gS' k t + (t • A ^ 2) * gS k t = 0 by
      rw [tsum_congr h0, tsum_zero]
    intro k
    have hrec := binomCoeff_succ k
    cases k with
    | zero =>
      simp only [gS', gS, Nat.zero_add, mul_one, Nat.cast_ofNat, Nat.reduceSub, pow_one,
        mul_zero, Nat.cast_zero, zero_smul, add_zero, pow_zero, mul_smul_comm, smul_smul]
      rw [← add_smul]
      convert zero_smul ℝ (A ^ 2) using 2
      have h1 : binomCoeff 1 * 2 = -1 * binomCoeff 0 := by simpa using hrec
      rw [h1]; ring
    | succ k =>
      have hpowA : A ^ 2 * A ^ (2 * (k + 1)) = A ^ (2 * (k + 1 + 1)) := by
        rw [← pow_add]; congr 1; omega
      have hpowt : t ^ 2 * t ^ (2 * (k + 1) - 1) = t ^ (2 * (k + 1 + 1) - 1) := by
        rw [← pow_add]; congr 1; omega
      have hpowt1 : t * t ^ (2 * (k + 1)) = t ^ (2 * (k + 1 + 1) - 1) := by
        rw [← pow_succ']; rfl
      simp only [gS', gS, smul_mul_assoc, mul_smul_comm, smul_smul, hpowA]
      rw [← add_smul, ← add_smul]
      have hrec' : binomCoeff (k + 1 + 1) * ((2 * (k + 1 + 1) : ℕ) : ℝ) =
          -(2 * ((k + 1 : ℕ) : ℝ) + 1) * binomCoeff (k + 1) := by
        simpa [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] using hrec
      convert zero_smul ℝ (A ^ (2 * (k + 1 + 1))) using 2
      calc
        _ = (-(2 * ((k + 1 : ℕ) : ℝ) + 1) * binomCoeff (k + 1)) * t ^ (2 * (k + 1 + 1) - 1) +
              binomCoeff (k + 1) * ((2 * (k + 1) : ℕ) : ℝ) *
                (t ^ 2 * t ^ (2 * (k + 1) - 1)) +
              binomCoeff (k + 1) * (t * t ^ (2 * (k + 1))) := by rw [hrec']; ring
        _ = 0 := by rw [hpowt, hpowt1]; push_cast; ring
  -- Commutativity and initial values.
  have hS_comm_A : ∀ t ∈ I, Commute (S t) A := fun t ht ↦
    commute_tsum_pow (Commute.refl A) (hgS_sum t ht)
  have hS'_comm_A : ∀ t ∈ I, Commute (S' t) A := fun t ht ↦
    commute_tsum_pow (Commute.refl A) (hgS'_sum t ht)
  have hS_comm_S' : ∀ t ∈ I, Commute (S t) (S' t) := fun t ht ↦
    commute_tsum_pow (hS'_comm_A t ht).symm (hgS_sum t ht)
  have hξ_comm_A : ∀ t ∈ I, Commute (ξ t) A := fun t ht ↦
    commute_tsum_pow (Commute.refl A) (hgξ_sum t ht)
  have hξ_comm_S : ∀ t ∈ I, Commute (ξ t) (S t) := fun t ht ↦
    commute_tsum_pow (hS_comm_A t ht).symm (hgξ_sum t ht)
  have hξ0 : ξ 0 = 0 := by simp [ξ, gξ]
  have hS0 : S 0 = 1 := by
    change ∑' k, gS k 0 = 1
    rw [tsum_eq_single 0]
    · simp [gS, binomCoeff_zero]
    · intro k hk; simp [gS, hk]
  have hpoly_deriv : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) + s ^ 2 • A ^ 2)
        ((2 * t) • A ^ 2) t := fun t ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    simpa using (hp.smul_const (A ^ 2)).const_add (1 : Matrix (Fin n) (Fin n) ℝ)
  -- Step 2: `W(t) = (1 + t² A²) * (S(t) * S(t)) = 1`.
  have hW_one : ∀ t ∈ I, (1 + t ^ 2 • A ^ 2) * (S t * S t) = 1 := by
    have hW_d : ∀ t ∈ I, HasDerivAt (fun s ↦ (1 + s ^ 2 • A ^ 2) * (S s * S s)) 0 t := by
      intro t ht
      refine ((hpoly_deriv t).fun_mul ((hS_deriv t ht).fun_mul (hS_deriv t ht))).congr_deriv ?_
      have hc : S' t * S t + S t * S' t = (2 : ℝ) • (S' t * S t) := by
        rw [(hS_comm_S' t ht).eq, two_smul]
      have htwo : ((2 * t) • A ^ 2) * (S t * S t) = (2 : ℝ) • (((t • A ^ 2) * S t) * S t) := by
        simp only [smul_mul_assoc, smul_smul, Matrix.mul_assoc]
      rw [hc, mul_smul_comm, htwo, ← Matrix.mul_assoc (1 + t ^ 2 • A ^ 2), ← smul_add,
        ← add_mul, add_comm, hS_ode t ht, zero_mul, smul_zero]
    intro t ht
    simpa [hS0] using eq_of_hasDerivAt_zero_on hI_pre hW_d h0_mem ht
  -- Steps 3 & 4: `D₁(t) = sinh(ξ(t)) - t • A` and `D₂(t) = cosh(ξ(t)) - (1 + t² A²) S(t)` vanish.
  let f : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ matSinh (ξ t)
  let h : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun t ↦ (1 / 2 : ℝ) • (NormedSpace.exp (ξ t) + NormedSpace.exp (-ξ t))
  let D₁ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ f t - t • A
  let D₂ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t ↦ h t - (1 + t ^ 2 • A ^ 2) * S t
  have hexp_pos_d : ∀ t ∈ I,
      HasDerivAt (fun s ↦ NormedSpace.exp (ξ s)) ((S t * A) * NormedSpace.exp (ξ t)) t :=
    fun t ht ↦ hasDerivAt_exp_of_commute (hξ_deriv t ht)
      ((hξ_comm_S t ht).mul_right (hξ_comm_A t ht))
  have hexp_neg_d : ∀ t ∈ I,
      HasDerivAt (fun s ↦ NormedSpace.exp (-ξ s)) (-((S t * A) * NormedSpace.exp (-ξ t))) t :=
    fun t ht ↦ by
      simpa [neg_mul] using hasDerivAt_exp_of_commute (hξ_deriv t ht).neg
        (((hξ_comm_S t ht).mul_right (hξ_comm_A t ht)).neg_left.neg_right)
  have hD₁_d : ∀ t ∈ I, HasDerivAt D₁ (D₂ t * (S t * A)) t := by
    intro t ht
    have hc1 : Commute (NormedSpace.exp (ξ t)) (S t * A) :=
      ((hξ_comm_S t ht).mul_right (hξ_comm_A t ht)).exp_left
    have hc2 : Commute (NormedSpace.exp (-ξ t)) (S t * A) :=
      (((hξ_comm_S t ht).mul_right (hξ_comm_A t ht)).neg_left).exp_left
    have hf_d : HasDerivAt f (h t * (S t * A)) t :=
      (((hexp_pos_d t ht).sub (hexp_neg_d t ht)).const_smul (1 / 2 : ℝ)).congr_deriv <| by
        simp only [h, sub_neg_eq_add, smul_mul_assoc, add_mul, ← hc1.eq, ← hc2.eq]
    have hlin : HasDerivAt (fun s : ℝ ↦ s • A) A t := by simpa using (hasDerivAt_id t).smul_const A
    refine (hf_d.fun_sub hlin).congr_deriv ?_
    have hSA : ((1 + t ^ 2 • A ^ 2) * S t) * (S t * A) = A := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc (S t), ← Matrix.mul_assoc (1 + t ^ 2 • A ^ 2),
        hW_one t ht, one_mul]
    simp only [D₂, sub_mul, hSA]
  have hD₂_d : ∀ t ∈ I, HasDerivAt D₂ (D₁ t * (S t * A)) t := by
    intro t ht
    have hc1 : Commute (NormedSpace.exp (ξ t)) (S t * A) :=
      ((hξ_comm_S t ht).mul_right (hξ_comm_A t ht)).exp_left
    have hc2 : Commute (NormedSpace.exp (-ξ t)) (S t * A) :=
      (((hξ_comm_S t ht).mul_right (hξ_comm_A t ht)).neg_left).exp_left
    have hh_d : HasDerivAt h (f t * (S t * A)) t :=
      (((hexp_pos_d t ht).add (hexp_neg_d t ht)).const_smul (1 / 2 : ℝ)).congr_deriv <| by
        simp only [f, matSinh_apply, smul_mul_assoc, sub_mul, ← sub_eq_add_neg, ← hc1.eq, ← hc2.eq]
    have hprod : HasDerivAt (fun s ↦ (1 + s ^ 2 • A ^ 2) * S s) ((t • A) * (S t * A)) t := by
      refine ((hpoly_deriv t).fun_mul (hS_deriv t ht)).congr_deriv ?_
      rw [eq_neg_of_add_eq_zero_left (hS_ode t ht)]
      have h2t : ((2 * t) • A ^ 2) * S t + -((t • A ^ 2) * S t) = (t • A ^ 2) * S t := by
        rw [two_mul, add_smul, add_mul, add_neg_cancel_right]
      rw [h2t, smul_mul_assoc, smul_mul_assoc, sq, Matrix.mul_assoc, (hS_comm_A t ht).eq]
    exact (hh_d.fun_sub hprod).congr_deriv (by simp only [D₁, sub_mul])
  have hEpos_d : ∀ t ∈ I, HasDerivAt (fun s ↦ (D₁ s + D₂ s) * NormedSpace.exp (-ξ s)) 0 t := by
    intro t ht
    refine (((hD₁_d t ht).fun_add (hD₂_d t ht)).fun_mul (hexp_neg_d t ht)).congr_deriv ?_
    rw [mul_neg, ← add_mul, add_comm (D₂ t), Matrix.mul_assoc, add_neg_cancel]
  have hEneg_d : ∀ t ∈ I, HasDerivAt (fun s ↦ (D₁ s - D₂ s) * NormedSpace.exp (ξ s)) 0 t := by
    intro t ht
    refine (((hD₁_d t ht).fun_sub (hD₂_d t ht)).fun_mul (hexp_pos_d t ht)).congr_deriv ?_
    rw [← sub_mul, ← neg_sub (D₁ t)]
    simp only [neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hD₁0 : D₁ 0 = 0 := by simp [D₁, f, matSinh_apply, hξ0]
  have hD₂0 : D₂ 0 = 0 := by
    simp only [D₂, h, hξ0, neg_zero, NormedSpace.exp_zero, zero_pow (by decide : 2 ≠ 0),
      zero_smul, add_zero, hS0, mul_one]
    rw [← two_smul ℝ (1 : Matrix (Fin n) (Fin n) ℝ), smul_smul]
    norm_num
  have hEpos1 : (D₁ 1 + D₂ 1) * NormedSpace.exp (-ξ 1) = 0 := by
    simpa [hD₁0, hD₂0] using eq_of_hasDerivAt_zero_on hI_pre hEpos_d h0_mem h1_mem
  have hEneg1 : (D₁ 1 - D₂ 1) * NormedSpace.exp (ξ 1) = 0 := by
    simpa [hD₁0, hD₂0] using eq_of_hasDerivAt_zero_on hI_pre hEneg_d h0_mem h1_mem
  have hsum_zero : D₁ 1 + D₂ 1 = 0 := by
    simpa [Matrix.mul_assoc, Matrix.exp_neg_mul_exp] using
      congrArg (fun M ↦ M * NormedSpace.exp (ξ 1)) hEpos1
  have hsub_zero : D₁ 1 - D₂ 1 = 0 := by
    simpa [Matrix.mul_assoc, Matrix.exp_mul_exp_neg] using
      congrArg (fun M ↦ M * NormedSpace.exp (-ξ 1)) hEneg1
  have hD₁1 : D₁ 1 = 0 := by
    have h2 : (2 : ℝ) • D₁ 1 = 0 := by
      calc
        (2 : ℝ) • D₁ 1 = (D₁ 1 + D₂ 1) + (D₁ 1 - D₂ 1) := by rw [two_smul]; abel
        _ = 0 := by rw [hsum_zero, hsub_zero, add_zero]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  have hξ1 : ξ 1 = matArsinh A := by simp [ξ, gξ, matArsinh_apply]
  have hfin : matSinh (ξ 1) = A := by simpa [D₁, f, sub_eq_zero] using hD₁1
  rwa [hξ1] at hfin

private lemma differentiableAt_matArsinh {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : matOpNorm A < 1) : DifferentiableAt ℝ (matArsinh (n := n)) A := by
  let c : ℕ → ℝ := fun m ↦ if m % 2 = 1 then arsinhCoeff (m / 2) else 0
  let p := FormalMultilinearSeries.ofScalars (Matrix (Fin n) (Fin n) ℝ) c
  have hrad : (1 : ENNReal) ≤ p.radius := by
    refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦
      FormalMultilinearSeries.le_radius_of_summable_norm _ ?_
    have hr_lt : (r : ℝ) < 1 := by exact_mod_cast hr
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_)
      (summable_geometric_of_lt_one r.coe_nonneg hr_lt)
    cases m with
    | zero => simp [p, c]
    | succ m =>
      have hnorm : ‖p (m + 1)‖ ≤ 1 := by
        refine (FormalMultilinearSeries.ofScalars_norm_le _ c (m + 1) (Nat.succ_pos m)).trans ?_
        dsimp only [c]
        split_ifs
        · simpa [Real.norm_eq_abs] using abs_arsinhCoeff_le_one ((m + 1) / 2)
        · simp
      exact (mul_le_mul_of_nonneg_right hnorm (pow_nonneg r.coe_nonneg _)).trans_eq (one_mul _)
  have heq : p.sum = matArsinh := by
    funext X
    change FormalMultilinearSeries.ofScalarsSum c X = matArsinh X
    rw [FormalMultilinearSeries.ofScalars_sum_eq, matArsinh_apply]
    refine tsum_eq_tsum_of_ne_zero_bij (fun k ↦ 2 * k.1 + 1)
      (fun k₁ k₂ h ↦ Subtype.ext (by dsimp at h; omega)) (fun m hm ↦ ?_) (fun k ↦ ?_)
    · have hmod : m % 2 = 1 := by
        by_contra hne
        simp only [Function.mem_support, c, hne, ↓reduceIte, zero_smul, ne_eq, not_true_eq_false]
          at hm
      have hm_eq : 2 * (m / 2) + 1 = m := by omega
      refine ⟨⟨m / 2, ?_⟩, hm_eq⟩
      simp only [Function.mem_support] at hm ⊢
      simpa [c, hmod, hm_eq] using hm
    · simp [c, show (2 * k.1 + 1) % 2 = 1 by omega, show (2 * k.1 + 1) / 2 = k.1 by omega]
  have hball : HasFPowerSeriesOnBall matArsinh p 0 p.radius := by
    rw [← heq]
    exact p.hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hrad)
  have hA_mem : A ∈ Metric.eball (0 : Matrix (Fin n) (Fin n) ℝ) p.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    have hAnorm : ‖A‖ < 1 := by rwa [← matOpNorm_eq_norm]
    have hlt : ‖A‖ₑ < (1 : ENNReal) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hAnorm
    exact lt_of_lt_of_le hlt hrad
  exact (hball.analyticAt_of_mem hA_mem).differentiableAt

private lemma matArsinh_conj_SO {n : ℕ} {Q A : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) (hA : matOpNorm A < 1) :
    matArsinh (Qᵀ * A * Q) = Qᵀ * matArsinh A * Q := by
  have hQQ : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ.1
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1
  have hQpow : ∀ m : ℕ, (Qᵀ * A * Q) ^ m = Qᵀ * A ^ m * Q := fun m ↦ by
    induction m with
    | zero => simp [hQtQ]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        Qᵀ * A ^ m * Q * (Qᵀ * A * Q)
            = Qᵀ * A ^ m * (Q * Qᵀ) * A * Q := by simp [Matrix.mul_assoc]
        _ = Qᵀ * (A ^ m * A) * Q := by rw [hQQ]; simp [Matrix.mul_assoc]
  let conjCLM := ((ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip Q).comp
    (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ) Qᵀ)
  rw [matArsinh_apply, matArsinh_apply]
  calc
    ∑' k, arsinhCoeff k • (Qᵀ * A * Q) ^ (2 * k + 1)
        = ∑' k, conjCLM (arsinhCoeff k • A ^ (2 * k + 1)) :=
          tsum_congr fun k ↦ by simp [conjCLM, hQpow]
    _ = Qᵀ * (∑' k, arsinhCoeff k • A ^ (2 * k + 1)) * Q := by
          simpa [conjCLM] using (conjCLM.map_tsum (summable_matArsinh hA)).symm

end L2OpSeriesProofs

private lemma exp_conj_SO {n : ℕ} {Q B : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    NormedSpace.exp (Qᵀ * B * Q) = Qᵀ * NormedSpace.exp B * Q := by
  let u : (Matrix (Fin n) (Fin n) ℝ)ˣ :=
    ⟨Qᵀ, Q, (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1,
      (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hQ.1⟩
  simpa [u] using Matrix.exp_units_conj u B

/-- **Proposition (`Pequ`, L1047–1057)**: For `Q ∈ SO(n)` and `M ∈ so(n)` with `‖M‖_op < 2`,
the matrix `P = Q * exp (arsinh (M / 2))` lies in `SO(n)`, satisfies `M = Qᵀ P - Pᵀ Q`, and
`(Q, P) ∈ S`. -/
theorem exists_sym_lift_of_opNorm_lt_two {n : ℕ} {Q M : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hM : IsSkewMatrix M) (hnorm : matOpNorm M < 2) :
    let P := Q * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M))
    P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      M = Qᵀ * P - Pᵀ * Q ∧ (Q, P) ∈ setS n := by
  intro P
  let A : Matrix (Fin n) (Fin n) ℝ := (1 / 2 : ℝ) • M
  have hA_skew : IsSkewMatrix A := by
    rw [isSkewMatrix_iff] at hM ⊢; simp [A, hM]
  have hA_norm : matOpNorm A < 1 := by
    rw [matOpNorm_smul]; norm_num; linarith
  let ξ : Matrix (Fin n) (Fin n) ℝ := matArsinh A
  have hξ_skew : IsSkewMatrix ξ := isSkewMatrix_matArsinh hA_skew hA_norm
  have hP_SO : P ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    mul_mem hQ (exp_mem_SO_of_skew hξ_skew)
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ.1
  have hET : (NormedSpace.exp ξ)ᵀ = NormedSpace.exp (-ξ) := by
    rw [← Matrix.exp_transpose, (isSkewMatrix_iff ξ).mp hξ_skew]
  have hM_eq : M = Qᵀ * P - Pᵀ * Q := by
    have h1 : Qᵀ * P = NormedSpace.exp ξ := by
      change Qᵀ * (Q * NormedSpace.exp ξ) = NormedSpace.exp ξ
      rw [← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    have h2 : Pᵀ * Q = NormedSpace.exp (-ξ) := by
      change (Q * NormedSpace.exp ξ)ᵀ * Q = NormedSpace.exp (-ξ)
      rw [Matrix.transpose_mul, Matrix.mul_assoc, hQtQ, Matrix.mul_one, hET]
    have h2sinh : (2 : ℝ) • matSinh ξ = NormedSpace.exp ξ - NormedSpace.exp (-ξ) := by
      rw [matSinh_apply, smul_smul]; norm_num
    rw [h1, h2, ← h2sinh, matSinh_matArsinh hA_norm]
    dsimp only [A]
    rw [smul_smul]; norm_num
  exact ⟨hP_SO, hM_eq, (mem_setS_iff).mpr ⟨hQ, hP_SO, by rwa [← hM_eq]⟩⟩

section SmoothMatrixInvariance

open scoped Matrix.Norms.Frobenius

private def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := fun c A ↦ Matrix.transpose_smul c A }

private lemma hasDerivAt_transpose {n : ℕ} {X : ℝ → Matrix (Fin n) (Fin n) ℝ}
    {X' : Matrix (Fin n) (Fin n) ℝ} {t : ℝ} (hX : HasDerivAt X X' t) :
    HasDerivAt (fun s ↦ (X s)ᵀ) X'ᵀ t :=
  (transposeCLM n).hasFDerivAt.comp_hasDerivAt t hX

private lemma mem_SO_of_hasDerivAt_mul_skew {n : ℕ} {s : Set ℝ} (hs : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {X U : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hU : ∀ t ∈ s, IsSkewMatrix (U t))
    (hX : ∀ t ∈ s, HasDerivAt X (X t * U t) t)
    (hX₀ : X t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∀ t ∈ s, X t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hXXT_deriv : ∀ t ∈ s, HasDerivAt (fun τ ↦ X τ * (X τ)ᵀ) 0 t := fun t ht ↦ by
    refine ((hX t ht).fun_mul (hasDerivAt_transpose (hX t ht))).congr_deriv ?_
    have hUt : (U t)ᵀ = -U t := (isSkewMatrix_iff _).mp (hU t ht)
    rw [Matrix.transpose_mul, hUt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      add_neg_cancel]
  have horth : ∀ t ∈ s, X t ∈ Matrix.orthogonalGroup (Fin n) ℝ := fun t ht ↦ by
    rw [Matrix.mem_orthogonalGroup_iff, eq_of_hasDerivAt_zero_on hs hXXT_deriv ht₀ ht]
    exact (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hX₀.1
  have hdet_sq : ∀ t ∈ s, (X t).det ^ 2 = 1 := fun t ht ↦ by
    have hm := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (horth t ht))
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hm
    linarith [sq (X t).det]
  have hcont_det : ContinuousOn (fun t ↦ (X t).det) s :=
    continuous_id.matrix_det.comp_continuousOn fun t ht ↦
      (hX t ht).continuousAt.continuousWithinAt
  have hdet_pos : ∀ t ∈ s, 0 < (X t).det := by
    have hsub : (fun t ↦ (X t).det) '' s ⊆ Set.Ioi (0 : ℝ) ∪ Set.Iio (0 : ℝ) := by
      rintro y ⟨t, ht, rfl⟩
      have hsq := hdet_sq t ht
      have hne : (X t).det ≠ 0 := fun h0 ↦ by rw [h0] at hsq; norm_num at hsq
      exact (lt_or_gt_of_ne hne).symm
    have hd0 : (X t₀).det = 1 := hX₀.2
    have hne : (((fun t ↦ (X t).det) '' s) ∩ Set.Ioi (0 : ℝ)).Nonempty :=
      ⟨(X t₀).det, ⟨t₀, ht₀, rfl⟩, by simp [hd0]⟩
    have hleft := (hs.image _ hcont_det).subset_left_of_subset_union isOpen_Ioi isOpen_Iio
      (Set.disjoint_left.mpr fun x h1 h2 ↦ lt_asymm h1 h2) hsub hne
    exact fun t ht ↦ hleft ⟨t, ht, rfl⟩
  intro t ht
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨horth t ht, by nlinarith [hdet_sq t ht, hdet_pos t ht]⟩

/-- **Converse local equivalence on `S_M`**: Every solution `(Q, M, Ω)` of the classical rigid body
equations on a preconnected set `s` starting at `t₀ ∈ s` with `(Q(t₀), M(t₀)) ∈ S_M` lifts via
`P(t) = Q(t) exp (arsinh (M(t) / 2))` to a solution `(Q, P)` of the symmetric rigid body equations
in `S` satisfying `M(t) = Q(t)ᵀ P(t) - P(t)ᵀ Q(t)`. -/
theorem sym_rigid_body_of_classical_rigid_body_on_SM {n : ℕ} {lam : Fin n → ℝ}
    (hlam : IsValidInertiaDiag lam) {s : Set ℝ} (hs : IsPreconnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {Q M Ω : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsClassicalRigidBodySol lam s Q M Ω)
    (hQ₀ : Q t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hM₀ : matOpNorm (M t₀) < 2) :
    let P := fun t ↦ Q t * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M t))
    (∀ t ∈ s, P t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      (Q t, P t) ∈ setS n ∧ M t = (Q t)ᵀ * P t - (P t)ᵀ * Q t) ∧
    IsSymRigidBodySol lam s Q P := by
  intro P
  have hsol' := (isClassicalRigidBodySol_iff lam s Q M Ω).mp hsol
  have hQ_SO : ∀ t ∈ s, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ :=
    mem_SO_of_hasDerivAt_mul_skew hs ht₀ (fun t ht ↦ (hsol' t ht).1)
      (fun t ht ↦ (hsol' t ht).2.2.1) hQ₀
  have hQMQT_deriv : ∀ t ∈ s, HasDerivAt (fun τ ↦ Q τ * M τ * (Q τ)ᵀ) 0 t := fun t ht ↦ by
    obtain ⟨hΩ, _, hQd, hMd⟩ := hsol' t ht
    refine ((hQd.fun_mul hMd).fun_mul (hasDerivAt_transpose hQd)).congr_deriv ?_
    rw [Matrix.transpose_mul, (isSkewMatrix_iff _).mp hΩ, Matrix.neg_mul, Matrix.mul_neg]
    noncomm_ring
  have hM_norm : ∀ t ∈ s, matOpNorm (M t) < 2 := fun t ht ↦ by
    rw [← matOpNorm_conj_SO (hQ_SO t ht), eq_of_hasDerivAt_zero_on hs hQMQT_deriv ht₀ ht,
      matOpNorm_conj_SO hQ₀]
    exact hM₀
  have hlift : ∀ t ∈ s, P t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      (Q t, P t) ∈ setS n ∧ M t = (Q t)ᵀ * P t - (P t)ᵀ * Q t := fun t ht ↦ by
    obtain ⟨hΩ, hMeq, _, _⟩ := hsol' t ht
    obtain ⟨hP, hMeq', hS⟩ := exists_sym_lift_of_opNorm_lt_two (hQ_SO t ht)
      (hMeq ▸ isSkewMatrix_inertiaOp lam hΩ) (hM_norm t ht)
    exact ⟨hP, hS, hMeq'⟩
  refine ⟨hlift, (isSymRigidBodySol_iff lam s Q P).mpr fun t ht ↦ ?_⟩
  obtain ⟨hΩ, hMeq, hQd, hMd⟩ := hsol' t ht
  obtain ⟨_, _, hM_QP⟩ := hlift t ht
  have hU_eq : inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t) = Ω t := by
    rw [← hM_QP, hMeq]
    exact inertiaOpInv_inertiaOp hlam hΩ
  rw [hU_eq]
  refine ⟨hQd, ?_⟩
  open scoped Matrix.Norms.L2Operator in
  have hA_norm : matOpNorm ((1 / 2 : ℝ) • M t) < 1 := by
    rw [matOpNorm_smul]; norm_num; linarith [hM_norm t ht]
  let F : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun qm ↦ qm.1 * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • qm.2))
  have hF_diff : DifferentiableAt ℝ F (Q t, M t) := by
    have h2 : DifferentiableAt ℝ (fun qm : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
        (1 / 2 : ℝ) • qm.2) (Q t, M t) := differentiableAt_snd.const_smul (1 / 2 : ℝ)
    have h3 : DifferentiableAt ℝ
        (matArsinh ∘ fun qm : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
          (1 / 2 : ℝ) • qm.2) (Q t, M t) :=
      (differentiableAt_matArsinh hA_norm).comp (Q t, M t) h2
    have h4 : DifferentiableAt ℝ
        (NormedSpace.exp ∘ matArsinh ∘
          fun qm : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
            (1 / 2 : ℝ) • qm.2) (Q t, M t) :=
      (TauCeti.hasFDerivAt_exp (𝕂 := ℝ) _).differentiableAt.comp (Q t, M t) h3
    exact differentiableAt_fst.mul h4
  have hP_d : HasDerivAt P (fderiv ℝ F (Q t, M t) (Q t * Ω t, M t * Ω t - Ω t * M t)) t := by
    simpa [P, F, Function.comp_def] using
      hF_diff.hasFDerivAt.comp_hasDerivAt t (hQd.prodMk hMd)
  let E : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ NormedSpace.exp ((τ - t) • Ω t)
  let Qtilde : ℝ → Matrix (Fin n) (Fin n) ℝ := fun τ ↦ Q t * E τ
  let Mtilde : ℝ → Matrix (Fin n) (Fin n) ℝ :=
    fun τ ↦ NormedSpace.exp (-((τ - t) • Ω t)) * M t * E τ
  have hE_d : HasDerivAt E (Ω t) t := by
    simpa [E, Function.comp_def] using
      (hasDerivAt_exp_smul_const (Ω t) (0 : ℝ)).scomp_of_eq t
        ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have hEn_d : HasDerivAt (fun τ ↦ NormedSpace.exp (-((τ - t) • Ω t))) (-Ω t) t := by
    simpa [Function.comp_def, smul_neg] using
      (hasDerivAt_exp_smul_const (-Ω t) (0 : ℝ)).scomp_of_eq t
        ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  have hQt_d : HasDerivAt Qtilde (Q t * Ω t) t :=
    ((hasDerivAt_const t (Q t)).fun_mul hE_d).congr_deriv (by simp)
  have hMt_d : HasDerivAt Mtilde (M t * Ω t - Ω t * M t) t :=
    ((hEn_d.mul_const (M t)).fun_mul hE_d).congr_deriv (by simp [E, sub_eq_add_neg, add_comm])
  have haux_d1 : HasDerivAt (fun τ ↦ F (Qtilde τ, Mtilde τ))
      (fderiv ℝ F (Q t, M t) (Q t * Ω t, M t * Ω t - Ω t * M t)) t := by
    simpa [Function.comp_def] using
      hF_diff.hasFDerivAt.comp_hasDerivAt_of_eq t (hQt_d.prodMk hMt_d)
        (by simp [Qtilde, Mtilde, E])
  have haux_eq : (fun τ ↦ F (Qtilde τ, Mtilde τ)) = fun τ ↦ P t * E τ := by
    funext τ
    have hτ_skew : IsSkewMatrix ((τ - t) • Ω t) := by
      rw [isSkewMatrix_iff] at hΩ ⊢; simp [hΩ]
    have hE_SO : E τ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := exp_mem_SO_of_skew hτ_skew
    have hET : (E τ)ᵀ = NormedSpace.exp (-((τ - t) • Ω t)) := by
      rw [← Matrix.exp_transpose, (isSkewMatrix_iff _).mp hτ_skew]
    have hMtilde_eq : (1 / 2 : ℝ) • Mtilde τ = (E τ)ᵀ * ((1 / 2 : ℝ) • M t) * E τ := by
      simp [Mtilde, hET]
    have hEE : E τ * (E τ)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hE_SO.1
    simp only [F, Qtilde, hMtilde_eq, matArsinh_conj_SO hE_SO hA_norm, exp_conj_SO hE_SO, P]
    calc
      Q t * E τ * ((E τ)ᵀ * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M t)) * E τ)
          = Q t * (E τ * (E τ)ᵀ) * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M t)) * E τ := by
            simp [Matrix.mul_assoc]
      _ = Q t * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M t)) * E τ := by
            rw [hEE, Matrix.mul_one]
  have haux_d2 : HasDerivAt (fun τ ↦ F (Qtilde τ, Mtilde τ)) (P t * Ω t) t := by
    rw [haux_eq]
    exact ((hasDerivAt_const t (P t)).fun_mul hE_d).congr_deriv (by simp)
  rwa [haux_d1.unique haux_d2] at hP_d

end SmoothMatrixInvariance

end MatrixSinhArsinh

/-! ### 3. Invariance of `SO(n) × SO(n)`, `C`, and `S` (L1062–1079) -/

section InvarianceCS

open scoped Matrix.Norms.Frobenius

private lemma isSkewMatrix_sub_transpose_mul {n : ℕ} (Q P : Matrix (Fin n) (Fin n) ℝ) :
    IsSkewMatrix (Qᵀ * P - Pᵀ * Q) := by
  simp only [isSkewMatrix_iff, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.transpose_transpose, neg_sub]

/-- Along any solution `(Q, P)` of the symmetric rigid body equations on a preconnected set `s`
starting in `SO(n) × SO(n)`, both `Q(t)` and `P(t)` remain in `SO(n)`. -/
theorem mem_SO_of_isSymRigidBodySol {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymRigidBodySol lam s Q P)
    (hQ₀ : Q t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hP₀ : P t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∀ t ∈ s, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
      P t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hsol' := (isSymRigidBodySol_iff lam s Q P).mp hsol
  let U := fun t ↦ inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
  have hU_skew : ∀ t ∈ s, IsSkewMatrix (U t) := fun t _ ↦
    isSkewMatrix_inertiaOpInv lam (isSkewMatrix_sub_transpose_mul (Q t) (P t))
  exact fun t ht ↦
    ⟨mem_SO_of_hasDerivAt_mul_skew hs ht₀ hU_skew (fun τ hτ ↦ (hsol' τ hτ).1) hQ₀ t ht,
     mem_SO_of_hasDerivAt_mul_skew hs ht₀ hU_skew (fun τ hτ ↦ (hsol' τ hτ).2) hP₀ t ht⟩

/-- Along any solution `(Q, P)` of the symmetric rigid body equations on a preconnected set `s`
starting in `SO(n) × SO(n)`, the operator norm `‖Q(t)ᵀ P(t) - P(t)ᵀ Q(t)‖_op` is conserved. -/
theorem matOpNorm_momentum_const_of_isSymRigidBodySol {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymRigidBodySol lam s Q P)
    (hQ₀ : Q t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hP₀ : P t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∀ t ∈ s, matOpNorm ((Q t)ᵀ * P t - (P t)ᵀ * Q t) =
      matOpNorm ((Q t₀)ᵀ * P t₀ - (P t₀)ᵀ * Q t₀) := by
  have hsol' := (isSymRigidBodySol_iff lam s Q P).mp hsol
  have hSO := mem_SO_of_isSymRigidBodySol hs ht₀ hsol hQ₀ hP₀
  have hQPT_deriv : ∀ t ∈ s, HasDerivAt (fun τ ↦ Q τ * (P τ)ᵀ) 0 t := fun t ht ↦ by
    obtain ⟨hQd, hPd⟩ := hsol' t ht
    have hUt : (inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t))ᵀ =
        -inertiaOpInv lam ((Q t)ᵀ * P t - (P t)ᵀ * Q t) :=
      (isSkewMatrix_iff _).mp
        (isSkewMatrix_inertiaOpInv lam (isSkewMatrix_sub_transpose_mul (Q t) (P t)))
    refine (hQd.fun_mul (hasDerivAt_transpose hPd)).congr_deriv ?_
    rw [Matrix.transpose_mul, hUt, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc,
      add_neg_cancel]
  have hQPT_const : ∀ t ∈ s, Q t * (P t)ᵀ = Q t₀ * (P t₀)ᵀ :=
    fun t ht ↦ eq_of_hasDerivAt_zero_on hs hQPT_deriv ht₀ ht
  have hconj_eq : ∀ τ ∈ s,
      Q τ * ((Q τ)ᵀ * P τ - (P τ)ᵀ * Q τ) * (Q τ)ᵀ = (Q τ * (P τ)ᵀ)ᵀ - Q τ * (P τ)ᵀ := fun τ hτ ↦ by
    have hQQT : Q τ * (Q τ)ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp (hSO τ hτ).1.1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      Q τ * ((Q τ)ᵀ * P τ) * (Q τ)ᵀ - Q τ * ((P τ)ᵀ * Q τ) * (Q τ)ᵀ
          = (Q τ * (Q τ)ᵀ) * P τ * (Q τ)ᵀ - Q τ * (P τ)ᵀ * (Q τ * (Q τ)ᵀ) := by
            simp [Matrix.mul_assoc]
      _ = P τ * (Q τ)ᵀ - Q τ * (P τ)ᵀ := by rw [hQQT, Matrix.one_mul, Matrix.mul_one]
  intro t ht
  calc
    matOpNorm ((Q t)ᵀ * P t - (P t)ᵀ * Q t)
        = matOpNorm (Q t * ((Q t)ᵀ * P t - (P t)ᵀ * Q t) * (Q t)ᵀ) :=
          (matOpNorm_conj_SO (hSO t ht).1 _).symm
    _ = matOpNorm ((Q t * (P t)ᵀ)ᵀ - Q t * (P t)ᵀ) := by rw [hconj_eq t ht]
    _ = matOpNorm ((Q t₀ * (P t₀)ᵀ)ᵀ - Q t₀ * (P t₀)ᵀ) := by rw [hQPT_const t ht]
    _ = matOpNorm (Q t₀ * ((Q t₀)ᵀ * P t₀ - (P t₀)ᵀ * Q t₀) * (Q t₀)ᵀ) := by rw [hconj_eq t₀ ht₀]
    _ = matOpNorm ((Q t₀)ᵀ * P t₀ - (P t₀)ᵀ * Q t₀) := matOpNorm_conj_SO hQ₀ _

/-- **Proposition (L1062–1079, part 1)**: The critical set `C` is invariant under the symmetric
rigid body equations. -/
theorem setC_invariant_of_isSymRigidBodySol {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymRigidBodySol lam s Q P)
    (hC₀ : (Q t₀, P t₀) ∈ setC n) :
    ∀ t ∈ s, (Q t, P t) ∈ setC n := by
  obtain ⟨hQ₀, hP₀, hnorm₀⟩ := (mem_setC_iff).mp hC₀
  have hSO := mem_SO_of_isSymRigidBodySol hs ht₀ hsol hQ₀ hP₀
  have hnorm := matOpNorm_momentum_const_of_isSymRigidBodySol hs ht₀ hsol hQ₀ hP₀
  exact fun t ht ↦ (mem_setC_iff).mpr ⟨(hSO t ht).1, (hSO t ht).2, (hnorm t ht).trans hnorm₀⟩

/-- **Proposition (L1062–1079, part 2)**: The subcritical set `S` is invariant under the symmetric
rigid body equations. -/
theorem setS_invariant_of_isSymRigidBodySol {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hsol : IsSymRigidBodySol lam s Q P)
    (hS₀ : (Q t₀, P t₀) ∈ setS n) :
    ∀ t ∈ s, (Q t, P t) ∈ setS n := by
  obtain ⟨hQ₀, hP₀, hnorm₀⟩ := (mem_setS_iff).mp hS₀
  have hSO := mem_SO_of_isSymRigidBodySol hs ht₀ hsol hQ₀ hP₀
  have hnorm := matOpNorm_momentum_const_of_isSymRigidBodySol hs ht₀ hsol hQ₀ hP₀
  exact fun t ht ↦ (mem_setS_iff).mpr ⟨(hSO t ht).1, (hSO t ht).2, (hnorm t ht).trans_lt hnorm₀⟩

end InvarianceCS

/-! ### 4. Hamiltonian Form on `gl(n) × gl(n)` (Proposition `gln_symp` / `ourHam`, L1089–1117) -/

section HamiltonianForm

private lemma eq_zero_of_trace_transpose_mul_self_eq_zero {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (h : (Aᵀ * A).trace = 0) : A = 0 := by
  open scoped Matrix.Norms.Frobenius in
  have hinner : ⟪A, A⟫_ℝ = 0 := by
    have h1 := Matrix.frobenius_inner_eq_trace_conjTranspose_mul A A
    simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    rw [h1, h]
  exact inner_self_eq_zero.mp hinner

private def glnBilinForm (n : ℕ) :
    LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) :=
  LinearMap.mk₂ ℝ
    (fun v w : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦
      (1 / 2 : ℝ) * (w.2ᵀ * v.1 - v.2ᵀ * w.1).trace)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.trace_sub, Matrix.trace_add]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.transpose_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul,
        Matrix.trace_sub, Matrix.trace_add]
      ring)
    (fun _ _ _ ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, Matrix.transpose_smul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
      ring)

/-- The canonical symplectic form on `gl(n) × gl(n)`:
`Ω_{gl(n)}((ξ₁, η₁), (ξ₂, η₂)) = (1 / 2) trace(η₂ᵀ ξ₁ - η₁ᵀ ξ₂)`. -/
def glnSymplecticForm (n : ℕ) :
    TauCeti.SymplecticForm (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) where
  toBilinForm := glnBilinForm n
  isAlt v := by simp [glnBilinForm]
  nondegenerate := by
    have halt : (glnBilinForm n).IsAlt := fun v ↦ by simp [glnBilinForm]
    refine (LinearMap.IsRefl.nondegenerate_iff_separatingLeft halt.isRefl).mpr fun v hv ↦ ?_
    have hv1 : v.1 = 0 := by
      have h := hv (0, v.1)
      simp only [glnBilinForm, LinearMap.mk₂_apply, Matrix.mul_zero, sub_zero, mul_eq_zero] at h
      exact eq_zero_of_trace_transpose_mul_self_eq_zero (h.resolve_left (by norm_num))
    have hv2 : v.2 = 0 := by
      have h := hv (v.2, 0)
      simp only [glnBilinForm, LinearMap.mk₂_apply, Matrix.transpose_zero, Matrix.zero_mul,
        zero_sub, Matrix.trace_neg, mul_neg, neg_eq_zero, mul_eq_zero] at h
      exact eq_zero_of_trace_transpose_mul_self_eq_zero (h.resolve_left (by norm_num))
    exact Prod.ext hv1 hv2

/-- Evaluation formula for `glnSymplecticForm`. -/
@[simp]
lemma glnSymplecticForm_apply {n : ℕ} (ξ₁ η₁ ξ₂ η₂ : Matrix (Fin n) (Fin n) ℝ) :
    glnSymplecticForm n (ξ₁, η₁) (ξ₂, η₂) = (1 / 2 : ℝ) * (η₂ᵀ * ξ₁ - η₁ᵀ * ξ₂).trace := by
  rfl

/-- Symmetric rigid body Hamiltonian on `gl(n) × gl(n)`:
`H(ξ, η) = -(1 / 8) trace(J⁻¹(ξᵀ η - ηᵀ ξ) (ξᵀ η - ηᵀ ξ))`. -/
def symRigidBodyHam {n : ℕ} (lam : Fin n → ℝ)
    (qp : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(1 / 8 : ℝ) *
    (inertiaOpInv lam (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1) * (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1)).trace

/-- Definitional expansion of `symRigidBodyHam`. -/
lemma symRigidBodyHam_def {n : ℕ} (lam : Fin n → ℝ) :
    symRigidBodyHam lam = fun qp ↦
      -(1 / 8 : ℝ) *
        (inertiaOpInv lam (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1) *
          (qp.1ᵀ * qp.2 - qp.2ᵀ * qp.1)).trace := by
  rfl

/-- Pointwise evaluation of `symRigidBodyHam`. -/
@[simp]
lemma symRigidBodyHam_apply {n : ℕ} (lam : Fin n → ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) :
    symRigidBodyHam lam (Q, P) =
      -(1 / 8 : ℝ) *
        (inertiaOpInv lam (Qᵀ * P - Pᵀ * Q) * (Qᵀ * P - Pᵀ * Q)).trace := by
  rfl

/-- The `gl(n) × gl(n)` Hamiltonian coincides with the classical rigid body Hamiltonian
`(1 / 4) ⟪J⁻¹ M, M⟫` for `M = Qᵀ P - Pᵀ Q` (L1115). -/
theorem symRigidBodyHam_eq_classical {n : ℕ} (lam : Fin n → ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) :
    symRigidBodyHam lam (Q, P) =
      (1 / 4 : ℝ) * soInner (inertiaOpInv lam (Qᵀ * P - Pᵀ * Q)) (Qᵀ * P - Pᵀ * Q) := by
  simp only [symRigidBodyHam_apply, soInner_apply]
  ring

section HamiltonianDeriv

open scoped Matrix.Norms.Frobenius

private def inertiaOpInvCLM {n : ℕ} (lam : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := inertiaOpInv lam
      map_add' := fun A B ↦ by
        ext i j; simp only [inertiaOpInv_apply, Matrix.add_apply]; split_ifs <;> simp [add_div]
      map_smul' := fun c A ↦ by
        ext i j; simp only [inertiaOpInv_apply, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> simp [mul_div_assoc] }

private lemma trace_inertiaOpInv_mul_symm {n : ℕ} (lam : Fin n → ℝ)
    (A B : Matrix (Fin n) (Fin n) ℝ) :
    (inertiaOpInv lam A * B).trace = (A * inertiaOpInv lam B).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, inertiaOpInv_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := fun h ↦ hij h.symm
    simp only [hij, hji, ↓reduceIte, add_comm (lam j) (lam i)]
    ring

private lemma trace_skew_mul_transpose_mul {n : ℕ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : Uᵀ = -U) (A B : Matrix (Fin n) (Fin n) ℝ) :
    (U * (Aᵀ * B)).trace = ((B * U)ᵀ * A).trace ∧
      (U * (Bᵀ * A)).trace = -((B * U)ᵀ * A).trace := by
  have h1 : (U * (Aᵀ * B)).trace = ((B * U)ᵀ * A).trace :=
    calc
      (U * (Aᵀ * B)).trace = (U * (Aᵀ * B))ᵀ.trace := (Matrix.trace_transpose _).symm
      _ = (Bᵀ * A * Uᵀ).trace := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = (Uᵀ * (Bᵀ * A)).trace := Matrix.trace_mul_comm _ _
      _ = ((B * U)ᵀ * A).trace := by rw [Matrix.transpose_mul, Matrix.mul_assoc]
  have h2 : (U * (Bᵀ * A)).trace = -((B * U)ᵀ * A).trace := by
    have hU' : U = -Uᵀ := by rw [hU, neg_neg]
    calc
      (U * (Bᵀ * A)).trace = (-Uᵀ * (Bᵀ * A)).trace := by rw [← hU']
      _ = -((B * U)ᵀ * A).trace := by
            rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.transpose_mul, Matrix.mul_assoc]
  exact ⟨h1, h2⟩

/-- **Proposition (`gln_symp` / `ourHam`, L1089–1112, vector field)**: With respect to
`glnSymplecticForm n`, the Hamiltonian vector field of `symRigidBodyHam lam` at `(Q, P)` is
`(Q * U, P * U)` where `U = J⁻¹(Qᵀ P - Pᵀ Q)`. -/
theorem hamiltonianVectorField_symRigidBodyHam {n : ℕ} (lam : Fin n → ℝ)
    (Q P : Matrix (Fin n) (Fin n) ℝ) :
    (glnSymplecticForm n).hamiltonianVectorField (symRigidBodyHam lam) (Q, P) =
      (Q * inertiaOpInv lam (Qᵀ * P - Pᵀ * Q), P * inertiaOpInv lam (Qᵀ * P - Pᵀ * Q)) := by
  symm
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  let M : Matrix (Fin n) (Fin n) ℝ := Qᵀ * P - Pᵀ * Q
  let U : Matrix (Fin n) (Fin n) ℝ := inertiaOpInv lam M
  have hU_skew : Uᵀ = -U :=
    (isSkewMatrix_iff U).mp (isSkewMatrix_inertiaOpInv lam (isSkewMatrix_sub_transpose_mul Q P))
  let trCLM := transposeCLM n
  let traceCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
    (Matrix.traceLinearMap (Fin n) ℝ ℝ).toContinuousLinearMap
  have h1 : HasFDerivAt (fun qp : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ qp.1ᵀ)
      (trCLM.comp (ContinuousLinearMap.fst ℝ _ _)) (Q, P) :=
    trCLM.hasFDerivAt.comp (Q, P) hasFDerivAt_fst
  have h2 : HasFDerivAt (fun qp : Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ ↦ qp.2ᵀ)
      (trCLM.comp (ContinuousLinearMap.snd ℝ _ _)) (Q, P) :=
    trCLM.hasFDerivAt.comp (Q, P) hasFDerivAt_snd
  have hM_fderiv := (h1.fun_mul' hasFDerivAt_snd).fun_sub (h2.fun_mul' hasFDerivAt_fst)
  have hJ_fderiv := (inertiaOpInvCLM lam).hasFDerivAt.comp (Q, P) hM_fderiv
  have hUM_fderiv := hJ_fderiv.fun_mul' hM_fderiv
  have hH_raw :=
    (traceCLM.hasFDerivAt.comp (Q, P) hUM_fderiv).fun_const_smul (-(1 / 8 : ℝ))
  have hH_fderiv : HasFDerivAt (symRigidBodyHam lam) _ (Q, P) :=
    hH_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun qp ↦ by
      simp [symRigidBodyHam_def, traceCLM, inertiaOpInvCLM, Function.comp_apply])
  intro ⟨dQ, dP⟩
  change glnSymplecticForm n (Q * U, P * U) (dQ, dP) = _
  rw [glnSymplecticForm_apply]
  let δM : Matrix (Fin n) (Fin n) ℝ := Qᵀ * dP + dQᵀ * P - (Pᵀ * dQ + dPᵀ * Q)
  have hsymm : (inertiaOpInv lam δM * M).trace = (U * δM).trace := by
    rw [trace_inertiaOpInv_mul_symm, Matrix.trace_mul_comm]
  have hRHS : (fderiv ℝ (symRigidBodyHam lam) (Q, P)) (dQ, dP) = -(1 / 4 : ℝ) * (U * δM).trace := by
    rw [hH_fderiv.fderiv]
    change -(1 / 8 : ℝ) * (U * δM + inertiaOpInv lam δM * M).trace = _
    rw [Matrix.trace_add, hsymm]
    ring
  refine Eq.trans ?_ hRHS.symm
  obtain ⟨ht1, ht2⟩ := trace_skew_mul_transpose_mul hU_skew dQ P
  obtain ⟨ht4', ht3'⟩ := trace_skew_mul_transpose_mul hU_skew dP Q
  have hswap : ((Q * U)ᵀ * dP).trace = (dPᵀ * (Q * U)).trace := by
    rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hswap] at ht4' ht3'
  have htr : (U * δM).trace = 2 * ((P * U)ᵀ * dQ).trace - 2 * (dPᵀ * (Q * U)).trace := by
    simp only [δM, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add, ht1, ht2,
      ht3', ht4']
    ring
  rw [htr, Matrix.trace_sub]
  ring

/-- **Proposition (`gln_symp` / `ourHam`, L1089–1112, invariant flow)**: Any integral curve of the
Hamiltonian vector field of `symRigidBodyHam lam` with respect to `glnSymplecticForm n` on a
preconnected set `s` starting in `SO(n) × SO(n)` solves `IsSymRigidBodySol` and leaves
`SO(n) × SO(n)` invariant. -/
theorem symRigidBody_hamiltonian_flow_invariant_SO {n : ℕ} {lam : Fin n → ℝ} {s : Set ℝ}
    (hs : IsPreconnected s) {t₀ : ℝ} (ht₀ : t₀ ∈ s)
    {Q P : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hflow : ∀ t ∈ s,
      HasDerivAt (fun τ ↦ (Q τ, P τ))
        ((glnSymplecticForm n).hamiltonianVectorField (symRigidBodyHam lam) (Q t, P t)) t)
    (hQ₀ : Q t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (hP₀ : P t₀ ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    IsSymRigidBodySol lam s Q P ∧
      ∀ t ∈ s, Q t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ ∧
        P t ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
  have hsol : IsSymRigidBodySol lam s Q P := by
    rw [isSymRigidBodySol_iff]
    intro t ht
    have hf := hflow t ht
    rw [hamiltonianVectorField_symRigidBodyHam] at hf
    exact ⟨(hasFDerivAt_fst (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℝ)
        (F := Matrix (Fin n) (Fin n) ℝ)).comp_hasDerivAt t hf,
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Matrix (Fin n) (Fin n) ℝ)
        (F := Matrix (Fin n) (Fin n) ℝ)).comp_hasDerivAt t hf⟩
  exact ⟨hsol, mem_SO_of_isSymRigidBodySol hs ht₀ hsol hQ₀ hP₀⟩

end HamiltonianDeriv

end HamiltonianForm

/-! ### 5. Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete nontrivial witness in `setC 2`: `Q = I` and the `π / 2` rotation
`P = !![0, -1; 1, 0]` satisfy `(Q, P) ∈ setC 2`. -/
theorem setC_witness_fin_two :
    ((1 : Matrix (Fin 2) (Fin 2) ℝ), !![(0 : ℝ), -1; 1, 0]) ∈ setC 2 := by
  have hP : !![(0 : ℝ), -1; 1, 0] ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]; norm_num
  have hskew : IsSkewMatrix ((1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * !![(0 : ℝ), -1; 1, 0]) := by
    rw [Matrix.transpose_one, Matrix.one_mul, isSkewMatrix_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  exact mem_setC_of_skew_orth (one_mem _) hP hskew

/-- Concrete nontrivial witness in `setS 2` with `M ≠ 0`: for `M = !![0, -1; 1, 0]`,
`matOpNorm M = 1 < 2`, and `P = exp (arsinh (M / 2))` satisfies `P ∈ SO(2)`, `P - Pᵀ = M`,
and `(I, P) ∈ setS 2`. -/
theorem setS_witness_fin_two :
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let P : Matrix (Fin 2) (Fin 2) ℝ := NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M))
    M ≠ 0 ∧ matOpNorm M = 1 ∧
      P ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      M = P - Pᵀ ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ), P) ∈ setS 2 := by
  intro M P
  have hM_ne : M ≠ 0 := fun h0 ↦ by have h1 := congr_fun (congr_fun h0 1) 0; simp [M] at h1
  have hM_SO : M ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]; norm_num
  have hM_norm : matOpNorm M = 1 := by
    open scoped Matrix.Norms.L2Operator in
    rw [matOpNorm_eq_norm]
    exact Matrix.l2_opNorm_unitary_eq_one (⟨M, hM_SO.1⟩ : Matrix.unitaryGroup (Fin 2) ℝ)
  have hM_skew : IsSkewMatrix M := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [M]
  obtain ⟨hP_SO, hMeq, hS⟩ :=
    exists_sym_lift_of_opNorm_lt_two (one_mem (Matrix.specialOrthogonalGroup (Fin 2) ℝ))
      hM_skew (by linarith)
  simp only [Matrix.one_mul, Matrix.transpose_one, Matrix.mul_one] at hP_SO hMeq hS
  exact ⟨hM_ne, hM_norm, hP_SO, hMeq, hS⟩

open scoped Matrix.Norms.Frobenius

/-- Joint non-vacuity witness on `SO(2)` with `lam = ![1, 2]`: the non-constant uniform rotation
`Q(t) = exp (t • Ω₀)` with `Ω₀ = !![0, -1/3; 1/3, 0]` and `M(t) = J(Ω₀) = !![0, -1; 1, 0]` solves
`IsClassicalRigidBodySol`, lifts to a solution `(Q, P)` of `IsSymRigidBodySol` and the
`gl(2) × gl(2)` Hamiltonian flow in `setS 2`, with `Ω₀ ≠ 0`. -/
theorem symRigidBody_hamiltonian_witness_fin_two :
    let lam : Fin 2 → ℝ := ![1, 2]
    let Ω₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -(1 / 3); 1 / 3, 0]
    let M₀ : Matrix (Fin 2) (Fin 2) ℝ := !![(0 : ℝ), -1; 1, 0]
    let Q : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ NormedSpace.exp (t • Ω₀)
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℝ :=
      fun t ↦ Q t * NormedSpace.exp (matArsinh ((1 / 2 : ℝ) • M₀))
    IsValidInertiaDiag lam ∧ Ω₀ ≠ 0 ∧
      IsClassicalRigidBodySol lam Set.univ Q (fun _ ↦ M₀) (fun _ ↦ Ω₀) ∧
      IsSymRigidBodySol lam Set.univ Q P ∧
      (∀ t : ℝ, (Q t, P t) ∈ setS 2) ∧
      (∀ t : ℝ, HasDerivAt (fun τ ↦ (Q τ, P τ))
        ((glnSymplecticForm 2).hamiltonianVectorField (symRigidBodyHam lam) (Q t, P t)) t) := by
  intro lam Ω₀ M₀ Q P
  have hlam : IsValidInertiaDiag lam := by
    rw [isValidInertiaDiag_iff]; intro i j hij
    fin_cases i <;> fin_cases j <;> simp [lam] at hij ⊢ <;> norm_num
  have hΩ_ne : Ω₀ ≠ 0 := fun h0 ↦ by have h1 := congr_fun (congr_fun h0 1) 0; simp [Ω₀] at h1
  have hΩ_skew : IsSkewMatrix Ω₀ := by
    rw [isSkewMatrix_iff]; ext i j; fin_cases i <;> fin_cases j <;> simp [Ω₀]
  have hJΩ : M₀ = inertiaOp lam Ω₀ := by
    ext i j; rw [inertiaOp_entry]; fin_cases i <;> fin_cases j <;> simp [M₀, Ω₀, lam] <;> ring
  have hcomm : M₀ * Ω₀ - Ω₀ * M₀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [M₀, Ω₀]
  have hcl : IsClassicalRigidBodySol lam Set.univ Q (fun _ ↦ M₀) (fun _ ↦ Ω₀) := by
    rw [isClassicalRigidBodySol_iff]; intro t _
    refine ⟨hΩ_skew, hJΩ, hasDerivAt_exp_smul_const Ω₀ t, ?_⟩
    rw [hcomm]; exact hasDerivAt_const t M₀
  have hM₀_norm : matOpNorm M₀ < 2 := by
    have hSO : M₀ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]; norm_num
    linarith [matOpNorm_le_one_of_mem_SO hSO]
  obtain ⟨hlift, hsym⟩ := sym_rigid_body_of_classical_rigid_body_on_SM hlam isPreconnected_univ
    (Set.mem_univ (0 : ℝ)) hcl (by simp [Q, one_mem]) hM₀_norm
  refine ⟨hlam, hΩ_ne, hcl, hsym, fun t ↦ (hlift t (Set.mem_univ t)).2.1, fun t ↦ ?_⟩
  rw [hamiltonianVectorField_symRigidBodyHam]
  have hst := (isSymRigidBodySol_iff lam Set.univ Q P).mp hsym t (Set.mem_univ t)
  exact HasDerivAt.prodMk hst.1 hst.2

end NonVacuityWitnesses

end Papers.arxiv_2404_06556

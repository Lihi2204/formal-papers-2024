module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import TauCeti.Analysis.InnerProductSpace.PointSpectrum
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.InnerProductSpace.Symmetric.FunctionalCalculus

/-!
# Core Definitions for Low-Energy Product Formula Bounds

Core mathematical definitions and spectral-projection API for the Lean 4 formalization of
Kasra Hejazi, Modjtaba Shokrian Zini, and Juan Miguel Arrazola,
*Better bounds for low-energy product formulas* (`arXiv:2402.10362`).

## Main definitions

- `opComm`, `iteratedComm`, `nestedCommFin`: operator commutators and nested commutators.
- `lowEnergySubspace`, `highEnergySubspace`, `lowEnergyProj`, `highEnergyProj`, `restrictedNorm`:
  spectral subspaces, orthogonal spectral projectors `\Pi_{\le \Delta}` and `\Pi_{> \Delta}`, and
  restricted spectral norm `\|A\|_{\le \Delta}` (Section II, Eq. (3) and Supplemental Material
  Section III).
- `LocalTerm`, `LocalHamiltonian`: grouped `k`-local Hamiltonians `H = \sum_{m=1}^M H_m` with
  maximum site degree `d`, group term bound `L`, and interaction strength
  `J \ge 2 \max_h \min_c \|h + c\|` (Section I and Supplemental Material Section I).
- `ProductFormula`: general product formula `\mathcal{W}(s)` (Eqs. (1), (11)), its time-dependent
  generator `\mathcal{F}(s)`, error operator `\mathcal{E}(s) = \mathcal{F}(s) - H`, interaction
  picture error operator `\mathcal{E}^I(s)`, nested commutator coefficients `f` and `f^I`,
  order condition `IsOrder`, and leakage radius `R^{\mathcal{W}}(s)`.

## Main results

- Complete spectral-projection algebra (`lowEnergyProj_add_highEnergyProj`,
  `highEnergyProj_mul_lowEnergyProj_of_le`, `commute_exp_lowEnergyProj`,
  `norm_exp_mul_lowEnergyProj_le`, `norm_highEnergyProj_mul_exp_neg_le`).
- Positive-semidefinite projected-norm bound (`restrictedNorm_groupOp_le_of_isPositive`).
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped ComplexInnerProductSpace Nat

/-! ### Operator commutators and nested commutators -/

/-- The associative-algebra commutator `[A, X] = A * X - X * A`. -/
def opComm {B : Type*} [Ring B] (A X : B) : B :=
  A * X - X * A

/-- The `n`-fold iterated commutator `\mathrm{ad}_A^n(X) = [A, [\dots, [A, X]\dots]]`. -/
def iteratedComm {B : Type*} [Ring B] (A : B) : ℕ → B → B
  | 0, X => X
  | n + 1, X => opComm A (iteratedComm A n X)

/-- Nested commutator `[H_{m_n}, [\dots, [H_{m_1}, H_m]\dots]]` indexed by `seq : Fin n → Fin M`
(with `seq 0` outermost and `seq (n - 1)` innermost) and base index `m : Fin M`. -/
def nestedCommFin {B : Type*} [Ring B] {M : ℕ} (ops : Fin M → B) :
    ∀ {n : ℕ}, (Fin n → Fin M) → Fin M → B
  | 0, _, m => ops m
  | _ + 1, seq, m => opComm (ops (seq 0)) (nestedCommFin ops (fun i ↦ seq i.succ) m)

/-- Nested commutator of a tuple of operators `seq : Fin n → B` applied to a base operator `X`. -/
def nestedCommOp {B : Type*} [Ring B] : ∀ {n : ℕ}, (Fin n → B) → B → B
  | 0, _, X => X
  | _ + 1, seq, X => opComm (seq 0) (nestedCommOp (fun i ↦ seq i.succ) X)

section CommutatorAPI

variable {B : Type*} [Ring B]

/-- Explicit expansion of `opComm`. -/
theorem opComm_eq (A X : B) : opComm A X = A * X - X * A := by rfl

/-- The commutator of an element with itself vanishes. -/
@[simp]
theorem opComm_self (A : B) : opComm A A = 0 := by
  simp [opComm]

/-- The commutator of two commuting elements vanishes. -/
theorem opComm_eq_zero_of_commute {A X : B} (h : Commute A X) : opComm A X = 0 := by
  simp [opComm, h.eq]

/-- Commuting is equivalent to having zero commutator. -/
theorem opComm_eq_zero_iff {A X : B} : opComm A X = 0 ↔ Commute A X := by
  simp [opComm, sub_eq_zero, Commute, SemiconjBy]

/-- Commutator with `0` on the left. -/
@[simp]
theorem opComm_zero_left (X : B) : opComm (0 : B) X = 0 := by
  simp [opComm]

/-- Commutator with `0` on the right. -/
@[simp]
theorem opComm_zero_right (A : B) : opComm A (0 : B) = 0 := by
  simp [opComm]

/-- Commutator with `1` on the left. -/
@[simp]
theorem opComm_one_left (X : B) : opComm (1 : B) X = 0 := by
  simp [opComm]

/-- Commutator with `1` on the right. -/
@[simp]
theorem opComm_one_right (A : B) : opComm A (1 : B) = 0 := by
  simp [opComm]

/-- Antisymmetry of the commutator. -/
theorem opComm_skew (A X : B) : opComm A X = -opComm X A := by
  simp [opComm]

/-- Additivity of the commutator in the left argument. -/
theorem opComm_add_left (A₁ A₂ X : B) :
    opComm (A₁ + A₂) X = opComm A₁ X + opComm A₂ X := by
  simp only [opComm, add_mul, mul_add]
  abel

/-- Additivity of the commutator in the right argument. -/
theorem opComm_add_right (A X₁ X₂ : B) :
    opComm A (X₁ + X₂) = opComm A X₁ + opComm A X₂ := by
  simp only [opComm, mul_add, add_mul]
  abel

/-- Negation in the right argument of a commutator. -/
@[simp]
theorem opComm_neg_right (A X : B) : opComm A (-X) = -opComm A X := by
  simp only [opComm, mul_neg, neg_mul, sub_neg_eq_add, neg_sub]
  abel

/-- Linearity of the commutator over finite sums on the left. -/
theorem opComm_sum_left {ι : Type*} (s : Finset ι) (f : ι → B) (X : B) :
    opComm (∑ i ∈ s, f i) X = ∑ i ∈ s, opComm (f i) X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, opComm_add_left, ih]

/-- Linearity of the commutator over finite sums on the right. -/
theorem opComm_sum_right {ι : Type*} (A : B) (s : Finset ι) (f : ι → B) :
    opComm A (∑ i ∈ s, f i) = ∑ i ∈ s, opComm A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, opComm_add_right, ih]

/-- Scalar multiplication on the left of a commutator in an algebra. -/
theorem opComm_smul_left {R : Type*} [CommSemiring R] [Algebra R B] (r : R) (A X : B) :
    opComm (r • A) X = r • opComm A X := by
  simp [opComm, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Scalar multiplication on the right of a commutator in an algebra. -/
theorem opComm_smul_right {R : Type*} [CommSemiring R] [Algebra R B] (r : R) (A X : B) :
    opComm A (r • X) = r • opComm A X := by
  simp [opComm, smul_sub, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]

/-- Adding a scalar multiple of the identity on the left does not change a commutator. -/
theorem opComm_add_smul_one_left {R : Type*} [CommSemiring R] [Algebra R B]
    (A X : B) (c : R) : opComm (A + c • (1 : B)) X = opComm A X := by
  rw [opComm_add_left, opComm_smul_left, opComm_one_left, smul_zero, add_zero]

/-- Adding a scalar multiple of the identity on the right does not change a commutator. -/
theorem opComm_add_smul_one_right {R : Type*} [CommSemiring R] [Algebra R B]
    (A X : B) (c : R) : opComm A (X + c • (1 : B)) = opComm A X := by
  rw [opComm_add_right, opComm_smul_right, opComm_one_right, smul_zero, add_zero]

/-- If `C` commutes with both `A` and `X`, then `C` commutes with `[A, X]`. -/
theorem commute_opComm {C A X : B} (hCA : Commute C A) (hCX : Commute C X) :
    Commute C (opComm A X) := by
  unfold opComm
  exact (hCA.mul_right hCX).sub_right (hCX.mul_right hCA)

/-- Adjoint of a commutator in a star ring. -/
theorem star_opComm {R : Type*} [Ring R] [StarRing R] (A X : R) :
    star (opComm A X) = opComm (star X) (star A) := by
  simp [opComm]

/-- Finite sums of self-adjoint elements are self-adjoint. -/
theorem isSelfAdjoint_finset_sum {ι R : Type*} [AddCommMonoid R] [StarAddMonoid R]
    {s : Finset ι} {f : ι → R} (hf : ∀ i ∈ s, IsSelfAdjoint (f i)) :
    IsSelfAdjoint (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Norm bound for a commutator in a normed ring: `‖[A, X]‖ ≤ 2 * ‖A‖ * ‖X‖`. -/
theorem norm_opComm_le {R : Type*} [NormedRing R] (A X : R) :
    ‖opComm A X‖ ≤ 2 * ‖A‖ * ‖X‖ := by
  calc ‖A * X - X * A‖
      ≤ ‖A * X‖ + ‖X * A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖X‖ + ‖X‖ * ‖A‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * ‖A‖ * ‖X‖ := by ring

/-- Base case of `iteratedComm`. -/
@[simp]
theorem iteratedComm_zero (A X : B) : iteratedComm A 0 X = X := by
  simp [iteratedComm]

/-- Step equation of `iteratedComm`. -/
@[simp]
theorem iteratedComm_succ (A : B) (n : ℕ) (X : B) :
    iteratedComm A (n + 1) X = opComm A (iteratedComm A n X) := by
  simp [iteratedComm]

/-- Iterating `iteratedComm` satisfies the composition law. -/
theorem iteratedComm_add_nat (A : B) (m n : ℕ) (X : B) :
    iteratedComm A (m + n) X = iteratedComm A m (iteratedComm A n X) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, iteratedComm_succ, iteratedComm_succ, ih]

/-- Additivity of `iteratedComm` in the operand. -/
theorem iteratedComm_add_right (A : B) (n : ℕ) (X Y : B) :
    iteratedComm A n (X + Y) = iteratedComm A n X + iteratedComm A n Y := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, opComm_add_right]

/-- Linearity of `iteratedComm` over finite sums. -/
theorem iteratedComm_sum_right {ι : Type*} (A : B) (n : ℕ) (s : Finset ι) (f : ι → B) :
    iteratedComm A n (∑ i ∈ s, f i) = ∑ i ∈ s, iteratedComm A n (f i) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, opComm_sum_right]

/-- Scalar multiplication in the operand of `iteratedComm`. -/
theorem iteratedComm_smul_right {R : Type*} [CommSemiring R] [Algebra R B]
    (A : B) (n : ℕ) (r : R) (X : B) :
    iteratedComm A n (r • X) = r • iteratedComm A n X := by
  induction n with
  | zero => simp
  | succ n ih => simp [ih, opComm_smul_right]

/-- Scalar multiplication in the generator of `iteratedComm`. -/
theorem iteratedComm_smul_left {R : Type*} [CommSemiring R] [Algebra R B]
    (r : R) (A : B) (n : ℕ) (X : B) :
    iteratedComm (r • A) n X = r ^ n • iteratedComm A n X := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedComm_succ, ih, opComm_smul_left, opComm_smul_right, smul_smul, pow_succ']
    rfl

/-- Iterated commutator norm bound: `‖ad_A^n(X)‖ ≤ (2 * ‖A‖)^n * ‖X‖`. -/
theorem norm_iteratedComm_le {R : Type*} [NormedRing R] (A : R) (n : ℕ) (X : R) :
    ‖iteratedComm A n X‖ ≤ (2 * ‖A‖) ^ n * ‖X‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc ‖opComm A (iteratedComm A n X)‖
        ≤ 2 * ‖A‖ * ‖iteratedComm A n X‖ := norm_opComm_le _ _
      _ ≤ 2 * ‖A‖ * ((2 * ‖A‖) ^ n * ‖X‖) := by gcongr
      _ = (2 * ‖A‖) ^ (n + 1) * ‖X‖ := by ring

/-- Base case of `nestedCommFin`. -/
@[simp]
theorem nestedCommFin_zero {M : ℕ} (ops : Fin M → B) (seq : Fin 0 → Fin M) (m : Fin M) :
    nestedCommFin ops seq m = ops m := by
  simp [nestedCommFin]

/-- Step equation of `nestedCommFin`. -/
@[simp]
theorem nestedCommFin_succ {M : ℕ} (ops : Fin M → B) {n : ℕ} (seq : Fin (n + 1) → Fin M)
    (m : Fin M) :
    nestedCommFin ops seq m =
      opComm (ops (seq 0)) (nestedCommFin ops (fun i ↦ seq i.succ) m) := by
  simp [nestedCommFin]

/-- Base case of `nestedCommOp`. -/
@[simp]
theorem nestedCommOp_zero (seq : Fin 0 → B) (X : B) :
    nestedCommOp seq X = X := by
  simp [nestedCommOp]

/-- Step equation of `nestedCommOp`. -/
@[simp]
theorem nestedCommOp_succ {n : ℕ} (seq : Fin (n + 1) → B) (X : B) :
    nestedCommOp seq X = opComm (seq 0) (nestedCommOp (fun i ↦ seq i.succ) X) := by
  simp [nestedCommOp]

/-- `nestedCommFin` agrees with `nestedCommOp`. -/
theorem nestedCommFin_eq_nestedCommOp {M : ℕ} (ops : Fin M → B) {n : ℕ}
    (seq : Fin n → Fin M) (m : Fin M) :
    nestedCommFin ops seq m = nestedCommOp (ops ∘ seq) (ops m) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [nestedCommFin_succ, nestedCommOp_succ, Function.comp_apply]
    exact congrArg (opComm (ops (seq 0))) (ih (fun i ↦ seq i.succ))

/-- Adjoint of a nested commutator of self-adjoint operators: `C_n^* = (-1)^n C_n`. -/
theorem star_nestedCommFin {R : Type*} [Ring R] [StarRing R] {M : ℕ} (ops : Fin M → R)
    (hsa : ∀ m, IsSelfAdjoint (ops m)) {n : ℕ} (seq : Fin n → Fin M) (m : Fin M) :
    star (nestedCommFin ops seq m) = (-1 : ℤ) ^ n • nestedCommFin ops seq m := by
  induction n with
  | zero =>
    simp [IsSelfAdjoint.star_eq (hsa m)]
  | succ n ih =>
    rw [nestedCommFin_succ, star_opComm, IsSelfAdjoint.star_eq (hsa (seq 0)),
      ih (fun i ↦ seq i.succ)]
    simp only [opComm, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, pow_succ]
    set X := nestedCommFin ops (fun i ↦ seq i.succ) m
    set Y := ops (seq 0)
    have hcomm : ((-1 : R) ^ n) * Y = Y * ((-1 : R) ^ n) :=
      ((Commute.one_left Y).neg_left.pow_left n).eq
    calc (-1 : R) ^ n * X * Y - Y * ((-1 : R) ^ n * X)
        = (-1 : R) ^ n * (X * Y) - (Y * (-1 : R) ^ n) * X := by noncomm_ring
      _ = (-1 : R) ^ n * (X * Y) - ((-1 : R) ^ n * Y) * X := by rw [← hcomm]
      _ = (-1 : R) ^ n * (-1 : R) * (Y * X - X * Y) := by noncomm_ring
      _ = ↑((-1 : ℤ) ^ n * -1) * (Y * X - X * Y) := by push_cast; rfl

end CommutatorAPI

/-! ### Operator helpers on complete complex Hilbert spaces -/

section OperatorHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A self-adjoint continuous linear operator is symmetric as a linear map. -/
private theorem isSymmetric_toLinearMap_of_isSelfAdjoint {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) :
    H.toLinearMap.IsSymmetric :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hH

/-- `exp (c • A)` commutes with any operator commuting with `A`. -/
theorem commute_exp_smul_of_commute {A B : E →L[ℂ] E} (h : Commute A B) (c : ℂ) :
    Commute (NormedSpace.exp (c • A)) B := by
  have hsmul : Commute (c • A) B := h.smul_left c
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • A)
  have hL : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • A) ^ n) * B)
      (NormedSpace.exp (c • A) * B) :=
    hsum.mul_right B
  have hR : HasSum (fun n : ℕ ↦ B * ((n.factorial : ℂ)⁻¹ • (c • A) ^ n))
      (B * NormedSpace.exp (c • A)) :=
    hsum.mul_left B
  have heq : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • A) ^ n) * B) =
      (fun n : ℕ ↦ B * ((n.factorial : ℂ)⁻¹ • (c • A) ^ n)) := by
    funext n
    rw [smul_mul_assoc, mul_smul_comm, (hsmul.pow_left n).eq]
  rw [heq] at hL
  exact hL.unique hR

/-- For real `s` and self-adjoint `H`, `exp ((-I * s) • H)` is unitary. -/
theorem exp_neg_I_smul_mem_unitary {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (s : ℝ) :
    NormedSpace.exp ((-Complex.I * (s : ℂ)) • H) ∈ unitary (E →L[ℂ] E) := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  apply NormedSpace.exp_mem_unitary_of_mem_skewAdjoint
  rw [skewAdjoint.mem_iff, star_smul, hH.star_eq, ← neg_smul]
  congr 1
  simp

/-- Left multiplication by a unitary operator preserves operator norm. -/
theorem norm_unitary_mul {U A : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ‖U * A‖ = ‖A‖ := by
  have hnorm_vec : ∀ v : E, ‖U (A v)‖ = ‖A v‖ := fun v ↦
    ContinuousLinearMap.norm_map_of_mem_unitary hU (A v)
  apply le_antisymm
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun v ↦ ?_
    change ‖U (A v)‖ ≤ ‖A‖ * ‖v‖
    rw [hnorm_vec v]
    exact A.le_opNorm v
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (U * A)) fun v ↦ ?_
    rw [← hnorm_vec v]
    exact (U * A).le_opNorm v

/-- Right multiplication by a unitary operator preserves operator norm. -/
theorem norm_mul_unitary {A U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ‖A * U‖ = ‖A‖ := by
  have hstar_mem : star U ∈ unitary (E →L[ℂ] E) := by
    rw [Unitary.mem_iff] at hU ⊢
    simpa [star_star] using hU.symm
  have hstar : star (A * U) = star U * star A := star_mul A U
  rw [← norm_star (A * U), hstar, norm_unitary_mul hstar_mem, norm_star]

/-- The operator norm of any unitary operator is at most `1`. -/
theorem norm_le_one_of_mem_unitary {U : E →L[ℂ] E} (hU : U ∈ unitary (E →L[ℂ] E)) :
    ‖U‖ ≤ 1 := by
  have h1 := norm_unitary_mul (A := (1 : E →L[ℂ] E)) hU
  rw [mul_one] at h1
  rw [h1]
  exact ContinuousLinearMap.norm_id_le

/-- Action of `exp (c • H)` on an eigenvector `H v = μ • v`. -/
theorem exp_smul_apply_of_apply_eq_smul {H : E →L[ℂ] E} {v : E} {μ : ℂ}
    (hv : H v = μ • v) (c : ℂ) :
    NormedSpace.exp (c • H) v = Complex.exp (c * μ) • v := by
  have hpow : ∀ n : ℕ, ((c • H) ^ n) v = (c * μ) ^ n • v := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ']
      change (c • H) (((c • H) ^ n) v) = (c * μ) ^ (n + 1) • v
      rw [ih, smul_apply, map_smul, hv, smul_smul, smul_smul, pow_succ']
      ring_nf
  have hsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c • H)
  have heval : HasSum (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • H) ^ n) v)
      (NormedSpace.exp (c • H) v) := by
    have hL : Continuous (fun T : E →L[ℂ] E ↦ T v) := (ContinuousLinearMap.apply ℂ E v).continuous
    exact hsum.map (ContinuousLinearMap.apply ℂ E v).toLinearMap hL
  have hterm : (fun n : ℕ ↦ ((n.factorial : ℂ)⁻¹ • (c • H) ^ n) v) =
      (fun n : ℕ ↦ ((c * μ) ^ n / (n.factorial : ℂ)) • v) := by
    funext n
    rw [smul_apply, hpow n, smul_smul, div_eq_inv_mul]
  rw [hterm] at heval
  have hcexp : HasSum (fun n : ℕ ↦ ((c * μ) ^ n / (n.factorial : ℂ)) • v)
      (Complex.exp (c * μ) • v) := by
    have hcsum := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (c * μ)
    rw [Complex.exp_eq_exp_ℂ]
    have hmap := hcsum.smul_const v
    refine hmap.congr_fun fun n ↦ ?_
    simp [div_eq_inv_mul]
  exact heval.unique hcexp

/-- Sandwiching a positive operator by a self-adjoint projection preserves positivity. -/
theorem isPositive_proj_mul_mul_proj {P A : E →L[ℂ] E} (hP : IsSelfAdjoint P)
    (hA : A.IsPositive) : (P * A * P).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [IsSelfAdjoint, star_mul, star_mul, hP.star_eq, hA.isSelfAdjoint.star_eq, mul_assoc]
  · change 0 ≤ Complex.re ⟪P (A (P v)), v⟫
    rw [← ContinuousLinearMap.adjoint_inner_right, hP.adjoint_eq]
    exact hA.re_inner_nonneg_left (P v)

end OperatorHelpers

/-! ### Spectral projections and low-energy subspaces -/

section SpectralSubspaces

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The low-energy spectral subspace `\Pi_{\le \Delta}` of `H` spanned by eigenstates with
eigenvalue `E \le \Delta` (Section II, p. 2). -/
def lowEnergySubspace (H : E →L[ℂ] E) (Δ : ℝ) : Submodule ℂ E :=
  Module.End.pointSpectralSubspace H.toLinearMap (Set.Iic Δ)

/-- The high-energy spectral subspace `\Pi_{> \Delta}` of `H` spanned by eigenstates with
eigenvalue `E > \Delta` (Section II, p. 2). -/
def highEnergySubspace (H : E →L[ℂ] E) (Δ : ℝ) : Submodule ℂ E :=
  Module.End.pointSpectralSubspace H.toLinearMap (Set.Ioi Δ)

/-- Monotonicity of low-energy spectral subspaces in the cutoff. -/
theorem lowEnergySubspace_mono (H : E →L[ℂ] E) {Δ Δ' : ℝ} (h : Δ ≤ Δ') :
    lowEnergySubspace H Δ ≤ lowEnergySubspace H Δ' :=
  Module.End.pointSpectralSubspace_mono (Set.Iic_subset_Iic.mpr h)

end SpectralSubspaces

section SpectralProjectionsFinDim

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

/-- The orthogonal spectral projector `\Pi_{\le \Delta}` onto `lowEnergySubspace H Δ`. -/
def lowEnergyProj (H : E →L[ℂ] E) (Δ : ℝ) : E →L[ℂ] E :=
  (lowEnergySubspace H Δ).starProjection

/-- The orthogonal spectral projector `\Pi_{> \Delta}` onto `highEnergySubspace H Δ`. -/
def highEnergyProj (H : E →L[ℂ] E) (Δ : ℝ) : E →L[ℂ] E :=
  (highEnergySubspace H Δ).starProjection

/-- The spectral norm of `A` restricted to the low-energy subspace `\Pi_{\le \Delta}`,
denoted `\|A\|_{\le \Delta} = \|\Pi_{\le \Delta} A \Pi_{\le \Delta}\|` (Section II, p. 2). -/
def restrictedNorm (H : E →L[ℂ] E) (Δ : ℝ) (A : E →L[ℂ] E) : ℝ :=
  ‖lowEnergyProj H Δ * A * lowEnergyProj H Δ‖

/-- Low-energy spectral projector is idempotent. -/
theorem lowEnergyProj_mul_self (H : E →L[ℂ] E) (Δ : ℝ) :
    lowEnergyProj H Δ * lowEnergyProj H Δ = lowEnergyProj H Δ :=
  (lowEnergySubspace H Δ).isIdempotentElem_starProjection

/-- High-energy spectral projector is idempotent. -/
theorem highEnergyProj_mul_self (H : E →L[ℂ] E) (Δ : ℝ) :
    highEnergyProj H Δ * highEnergyProj H Δ = highEnergyProj H Δ :=
  (highEnergySubspace H Δ).isIdempotentElem_starProjection

/-- The operator norm of `\Pi_{\le \Delta}` is at most `1`. -/
theorem norm_lowEnergyProj_le_one (H : E →L[ℂ] E) (Δ : ℝ) :
    ‖lowEnergyProj H Δ‖ ≤ 1 :=
  (lowEnergySubspace H Δ).starProjection_norm_le

/-- The operator norm of `\Pi_{> \Delta}` is at most `1`. -/
theorem norm_highEnergyProj_le_one (H : E →L[ℂ] E) (Δ : ℝ) :
    ‖highEnergyProj H Δ‖ ≤ 1 :=
  (highEnergySubspace H Δ).starProjection_norm_le

/-- Absorbing a wider low-energy projector on the left:
`\Pi_{\le \Delta'} \Pi_{\le \Delta} = \Pi_{\le \Delta}`. -/
theorem lowEnergyProj_mul_lowEnergyProj_of_le {H : E →L[ℂ] E} {Δ Δ' : ℝ} (h : Δ ≤ Δ') :
    lowEnergyProj H Δ' * lowEnergyProj H Δ = lowEnergyProj H Δ := by
  ext v
  change (lowEnergySubspace H Δ').starProjection ((lowEnergySubspace H Δ).starProjection v) =
    (lowEnergySubspace H Δ).starProjection v
  exact Submodule.starProjection_eq_self_iff.mpr
    (lowEnergySubspace_mono H h (Submodule.starProjection_apply_mem _ v))

/-- Explicit formula for `restrictedNorm`. -/
theorem restrictedNorm_eq (H : E →L[ℂ] E) (Δ : ℝ) (A : E →L[ℂ] E) :
    restrictedNorm H Δ A = ‖lowEnergyProj H Δ * A * lowEnergyProj H Δ‖ := by rfl

/-- The restricted norm is nonnegative. -/
theorem restrictedNorm_nonneg (H : E →L[ℂ] E) (Δ : ℝ) (A : E →L[ℂ] E) :
    0 ≤ restrictedNorm H Δ A :=
  norm_nonneg _

/-- The restricted norm is bounded above by the full operator norm. -/
theorem restrictedNorm_le_norm (H : E →L[ℂ] E) (Δ : ℝ) (A : E →L[ℂ] E) :
    restrictedNorm H Δ A ≤ ‖A‖ := by
  calc ‖lowEnergyProj H Δ * A * lowEnergyProj H Δ‖
      ≤ ‖lowEnergyProj H Δ * A‖ * ‖lowEnergyProj H Δ‖ := norm_mul_le _ _
    _ ≤ (‖lowEnergyProj H Δ‖ * ‖A‖) * ‖lowEnergyProj H Δ‖ := by
        gcongr
        exact norm_mul_le _ _
    _ ≤ (1 * ‖A‖) * 1 := by
        gcongr
        · exact norm_lowEnergyProj_le_one H Δ
        · exact norm_lowEnergyProj_le_one H Δ
    _ = ‖A‖ := by ring

/-- Triangle inequality for the restricted norm. -/
theorem restrictedNorm_add_le (H : E →L[ℂ] E) (Δ : ℝ) (A B : E →L[ℂ] E) :
    restrictedNorm H Δ (A + B) ≤ restrictedNorm H Δ A + restrictedNorm H Δ B := by
  unfold restrictedNorm
  rw [mul_add, add_mul]
  exact norm_add_le _ _

/-- Homogeneity of the restricted norm under complex scalar multiplication. -/
theorem restrictedNorm_smul (H : E →L[ℂ] E) (Δ : ℝ) (c : ℂ) (A : E →L[ℂ] E) :
    restrictedNorm H Δ (c • A) = ‖c‖ * restrictedNorm H Δ A := by
  unfold restrictedNorm
  rw [mul_smul_comm, smul_mul_assoc, norm_smul]

/-- Finite-sum triangle inequality for the restricted norm. -/
theorem restrictedNorm_sum_le {ι : Type*} (H : E →L[ℂ] E) (Δ : ℝ) (s : Finset ι)
    (f : ι → E →L[ℂ] E) :
    restrictedNorm H Δ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, restrictedNorm H Δ (f i) := by
  unfold restrictedNorm
  rw [Finset.mul_sum, Finset.sum_mul]
  exact norm_sum_le s _

end SpectralProjectionsFinDim

section SpectralProjections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]

/-- The high-energy subspace is the orthogonal complement of the low-energy subspace. -/
theorem orthogonal_lowEnergySubspace {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (Δ : ℝ) :
    (lowEnergySubspace H Δ)ᗮ = highEnergySubspace H Δ := by
  have hsym := isSymmetric_toLinearMap_of_isSelfAdjoint hH
  rw [lowEnergySubspace, highEnergySubspace, hsym.orthogonal_pointSpectralSubspace, Set.compl_Iic]

/-- Low-energy spectral projector is self-adjoint. -/
theorem isSelfAdjoint_lowEnergyProj (H : E →L[ℂ] E) (Δ : ℝ) :
    IsSelfAdjoint (lowEnergyProj H Δ) :=
  isSelfAdjoint_starProjection _

/-- High-energy spectral projector is self-adjoint. -/
theorem isSelfAdjoint_highEnergyProj (H : E →L[ℂ] E) (Δ : ℝ) :
    IsSelfAdjoint (highEnergyProj H Δ) :=
  isSelfAdjoint_starProjection _

/-- Resolution of the identity `\Pi_{\le \Delta} + \Pi_{> \Delta} = I`. -/
theorem lowEnergyProj_add_highEnergyProj {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (Δ : ℝ) :
    lowEnergyProj H Δ + highEnergyProj H Δ = 1 := by
  have hsub : highEnergyProj H Δ = (lowEnergySubspace H Δ)ᗮ.starProjection := by
    ext v
    have hmem : highEnergyProj H Δ v ∈ (lowEnergySubspace H Δ)ᗮ := by
      rw [orthogonal_lowEnergySubspace hH Δ]
      exact Submodule.starProjection_apply_mem _ v
    have hortho : ∀ w ∈ (lowEnergySubspace H Δ)ᗮ, ⟪v - highEnergyProj H Δ v, w⟫ = 0 := by
      intro w hw
      rw [orthogonal_lowEnergySubspace hH Δ] at hw
      exact Submodule.starProjection_inner_eq_zero v w hw
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero hmem hortho).symm
  rw [hsub, lowEnergyProj, Submodule.starProjection_orthogonal]
  exact add_sub_cancel _ _

/-- Orthogonality of high- and low-energy projectors when `\Delta \le \Delta'`:
`\Pi_{> \Delta'} \Pi_{\le \Delta} = 0`. -/
theorem highEnergyProj_mul_lowEnergyProj_of_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {Δ Δ' : ℝ} (h : Δ ≤ Δ') :
    highEnergyProj H Δ' * lowEnergyProj H Δ = 0 := by
  ext v
  change (highEnergySubspace H Δ').starProjection ((lowEnergySubspace H Δ).starProjection v) = 0
  have hv : (lowEnergySubspace H Δ).starProjection v ∈ (highEnergySubspace H Δ')ᗮ := by
    rw [← orthogonal_lowEnergySubspace hH Δ', Submodule.orthogonal_orthogonal]
    exact lowEnergySubspace_mono H h (Submodule.starProjection_apply_mem _ v)
  have hker : (lowEnergySubspace H Δ).starProjection v ∈
      (highEnergySubspace H Δ').starProjection.ker := by
    rwa [Submodule.ker_starProjection]
  exact hker

/-- Absorbing a wider low-energy projector on the right:
`\Pi_{\le \Delta} \Pi_{\le \Delta'} = \Pi_{\le \Delta}`. -/
theorem lowEnergyProj_mul_lowEnergyProj_of_ge {H : E →L[ℂ] E} {Δ Δ' : ℝ} (h : Δ ≤ Δ') :
    lowEnergyProj H Δ * lowEnergyProj H Δ' = lowEnergyProj H Δ := by
  have h1 := congrArg star (lowEnergyProj_mul_lowEnergyProj_of_le (H := H) h)
  simpa [star_mul, (isSelfAdjoint_lowEnergyProj H Δ).star_eq,
    (isSelfAdjoint_lowEnergyProj H Δ').star_eq] using h1

/-- Monotonicity of the restricted norm in the energy cutoff `\Delta`. -/
theorem restrictedNorm_mono (H : E →L[ℂ] E) {Δ Δ' : ℝ} (h : Δ ≤ Δ') (A : E →L[ℂ] E) :
    restrictedNorm H Δ A ≤ restrictedNorm H Δ' A := by
  unfold restrictedNorm
  have heq : lowEnergyProj H Δ * A * lowEnergyProj H Δ =
      lowEnergyProj H Δ * (lowEnergyProj H Δ' * A * lowEnergyProj H Δ') * lowEnergyProj H Δ := by
    calc lowEnergyProj H Δ * A * lowEnergyProj H Δ
        = (lowEnergyProj H Δ * lowEnergyProj H Δ') * A *
            (lowEnergyProj H Δ' * lowEnergyProj H Δ) := by
            rw [lowEnergyProj_mul_lowEnergyProj_of_ge h,
              lowEnergyProj_mul_lowEnergyProj_of_le h]
      _ = lowEnergyProj H Δ * (lowEnergyProj H Δ' * A * lowEnergyProj H Δ') *
            lowEnergyProj H Δ := by
            simp only [mul_assoc]
  rw [heq]
  calc ‖lowEnergyProj H Δ * (lowEnergyProj H Δ' * A * lowEnergyProj H Δ') * lowEnergyProj H Δ‖
      ≤ ‖lowEnergyProj H Δ‖ * ‖lowEnergyProj H Δ' * A * lowEnergyProj H Δ'‖ *
          ‖lowEnergyProj H Δ‖ := by
        calc _ ≤ ‖lowEnergyProj H Δ * (lowEnergyProj H Δ' * A * lowEnergyProj H Δ')‖ *
                ‖lowEnergyProj H Δ‖ := norm_mul_le _ _
          _ ≤ ‖lowEnergyProj H Δ‖ * ‖lowEnergyProj H Δ' * A * lowEnergyProj H Δ'‖ *
                ‖lowEnergyProj H Δ‖ := by
              gcongr
              exact norm_mul_le _ _
    _ ≤ 1 * ‖lowEnergyProj H Δ' * A * lowEnergyProj H Δ'‖ * 1 := by
        gcongr
        · exact norm_lowEnergyProj_le_one H Δ
        · exact norm_lowEnergyProj_le_one H Δ
    _ = ‖lowEnergyProj H Δ' * A * lowEnergyProj H Δ'‖ := by ring

/-- A self-adjoint operator commutes with the spectral projector onto any
`pointSpectralSubspace`. -/
theorem commute_starProjection_pointSpectralSubspace {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (Ω : Set ℝ) :
    Commute H (Module.End.pointSpectralSubspace H.toLinearMap Ω).starProjection := by
  have hsym := isSymmetric_toLinearMap_of_isSelfAdjoint hH
  have hcfc : ((Module.End.pointSpectralSubspace H.toLinearMap Ω).starProjection : E →ₗ[ℂ] E) =
      hsym.cfc (Ω.indicator 1) :=
    hsym.coe_starProjection_pointSpectralSubspace Ω
  have hcomm : Commute H.toLinearMap (hsym.cfc (Ω.indicator 1)) :=
    hsym.commute_cfc (Commute.refl H.toLinearMap) (Ω.indicator 1)
  rw [← hcfc] at hcomm
  ext v
  exact LinearMap.congr_fun hcomm v

/-- `H` commutes with `\Pi_{\le \Delta}`. -/
theorem commute_self_lowEnergyProj {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (Δ : ℝ) :
    Commute H (lowEnergyProj H Δ) :=
  commute_starProjection_pointSpectralSubspace hH (Set.Iic Δ)

/-- `H` commutes with `\Pi_{> \Delta}`. -/
theorem commute_self_highEnergyProj {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (Δ : ℝ) :
    Commute H (highEnergyProj H Δ) :=
  commute_starProjection_pointSpectralSubspace hH (Set.Ioi Δ)

/-- `exp (c • H)` commutes with `\Pi_{\le \Delta}`. -/
theorem commute_exp_lowEnergyProj {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (c : ℂ) (Δ : ℝ) :
    Commute (NormedSpace.exp (c • H)) (lowEnergyProj H Δ) :=
  commute_exp_smul_of_commute (commute_self_lowEnergyProj hH Δ) c

/-- `exp (c • H)` commutes with `\Pi_{> \Delta}`. -/
theorem commute_exp_highEnergyProj {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (c : ℂ) (Δ : ℝ) :
    Commute (NormedSpace.exp (c • H)) (highEnergyProj H Δ) :=
  commute_exp_smul_of_commute (commute_self_highEnergyProj hH Δ) c

/-- For real `t` and self-adjoint `H`, `exp (t • H)` agrees with the functional calculus
`cfc (fun μ ↦ Real.exp (t * μ))`. -/
private theorem exp_real_smul_eq_cfc {H : E →L[ℂ] E} (hH : IsSelfAdjoint H) (t : ℝ) :
    (NormedSpace.exp ((t : ℂ) • H)).toLinearMap =
      (isSymmetric_toLinearMap_of_isSelfAdjoint hH).cfc (fun μ ↦ Real.exp (t * μ)) := by
  have hsym := isSymmetric_toLinearMap_of_isSelfAdjoint hH
  rw [hsym.eq_cfc_iff]
  intro μ x hx
  change NormedSpace.exp ((t : ℂ) • H) x = (Real.exp (t * μ) : ℂ) • x
  rw [exp_smul_apply_of_apply_eq_smul (v := x) (μ := (μ : ℂ)) hx (t : ℂ)]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_exp]

/-- Spectral damping on the low-energy subspace: for `t ≥ 0`,
`‖exp (t • H) * Π_{≤ Δ}‖ ≤ exp (t * Δ)`. -/
theorem norm_exp_mul_lowEnergyProj_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {t : ℝ} (ht : 0 ≤ t) (Δ : ℝ) :
    ‖NormedSpace.exp ((t : ℂ) • H) * lowEnergyProj H Δ‖ ≤ Real.exp (t * Δ) := by
  have hsym := isSymmetric_toLinearMap_of_isSelfAdjoint hH
  have hexp_cfc : (NormedSpace.exp ((t : ℂ) • H) * lowEnergyProj H Δ).toLinearMap =
      hsym.cfc (fun μ ↦ Real.exp (t * μ) * (Set.Iic Δ).indicator 1 μ) := by
    have h1 : (NormedSpace.exp ((t : ℂ) • H) * lowEnergyProj H Δ).toLinearMap =
        (NormedSpace.exp ((t : ℂ) • H)).toLinearMap * (lowEnergyProj H Δ).toLinearMap := rfl
    have hproj : (lowEnergyProj H Δ).toLinearMap = hsym.cfc ((Set.Iic Δ).indicator 1) :=
      hsym.coe_starProjection_pointSpectralSubspace (Set.Iic Δ)
    rw [h1, exp_real_smul_eq_cfc hH t, hproj, ← hsym.cfc_mul]
    rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  change ‖(NormedSpace.exp ((t : ℂ) • H) * lowEnergyProj H Δ).toLinearMap v‖ ≤ _
  rw [hexp_cfc]
  refine hsym.norm_cfc_apply_le _ ?_ v
  intro μ _
  by_cases hμ : μ ∈ Set.Iic Δ
  · simp only [Set.indicator_of_mem hμ, Pi.one_apply, mul_one, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hμ ht)
  · simp only [Set.indicator_of_notMem hμ, mul_zero, abs_zero]
    exact (Real.exp_pos _).le

/-- Spectral damping on the high-energy subspace: for `t ≥ 0`,
`‖Π_{> Δ'} * exp (-t • H)‖ ≤ exp (-t * Δ')`. -/
theorem norm_highEnergyProj_mul_exp_neg_le {H : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    {t : ℝ} (ht : 0 ≤ t) (Δ' : ℝ) :
    ‖highEnergyProj H Δ' * NormedSpace.exp ((-(t : ℂ)) • H)‖ ≤ Real.exp (-t * Δ') := by
  have hsym := isSymmetric_toLinearMap_of_isSelfAdjoint hH
  have hneg : (-(t : ℂ)) = ((-t : ℝ) : ℂ) := by simp
  have hexp_cfc : (highEnergyProj H Δ' * NormedSpace.exp ((-(t : ℂ)) • H)).toLinearMap =
      hsym.cfc (fun μ ↦ (Set.Ioi Δ').indicator 1 μ * Real.exp ((-t) * μ)) := by
    have h1 : (highEnergyProj H Δ' * NormedSpace.exp ((-(t : ℂ)) • H)).toLinearMap =
        (highEnergyProj H Δ').toLinearMap *
          (NormedSpace.exp (((-t : ℝ) : ℂ) • H)).toLinearMap := by
      rw [hneg]
      rfl
    have hproj : (highEnergyProj H Δ').toLinearMap = hsym.cfc ((Set.Ioi Δ').indicator 1) :=
      hsym.coe_starProjection_pointSpectralSubspace (Set.Ioi Δ')
    rw [h1, exp_real_smul_eq_cfc hH (-t), hproj, ← hsym.cfc_mul]
    rfl
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.exp_pos _).le fun v ↦ ?_
  change ‖(highEnergyProj H Δ' * NormedSpace.exp ((-(t : ℂ)) • H)).toLinearMap v‖ ≤ _
  rw [hexp_cfc]
  refine hsym.norm_cfc_apply_le _ ?_ v
  intro μ _
  by_cases hμ : μ ∈ Set.Ioi Δ'
  · simp only [Set.indicator_of_mem hμ, Pi.one_apply, one_mul, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp hμ])
  · simp only [Set.indicator_of_notMem hμ, zero_mul, abs_zero]
    exact (Real.exp_pos _).le

omit [CompleteSpace E] in
/-- A positive operator `T` with quadratic form `Re ⟪T v, v⟫ ≤ C ‖v‖²` has operator norm `≤ C`. -/
theorem norm_le_of_isPositive_re_inner_le {T : E →L[ℂ] E} (hT : T.IsPositive)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ v : E, Complex.re ⟪T v, v⟫ ≤ C * ‖v‖ ^ 2) :
    ‖T‖ ≤ C := by
  have hsym := hT.isSymmetric
  have hcfc : T.toLinearMap = hsym.cfc _root_.id := hsym.cfc_id.symm
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  change ‖T.toLinearMap v‖ ≤ C * ‖v‖
  rw [hcfc]
  refine hsym.norm_cfc_apply_le _root_.id ?_ v
  intro μ hμ
  rw [Module.End.HasEigenvalue] at hμ
  obtain ⟨x, hxmem, hxne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  have hx : T x = (μ : ℂ) • x := Module.End.mem_eigenspace_iff.mp hxmem
  have hpos : 0 ≤ Complex.re ⟪T x, x⟫ := hT.re_inner_nonneg_left x
  have hle : Complex.re ⟪T x, x⟫ ≤ C * ‖x‖ ^ 2 := hbound x
  have hinner : Complex.re ⟪T x, x⟫ = μ * ‖x‖ ^ 2 := by
    rw [hx, inner_smul_left, inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re]
  rw [hinner] at hpos hle
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hxne)
  have hμ0 : 0 ≤ μ := nonneg_of_mul_nonneg_left hpos hnorm_pos
  have hμC : μ ≤ C := le_of_mul_le_mul_right hle hnorm_pos
  rw [id_eq, abs_of_nonneg hμ0]
  exact hμC

/-- If `H` is self-adjoint, `A` is positive, and `H - A` is positive (i.e. `0 ≤ A ≤ H`),
then `\|A\|_{\le \Delta} \le \Delta` for `\Delta \ge 0` (Supplemental Material Section V). -/
theorem restrictedNorm_le_cutoff_of_isPositive_le {H A : E →L[ℂ] E} (hH : IsSelfAdjoint H)
    (hA : A.IsPositive) (hHA : (H - A).IsPositive) {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    restrictedNorm H Δ A ≤ Δ := by
  unfold restrictedNorm
  refine norm_le_of_isPositive_re_inner_le
    (isPositive_proj_mul_mul_proj (isSelfAdjoint_lowEnergyProj H Δ) hA) hΔ fun v ↦ ?_
  set w := lowEnergyProj H Δ v
  have hinner_eq : Complex.re ⟪(lowEnergyProj H Δ * A * lowEnergyProj H Δ) v, v⟫ =
      Complex.re ⟪A w, w⟫ := by
    change Complex.re ⟪lowEnergyProj H Δ (A w), v⟫ = _
    rw [← ContinuousLinearMap.adjoint_inner_right, (isSelfAdjoint_lowEnergyProj H Δ).adjoint_eq]
  rw [hinner_eq]
  have hle_H : Complex.re ⟪A w, w⟫ ≤ Complex.re ⟪H w, w⟫ := by
    have h0 := hHA.re_inner_nonneg_left w
    rw [sub_apply, inner_sub_left, map_sub] at h0
    simp only [RCLike.re_to_complex] at h0
    linarith
  have hw_mem : w ∈ lowEnergySubspace H Δ := Submodule.starProjection_apply_mem _ v
  have hsym := isSymmetric_toLinearMap_of_isSelfAdjoint hH
  have hinv : ∀ x ∈ lowEnergySubspace H Δ, H.toLinearMap x ∈ lowEnergySubspace H Δ := by
    intro x hx
    exact Module.End.map_pointSpectralSubspace_le (Submodule.mem_map_of_mem hx)
  have hspec : Module.End.PointSpectrumIn H.toLinearMap (lowEnergySubspace H Δ) (Set.Iic Δ) :=
    Module.End.pointSpectrumIn_pointSpectralSubspace _ _
  have hHw : Complex.re ⟪H w, w⟫ ≤ Δ * ‖w‖ ^ 2 :=
    hsym.re_inner_apply_self_le_of_pointSpectrumIn hinv hspec hw_mem
  have hw_norm : ‖w‖ ≤ ‖v‖ := by
    simpa [w] using (lowEnergyProj H Δ).le_opNorm v |>.trans
      (mul_le_of_le_one_left (norm_nonneg v) (norm_lowEnergyProj_le_one H Δ))
  calc Complex.re ⟪A w, w⟫
      ≤ Complex.re ⟪H w, w⟫ := hle_H
    _ ≤ Δ * ‖w‖ ^ 2 := hHw
    _ ≤ Δ * ‖v‖ ^ 2 := by gcongr

end SpectralProjections

/-! ### Local Hamiltonians -/

/-- A single `k`-local self-adjoint interaction term on Hilbert space `E` with site support
`supp ⊆ V` (Section I and Supplemental Material Section I). -/
@[ext]
structure LocalTerm (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (V : Type*) where
  /-- The self-adjoint bounded operator acting on `E`. -/
  op : E →L[ℂ] E
  /-- The finite subset of sites (qubits or fermionic modes) on which `op` is supported. -/
  supp : Finset V
  /-- Hermiticity of the local interaction. -/
  isSelfAdjoint : IsSelfAdjoint op

/-- A grouped `k`-local Hamiltonian `H = \sum_{m=1}^M H_m` on a finite-dimensional complex Hilbert
space `E` with site set `V` (Section I and Supplemental Material Section I).

Each group `H_m` is a sum of `L_m \le L` mutually commuting `k`-local self-adjoint terms, every
site in `V` participates in at most `d` local terms across all groups, terms with disjoint site
supports commute (covering both qubit and even-parity fermionic Hamiltonians), and every local
term satisfies `\min_c \|h + c I\| \le J / 2` (i.e. `J \ge 2 \max_h \min_c \|h + c\|`). -/
structure LocalHamiltonian (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] [FiniteDimensional ℂ E] (V : Type*) [Fintype V] [DecidableEq V] where
  /-- Number `M` of fast-forwardable Hamiltonian groups. -/
  M : ℕ
  /-- Number `L_m` of local interaction terms in group `m`. -/
  numTerms : Fin M → ℕ
  /-- Local interaction terms indexed by group `m` and index `α`. -/
  term : (m : Fin M) → Fin (numTerms m) → LocalTerm E V
  /-- Locality bound `k` on the support size of each local term. -/
  k : ℕ
  /-- Maximum site degree `d`: each site belongs to at most `d` local interactions. -/
  d : ℕ
  /-- Upper bound `L` on the number of local terms per group (`L_m \le L`). -/
  L : ℕ
  /-- Interaction strength parameter `J \ge 2 \max_h \min_c \|h + c\|`. -/
  J : ℝ
  /-- Positivity of the locality parameter `k`. -/
  k_pos : 0 < k
  /-- Positivity of the degree bound `d`. -/
  d_pos : 0 < d
  /-- Positivity of the interaction strength `J`. -/
  J_pos : 0 < J
  /-- Each group has at most `L` local terms. -/
  numTerms_le : ∀ m, numTerms m ≤ L
  /-- Every local term is `k`-local. -/
  supp_card_le : ∀ m α, (term m α).supp.card ≤ k
  /-- Local terms with disjoint supports commute. -/
  disjoint_commute : ∀ m₁ α₁ m₂ α₂,
    Disjoint (term m₁ α₁).supp (term m₂ α₂).supp →
      Commute (term m₁ α₁).op (term m₂ α₂).op
  /-- Local terms within each group `H_m` mutually commute. -/
  commute_within_group : ∀ m α β, Commute (term m α).op (term m β).op
  /-- Each site belongs to at most `d` local terms across the entire Hamiltonian. -/
  degree_le : ∀ v : V,
    (∑ m : Fin M, (Finset.univ.filter (fun α : Fin (numTerms m) ↦
      v ∈ (term m α).supp)).card) ≤ d
  /-- Every local term has shifted norm at most `J / 2`: `J \ge 2 \max_h \min_c \|h + c\|`. -/
  shifted_norm_le : ∀ m α, ∃ c : ℝ,
    ‖(term m α).op + (c : ℂ) • (1 : E →L[ℂ] E)‖ ≤ J / 2

namespace LocalHamiltonian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `m`-th Hamiltonian group `H_m = \sum_\alpha h_{m, \alpha}`. -/
def groupOp (H : LocalHamiltonian E V) (m : Fin H.M) : E →L[ℂ] E :=
  ∑ α : Fin (H.numTerms m), (H.term m α).op

/-- The total Hamiltonian `H = \sum_{m=1}^M H_m`. -/
def totalOp (H : LocalHamiltonian E V) : E →L[ℂ] E :=
  ∑ m : Fin H.M, H.groupOp m

/-- Explicit sum formula for `groupOp`. -/
theorem groupOp_eq (H : LocalHamiltonian E V) (m : Fin H.M) :
    H.groupOp m = ∑ α : Fin (H.numTerms m), (H.term m α).op := by rfl

/-- Explicit sum formula for `totalOp`. -/
theorem totalOp_eq (H : LocalHamiltonian E V) :
    H.totalOp = ∑ m : Fin H.M, H.groupOp m := by rfl

/-- Each Hamiltonian group `H_m` is self-adjoint. -/
theorem isSelfAdjoint_groupOp (H : LocalHamiltonian E V) (m : Fin H.M) :
    IsSelfAdjoint (H.groupOp m) := by
  unfold groupOp
  exact isSelfAdjoint_finset_sum fun α _ ↦ (H.term m α).isSelfAdjoint

/-- The total Hamiltonian `H` is self-adjoint. -/
theorem isSelfAdjoint_totalOp (H : LocalHamiltonian E V) :
    IsSelfAdjoint H.totalOp := by
  unfold totalOp
  exact isSelfAdjoint_finset_sum fun m _ ↦ H.isSelfAdjoint_groupOp m

/-- Exact time evolution operator `e^{-i H s}`. -/
def timeEvolution (H : LocalHamiltonian E V) (s : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * (s : ℂ)) • H.totalOp)

/-- The exponential decay rate `\lambda = \frac{1}{2 J k d}` (Eqs. (5), (10), (21)). -/
def lambda (H : LocalHamiltonian E V) : ℝ :=
  1 / (2 * H.J * (H.k : ℝ) * (H.d : ℝ))

/-- Positivity of `\lambda = 1 / (2 J k d)`. -/
theorem lambda_pos (H : LocalHamiltonian E V) : 0 < H.lambda := by
  unfold lambda
  have hk : (0 : ℝ) < H.k := Nat.cast_pos.mpr H.k_pos
  have hd : (0 : ℝ) < H.d := Nat.cast_pos.mpr H.d_pos
  positivity [H.J_pos]

/-- The order-`n` leakage prefactor `\ell_n = L \cdot n! \cdot (J k d e)^n \cdot e J`
(Eq. (6) and Supplemental Material Eq. (20)). -/
def ell (H : LocalHamiltonian E V) (n : ℕ) : ℝ :=
  (H.L : ℝ) * (n.factorial : ℝ) * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ^ n *
    (Real.exp 1 * H.J)

/-- Nonnegativity of `\ell_n`. -/
theorem ell_nonneg (H : LocalHamiltonian E V) (n : ℕ) : 0 ≤ H.ell n := by
  unfold ell
  have hJ : 0 ≤ H.J := H.J_pos.le
  positivity

/-- Explicit exponential formula for `timeEvolution`. -/
theorem timeEvolution_eq (H : LocalHamiltonian E V) (s : ℝ) :
    H.timeEvolution s = NormedSpace.exp ((-Complex.I * (s : ℂ)) • H.totalOp) := by rfl

/-- Explicit formula for `\lambda = 1 / (2 J k d)`. -/
theorem lambda_eq (H : LocalHamiltonian E V) :
    H.lambda = 1 / (2 * H.J * (H.k : ℝ) * (H.d : ℝ)) := by rfl

/-- Explicit formula for `\ell_n`. -/
theorem ell_eq (H : LocalHamiltonian E V) (n : ℕ) :
    H.ell n = (H.L : ℝ) * (n.factorial : ℝ) * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ^ n *
      (Real.exp 1 * H.J) := by rfl

/-- The positive-semidefinite Hamiltonian group assumption (`H_m \ge 0` for all `m`;
Section I, Section II, and Supplemental Material Section V). -/
def IsPosSemidefGroups (H : LocalHamiltonian E V) : Prop :=
  ∀ m : Fin H.M, (H.groupOp m).IsPositive

/-- Characterization of `IsPosSemidefGroups`: every group operator `H_m` is positive. -/
theorem isPosSemidefGroups_iff (H : LocalHamiltonian E V) :
    H.IsPosSemidefGroups ↔ ∀ m : Fin H.M, (H.groupOp m).IsPositive := by rfl

/-- Under `IsPosSemidefGroups`, every group `H_m` has restricted norm at most `\Delta`
for `\Delta \ge 0` (Supplemental Material Section V). -/
theorem restrictedNorm_groupOp_le_of_isPositive
    (H : LocalHamiltonian E V) (hpos : H.IsPosSemidefGroups) (m : Fin H.M)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) :
    restrictedNorm H.totalOp Δ (H.groupOp m) ≤ Δ := by
  refine restrictedNorm_le_cutoff_of_isPositive_le H.isSelfAdjoint_totalOp (hpos m) ?_ hΔ
  have hsub : H.totalOp - H.groupOp m = ∑ m' ∈ Finset.univ.erase m, H.groupOp m' := by
    unfold totalOp
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
    abel
  rw [hsub]
  exact ContinuousLinearMap.isPositive_sum _ fun m' _ ↦ hpos m'

/-- The exact time evolution operator `e^{-iHs}` is unitary. -/
theorem timeEvolution_mem_unitary (H : LocalHamiltonian E V) (s : ℝ) :
    H.timeEvolution s ∈ unitary (E →L[ℂ] E) :=
  exp_neg_I_smul_mem_unitary H.isSelfAdjoint_totalOp s

/-- Composition law `e^{-iH(s+t)} = e^{-iHs} e^{-iHt}`. -/
theorem timeEvolution_add (H : LocalHamiltonian E V) (s t : ℝ) :
    H.timeEvolution (s + t) = H.timeEvolution s * H.timeEvolution t := by
  let _ : NormedAlgebra ℚ (E →L[ℂ] E) := .restrictScalars ℚ ℂ (E →L[ℂ] E)
  unfold timeEvolution
  have hcomm : Commute ((-Complex.I * (s : ℂ)) • H.totalOp)
      ((-Complex.I * (t : ℂ)) • H.totalOp) :=
    (Commute.refl H.totalOp).smul_left _ |>.smul_right _
  rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul]
  congr 2
  push_cast
  ring

/-- Powers of the exact time evolution: `(e^{-iHs})^r = e^{-i H (r s)}`. -/
theorem timeEvolution_pow (H : LocalHamiltonian E V) (s : ℝ) (r : ℕ) :
    H.timeEvolution s ^ r = H.timeEvolution ((r : ℝ) * s) := by
  induction r with
  | zero =>
    simp [timeEvolution]
  | succ r ih =>
    rw [pow_succ, ih, ← timeEvolution_add]
    congr 1
    push_cast
    ring

end LocalHamiltonian

/-! ### General Product Formulas and Nested Commutator Coefficients -/

/-- A general product formula `\mathcal{W}(s) = e^{-i a_q s H_{m_q}} \cdots e^{-i a_1 s H_{m_1}}`
with `q = numStages` fast-forwardable exponentials (Eq. (1) and Supplemental Material Eq. (11)).
Stage `0` acts first (rightmost) and stage `numStages - 1` acts last (leftmost). -/
@[ext]
structure ProductFormula (M : ℕ) where
  /-- Number `q` of exponential factors. -/
  numStages : ℕ
  /-- Hamiltonian group index `m_\nu \in \{0, \dots, M-1\}` for each stage `\nu`. -/
  idx : Fin numStages → Fin M
  /-- Real time-step weight `a_\nu \in \mathbb{R}` for each stage `\nu`. -/
  coeff : Fin numStages → ℝ

namespace ProductFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `1`-norm `A = \sum_{\nu} |a_\nu|` of the stage weights. -/
def weightNorm {M : ℕ} (W : ProductFormula M) : ℝ :=
  ∑ ν : Fin W.numStages, |W.coeff ν|

/-- Nonnegativity of `weightNorm`. -/
theorem weightNorm_nonneg {M : ℕ} (W : ProductFormula M) : 0 ≤ W.weightNorm :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- The single-stage exponential `e^{-i a_\nu s H_{m_\nu}}`. -/
def stageExp (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) : E →L[ℂ] E :=
  NormedSpace.exp ((-Complex.I * ((W.coeff ν * s : ℝ) : ℂ)) • H.groupOp (W.idx ν))

/-- Left-ordered product of exponentials for stages `j` with `k ≤ j < numStages`:
`e^{-i s_{q-1} H_{m_{q-1}}} \cdots e^{-i s_k H_{m_k}}`. -/
def suffixProd (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    ℕ → E →L[ℂ] E
  | k =>
    if h : k < W.numStages then
      suffixProd H W s (k + 1) * W.stageExp H ⟨k, h⟩ s
    else
      1
termination_by k => W.numStages - k

/-- Evaluating the product formula `\mathcal{W}(s)` (Eqs. (1), (11)):
`\mathcal{W}(s) = e^{-i s_q H_{m_q}} \cdots e^{-i s_1 H_{m_1}}`. -/
def eval (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) : E →L[ℂ] E :=
  W.suffixProd H s 0

/-- The tail unitary `V_\nu(s) = e^{-i s_q H_{m_q}} \cdots e^{-i s_{\nu+1} H_{m_{\nu+1}}}`
appearing in the derivative of `\mathcal{W}(s)` (Supplemental Material Eq. (13)). -/
def tailProd (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) : E →L[ℂ] E :=
  W.suffixProd H s (ν.val + 1)

/-- The time-dependent generator
`\mathcal{F}(s) = \sum_{\nu} a_\nu V_\nu(s) H_{m_\nu} V_\nu(s)^\dagger` satisfying
`\frac{d}{ds} \mathcal{W}(s) = -i \mathcal{F}(s) \mathcal{W}(s)`
(Supplemental Material Eqs. (12)–(13)). -/
def generator (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) : E →L[ℂ] E :=
  ∑ ν : Fin W.numStages,
    ((W.coeff ν : ℂ) • (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s)))

/-- The error operator `\mathcal{E}(s) = \mathcal{F}(s) - H` (Section III, Supplemental Material
Section III & V). -/
def errorOp (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) : E →L[ℂ] E :=
  W.generator H s - H.totalOp

/-- The interaction-picture error operator `\mathcal{E}^I(s) = e^{i H s} \mathcal{E}(s) e^{-i H s}`
(Supplemental Material Eq. (16)). -/
def interactionErrorOp (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) : E →L[ℂ] E :=
  H.timeEvolution (-s) * W.errorOp H s * H.timeEvolution s

/-- Low-energy single-step error
`\varepsilon_\Delta(s) = \|(\mathcal{W}(s) - e^{-iHs}) \Pi_{\le \Delta}\|`
(Section II Eq. (3), Supplemental Material Eq. (26)). -/
def lowEnergyError (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (Δ s : ℝ) : ℝ :=
  ‖(W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ‖

/-- Retained component of the low-energy error
`\varepsilon_<(s) = \|\Pi_{\le \Delta'} (\mathcal{W}(s) - e^{-iHs}) \Pi_{\le \Delta}\|`
(Section II Eq. (4), Supplemental Material Eq. (28)). -/
def retainedError (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (Δ Δ' s : ℝ) : ℝ :=
  ‖lowEnergyProj H.totalOp Δ' * (W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ‖

/-- Leakage of the product formula from `\Pi_{\le \Delta}` to `\Pi_{> \Delta'}`:
`\|\Pi_{> \Delta'} \mathcal{W}(s) \Pi_{\le \Delta}\|` (Section II Eqs. (4)–(5)). -/
def leakageError (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (Δ Δ' s : ℝ) : ℝ :=
  ‖highEnergyProj H.totalOp Δ' * W.eval H s * lowEnergyProj H.totalOp Δ‖

/-- Explicit formula for `weightNorm`. -/
theorem weightNorm_eq {M : ℕ} (W : ProductFormula M) :
    W.weightNorm = ∑ ν : Fin W.numStages, |W.coeff ν| := by rfl

/-- Explicit formula for `stageExp`. -/
theorem stageExp_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) :
    W.stageExp H ν s =
      NormedSpace.exp ((-Complex.I * ((W.coeff ν * s : ℝ) : ℂ)) • H.groupOp (W.idx ν)) := by rfl

/-- Explicit formula for `eval`. -/
theorem eval_eq_suffixProd (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    W.eval H s = W.suffixProd H s 0 := by rfl

/-- Explicit formula for `tailProd`. -/
theorem tailProd_eq_suffixProd (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) (s : ℝ) :
    W.tailProd H ν s = W.suffixProd H s (ν.val + 1) := by rfl

/-- Explicit formula for `generator`. -/
theorem generator_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    W.generator H s = ∑ ν : Fin W.numStages,
      ((W.coeff ν : ℂ) • (W.tailProd H ν s * H.groupOp (W.idx ν) * star (W.tailProd H ν s))) := by
  rfl

/-- Explicit formula for `errorOp`. -/
theorem errorOp_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    W.errorOp H s = W.generator H s - H.totalOp := by rfl

/-- Explicit formula for `interactionErrorOp`. -/
theorem interactionErrorOp_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    W.interactionErrorOp H s = H.timeEvolution (-s) * W.errorOp H s * H.timeEvolution s := by rfl

/-- Explicit formula for `lowEnergyError`. -/
theorem lowEnergyError_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (Δ s : ℝ) :
    W.lowEnergyError H Δ s =
      ‖(W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ‖ := by rfl

/-- Explicit formula for `retainedError`. -/
theorem retainedError_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (Δ Δ' s : ℝ) :
    W.retainedError H Δ Δ' s =
      ‖lowEnergyProj H.totalOp Δ' * (W.eval H s - H.timeEvolution s) *
        lowEnergyProj H.totalOp Δ‖ := by rfl

/-- Explicit formula for `leakageError`. -/
theorem leakageError_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (Δ Δ' s : ℝ) :
    W.leakageError H Δ Δ' s =
      ‖highEnergyProj H.totalOp Δ' * W.eval H s * lowEnergyProj H.totalOp Δ‖ := by rfl

/-- Unfolding `suffixProd` when `k < W.numStages`. -/
theorem suffixProd_lt (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ)
    {k : ℕ} (hk : k < W.numStages) :
    W.suffixProd H s k = W.suffixProd H s (k + 1) * W.stageExp H ⟨k, hk⟩ s := by
  rw [suffixProd]
  simp only [hk, ↓reduceDIte]

/-- `suffixProd` equals `1` at or past `W.numStages`. -/
theorem suffixProd_ge (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ)
    {k : ℕ} (hk : W.numStages ≤ k) :
    W.suffixProd H s k = 1 := by
  rw [suffixProd]
  simp only [not_lt.mpr hk, ↓reduceDIte]

/-- Every stage exponential is unitary. -/
theorem stageExp_mem_unitary (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (ν : Fin W.numStages) (s : ℝ) :
    W.stageExp H ν s ∈ unitary (E →L[ℂ] E) :=
  exp_neg_I_smul_mem_unitary (H.isSelfAdjoint_groupOp (W.idx ν)) (W.coeff ν * s)

/-- Every suffix product is unitary. -/
theorem suffixProd_mem_unitary (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (s : ℝ) (k : ℕ) :
    W.suffixProd H s k ∈ unitary (E →L[ℂ] E) := by
  induction hd : W.numStages - k generalizing k with
  | zero =>
    rw [suffixProd_ge H W s (Nat.sub_eq_zero_iff_le.mp hd)]
    exact one_mem _
  | succ r ih =>
    have hk : k < W.numStages := by omega
    rw [suffixProd_lt H W s hk]
    exact mul_mem (ih (k + 1) (by omega)) (W.stageExp_mem_unitary H ⟨k, hk⟩ s)

/-- The product formula `\mathcal{W}(s)` is unitary for every real `s`. -/
theorem eval_mem_unitary (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (s : ℝ) :
    W.eval H s ∈ unitary (E →L[ℂ] E) :=
  W.suffixProd_mem_unitary H s 0

/-- Each tail product `V_\nu(s)` is unitary. -/
theorem tailProd_mem_unitary (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (ν : Fin W.numStages) (s : ℝ) :
    W.tailProd H ν s ∈ unitary (E →L[ℂ] E) :=
  W.suffixProd_mem_unitary H s (ν.val + 1)

/-- At `s = 0`, every stage exponential is `1`. -/
@[simp]
theorem stageExp_zero (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (ν : Fin W.numStages) : W.stageExp H ν 0 = 1 := by
  simp [stageExp]

/-- At `s = 0`, every suffix product is `1`. -/
@[simp]
theorem suffixProd_zero (H : LocalHamiltonian E V) (W : ProductFormula H.M) (k : ℕ) :
    W.suffixProd H 0 k = 1 := by
  induction hd : W.numStages - k generalizing k with
  | zero => exact suffixProd_ge H W 0 (Nat.sub_eq_zero_iff_le.mp hd)
  | succ r ih =>
    have hk : k < W.numStages := by omega
    rw [suffixProd_lt H W 0 hk, ih (k + 1) (by omega), stageExp_zero, mul_one]

/-- At `s = 0`, `\mathcal{W}(0) = 1`. -/
@[simp]
theorem eval_zero (H : LocalHamiltonian E V) (W : ProductFormula H.M) :
    W.eval H 0 = 1 :=
  W.suffixProd_zero H 0

/-! #### Explicit nested-commutator coefficients `f` and `f^I` -/

/-- Update a family of nested-commutator coefficients `c` under conjugation by
`\exp(-i a s \mathrm{ad}_{H_{m_0}})`. For an order-`n` sequence `seq : Fin n → Fin M`, the
coefficient sums over prefix lengths `k ≤ n` where the first `k` entries of `seq` equal `m_0`. -/
def prependExpCoeff {M : ℕ} (a : ℝ) (m₀ : Fin M)
    (c : ∀ n, (Fin n → Fin M) → ℝ) (n : ℕ) (seq : Fin n → Fin M) : ℝ :=
  ∑ k : Fin (n + 1),
    if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ = m₀ then
      (a ^ k.val / (k.val.factorial : ℝ)) *
        c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)
    else
      0

/-- Nested-commutator coefficients arising from conjugating `a_\nu H_{m_\nu}` by the `r` stages
`\nu + 1, \dots, \nu + r` (applying `\exp(-i a_{\nu+1} s \mathrm{ad}_{H_{m_{\nu+1}}})` innermost
and `\exp(-i a_{\nu+r} s \mathrm{ad}_{H_{m_{\nu+r}}})` outermost). Setting `r = q - (\nu + 1)`
yields the exact expansion of `a_\nu V_\nu(s) H_{m_\nu} V_\nu(s)^\dagger`
(Supplemental Material Eq. (14)). -/
def stageConjCoeff {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages) :
    ℕ → ∀ n, (Fin n → Fin M) → ℝ
  | 0 => fun n _ ↦ if n = 0 then W.coeff ν else 0
  | r + 1 =>
    if h : ν.val + 1 + r < W.numStages then
      prependExpCoeff (W.coeff ⟨ν.val + 1 + r, h⟩) (W.idx ⟨ν.val + 1 + r, h⟩)
        (stageConjCoeff W ν r)
    else
      stageConjCoeff W ν r

/-- The coefficient `f_{(m_n, \dots, m_1), m}` of `[H_{m_n}, \dots, [H_{m_1}, H_m]\dots]` in the
nested-commutator expansion of `\mathcal{F}(s)` (Supplemental Material Eq. (15)). -/
def fCoeff {M : ℕ} (W : ProductFormula M) (n : ℕ) (seq : Fin n → Fin M) (m : Fin M) : ℝ :=
  ∑ ν : Fin W.numStages,
    if W.idx ν = m then
      W.stageConjCoeff ν (W.numStages - (ν.val + 1)) n seq
    else
      0

/-- The interaction-picture nested-commutator coefficient `f^I_{(m_N, \dots, m_1), m}` for an
order-`p` product formula (Supplemental Material Eq. (17)).
Since `\mathcal{E}_n = 0` for `n < p`, only orders `N \ge p` appear, obtained by applying
`\exp(+i s \mathrm{ad}_H) = \sum_{r \ge 0} \frac{(-1)^r}{r!} (-is)^r \mathrm{ad}_H^r` to
`\sum_{n \ge p} (-is)^n \mathcal{E}_n`. -/
def fCoeffI {M : ℕ} (W : ProductFormula M) (p : ℕ) (N : ℕ) (seq : Fin N → Fin M)
    (m : Fin M) : ℝ :=
  if hN : p ≤ N then
    ∑ r : Fin (N - p + 1),
      ((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) *
        W.fCoeff (N - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m
  else
    0

/-- At the leading order `N = p`, the interaction-picture coefficients coincide identically
with `fCoeff`: `f^I_p = f_p` (Supplemental Material Section III, p. 6). -/
theorem fCoeffI_eq_fCoeff_at_order {M : ℕ} (W : ProductFormula M) (p : ℕ)
    (seq : Fin p → Fin M) (m : Fin M) :
    W.fCoeffI p p seq m = W.fCoeff p seq m := by
  unfold fCoeffI
  simp only [le_refl, ↓reduceDIte]
  rw [Finset.sum_eq_single ⟨0, by omega⟩]
  · simp
  · intro r _ hr
    exfalso
    apply hr
    ext
    omega
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Below order `p`, `fCoeffI` vanishes identically. -/
theorem fCoeffI_eq_zero_of_lt {M : ℕ} (W : ProductFormula M) {p N : ℕ} (h : N < p)
    (seq : Fin N → Fin M) (m : Fin M) :
    W.fCoeffI p N seq m = 0 := by
  unfold fCoeffI
  simp only [not_le.mpr h, ↓reduceDIte]

/-- The order-`n` nested-commutator term in the expansion of `\mathcal{F}(s)`:
`\mathcal{F}_n = \sum_{m, m_1, \dots, m_n} f_{\{m_i\}, m} [H_{m_n}, \dots, [H_{m_1}, H_m]]`. -/
def generatorCoeff (H : LocalHamiltonian E V) (W : ProductFormula H.M) (n : ℕ) : E →L[ℂ] E :=
  ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
    ((W.fCoeff n seq m : ℂ) • nestedCommFin H.groupOp seq m)

/-- The order-`N` nested-commutator term in the expansion of `\mathcal{E}^I(s)` for an
order-`p` product formula. -/
def interactionErrorCoeff (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p N : ℕ) : E →L[ℂ] E :=
  ∑ m : Fin H.M, ∑ seq : Fin N → Fin H.M,
    ((W.fCoeffI p N seq m : ℂ) • nestedCommFin H.groupOp seq m)

/-- A product formula `W` has order `p` (`p ≥ 1`) for Hamiltonian `H` if `\mathcal{F}_0 = H` and
all lower-order error terms `\mathcal{F}_n` (`1 ≤ n < p`) vanish, so that
`\mathcal{E}(s) = \mathcal{F}(s) - H = \mathcal{O}(s^p)` and
`\mathcal{W}(s) - e^{-iHs} = \mathcal{O}(s^{p+1})`
(Section I, Section III, and Supplemental Material Section II). -/
def IsOrder (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) : Prop :=
  1 ≤ p ∧ W.generatorCoeff H 0 = H.totalOp ∧ ∀ n : ℕ, 1 ≤ n → n < p → W.generatorCoeff H n = 0

/-- Characterization of `ProductFormula.IsOrder`. -/
theorem isOrder_iff (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) :
    W.IsOrder H p ↔
      1 ≤ p ∧ W.generatorCoeff H 0 = H.totalOp ∧
        ∀ n : ℕ, 1 ≤ n → n < p → W.generatorCoeff H n = 0 := by rfl

/-- An order-`p` product formula satisfies `1 ≤ p`. -/
theorem IsOrder.one_le {H : LocalHamiltonian E V} {W : ProductFormula H.M} {p : ℕ}
    (hp : W.IsOrder H p) : 1 ≤ p := hp.1

/-- An order-`p` product formula reproduces `H` at order `0`. -/
theorem IsOrder.generatorCoeff_zero {H : LocalHamiltonian E V} {W : ProductFormula H.M} {p : ℕ}
    (hp : W.IsOrder H p) : W.generatorCoeff H 0 = H.totalOp := hp.2.1

/-- An order-`p` product formula has vanishing generator terms for `1 ≤ n < p`. -/
theorem IsOrder.generatorCoeff_eq_zero {H : LocalHamiltonian E V} {W : ProductFormula H.M} {p : ℕ}
    (hp : W.IsOrder H p) {n : ℕ} (h1 : 1 ≤ n) (hlt : n < p) :
    W.generatorCoeff H n = 0 := hp.2.2 n h1 hlt

/-- Total `L^1` weight of order-`n` coefficients `\sum_{m, \{m_i\}} |f_{\{m_i\}, m}|`. -/
def fWeightSum {M : ℕ} (W : ProductFormula M) (n : ℕ) : ℝ :=
  ∑ m : Fin M, ∑ seq : Fin n → Fin M, |W.fCoeff n seq m|

/-- Total `L^1` weight of order-`N` interaction-picture coefficients
`\sum_{m, \{m_i\}} |f^I_{\{m_i\}, m}|`. -/
def fWeightSumI {M : ℕ} (W : ProductFormula M) (p N : ℕ) : ℝ :=
  ∑ m : Fin M, ∑ seq : Fin N → Fin M, |W.fCoeffI p N seq m|

/-- Nonnegativity of `fWeightSum`. -/
theorem fWeightSum_nonneg {M : ℕ} (W : ProductFormula M) (n : ℕ) : 0 ≤ W.fWeightSum n :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Nonnegativity of `fWeightSumI`. -/
theorem fWeightSumI_nonneg {M : ℕ} (W : ProductFormula M) (p N : ℕ) : 0 ≤ W.fWeightSumI p N :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- At the leading order `N = p`, `fWeightSumI` equals `fWeightSum`. -/
theorem fWeightSumI_eq_fWeightSum_at_order {M : ℕ} (W : ProductFormula M) (p : ℕ) :
    W.fWeightSumI p p = W.fWeightSum p := by
  unfold fWeightSumI fWeightSum
  refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun seq _ ↦ ?_
  rw [fCoeffI_eq_fCoeff_at_order]

/-- The scaled leakage radius
`\lambda R^{\mathcal{W}}(s) = \sum_{n=p}^\infty \ell_n \frac{s^{n+1}}{n+1} \sum |f^I_n|`
(Supplemental Material Eq. (24)). -/
def scaledLeakageRadius (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) (s : ℝ) : ℝ :=
  ∑' n : ℕ, H.ell (p + n) * (s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) * W.fWeightSumI p (p + n)

/-- The product-formula leakage radius `R^{\mathcal{W}}(s)` (Section II Eqs. (5)–(6),
Supplemental Material Eqs. (23)–(25)). -/
def leakageRadius (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) (s : ℝ) : ℝ :=
  W.scaledLeakageRadius H p s / H.lambda

/-- Leading-order coefficient `\alpha L = \frac{\ell_p}{\lambda (p+1)} \sum |f_p|` in
`R^{\mathcal{W}}(s) = \alpha s^{p+1} L + \mathcal{O}(L s^{p+2})`
(Section II Eq. (6), Supplemental Material Eq. (25)). -/
def leadingLeakageCoeff (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) : ℝ :=
  (H.ell p / (H.lambda * ((p + 1 : ℕ) : ℝ))) * W.fWeightSum p

/-- Nonnegativity of `scaledLeakageRadius` for `s ≥ 0`. -/
theorem scaledLeakageRadius_nonneg (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ W.scaledLeakageRadius H p s := by
  unfold scaledLeakageRadius
  refine tsum_nonneg fun n ↦ ?_
  have h1 := H.ell_nonneg (p + n)
  have h2 := W.fWeightSumI_nonneg p (p + n)
  positivity

/-- Nonnegativity of `leakageRadius` for `s ≥ 0`. -/
theorem leakageRadius_nonneg (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ W.leakageRadius H p s :=
  div_nonneg (W.scaledLeakageRadius_nonneg H p hs) H.lambda_pos.le

/-- Explicit formula for `prependExpCoeff`. -/
theorem prependExpCoeff_eq {M : ℕ} (a : ℝ) (m₀ : Fin M)
    (c : ∀ n, (Fin n → Fin M) → ℝ) (n : ℕ) (seq : Fin n → Fin M) :
    prependExpCoeff a m₀ c n seq =
      ∑ k : Fin (n + 1),
        if ∀ j : Fin k.val, seq ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_of_lt_succ k.isLt)⟩ = m₀ then
          (a ^ k.val / (k.val.factorial : ℝ)) *
            c (n - k.val) (fun i ↦ seq ⟨k.val + i.val, by omega⟩)
        else
          0 := by rfl

/-- Base case of `stageConjCoeff`. -/
theorem stageConjCoeff_zero {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages)
    (n : ℕ) (seq : Fin n → Fin M) :
    W.stageConjCoeff ν 0 n seq = if n = 0 then W.coeff ν else 0 := by
  simp [stageConjCoeff]

/-- Step equation of `stageConjCoeff`. -/
theorem stageConjCoeff_succ {M : ℕ} (W : ProductFormula M) (ν : Fin W.numStages)
    (r n : ℕ) (seq : Fin n → Fin M) :
    W.stageConjCoeff ν (r + 1) n seq =
      if h : ν.val + 1 + r < W.numStages then
        prependExpCoeff (W.coeff ⟨ν.val + 1 + r, h⟩) (W.idx ⟨ν.val + 1 + r, h⟩)
          (W.stageConjCoeff ν r) n seq
      else
        W.stageConjCoeff ν r n seq := by
  simp only [stageConjCoeff]
  split_ifs <;> rfl

/-- Explicit formula for `fCoeff`. -/
theorem fCoeff_eq {M : ℕ} (W : ProductFormula M) (n : ℕ) (seq : Fin n → Fin M) (m : Fin M) :
    W.fCoeff n seq m =
      ∑ ν : Fin W.numStages,
        if W.idx ν = m then W.stageConjCoeff ν (W.numStages - (ν.val + 1)) n seq else 0 := by rfl

/-- Explicit formula for `fCoeffI`. -/
theorem fCoeffI_eq {M : ℕ} (W : ProductFormula M) (p N : ℕ) (seq : Fin N → Fin M) (m : Fin M) :
    W.fCoeffI p N seq m =
      if p ≤ N then
        ∑ r : Fin (N - p + 1),
          ((-1 : ℝ) ^ r.val / (r.val.factorial : ℝ)) *
            W.fCoeff (N - r.val) (fun i ↦ seq ⟨r.val + i.val, by omega⟩) m
      else
        0 := by rfl

/-- Explicit formula for `generatorCoeff`. -/
theorem generatorCoeff_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (n : ℕ) :
    W.generatorCoeff H n = ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
      ((W.fCoeff n seq m : ℂ) • nestedCommFin H.groupOp seq m) := by rfl

/-- Explicit formula for `interactionErrorCoeff`. -/
theorem interactionErrorCoeff_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p N : ℕ) :
    W.interactionErrorCoeff H p N = ∑ m : Fin H.M, ∑ seq : Fin N → Fin H.M,
      ((W.fCoeffI p N seq m : ℂ) • nestedCommFin H.groupOp seq m) := by rfl

/-- Explicit formula for `fWeightSum`. -/
theorem fWeightSum_eq {M : ℕ} (W : ProductFormula M) (n : ℕ) :
    W.fWeightSum n = ∑ m : Fin M, ∑ seq : Fin n → Fin M, |W.fCoeff n seq m| := by rfl

/-- Explicit formula for `fWeightSumI`. -/
theorem fWeightSumI_eq {M : ℕ} (W : ProductFormula M) (p N : ℕ) :
    W.fWeightSumI p N = ∑ m : Fin M, ∑ seq : Fin N → Fin M, |W.fCoeffI p N seq m| := by rfl

/-- Explicit formula for `scaledLeakageRadius`. -/
theorem scaledLeakageRadius_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) (s : ℝ) :
    W.scaledLeakageRadius H p s =
      ∑' n : ℕ, H.ell (p + n) * (s ^ (p + n + 1) / ((p + n + 1 : ℕ) : ℝ)) *
        W.fWeightSumI p (p + n) := by rfl

/-- Explicit formula for `leakageRadius`. -/
theorem leakageRadius_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) (s : ℝ) :
    W.leakageRadius H p s = W.scaledLeakageRadius H p s / H.lambda := by rfl

/-- Explicit formula for `leadingLeakageCoeff`. -/
theorem leadingLeakageCoeff_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (p : ℕ) :
    W.leadingLeakageCoeff H p =
      (H.ell p / (H.lambda * ((p + 1 : ℕ) : ℝ))) * W.fWeightSum p := by rfl

/-- Identity `\lambda R^{\mathcal{W}}(s) = \mathrm{scaledLeakageRadius}(s)`. -/
theorem lambda_mul_leakageRadius (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    (p : ℕ) (s : ℝ) :
    H.lambda * W.leakageRadius H p s = W.scaledLeakageRadius H p s := by
  unfold leakageRadius
  exact mul_div_cancel₀ _ H.lambda_pos.ne'

end ProductFormula

end Papers.arxiv_2402_10362

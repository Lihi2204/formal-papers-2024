module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Walter Briec, "Remarks on some Limit
   Geometric Properties related to an Idempotent and Non-Associative Algebraic Structure",
   arXiv:2401.07317, https://arxiv.org/abs/2401.07317v2. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Idempotent Symmetric Limit Operations

Formalizes the one-parameter family of field and vector-space isomorphisms induced by
$\varphi_p(\lambda) = \lambda^{2p+1}$ ($p \in \mathbb{N}$) and their pointwise limits as
$p \to \infty$: the binary operation $\boxplus$, idempotent subtraction $\boxminus$, and the
regularized $n$-ary sum $\digamma_I$ ($\bigboxplus_{i \in I} x_i$) on $\mathbb{R}$ and
$\mathbb{R}^n$ (all strictly inside `namespace Papers.arxiv_2401_07317`).

## Main declarations

* `realOddPow`, `realOddRoot`, `realOddHomeomorph`, `vecPhi`.
* `phiAdd`, `phiMul`, `phiSub`, `phiFinsetSum`, `vecPhiAdd`, `vecPhiSub`, `vecPhiFinsetSum`.
* `boxplus`, `boxminus`, `boxplus_weak_assoc`, `not_associative_boxplus`,
  `tendsto_phiAdd_boxplus`, `tendsto_phiSub_boxminus`.
* `symmCount`, `residualIndices`, `fsum`, `sum_realOddPow_eq_sum_residualIndices`,
  `tendsto_phiFinsetSum_fsum`, `phiFinsetSum_eq_zero_of_fsum_eq_zero`, `fsum_pair`, `boxplus4`,
  `tendsto_phiAdd4_boxplus4`, `fsum_fin6_example`, `mul_fsum`, `fsum_of_nonneg`,
  `fsum_of_nonpos`, `abs_fsum_le`, `fsum_erase_boxplus_mem`, `fsum_eq_fsum_boxplus_erase`.
* `vecBoxplus`, `vecBoxminus`, `vecFsum`, `prodFsum`, `vecBoxplus4`,
  `tendsto_vecPhiFinsetSum_vecFsum`, `tendsto_prodPhiFinsetSum_prodFsum`.

## Source correspondence

Section 1.1 (`\subsection{Isomorphism of vector-Space Structures in Limit}`, lines 148–298) of
`main.tex` (`arXiv:2401.07317v2`):
- `lines 149–179` (Eq. `\eqref{phip}`): `realOddPow`, `realOddRoot`, `realOddHomeomorph`, `vecPhi`,
  `phiAdd`, `phiMul`, `phiSub`, `phiFinsetSum`, `vecPhiAdd`, `vecPhiSub`, `vecPhiFinsetSum`.
- `lines 201–212` (Eq. `\eqref{base}`): `boxplus`, `tendsto_phiAdd_boxplus`, `boxplus_weak_assoc`,
  `not_associative_boxplus`.
- `lines 214–271` (Eqs. `\eqref{defxi}`, `\eqref{defrecOp}`, `\eqref{Decompos}`): `symmCount`,
  `residualIndices`, `fsum`, `sum_realOddPow_eq_sum_residualIndices`, `tendsto_phiFinsetSum_fsum`,
  `phiFinsetSum_eq_zero_of_fsum_eq_zero`, `fsum_pair`, `boxplus4`, `tendsto_phiAdd4_boxplus4`,
  `fsum_fin6_example`, `mul_fsum`, `fsum_of_nonneg`, `fsum_of_nonpos`, `abs_fsum_le`,
  `fsum_erase_boxplus_mem`, `fsum_eq_fsum_boxplus_erase`.
- `lines 274–297`: `boxminus`, `tendsto_phiSub_boxminus`, `vecBoxplus`, `vecBoxminus`, `vecFsum`,
  `prodFsum`, `vecBoxplus4`, `tendsto_vecPhiFinsetSum_vecFsum`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Papers.arxiv_2401_07317

/-! ### Odd-power homeomorphisms on `ℝ` and `Fin n → ℝ` -/

section OddPowerRoot

/-- The odd-power map `x ↦ x ^ (2 * p + 1)` on `ℝ`. -/
def realOddPow (p : ℕ) (x : ℝ) : ℝ := x ^ (2 * p + 1)
theorem realOddPow_def (p : ℕ) (x : ℝ) : realOddPow p x = x ^ (2 * p + 1) := rfl
@[simp, grind =] theorem realOddPow_zero (p : ℕ) : realOddPow p 0 = 0 := by simp [realOddPow_def]
@[simp, grind =] theorem realOddPow_one (p : ℕ) : realOddPow p 1 = 1 := by simp [realOddPow_def]
@[simp, grind =] theorem realOddPow_neg (p : ℕ) (x : ℝ) : realOddPow p (-x) = -realOddPow p x := by
  simpa [realOddPow_def] using Odd.neg_pow ⟨p, rfl⟩ x
theorem realOddPow_mul (p : ℕ) (x y : ℝ) :
    realOddPow p (x * y) = realOddPow p x * realOddPow p y := by simp [realOddPow_def, mul_pow]
@[simp, grind =] theorem realOddPow_inv (p : ℕ) (x : ℝ) :
    realOddPow p x⁻¹ = (realOddPow p x)⁻¹ := by simp [realOddPow_def, inv_pow]
theorem realOddPow_div (p : ℕ) (x y : ℝ) :
    realOddPow p (x / y) = realOddPow p x / realOddPow p y := by simp [realOddPow_def, div_pow]
theorem realOddPow_pow (p k : ℕ) (x : ℝ) :
    realOddPow p (x ^ k) = (realOddPow p x) ^ k := by
  simp only [realOddPow_def]; rw [← pow_mul, ← pow_mul, mul_comm]
@[simp, grind =] theorem abs_realOddPow (p : ℕ) (x : ℝ) :
    |realOddPow p x| = realOddPow p |x| := by simp [realOddPow_def, abs_pow]

/-- `realOddPow p` is strictly increasing on `ℝ`. -/
theorem strictMono_realOddPow (p : ℕ) : StrictMono (realOddPow p) := Odd.strictMono_pow ⟨p, rfl⟩
@[simp, grind =] theorem realOddPow_le_realOddPow_iff (p : ℕ) {x y : ℝ} :
    realOddPow p x ≤ realOddPow p y ↔ x ≤ y := (strictMono_realOddPow p).le_iff_le
@[simp, grind =] theorem realOddPow_lt_realOddPow_iff (p : ℕ) {x y : ℝ} :
    realOddPow p x < realOddPow p y ↔ x < y := (strictMono_realOddPow p).lt_iff_lt
theorem realOddPow_injective (p : ℕ) : Function.Injective (realOddPow p) :=
  (strictMono_realOddPow p).injective
@[simp, grind =] theorem realOddPow_eq_iff (p : ℕ) {x y : ℝ} :
    realOddPow p x = realOddPow p y ↔ x = y := (realOddPow_injective p).eq_iff
@[simp, grind =] theorem realOddPow_nonneg_iff (p : ℕ) {x : ℝ} :
    0 ≤ realOddPow p x ↔ 0 ≤ x := by simpa using realOddPow_le_realOddPow_iff p (x := 0) (y := x)
@[simp, grind =] theorem realOddPow_pos_iff (p : ℕ) {x : ℝ} :
    0 < realOddPow p x ↔ 0 < x := by simpa using realOddPow_lt_realOddPow_iff p (x := 0) (y := x)
@[simp, grind =] theorem realOddPow_nonpos_iff (p : ℕ) {x : ℝ} :
    realOddPow p x ≤ 0 ↔ x ≤ 0 := by simpa using realOddPow_le_realOddPow_iff p (x := x) (y := 0)
@[simp, grind =] theorem realOddPow_neg_iff (p : ℕ) {x : ℝ} :
    realOddPow p x < 0 ↔ x < 0 := by simpa using realOddPow_lt_realOddPow_iff p (x := x) (y := 0)
@[simp, grind =] theorem realOddPow_eq_zero_iff (p : ℕ) {x : ℝ} :
    realOddPow p x = 0 ↔ x = 0 := by simpa using realOddPow_eq_iff p (x := x) (y := 0)

/-- `realOddPow p` is continuous on `ℝ`. -/
theorem continuous_realOddPow (p : ℕ) : Continuous (realOddPow p) := continuous_pow (2 * p + 1)

/-- The odd, order-preserving signed `(2 * p + 1)`-th real root on `ℝ`, inverse to
`realOddPow p`. -/
noncomputable def realOddRoot (p : ℕ) (x : ℝ) : ℝ :=
  if 0 ≤ x then x ^ ((1 : ℝ) / (2 * (p : ℝ) + 1)) else -((-x) ^ ((1 : ℝ) / (2 * (p : ℝ) + 1)))
theorem realOddRoot_def (p : ℕ) (x : ℝ) : realOddRoot p x =
    if 0 ≤ x then x ^ ((1 : ℝ) / (2 * (p : ℝ) + 1)) else
      -((-x) ^ ((1 : ℝ) / (2 * (p : ℝ) + 1))) := rfl
theorem realOddRoot_of_nonneg {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    realOddRoot p x = x ^ ((1 : ℝ) / (2 * (p : ℝ) + 1)) := ite_eq_left hx
theorem realOddRoot_of_neg {p : ℕ} {x : ℝ} (hx : x < 0) :
    realOddRoot p x = -((-x) ^ ((1 : ℝ) / (2 * (p : ℝ) + 1))) := ite_eq_right (not_le_of_gt hx)
@[simp, grind =] theorem realOddRoot_zero (p : ℕ) : realOddRoot p 0 = 0 := by
  rw [realOddRoot_of_nonneg le_rfl, Real.zero_rpow (by positivity)]
theorem realOddRoot_of_nonpos {p : ℕ} {x : ℝ} (hx : x ≤ 0) :
    realOddRoot p x = -((-x) ^ ((1 : ℝ) / (2 * (p : ℝ) + 1))) :=
  hx.eq_or_lt.elim (fun h ↦ by simp [h, (by positivity : (2 * (p : ℝ) + 1) ≠ 0)])
    realOddRoot_of_neg
@[simp, grind =] theorem realOddRoot_one (p : ℕ) : realOddRoot p 1 = 1 := by simp [realOddRoot_def]
@[simp, grind =] theorem realOddRoot_neg (p : ℕ) (x : ℝ) :
    realOddRoot p (-x) = -realOddRoot p x := by
  rcases lt_trichotomy x 0 with hlt | rfl | hgt
  · rw [realOddRoot_of_neg hlt, realOddRoot_of_nonneg (by linarith), neg_neg]
  · simp
  · rw [realOddRoot_of_nonneg hgt.le, realOddRoot_of_neg (by linarith), neg_neg]

private lemma rpow_inv_odd_pow {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / (2 * (p : ℝ) + 1))) ^ (2 * p + 1) = x := by
  rw [← Real.rpow_natCast _ (2 * p + 1), ← Real.rpow_mul hx]; push_cast
  rw [one_div_mul_cancel (by positivity), Real.rpow_one]
private lemma rpow_odd_inv {p : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (2 * p + 1)) ^ ((1 : ℝ) / (2 * (p : ℝ) + 1)) = x := by
  rw [← Real.rpow_natCast x (2 * p + 1), ← Real.rpow_mul hx]; push_cast
  rw [mul_one_div_cancel (by positivity), Real.rpow_one]

@[simp, grind =] theorem realOddPow_realOddRoot (p : ℕ) (x : ℝ) :
    realOddPow p (realOddRoot p x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [realOddRoot_of_nonneg hx, realOddPow_def, rpow_inv_odd_pow hx]
  · rw [realOddRoot_of_neg hx, realOddPow_neg, realOddPow_def, rpow_inv_odd_pow (by linarith)]; ring
@[simp, grind =] theorem realOddRoot_realOddPow (p : ℕ) (x : ℝ) :
    realOddRoot p (realOddPow p x) = x := by
  rcases le_or_gt 0 x with hx | hx
  · rw [realOddRoot_of_nonneg ((realOddPow_nonneg_iff p).mpr hx), realOddPow_def, rpow_odd_inv hx]
  · rw [realOddRoot_of_neg ((realOddPow_neg_iff p).mpr hx), ← realOddPow_neg,
      realOddPow_def, rpow_odd_inv (by linarith), neg_neg]

/-- `realOddRoot p` is multiplicative on all of `ℝ`. -/
theorem realOddRoot_mul (p : ℕ) (x y : ℝ) :
    realOddRoot p (x * y) = realOddRoot p x * realOddRoot p y := by
  rw [← realOddRoot_realOddPow p (realOddRoot p x * realOddRoot p y), realOddPow_mul,
    realOddPow_realOddRoot, realOddPow_realOddRoot]
@[simp, grind =] theorem realOddRoot_inv (p : ℕ) (x : ℝ) :
    realOddRoot p x⁻¹ = (realOddRoot p x)⁻¹ := by
  rw [← realOddRoot_realOddPow p (realOddRoot p x)⁻¹, realOddPow_inv, realOddPow_realOddRoot]

/-- `realOddRoot p` commutes with division on all of `ℝ` (including `y = 0`). -/
theorem realOddRoot_div (p : ℕ) (x y : ℝ) :
    realOddRoot p (x / y) = realOddRoot p x / realOddRoot p y := by
  rw [div_eq_mul_inv, realOddRoot_mul, realOddRoot_inv, div_eq_mul_inv]
theorem realOddRoot_pow (p k : ℕ) (x : ℝ) :
    realOddRoot p (x ^ k) = (realOddRoot p x) ^ k := by
  rw [← realOddRoot_realOddPow p ((realOddRoot p x) ^ k), realOddPow_pow, realOddPow_realOddRoot]
theorem realOddRoot_sq (p : ℕ) (x : ℝ) : realOddRoot p (x ^ 2) = (realOddRoot p x) ^ 2 :=
  realOddRoot_pow p 2 x

@[simp, grind =] theorem realOddRoot_nonneg_iff (p : ℕ) {x : ℝ} : 0 ≤ realOddRoot p x ↔ 0 ≤ x := by
  rw [← realOddPow_nonneg_iff p, realOddPow_realOddRoot]
@[simp, grind =] theorem realOddRoot_pos_iff (p : ℕ) {x : ℝ} : 0 < realOddRoot p x ↔ 0 < x := by
  rw [← realOddPow_pos_iff p, realOddPow_realOddRoot]
@[simp, grind =] theorem realOddRoot_nonpos_iff (p : ℕ) {x : ℝ} : realOddRoot p x ≤ 0 ↔ x ≤ 0 := by
  rw [← realOddPow_nonpos_iff p, realOddPow_realOddRoot]
@[simp, grind =] theorem realOddRoot_neg_iff (p : ℕ) {x : ℝ} : realOddRoot p x < 0 ↔ x < 0 := by
  rw [← realOddPow_neg_iff p, realOddPow_realOddRoot]
@[simp, grind =] theorem realOddRoot_eq_zero_iff (p : ℕ) {x : ℝ} : realOddRoot p x = 0 ↔ x = 0 := by
  rw [← realOddPow_eq_iff p, realOddPow_realOddRoot, realOddPow_zero]
@[simp, grind =] theorem abs_realOddRoot (p : ℕ) (x : ℝ) :
    |realOddRoot p x| = realOddRoot p |x| := by
  rcases le_or_gt 0 x with hx | hx
  · rw [abs_of_nonneg ((realOddRoot_nonneg_iff p).mpr hx), abs_of_nonneg hx]
  · rw [abs_of_neg ((realOddRoot_neg_iff p).mpr hx), abs_of_neg hx, realOddRoot_neg]

/-- `realOddRoot p` is strictly increasing on `ℝ`. -/
theorem strictMono_realOddRoot (p : ℕ) : StrictMono (realOddRoot p) := fun _ _ hab ↦ by
  rwa [← realOddPow_lt_realOddPow_iff p, realOddPow_realOddRoot, realOddPow_realOddRoot]
@[simp, grind =] theorem realOddRoot_le_realOddRoot_iff (p : ℕ) {a b : ℝ} :
    realOddRoot p a ≤ realOddRoot p b ↔ a ≤ b := (strictMono_realOddRoot p).le_iff_le
@[simp, grind =] theorem realOddRoot_lt_realOddRoot_iff (p : ℕ) {a b : ℝ} :
    realOddRoot p a < realOddRoot p b ↔ a < b := (strictMono_realOddRoot p).lt_iff_lt
theorem realOddRoot_injective (p : ℕ) : Function.Injective (realOddRoot p) :=
  (strictMono_realOddRoot p).injective
@[simp, grind =] theorem realOddRoot_eq_iff (p : ℕ) {a b : ℝ} :
    realOddRoot p a = realOddRoot p b ↔ a = b := (realOddRoot_injective p).eq_iff
theorem realOddRoot_bijective (p : ℕ) : Function.Bijective (realOddRoot p) :=
  ⟨realOddRoot_injective p, fun y ↦ ⟨realOddPow p y, realOddRoot_realOddPow p y⟩⟩

/-- `realOddRoot p` is continuous on `ℝ`. -/
theorem continuous_realOddRoot (p : ℕ) : Continuous (realOddRoot p) := by
  have hexp : 0 ≤ (1 : ℝ) / (2 * (p : ℝ) + 1) := by positivity
  refine Continuous.if_le (continuous_id.rpow_const fun _ ↦ Or.inr hexp)
    (continuous_neg.rpow_const fun _ ↦ Or.inr hexp).neg continuous_const continuous_id
    fun x hx ↦ by simp [← hx, (by positivity : (2 * (p : ℝ) + 1)⁻¹ ≠ 0)]

/-- The odd-power homeomorphism `φ_p : ℝ ≃ₜ ℝ` given by `x ↦ x ^ (2 * p + 1)` with inverse
`realOddRoot p`. -/
noncomputable def realOddHomeomorph (p : ℕ) : ℝ ≃ₜ ℝ where
  toFun := realOddPow p
  invFun := realOddRoot p
  left_inv := realOddRoot_realOddPow p
  right_inv := realOddPow_realOddRoot p
  continuous_toFun := continuous_realOddPow p
  continuous_invFun := continuous_realOddRoot p
@[simp, grind =] theorem realOddHomeomorph_apply (p : ℕ) (x : ℝ) :
    realOddHomeomorph p x = realOddPow p x := rfl
@[simp, grind =] theorem realOddHomeomorph_symm_apply (p : ℕ) (x : ℝ) :
    (realOddHomeomorph p).symm x = realOddRoot p x := rfl

/-- The coordinatewise odd-power homeomorphism `φ_p^n : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)`. -/
noncomputable def vecPhi (p n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun x i := realOddPow p (x i)
  invFun x i := realOddRoot p (x i)
  left_inv x := funext fun i ↦ realOddRoot_realOddPow p (x i)
  right_inv x := funext fun i ↦ realOddPow_realOddRoot p (x i)
  continuous_toFun := continuous_pi fun i ↦ (continuous_realOddPow p).comp (continuous_apply i)
  continuous_invFun := continuous_pi fun i ↦ (continuous_realOddRoot p).comp (continuous_apply i)
@[simp, grind =] theorem vecPhi_apply (p n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    vecPhi p n x i = realOddPow p (x i) := rfl
@[simp, grind =] theorem vecPhi_symm_apply (p n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    (vecPhi p n).symm x i = realOddRoot p (x i) := rfl
/-- The transported scalar multiplication under `vecPhi` coincides with standard scalar
multiplication on `Fin n → ℝ`. -/
theorem vecPhi_smul (p n : ℕ) (α : ℝ) (x : Fin n → ℝ) :
    (vecPhi p n).symm (realOddPow p α • vecPhi p n x) = α • x := by ext i; simp [realOddRoot_mul]

end OddPowerRoot

/-! ### Transported `φ_p`-field and vector-space operations -/

section PhiOps

/-- The `φ_p`-indexed addition `x ⊕_p y = φ_p⁻¹(φ_p(x) + φ_p(y))` on `ℝ`. -/
noncomputable def phiAdd (p : ℕ) (x y : ℝ) : ℝ := realOddRoot p (realOddPow p x + realOddPow p y)
theorem phiAdd_def (p : ℕ) (x y : ℝ) :
    phiAdd p x y = realOddRoot p (realOddPow p x + realOddPow p y) := rfl
@[simp, grind =] theorem realOddPow_phiAdd (p : ℕ) (x y : ℝ) :
    realOddPow p (phiAdd p x y) = realOddPow p x + realOddPow p y := by
  rw [phiAdd_def, realOddPow_realOddRoot]
theorem phiAdd_comm (p : ℕ) (x y : ℝ) : phiAdd p x y = phiAdd p y x := by
  rw [phiAdd_def, add_comm, phiAdd_def]
theorem phiAdd_assoc (p : ℕ) (x y z : ℝ) : phiAdd p (phiAdd p x y) z = phiAdd p x (phiAdd p y z) :=
  realOddPow_injective p (by simp [add_assoc])
@[simp, grind =] theorem phiAdd_zero (p : ℕ) (x : ℝ) : phiAdd p x 0 = x := by simp [phiAdd_def]
@[simp, grind =] theorem zero_phiAdd (p : ℕ) (x : ℝ) : phiAdd p 0 x = x := by simp [phiAdd_def]
@[simp, grind =] theorem phiAdd_neg_self (p : ℕ) (x : ℝ) : phiAdd p x (-x) = 0 := by
  rw [phiAdd_def, realOddPow_neg, add_neg_cancel, realOddRoot_zero]
@[simp, grind =] theorem neg_phiAdd_self (p : ℕ) (x : ℝ) : phiAdd p (-x) x = 0 := by
  rw [phiAdd_comm, phiAdd_neg_self]
theorem neg_phiAdd (p : ℕ) (x y : ℝ) : -phiAdd p x y = phiAdd p (-x) (-y) := by
  apply realOddPow_injective p; simp [add_comm]
theorem mul_phiAdd (p : ℕ) (α x y : ℝ) : α * phiAdd p x y = phiAdd p (α * x) (α * y) := by
  apply realOddPow_injective p; simp only [realOddPow_mul, realOddPow_phiAdd, mul_add]
theorem abs_phiAdd_le (p : ℕ) (x y : ℝ) : |phiAdd p x y| ≤ phiAdd p |x| |y| := by
  rw [phiAdd_def, abs_realOddRoot, phiAdd_def, realOddRoot_le_realOddRoot_iff,
    ← abs_realOddPow, ← abs_realOddPow]; exact abs_add_le _ _

/-- The `φ_p`-indexed multiplication on `ℝ`, coinciding with standard multiplication. -/
def phiMul (_p : ℕ) (x y : ℝ) : ℝ := x * y
theorem phiMul_def (p : ℕ) (x y : ℝ) : phiMul p x y = x * y := rfl
theorem phiMul_eq_realOddRoot (p : ℕ) (x y : ℝ) :
    realOddRoot p (realOddPow p x * realOddPow p y) = phiMul p x y := by
  rw [← realOddPow_mul, realOddRoot_realOddPow, phiMul_def]
theorem phiMul_comm (p : ℕ) (x y : ℝ) : phiMul p x y = phiMul p y x := mul_comm x y
theorem phiMul_assoc (p : ℕ) (x y z : ℝ) : phiMul p (phiMul p x y) z = phiMul p x (phiMul p y z) :=
  mul_assoc x y z
@[simp, grind =] theorem phiMul_one (p : ℕ) (x : ℝ) : phiMul p x 1 = x := mul_one x
@[simp, grind =] theorem one_phiMul (p : ℕ) (x : ℝ) : phiMul p 1 x = x := one_mul x
theorem phiMul_inv_cancel (p : ℕ) {x : ℝ} (hx : x ≠ 0) : phiMul p x x⁻¹ = 1 :=
  mul_inv_cancel₀ hx
theorem phiMul_left_distrib (p : ℕ) (a x y : ℝ) :
    phiMul p a (phiAdd p x y) = phiAdd p (phiMul p a x) (phiMul p a y) := mul_phiAdd p a x y
theorem phiMul_right_distrib (p : ℕ) (x y a : ℝ) :
    phiMul p (phiAdd p x y) a = phiAdd p (phiMul p x a) (phiMul p y a) := by
  simp only [phiMul_def, mul_comm _ a]; exact mul_phiAdd p a x y

/-- The `φ_p`-indexed subtraction `phiSub p x y = phiAdd p x (-y)` on `ℝ`. -/
noncomputable def phiSub (p : ℕ) (x y : ℝ) : ℝ := phiAdd p x (-y)
theorem phiSub_def (p : ℕ) (x y : ℝ) : phiSub p x y = phiAdd p x (-y) := rfl
theorem phiSub_eq (p : ℕ) (x y : ℝ) :
    phiSub p x y = realOddRoot p (realOddPow p x - realOddPow p y) := by
  rw [phiSub_def, phiAdd_def, realOddPow_neg, sub_eq_add_neg]
@[simp, grind =] theorem phiSub_self (p : ℕ) (x : ℝ) : phiSub p x x = 0 := by simp [phiSub_def]
@[simp, grind =] theorem phiSub_zero (p : ℕ) (x : ℝ) : phiSub p x 0 = x := by simp [phiSub_def]
@[simp, grind =] theorem zero_phiSub (p : ℕ) (x : ℝ) : phiSub p 0 x = -x := by simp [phiSub_def]
@[simp, grind =] theorem phiSub_eq_zero_iff (p : ℕ) {x y : ℝ} : phiSub p x y = 0 ↔ x = y := by
  rw [phiSub_eq, realOddRoot_eq_zero_iff, sub_eq_zero, realOddPow_eq_iff]
theorem abs_phiSub_le (p : ℕ) (x y : ℝ) : |phiSub p x y| ≤ phiAdd p |x| |y| := by
  simpa [phiSub_def, abs_neg] using abs_phiAdd_le p x (-y)

/-- The `φ_p`-indexed finite sum `φ_p⁻¹(∑ i ∈ I, φ_p(x i))` over a finite index set `I`. -/
noncomputable def phiFinsetSum (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) : ℝ :=
  realOddRoot p (∑ i ∈ I, realOddPow p (x i))
theorem phiFinsetSum_def (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    phiFinsetSum p I x = realOddRoot p (∑ i ∈ I, realOddPow p (x i)) := rfl
@[simp, grind =] theorem realOddPow_phiFinsetSum (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    realOddPow p (phiFinsetSum p I x) = ∑ i ∈ I, realOddPow p (x i) := by
  rw [phiFinsetSum_def, realOddPow_realOddRoot]
@[simp, grind =] theorem phiFinsetSum_empty (p : ℕ) {ι : Type*} (x : ι → ℝ) :
    phiFinsetSum p (∅ : Finset ι) x = 0 := by simp [phiFinsetSum_def]
@[simp, grind =] theorem phiFinsetSum_singleton (p : ℕ) {ι : Type*} (i : ι) (x : ι → ℝ) :
    phiFinsetSum p ({i} : Finset ι) x = x i := by simp [phiFinsetSum_def]
theorem phiFinsetSum_pair (p : ℕ) {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j)
    (x : ι → ℝ) : phiFinsetSum p {i, j} x = phiAdd p (x i) (x j) := by
  rw [phiFinsetSum_def, Finset.sum_pair hij, phiAdd_def]
theorem phiFinsetSum_insert (p : ℕ) {ι : Type*} [DecidableEq ι] {I : Finset ι} {i : ι}
    (hi : i ∉ I) (x : ι → ℝ) :
    phiFinsetSum p (insert i I) x = phiAdd p (x i) (phiFinsetSum p I x) := by
  rw [phiFinsetSum_def, Finset.sum_insert hi, ← realOddPow_phiFinsetSum p I x, phiAdd_def]
theorem phiFinsetSum_fin_four (p : ℕ) (a b c d : ℝ) :
    phiFinsetSum p Finset.univ ![a, b, c, d] = phiAdd p (phiAdd p (phiAdd p a b) c) d := by
  apply realOddPow_injective p; simp [Fin.sum_univ_four, add_assoc]
theorem mul_phiFinsetSum (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) (α : ℝ) :
    α * phiFinsetSum p I x = phiFinsetSum p I (fun i ↦ α * x i) := by
  apply realOddPow_injective p; simp only [realOddPow_mul, realOddPow_phiFinsetSum, Finset.mul_sum]
theorem neg_phiFinsetSum (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    -phiFinsetSum p I x = phiFinsetSum p I (fun i ↦ -x i) := by
  simpa using mul_phiFinsetSum p I x (-1)
theorem abs_phiFinsetSum_le (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    |phiFinsetSum p I x| ≤ phiFinsetSum p I (fun i ↦ |x i|) := by
  rw [phiFinsetSum_def, abs_realOddRoot, phiFinsetSum_def, realOddRoot_le_realOddRoot_iff]
  simpa [abs_realOddPow] using Finset.abs_sum_le_sum_abs (fun i ↦ realOddPow p (x i)) I
theorem phiFinsetSum_congr (p : ℕ) {ι : Type*} {I : Finset ι} {x y : ι → ℝ}
    (h : ∀ i ∈ I, x i = y i) : phiFinsetSum p I x = phiFinsetSum p I y :=
  congrArg (realOddRoot p) (Finset.sum_congr rfl fun i hi ↦ congrArg (realOddPow p) (h i hi))

/-- Coordinatewise `φ_p`-addition on `Fin n → ℝ`. -/
noncomputable def vecPhiAdd (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ phiAdd p (x i) (y i)
theorem vecPhiAdd_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    vecPhiAdd p x y = fun i ↦ phiAdd p (x i) (y i) := rfl
@[simp, grind =] theorem vecPhiAdd_apply (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    vecPhiAdd p x y i = phiAdd p (x i) (y i) := rfl
theorem vecPhiAdd_eq_symm (p n : ℕ) (x y : Fin n → ℝ) :
    vecPhiAdd p x y = (vecPhi p n).symm (vecPhi p n x + vecPhi p n y) := by ext i; simp [phiAdd_def]
theorem vecPhi_add (p n : ℕ) (x y : Fin n → ℝ) :
    vecPhi p n (vecPhiAdd p x y) = vecPhi p n x + vecPhi p n y := by ext i; simp
theorem vecPhi_smul_eq (p n : ℕ) (α : ℝ) (x : Fin n → ℝ) :
    vecPhi p n (α • x) = realOddPow p α • vecPhi p n x := by
  ext i; simp [realOddPow_mul]
theorem vecPhiAdd_comm (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : vecPhiAdd p x y = vecPhiAdd p y x := by
  ext i; exact phiAdd_comm p (x i) (y i)
theorem vecPhiAdd_assoc (p : ℕ) {n : ℕ} (x y z : Fin n → ℝ) :
    vecPhiAdd p (vecPhiAdd p x y) z = vecPhiAdd p x (vecPhiAdd p y z) := by
  ext i; exact phiAdd_assoc p (x i) (y i) (z i)
@[simp, grind =] theorem vecPhiAdd_zero (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : vecPhiAdd p x 0 = x := by
  ext i; simp
@[simp, grind =] theorem zero_vecPhiAdd (p : ℕ) {n : ℕ} (x : Fin n → ℝ) : vecPhiAdd p 0 x = x := by
  ext i; simp
@[simp, grind =] theorem vecPhiAdd_neg_self (p : ℕ) {n : ℕ} (x : Fin n → ℝ) :
    vecPhiAdd p x (-x) = 0 := by ext i; simp
theorem smul_vecPhiAdd (p : ℕ) {n : ℕ} (α : ℝ) (x y : Fin n → ℝ) :
    α • vecPhiAdd p x y = vecPhiAdd p (α • x) (α • y) := by
  ext i; simp [mul_phiAdd]
theorem phiAdd_smul (p : ℕ) {n : ℕ} (α β : ℝ) (x : Fin n → ℝ) :
    phiAdd p α β • x = vecPhiAdd p (α • x) (β • x) := by
  ext i; simpa [phiMul_def] using phiMul_right_distrib p α β (x i)

/-- Coordinatewise `φ_p`-subtraction on `Fin n → ℝ`. -/
noncomputable def vecPhiSub (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ phiSub p (x i) (y i)
theorem vecPhiSub_def (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    vecPhiSub p x y = fun i ↦ phiSub p (x i) (y i) := rfl
@[simp, grind =] theorem vecPhiSub_apply (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    vecPhiSub p x y i = phiSub p (x i) (y i) := rfl
theorem vecPhiSub_eq_vecPhiAdd_neg (p : ℕ) {n : ℕ} (x y : Fin n → ℝ) :
    vecPhiSub p x y = vecPhiAdd p x (-y) := rfl
theorem vecPhi_sub (p n : ℕ) (x y : Fin n → ℝ) :
    vecPhi p n (vecPhiSub p x y) = vecPhi p n x - vecPhi p n y := by
  ext i; simp [phiSub_eq]

/-- Coordinatewise `φ_p`-indexed finite sum on `Fin n → ℝ`. -/
noncomputable def vecPhiFinsetSum (p : ℕ) {ι : Type*} {n : ℕ} (I : Finset ι)
    (x : ι → Fin n → ℝ) : Fin n → ℝ := fun k ↦ phiFinsetSum p I (fun i ↦ x i k)
theorem vecPhiFinsetSum_def (p : ℕ) {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ) :
    vecPhiFinsetSum p I x = fun k ↦ phiFinsetSum p I (fun i ↦ x i k) := rfl
@[simp, grind =] theorem vecPhiFinsetSum_apply (p : ℕ) {ι : Type*} {n : ℕ} (I : Finset ι)
    (x : ι → Fin n → ℝ) (k : Fin n) :
    vecPhiFinsetSum p I x k = phiFinsetSum p I (fun i ↦ x i k) := rfl
theorem vecPhiFinsetSum_eq_symm (p : ℕ) {ι : Type*} (n : ℕ) (I : Finset ι) (x : ι → Fin n → ℝ) :
    vecPhiFinsetSum p I x = (vecPhi p n).symm (∑ i ∈ I, vecPhi p n (x i)) := by
  ext k; simp [phiFinsetSum_def, Finset.sum_apply]

end PhiOps

/-! ### Binary limit operations `boxplus` and `boxminus` -/

section Boxplus

/-- The idempotent symmetric binary operation `x ⊞ y` on `ℝ`, obtained as the limit of
`phiAdd p x y` as `p → ∞`. -/
noncomputable def boxplus (x y : ℝ) : ℝ :=
  if |y| < |x| then x else if |x| < |y| then y else (x + y) / 2
theorem boxplus_def (x y : ℝ) :
    boxplus x y = if |y| < |x| then x else if |x| < |y| then y else (x + y) / 2 := rfl
theorem boxplus_of_abs_gt {x y : ℝ} (h : |y| < |x|) : boxplus x y = x := ite_eq_left h
theorem boxplus_of_abs_lt {x y : ℝ} (h : |x| < |y|) : boxplus x y = y := by
  rw [boxplus_def, ite_eq_right (not_lt_of_gt h), ite_eq_left h]
theorem boxplus_of_abs_eq {x y : ℝ} (h : |x| = |y|) : boxplus x y = (x + y) / 2 := by
  simp [boxplus_def, h]

/-- Commutativity of `boxplus`. -/
theorem boxplus_comm (x y : ℝ) : boxplus x y = boxplus y x := by
  rcases lt_trichotomy |x| |y| with h | h | h
  · rw [boxplus_of_abs_lt h, boxplus_of_abs_gt h]
  · rw [boxplus_of_abs_eq h, boxplus_of_abs_eq h.symm, add_comm]
  · rw [boxplus_of_abs_gt h, boxplus_of_abs_lt h]
@[simp, grind =] theorem boxplus_self (x : ℝ) : boxplus x x = x := by
  rw [boxplus_of_abs_eq rfl]; ring
@[simp, grind =] theorem boxplus_zero (x : ℝ) : boxplus x 0 = x :=
  (eq_or_ne x 0).elim (fun h ↦ by simp [h]) fun h ↦ boxplus_of_abs_gt (by simpa [abs_pos] using h)
@[simp, grind =] theorem zero_boxplus (x : ℝ) : boxplus 0 x = x := by
  rw [boxplus_comm, boxplus_zero]
@[simp, grind =] theorem boxplus_neg_self (x : ℝ) : boxplus x (-x) = 0 := by simp [boxplus_def]
@[simp, grind =] theorem neg_boxplus_self (x : ℝ) : boxplus (-x) x = 0 := by simp [boxplus_def]

/-- Negation distributes over `boxplus`. -/
theorem neg_boxplus (x y : ℝ) : -(boxplus x y) = boxplus (-x) (-y) := by
  rcases lt_trichotomy |x| |y| with hlt | heq | hgt
  · rw [boxplus_of_abs_lt hlt, boxplus_of_abs_lt (by simpa [abs_neg] using hlt)]
  · rw [boxplus_of_abs_eq heq, boxplus_of_abs_eq (by simpa [abs_neg] using heq)]; ring
  · rw [boxplus_of_abs_gt hgt, boxplus_of_abs_gt (by simpa [abs_neg] using hgt)]

/-- Multiplication by any real scalar `α` distributes over `boxplus`. -/
theorem mul_boxplus (α x y : ℝ) : α * boxplus x y = boxplus (α * x) (α * y) := by
  rcases eq_or_ne α 0 with rfl | hα
  · simp
  · have hα_pos : 0 < |α| := abs_pos.mpr hα
    rcases lt_trichotomy |x| |y| with hlt | heq | hgt
    · rw [boxplus_of_abs_lt hlt,
        boxplus_of_abs_lt (by simpa [abs_mul] using mul_lt_mul_of_pos_left hlt hα_pos)]
    · rw [boxplus_of_abs_eq heq, boxplus_of_abs_eq (by simp [abs_mul, heq])]; ring
    · rw [boxplus_of_abs_gt hgt,
        boxplus_of_abs_gt (by simpa [abs_mul] using mul_lt_mul_of_pos_left hgt hα_pos)]

theorem boxplus_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : boxplus x y = max x y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · rw [boxplus_of_abs_lt (by rwa [abs_of_nonneg hx, abs_of_nonneg hy]), max_eq_right hlt.le]
  · simp
  · rw [boxplus_of_abs_gt (by rwa [abs_of_nonneg hx, abs_of_nonneg hy]), max_eq_left hgt.le]
theorem boxplus_of_nonpos {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) : boxplus x y = min x y := by
  have hneg := boxplus_of_nonneg (neg_nonneg.mpr hx) (neg_nonneg.mpr hy)
  rw [← neg_boxplus, max_neg_neg] at hneg; linarith
/-- Triangle inequality `|boxplus x y| ≤ boxplus |x| |y|`. -/
theorem abs_boxplus_le (x y : ℝ) : |boxplus x y| ≤ boxplus |x| |y| := by
  rw [boxplus_of_nonneg (abs_nonneg x) (abs_nonneg y)]
  rcases lt_trichotomy |x| |y| with hlt | heq | hgt
  · rw [boxplus_of_abs_lt hlt]; exact le_max_right _ _
  · rw [boxplus_of_abs_eq heq, max_eq_left heq.symm.le, abs_div,
      abs_of_pos (two_pos : (0 : ℝ) < 2)]; linarith [abs_add_le x y]
  · rw [boxplus_of_abs_gt hgt]; exact le_max_left _ _
theorem boxplus_eq_left_of_le {a b : ℝ} (hle : |b| ≤ |a|) (hab : a + b ≠ 0) :
    boxplus a b = a :=
  hle.lt_or_eq.elim boxplus_of_abs_gt fun heq ↦
    (abs_eq_abs.mp heq.symm).elim (fun h ↦ by rw [h, boxplus_self]) fun h ↦ absurd (by linarith) hab
theorem boxplus_eq_right_of_le {a b : ℝ} (hle : |a| ≤ |b|) (hab : a + b ≠ 0) :
    boxplus a b = b := by rw [boxplus_comm]; exact boxplus_eq_left_of_le hle (by rwa [add_comm])

/-- Weak associativity of `boxplus` for mutually non-opposite triples
`x + y ≠ 0`, `y + z ≠ 0`, and `x + z ≠ 0`. -/
theorem boxplus_weak_assoc {x y z : ℝ} (hxy : x + y ≠ 0) (hyz : y + z ≠ 0) (hxz : x + z ≠ 0) :
    boxplus (boxplus x y) z = boxplus x (boxplus y z) := by
  rcases le_total |x| |y| with hxy_le | hyx_le <;> rcases le_total |y| |z| with hyz_le | hzy_le
  · rw [boxplus_eq_right_of_le hxy_le hxy, boxplus_eq_right_of_le hyz_le hyz,
      boxplus_eq_right_of_le (hxy_le.trans hyz_le) hxz]
  · rw [boxplus_eq_right_of_le hxy_le hxy, boxplus_eq_left_of_le hzy_le hyz,
      boxplus_eq_right_of_le hxy_le hxy]
  · rw [boxplus_eq_left_of_le hyx_le hxy, boxplus_eq_right_of_le hyz_le hyz]
  · rw [boxplus_eq_left_of_le hyx_le hxy, boxplus_eq_left_of_le hzy_le hyz,
      boxplus_eq_left_of_le (hzy_le.trans hyx_le) hxz, boxplus_eq_left_of_le hyx_le hxy]

/-- Counterexample showing `boxplus` is not associative without mutual non-cancellation
hypotheses: `(1 ⊞ (-1)) ⊞ (1 / 2) = 1 / 2 ≠ 0 = 1 ⊞ ((-1) ⊞ (1 / 2))`. -/
theorem not_associative_boxplus :
    ¬ (∀ x y z : ℝ, boxplus (boxplus x y) z = boxplus x (boxplus y z)) := fun h ↦ by
  have := h 1 (-1) (1 / 2); norm_num [boxplus_def] at this

/-- Idempotent subtraction `x ⊟ y = x ⊞ (-y)` on `ℝ`. -/
noncomputable def boxminus (x y : ℝ) : ℝ := boxplus x (-y)
theorem boxminus_def (x y : ℝ) : boxminus x y = boxplus x (-y) := rfl
@[simp, grind =] theorem boxminus_self (x : ℝ) : boxminus x x = 0 := by simp [boxminus_def]
@[simp, grind =] theorem boxminus_zero (x : ℝ) : boxminus x 0 = x := by simp [boxminus_def]
@[simp, grind =] theorem zero_boxminus (x : ℝ) : boxminus 0 x = -x := by simp [boxminus_def]

private lemma tendsto_odd_pow_atTop_nhds_zero {r : ℝ} (hr : |r| < 1) :
    Tendsto (fun p : ℕ ↦ r ^ (2 * p + 1)) atTop (𝓝 0) :=
  (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr).comp
    (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun _ hn ↦ by omega⟩)
private lemma tendsto_realOddRoot_one_of_tendsto_pos {u : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hu : Tendsto u atTop (𝓝 c)) : Tendsto (fun p ↦ realOddRoot p (u p)) atTop (𝓝 1) := by
  have hexp : Tendsto (fun p : ℕ ↦ (1 : ℝ) / (2 * (p : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_add tendsto_const_nhds)
  have hrpow := hu.rpow hexp (Or.inl hc.ne'); rw [Real.rpow_zero] at hrpow
  refine hrpow.congr' ?_
  filter_upwards [hu.eventually (lt_mem_nhds hc)] with p hp
  exact (realOddRoot_of_nonneg hp.le).symm
private lemma tendsto_phiAdd_of_abs_lt {x y : ℝ} (hlt : |x| < |y|) :
    Tendsto (fun p ↦ phiAdd p x y) atTop (𝓝 y) := by
  have hy0 : y ≠ 0 := fun h0 ↦ (abs_nonneg x).not_gt (by simpa [h0] using hlt)
  have hu : Tendsto (fun p ↦ 1 + (x / y) ^ (2 * p + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add
      (tendsto_odd_pow_atTop_nhds_zero (by rwa [abs_div, div_lt_one (abs_pos.mpr hy0)]))
  have hlim : Tendsto (fun p ↦ y * realOddRoot p (1 + (x / y) ^ (2 * p + 1))) atTop (𝓝 y) := by
    simpa using (tendsto_realOddRoot_one_of_tendsto_pos one_pos hu).const_mul y
  refine hlim.congr fun p ↦ ?_
  rw [phiAdd_def, show realOddPow p x + realOddPow p y =
      realOddPow p y * (1 + (x / y) ^ (2 * p + 1)) by
    rw [realOddPow_def, realOddPow_def, div_pow]; field_simp [hy0]; ring,
    realOddRoot_mul, realOddRoot_realOddPow]

/-- Convergence of the transported addition `phiAdd p x y` to `boxplus x y` as `p → ∞`. -/
theorem tendsto_phiAdd_boxplus (x y : ℝ) :
    Tendsto (fun p ↦ phiAdd p x y) atTop (𝓝 (boxplus x y)) := by
  rcases lt_trichotomy |x| |y| with hlt | heq | hgt
  · rw [boxplus_of_abs_lt hlt]; exact tendsto_phiAdd_of_abs_lt hlt
  · rcases abs_eq_abs.mp heq with rfl | rfl
    · rw [boxplus_self]
      have hlim : Tendsto (fun p ↦ x * realOddRoot p 2) atTop (𝓝 x) := by
        simpa using (tendsto_realOddRoot_one_of_tendsto_pos two_pos tendsto_const_nhds).const_mul x
      refine hlim.congr fun p ↦ ?_
      rw [phiAdd_def, ← two_mul, realOddRoot_mul, realOddRoot_realOddPow, mul_comm]
    · simp only [neg_boxplus_self, neg_phiAdd_self]; exact tendsto_const_nhds
  · rw [boxplus_of_abs_gt hgt]; simpa only [phiAdd_comm] using tendsto_phiAdd_of_abs_lt hgt

/-- Convergence of `phiSub p x y` to `boxminus x y` as `p → ∞`. -/
theorem tendsto_phiSub_boxminus (x y : ℝ) :
    Tendsto (fun p ↦ phiSub p x y) atTop (𝓝 (boxminus x y)) := tendsto_phiAdd_boxplus x (-y)

end Boxplus

/-! ### Symmetry count, residual indices, and `n`-ary limit sum -/

section Fsum

/-- Symmetry multiplicity count `ξ_I[x](a) = Card {i ∈ I | x i = a} - Card {i ∈ I | x i = -a}`
measuring signed occurrences of `a` among the `I`-indexed coordinates of `x`. -/
noncomputable def symmCount {ι : Type*} (I : Finset ι) (x : ι → ℝ) (a : ℝ) : ℤ :=
  ((@Finset.filter _ (fun i ↦ x i = a) (Classical.decPred _) I).card : ℤ) -
    ((@Finset.filter _ (fun i ↦ x i = -a) (Classical.decPred _) I).card : ℤ)
theorem symmCount_def {ι : Type*} (I : Finset ι) (x : ι → ℝ) (a : ℝ) :
    symmCount I x a = ((@Finset.filter _ (fun i ↦ x i = a) (Classical.decPred _) I).card : ℤ) -
      ((@Finset.filter _ (fun i ↦ x i = -a) (Classical.decPred _) I).card : ℤ) := rfl
@[simp, grind =] theorem symmCount_empty {ι : Type*} (x : ι → ℝ) (a : ℝ) :
    symmCount (∅ : Finset ι) x a = 0 := by simp [symmCount_def]
@[simp, grind =] theorem symmCount_zero {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    symmCount I x 0 = 0 := by simp [symmCount_def]
@[simp, grind =] theorem symmCount_neg {ι : Type*} (I : Finset ι) (x : ι → ℝ) (a : ℝ) :
    symmCount I x (-a) = -symmCount I x a := by simp [symmCount_def]
theorem symmCount_neg_fun {ι : Type*} (I : Finset ι) (x : ι → ℝ) (a : ℝ) :
    symmCount I (fun i ↦ -x i) a = -symmCount I x a := by
  have hc (b : ℝ) : (@Finset.filter _ (fun i ↦ -x i = b) (Classical.decPred _) I).card =
      (@Finset.filter _ (fun i ↦ x i = -b) (Classical.decPred _) I).card :=
    congrArg Finset.card <| Finset.filter_congr fun _ _ ↦ neg_eq_iff_eq_neg
  rw [symmCount_def, symmCount_def, hc a, hc (-a), neg_neg]; ring
theorem symmCount_congr {ι : Type*} {I : Finset ι} {x y : ι → ℝ}
    (h : ∀ i ∈ I, x i = y i) (a : ℝ) : symmCount I x a = symmCount I y a := by
  have hc (b : ℝ) : (@Finset.filter _ (fun i ↦ x i = b) (Classical.decPred _) I).card =
      (@Finset.filter _ (fun i ↦ y i = b) (Classical.decPred _) I).card :=
    congrArg Finset.card <| Finset.filter_congr fun i hi ↦ by rw [h i hi]
  rw [symmCount_def, symmCount_def, hc a, hc (-a)]
theorem symmCount_erase {ι : Type*} [DecidableEq ι] {I : Finset ι} {x : ι → ℝ} {i : ι}
    (hi : i ∈ I) (a : ℝ) : symmCount I x a =
      symmCount (I.erase i) x a + (if x i = a then 1 else 0) - (if x i = -a then 1 else 0) := by
  classical
  simp only [symmCount_def]
  have hcard (b : ℝ) : (I.filter fun j ↦ x j = b).card =
      ((I.erase i).filter fun j ↦ x j = b).card + (if x i = b then 1 else 0) := by
    nth_rw 1 [← Finset.insert_erase hi]; rw [Finset.filter_insert]
    split_ifs <;> simp [Finset.card_insert_of_notMem]
  rw [hcard a, hcard (-a)]; push_cast; ring
theorem symmCount_erase_of_abs_lt {ι : Type*} [DecidableEq ι] {I : Finset ι} {x : ι → ℝ}
    {i : ι} (hi : i ∈ I) {a : ℝ} (hlt : |x i| < |a|) :
    symmCount I x a = symmCount (I.erase i) x a := by
  rw [symmCount_erase hi, ite_eq_right (fun (h : x i = a) ↦ hlt.not_ge (h ▸ le_rfl)),
    ite_eq_right (fun (h : x i = -a) ↦ hlt.not_ge (by rw [h, abs_neg]))]; ring

/-- The residual index set `𝓙_I(x) = {j ∈ I | symmCount I x (x j) ≠ 0}` obtained by removing all
mutually cancelling pairs and zero coordinates. -/
noncomputable def residualIndices {ι : Type*} (I : Finset ι) (x : ι → ℝ) : Finset ι :=
  @Finset.filter _ (fun j ↦ symmCount I x (x j) ≠ 0) (Classical.decPred _) I
theorem residualIndices_def {ι : Type*} (I : Finset ι) (x : ι → ℝ) : residualIndices I x =
    @Finset.filter _ (fun j ↦ symmCount I x (x j) ≠ 0) (Classical.decPred _) I := rfl
@[simp, grind =] theorem mem_residualIndices {ι : Type*} {I : Finset ι} {x : ι → ℝ} {j : ι} :
    j ∈ residualIndices I x ↔ j ∈ I ∧ symmCount I x (x j) ≠ 0 := by
  rw [residualIndices_def]; exact @Finset.mem_filter _ _ (Classical.decPred _) _ _
theorem residualIndices_subset {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    residualIndices I x ⊆ I := fun _ hj ↦ (mem_residualIndices.mp hj).1
@[simp, grind =] theorem residualIndices_empty {ι : Type*} (x : ι → ℝ) :
    residualIndices (∅ : Finset ι) x = ∅ := by ext j; simp
theorem ne_zero_of_mem_residualIndices {ι : Type*} {I : Finset ι} {x : ι → ℝ} {j : ι}
    (hj : j ∈ residualIndices I x) : x j ≠ 0 := fun h0 ↦
  (mem_residualIndices.mp hj).2 (by rw [h0, symmCount_zero])

theorem symmCount_pos_exists_mem {ι : Type*} {I : Finset ι} {x : ι → ℝ} {a : ℝ}
    (h : 0 < symmCount I x a) : ∃ i ∈ residualIndices I x, x i = a := by
  classical
  simp only [symmCount_def] at h
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < (I.filter fun i ↦ x i = a).card)
  obtain ⟨hiI, rfl⟩ := Finset.mem_filter.mp hi
  exact ⟨i, mem_residualIndices.mpr ⟨hiI, h.ne'⟩, rfl⟩
theorem symmCount_pos_of_witness {ι : Type*} {I : Finset ι} {x : ι → ℝ} {c : ℝ}
    {i : ι} (hi : i ∈ I) (hxi : x i = c) (hno : ∀ j ∈ I, x j ≠ -c) : 0 < symmCount I x c := by
  rw [symmCount_def, Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hno)]
  simp only [Nat.cast_zero, sub_zero]
  exact_mod_cast Finset.card_pos.mpr
    ⟨i, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨hi, hxi⟩⟩
theorem symmCount_eq_zero_of_abs_lt_all {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    {a : ℝ} (hno : ∀ j ∈ I, |x j| < |a|) : symmCount I x a = 0 := by
  have hemp (c : ℝ) (hc : |c| = |a|) :
      (@Finset.filter _ (fun j ↦ x j = c) (Classical.decPred _) I).card = 0 :=
    Finset.card_eq_zero.mpr <| Finset.filter_eq_empty_iff.mpr fun j hj hxj ↦
      (hno j hj).not_ge (by rw [hxj, hc])
  rw [symmCount_def, hemp a rfl, hemp (-a) (abs_neg a)]; rfl
theorem sum_filter_realOddPow_pair (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ)
    {a : ℝ} (ha : a ≠ 0) (inst : DecidablePred (fun j ↦ x j = a ∨ x j = -a)) :
    ∑ j ∈ @Finset.filter _ (fun j ↦ x j = a ∨ x j = -a) inst I, realOddPow p (x j) =
      realOddPow p a * (symmCount I x a : ℝ) := by
  classical
  have hconst (v : ℝ) : ∑ j ∈ I.filter (fun j ↦ x j = v), realOddPow p (x j) =
      ((I.filter fun j ↦ x j = v).card : ℝ) * realOddPow p v := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun j hj ↦ congrArg (realOddPow p) (Finset.mem_filter.mp hj).2
  rw [congrArg (fun d ↦ @Finset.filter _ _ d I) (Subsingleton.elim _ _),
    show I.filter (fun j ↦ x j = a ∨ x j = -a) = I.filter (fun j ↦ x j = a) ∪
      I.filter (fun j ↦ x j = -a) by ext j; simp; tauto,
    Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ ha (by linarith)),
    hconst a, hconst (-a), realOddPow_neg, symmCount_def]; push_cast; ring

/-- Cancelling pairs and zeros contribute nothing to the `φ_p`-sum:
`∑ i ∈ I, realOddPow p (x i) = ∑ i ∈ residualIndices I x, realOddPow p (x i)`. -/
theorem sum_realOddPow_eq_sum_residualIndices (p : ℕ) {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    ∑ i ∈ I, realOddPow p (x i) = ∑ i ∈ residualIndices I x, realOddPow p (x i) := by
  classical
  let K := I.filter fun i ↦ ¬symmCount I x (x i) ≠ 0
  rw [residualIndices_def, congrArg (fun d ↦ @Finset.filter _ _ d I) (Subsingleton.elim _ _),
    ← Finset.sum_filter_add_sum_filter_not I (fun i ↦ symmCount I x (x i) ≠ 0)
      (fun i ↦ realOddPow p (x i))]
  suffices hzero : ∑ i ∈ K, realOddPow p (x i) = 0 by linarith
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun i ↦ |x i|) (t := K.image fun i ↦ |x i|)
    fun i hi ↦ Finset.mem_image_of_mem _ hi]
  refine Finset.sum_eq_zero fun a ha ↦ ?_; obtain ⟨i₀, hi₀K, rfl⟩ := Finset.mem_image.mp ha
  have hcnt0 : symmCount I x (x i₀) = 0 := not_not.mp (Finset.mem_filter.mp hi₀K).2
  rcases eq_or_ne (x i₀) 0 with hx0 | hxne
  · exact Finset.sum_eq_zero fun j hj ↦ by
      rw [abs_eq_zero.mp (show |x j| = 0 by simpa [hx0] using (Finset.mem_filter.mp hj).2),
        realOddPow_zero]
  · have hpos : 0 < |x i₀| := abs_pos.mpr hxne
    have hcnt_abs : symmCount I x |x i₀| = 0 := by
      rcases abs_choice (x i₀) with h | h <;> simp [h, hcnt0]
    rw [show K.filter (fun j ↦ |x j| = |x i₀|) = I.filter (fun j ↦ x j = |x i₀| ∨ x j = -|x i₀|)
        by ext j; simp only [K, Finset.mem_filter, abs_eq hpos.le, not_not]; exact
          ⟨fun ⟨⟨hjI, _⟩, h⟩ ↦ ⟨hjI, h⟩,
            fun ⟨hjI, h⟩ ↦ ⟨⟨hjI, by rcases h with h | h <;> simp [h, hcnt_abs]⟩, h⟩⟩,
      sum_filter_realOddPow_pair p I x hpos.ne', hcnt_abs]; simp

/-- The regularized `n`-ary limit sum `ϝ_I(x) = ⨆_{i ∈ 𝓙_I(x)} x_i` (when `ξ_I[x](max |x_i|) > 0`),
`⨅_{i ∈ 𝓙_I(x)} x_i` (when `< 0`), or `0` (when `𝓙_I(x) = ∅`). -/
noncomputable def fsum {ι : Type*} (I : Finset ι) (x : ι → ℝ) : ℝ :=
  let J := residualIndices I x
  if hJ : J.Nonempty then
    if 0 < symmCount I x (J.sup' hJ fun i ↦ |x i|) then J.sup' hJ x else J.inf' hJ x
  else 0
theorem fsum_def {ι : Type*} (I : Finset ι) (x : ι → ℝ) : fsum I x =
    if hJ : (residualIndices I x).Nonempty then
      if 0 < symmCount I x ((residualIndices I x).sup' hJ fun i ↦ |x i|) then
        (residualIndices I x).sup' hJ x else (residualIndices I x).inf' hJ x
    else 0 := rfl
/-- `fsum` vanishes whenever `residualIndices I x = ∅`. -/
theorem fsum_eq_zero_of_residualIndices_eq_empty {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hJ : residualIndices I x = ∅) : fsum I x = 0 := by rw [fsum_def, dite_eq_right (by simp [hJ])]
@[simp, grind =] theorem fsum_empty {ι : Type*} (x : ι → ℝ) : fsum (∅ : Finset ι) x = 0 :=
  fsum_eq_zero_of_residualIndices_eq_empty (residualIndices_empty x)
/-- Whenever `residualIndices I x` is nonempty, `symmCount` at the maximum absolute value over
`residualIndices I x` is nonzero. -/
theorem symmCount_sup'_ne_zero {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hJ : (residualIndices I x).Nonempty) :
    symmCount I x ((residualIndices I x).sup' hJ fun i ↦ |x i|) ≠ 0 := by
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun i ↦ |x i|)
  have hne : symmCount I x (x i₀) ≠ 0 := (mem_residualIndices.mp hi₀).2
  rcases abs_choice (x i₀) with h | h
  · rwa [hi₀_eq, h]
  · intro h0; apply hne; rw [← neg_neg (x i₀), ← h, symmCount_neg, ← hi₀_eq, h0, neg_zero]
/-- Explicit case-split formula for `fsum` when `residualIndices I x` is nonempty. -/
theorem fsum_eq_ite_of_residualIndices_nonempty {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hJ : (residualIndices I x).Nonempty) : fsum I x =
    if 0 < symmCount I x ((residualIndices I x).sup' hJ fun i ↦ |x i|) then
      (residualIndices I x).sup' hJ x else (residualIndices I x).inf' hJ x := by
  rw [fsum_def, dite_eq_left hJ]

theorem fsum_eq_sup'_abs_or_neg {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hJ : (residualIndices I x).Nonempty) :
    let M := (residualIndices I x).sup' hJ fun i ↦ |x i|
    0 < M ∧ ((0 < symmCount I x M ∧ fsum I x = M) ∨ (symmCount I x M < 0 ∧ fsum I x = -M)) := by
  set J := residualIndices I x; set M := J.sup' hJ fun i ↦ |x i|
  obtain ⟨i₀, hi₀, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hJ (fun i ↦ |x i|)
  have hM_pos : 0 < M := by
    dsimp only [M]; rw [hi₀_eq]; exact abs_pos.mpr (ne_zero_of_mem_residualIndices hi₀)
  refine ⟨hM_pos, ?_⟩
  rcases lt_trichotomy (symmCount I x M) 0 with hneg | hzero | hpos
  · right; refine ⟨hneg, ?_⟩
    rw [fsum_eq_ite_of_residualIndices_nonempty hJ, ite_eq_right hneg.not_gt]
    obtain ⟨j, hjJ, hj_eq⟩ := symmCount_pos_exists_mem (by rw [symmCount_neg I x M]; omega)
    exact le_antisymm ((Finset.inf'_le x hjJ).trans hj_eq.le)
      (Finset.le_inf' hJ x fun k hk ↦ (abs_le.mp (Finset.le_sup' (fun i ↦ |x i|) hk)).1)
  · exact absurd hzero (symmCount_sup'_ne_zero hJ)
  · left; refine ⟨hpos, ?_⟩
    rw [fsum_eq_ite_of_residualIndices_nonempty hJ, ite_eq_left hpos]
    obtain ⟨j, hjJ, hj_eq⟩ := symmCount_pos_exists_mem hpos
    exact le_antisymm
      (Finset.sup'_le hJ x fun k hk ↦ (abs_le.mp (Finset.le_sup' (fun i ↦ |x i|) hk)).2)
      (hj_eq.symm.le.trans (Finset.le_sup' x hjJ))
theorem abs_fsum_eq_sup' {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hJ : (residualIndices I x).Nonempty) :
    |fsum I x| = (residualIndices I x).sup' hJ fun i ↦ |x i| := by
  obtain ⟨hM_pos, ⟨_, h⟩ | ⟨_, h⟩⟩ := fsum_eq_sup'_abs_or_neg hJ <;> simp [h, abs_of_pos hM_pos]
theorem symmCount_fsum_pos {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hJ : (residualIndices I x).Nonempty) : 0 < symmCount I x (fsum I x) := by
  obtain ⟨_, ⟨hpos, h⟩ | ⟨hneg, h⟩⟩ := fsum_eq_sup'_abs_or_neg hJ
  · rwa [h]
  · rw [h, symmCount_neg]; exact neg_pos.mpr hneg
theorem fsum_eq_zero_iff_residualIndices_eq_empty {ι : Type*} {I : Finset ι} {x : ι → ℝ} :
    fsum I x = 0 ↔ residualIndices I x = ∅ :=
  ⟨fun h0 ↦ by_contra fun hne ↦ by
      have hp := symmCount_fsum_pos (Finset.nonempty_iff_ne_empty.mpr hne); simp_all,
    fsum_eq_zero_of_residualIndices_eq_empty⟩
theorem symmCount_fsum_pos_of_ne_zero {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hx : fsum I x ≠ 0) : 0 < symmCount I x (fsum I x) :=
  symmCount_fsum_pos
    (Finset.nonempty_iff_ne_empty.mpr (fsum_eq_zero_iff_residualIndices_eq_empty.not.mp hx))
theorem symmCount_eq_zero_of_abs_gt {ι : Type*} {I : Finset ι} {x : ι → ℝ} {a : ℝ}
    (h : fsum I x = 0 ∨ |fsum I x| < |a|) : symmCount I x a = 0 := by
  by_contra hne
  obtain ⟨j, hjJ, hj_abs⟩ : ∃ j ∈ residualIndices I x, |x j| = |a| := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · obtain ⟨j, hj, hj_eq⟩ := symmCount_pos_exists_mem (by rwa [symmCount_neg, neg_pos])
      exact ⟨j, hj, by simp [hj_eq]⟩
    · obtain ⟨j, hj, rfl⟩ := symmCount_pos_exists_mem hpos; exact ⟨j, hj, rfl⟩
  rcases h with h0 | hlt
  · have hp := symmCount_fsum_pos ⟨j, hjJ⟩; rw [h0, symmCount_zero] at hp; exact lt_irrefl 0 hp
  · have hle := Finset.le_sup' (fun i ↦ |x i|) hjJ
    rw [hj_abs, ← abs_fsum_eq_sup' ⟨j, hjJ⟩] at hle; exact hlt.not_ge hle
theorem eq_fsum_of_symmCount {ι : Type*} {I : Finset ι} {x : ι → ℝ} {c : ℝ}
    (hpos : 0 < symmCount I x c) (hmax : ∀ a : ℝ, |c| < |a| → symmCount I x a = 0) :
    fsum I x = c := by
  obtain ⟨j₀, hj₀J, hj₀_eq⟩ := symmCount_pos_exists_mem hpos
  have hJ : (residualIndices I x).Nonempty := ⟨j₀, hj₀J⟩
  have hsup : (residualIndices I x).sup' hJ (fun i ↦ |x i|) = |c| := le_antisymm
    (Finset.sup'_le hJ (fun i ↦ |x i|) fun k hk ↦ by_contra fun hgt ↦
      (mem_residualIndices.mp hk).2 (hmax (x k) (lt_of_not_ge hgt)))
    (hj₀_eq ▸ Finset.le_sup' (fun i ↦ |x i|) hj₀J)
  obtain ⟨_, ⟨hs_pos, hval⟩ | ⟨hs_neg, hval⟩⟩ := fsum_eq_sup'_abs_or_neg hJ <;>
    rw [hval, hsup] <;> rcases le_or_gt 0 c with hc0 | hc0
  · exact abs_of_nonneg hc0
  · rw [hsup, abs_of_neg hc0, symmCount_neg] at hs_pos; omega
  · rw [hsup, abs_of_nonneg hc0] at hs_neg; omega
  · rw [abs_of_neg hc0, neg_neg]
private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) : Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simpa only [Finset.sum_insert ha, add_zero] using
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Whenever `fsum I x = 0`, `phiFinsetSum p I x = 0` for every `p : ℕ`. -/
theorem phiFinsetSum_eq_zero_of_fsum_eq_zero {ι : Type*} {I : Finset ι} {x : ι → ℝ}
    (hx : fsum I x = 0) (p : ℕ) : phiFinsetSum p I x = 0 := by
  have hJ : residualIndices I x = ∅ := fsum_eq_zero_iff_residualIndices_eq_empty.mp hx
  rw [phiFinsetSum_def, sum_realOddPow_eq_sum_residualIndices, hJ, Finset.sum_empty,
    realOddRoot_zero]

/-- Convergence of the `φ_p`-finite sum `phiFinsetSum p I x` to `fsum I x` as `p → ∞`. -/
theorem tendsto_phiFinsetSum_fsum {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    Tendsto (fun p ↦ phiFinsetSum p I x) atTop (𝓝 (fsum I x)) := by
  classical
  by_cases hJ : (residualIndices I x).Nonempty
  · set J := residualIndices I x; set z := fsum I x; set M := J.sup' hJ fun i ↦ |x i|
    have hcz_pos : 0 < symmCount I x z := symmCount_fsum_pos hJ
    have hz_ne : z ≠ 0 := fun h0 ↦ absurd (h0 ▸ hcz_pos) (by simp)
    have hM_eq : |z| = M := abs_fsum_eq_sup' hJ
    have hM_pos : 0 < M := hM_eq ▸ abs_pos.mpr hz_ne
    let Jtop := J.filter fun j ↦ |x j| = M; let Jrem := J.filter fun j ↦ |x j| < M
    have hpart : J = Jtop ∪ Jrem := by
      ext j; simp only [Jtop, Jrem, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hj ↦ (Finset.le_sup' (fun i ↦ |x i|) hj).eq_or_lt.elim
        (fun h ↦ Or.inl ⟨hj, h⟩) (fun h ↦ Or.inr ⟨hj, h⟩), fun h ↦ h.elim (·.1) (·.1)⟩
    have htop_sum (p : ℕ) :
        ∑ j ∈ Jtop, realOddPow p (x j) = realOddPow p z * (symmCount I x z : ℝ) := by
      rw [show Jtop = I.filter (fun j ↦ x j = z ∨ x j = -z) by
          ext j; simp only [Jtop, Finset.mem_filter, J, mem_residualIndices]
          exact ⟨fun ⟨⟨hjI, _⟩, hj_abs⟩ ↦ ⟨hjI, abs_eq_abs.mp (hj_abs.trans hM_eq.symm)⟩,
            fun ⟨hjI, hj_eq⟩ ↦ hj_eq.elim
              (fun h ↦ ⟨⟨hjI, by simp [h, hcz_pos.ne']⟩, by simp [h, hM_eq]⟩)
              (fun h ↦ ⟨⟨hjI, by rw [h, symmCount_neg]; omega⟩, by rw [h, abs_neg, hM_eq]⟩)⟩,
        sum_filter_realOddPow_pair p I x hz_ne]
    have hrem_sum (p : ℕ) : ∑ j ∈ Jrem, realOddPow p (x j) =
        realOddPow p z * ∑ j ∈ Jrem, (x j / z) ^ (2 * p + 1) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← realOddPow_def, ← realOddPow_mul, mul_div_cancel₀ _ hz_ne]
    have hu : Tendsto (fun p : ℕ ↦ (symmCount I x z : ℝ) +
        ∑ j ∈ Jrem, (x j / z) ^ (2 * p + 1)) atTop (𝓝 (symmCount I x z : ℝ)) := by
      simpa using tendsto_const_nhds.add (tendsto_finset_sum_zero Jrem fun j hj ↦
        tendsto_odd_pow_atTop_nhds_zero
          (by rw [abs_div, hM_eq, div_lt_one hM_pos]; exact (Finset.mem_filter.mp hj).2))
    refine (by simpa using
      (tendsto_realOddRoot_one_of_tendsto_pos (by exact_mod_cast hcz_pos) hu).const_mul z :
        Tendsto (fun p ↦ z * realOddRoot p ((symmCount I x z : ℝ) +
          ∑ j ∈ Jrem, (x j / z) ^ (2 * p + 1))) atTop (𝓝 z)).congr fun p ↦ ?_
    rw [phiFinsetSum_def, sum_realOddPow_eq_sum_residualIndices,
      show residualIndices I x = J from rfl, hpart,
      Finset.sum_union (Finset.disjoint_filter.mpr fun j _ h1 h2 ↦ by linarith),
      htop_sum p, hrem_sum p, ← mul_add, realOddRoot_mul, realOddRoot_realOddPow]
  · have hz : fsum I x = 0 :=
      fsum_eq_zero_of_residualIndices_eq_empty (Finset.not_nonempty_iff_eq_empty.mp hJ)
    simp [hz, phiFinsetSum_eq_zero_of_fsum_eq_zero hz]

theorem fsum_congr {ι : Type*} {I : Finset ι} {x y : ι → ℝ} (h : ∀ i ∈ I, x i = y i) :
    fsum I x = fsum I y := tendsto_nhds_unique (tendsto_phiFinsetSum_fsum I x)
  ((tendsto_phiFinsetSum_fsum I y).congr fun p ↦ (phiFinsetSum_congr p h).symm)
@[simp, grind =] theorem fsum_singleton {ι : Type*} (i : ι) (x : ι → ℝ) :
    fsum ({i} : Finset ι) x = x i :=
  tendsto_nhds_unique (tendsto_phiFinsetSum_fsum ({i} : Finset ι) x) (by simp)
/-- Binary specialization: `fsum {i, j} x = boxplus (x i) (x j)` for distinct `i ≠ j`. -/
theorem fsum_pair {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) (x : ι → ℝ) :
    fsum {i, j} x = boxplus (x i) (x j) :=
  tendsto_nhds_unique (tendsto_phiFinsetSum_fsum {i, j} x)
    (by simpa only [phiFinsetSum_pair _ hij] using tendsto_phiAdd_boxplus (x i) (x j))
/-- Four-term limit sum `boxplus4 a b c d = fsum Finset.univ ![a, b, c, d]`. -/
noncomputable def boxplus4 (a b c d : ℝ) : ℝ := fsum Finset.univ ![a, b, c, d]
theorem boxplus4_def (a b c d : ℝ) : boxplus4 a b c d = fsum Finset.univ ![a, b, c, d] := rfl
/-- Convergence of the iterated 4-term `φ_p`-sum to `boxplus4`. -/
theorem tendsto_phiAdd4_boxplus4 (a b c d : ℝ) :
    Tendsto (fun p ↦ phiAdd p (phiAdd p (phiAdd p a b) c) d) atTop (𝓝 (boxplus4 a b c d)) := by
  simpa only [phiFinsetSum_fin_four, boxplus4_def] using
    tendsto_phiFinsetSum_fsum Finset.univ ![a, b, c, d]
/-- Concrete 6-coordinate example from the paper: `fsum Finset.univ ![-3, -2, 3, 3, 1, -3] = -2`. -/
theorem fsum_fin6_example : fsum Finset.univ (![-3, -2, 3, 3, 1, -3] : Fin 6 → ℝ) = -2 := by
  refine tendsto_nhds_unique (tendsto_phiFinsetSum_fsum _ _) ?_
  have hsum (p : ℕ) : phiFinsetSum p Finset.univ (![-3, -2, 3, 3, 1, -3] : Fin 6 → ℝ) =
      phiAdd p (-2) 1 := by
    rw [phiFinsetSum_def, Fin.sum_univ_six, phiAdd_def]; congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, realOddPow_neg]; ring
  simpa [hsum, boxplus_of_abs_gt (by norm_num : |(1 : ℝ)| < |(-2 : ℝ)|)] using
    tendsto_phiAdd_boxplus (-2) 1

/-- Property `(i)`: homogeneity `α * fsum I x = fsum I (fun i ↦ α * x i)` for all `α : ℝ`. -/
theorem mul_fsum {ι : Type*} (I : Finset ι) (x : ι → ℝ) (α : ℝ) :
    α * fsum I x = fsum I (fun i ↦ α * x i) := by
  refine tendsto_nhds_unique ((tendsto_phiFinsetSum_fsum I x).const_mul α) ?_
  simpa only [mul_phiFinsetSum] using tendsto_phiFinsetSum_fsum I (fun i ↦ α * x i)
theorem neg_fsum {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    -fsum I x = fsum I (fun i ↦ -x i) := by simpa using mul_fsum I x (-1)

/-- Property `(ii)` (nonnegative orthant): for nonempty `I`, if `0 ≤ x i` for all `i ∈ I`,
then `fsum I x = I.sup' hI x`. -/
theorem fsum_of_nonneg {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ I, 0 ≤ x i) : fsum I x = I.sup' hI x := by
  obtain ⟨i₀, hi₀I, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hI x
  rcases ((hx i₀ hi₀I).trans hi₀_eq.symm.le).eq_or_lt with hM0 | hMpos
  · rw [← hM0]; exact fsum_eq_zero_of_residualIndices_eq_empty
      (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ne_zero_of_mem_residualIndices hj (by
        have hjI := residualIndices_subset I x hj
        linarith [Finset.le_sup' x hjI, hx j hjI]))
  · exact eq_fsum_of_symmCount (symmCount_pos_of_witness hi₀I hi₀_eq.symm fun i hi _ ↦ by
        linarith [hx i hi]) fun a ha ↦ symmCount_eq_zero_of_abs_lt_all fun j hj ↦ by
      rw [abs_of_nonneg (hx j hj)]; linarith [abs_of_pos hMpos, Finset.le_sup' x hj]

/-- Property `(ii)` (nonpositive orthant): for nonempty `I`, if `x i ≤ 0` for all `i ∈ I`,
then `fsum I x = I.inf' hI x`. -/
theorem fsum_of_nonpos {ι : Type*} {I : Finset ι} (hI : I.Nonempty) {x : ι → ℝ}
    (hx : ∀ i ∈ I, x i ≤ 0) : fsum I x = I.inf' hI x := by
  have hneg := fsum_of_nonneg hI fun i hi ↦ neg_nonneg.mpr (hx i hi); rw [← neg_fsum] at hneg
  linarith [le_antisymm
    (Finset.sup'_le hI (fun i ↦ -x i) fun i hi ↦ neg_le_neg (Finset.inf'_le x hi))
    (neg_le.mp (Finset.le_inf' hI x fun i hi ↦ neg_le.mp (Finset.le_sup' (fun j ↦ -x j) hi)))]

/-- Property `(iii)`: triangle inequality `|fsum I x| ≤ fsum I (fun i ↦ |x i|)`. -/
theorem abs_fsum_le {ι : Type*} (I : Finset ι) (x : ι → ℝ) :
    |fsum I x| ≤ fsum I (fun i ↦ |x i|) :=
  le_of_tendsto_of_tendsto (tendsto_phiFinsetSum_fsum I x).abs
    (tendsto_phiFinsetSum_fsum I (fun i ↦ |x i|))
    (Eventually.of_forall fun p ↦ abs_phiFinsetSum_le p I x)
/-- For nonzero `a`, `boxplus a b = 0 ↔ b = -a`. -/
theorem boxplus_eq_zero_iff_of_ne_zero {a b : ℝ} (ha : a ≠ 0) : boxplus a b = 0 ↔ b = -a := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ by rw [h, boxplus_neg_self]⟩
  rcases lt_trichotomy |a| |b| with hlt | heq | hgt
  · rw [boxplus_of_abs_lt hlt] at h0; rw [h0, abs_zero] at hlt; linarith [abs_nonneg a]
  · rw [boxplus_of_abs_eq heq] at h0; linarith
  · rw [boxplus_of_abs_gt hgt] at h0; exact absurd h0 ha
theorem boxplus_eq_zero_iff {a b : ℝ} : boxplus a b = 0 ↔ b = -a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact boxplus_eq_zero_iff_of_ne_zero ha
theorem boxminus_eq_zero_iff {a b : ℝ} : boxminus a b = 0 ↔ a = b := by
  rw [boxminus_def, boxplus_eq_zero_iff, neg_eq_iff_eq_neg, neg_neg, eq_comm]
theorem abs_boxminus_eq_max_of_ne {x y : ℝ} (h : x ≠ y) : |boxminus x y| = max |x| |y| := by
  rcases lt_trichotomy |x| |y| with hlt | heq | hgt
  · rw [boxminus_def, boxplus_of_abs_lt (by simpa [abs_neg] using hlt), abs_neg,
      max_eq_right hlt.le]
  · rcases abs_eq_abs.mp heq with hxy | hxy
    · exact absurd hxy h
    · rw [boxminus_def, hxy, boxplus_self, abs_neg, max_self]
  · rw [boxminus_def, boxplus_of_abs_gt (by simpa [abs_neg] using hgt), max_eq_left hgt.le]
theorem abs_boxminus_le (x y : ℝ) : |boxminus x y| ≤ max |x| |y| := by
  rw [boxminus_def, ← boxplus_of_nonneg (abs_nonneg x) (abs_nonneg y)]
  simpa [abs_neg] using abs_boxplus_le x (-y)
theorem fsum_subset_zero {ι : Type*} {J I : Finset ι} (hJI : J ⊆ I) {x : ι → ℝ}
    (hx : ∀ i ∈ I, i ∉ J → x i = 0) : fsum I x = fsum J x := by
  refine tendsto_nhds_unique (tendsto_phiFinsetSum_fsum I x) ?_
  have hsum (p : ℕ) : phiFinsetSum p I x = phiFinsetSum p J x := by
    rw [phiFinsetSum_def, phiFinsetSum_def, Finset.sum_subset hJI]
    intro i hi hni; rw [hx i hi hni, realOddPow_zero]
  simpa only [hsum] using tendsto_phiFinsetSum_fsum J x
theorem eq_fsum_of_erase_le {ι : Type*} [DecidableEq ι] {I : Finset ι} {x : ι → ℝ}
    {i : ι} (hi : i ∈ I) {c : ℝ} (hxi : |x i| ≤ |c|) (hy : |fsum (I.erase i) x| ≤ |c|)
    (hpos : 0 < symmCount I x c) : fsum I x = c :=
  eq_fsum_of_symmCount hpos fun a ha ↦ by
    rw [symmCount_erase_of_abs_lt hi (hxi.trans_lt ha),
      symmCount_eq_zero_of_abs_gt (Or.inr (hy.trans_lt ha))]

/-- Property `(iv)`, first part: for `i ∈ I`, removing `i` and recombining with `x i` via
`boxplus` yields either `0` or `fsum I x`. -/
theorem fsum_erase_boxplus_mem {ι : Type*} [DecidableEq ι] {I : Finset ι} {x : ι → ℝ} {i : ι}
    (hi : i ∈ I) :
    boxplus (x i) (fsum (I.erase i) x) = 0 ∨ boxplus (x i) (fsum (I.erase i) x) = fsum I x := by
  set y := fsum (I.erase i) x
  rcases eq_or_ne (x i) 0 with hxi0 | hxi_ne
  · right; rw [hxi0, zero_boxplus]
    exact tendsto_nhds_unique (tendsto_phiFinsetSum_fsum (I.erase i) x) <| by
      simpa only [phiFinsetSum_def, ← Finset.add_sum_erase I _ hi, hxi0, realOddPow_zero,
        zero_add] using tendsto_phiFinsetSum_fsum I x
  · rcases lt_trichotomy |y| |x i| with hlt | heq | hgt
    · right; rw [boxplus_of_abs_gt hlt]; refine (eq_fsum_of_erase_le hi le_rfl hlt.le ?_).symm
      rw [symmCount_erase hi, symmCount_eq_zero_of_abs_gt (Or.inr hlt), ite_eq_left rfl,
        ite_eq_right (fun h ↦ hxi_ne (by linarith))]; norm_num
    · rcases abs_eq_abs.mp heq.symm with hxy | hxy
      · right; have hy_ne : y ≠ 0 := by rwa [← hxy]
        rw [boxplus_of_abs_eq heq.symm, hxy, add_self_div_two]
        refine (eq_fsum_of_erase_le (c := y) hi (hxy ▸ le_rfl) le_rfl ?_).symm
        have hy_pos : 0 < symmCount (I.erase i) x y := symmCount_fsum_pos_of_ne_zero hy_ne
        rw [symmCount_erase hi, ite_eq_left hxy, ite_eq_right (fun h ↦ hy_ne (by linarith))]; omega
      · left; rw [boxplus_of_abs_eq heq.symm, hxy]; ring
    · right; rw [boxplus_of_abs_lt hgt]; refine (eq_fsum_of_erase_le hi hgt.le le_rfl ?_).symm
      rw [symmCount_erase_of_abs_lt hi hgt]
      have hy_ne : y ≠ 0 := fun h0 ↦ (abs_nonneg (x i)).not_gt (by simpa [h0] using hgt)
      exact symmCount_fsum_pos_of_ne_zero hy_ne

/-- Property `(iv)`, second part: recursive decomposition
`fsum I x = fsum I (fun i ↦ boxplus (x i) (fsum (I.erase i) x))`. -/
theorem fsum_eq_fsum_boxplus_erase {ι : Type*} [DecidableEq ι] (I : Finset ι) (x : ι → ℝ) :
    fsum I x = fsum I (fun i ↦ boxplus (x i) (fsum (I.erase i) x)) := by
  let b : ι → ℝ := fun i ↦ boxplus (x i) (fsum (I.erase i) x); set z := fsum I x
  have hb_mem : ∀ i ∈ I, b i = 0 ∨ b i = z := fun i hi ↦ fsum_erase_boxplus_mem hi
  rcases eq_or_ne z 0 with hz0 | hz_ne
  · rw [hz0]; symm; exact fsum_eq_zero_of_residualIndices_eq_empty
      (Finset.eq_empty_iff_forall_notMem.mpr fun j hj ↦ ne_zero_of_mem_residualIndices hj
        ((hb_mem j (residualIndices_subset I b hj)).elim id (·.trans hz0)))
  · obtain ⟨i₀, hi₀J, hi₀_eq⟩ := symmCount_pos_exists_mem (symmCount_fsum_pos_of_ne_zero hz_ne)
    have hi₀I := residualIndices_subset I x hi₀J
    have hbi₀ : b i₀ = z := (hb_mem i₀ hi₀I).resolve_left fun h0 ↦ by
      have hy_neg : fsum (I.erase i₀) x = -z := (boxplus_eq_zero_iff_of_ne_zero hz_ne).mp
        (by dsimp only [b] at h0; rwa [hi₀_eq] at h0)
      have hy_pos : 0 < symmCount (I.erase i₀) x (-z) := by
        rw [← hy_neg]
        exact symmCount_fsum_pos_of_ne_zero (by rw [hy_neg, neg_ne_zero]; exact hz_ne)
      have hz_pos : 0 < symmCount I x z := symmCount_fsum_pos_of_ne_zero hz_ne
      rw [symmCount_erase hi₀I, hi₀_eq, ite_eq_left rfl,
        ite_eq_right (fun h ↦ hz_ne (by linarith))] at hz_pos
      rw [symmCount_neg] at hy_pos; omega
    symm; refine eq_fsum_of_symmCount (symmCount_pos_of_witness hi₀I hbi₀ fun i hi _ ↦
        (hb_mem i hi).elim (fun h0 ↦ hz_ne (by linarith)) fun hz ↦ hz_ne (by linarith))
      fun a ha ↦ symmCount_eq_zero_of_abs_lt_all fun j hj ↦ by
        rcases hb_mem j hj with h0 | hz <;> change |b j| < |a|
        · rw [h0, abs_zero]; exact (abs_nonneg z).trans_lt ha
        · rwa [hz]

end Fsum

/-! ### Coordinatewise limit operations on `Fin n → ℝ` -/

section VectorLimitOps

/-- Coordinatewise `boxplus` on `Fin n → ℝ`. -/
noncomputable def vecBoxplus {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i ↦ boxplus (x i) (y i)
theorem vecBoxplus_def {n : ℕ} (x y : Fin n → ℝ) :
    vecBoxplus x y = fun i ↦ boxplus (x i) (y i) := rfl
@[simp, grind =] theorem vecBoxplus_apply {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    vecBoxplus x y i = boxplus (x i) (y i) := rfl
/-- Coordinatewise convergence of `vecPhiAdd` to `vecBoxplus`. -/
theorem tendsto_vecPhiAdd_vecBoxplus {n : ℕ} (x y : Fin n → ℝ) :
    Tendsto (fun p ↦ vecPhiAdd p x y) atTop (𝓝 (vecBoxplus x y)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_phiAdd_boxplus (x i) (y i)
/-- Coordinatewise `boxminus` on `Fin n → ℝ`. -/
noncomputable def vecBoxminus {n : ℕ} (x y : Fin n → ℝ) : Fin n → ℝ := fun i ↦ boxminus (x i) (y i)
theorem vecBoxminus_def {n : ℕ} (x y : Fin n → ℝ) :
    vecBoxminus x y = fun i ↦ boxminus (x i) (y i) := rfl
@[simp, grind =] theorem vecBoxminus_apply {n : ℕ} (x y : Fin n → ℝ) (i : Fin n) :
    vecBoxminus x y i = boxminus (x i) (y i) := rfl
theorem vecBoxminus_eq_vecBoxplus_neg {n : ℕ} (x y : Fin n → ℝ) :
    vecBoxminus x y = vecBoxplus x (-y) := rfl
/-- Coordinatewise convergence of `vecPhiSub` to `vecBoxminus`. -/
theorem tendsto_vecPhiSub_vecBoxminus {n : ℕ} (x y : Fin n → ℝ) :
    Tendsto (fun p ↦ vecPhiSub p x y) atTop (𝓝 (vecBoxminus x y)) :=
  tendsto_pi_nhds.mpr fun i ↦ tendsto_phiSub_boxminus (x i) (y i)
/-- Coordinatewise `n`-ary limit sum `fsum` on `Fin n → ℝ`. -/
noncomputable def vecFsum {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ) : Fin n → ℝ :=
  fun k ↦ fsum I (fun i ↦ x i k)
theorem vecFsum_def {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ) :
    vecFsum I x = fun k ↦ fsum I (fun i ↦ x i k) := rfl
@[simp, grind =] theorem vecFsum_apply {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ)
    (k : Fin n) : vecFsum I x k = fsum I (fun i ↦ x i k) := rfl
/-- Coordinatewise convergence of `vecPhiFinsetSum` to `vecFsum`. -/
theorem tendsto_vecPhiFinsetSum_vecFsum {ι : Type*} {n : ℕ} (I : Finset ι) (x : ι → Fin n → ℝ) :
    Tendsto (fun p ↦ vecPhiFinsetSum p I x) atTop (𝓝 (vecFsum I x)) :=
  tendsto_pi_nhds.mpr fun k ↦ tendsto_phiFinsetSum_fsum I (fun i ↦ x i k)
/-- Nested product-indexed limit sum over `Fintype.piFinset I`. -/
noncomputable def prodFsum {m : ℕ} {ι : Fin m → Type*}
    (I : ∀ k, Finset (ι k)) (z : (∀ k, ι k) → ℝ) : ℝ :=
  fsum (Fintype.piFinset I) z
theorem prodFsum_def {m : ℕ} {ι : Fin m → Type*}
    (I : ∀ k, Finset (ι k)) (z : (∀ k, ι k) → ℝ) :
    prodFsum I z = fsum (Fintype.piFinset I) z := rfl
/-- Convergence of the `φ_p`-product sum to `prodFsum`. -/
theorem tendsto_prodPhiFinsetSum_prodFsum {m : ℕ} {ι : Fin m → Type*}
    (I : ∀ k, Finset (ι k)) (z : (∀ k, ι k) → ℝ) :
    Tendsto (fun p ↦ phiFinsetSum p (Fintype.piFinset I) z) atTop (𝓝 (prodFsum I z)) :=
  tendsto_phiFinsetSum_fsum (Fintype.piFinset I) z
/-- Coordinatewise 4-term limit sum on `Fin n → ℝ`. -/
noncomputable def vecBoxplus4 {n : ℕ} (a b c d : Fin n → ℝ) : Fin n → ℝ :=
  vecFsum Finset.univ ![a, b, c, d]
theorem vecBoxplus4_def {n : ℕ} (a b c d : Fin n → ℝ) :
    vecBoxplus4 a b c d = vecFsum Finset.univ ![a, b, c, d] := rfl
@[simp, grind =] theorem vecBoxplus4_apply {n : ℕ} (a b c d : Fin n → ℝ) (i : Fin n) :
    vecBoxplus4 a b c d i = boxplus4 (a i) (b i) (c i) (d i) :=
  fsum_congr fun j _ ↦ by fin_cases j <;> rfl
/-- Coordinatewise convergence of iterated 4-term `vecPhiAdd` to `vecBoxplus4`. -/
theorem tendsto_vecPhiAdd4_vecBoxplus4 {n : ℕ} (a b c d : Fin n → ℝ) :
    Tendsto (fun p ↦ vecPhiAdd p (vecPhiAdd p (vecPhiAdd p a b) c) d) atTop
      (𝓝 (vecBoxplus4 a b c d)) :=
  tendsto_pi_nhds.mpr fun i ↦ by simpa using tendsto_phiAdd4_boxplus4 (a i) (b i) (c i) (d i)

end VectorLimitOps

end Papers.arxiv_2401_07317

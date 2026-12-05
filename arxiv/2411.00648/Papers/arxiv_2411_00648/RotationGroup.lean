module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Busenhart, "Maximal Circular Point
   Sets over Arbitrary Fields and an Application to Cryptography", arXiv:2411.00648 (v1),
   https://arxiv.org/abs/2411.00648v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Papers.arxiv_2411_00648.Basic

import PaperLib.NumberTheory.Zsqrtd.GaussianValuation
import Mathlib.NumberTheory.SumTwoSquares

/-!
# Rotation Groups on Circles, Rational Acyclicity, and Diffie–Hellman Key Exchange

Formalization of Sections 4.1 (up to rational acyclicity) and 4.2 of Chris Busenhart,
*Maximal Circular Point Sets over Arbitrary Fields and an Application to Cryptography*
(`arXiv:2411.00648v1`).

## Main declarations

- **Rotation product and group structure**: `FieldPlane.rotMul`, `FieldPlane.rotOne`,
  `FieldPlane.rotInv`, `FieldPlane.rotPow`, `FieldPlane.rotMul_mem_circle`,
  `FieldPlane.rotOne_mem_circle`, `FieldPlane.rotInv_mem_circle`, `FieldPlane.rotPow_mem_circle`,
  `FieldPlane.rotMul_assoc`, `FieldPlane.rotMul_comm`, `FieldPlane.rotOne_rotMul`,
  `FieldPlane.rotMul_rotInv`, `FieldPlane.circleCommGroup`, `FieldPlane.instCommGroupCircle`,
  `FieldPlane.coe_pow_circleCommGroup`.
- **Complex unit-circle embedding**: `FieldPlane.toComplex_rotMul_one`,
  `FieldPlane.toComplex_rotOne_one`, `FieldPlane.circleRealOneMulEquivCircle`,
  `FieldPlane.circleRealOneToComplexUnits`, `FieldPlane.circleRealOneToComplexUnits_injective`.
- **Cyclic and acyclic circle points**: `FieldPlane.IsCyclicCirclePoint`,
  `FieldPlane.isCyclicCirclePoint_iff_isOfFinOrder`,
  `FieldPlane.isCyclicCirclePoint_iff_exists_pow_eq_one`, `FieldPlane.IsAcyclicCirclePoint`,
  `FieldPlane.isAcyclicCirclePoint_iff_infinite`,
  `FieldPlane.isAcyclicCirclePoint_iff_forall_pow_ne_one`, `FieldPlane.rotPow_zero_radius_four`,
  `FieldPlane.rotPow_zero_neg_radius_four`, `FieldPlane.rotPow_neg_radius_zero_two`,
  `FieldPlane.isCyclicCirclePoint_radius_zero`, `FieldPlane.isCyclicCirclePoint_zero_radius`,
  `FieldPlane.isCyclicCirclePoint_neg_radius_zero`,
  `FieldPlane.isCyclicCirclePoint_zero_neg_radius`.
- **Gaussian integers and rational acyclicity**: `FieldPlane.gaussianInt_pow_notMem_int`,
  `FieldPlane.gaussianInt_pow_notMem_nat`, `FieldPlane.isAcyclic_of_ne_zero_rat`,
  `FieldPlane.three_fifths_four_fifths_mem_circle`,
  `FieldPlane.isAcyclic_three_fifths_four_fifths_rat`.
- **Diffie–Hellman key exchange and binary exponentiation**:
  `FieldPlane.diffieHellman_sharedKey`, `FieldPlane.circle_diffieHellman_sharedKey`,
  `FieldPlane.circle_pow_binary_expansion`.

## Source correspondence

- `arXiv:2411.00648v1`, Section 4.1:
  - `\label{def_rot_prod}` (`FieldPlane.rotMul`, `FieldPlane.rotOne`, `FieldPlane.rotInv`,
    `FieldPlane.rotPow`);
  - Proposition 4.2 (`FieldPlane.rotMul_mem_circle`, `FieldPlane.rotOne_mem_circle`,
    `FieldPlane.rotInv_mem_circle`, `FieldPlane.rotMul_assoc`, `FieldPlane.rotOne_rotMul`,
    `FieldPlane.rotMul_rotInv`, `FieldPlane.circleCommGroup`);
  - `\label{ex_rotation}` (`FieldPlane.toComplex_rotMul_one`, `FieldPlane.toComplex_rotOne_one`,
    `FieldPlane.circleRealOneMulEquivCircle`, `FieldPlane.circleRealOneToComplexUnits`,
    `FieldPlane.circleRealOneToComplexUnits_injective`);
  - Definition 4.4 (`FieldPlane.IsCyclicCirclePoint`, `FieldPlane.IsAcyclicCirclePoint`);
  - `\label{ex_cycle}` (`FieldPlane.rotPow_zero_radius_four`,
    `FieldPlane.rotPow_zero_neg_radius_four`, `FieldPlane.rotPow_neg_radius_zero_two`,
    `FieldPlane.isCyclicCirclePoint_radius_zero`, `FieldPlane.isCyclicCirclePoint_zero_radius`,
    `FieldPlane.isCyclicCirclePoint_neg_radius_zero`,
    `FieldPlane.isCyclicCirclePoint_zero_neg_radius`);
  - `\label{lemma_with_gauss_integers}` (`FieldPlane.gaussianInt_pow_notMem_nat`,
    `FieldPlane.gaussianInt_pow_notMem_int`);
  - Corollary 4.7 (`FieldPlane.isAcyclic_of_ne_zero_rat`,
    `FieldPlane.isAcyclic_three_fifths_four_fifths_rat`).
- `arXiv:2411.00648v1`, Section 4.2:
  - Diffie–Hellman key exchange (`FieldPlane.diffieHellman_sharedKey`,
    `FieldPlane.circle_diffieHellman_sharedKey`);
  - Binary exponentiation (`FieldPlane.circle_pow_binary_expansion`).

## Formalization Notes

- In Example 4.3 (`\label{ex_rotation}`, `arXiv:2411.00648v1`), the displayed coordinate formula
  writes `(a₁ b₁ - a₂ b₂, a₁ b₂ + a₂ b₁)` instead of `(a₁ a₂ - b₁ b₂, a₁ b₂ + b₁ a₂)` (and similarly
  `(a₁ a₂ - b₁ b₂)²` in the norm verification of Proposition 4.2).
- In the proof of Corollary 4.7, `(k r)^n ∈ ℕ` is claimed for arbitrary `r ∈ ℚ*`, whereas
  `(k r)^n` is negative when `r < 0` and `n` is odd; `FieldPlane.gaussianInt_pow_notMem_int`
  extends the Gaussian-integer lemma to all `m : ℤ` so Corollary 4.7 holds for all `r ≠ 0`.
- In Section 4.2, the binary expansion index starts at `j = 1` instead of `j = 0`;
  `FieldPlane.circle_pow_binary_expansion` uses `Finset.range (N + 1)` starting at `j = 0`.
-/

@[expose] public section

namespace FieldPlane

/-! ### 1. Rotation Product and Group Structure on Circles -/

section RotationGroup

variable {F : Type*} [Field F]

/-- The rotation product `P ⊙_r Q` on `F × F` with radius parameter `r : F`. -/
def rotMul (r : F) (P Q : F × F) : F × F :=
  ((P.1 * Q.1 - P.2 * Q.2) / r, (P.1 * Q.2 + P.2 * Q.1) / r)

theorem rotMul_def (r : F) (P Q : F × F) :
    rotMul r P Q = ((P.1 * Q.1 - P.2 * Q.2) / r, (P.1 * Q.2 + P.2 * Q.1) / r) := rfl

@[simp, grind =] theorem rotMul_apply (r : F) (P Q : F × F) :
    rotMul r P Q = ((P.1 * Q.1 - P.2 * Q.2) / r, (P.1 * Q.2 + P.2 * Q.1) / r) := rfl

/-- The identity point `(r, 0)` for the rotation product of radius `r : F`. -/
def rotOne (r : F) : F × F := (r, 0)

theorem rotOne_def (r : F) : rotOne r = (r, 0) := rfl

@[simp, grind =] theorem rotOne_apply (r : F) : rotOne r = (r, 0) := rfl

/-- The inverse point `(P.1, -P.2)` for the rotation product on `F × F`. -/
def rotInv (P : F × F) : F × F := (P.1, -P.2)

theorem rotInv_def (P : F × F) : rotInv P = (P.1, -P.2) := rfl

@[simp, grind =] theorem rotInv_apply (P : F × F) : rotInv P = (P.1, -P.2) := rfl

/-- The inductive `n`-th power of `P : F × F` under the rotation product `rotMul r`. -/
def rotPow (r : F) (P : F × F) : ℕ → F × F
  | 0 => rotOne r
  | n + 1 => rotMul r (rotPow r P n) P

@[simp, grind =] theorem rotPow_zero (r : F) (P : F × F) : rotPow r P 0 = rotOne r := rfl

@[simp, grind =] theorem rotPow_succ (r : F) (P : F × F) (n : ℕ) :
    rotPow r P (n + 1) = rotMul r (rotPow r P n) P := rfl

/-- The rotation product of two points on `circle (0, 0) r` lies on `circle (0, 0) r`. -/
theorem rotMul_mem_circle {r : F} (hr : r ≠ 0) {P Q : F × F}
    (hP : P ∈ circle (0, 0) r) (hQ : Q ∈ circle (0, 0) r) :
    rotMul r P Q ∈ circle (0, 0) r := by
  rw [mem_circle_zero_origin_iff] at hP hQ ⊢
  rw [rotMul_apply, div_pow, div_pow, ← add_div]
  have hnum : (P.1 * Q.1 - P.2 * Q.2) ^ 2 + (P.1 * Q.2 + P.2 * Q.1) ^ 2 =
      (P.1 ^ 2 + P.2 ^ 2) * (Q.1 ^ 2 + Q.2 ^ 2) := by ring
  rw [hnum, hP, hQ]
  field_simp

/-- The identity `(r, 0)` lies on `circle (0, 0) r`. -/
theorem rotOne_mem_circle (r : F) : rotOne r ∈ circle (0, 0) r := by simp

/-- The inverse `(P.1, -P.2)` of a point on `circle (0, 0) r` lies on `circle (0, 0) r`. -/
theorem rotInv_mem_circle {r : F} {P : F × F} (hP : P ∈ circle (0, 0) r) :
    rotInv P ∈ circle (0, 0) r := by
  rw [mem_circle_zero_origin_iff] at hP ⊢
  simpa [neg_sq] using hP

/-- Every natural power `rotPow r P n` of a point on `circle (0, 0) r` stays on
`circle (0, 0) r`. -/
theorem rotPow_mem_circle {r : F} (hr : r ≠ 0) {P : F × F} (hP : P ∈ circle (0, 0) r) (n : ℕ) :
    rotPow r P n ∈ circle (0, 0) r := by
  induction n with
  | zero => exact rotOne_mem_circle r
  | succ n ih => exact rotMul_mem_circle hr ih hP

/-- Associativity of the rotation product `rotMul r` on `F × F`. -/
theorem rotMul_assoc (r : F) (P Q S : F × F) :
    rotMul r (rotMul r P Q) S = rotMul r P (rotMul r Q S) := by
  by_cases hr : r = 0
  · subst hr; ext <;> simp
  · ext <;> simp only [rotMul_apply] <;> field_simp <;> ring

/-- Commutativity of the rotation product `rotMul r` on `F × F`. -/
theorem rotMul_comm (r : F) (P Q : F × F) : rotMul r P Q = rotMul r Q P := by
  ext <;> simp only [rotMul_apply] <;> ring

/-- Left identity law for `rotMul r` when `r ≠ 0`. -/
theorem rotOne_rotMul {r : F} (hr : r ≠ 0) (P : F × F) : rotMul r (rotOne r) P = P := by
  ext <;> simp only [rotMul_apply, rotOne_apply] <;> field_simp <;> ring

/-- Right identity law for `rotMul r` when `r ≠ 0`. -/
theorem rotMul_rotOne {r : F} (hr : r ≠ 0) (P : F × F) : rotMul r P (rotOne r) = P := by
  rw [rotMul_comm, rotOne_rotMul hr]

/-- The first rotation power `rotPow r P 1` equals `P` when `r ≠ 0`. -/
theorem rotPow_one {r : F} (hr : r ≠ 0) (P : F × F) : rotPow r P 1 = P :=
  rotOne_rotMul hr P

/-- Right inverse law for `rotMul r` on `circle (0, 0) r` when `r ≠ 0`. -/
theorem rotMul_rotInv {r : F} (hr : r ≠ 0) {P : F × F} (hP : P ∈ circle (0, 0) r) :
    rotMul r P (rotInv P) = rotOne r := by
  rw [mem_circle_zero_origin_iff] at hP
  ext <;> simp only [rotMul_apply, rotInv_apply, rotOne_apply]
  · calc (P.1 * P.1 - P.2 * -P.2) / r = (P.1 ^ 2 + P.2 ^ 2) / r := by ring
      _ = r ^ 2 / r := by rw [hP]
      _ = r := by field_simp
  · calc (P.1 * -P.2 + P.2 * P.1) / r = 0 := by ring

/-- Left inverse law for `rotMul r` on `circle (0, 0) r` when `r ≠ 0`. -/
theorem rotInv_rotMul {r : F} (hr : r ≠ 0) {P : F × F} (hP : P ∈ circle (0, 0) r) :
    rotMul r (rotInv P) P = rotOne r := by
  rw [rotMul_comm, rotMul_rotInv hr hP]

/-- Addition law for inductive rotation powers `rotPow r P (m + n)`. -/
theorem rotPow_add {r : F} (hr : r ≠ 0) (P : F × F) (m n : ℕ) :
    rotPow r P (m + n) = rotMul r (rotPow r P m) (rotPow r P n) := by
  induction n with
  | zero => rw [Nat.add_zero, rotPow_zero, rotMul_rotOne hr]
  | succ n ih => rw [← Nat.add_assoc, rotPow_succ, rotPow_succ, ih, rotMul_assoc]

/-- Multiplication law for inductive rotation powers `rotPow r (rotPow r P m) n`. -/
theorem rotPow_mul {r : F} (hr : r ≠ 0) (P : F × F) (m n : ℕ) :
    rotPow r (rotPow r P m) n = rotPow r P (m * n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [rotPow_succ, ih, Nat.mul_succ, rotPow_add hr]

/-- The commutative group structure on `↥(circle (0, 0) r)` under the rotation product when
`r ≠ 0`. -/
@[instance_reducible]
noncomputable def circleCommGroup {r : F} (hr : r ≠ 0) : CommGroup ↥(circle (0, 0) r) where
  mul P Q := ⟨rotMul r P.1 Q.1, rotMul_mem_circle hr P.2 Q.2⟩
  mul_assoc P Q S := Subtype.ext (rotMul_assoc r P.1 Q.1 S.1)
  one := ⟨rotOne r, rotOne_mem_circle r⟩
  one_mul P := Subtype.ext (rotOne_rotMul hr P.1)
  mul_one P := Subtype.ext (rotMul_rotOne hr P.1)
  inv P := ⟨rotInv P.1, rotInv_mem_circle P.2⟩
  inv_mul_cancel P := Subtype.ext (rotInv_rotMul hr P.2)
  mul_comm P Q := Subtype.ext (rotMul_comm r P.1 Q.1)

/-- Scoped `CommGroup` instance on `↥(circle (0, 0) r)` whenever `Fact (r ≠ 0)` holds. -/
@[instance_reducible]
noncomputable scoped instance instCommGroupCircle {r : F} [Fact (r ≠ 0)] :
    CommGroup ↥(circle (0, 0) r) :=
  circleCommGroup Fact.out

@[simp] theorem coe_one_circleCommGroup {r : F} (hr : r ≠ 0) :
    let _ := circleCommGroup hr
    ((1 : ↥(circle (0, 0) r)) : F × F) = rotOne r := rfl

@[simp] theorem coe_mul_circleCommGroup {r : F} (hr : r ≠ 0) (P Q : ↥(circle (0, 0) r)) :
    let _ := circleCommGroup hr
    ((P * Q : ↥(circle (0, 0) r)) : F × F) = rotMul r P.1 Q.1 := rfl

@[simp] theorem coe_inv_circleCommGroup {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) :
    let _ := circleCommGroup hr
    ((P⁻¹ : ↥(circle (0, 0) r)) : F × F) = rotInv P.1 := rfl

@[simp] theorem coe_pow_circleCommGroup {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) (n : ℕ) :
    let _ := circleCommGroup hr
    ((P ^ n : ↥(circle (0, 0) r)) : F × F) = rotPow r P.1 n := by
  let _ := circleCommGroup hr
  dsimp only
  induction n with
  | zero => rw [pow_zero, coe_one_circleCommGroup hr, rotPow_zero]
  | succ n ih => rw [pow_succ, coe_mul_circleCommGroup hr, ih, rotPow_succ]

end RotationGroup

/-! ### 2. Complex Unit-Circle Embedding -/

section ComplexEmbedding

/-- On `ℝ × ℝ`, the map `(a, b) ↦ a + b * I` sends `rotMul 1` to complex multiplication. -/
theorem toComplex_rotMul_one (P Q : ℝ × ℝ) :
    ((rotMul 1 P Q).1 : ℂ) + ((rotMul 1 P Q).2 : ℂ) * Complex.I =
      ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) * ((Q.1 : ℂ) + (Q.2 : ℂ) * Complex.I) := by
  simp only [rotMul_apply, div_one]
  apply Complex.ext <;> simp

/-- On `ℝ × ℝ`, the map `(a, b) ↦ a + b * I` sends `rotOne 1` to `1 : ℂ`. -/
theorem toComplex_rotOne_one :
    ((rotOne (1 : ℝ)).1 : ℂ) + ((rotOne (1 : ℝ)).2 : ℂ) * Complex.I = 1 := by
  simp

/-- Scoped `Fact` witnessing `(1 : ℝ) ≠ 0` for the unit-circle group isomorphism. -/
scoped instance instFactOneNeZeroReal : Fact ((1 : ℝ) ≠ 0) := ⟨one_ne_zero⟩

/-- Group isomorphism between the unit circle `↥(circle (0, 0) (1 : ℝ))` with the rotation
product and Mathlib's unit circle `Circle`. -/
noncomputable def circleRealOneMulEquivCircle :
    ↥(circle (0, 0) (1 : ℝ)) ≃* Circle where
  toFun P := ⟨(P.1.1 : ℂ) + (P.1.2 : ℂ) * Complex.I, by
    have hP := (mem_circle_zero_origin_iff (1 : ℝ) P.1).mp P.2
    rw [one_pow] at hP
    refine mem_sphere_zero_iff_norm.2 ?_
    have hsq : ‖(P.1.1 : ℂ) + (P.1.2 : ℂ) * Complex.I‖ ^ 2 = 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
        Complex.add_im, zero_add, one_pow]
      simpa [sq] using hP
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq⟩
  invFun z := ⟨((z : ℂ).re, (z : ℂ).im), by
    rw [mem_circle_zero_origin_iff, one_pow]
    have hz := Circle.normSq_coe z
    rw [Complex.normSq_apply] at hz
    simpa [sq] using hz⟩
  left_inv P := by ext <;> simp
  right_inv z := by apply Circle.ext; simp [Complex.re_add_im]
  map_mul' P Q := by
    apply Circle.coe_injective
    exact toComplex_rotMul_one P.1 Q.1

@[simp] theorem coe_circleRealOneMulEquivCircle_apply (P : ↥(circle (0, 0) (1 : ℝ))) :
    ((circleRealOneMulEquivCircle P : Circle) : ℂ) = (P.1.1 : ℂ) + (P.1.2 : ℂ) * Complex.I := rfl

@[simp] theorem coe_circleRealOneMulEquivCircle_symm_apply (z : Circle) :
    (circleRealOneMulEquivCircle.symm z : ℝ × ℝ) = ((z : ℂ).re, (z : ℂ).im) := rfl

/-- Embedding of `↥(circle (0, 0) (1 : ℝ))` into `ℂˣ` via `(a, b) ↦ a + b * I`. -/
noncomputable def circleRealOneToComplexUnits :
    ↥(circle (0, 0) (1 : ℝ)) →* ℂˣ :=
  Circle.toUnits.comp circleRealOneMulEquivCircle.toMonoidHom

/-- The group homomorphism `circleRealOneToComplexUnits` into `ℂˣ` is injective. -/
theorem circleRealOneToComplexUnits_injective :
    Function.Injective circleRealOneToComplexUnits := by
  intro P Q hPQ
  apply circleRealOneMulEquivCircle.injective
  apply Circle.coe_injective
  have h : ((circleRealOneToComplexUnits P : ℂˣ) : ℂ) =
      ((circleRealOneToComplexUnits Q : ℂˣ) : ℂ) := congrArg Units.val hPQ
  simpa [circleRealOneToComplexUnits, Circle.toUnits_apply] using h

@[simp] theorem coe_circleRealOneToComplexUnits_apply (P : ↥(circle (0, 0) (1 : ℝ))) :
    ((circleRealOneToComplexUnits P : ℂˣ) : ℂ) = (P.1.1 : ℂ) + (P.1.2 : ℂ) * Complex.I := rfl

end ComplexEmbedding

/-! ### 3. Cyclic and Acyclic Circle Points -/

section CyclicPoints

variable {F : Type*} [Field F]

/-- A point `P` on `circle (0, 0) r` (`hr : r ≠ 0`) is cyclic if the subgroup generated by `P`
in the rotation group is finite. -/
def IsCyclicCirclePoint {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) : Prop :=
  let _ := circleCommGroup hr
  Finite (Subgroup.zpowers P)

theorem isCyclicCirclePoint_def {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) :
    IsCyclicCirclePoint hr P ↔
      let _ := circleCommGroup hr
      Finite (Subgroup.zpowers P) := Iff.rfl

/-- A point on `circle (0, 0) r` is cyclic iff it has finite order in the rotation group. -/
theorem isCyclicCirclePoint_iff_isOfFinOrder {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) :
    IsCyclicCirclePoint hr P ↔
      let _ := circleCommGroup hr
      IsOfFinOrder P := by
  let _ := circleCommGroup hr
  exact _root_.finite_zpowers

/-- A point on `circle (0, 0) r` is cyclic iff some positive power equals `1`. -/
theorem isCyclicCirclePoint_iff_exists_pow_eq_one {r : F} (hr : r ≠ 0)
    (P : ↥(circle (0, 0) r)) :
    IsCyclicCirclePoint hr P ↔
      let _ := circleCommGroup hr
      ∃ n : ℕ, 0 < n ∧ P ^ n = 1 := by
  let _ := circleCommGroup hr
  exact _root_.finite_zpowers.trans isOfFinOrder_iff_pow_eq_one

/-- A point `P` on `circle (0, 0) r` is cyclic iff `rotPow r P.1 n = rotOne r` for some
positive `n : ℕ`. -/
theorem isCyclicCirclePoint_iff_exists_rotPow_eq {r : F} (hr : r ≠ 0)
    (P : ↥(circle (0, 0) r)) :
    IsCyclicCirclePoint hr P ↔ ∃ n : ℕ, 0 < n ∧ rotPow r P.1 n = rotOne r := by
  rw [isCyclicCirclePoint_iff_exists_pow_eq_one]
  let _ := circleCommGroup hr
  dsimp only
  constructor
  · rintro ⟨n, hn, hPn⟩
    refine ⟨n, hn, ?_⟩
    have hval := congrArg Subtype.val hPn
    simpa [coe_pow_circleCommGroup hr, coe_one_circleCommGroup hr] using hval
  · rintro ⟨n, hn, hPn⟩
    refine ⟨n, hn, Subtype.ext ?_⟩
    simpa [coe_pow_circleCommGroup hr, coe_one_circleCommGroup hr] using hPn

/-- A point `P` on `circle (0, 0) r` (`hr : r ≠ 0`) is acyclic if it is not cyclic. -/
def IsAcyclicCirclePoint {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) : Prop :=
  ¬ IsCyclicCirclePoint hr P

theorem isAcyclicCirclePoint_def {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) :
    IsAcyclicCirclePoint hr P ↔ ¬ IsCyclicCirclePoint hr P := Iff.rfl

/-- A point on `circle (0, 0) r` is acyclic iff the subgroup it generates is infinite. -/
theorem isAcyclicCirclePoint_iff_infinite {r : F} (hr : r ≠ 0) (P : ↥(circle (0, 0) r)) :
    IsAcyclicCirclePoint hr P ↔
      let _ := circleCommGroup hr
      Infinite (Subgroup.zpowers P) := by
  let _ := circleCommGroup hr
  dsimp only
  rw [isAcyclicCirclePoint_def, isCyclicCirclePoint_def]
  exact not_finite_iff_infinite

/-- A point on `circle (0, 0) r` is acyclic iff all positive powers differ from `1`. -/
theorem isAcyclicCirclePoint_iff_forall_pow_ne_one {r : F} (hr : r ≠ 0)
    (P : ↥(circle (0, 0) r)) :
    IsAcyclicCirclePoint hr P ↔
      let _ := circleCommGroup hr
      ∀ n : ℕ, 0 < n → P ^ n ≠ 1 := by
  let _ := circleCommGroup hr
  dsimp only
  rw [isAcyclicCirclePoint_def, isCyclicCirclePoint_iff_exists_pow_eq_one]
  dsimp only
  push Not
  rfl

/-- The fourth rotation power of `(0, r)` equals `(r, 0)`. -/
theorem rotPow_zero_radius_four (r : F) : rotPow r (0, r) 4 = (r, 0) := by
  by_cases hr : r = 0
  · subst hr; simp
  · ext <;> simp only [rotPow_succ, rotPow_zero, rotOne_apply, rotMul_apply] <;> field_simp <;> ring

/-- The fourth rotation power of `(0, -r)` equals `(r, 0)`. -/
theorem rotPow_zero_neg_radius_four (r : F) : rotPow r (0, -r) 4 = (r, 0) := by
  by_cases hr : r = 0
  · subst hr; simp
  · ext <;> simp only [rotPow_succ, rotPow_zero, rotOne_apply, rotMul_apply] <;> field_simp <;> ring

/-- The second rotation power of `(-r, 0)` equals `(r, 0)`. -/
theorem rotPow_neg_radius_zero_two (r : F) : rotPow r (-r, 0) 2 = (r, 0) := by
  by_cases hr : r = 0
  · subst hr; simp
  · ext <;> simp only [rotPow_succ, rotPow_zero, rotOne_apply, rotMul_apply] <;> field_simp <;> ring

/-- The identity point `(r, 0)` on `circle (0, 0) r` (`hr : r ≠ 0`) is cyclic. -/
theorem isCyclicCirclePoint_radius_zero {r : F} (hr : r ≠ 0) :
    IsCyclicCirclePoint hr ⟨(r, 0), rotOne_mem_circle r⟩ := by
  rw [isCyclicCirclePoint_iff_exists_rotPow_eq]
  exact ⟨1, Nat.one_pos, rotPow_one hr (r, 0)⟩

/-- The point `(0, r)` on `circle (0, 0) r` (`hr : r ≠ 0`) is cyclic of order dividing `4`. -/
theorem isCyclicCirclePoint_zero_radius {r : F} (hr : r ≠ 0) :
    IsCyclicCirclePoint hr ⟨(0, r), by simp⟩ := by
  rw [isCyclicCirclePoint_iff_exists_rotPow_eq]
  exact ⟨4, by decide, rotPow_zero_radius_four r⟩

/-- The point `(-r, 0)` on `circle (0, 0) r` (`hr : r ≠ 0`) is cyclic of order dividing `2`. -/
theorem isCyclicCirclePoint_neg_radius_zero {r : F} (hr : r ≠ 0) :
    IsCyclicCirclePoint hr ⟨(-r, 0), by simp⟩ := by
  rw [isCyclicCirclePoint_iff_exists_rotPow_eq]
  exact ⟨2, by decide, rotPow_neg_radius_zero_two r⟩

/-- The point `(0, -r)` on `circle (0, 0) r` (`hr : r ≠ 0`) is cyclic of order dividing `4`. -/
theorem isCyclicCirclePoint_zero_neg_radius {r : F} (hr : r ≠ 0) :
    IsCyclicCirclePoint hr ⟨(0, -r), by simp⟩ := by
  rw [isCyclicCirclePoint_iff_exists_rotPow_eq]
  exact ⟨4, by decide, rotPow_zero_neg_radius_four r⟩

end CyclicPoints

/-! ### 4. Gaussian Integers and Rational Acyclicity -/

section RationalAcyclicity

private lemma prime_of_norm_eq_prime {w : GaussianInt} {p : ℕ} (hp : p.Prime)
    (hw : w.norm = p) : Prime w := by
  rw [← _root_.irreducible_iff_prime]
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have h1 : w.norm = 1 := (Zsqrtd.norm_eq_one_iff' (by decide) w).mpr hu
    have hne1 : p ≠ 1 := hp.ne_one
    omega
  · have hmul : a.norm.natAbs * b.norm.natAbs = p := by
      have hnab : (a.norm * b.norm).natAbs = (p : ℤ).natAbs := by
        rw [← Zsqrtd.norm_mul, ← hab, hw]
      simpa [Int.natAbs_mul] using hnab
    rcases hp.eq_one_or_self_of_dvd a.norm.natAbs ⟨b.norm.natAbs, hmul.symm⟩ with ha1 | hap
    · exact Or.inl (Zsqrtd.norm_eq_one_iff.mp ha1)
    · have hb1 : b.norm.natAbs = 1 := by
        rw [hap] at hmul
        exact mul_left_cancel₀ hp.ne_zero (by simpa using hmul)
      exact Or.inr (Zsqrtd.norm_eq_one_iff.mp hb1)

private lemma pow_mul_dvd_pow_of_prime {π z : GaussianInt} (hπ : Prime π) {n : ℕ}
    (hn : n ≠ 0) : ∀ k : ℕ, π ^ (k * n) ∣ z ^ n → π ^ k ∣ z := by
  intro k
  induction k generalizing z with
  | zero => intro _; simp
  | succ k ih =>
    intro hdvd
    have h1 : 1 ≤ (k + 1) * n := Nat.mul_pos (Nat.succ_pos k) (Nat.pos_of_ne_zero hn)
    have hπz : π ∣ z :=
      hπ.dvd_of_dvd_pow (dvd_trans (by simp) (pow_dvd_pow π h1 |>.trans hdvd))
    rcases hπz with ⟨z', rfl⟩
    have hcancel : π ^ n * π ^ (k * n) ∣ π ^ n * z' ^ n := by
      rw [Nat.succ_mul, add_comm (k * n) n, pow_add, mul_pow] at hdvd
      exact hdvd
    have hz' : π ^ (k * n) ∣ z' ^ n :=
      (mul_dvd_mul_iff_left (pow_ne_zero n hπ.ne_zero)).mp hcancel
    obtain ⟨w, hw⟩ := ih hz'
    exact ⟨w, by rw [hw, pow_succ']; ring⟩

/-- If `x, y : ℤ` are coprime and `z = ⟨x, y⟩ : GaussianInt` has square norm distinct from `1`,
then no positive power `z ^ n` is an integer cast `(m : GaussianInt)`. -/
theorem gaussianInt_pow_notMem_int {x y : ℤ} (hxy : IsCoprime x y)
    (hnorm1 : (⟨x, y⟩ : GaussianInt).norm ≠ 1)
    (hsq : IsSquare (⟨x, y⟩ : GaussianInt).norm)
    {n : ℕ} (hn : n ≠ 0) (m : ℤ) :
    (⟨x, y⟩ : GaussianInt) ^ n ≠ (m : GaussianInt) := by
  intro hpow
  let z : GaussianInt := ⟨x, y⟩
  change z ^ n = (m : GaussianInt) at hpow
  have hznz : z ≠ 0 := by
    intro hz0
    have hx0 : x = 0 := congrArg Zsqrtd.re hz0
    have hy0 : y = 0 := congrArg Zsqrtd.im hz0
    rw [hx0, hy0] at hxy
    exact not_isCoprime_zero_zero hxy
  have hnorm_pos : 0 < z.norm := GaussianInt.norm_pos.mpr hznz
  rcases hsq with ⟨k₀, hk₀⟩
  let k : ℕ := k₀.natAbs
  have hzk : z.norm = (k : ℤ) ^ 2 := by
    rw [hk₀, ← sq, ← sq_abs k₀, Int.abs_eq_natAbs]
  have hk_gt : 1 < k := by
    by_contra hle
    have hle' : k ≤ 1 := by omega
    interval_cases k
    · rw [hzk] at hnorm_pos; simp at hnorm_pos
    · simp only [Nat.cast_one, one_pow] at hzk; exact hnorm1 hzk
  have hmnorm : m ^ 2 = ((k : ℤ) ^ n) ^ 2 := by
    have h1 : Zsqrtd.normMonoidHom (z ^ n) = Zsqrtd.normMonoidHom (m : GaussianInt) :=
      congrArg Zsqrtd.normMonoidHom hpow
    rw [map_pow] at h1
    change z.norm ^ n = (m : GaussianInt).norm at h1
    rw [Zsqrtd.norm_intCast, hzk] at h1
    calc m ^ 2 = m * m := sq m
      _ = ((k : ℤ) ^ 2) ^ n := h1.symm
      _ = ((k : ℤ) ^ n) ^ 2 := by ring
  have hkm : (k : ℤ) ^ n ∣ m := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hmnorm with rfl | rfl
    · exact dvd_refl _
    · exact dvd_neg.mpr (dvd_refl _)
  let p : ℕ := k.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpk : p ∣ k := Nat.minFac_dvd k
  have hpm : (p : ℤ) ^ n ∣ m := by
    have hpkn : p ^ n ∣ k ^ n := pow_dvd_pow_of_dvd hpk n
    have hpknz : (p : ℤ) ^ n ∣ (k : ℤ) ^ n := by exact_mod_cast hpkn
    exact hpknz.trans hkm
  have hpzn : (p : GaussianInt) ^ n ∣ z ^ n := by
    rw [hpow]
    have hcast : (((p : ℤ) ^ n : ℤ) : GaussianInt) ∣ (m : GaussianInt) :=
      (Zsqrtd.intCast_dvd_intCast _ _).mpr hpm
    simpa using hcast
  have hpdvd : (p : GaussianInt) ∣ z := by
    have : Fact p.Prime := ⟨hp⟩
    by_cases hp3 : p % 4 = 3
    · have hp_prime : Prime (p : GaussianInt) :=
        (GaussianInt.prime_iff_mod_four_eq_three_of_nat_prime p).mpr hp3
      have hp1 : (p : GaussianInt) ∣ (p : GaussianInt) ^ n := dvd_pow_self _ hn
      exact hp_prime.dvd_of_dvd_pow (hp1.trans hpzn)
    · obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp3
      let α : GaussianInt := ⟨a, b⟩
      have hα_norm : α.norm = p := by
        dsimp [α, Zsqrtd.norm]
        exact_mod_cast (by linarith [sq a, sq b] : (a : ℤ) * a - (-1) * b * b = p)
      have hα_mul : α * star α = (p : GaussianInt) := by
        rw [← Zsqrtd.norm_eq_mul_conj, hα_norm]
        simp
      have hα_prime : Prime α := prime_of_norm_eq_prime hp hα_norm
      have hsa_prime : Prime (star α) :=
        prime_of_norm_eq_prime hp (by rw [Zsqrtd.norm_conj, hα_norm])
      by_cases hassoc : Associated α (star α)
      · obtain ⟨u, hu⟩ := hassoc
        have hpu : (p : GaussianInt) = α ^ 2 * (u : GaussianInt) := by
          rw [← hα_mul, ← hu]; ring
        have hα2n : α ^ (2 * n) ∣ z ^ n := by
          have h1 : α ^ (2 * n) ∣ (p : GaussianInt) ^ n := by
            rw [hpu, mul_pow, ← pow_mul]
            exact dvd_mul_right _ _
          exact h1.trans hpzn
        have hα2 : α ^ 2 ∣ z := pow_mul_dvd_pow_of_prime hα_prime hn 2 hα2n
        rcases hα2 with ⟨w, hw⟩
        refine ⟨(u⁻¹ : (GaussianInt)ˣ) * w, ?_⟩
        calc z = α ^ 2 * w := hw
          _ = (α ^ 2 * (u : GaussianInt)) * ((u⁻¹ : (GaussianInt)ˣ) * w) := by
              rw [mul_assoc, ← mul_assoc (u : GaussianInt), ← Units.val_mul,
                mul_inv_cancel, Units.val_one, one_mul]
          _ = (p : GaussianInt) * ((u⁻¹ : (GaussianInt)ˣ) * w) := by rw [← hpu]
      · have hαn : α ^ n ∣ z ^ n := by
          have h1 : α ^ n ∣ (p : GaussianInt) ^ n := by
            rw [← hα_mul, mul_pow]; exact dvd_mul_right _ _
          exact h1.trans hpzn
        have hsan : (star α) ^ n ∣ z ^ n := by
          have h1 : (star α) ^ n ∣ (p : GaussianInt) ^ n := by
            rw [← hα_mul, mul_pow]; exact dvd_mul_left _ _
          exact h1.trans hpzn
        have hαz : α ∣ z := hα_prime.dvd_of_dvd_pow ((dvd_pow_self α hn).trans hαn)
        have hsaz : star α ∣ z := hsa_prime.dvd_of_dvd_pow ((dvd_pow_self (star α) hn).trans hsan)
        rcases hαz with ⟨w, hw⟩
        have hsaw : star α ∣ α * w := hw ▸ hsaz
        rcases hsa_prime.dvd_or_dvd hsaw with hsa_dvd_α | hsa_dvd_w
        · exfalso
          rcases hsa_dvd_α with ⟨c, hc⟩
          have hc_unit : IsUnit c := by
            rcases hα_prime.irreducible.isUnit_or_isUnit hc with h | h
            · exact False.elim (hsa_prime.not_isUnit h)
            · exact h
          exact hassoc (Associated.symm ⟨hc_unit.unit, hc.symm⟩)
        · rcases hsa_dvd_w with ⟨w', hw'⟩
          exact ⟨w', by rw [hw, hw', ← hα_mul]; ring⟩
  have hpxy : (p : ℤ) ∣ x ∧ (p : ℤ) ∣ y := by
    simpa [z] using (Zsqrtd.intCast_dvd (p : ℤ) z).mp hpdvd
  have hpu : IsUnit (p : ℤ) := hxy.isUnit_of_dvd' hpxy.1 hpxy.2
  rcases Int.isUnit_iff.mp hpu with hp1 | hp1
  · exact hp.ne_one (by omega)
  · omega

/-- If `x, y : ℤ` are coprime and `z = ⟨x, y⟩ : GaussianInt` has square norm distinct from `1`,
then no positive power `z ^ n` is a natural number cast `(m : GaussianInt)`. -/
theorem gaussianInt_pow_notMem_nat {x y : ℤ} (hxy : IsCoprime x y)
    (hnorm1 : (⟨x, y⟩ : GaussianInt).norm ≠ 1)
    (hsq : IsSquare (⟨x, y⟩ : GaussianInt).norm)
    {n : ℕ} (hn : n ≠ 0) (m : ℕ) :
    (⟨x, y⟩ : GaussianInt) ^ n ≠ (m : GaussianInt) := by
  simpa only [Int.cast_natCast] using gaussianInt_pow_notMem_int hxy hnorm1 hsq hn (m : ℤ)

private lemma rat_den_eq_one_of_sq_eq_int {q : ℚ} {N : ℤ} (hq : q ^ 2 = (N : ℚ)) :
    q.den = 1 := by
  have hnum : (q.num : ℚ) ^ 2 = (N : ℚ) * (q.den : ℚ) ^ 2 := by
    calc (q.num : ℚ) ^ 2 = (q * (q.den : ℚ)) ^ 2 := by rw [Rat.mul_den_eq_num]
      _ = q ^ 2 * (q.den : ℚ) ^ 2 := by ring
      _ = (N : ℚ) * (q.den : ℚ) ^ 2 := by rw [hq]
  have hz : q.num ^ 2 = N * (q.den : ℤ) ^ 2 := by exact_mod_cast hnum
  have hdvd_nat : q.den ∣ q.num.natAbs ^ 2 := by
    have hdvd_z : (q.den : ℤ) ∣ q.num ^ 2 :=
      ⟨N * q.den, by rw [hz]; ring⟩
    rw [Int.ofNat_dvd_left, Int.natAbs_pow] at hdvd_z
    exact hdvd_z
  have hcop : q.den.Coprime (q.num.natAbs ^ 2) := q.reduced.symm.pow_right 2
  exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hdvd_nat))

private lemma rat_coprime_cleared (p₁ p₂ : ℚ) :
    let g₁ := Nat.gcd p₁.num.natAbs p₂.num.natAbs
    let g₂ := Nat.gcd p₁.den p₂.den
    let k : ℚ := (Nat.lcm p₁.den p₂.den : ℚ) / (g₁ : ℚ)
    let x : ℤ := (p₁.num / (g₁ : ℤ)) * ((p₂.den / g₂ : ℕ) : ℤ)
    let y : ℤ := (p₂.num / (g₁ : ℤ)) * ((p₁.den / g₂ : ℕ) : ℤ)
    (p₁ ≠ 0 → p₂ ≠ 0 → 0 < k ∧ (x : ℚ) = k * p₁ ∧ (y : ℚ) = k * p₂ ∧
      x ≠ 0 ∧ y ≠ 0 ∧ IsCoprime x y) := by
  intro g₁ g₂ k x y hp1 hp2
  have ha1 : p₁.num ≠ 0 := Rat.num_ne_zero.mpr hp1
  have ha2 : p₂.num ≠ 0 := Rat.num_ne_zero.mpr hp2
  have hg1_pos : 0 < g₁ := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr ha1)
  have hg2_pos : 0 < g₂ := Nat.gcd_pos_of_pos_left _ p₁.den_pos
  have hlcm_pos : 0 < Nat.lcm p₁.den p₂.den :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero p₁.den_nz p₂.den_nz)
  have hk_pos : 0 < k := div_pos (Nat.cast_pos.mpr hlcm_pos) (Nat.cast_pos.mpr hg1_pos)
  have hg1_dvd1 : (g₁ : ℤ) ∣ p₁.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  have hg1_dvd2 : (g₁ : ℤ) ∣ p₂.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
  have hg2_dvd1 : g₂ ∣ p₁.den := Nat.gcd_dvd_left _ _
  have hg2_dvd2 : g₂ ∣ p₂.den := Nat.gcd_dvd_right _ _
  have hlcm_eq1 : Nat.lcm p₁.den p₂.den = p₁.den * (p₂.den / g₂) := by
    have hmul : g₂ * Nat.lcm p₁.den p₂.den = p₁.den * p₂.den := Nat.gcd_mul_lcm p₁.den p₂.den
    have h1 : g₂ * Nat.lcm p₁.den p₂.den = g₂ * (p₁.den * (p₂.den / g₂)) := by
      rw [hmul, mul_left_comm, Nat.mul_div_cancel' hg2_dvd2]
    exact Nat.eq_of_mul_eq_mul_left hg2_pos h1
  have hlcm_eq2 : Nat.lcm p₁.den p₂.den = p₂.den * (p₁.den / g₂) := by
    have hmul : g₂ * Nat.lcm p₁.den p₂.den = p₁.den * p₂.den := Nat.gcd_mul_lcm p₁.den p₂.den
    have h1 : g₂ * Nat.lcm p₁.den p₂.den = g₂ * (p₂.den * (p₁.den / g₂)) := by
      rw [hmul, mul_comm p₁.den p₂.den, mul_left_comm, Nat.mul_div_cancel' hg2_dvd1]
    exact Nat.eq_of_mul_eq_mul_left hg2_pos h1
  have hxq : (x : ℚ) = k * p₁ := by
    have hg1_ne : ((g₁ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg1_pos.ne'
    have hg2_ne : (g₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg2_pos.ne'
    change (((p₁.num / (g₁ : ℤ)) * ((p₂.den / g₂ : ℕ) : ℤ) : ℤ) : ℚ) =
      ((Nat.lcm p₁.den p₂.den : ℚ) / (g₁ : ℚ)) * p₁
    rw [Int.cast_mul, Int.cast_div hg1_dvd1 hg1_ne]
    simp only [Int.cast_natCast]
    rw [Nat.cast_div hg2_dvd2 hg2_ne, hlcm_eq1, Nat.cast_mul,
      Nat.cast_div hg2_dvd2 hg2_ne, ← Rat.mul_den_eq_num p₁]
    field_simp
  have hyq : (y : ℚ) = k * p₂ := by
    have hg1_ne : ((g₁ : ℤ) : ℚ) ≠ 0 := by exact_mod_cast hg1_pos.ne'
    have hg2_ne : (g₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hg2_pos.ne'
    change (((p₂.num / (g₁ : ℤ)) * ((p₁.den / g₂ : ℕ) : ℤ) : ℤ) : ℚ) =
      ((Nat.lcm p₁.den p₂.den : ℚ) / (g₁ : ℚ)) * p₂
    rw [Int.cast_mul, Int.cast_div hg1_dvd2 hg1_ne]
    simp only [Int.cast_natCast]
    rw [Nat.cast_div hg2_dvd1 hg2_ne, hlcm_eq2, Nat.cast_mul,
      Nat.cast_div hg2_dvd1 hg2_ne, ← Rat.mul_den_eq_num p₂]
    field_simp
  have hx0 : x ≠ 0 := by
    intro hx
    have : k * p₁ = 0 := by rw [← hxq, hx, Int.cast_zero]
    rcases mul_eq_zero.mp this with hk0 | hp10
    · exact hk_pos.ne' hk0
    · exact hp1 hp10
  have hy0 : y ≠ 0 := by
    intro hy
    have : k * p₂ = 0 := by rw [← hyq, hy, Int.cast_zero]
    rcases mul_eq_zero.mp this with hk0 | hp20
    · exact hk_pos.ne' hk0
    · exact hp2 hp20
  have hcop : IsCoprime x y := by
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_eq_natAbs_gcd_natAbs]
    have ha1_div : (p₁.num / (g₁ : ℤ)).natAbs = p₁.num.natAbs / g₁ := by
      have h := Int.natAbs_ediv_of_dvd hg1_dvd1
      simpa [Int.natAbs_natCast] using h
    have ha2_div : (p₂.num / (g₁ : ℤ)).natAbs = p₂.num.natAbs / g₁ := by
      have h := Int.natAbs_ediv_of_dvd hg1_dvd2
      simpa [Int.natAbs_natCast] using h
    have hx_abs : x.natAbs = (p₁.num.natAbs / g₁) * (p₂.den / g₂) := by
      change ((p₁.num / (g₁ : ℤ)) * ((p₂.den / g₂ : ℕ) : ℤ)).natAbs = _
      rw [Int.natAbs_mul, ha1_div, Int.natAbs_natCast]
    have hy_abs : y.natAbs = (p₂.num.natAbs / g₁) * (p₁.den / g₂) := by
      change ((p₂.num / (g₁ : ℤ)) * ((p₁.den / g₂ : ℕ) : ℤ)).natAbs = _
      rw [Int.natAbs_mul, ha2_div, Int.natAbs_natCast]
    have hc_a : Nat.Coprime (p₁.num.natAbs / g₁) (p₂.num.natAbs / g₁) :=
      Nat.coprime_div_gcd_div_gcd hg1_pos
    have hc_b : Nat.Coprime (p₂.den / g₂) (p₁.den / g₂) :=
      (Nat.coprime_div_gcd_div_gcd hg2_pos).symm
    have hc_1 : Nat.Coprime (p₁.num.natAbs / g₁) (p₁.den / g₂) :=
      p₁.reduced.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) |>.coprime_dvd_right
        (Nat.div_dvd_of_dvd hg2_dvd1)
    have hc_2 : Nat.Coprime (p₂.den / g₂) (p₂.num.natAbs / g₁) :=
      p₂.reduced.symm.coprime_dvd_left (Nat.div_dvd_of_dvd hg2_dvd2) |>.coprime_dvd_right
        (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right _ _))
    rw [hx_abs, hy_abs]
    exact (hc_a.mul_right hc_1).mul_left (hc_2.mul_right hc_b)
  exact ⟨hk_pos, hxq, hyq, hx0, hy0, hcop⟩

private lemma toComplex_rotPow_rat {r : ℚ} (hr : r ≠ 0) (P : ℚ × ℚ) :
    ∀ m : ℕ,
      (r : ℂ) ^ m * (((rotPow r P (m + 1)).1 : ℂ) + ((rotPow r P (m + 1)).2 : ℂ) * Complex.I) =
        ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) ^ (m + 1) := by
  intro m
  induction m with
  | zero =>
    rw [pow_zero, one_mul, pow_one, rotPow_one hr]
  | succ m ih =>
    have hrC : (r : ℂ) ≠ 0 := Rat.cast_ne_zero.mpr hr
    have hmul : ∀ A B : ℚ × ℚ,
        (((rotMul r A B).1 : ℂ) + ((rotMul r A B).2 : ℂ) * Complex.I) =
          (((A.1 : ℂ) + (A.2 : ℂ) * Complex.I) * ((B.1 : ℂ) + (B.2 : ℂ) * Complex.I)) /
            (r : ℂ) := by
      intro A B
      simp only [rotMul_apply]
      apply Complex.ext <;> simp
    rw [rotPow_succ r P (m + 1), hmul, pow_succ]
    calc (r : ℂ) ^ m * (r : ℂ) *
          ((((rotPow r P (m + 1)).1 : ℂ) + ((rotPow r P (m + 1)).2 : ℂ) * Complex.I) *
            ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) / (r : ℂ))
        = ((r : ℂ) ^ m * (((rotPow r P (m + 1)).1 : ℂ) +
            ((rotPow r P (m + 1)).2 : ℂ) * Complex.I)) * ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) := by
          field_simp
      _ = ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) ^ (m + 1) *
            ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) := by rw [ih]
      _ = ((P.1 : ℂ) + (P.2 : ℂ) * Complex.I) ^ (m + 1 + 1) := by rw [← pow_succ]

/-- Every point on `circle (0, 0) r` over `ℚ` (`hr : r ≠ 0`) with both coordinates nonzero is
acyclic in the rotation group. -/
theorem isAcyclic_of_ne_zero_rat {r : ℚ} (hr : r ≠ 0) (P : ↥(circle (0, 0) r))
    (hp1 : P.1.1 ≠ 0) (hp2 : P.1.2 ≠ 0) :
    IsAcyclicCirclePoint hr P := by
  rw [isAcyclicCirclePoint_def, isCyclicCirclePoint_iff_exists_rotPow_eq]
  rintro ⟨n, hn_pos, hPn⟩
  obtain ⟨_, hxq, hyq, hx0, hy0, hcop⟩ := rat_coprime_cleared P.1.1 P.1.2 hp1 hp2
  set g₁ := Nat.gcd P.1.1.num.natAbs P.1.2.num.natAbs
  set g₂ := Nat.gcd P.1.1.den P.1.2.den
  set k : ℚ := (Nat.lcm P.1.1.den P.1.2.den : ℚ) / (g₁ : ℚ)
  set x : ℤ := (P.1.1.num / (g₁ : ℤ)) * ((P.1.2.den / g₂ : ℕ) : ℤ)
  set y : ℤ := (P.1.2.num / (g₁ : ℤ)) * ((P.1.1.den / g₂ : ℕ) : ℤ)
  let z : GaussianInt := ⟨x, y⟩
  have hnorm1 : z.norm ≠ 1 := by
    intro hn1
    have hunit : IsUnit z := (Zsqrtd.norm_eq_one_iff' (by decide) z).mp hn1
    rcases GaussianInt.isUnit_iff_eq.mp hunit with h | h | h | h
    · exact hy0 (congrArg Zsqrtd.im h)
    · exact hy0 (congrArg Zsqrtd.im h)
    · exact hx0 (congrArg Zsqrtd.re h)
    · exact hx0 (congrArg Zsqrtd.re h)
  have hcircle : P.1.1 ^ 2 + P.1.2 ^ 2 = r ^ 2 :=
    (mem_circle_zero_origin_iff r P.1).mp P.2
  have hznorm_rat : (z.norm : ℚ) = (k * r) ^ 2 := by
    have hz_def : z.norm = x ^ 2 + y ^ 2 := GaussianInt.norm_eq_sq_add_sq z
    rw [hz_def]
    push_cast
    rw [hxq, hyq]
    linear_combination k ^ 2 * hcircle
  have hden : (k * r).den = 1 := rat_den_eq_one_of_sq_eq_int hznorm_rat.symm
  let kr : ℤ := (k * r).num
  have hkr : (kr : ℚ) = k * r := by
    dsimp [kr]
    rw [← Rat.mul_den_eq_num (k * r), hden, Nat.cast_one, mul_one]
  have hsq : IsSquare z.norm := by
    refine ⟨kr, ?_⟩
    exact_mod_cast (by rw [hkr, ← sq]; exact hznorm_rat : (z.norm : ℚ) = (kr : ℚ) * (kr : ℚ))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'
  have hC : ((z ^ (m + 1) : GaussianInt) : ℂ) = (((kr ^ (m + 1) : ℤ) : GaussianInt) : ℂ) := by
    have hzC : (z : ℂ) = (k : ℂ) * ((P.1.1 : ℂ) + (P.1.2 : ℂ) * Complex.I) := by
      have hxC : (x : ℂ) = (k : ℂ) * (P.1.1 : ℂ) := by exact_mod_cast hxq
      have hyC : (y : ℂ) = (k : ℂ) * (P.1.2 : ℂ) := by exact_mod_cast hyq
      rw [GaussianInt.toComplex_def, hxC, hyC]
      ring
    have hrotC := toComplex_rotPow_rat hr P.1 m
    rw [hPn, rotOne_apply] at hrotC
    have hPpow : ((P.1.1 : ℂ) + (P.1.2 : ℂ) * Complex.I) ^ (m + 1) = (r : ℂ) ^ (m + 1) := by
      dsimp only at hrotC
      rw [← hrotC, Rat.cast_zero, zero_mul, add_zero, pow_succ]
    rw [map_pow, hzC, mul_pow, hPpow, ← mul_pow]
    have hkrC : (kr : ℂ) = (k : ℂ) * (r : ℂ) := by exact_mod_cast hkr
    simp [← hkrC]
  have hzpow : z ^ (m + 1) = ((kr ^ (m + 1) : ℤ) : GaussianInt) :=
    GaussianInt.toComplex_injective hC
  exact gaussianInt_pow_notMem_int hcop hnorm1 hsq (Nat.succ_ne_zero m) (kr ^ (m + 1)) hzpow

/-- Over `ℚ`, the point `(3 / 5 * r, 4 / 5 * r)` lies on `circle (0, 0) r`. -/
theorem three_fifths_four_fifths_mem_circle (r : ℚ) :
    (3 / 5 * r, 4 / 5 * r) ∈ circle (0, 0) r := by
  rw [mem_circle_zero_origin_iff]
  ring

/-- Over `ℚ` with `r ≠ 0`, `(3 / 5 * r, 4 / 5 * r)` is a concrete acyclic point on
`circle (0, 0) r`. -/
theorem isAcyclic_three_fifths_four_fifths_rat {r : ℚ} (hr : r ≠ 0) :
    IsAcyclicCirclePoint hr ⟨(3 / 5 * r, 4 / 5 * r), three_fifths_four_fifths_mem_circle r⟩ :=
  isAcyclic_of_ne_zero_rat hr ⟨(3 / 5 * r, 4 / 5 * r), three_fifths_four_fifths_mem_circle r⟩
    (mul_ne_zero (by norm_num) hr) (mul_ne_zero (by norm_num) hr)

end RationalAcyclicity

/-! ### 5. Diffie–Hellman Key Exchange and Binary Exponentiation -/

section Cryptography

variable {F : Type*} [Field F]

/-- Shared key identity for the circle Diffie–Hellman protocol in terms of `rotPow`. -/
theorem diffieHellman_sharedKey {r : F} (hr : r ≠ 0) (Q : F × F) (n m : ℕ) :
    rotPow r (rotPow r Q n) m = rotPow r Q (n * m) ∧
      rotPow r Q (n * m) = rotPow r (rotPow r Q m) n := by
  refine ⟨rotPow_mul hr Q n m, ?_⟩
  rw [mul_comm, rotPow_mul hr Q m n]

/-- Shared key identity for the circle Diffie–Hellman protocol in `circleCommGroup hr`. -/
theorem circle_diffieHellman_sharedKey {r : F} (hr : r ≠ 0)
    (Q : ↥(circle (0, 0) r)) (n m : ℕ) :
    let _ := circleCommGroup hr
    (Q ^ n) ^ m = Q ^ (n * m) ∧ Q ^ (n * m) = (Q ^ m) ^ n := by
  let _ := circleCommGroup hr
  exact ⟨(pow_mul Q n m).symm, by rw [mul_comm, pow_mul]⟩

/-- Binary exponentiation identity in `circleCommGroup hr`: a power with sum exponent
`∑ j ∈ Finset.range (N + 1), 2 ^ j * a j` factors into products over `Finset.range (N + 1)`
and over its nonzero-digit filter. -/
theorem circle_pow_binary_expansion {r : F} (hr : r ≠ 0)
    (Q : ↥(circle (0, 0) r)) (N : ℕ) (a : ℕ → ℕ) :
    let _ := circleCommGroup hr
    Q ^ (∑ j ∈ Finset.range (N + 1), 2 ^ j * a j) =
        ∏ j ∈ Finset.range (N + 1), Q ^ (2 ^ j * a j) ∧
      Q ^ (∑ j ∈ Finset.range (N + 1), 2 ^ j * a j) =
        ∏ j ∈ (Finset.range (N + 1)).filter (fun j ↦ a j ≠ 0), Q ^ (2 ^ j * a j) := by
  let _ := circleCommGroup hr
  have hprod : Q ^ (∑ j ∈ Finset.range (N + 1), 2 ^ j * a j) =
      ∏ j ∈ Finset.range (N + 1), Q ^ (2 ^ j * a j) :=
    (Finset.prod_pow_eq_pow_sum (Finset.range (N + 1)) (fun j ↦ 2 ^ j * a j) Q).symm
  refine ⟨hprod, ?_⟩
  rw [hprod]
  refine (Finset.prod_filter_of_ne fun j _ hne ↦ ?_).symm
  intro haj
  apply hne
  rw [haj, mul_zero, pow_zero]

end Cryptography

end FieldPlane

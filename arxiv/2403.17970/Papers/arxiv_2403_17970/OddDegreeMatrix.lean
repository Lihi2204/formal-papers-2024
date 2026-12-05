module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Daniel Kawai and Bruno Leonardo Macedo Ferreira,
"Exploring Functional Identities: From Division Rings to Matrix Algebras",
arXiv:2403.17970 (v1), https://arxiv.org/abs/2403.17970v1.
Original paper copyright (c) 2024 Daniel Kawai and Bruno Leonardo Macedo Ferreira,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Algebra.Quaternion
public import Mathlib.FieldTheory.RatFunc.AsPolynomial

import PaperLib.Algebra.DivisionRing.HuaIdentity
import Mathlib.Tactic.NoncommRing

/-!
# Odd-Degree Inversion Identities on Matrix Algebras over Division Rings

This module formalizes the odd-degree matrix functional identity theorems and introductory division
ring identity notes from Sections 1 and 2 of Kawai and Ferreira (`arXiv:2403.17970v1`). Over any
division ring $D$ of characteristic different from $2$, additive maps $f, g : M_m(D) \to+ M_m(D)$
satisfying $x^{-n} f(x) + g(x^{-1}) = 0$ on the unit group $M_m(D)^\times$ for an odd integer $n$
must vanish identically, recovering the degree-$1$ matrix theorem of Ferreira, Dantas, and Moraes
at $n = 1$.

## Main declarations

- `DivisionRing.eq_zero_of_eq_neg_sq_mul_inv`: Vukman's skew degree-$2$ inversion theorem on
  noncommutative division rings of characteristic different from $2$.
- `DivisionRing.exists_commutative_ne_zero_eq_neg_sq_mul_inv`: formal differentiation on
  $\mathbb{Q}(X)$ as a nonzero commutative counterexample when noncommutativity is omitted.
- `Matrix.apply_unit_eq_zero_left_of_odd_zpow`, `Matrix.apply_unit_eq_zero_right_of_odd_zpow`,
  `Matrix.apply_eq_zero_of_sq_eq_self_of_forall_units`, `Matrix.eq_zero_of_forall_units_eq_zero`:
  vanishing on invertible matrices, idempotents, elementary matrices, and the full matrix algebra.
- `Matrix.eq_zero_of_odd_zpow_add_inv_fintype`, `Matrix.eq_zero_of_odd_zpow_add_inv`: odd-degree
  inversion identity characterization on $M_I(D)$ and $M_m(D)$.
- `Matrix.eq_zero_of_inv_mul_add_inv`: degree-$1$ inversion identity characterization on $M_n(D)$.
- `Matrix.ringChar_quaternion_real_ne_two`, `Matrix.not_isMulCommutative_matrix_two_quaternion`,
  `Matrix.quaternion_matrix_two_odd_zpow_eq_zero`: intended-domain non-vacuity checks on
  $M_2(\mathrm{Quaternion}\;\mathbb{R})$.

## Source correspondence

All labels refer to `main.tex` (`arXiv:2403.17970v1`):
- Introductory equation (`\label{vukman}`): `DivisionRing.eq_zero_of_eq_neg_sq_mul_inv`,
  `DivisionRing.exists_commutative_ne_zero_eq_neg_sq_mul_inv`
- Introductory theorem and equation (`\label{moraes}`): `Matrix.eq_zero_of_inv_mul_add_inv`
- Main odd-degree matrix theorem (`\label{t1}`, `\label{1}`):
  `Matrix.apply_unit_eq_zero_left_of_odd_zpow`, `Matrix.apply_unit_eq_zero_right_of_odd_zpow`,
  `Matrix.apply_eq_zero_of_sq_eq_self_of_forall_units`, `Matrix.eq_zero_of_forall_units_eq_zero`,
  `Matrix.eq_zero_of_odd_zpow_add_inv_fintype`, `Matrix.eq_zero_of_odd_zpow_add_inv`
-/

@[expose] public section

namespace Papers.arxiv_2403_17970

section VukmanSummary

open _root_.DivisionRing

namespace DivisionRing

private lemma two_ne_zero_of_ringChar_ne_two {D : Type*} [DivisionRing D]
    (hchar : ringChar D ≠ 2) : (2 : D) ≠ 0 := by
  intro h2
  have hdvd : ringChar D ∣ 2 := (ringChar.spec D 2).mp (by exact_mod_cast h2)
  have hle : ringChar D ≤ 2 := Nat.le_of_dvd (by decide : 0 < 2) hdvd
  have hne0 : ringChar D ≠ 0 := fun h0 ↦ by simp [h0] at hdvd
  have hne1 : ringChar D ≠ 1 := fun h1 ↦ not_subsingleton D (ringChar.ringChar_eq_one.mp h1)
  omega

/-- On a noncommutative division ring $D$ of characteristic different from $2$, any additive map
$f : D \to+ D$ satisfying $f(x) = -x^2 f(x^{-1})$ for all nonzero $x \in D$ vanishes
identically. -/
theorem eq_zero_of_eq_neg_sq_mul_inv {D : Type*} [DivisionRing D] (hchar : ringChar D ≠ 2)
    (hnc : ¬ IsMulCommutative D) {f : D →+ D}
    (hf : ∀ x : D, x ≠ 0 → f x = -x ^ 2 * f x⁻¹) : f = 0 :=
  eq_zero_of_add_sq_mul_inv (two_ne_zero_of_ringChar_ne_two hchar) hnc fun x hx ↦ by
    rw [hf x hx, neg_mul, neg_add_cancel]

/-- On the commutative rational function field $\mathbb{Q}(X)$, which has characteristic different
from $2$, there exists an additive map $f : \mathbb{Q}(X) \to+ \mathbb{Q}(X)$ satisfying
$f(x) = -x^2 f(x^{-1})$ for all nonzero $x \in \mathbb{Q}(X)$ with $f(X) \neq 0$, showing that the
noncommutativity hypothesis cannot be omitted on division rings. -/
theorem exists_commutative_ne_zero_eq_neg_sq_mul_inv :
    ∃ f : RatFunc ℚ →+ RatFunc ℚ,
      ringChar (RatFunc ℚ) ≠ 2 ∧
        (∀ x : RatFunc ℚ, x ≠ 0 → f x = -x ^ 2 * f x⁻¹) ∧
        f RatFunc.X ≠ 0 := by
  refine ⟨ratFuncDerivAddHom ℚ, ?_, fun x hx ↦ ?_, ?_⟩
  · intro hchar
    have hcast : (ringChar (RatFunc ℚ) : RatFunc ℚ) = 0 := ringChar.Nat.cast_ringChar
    rw [hchar] at hcast
    norm_num at hcast
  · rw [neg_mul]
    exact eq_neg_of_add_eq_zero_left (ratFuncDerivAddHom_add_sq_mul_inv ℚ hx)
  · rw [ratFuncDerivAddHom_rat_X]
    exact one_ne_zero

end DivisionRing

end VukmanSummary

section OddDegreeMatrixUnits

open _root_.Matrix

namespace Matrix

private lemma units_inv_neg {R : Type*} [Ring R] (x : Rˣ) : (-x)⁻¹ = -(x⁻¹) :=
  inv_eq_of_mul_eq_one_right (by rw [neg_mul_neg, mul_inv_cancel])

private lemma units_neg_zpow_of_odd {R : Type*} [Ring R] (x : Rˣ) {k : ℤ} (hk : Odd k) :
    (-x) ^ k = -(x ^ k) := by
  obtain ⟨m, rfl⟩ := hk
  have hcomm : Commute (-1 : Rˣ) x := by
    change (-1 : Rˣ) * x = x * (-1 : Rˣ)
    rw [neg_one_mul, mul_neg_one]
  have hneg1 : (-1 : Rˣ) ^ (2 * m + 1) = -1 := by
    rw [zpow_add, zpow_one, zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow, one_mul]
  rw [neg_eq_neg_one_mul x, hcomm.mul_zpow, hneg1, neg_one_mul]

private lemma eq_zero_of_add_self_eq_zero {I D : Type*} [DivisionRing D]
    (hchar : ringChar D ≠ 2) {y : Matrix I I D} (hy : y + y = 0) : y = 0 := by
  have h2 : (2 : D) ≠ 0 := DivisionRing.two_ne_zero_of_ringChar_ne_two hchar
  have hsmul : (2 : D) • y = 0 := by rwa [two_smul]
  calc y = (2 : D)⁻¹ • (2 : D) • y := (inv_smul_smul₀ h2 y).symm
    _ = 0 := by rw [hsmul, smul_zero]

variable {I D : Type*} [Fintype I] [DecidableEq I] [DivisionRing D]

/-- Let $D$ be a division ring of characteristic different from $2$, let $I$ be a finite decidable
index type, and let $n$ be an odd integer. If additive maps $f, g : M_I(D) \to+ M_I(D)$ satisfy
$x^{-n} f(x) + g(x^{-1}) = 0$ for every invertible matrix $x \in M_I(D)^\times$, then $f(x) = 0$
for every $x \in M_I(D)^\times$. -/
theorem apply_unit_eq_zero_left_of_odd_zpow (hchar : ringChar D ≠ 2) {n : ℤ} (hn : Odd n)
    {f g : Matrix I I D →+ Matrix I I D}
    (hfg : ∀ x : (Matrix I I D)ˣ,
      ((x ^ (-n) : (Matrix I I D)ˣ) : Matrix I I D) * f x + g (x⁻¹ : (Matrix I I D)ˣ) = 0)
    (x : (Matrix I I D)ˣ) : f x = 0 := by
  have hpos := hfg x
  have hneg := hfg (-x)
  rw [units_neg_zpow_of_odd x hn.neg, Units.val_neg, Units.val_neg x, map_neg, neg_mul_neg,
    units_inv_neg, Units.val_neg, map_neg] at hneg
  have hsum : (((x ^ (-n) : (Matrix I I D)ˣ) : Matrix I I D) * f x) +
      (((x ^ (-n) : (Matrix I I D)ˣ) : Matrix I I D) * f x) = 0 := by
    linear_combination (norm := abel) hpos + hneg
  have hprod : ((x ^ (-n) : (Matrix I I D)ˣ) : Matrix I I D) * f x = 0 :=
    eq_zero_of_add_self_eq_zero hchar hsum
  have hmul := congrArg ((((x ^ n : (Matrix I I D)ˣ) : Matrix I I D)) * ·) hprod
  rwa [mul_zero, ← mul_assoc, zpow_neg, Units.mul_inv, one_mul] at hmul

/-- Let $D$ be a division ring of characteristic different from $2$, let $I$ be a finite decidable
index type, and let $n$ be an odd integer. If additive maps $f, g : M_I(D) \to+ M_I(D)$ satisfy
$x^{-n} f(x) + g(x^{-1}) = 0$ for every invertible matrix $x \in M_I(D)^\times$, then $g(x) = 0$
for every $x \in M_I(D)^\times$. -/
theorem apply_unit_eq_zero_right_of_odd_zpow (hchar : ringChar D ≠ 2) {n : ℤ} (hn : Odd n)
    {f g : Matrix I I D →+ Matrix I I D}
    (hfg : ∀ x : (Matrix I I D)ˣ,
      ((x ^ (-n) : (Matrix I I D)ˣ) : Matrix I I D) * f x + g (x⁻¹ : (Matrix I I D)ˣ) = 0)
    (x : (Matrix I I D)ˣ) : g x = 0 := by
  have hinv := hfg x⁻¹
  rwa [apply_unit_eq_zero_left_of_odd_zpow hchar hn hfg x⁻¹, mul_zero, zero_add, inv_inv] at hinv

/-- Let $D$ be a division ring of characteristic different from $2$ and let $I$ be a finite
decidable index type. Any additive map $h : M_I(D) \to+ M_I(D)$ vanishing on all invertible
matrices also vanishes on every idempotent matrix $x \in M_I(D)$ satisfying $x^2 = x$. -/
theorem apply_eq_zero_of_sq_eq_self_of_forall_units (hchar : ringChar D ≠ 2)
    {h : Matrix I I D →+ Matrix I I D} (hunit : ∀ u : (Matrix I I D)ˣ, h u = 0)
    {x : Matrix I I D} (hx : x ^ 2 = x) : h x = 0 := by
  have hsq : (1 - (x + x)) * (1 - (x + x)) = 1 := by
    linear_combination (norm := noncomm_ring) 4 * hx
  let u : (Matrix I I D)ˣ := ⟨1 - (x + x), 1 - (x + x), hsq, hsq⟩
  have hu : h (1 - (x + x)) = 0 := hunit u
  have h1 : h 1 = 0 := hunit 1
  rw [map_sub, h1, zero_sub, map_add, neg_eq_zero] at hu
  exact eq_zero_of_add_self_eq_zero hchar hu

private lemma one_add_single_diag_mul_eq_one (i : I) {b c : D} (hbc : b + c + b * c = 0) :
    (1 + single i i b) * (1 + single i i c) = 1 := by
  calc (1 + single i i b) * (1 + single i i c)
    _ = 1 + (single i i b + single i i c + single i i b * single i i c) := by noncomm_ring
    _ = 1 + single i i (b + c + b * c) := by
        rw [single_mul_single_same, ← single_add, ← single_add]
    _ = 1 := by rw [hbc, single_zero, add_zero]

/-- Let $D$ be a division ring of characteristic different from $2$ and let $I$ be a finite
decidable index type. Any additive map $h : M_I(D) \to+ M_I(D)$ vanishing on all invertible
matrices vanishes identically on $M_I(D)$. -/
theorem eq_zero_of_forall_units_eq_zero (hchar : ringChar D ≠ 2)
    {h : Matrix I I D →+ Matrix I I D} (hunit : ∀ u : (Matrix I I D)ˣ, h u = 0) : h = 0 := by
  have h1 : h 1 = 0 := hunit 1
  have hdiag_one (i : I) : h (single i i 1) = 0 :=
    apply_eq_zero_of_sq_eq_self_of_forall_units hchar hunit (by
      rw [sq, single_mul_single_same, mul_one])
  have hsingle (i j : I) (a : D) : h (single i j a) = 0 := by
    by_cases hij : i = j
    · subst hij
      by_cases ha : a = 0
      · simp [ha]
      · have hprod₁ : (1 + single i i (a - 1)) * (1 + single i i (a⁻¹ - 1)) = 1 :=
          one_add_single_diag_mul_eq_one i (by
            calc (a - 1) + (a⁻¹ - 1) + (a - 1) * (a⁻¹ - 1)
              _ = a * a⁻¹ - 1 := by noncomm_ring
              _ = 0 := by rw [mul_inv_cancel₀ ha, sub_self])
        have hprod₂ : (1 + single i i (a⁻¹ - 1)) * (1 + single i i (a - 1)) = 1 :=
          one_add_single_diag_mul_eq_one i (by
            calc (a⁻¹ - 1) + (a - 1) + (a⁻¹ - 1) * (a - 1)
              _ = a⁻¹ * a - 1 := by noncomm_ring
              _ = 0 := by rw [inv_mul_cancel₀ ha, sub_self])
        let u : (Matrix I I D)ˣ := ⟨1 + single i i (a - 1), 1 + single i i (a⁻¹ - 1),
          hprod₁, hprod₂⟩
        have hu : h (1 + single i i (a - 1)) = 0 := hunit u
        rw [map_add, h1, zero_add, sub_eq_add_neg, single_add, ← single_neg, map_add, map_neg,
          hdiag_one i, neg_zero, add_zero] at hu
        exact hu
    · have hnilp : single i j a * single i j a = 0 := by simp [Ne.symm hij]
      have hprod₁ : (1 + single i j a) * (1 - single i j a) = 1 := by
        linear_combination (norm := noncomm_ring) -hnilp
      have hprod₂ : (1 - single i j a) * (1 + single i j a) = 1 := by
        linear_combination (norm := noncomm_ring) -hnilp
      let u : (Matrix I I D)ˣ := ⟨1 + single i j a, 1 - single i j a, hprod₁, hprod₂⟩
      have hu : h (1 + single i j a) = 0 := hunit u
      rwa [map_add, h1, zero_add] at hu
  ext x i j
  rw [matrix_eq_sum_single x, map_sum]
  simp [map_sum, hsingle]

/-- Let $D$ be a division ring of characteristic different from $2$, let $I$ be a finite decidable
index type, and let $n$ be an odd integer. If additive maps $f, g : M_I(D) \to+ M_I(D)$ satisfy
$x^{-n} f(x) + g(x^{-1}) = 0$ for every invertible matrix $x \in M_I(D)^\times$, then $f = 0$ and
$g = 0$. -/
theorem eq_zero_of_odd_zpow_add_inv_fintype (hchar : ringChar D ≠ 2) {n : ℤ} (hn : Odd n)
    {f g : Matrix I I D →+ Matrix I I D}
    (hfg : ∀ x : (Matrix I I D)ˣ,
      ((x ^ (-n) : (Matrix I I D)ˣ) : Matrix I I D) * f x + g (x⁻¹ : (Matrix I I D)ˣ) = 0) :
    f = 0 ∧ g = 0 :=
  ⟨eq_zero_of_forall_units_eq_zero hchar (apply_unit_eq_zero_left_of_odd_zpow hchar hn hfg),
   eq_zero_of_forall_units_eq_zero hchar (apply_unit_eq_zero_right_of_odd_zpow hchar hn hfg)⟩

end Matrix

end OddDegreeMatrixUnits

section FinMatrixTheorems

namespace Matrix

variable {D : Type*} [DivisionRing D]

/-- Let $D$ be a division ring of characteristic different from $2$, let $m \in \mathbb{N}$, and
let $n$ be an odd integer. If additive maps $f, g : M_m(D) \to+ M_m(D)$ satisfy
$x^{-n} f(x) + g(x^{-1}) = 0$ for every invertible matrix $x \in M_m(D)^\times$, then $f = 0$ and
$g = 0$. -/
theorem eq_zero_of_odd_zpow_add_inv (hchar : ringChar D ≠ 2) {m : ℕ} {n : ℤ} (hn : Odd n)
    {f g : Matrix (Fin m) (Fin m) D →+ Matrix (Fin m) (Fin m) D}
    (hfg : ∀ x : (Matrix (Fin m) (Fin m) D)ˣ,
      ((x ^ (-n) : (Matrix (Fin m) (Fin m) D)ˣ) : Matrix (Fin m) (Fin m) D) * f x +
        g (x⁻¹ : (Matrix (Fin m) (Fin m) D)ˣ) = 0) :
    f = 0 ∧ g = 0 :=
  eq_zero_of_odd_zpow_add_inv_fintype hchar hn hfg

/-- Let $D$ be a division ring of characteristic different from $2$ and let $n \in \mathbb{N}$. If
additive maps $f, g : M_n(D) \to+ M_n(D)$ satisfy $x^{-1} f(x) + g(x^{-1}) = 0$ for every
invertible matrix $x \in M_n(D)^\times$, then $f = 0$ and $g = 0$. -/
theorem eq_zero_of_inv_mul_add_inv (hchar : ringChar D ≠ 2) {n : ℕ}
    {f g : Matrix (Fin n) (Fin n) D →+ Matrix (Fin n) (Fin n) D}
    (hfg : ∀ x : (Matrix (Fin n) (Fin n) D)ˣ,
      ((x⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ) : Matrix (Fin n) (Fin n) D) * f x +
        g (x⁻¹ : (Matrix (Fin n) (Fin n) D)ˣ) = 0) :
    f = 0 ∧ g = 0 :=
  eq_zero_of_odd_zpow_add_inv hchar odd_one fun x ↦ by simpa only [zpow_neg_one] using hfg x

end Matrix

end FinMatrixTheorems

section QuaternionMatrixBenchmark

open _root_.Matrix

namespace Matrix

/-- The division ring $\mathrm{Quaternion}\;\mathbb{R}$ of real quaternions has characteristic
different from $2$. -/
theorem ringChar_quaternion_real_ne_two : ringChar (Quaternion ℝ) ≠ 2 := by
  intro hchar
  have hcast : (ringChar (Quaternion ℝ) : Quaternion ℝ) = 0 := ringChar.Nat.cast_ringChar
  rw [hchar, Nat.cast_two, ← one_add_one_eq_two] at hcast
  have hre := congrArg QuaternionAlgebra.re hcast
  simp only [QuaternionAlgebra.re_add, QuaternionAlgebra.re_one, QuaternionAlgebra.re_zero] at hre
  norm_num at hre

/-- The $2 \times 2$ matrix algebra $M_2(\mathrm{Quaternion}\;\mathbb{R})$ over the real
quaternions is noncommutative. -/
theorem not_isMulCommutative_matrix_two_quaternion :
    ¬ IsMulCommutative (Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) := by
  intro hcomm
  refine _root_.DivisionRing.not_isMulCommutative_quaternion
    (by norm_num : (2 : ℝ) ≠ 0) ⟨⟨fun a b ↦ ?_⟩⟩
  have hmat := hcomm.is_comm.comm
    (single (0 : Fin 2) 0 a) (single (0 : Fin 2) 0 b)
  rw [single_mul_single_same, single_mul_single_same] at hmat
  simpa using congr_fun (congr_fun hmat 0) 0

/-- On the $2 \times 2$ real quaternion matrix algebra $M_2(\mathrm{Quaternion}\;\mathbb{R})$, any
additive maps $f, g : M_2(\mathrm{Quaternion}\;\mathbb{R}) \to+
M_2(\mathrm{Quaternion}\;\mathbb{R})$ satisfying $x^{-3} f(x) + g(x^{-1}) = 0$ for every invertible
matrix $x \in M_2(\mathrm{Quaternion}\;\mathbb{R})^\times$ vanish identically. -/
theorem quaternion_matrix_two_odd_zpow_eq_zero
    {f g : Matrix (Fin 2) (Fin 2) (Quaternion ℝ) →+ Matrix (Fin 2) (Fin 2) (Quaternion ℝ)}
    (hfg : ∀ x : (Matrix (Fin 2) (Fin 2) (Quaternion ℝ))ˣ,
      ((x ^ (-3 : ℤ) : (Matrix (Fin 2) (Fin 2) (Quaternion ℝ))ˣ) :
          Matrix (Fin 2) (Fin 2) (Quaternion ℝ)) * f x +
        g (x⁻¹ : (Matrix (Fin 2) (Fin 2) (Quaternion ℝ))ˣ) = 0) :
    f = 0 ∧ g = 0 :=
  eq_zero_of_odd_zpow_add_inv ringChar_quaternion_real_ne_two ⟨1, by norm_num⟩ hfg

end Matrix

end QuaternionMatrixBenchmark

end Papers.arxiv_2403_17970

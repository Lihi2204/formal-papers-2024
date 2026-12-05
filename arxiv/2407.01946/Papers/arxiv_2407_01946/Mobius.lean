module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Han, Keli Pu, "The characterization of
   hyper-bent function with multiple trace terms in the extension field", arXiv:2407.01946 (v1),
   https://arxiv.org/abs/2407.01946. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01946.Defs

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Möbius Parameterization of $U_{2^m + 1}$ and Multiple-Trace Boolean Functions

This module formalizes the Möbius transformation parameterizing the cyclic subgroup $U_{2^m + 1}$
of $(2^m + 1)$-st roots of unity in $\mathbb{F}_{2^{2m}}$ via $\mathbb{F}_{2^m} \cup \{\infty\}$,
the reciprocal-sum identities for $u + u^{-1}$ and $u_0 u + (u_0 u)^{-1}$, the decomposition
$a_r = a'_r + a''_r u_0^r$ over $\mathbb{F}_{2^m}$, and the multiple-trace Boolean functions
$f_{a_r}(x)$ and $f^{(r)}_{a_r, b}(x)$.

## Main declarations

* `Papers.arxiv_2407_01946.mobiusEval`,
  `Papers.arxiv_2407_01946.mobiusEval_bijective_of_det_ne_zero`: fractional linear transformation
  on $\mathbb{F}_{2^m} \cup \{\infty\}$ and its bijectivity when $ad + bc \ne 0$.
* `Papers.arxiv_2407_01946.mobiusRootEquiv`: bijection $\mathbb{F}_{2^m} \cup \{\infty\} \simeq
  U_{2^m + 1}$ sending $\infty \mapsto 1$ and $x \mapsto \frac{(u_0 + 1)x + 1}{(u_0 + 1)x + u_0}$.
* `Papers.arxiv_2407_01946.mobiusRho`, `Papers.arxiv_2407_01946.mobiusRootVal_add_inv`,
  `Papers.arxiv_2407_01946.mul_mobiusRootVal_add_inv`: parameter $\rho_0 = u_0 / (1 + u_0^2)$
  and the two reciprocal-sum identities.
* `Papers.arxiv_2407_01946.coeffPrime`, `Papers.arxiv_2407_01946.coeffDoublePrime`,
  `Papers.arxiv_2407_01946.unit_pow_add_inv_pow_ne_zero_of_orderOf_eq`: subfield coefficients
  $a'_r, a''_r \in \mathbb{F}_{2^m}$ satisfying $a_r = a'_r + a''_r u_0^r$ and denominator
  nonvanishing for primitive $(2^m + 1)$-st roots of unity.
* `Papers.arxiv_2407_01946.multiTraceFun`, `Papers.arxiv_2407_01946.multiTraceFourFun`,
  `Papers.arxiv_2407_01946.dicksonTraceFun`, `Papers.arxiv_2407_01946.auxTraceFun`,
  `Papers.arxiv_2407_01946.auxTraceOneFun`: multiple-trace Boolean functions and their
  Dickson-polynomial reductions on $\mathbb{F}_{2^m}$.

## Source correspondence

Corresponds to `cas-sc-template.tex` Sections 2.1--2.2 and Section 3:
* Primitive-element vector weight criterion (Section 2.1, line 286).
* Möbius transformations and Eqs. (2)--(4) (Section 2.2, lines 293--308).
* Multiple-trace Boolean functions Eqs. (5)--(6), auxiliary functions $g_{a'_r}$, $g_{a_r, b}$,
  $g_{a_r, 1}$, and the subfield specialization identities of Remark 3.2 (Section 3, lines
  320--340, 363, 419, 421--423).

## Formalization Notes

In Section 3 (line 340), $a'_r$ was written with $u^{-r}$ in place of $u_0^{-r}$; line 423 gives
the intended $u_0^{-r}$, which is used throughout. In Section 2.1 (line 286), the primitive-element
vector weight criterion requires $m \ge 3$ (failing at $m = 1$).
-/

public section

namespace Papers.arxiv_2407_01946

/-! ### 1. Möbius Transformations and Parameterization of $U_{2^m + 1}$ -/

section Mobius

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- Fractional linear (Möbius) transformation $x \mapsto \frac{ax + b}{cx + d}$ on
$\mathbb{F}_{2^m} \cup \{\infty\}$ (`Option (subFieldM F m)`). -/
noncomputable def mobiusEval {m : ℕ} (a b c d : subFieldM F m)
    (x : Option (subFieldM F m)) : Option (subFieldM F m) :=
  let _ := Classical.decEq (subFieldM F m)
  match x with
  | none => if c = 0 then none else some (a / c)
  | some z => if c * z + d = 0 then none else some ((a * z + b) / (c * z + d))

/-- Definitional unfolding of `mobiusEval` at `none`. -/
lemma mobiusEval_none {m : ℕ} (a b c d : subFieldM F m) [Decidable (c = 0)] :
    mobiusEval a b c d none = if c = 0 then none else some (a / c) := by
  unfold mobiusEval
  simp only
  split_ifs with h1
  · rfl
  · rfl

/-- Definitional unfolding of `mobiusEval` at `some z`. -/
lemma mobiusEval_some {m : ℕ} (a b c d z : subFieldM F m) [Decidable (c * z + d = 0)] :
    mobiusEval a b c d (some z) =
      if c * z + d = 0 then none else some ((a * z + b) / (c * z + d)) := by
  unfold mobiusEval
  simp only
  split_ifs with h1
  · rfl
  · rfl

private lemma mobiusEval_comp_inv [CharP F 2] {m : ℕ} {a b c d : subFieldM F m}
    (hdet : a * d + b * c ≠ 0) (x : Option (subFieldM F m)) :
    mobiusEval d b c a (mobiusEval a b c d x) = x := by
  classical
  have h2 : ∀ z : subFieldM F m, z + z = 0 := fun z ↦
    Subtype.ext (CharTwo.add_self_eq_zero (x := (z : F)))
  have htwo : ∀ z : subFieldM F m, (2 : subFieldM F m) * z = 0 := fun z ↦ by
    rw [two_mul, h2 z]
  cases x with
  | none =>
      rw [mobiusEval_none]
      by_cases hc : c = 0
      · simp only [hc, ↓reduceIte, mobiusEval_none]
      · simp only [hc, ↓reduceIte, mobiusEval_some]
        have hzero : c * (a / c) + a = 0 := by
          rw [mul_div_cancel₀ _ hc, h2 a]
        simp [hzero]
  | some z =>
      rw [mobiusEval_some]
      by_cases hcz : c * z + d = 0
      · have hc : c ≠ 0 := by
          intro h0
          rw [h0, zero_mul, zero_add] at hcz
          rw [h0, hcz, mul_zero, mul_zero, add_zero] at hdet
          exact hdet rfl
        have hz : d / c = z := by
          have hczd : c * z = d := add_right_cancel (hcz.trans (h2 d).symm)
          exact (div_eq_iff hc).mpr (by rw [mul_comm, hczd])
        simp [hcz, mobiusEval_none, hc, hz]
      · simp only [hcz, ↓reduceIte, mobiusEval_some]
        have hden_eq : c * ((a * z + b) / (c * z + d)) + a = (a * d + b * c) / (c * z + d) := by
          rw [mul_div_assoc', div_add' _ _ _ hcz]
          congr 1
          have h2b := htwo (a * c * z)
          linear_combination h2b
        have hden2 : c * ((a * z + b) / (c * z + d)) + a ≠ 0 := by
          rw [hden_eq]
          exact div_ne_zero hdet hcz
        have hnum_eq : d * ((a * z + b) / (c * z + d)) + b =
            ((a * d + b * c) * z) / (c * z + d) := by
          rw [mul_div_assoc', div_add' _ _ _ hcz]
          congr 1
          have h2a := htwo (b * d)
          linear_combination h2a
        simp only [hden2, ↓reduceIte]
        congr 1
        rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hcz, mul_div_cancel_left₀ _ hdet]

/-- A Möbius transformation $x \mapsto \frac{ax + b}{cx + d}$ with $a, b, c, d \in \mathbb{F}_{2^m}$
and $ad + bc \ne 0$ is a bijection on $\mathbb{F}_{2^m} \cup \{\infty\}$
(Section 2.2, lines 294--296). -/
theorem mobiusEval_bijective_of_det_ne_zero [CharP F 2] {m : ℕ} {a b c d : subFieldM F m}
    (hdet : a * d + b * c ≠ 0) :
    Function.Bijective (mobiusEval a b c d) := by
  have hdet' : d * a + b * c ≠ 0 := by rwa [mul_comm d a]
  exact Function.bijective_iff_has_inverse.mpr
    ⟨mobiusEval d b c a, mobiusEval_comp_inv hdet, mobiusEval_comp_inv hdet'⟩

omit [Algebra (ZMod 2) F] in
/-- Helper: for $u_0 \in U_{2^m + 1} \setminus \{1\}$, $u_0 + 1 \ne 0$ in characteristic $2$. -/
private lemma val_add_one_ne_zero_of_ne_one [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m}
    (hu₀ : u₀ ≠ 1) :
    ((u₀ : Fˣ) : F) + 1 ≠ 0 := by
  intro h0
  apply hu₀
  ext
  have hsum : ((u₀ : Fˣ) : F) + 1 = 1 + 1 :=
    h0.trans (CharTwo.add_self_eq_zero (x := (1 : F))).symm
  exact add_right_cancel hsum

/-- For $u_0 \in U_{2^m + 1} \setminus \{1\}$ and $x \in \mathbb{F}_{2^m}$, the denominator
$(u_0 + 1)x + u_0$ is nonzero. -/
lemma mobiusRoot_denom_ne_zero [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : subFieldM F m) :
    (((u₀ : Fˣ) : F) + 1) * (x : F) + ((u₀ : Fˣ) : F) ≠ 0 := by
  intro h
  have hu1 := val_add_one_ne_zero_of_ne_one hu₀
  have hx : (x : F) = ((u₀ : Fˣ) : F) / (((u₀ : Fˣ) : F) + 1) := by
    apply mul_left_cancel₀ hu1
    have h1 : (((u₀ : Fˣ) : F) + 1) * (x : F) = ((u₀ : Fˣ) : F) :=
      add_right_cancel (h.trans (CharTwo.add_self_eq_zero (x := ((u₀ : Fˣ) : F))).symm)
    rw [h1, mul_div_cancel₀ _ hu1]
  have hx2m : (x : F) ^ (2 ^ m) = (x : F) := mem_subFieldM_iff.mp x.2
  have hu2m : ((u₀ : Fˣ) : F) ^ (2 ^ m) = ((u₀ : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u₀.2
  rw [hx, div_pow, add_pow_char_pow, one_pow, hu2m] at hx2m
  have hinv_ne : ((u₀ : Fˣ) : F)⁻¹ + 1 ≠ 0 := by
    intro h0
    apply hu1
    have hmul : ((u₀ : Fˣ) : F) * (((u₀ : Fˣ) : F)⁻¹ + 1) = 0 := by rw [h0, mul_zero]
    rw [mul_add, mul_inv_cancel₀ u₀.1.ne_zero, mul_one, add_comm] at hmul
    exact hmul
  have hcross : ((u₀ : Fˣ) : F)⁻¹ * (((u₀ : Fˣ) : F) + 1) =
      ((u₀ : Fˣ) : F) * (((u₀ : Fˣ) : F)⁻¹ + 1) :=
    (div_eq_div_iff hinv_ne hu1).mp hx2m
  rw [mul_add, inv_mul_cancel₀ u₀.1.ne_zero, mul_one,
    mul_add, mul_inv_cancel₀ u₀.1.ne_zero, mul_one] at hcross
  have hinv_eq : ((u₀ : Fˣ) : F)⁻¹ = ((u₀ : Fˣ) : F) := add_left_cancel hcross
  have hsq : ((u₀ : Fˣ) : F) ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (((u₀ : Fˣ) : F) * ·) hinv_eq.symm).trans (mul_inv_cancel₀ u₀.1.ne_zero)
  have hsq0 : (((u₀ : Fˣ) : F) + 1) ^ 2 = 0 := by
    rw [add_pow_char, one_pow, hsq, CharTwo.add_self_eq_zero]
  exact hu1 (eq_zero_of_pow_eq_zero hsq0)

/-- For $u_0 \in U_{2^m + 1} \setminus \{1\}$ and $x \in \mathbb{F}_{2^m}$, the numerator
$(u_0 + 1)x + 1$ is nonzero. -/
lemma mobiusRoot_numer_ne_zero [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : subFieldM F m) :
    (((u₀ : Fˣ) : F) + 1) * (x : F) + 1 ≠ 0 := by
  intro h
  have hu1 := val_add_one_ne_zero_of_ne_one hu₀
  have hx : (x : F) = 1 / (((u₀ : Fˣ) : F) + 1) := by
    apply mul_left_cancel₀ hu1
    have h1 : (((u₀ : Fˣ) : F) + 1) * (x : F) = 1 :=
      add_right_cancel (h.trans (CharTwo.add_self_eq_zero (x := (1 : F))).symm)
    rw [h1, mul_div_cancel₀ _ hu1]
  have hx2m : (x : F) ^ (2 ^ m) = (x : F) := mem_subFieldM_iff.mp x.2
  have hu2m : ((u₀ : Fˣ) : F) ^ (2 ^ m) = ((u₀ : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u₀.2
  rw [hx, div_pow, one_pow, add_pow_char_pow, one_pow, hu2m] at hx2m
  have hinv_ne : ((u₀ : Fˣ) : F)⁻¹ + 1 ≠ 0 := by
    intro h0
    apply hu1
    have hmul : ((u₀ : Fˣ) : F) * (((u₀ : Fˣ) : F)⁻¹ + 1) = 0 := by rw [h0, mul_zero]
    rw [mul_add, mul_inv_cancel₀ u₀.1.ne_zero, mul_one, add_comm] at hmul
    exact hmul
  have hcross : 1 * (((u₀ : Fˣ) : F) + 1) = 1 * (((u₀ : Fˣ) : F)⁻¹ + 1) :=
    (div_eq_div_iff hinv_ne hu1).mp hx2m
  simp only [one_mul] at hcross
  have hinv_eq : ((u₀ : Fˣ) : F)⁻¹ = ((u₀ : Fˣ) : F) := (add_right_cancel hcross).symm
  have hsq : ((u₀ : Fˣ) : F) ^ 2 = 1 := by
    rw [sq]
    exact (congrArg (((u₀ : Fˣ) : F) * ·) hinv_eq.symm).trans (mul_inv_cancel₀ u₀.1.ne_zero)
  have hsq0 : (((u₀ : Fˣ) : F) + 1) ^ 2 = 0 := by
    rw [add_pow_char, one_pow, hsq, CharTwo.add_self_eq_zero]
  exact hu1 (eq_zero_of_pow_eq_zero hsq0)

/-- The Möbius map $\mathbb{F}_{2^m} \cup \{\infty\} \to F$ sending $\infty \mapsto 1$ and
$x \mapsto \frac{(u_0 + 1)x + 1}{(u_0 + 1)x + u_0}$. -/
def mobiusRootVal {m : ℕ} (u₀ : unitSubgroup F m) (x : Option (subFieldM F m)) : F :=
  match x with
  | none => 1
  | some z =>
      ((((u₀ : Fˣ) : F) + 1) * (z : F) + 1) /
        ((((u₀ : Fˣ) : F) + 1) * (z : F) + ((u₀ : Fˣ) : F))

@[simp]
lemma mobiusRootVal_none {m : ℕ} (u₀ : unitSubgroup F m) :
    mobiusRootVal u₀ none = 1 := by
  unfold mobiusRootVal
  rfl

@[simp]
lemma mobiusRootVal_some {m : ℕ} (u₀ : unitSubgroup F m) (z : subFieldM F m) :
    mobiusRootVal u₀ (some z) =
      ((((u₀ : Fˣ) : F) + 1) * (z : F) + 1) /
        ((((u₀ : Fˣ) : F) + 1) * (z : F) + ((u₀ : Fˣ) : F)) := by
  unfold mobiusRootVal
  rfl

/-- For $u_0 \in U_{2^m + 1} \setminus \{1\}$, `mobiusRootVal u₀ x` is nonzero for all
$x \in \mathbb{F}_{2^m} \cup \{\infty\}$. -/
lemma mobiusRootVal_ne_zero [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : Option (subFieldM F m)) :
    mobiusRootVal u₀ x ≠ 0 := by
  cases x with
  | none => exact one_ne_zero
  | some z =>
      exact div_ne_zero (mobiusRoot_numer_ne_zero hu₀ z) (mobiusRoot_denom_ne_zero hu₀ z)

/-- For $u_0 \in U_{2^m + 1} \setminus \{1\}$, `mobiusRootVal u₀ x` lies in $U_{2^m + 1}$. -/
lemma mobiusRootVal_mem_unitSubgroup [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : Option (subFieldM F m)) :
    Units.mk0 (mobiusRootVal u₀ x) (mobiusRootVal_ne_zero hu₀ x) ∈ unitSubgroup F m := by
  cases x with
  | none =>
      apply mem_unitSubgroup_of_coe_pow
      simp only [Units.val_mk0, mobiusRootVal_none, one_pow]
  | some z =>
      apply mem_unitSubgroup_of_coe_pow
      rw [pow_succ, Units.val_mk0, mobiusRootVal_some]
      have hz2m : (z : F) ^ (2 ^ m) = (z : F) := mem_subFieldM_iff.mp z.2
      have hu2m : ((u₀ : Fˣ) : F) ^ (2 ^ m) = ((u₀ : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u₀.2
      have hnum : ((((u₀ : Fˣ) : F) + 1) * (z : F) + 1) ^ (2 ^ m) =
          ((u₀ : Fˣ) : F)⁻¹ * ((((u₀ : Fˣ) : F) + 1) * (z : F) + ((u₀ : Fˣ) : F)) := by
        rw [add_pow_char_pow, mul_pow, add_pow_char_pow, one_pow, hu2m, hz2m]
        field_simp [u₀.1.ne_zero]
        ring
      have hden : ((((u₀ : Fˣ) : F) + 1) * (z : F) + ((u₀ : Fˣ) : F)) ^ (2 ^ m) =
          ((u₀ : Fˣ) : F)⁻¹ * ((((u₀ : Fˣ) : F) + 1) * (z : F) + 1) := by
        rw [add_pow_char_pow, mul_pow, add_pow_char_pow, one_pow, hu2m, hz2m]
        field_simp [u₀.1.ne_zero]
        ring
      rw [div_pow, hnum, hden]
      have hnum0 := mobiusRoot_numer_ne_zero hu₀ z
      have hden0 := mobiusRoot_denom_ne_zero hu₀ z
      field_simp [u₀.1.ne_zero, hnum0, hden0]

/-- For $z \in \mathbb{F}_{2^m}$ and $u_0 \in U_{2^m + 1} \setminus \{1\}$,
`mobiusRootVal u₀ (some z) ≠ 1`. -/
lemma mobiusRootVal_some_ne_one [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (z : subFieldM F m) :
    mobiusRootVal u₀ (some z) ≠ 1 := by
  intro h
  rw [mobiusRootVal_some, div_eq_one_iff_eq (mobiusRoot_denom_ne_zero hu₀ z)] at h
  have hu1 : ((u₀ : Fˣ) : F) = 1 := add_left_cancel h.symm
  exact hu₀ (Subtype.ext (Units.ext hu1))

/-- Injectivity of `mobiusRootVal u₀` on `Option (subFieldM F m)` when $u_0 \ne 1$. -/
lemma mobiusRootVal_injective [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) :
    Function.Injective (mobiusRootVal u₀) := by
  intro x₁ x₂ h
  cases x₁ with
  | none =>
      cases x₂ with
      | none => rfl
      | some z₂ => exact absurd h.symm (mobiusRootVal_some_ne_one hu₀ z₂)
  | some z₁ =>
      cases x₂ with
      | none => exact absurd h (mobiusRootVal_some_ne_one hu₀ z₁)
      | some z₂ =>
          congr 1
          apply Subtype.ext
          rw [mobiusRootVal_some, mobiusRootVal_some,
            div_eq_div_iff (mobiusRoot_denom_ne_zero hu₀ z₁) (mobiusRoot_denom_ne_zero hu₀ z₂)] at h
          have hu1 := val_add_one_ne_zero_of_ne_one hu₀
          have h2 : ∀ z : F, (2 : F) * z = 0 := fun z ↦ by simp [CharTwo.two_eq_zero]
          have hdiff : (((u₀ : Fˣ) : F) + 1) ^ 2 * ((z₁ : F) + (z₂ : F)) = 0 := by
            linear_combination h + h2 (((u₀ : Fˣ) : F) * (z₁ : F)) +
              h2 (((u₀ : Fˣ) : F) * (z₂ : F)) + h2 (((u₀ : Fˣ) : F) ^ 2 * (z₂ : F)) +
              h2 (z₁ : F)
          rcases mul_eq_zero.mp hdiff with hsq | hzdiff
          · exact absurd (eq_zero_of_pow_eq_zero hsq) hu1
          · exact CharTwo.add_eq_zero.mp hzdiff

/-- **Möbius parameterization of $U_{2^m + 1}$** (Section 2.2, Eq. (2)): for
$u_0 \in U_{2^m + 1} \setminus \{1\}$, the map $x \mapsto \frac{(u_0 + 1)x + 1}{(u_0 + 1)x + u_0}$
(with $\infty \mapsto 1$) is a bijection $\mathbb{F}_{2^m} \cup \{\infty\} \simeq U_{2^m + 1}$. -/
noncomputable def mobiusRootEquiv [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) :
    Option (subFieldM F m) ≃ unitSubgroup F m :=
  let _ := Fintype.ofFinite (subFieldM F m)
  let _ := Fintype.ofFinite (unitSubgroup F m)
  Equiv.ofBijective
    (fun x ↦ ⟨Units.mk0 (mobiusRootVal u₀ x) (mobiusRootVal_ne_zero hu₀ x),
      mobiusRootVal_mem_unitSubgroup hu₀ x⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x₁ x₂ h ↦
          mobiusRootVal_injective hu₀ (congrArg (fun u : unitSubgroup F m ↦ ((u : Fˣ) : F)) h),
        by
          rw [Fintype.card_option, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
            card_subFieldM hcard, card_unitSubgroup hcard]⟩)

@[simp]
lemma mobiusRootEquiv_none [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) :
    mobiusRootEquiv hcard hu₀ none = 1 := by
  rw [mobiusRootEquiv, Equiv.ofBijective_apply]
  ext
  rfl

lemma mobiusRootEquiv_some_val [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (z : subFieldM F m) :
    ((mobiusRootEquiv hcard hu₀ (some z) : unitSubgroup F m) : Fˣ) =
      Units.mk0 (mobiusRootVal u₀ (some z)) (mobiusRootVal_ne_zero hu₀ (some z)) := by
  rw [mobiusRootEquiv, Equiv.ofBijective_apply]

end Mobius

section MobiusNoAlg

variable {F : Type*} [Field F]

/-- Parameter $\rho_0 = \frac{u_0}{1 + u_0^2}$ associated to $u_0 \in U_{2^m + 1} \setminus \{1\}$
(Section 2.2, line 300). -/
def mobiusRho {m : ℕ} (u₀ : unitSubgroup F m) : F :=
  ((u₀ : Fˣ) : F) / (1 + ((u₀ : Fˣ) : F) ^ 2)

/-- Definitional unfolding of `mobiusRho`. -/
lemma mobiusRho_def {m : ℕ} (u₀ : unitSubgroup F m) :
    mobiusRho u₀ = ((u₀ : Fˣ) : F) / (1 + ((u₀ : Fˣ) : F) ^ 2) := by
  unfold mobiusRho
  rfl

/-- For $u_0 \in U_{2^m + 1} \setminus \{1\}$, $1 + u_0^2 \ne 0$. -/
lemma one_add_sq_ne_zero_of_ne_one [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) :
    1 + ((u₀ : Fˣ) : F) ^ 2 ≠ 0 := by
  intro h
  have hsq : (1 + ((u₀ : Fˣ) : F)) ^ 2 = 0 := by
    rw [add_pow_char, one_pow, h]
  have h1 : 1 + ((u₀ : Fˣ) : F) = 0 := eq_zero_of_pow_eq_zero hsq
  apply hu₀
  ext
  have h1' : ((u₀ : Fˣ) : F) + 1 = 1 + 1 := by
    rw [add_comm, h1, CharTwo.add_self_eq_zero]
  exact add_right_cancel h1'

/-- $\rho_0 \ne 0$ when $u_0 \in U_{2^m + 1} \setminus \{1\}$. -/
lemma mobiusRho_ne_zero [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) :
    mobiusRho u₀ ≠ 0 :=
  div_ne_zero u₀.1.ne_zero (one_add_sq_ne_zero_of_ne_one hu₀)

/-- Helper: $(1 + u_0^2)(x^2 + x + u_0/(1 + u_0^2)) = ((u_0 + 1)x + 1)((u_0 + 1)x + u_0)$
in characteristic $2$. -/
private lemma charTwo_mobius_quad_identity [CharP F 2] (u₀ x : F) (h1u0 : 1 + u₀ ^ 2 ≠ 0) :
    (1 + u₀ ^ 2) * (x ^ 2 + x + u₀ / (1 + u₀ ^ 2)) =
      ((u₀ + 1) * x + 1) * ((u₀ + 1) * x + u₀) := by
  field_simp [h1u0]
  have h2 : ∀ z : F, (2 : F) * z = 0 := fun z ↦ by simp [CharTwo.two_eq_zero]
  have h2a := h2 (u₀ * x)
  have h2b := h2 (u₀ * x ^ 2)
  linear_combination -h2a - h2b

end MobiusNoAlg

section MobiusRecip

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- $\rho_0 \in \mathbb{F}_{2^m}$ for $u_0 \in U_{2^m + 1} \setminus \{1\}$. -/
lemma mobiusRho_mem_subFieldM [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) :
    mobiusRho u₀ ∈ subFieldM F m := by
  rw [mem_subFieldM_iff, mobiusRho_def, div_pow, add_pow_char_pow, one_pow, ← pow_mul,
    mul_comm 2 (2 ^ m), pow_mul]
  have hu2m : ((u₀ : Fˣ) : F) ^ (2 ^ m) = ((u₀ : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u₀.2
  rw [hu2m]
  have hden1 : 1 + ((u₀ : Fˣ) : F) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_ne_one hu₀
  have hden2 : 1 + ((u₀ : Fˣ) : F)⁻¹ ^ 2 ≠ 0 := by
    intro h0
    apply hden1
    have hmul : ((u₀ : Fˣ) : F) ^ 2 * (1 + ((u₀ : Fˣ) : F)⁻¹ ^ 2) = 0 := by rw [h0, mul_zero]
    rw [mul_add, mul_one, ← mul_pow, mul_inv_cancel₀ u₀.1.ne_zero, one_pow, add_comm] at hmul
    exact hmul
  rw [div_eq_div_iff hden2 hden1]
  field_simp [u₀.1.ne_zero]
  ring

/-- For $u_0 \in U_{2^m + 1} \setminus \{1\}$ and $x \in \mathbb{F}_{2^m}$,
$x^2 + x + \rho_0 \ne 0$. -/
lemma sq_add_self_add_mobiusRho_ne_zero [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : subFieldM F m) :
    (x : F) ^ 2 + (x : F) + mobiusRho u₀ ≠ 0 := by
  intro h
  have hden1 : 1 + ((u₀ : Fˣ) : F) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_ne_one hu₀
  have hmul : (1 + ((u₀ : Fˣ) : F) ^ 2) * ((x : F) ^ 2 + (x : F) + mobiusRho u₀) = 0 := by
    rw [h, mul_zero]
  rw [mobiusRho_def, charTwo_mobius_quad_identity _ _ hden1] at hmul
  exact mul_ne_zero (mobiusRoot_numer_ne_zero hu₀ x) (mobiusRoot_denom_ne_zero hu₀ x) hmul

/-- **First reciprocal-sum identity** (Section 2.2, Eq. (3)): for
$u = \frac{(u_0 + 1)x + 1}{(u_0 + 1)x + u_0}$ with $x \in \mathbb{F}_{2^m}$,
$u + u^{-1} = \frac{1}{x^2 + x + \rho_0}$. -/
theorem mobiusRootVal_add_inv [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : subFieldM F m) :
    mobiusRootVal u₀ (some x) + (mobiusRootVal u₀ (some x))⁻¹ =
      1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀) := by
  rw [mobiusRootVal_some, mobiusRho_def]
  have hnum0 := mobiusRoot_numer_ne_zero hu₀ x
  have hden0 := mobiusRoot_denom_ne_zero hu₀ x
  have h1u0 : 1 + ((u₀ : Fˣ) : F) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_ne_one hu₀
  have hquad0 : (x : F) ^ 2 + (x : F) + ((u₀ : Fˣ) : F) / (1 + ((u₀ : Fˣ) : F) ^ 2) ≠ 0 := by
    simpa [mobiusRho_def] using sq_add_self_add_mobiusRho_ne_zero hu₀ x
  rw [inv_div, div_add_div _ _ hden0 hnum0,
    div_eq_div_iff (mul_ne_zero hden0 hnum0) hquad0, one_mul,
    mul_comm ((((u₀ : Fˣ) : F) + 1) * (x : F) + ((u₀ : Fˣ) : F))
      ((((u₀ : Fˣ) : F) + 1) * (x : F) + 1),
    ← charTwo_mobius_quad_identity _ _ h1u0]
  congr 1
  let u : F := ((u₀ : Fˣ) : F)
  let t : F := (x : F)
  change ((u + 1) * t + 1) * ((u + 1) * t + 1) + ((u + 1) * t + u) * ((u + 1) * t + u) =
    1 + u ^ 2
  rw [← sq ((u + 1) * t + 1), ← sq ((u + 1) * t + u)]
  have hsq1 : ((u + 1) * t + 1) ^ 2 = (u * t) ^ 2 + t ^ 2 + 1 := by
    rw [add_pow_char, mul_pow, add_pow_char, one_pow]
    ring
  have hsq2 : ((u + 1) * t + u) ^ 2 = (u * t) ^ 2 + t ^ 2 + u ^ 2 := by
    rw [add_pow_char, mul_pow, add_pow_char]
    ring
  rw [hsq1, hsq2]
  have c1 : (u * t) ^ 2 + (u * t) ^ 2 = 0 := CharTwo.add_self_eq_zero (x := (u * t) ^ 2)
  have c2 : t ^ 2 + t ^ 2 = 0 := CharTwo.add_self_eq_zero (x := t ^ 2)
  linear_combination c1 + c2

/-- **Second reciprocal-sum identity** (Section 2.2, Eq. (4)): for
$u = \frac{(u_0 + 1)x + 1}{(u_0 + 1)x + u_0}$ with $x \in \mathbb{F}_{2^m}$,
$u_0 u + (u_0 u)^{-1} = \frac{x^2}{\rho_0 (x^2 + x + \rho_0)}$. -/
theorem mul_mobiusRootVal_add_inv [CharP F 2] {m : ℕ} {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1)
    (x : subFieldM F m) :
    ((u₀ : Fˣ) : F) * mobiusRootVal u₀ (some x) +
        (((u₀ : Fˣ) : F) * mobiusRootVal u₀ (some x))⁻¹ =
      (x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀)) := by
  rw [mobiusRootVal_some, mobiusRho_def]
  have hnum0 := mobiusRoot_numer_ne_zero hu₀ x
  have hden0 := mobiusRoot_denom_ne_zero hu₀ x
  have h1u0 : 1 + ((u₀ : Fˣ) : F) ^ 2 ≠ 0 := one_add_sq_ne_zero_of_ne_one hu₀
  have hquad0 : (x : F) ^ 2 + (x : F) + ((u₀ : Fˣ) : F) / (1 + ((u₀ : Fˣ) : F) ^ 2) ≠ 0 := by
    simpa [mobiusRho_def] using sq_add_self_add_mobiusRho_ne_zero hu₀ x
  have hprod0 : ((u₀ : Fˣ) : F) *
      ((((u₀ : Fˣ) : F) + 1) * (x : F) + 1) ≠ 0 := mul_ne_zero u₀.1.ne_zero hnum0
  rw [mul_div_assoc', inv_div, div_add_div _ _ hden0 hprod0,
    div_eq_div_iff (mul_ne_zero hden0 hprod0)
      (mul_ne_zero (div_ne_zero u₀.1.ne_zero h1u0) hquad0)]
  let u : F := ((u₀ : Fˣ) : F)
  let t : F := (x : F)
  change (u * ((u + 1) * t + 1) * (u * ((u + 1) * t + 1)) +
      ((u + 1) * t + u) * ((u + 1) * t + u)) *
      (u / (1 + u ^ 2) * (t ^ 2 + t + u / (1 + u ^ 2))) =
    t ^ 2 * (((u + 1) * t + u) * (u * ((u + 1) * t + 1)))
  have hsq_sum : u * ((u + 1) * t + 1) * (u * ((u + 1) * t + 1)) +
      ((u + 1) * t + u) * ((u + 1) * t + u) = (1 + u ^ 2) ^ 2 * t ^ 2 := by
    have hsq1 : (u * ((u + 1) * t + 1)) ^ 2 = u ^ 4 * t ^ 2 + u ^ 2 * t ^ 2 + u ^ 2 := by
      rw [mul_pow, add_pow_char, mul_pow, add_pow_char, one_pow]
      ring
    have hsq2 : ((u + 1) * t + u) ^ 2 = u ^ 2 * t ^ 2 + t ^ 2 + u ^ 2 := by
      rw [add_pow_char, mul_pow, add_pow_char, one_pow]
      ring
    have hsq3 : (1 + u ^ 2) ^ 2 * t ^ 2 = u ^ 4 * t ^ 2 + t ^ 2 := by
      rw [add_pow_char, one_pow]
      ring
    rw [← sq (u * ((u + 1) * t + 1)), ← sq ((u + 1) * t + u), hsq1, hsq2, hsq3]
    have cu2 : u ^ 2 + u ^ 2 = 0 := CharTwo.add_self_eq_zero (x := u ^ 2)
    have cu2t2 : u ^ 2 * t ^ 2 + u ^ 2 * t ^ 2 = 0 := CharTwo.add_self_eq_zero (x := u ^ 2 * t ^ 2)
    linear_combination cu2 + cu2t2
  rw [hsq_sum]
  have hd : (1 + u ^ 2) * (u / (1 + u ^ 2)) = u := mul_div_cancel₀ u h1u0
  have hlhs : ((1 + u ^ 2) ^ 2 * t ^ 2) *
      (u / (1 + u ^ 2) * (t ^ 2 + t + u / (1 + u ^ 2))) =
      u * t ^ 2 * ((1 + u ^ 2) * (t ^ 2 + t) + u) := by
    calc ((1 + u ^ 2) ^ 2 * t ^ 2) * (u / (1 + u ^ 2) * (t ^ 2 + t + u / (1 + u ^ 2)))
        = t ^ 2 * ((1 + u ^ 2) * (u / (1 + u ^ 2))) *
            ((1 + u ^ 2) * (t ^ 2 + t) + (1 + u ^ 2) * (u / (1 + u ^ 2))) := by ring
      _ = u * t ^ 2 * ((1 + u ^ 2) * (t ^ 2 + t) + u) := by rw [hd]; ring
  rw [hlhs]
  have h2 : ∀ z : F, (2 : F) * z = 0 := fun z ↦ by simp [CharTwo.two_eq_zero]
  linear_combination -h2 (u ^ 2 * t ^ 3) - h2 (u ^ 2 * t ^ 4)

end MobiusRecip

/-! ### 2. Subfield Coefficient Decomposition $a_r = a'_r + a''_r u_0^r$ -/

section CoeffDecompNoAlg

variable {F : Type*} [Field F]

/-- First subfield coefficient $a'_r = \frac{a_r u_0^{-r} + a_r^{2^m} u_0^r}{u_0^r + u_0^{-r}}
\in \mathbb{F}_{2^m}$ (Section 3, line 340). -/
def coeffPrime {m : ℕ} (u₀ : unitSubgroup F m) (r : ℕ) (a : F) : F :=
  (a * (((u₀ : Fˣ) : F)⁻¹) ^ r + a ^ (2 ^ m) * ((u₀ : Fˣ) : F) ^ r) /
    (((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r)

/-- Second subfield coefficient $a''_r = \frac{a_r + a_r^{2^m}}{u_0^r + u_0^{-r}}
\in \mathbb{F}_{2^m}$ (Section 3, line 340). -/
def coeffDoublePrime {m : ℕ} (u₀ : unitSubgroup F m) (r : ℕ) (a : F) : F :=
  (a + a ^ (2 ^ m)) / (((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r)

lemma coeffPrime_def {m : ℕ} (u₀ : unitSubgroup F m) (r : ℕ) (a : F) :
    coeffPrime u₀ r a =
      (a * (((u₀ : Fˣ) : F)⁻¹) ^ r + a ^ (2 ^ m) * ((u₀ : Fˣ) : F) ^ r) /
        (((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r) := by
  unfold coeffPrime
  rfl

lemma coeffDoublePrime_def {m : ℕ} (u₀ : unitSubgroup F m) (r : ℕ) (a : F) :
    coeffDoublePrime u₀ r a =
      (a + a ^ (2 ^ m)) / (((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r) := by
  unfold coeffDoublePrime
  rfl

/-- Fundamental decomposition $a_r = a'_r + a''_r u_0^r$ (Section 3, line 345). -/
theorem coeffPrime_add_coeffDoublePrime_mul [CharP F 2] {m : ℕ} (u₀ : unitSubgroup F m)
    (r : ℕ) (a : F) (hden : ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    coeffPrime u₀ r a + coeffDoublePrime u₀ r a * ((u₀ : Fˣ) : F) ^ r = a := by
  rw [coeffPrime_def, coeffDoublePrime_def, div_mul_eq_mul_div, ← add_div, div_eq_iff hden]
  have hcancel : a ^ (2 ^ m) * ((u₀ : Fˣ) : F) ^ r + a ^ (2 ^ m) * ((u₀ : Fˣ) : F) ^ r = 0 :=
    CharTwo.add_self_eq_zero (x := a ^ (2 ^ m) * ((u₀ : Fˣ) : F) ^ r)
  linear_combination hcancel

/-- For $m \ge 1$ and a primitive $(2^m + 1)$-st root of unity $u_0 \in U_{2^m + 1}$,
$u_0^r + u_0^{-r} \ne 0$ whenever $(2^m + 1) \nmid r$. -/
theorem unit_pow_add_inv_pow_ne_zero_of_orderOf_eq [CharP F 2] {m r : ℕ} (hm : 0 < m)
    {u₀ : unitSubgroup F m} (hu₀ : orderOf u₀ = 2 ^ m + 1) (hr : ¬ 2 ^ m + 1 ∣ r) :
    ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0 := by
  intro h0
  apply hr
  have heq : ((u₀ : Fˣ) : F) ^ r = (((u₀ : Fˣ) : F)⁻¹) ^ r := CharTwo.add_eq_zero.mp h0
  have h2r : ((u₀ : Fˣ) : F) ^ (2 * r) = 1 := by
    rw [two_mul, pow_add]
    nth_rw 2 [heq]
    rw [← mul_pow, mul_inv_cancel₀ u₀.1.ne_zero, one_pow]
  have hu2r : u₀ ^ (2 * r) = 1 := by
    ext
    simpa [Units.val_pow_eq_pow_val] using h2r
  have hdvd : 2 ^ m + 1 ∣ 2 * r := by
    rw [← hu₀]
    exact orderOf_dvd_of_pow_eq_one hu2r
  have hcop : Nat.Coprime (2 ^ m + 1) 2 := by
    have heven : Even (2 ^ m) := Even.pow_of_ne_zero even_two hm.ne'
    rcases heven with ⟨k, hk⟩
    rw [Nat.coprime_two_right]
    exact ⟨k, by omega⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

end CoeffDecompNoAlg

section CoeffDecomp

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- $a'_r \in \mathbb{F}_{2^m}$ when $|F| = 2^{2m}$. -/
lemma coeffPrime_mem_subFieldM [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ : unitSubgroup F m) (r : ℕ) (a : F) :
    coeffPrime u₀ r a ∈ subFieldM F m := by
  let _ := Fintype.ofFinite F
  rw [mem_subFieldM_iff, coeffPrime_def, div_pow, add_pow_char_pow, add_pow_char_pow,
    mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
  simp_rw [mul_comm r (2 ^ m)]
  rw [pow_mul, ← pow_add, show m + m = 2 * m by omega, ← hcard,
    Nat.card_eq_fintype_card, FiniteField.pow_card]
  have hu2m : ((u₀ : Fˣ) : F) ^ (2 ^ m) = ((u₀ : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u₀.2
  have huinv2m : (((u₀ : Fˣ) : F)⁻¹) ^ (2 ^ m) = ((u₀ : Fˣ) : F) := by
    rw [inv_pow, hu2m, inv_inv]
  rw [pow_mul, hu2m, huinv2m, add_comm (a ^ (2 ^ m) * ((u₀ : Fˣ) : F) ^ r),
    add_comm ((((u₀ : Fˣ) : F)⁻¹) ^ r)]

/-- $a''_r \in \mathbb{F}_{2^m}$ when $|F| = 2^{2m}$. -/
lemma coeffDoublePrime_mem_subFieldM [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ : unitSubgroup F m) (r : ℕ) (a : F) :
    coeffDoublePrime u₀ r a ∈ subFieldM F m := by
  let _ := Fintype.ofFinite F
  rw [mem_subFieldM_iff, coeffDoublePrime_def, div_pow, add_pow_char_pow, add_pow_char_pow,
    ← pow_mul, ← pow_add, show m + m = 2 * m by omega, ← hcard,
    Nat.card_eq_fintype_card, FiniteField.pow_card,
    ← pow_mul, ← pow_mul]
  simp_rw [mul_comm r (2 ^ m)]
  rw [pow_mul, pow_mul]
  have hu2m : ((u₀ : Fˣ) : F) ^ (2 ^ m) = ((u₀ : Fˣ) : F)⁻¹ := coe_pow_two_pow_eq_inv u₀.2
  have huinv2m : (((u₀ : Fˣ) : F)⁻¹) ^ (2 ^ m) = ((u₀ : Fˣ) : F) := by
    rw [inv_pow, hu2m, inv_inv]
  rw [hu2m, huinv2m, add_comm (a ^ (2 ^ m)), add_comm ((((u₀ : Fˣ) : F)⁻¹) ^ r)]

/-- Remark 3.2: if $a_r \in \mathbb{F}_{2^m}$, then $a'_r = a_r$. -/
lemma coeffPrime_of_mem_subFieldM {m : ℕ} (u₀ : unitSubgroup F m)
    (r : ℕ) {a : F} (ha : a ∈ subFieldM F m)
    (hden : ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) :
    coeffPrime u₀ r a = a := by
  rw [coeffPrime_def, mem_subFieldM_iff.mp ha, ← mul_add, add_comm ((((u₀ : Fˣ) : F)⁻¹) ^ r),
    mul_div_cancel_right₀ a hden]

/-- Remark 3.2: if $a_r \in \mathbb{F}_{2^m}$, then $a''_r = 0$. -/
lemma coeffDoublePrime_of_mem_subFieldM [CharP F 2] {m : ℕ} (u₀ : unitSubgroup F m)
    (r : ℕ) {a : F} (ha : a ∈ subFieldM F m) :
    coeffDoublePrime u₀ r a = 0 := by
  rw [coeffDoublePrime_def, mem_subFieldM_iff.mp ha, CharTwo.add_self_eq_zero, zero_div]

end CoeffDecomp

/-! ### 3. Multiple-Trace Boolean Functions $f_{a_r}$, $f^{(r)}_{a_r, b}$, and $g$-Functions -/

section MultipleTrace

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]

/-- $3$ divides $2^{2m} - 1$ for every $m \in \mathbb{N}$. -/
private lemma three_dvd_two_pow_two_mul_sub_one (m : ℕ) : 3 ∣ 2 ^ (2 * m) - 1 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
      rcases ih with ⟨k, hk⟩
      refine ⟨4 * k + 1, ?_⟩
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]
        ring
      have hpos : 1 ≤ 2 ^ (2 * m) := Nat.one_le_two_pow
      omega

/-- For $x \in F$ and $m \ge 1$, $x^{(2^{2m} - 1)/3}$ lies in $\mathbb{F}_4$. -/
lemma pow_two_pow_sub_one_div_three_mem_subFieldFour [Finite F] {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (x : F) :
    x ^ ((2 ^ (2 * m) - 1) / 3) ∈ subFieldFour F := by
  rw [mem_subFieldFour_iff]
  by_cases hx : x = 0
  · subst hx
    have hpos : 0 < (2 ^ (2 * m) - 1) / 3 := by
      have h4 : 4 ≤ 2 ^ (2 * m) := by
        calc (4 : ℕ) = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [zero_pow hpos.ne', zero_pow (by decide : 4 ≠ 0)]
  · rw [← pow_mul]
    have hdvd : 3 ∣ 2 ^ (2 * m) - 1 := three_dvd_two_pow_two_mul_sub_one m
    have hexp : (2 ^ (2 * m) - 1) / 3 * 4 = (2 ^ (2 * m) - 1) + (2 ^ (2 * m) - 1) / 3 := by
      omega
    let _ := Fintype.ofFinite F
    have hcardF : x ^ (2 ^ (2 * m) - 1) = 1 := by
      rw [← hcard, Nat.card_eq_fintype_card]
      exact FiniteField.pow_card_sub_one_eq_one x hx
    rw [hexp, pow_add, hcardF, one_mul]

/-- Multiple-trace Boolean function
$f_{a_r}(x) = \sum_{r \in R} \mathrm{Tr}^n_1(a_r x^{r(2^m - 1)})$ (Section 3, Eq. (5)). -/
noncomputable def multiTraceFun (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (x : F) : ZMod 2 :=
  ∑ r ∈ R, absTrace (a r * x ^ (r * (2 ^ m - 1)))

lemma multiTraceFun_def (m : ℕ) (R : Finset ℕ) (a : ℕ → F) (x : F) :
    multiTraceFun m R a x = ∑ r ∈ R, absTrace (a r * x ^ (r * (2 ^ m - 1))) := by
  unfold multiTraceFun
  rfl

/-- Extended multiple-trace Boolean function
$f^{(r)}_{a_r, b}(x) = \sum_{r \in R} \mathrm{Tr}^n_1(a_r x^{r(2^m - 1)}) +
\mathrm{Tr}^2_1(b x^{(2^{2m} - 1)/3})$ (Section 3, Eq. (6)). -/
noncomputable def multiTraceFourFun [Finite F] {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F)
    (x : F) : ZMod 2 :=
  multiTraceFun m R a x +
    fourTrace (b * ⟨x ^ ((2 ^ (2 * m) - 1) / 3),
      pow_two_pow_sub_one_div_three_mem_subFieldFour hm hcard x⟩)

lemma multiTraceFourFun_def [Finite F] {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F)
    (x : F) :
    multiTraceFourFun hm hcard R a b x =
      multiTraceFun m R a x +
        fourTrace (b * ⟨x ^ ((2 ^ (2 * m) - 1) / 3),
          pow_two_pow_sub_one_div_three_mem_subFieldFour hm hcard x⟩) := by
  unfold multiTraceFourFun
  rfl

/-- Evaluation of `dicksonEval r z` lies in `subFieldM F m` when $z \in \mathbb{F}_{2^m}$. -/
lemma dicksonEval_mem_subFieldM [CharP F 2] {m : ℕ} (r : ℕ) (z : subFieldM F m) :
    dicksonEval r (z : F) ∈ subFieldM F m := by
  induction r using Nat.strong_induction_on with
  | _ k ih =>
      rcases k with _ | _ | k
      · rw [dicksonEval_zero]
        exact zero_mem (subFieldM F m)
      · rw [dicksonEval_one]
        exact z.2
      · rw [dicksonEval_add_two]
        exact add_mem (mul_mem z.2 (ih (k + 1) (by omega))) (ih k (by omega))

/-- Auxiliary Dickson trace sum $g_{a'_r}(x) = \sum_{r \in R} \mathrm{Tr}^m_1(a'_r D_r(x))$
on $\mathbb{F}_{2^m}$ (Section 3, Theorem 3.2). -/
noncomputable def dicksonTraceFun [CharP F 2] (m : ℕ) (R : Finset ℕ)
    (a' : ℕ → subFieldM F m) (x : subFieldM F m) : ZMod 2 :=
  ∑ r ∈ R, subTrace m (a' r * ⟨dicksonEval r (x : F), dicksonEval_mem_subFieldM r x⟩)

lemma dicksonTraceFun_def [CharP F 2] (m : ℕ) (R : Finset ℕ)
    (a' : ℕ → subFieldM F m) (x : subFieldM F m) :
    dicksonTraceFun m R a' x =
      ∑ r ∈ R, subTrace m (a' r * ⟨dicksonEval r (x : F), dicksonEval_mem_subFieldM r x⟩) := by
  unfold dicksonTraceFun
  rfl

/-- Helper: $\rho_0 \in \mathbb{F}_{2^m}$ for every $u_0 \in U_{2^m + 1}$ (totalized to $0$ at
$u_0 = 1$). -/
private lemma mobiusRho_mem_subFieldM_total [CharP F 2] {m : ℕ} (u₀ : unitSubgroup F m) :
    mobiusRho u₀ ∈ subFieldM F m := by
  by_cases h1 : u₀ = 1
  · subst h1
    rw [mobiusRho_def]
    simp [CharTwo.add_self_eq_zero]
  · exact mobiusRho_mem_subFieldM h1

/-- Helper: $1 / (x^2 + x + \rho_0) \in \mathbb{F}_{2^m}$. -/
private def invQuadSubFieldM [CharP F 2] {m : ℕ} (u₀ : unitSubgroup F m)
    (x : subFieldM F m) : subFieldM F m :=
  ⟨1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀),
    div_mem (one_mem (subFieldM F m))
      (add_mem (add_mem (pow_mem x.2 2) x.2) (mobiusRho_mem_subFieldM_total u₀))⟩

/-- Helper: $x^2 / (\rho_0 (x^2 + x + \rho_0)) \in \mathbb{F}_{2^m}$. -/
private def sqOverRhoQuadSubFieldM [CharP F 2] {m : ℕ} (u₀ : unitSubgroup F m)
    (x : subFieldM F m) : subFieldM F m :=
  ⟨(x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀)),
    div_mem (pow_mem x.2 2)
      (mul_mem (mobiusRho_mem_subFieldM_total u₀)
        (add_mem (add_mem (pow_mem x.2 2) x.2) (mobiusRho_mem_subFieldM_total u₀)))⟩

/-- Auxiliary Boolean function $g_{a_r, 1}(x)$ on $\mathbb{F}_{2^m}$ in Theorem 3.4. -/
noncomputable def auxTraceOneFun [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ : unitSubgroup F m) (x : subFieldM F m) : ZMod 2 :=
  ∑ r ∈ R,
    subTrace m
      ((⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩ : subFieldM F m) *
        ⟨dicksonEval r (invQuadSubFieldM u₀ x : F),
          dicksonEval_mem_subFieldM r (invQuadSubFieldM u₀ x)⟩ +
       (⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩ :
          subFieldM F m) *
        ⟨dicksonEval r (sqOverRhoQuadSubFieldM u₀ x : F),
          dicksonEval_mem_subFieldM r (sqOverRhoQuadSubFieldM u₀ x)⟩)

/-- Definitional unfolding of `auxTraceOneFun` when $u_0 \ne 1$. -/
lemma auxTraceOneFun_def [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) (x : subFieldM F m) :
    auxTraceOneFun hcard R a u₀ x =
      ∑ r ∈ R,
        subTrace m
          ((⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩ :
              subFieldM F m) *
            ⟨dicksonEval r (1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀)),
              dicksonEval_mem_subFieldM r
                ⟨1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀),
                  div_mem (one_mem (subFieldM F m))
                    (add_mem (add_mem (pow_mem x.2 2) x.2)
                      (mobiusRho_mem_subFieldM hu₀))⟩⟩ +
           (⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩ :
              subFieldM F m) *
            ⟨dicksonEval r
                ((x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀))),
              dicksonEval_mem_subFieldM r
                ⟨(x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀)),
                  div_mem (pow_mem x.2 2)
                    (mul_mem (mobiusRho_mem_subFieldM hu₀)
                      (add_mem (add_mem (pow_mem x.2 2) x.2)
                        (mobiusRho_mem_subFieldM hu₀)))⟩⟩) := by
  unfold auxTraceOneFun
  rfl

/-- Splitting `auxTraceOneFun` into the sum of two `dicksonTraceFun` terms when $u_0 \ne 1$. -/
lemma auxTraceOneFun_eq_add_dicksonTraceFun [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    {u₀ : unitSubgroup F m} (hu₀ : u₀ ≠ 1) (x : subFieldM F m) :
    auxTraceOneFun hcard R a u₀ x =
      dicksonTraceFun m R
          (fun r ↦ ⟨coeffPrime u₀ r (a r), coeffPrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨1 / ((x : F) ^ 2 + (x : F) + mobiusRho u₀),
            div_mem (one_mem (subFieldM F m))
              (add_mem (add_mem (pow_mem x.2 2) x.2) (mobiusRho_mem_subFieldM hu₀))⟩ +
        dicksonTraceFun m R
          (fun r ↦ ⟨coeffDoublePrime u₀ r (a r), coeffDoublePrime_mem_subFieldM hcard u₀ r (a r)⟩)
          ⟨(x : F) ^ 2 / (mobiusRho u₀ * ((x : F) ^ 2 + (x : F) + mobiusRho u₀)),
            div_mem (pow_mem x.2 2)
              (mul_mem (mobiusRho_mem_subFieldM hu₀)
                (add_mem (add_mem (pow_mem x.2 2) x.2) (mobiusRho_mem_subFieldM hu₀)))⟩ := by
  rw [auxTraceOneFun_def hcard R a hu₀ x, dicksonTraceFun_def, dicksonTraceFun_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [subTrace_add]

/-- Auxiliary Boolean function $g_{a_r, b}(x) = g_{a_r, 1}(x) + \mathrm{Tr}^2_1(b)$ on
$\mathbb{F}_{2^m}$ in Theorem 3.1. -/
noncomputable def auxTraceFun [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F)
    (u₀ : unitSubgroup F m) (x : subFieldM F m) : ZMod 2 :=
  auxTraceOneFun hcard R a u₀ x + fourTrace b

/-- Definitional unfolding of `auxTraceFun`. -/
lemma auxTraceFun_def [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F)
    (u₀ : unitSubgroup F m) (x : subFieldM F m) :
    auxTraceFun hcard R a b u₀ x = auxTraceOneFun hcard R a u₀ x + fourTrace b := by
  unfold auxTraceFun
  rfl

/-- For $b = 1$, $g_{a_r, b}(x) = g_{a_r, 1}(x)$ because $\mathrm{Tr}^2_1(1) = 0$. -/
lemma auxTraceFun_one_eq [Finite F] [CharP F 2] {m : ℕ}
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F)
    (u₀ : unitSubgroup F m) (x : subFieldM F m) :
    auxTraceFun hcard R a 1 u₀ x = auxTraceOneFun hcard R a u₀ x := by
  have htr1 : fourTrace (1 : subFieldFour F) = 0 := by
    apply (algebraMap (ZMod 2) F).injective
    rw [algebraMap_fourTrace_eq_add_sq hcard, map_zero, OneMemClass.coe_one, one_pow,
      CharTwo.add_self_eq_zero]
  rw [auxTraceFun_def, htr1, add_zero]

/-- $f_{a_r}(0) = 0$ when $0 \notin R$ and $m \ge 1$. -/
lemma multiTraceFun_zero {m : ℕ} (hm : 0 < m) {R : Finset ℕ} (h0R : 0 ∉ R) (a : ℕ → F) :
    multiTraceFun m R a 0 = 0 := by
  rw [multiTraceFun_def]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr0 : r ≠ 0 := fun h ↦ h0R (h ▸ hr)
  have h2m : 1 < 2 ^ m := Nat.one_lt_two_pow hm.ne'
  have hexp : r * (2 ^ m - 1) ≠ 0 := Nat.mul_ne_zero hr0 (by omega)
  rw [zero_pow hexp, mul_zero, absTrace_zero]

/-- $f^{(r)}_{a_r, b}(0) = 0$ when $0 \notin R$ and $m \ge 1$. -/
lemma multiTraceFourFun_zero [Finite F] {m : ℕ} (hm : 0 < m) (hcard : Nat.card F = 2 ^ (2 * m))
    {R : Finset ℕ} (h0R : 0 ∉ R) (a : ℕ → F) (b : subFieldFour F) :
    multiTraceFourFun hm hcard R a b 0 = 0 := by
  rw [multiTraceFourFun_def, multiTraceFun_zero hm h0R]
  have hpos : 0 < (2 ^ (2 * m) - 1) / 3 := by
    have h4 : 4 ≤ 2 ^ (2 * m) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hsub0 : (⟨(0 : F) ^ ((2 ^ (2 * m) - 1) / 3),
      pow_two_pow_sub_one_div_three_mem_subFieldFour hm hcard 0⟩ : subFieldFour F) = 0 := by
    apply Subtype.ext
    simp [zero_pow hpos.ne']
  rw [hsub0, mul_zero, fourTrace_zero, add_zero]

/-- Subfield invariance $f_{a_r}(y x) = f_{a_r}(x)$ for $y \in (\mathbb{F}_{2^m})^\times$. -/
lemma multiTraceFun_mul_subFieldM [Finite F] {m : ℕ} (hcard : Nat.card F = 2 ^ (2 * m))
    (R : Finset ℕ) (a : ℕ → F) (y : (subFieldM F m)ˣ) (x : F) :
    multiTraceFun m R a ((y : subFieldM F m) * x) = multiTraceFun m R a x := by
  rw [multiTraceFun_def, multiTraceFun_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hy1 : ((y : subFieldM F m) : F) ^ (2 ^ m - 1) = 1 := by
    let _ := Fintype.ofFinite (subFieldM F m)ˣ
    have h' : y ^ Nat.card (subFieldM F m)ˣ = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [Nat.card_units, card_subFieldM hcard] at h'
    have h'' := congrArg (fun z : (subFieldM F m)ˣ ↦ ((z : subFieldM F m) : F)) h'
    simpa using h''
  rw [mul_pow, mul_comm r (2 ^ m - 1), pow_mul, hy1, one_pow, one_mul]

/-- Helper: $3 \mid 2^{2k+1} + 1$ for every $k \in \mathbb{N}$. -/
private lemma three_dvd_two_pow_odd_add_one (k : ℕ) : 3 ∣ 2 ^ (2 * k + 1) + 1 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨4 * t - 1, ?_⟩
      have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
        rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add]
        ring
      have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_two_pow
      omega

/-- Subfield invariance $f^{(r)}_{a_r, b}(y x) = f^{(r)}_{a_r, b}(x)$ for
$y \in (\mathbb{F}_{2^m})^\times$ when $m$ is odd. -/
lemma multiTraceFourFun_mul_subFieldM [Finite F] {m : ℕ} (hm : Odd m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F)
    (y : (subFieldM F m)ˣ) (x : F) :
    multiTraceFourFun (Nat.pos_of_ne_zero (by rintro rfl; simp at hm)) hcard R a b
        ((y : subFieldM F m) * x) =
      multiTraceFourFun (Nat.pos_of_ne_zero (by rintro rfl; simp at hm)) hcard R a b x := by
  rw [multiTraceFourFun_def, multiTraceFourFun_def, multiTraceFun_mul_subFieldM hcard]
  congr 2
  apply Subtype.ext
  have hy1 : ((y : subFieldM F m) : F) ^ (2 ^ m - 1) = 1 := by
    let _ := Fintype.ofFinite (subFieldM F m)ˣ
    have h' : y ^ Nat.card (subFieldM F m)ˣ = 1 := by
      rw [Nat.card_eq_fintype_card]
      exact pow_card_eq_one
    rw [Nat.card_units, card_subFieldM hcard] at h'
    have h'' := congrArg (fun z : (subFieldM F m)ˣ ↦ ((z : subFieldM F m) : F)) h'
    simpa using h''
  have h3dvd : 3 ∣ 2 ^ m + 1 := by
    rcases hm with ⟨k, rfl⟩
    exact three_dvd_two_pow_odd_add_one k
  have hdvd' : 2 ^ m - 1 ∣ (2 ^ (2 * m) - 1) / 3 := by
    have hprod : 3 * ((2 ^ (2 * m) - 1) / 3) = (2 ^ m - 1) * (2 ^ m + 1) := by
      have h3 : 3 ∣ 2 ^ (2 * m) - 1 := three_dvd_two_pow_two_mul_sub_one m
      have h2m : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
        rw [show 2 * m = m + m by omega, pow_add]
        have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
          Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
        zify [Nat.one_le_two_pow (n := m), hpos2]
        ring
      omega
    rcases h3dvd with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    nlinarith
  rcases hdvd' with ⟨k, hk⟩
  have hpow' : ((y : subFieldM F m) : F) ^ ((2 ^ (2 * m) - 1) / 3) = 1 := by
    rw [hk, pow_mul, hy1, one_pow]
  change (b : F) * (((y : subFieldM F m) : F) * x) ^ ((2 ^ (2 * m) - 1) / 3) =
    (b : F) * x ^ ((2 ^ (2 * m) - 1) / 3)
  rw [mul_pow, hpow', one_mul]

/-- Evaluation of $f^{(r)}_{a_r, b}(1)$ at $1 \in F$. -/
lemma multiTraceFourFun_one_eq [Finite F] {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) (a : ℕ → F) (b : subFieldFour F) :
    multiTraceFourFun hm hcard R a b 1 = multiTraceFun m R a 1 + fourTrace b := by
  rw [multiTraceFourFun_def]
  have hsub1 : (⟨(1 : F) ^ ((2 ^ (2 * m) - 1) / 3),
      pow_two_pow_sub_one_div_three_mem_subFieldFour hm hcard 1⟩ : subFieldFour F) = 1 := by
    apply Subtype.ext
    simp
  rw [hsub1, mul_one]

/-- Remark 3.2 (first sentence, Section 3, line 419): if $a_r \in \mathbb{F}_{2^m}$ for all
$r \in R$, then $f^{(r)}_{a_r, b}(1) = \mathrm{Tr}^2_1(b)$. -/
lemma multiTraceFourFun_one_of_mem_subFieldM [Finite F] [CharP F 2] {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (R : Finset ℕ) {a : ℕ → F}
    (ha : ∀ r ∈ R, a r ∈ subFieldM F m) (b : subFieldFour F) :
    multiTraceFourFun hm hcard R a b 1 = fourTrace b := by
  rw [multiTraceFourFun_one_eq, multiTraceFun_def]
  have h0 : ∑ r ∈ R, absTrace (a r * (1 : F) ^ (r * (2 ^ m - 1))) = 0 := by
    refine Finset.sum_eq_zero fun r hr ↦ ?_
    rw [one_pow, mul_one]
    exact absTrace_of_mem_subFieldM hcard (ha r hr)
  rw [h0, zero_add]

/-- Remark 3.2 (first sentence, Section 3, line 419): when $a_r \in \mathbb{F}_{2^m}$ for all
$r \in R$, we have $a'_r = a_r$, $a''_r = 0$, and $f^{(r)}_{a_r, b}(1) = \mathrm{Tr}^2_1(b)$. -/
theorem remark_3_2_of_mem_subFieldM [Finite F] [CharP F 2] {m : ℕ} (hm : 0 < m)
    (hcard : Nat.card F = 2 ^ (2 * m)) (u₀ : unitSubgroup F m) (R : Finset ℕ) {a : ℕ → F}
    (ha : ∀ r ∈ R, a r ∈ subFieldM F m)
    (hden : ∀ r ∈ R, ((u₀ : Fˣ) : F) ^ r + (((u₀ : Fˣ) : F)⁻¹) ^ r ≠ 0) (b : subFieldFour F) :
    (∀ r ∈ R, coeffPrime u₀ r (a r) = a r) ∧
      (∀ r ∈ R, coeffDoublePrime u₀ r (a r) = 0) ∧
      multiTraceFourFun hm hcard R a b 1 = fourTrace b :=
  ⟨fun r hr ↦ coeffPrime_of_mem_subFieldM u₀ r (ha r hr) (hden r hr),
    fun r hr ↦ coeffDoublePrime_of_mem_subFieldM u₀ r (ha r hr),
    multiTraceFourFun_one_of_mem_subFieldM hm hcard R ha b⟩

/-- **Primitive-element vector weight criterion** (Section 2.1, line 286): for a primitive element
$\alpha$ of $\mathbb{F}_{2^{2m}}$ ($m \ge 3$) and a Boolean function $f$ with
$f(\alpha^{2^m + 1} x) = f(x)$ and $f(0) = 0$, $f$ is hyper-bent if and only if the Hamming weight
of $(f(1), f(\alpha), \dots, f(\alpha^{2^m}))$ equals $2^{m - 1}$. -/
theorem isHyperBent_iff_primitive_vector_weight [Fintype F] [CharP F 2] {m : ℕ} (hm : 3 ≤ m)
    (hcard : Fintype.card F = 2 ^ (2 * m)) {α : F} (hα : IsPrimitiveRoot α (2 ^ (2 * m) - 1))
    {f : F → ZMod 2} (hf0 : f 0 = 0)
    (hfinv : ∀ x : F, f (α ^ (2 ^ m + 1) * x) = f x) :
    IsHyperBent m f ↔
      Finset.card ((Finset.range (2 ^ m + 1)).filter fun i ↦ f (α ^ i) = 1) = 2 ^ (m - 1) := by
  classical
  have hcard' : Nat.card F = 2 ^ (2 * m) := by rwa [Nat.card_eq_fintype_card]
  have hα_ne : α ≠ 0 := by
    rintro rfl
    have h1 := hα.pow_eq_one
    have hm2 : 2 ≤ 2 * m := by omega
    have h4 : 4 ≤ 2 ^ (2 * m) := by
      calc (4 : ℕ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (2 * m) := Nat.pow_le_pow_right (by decide) hm2
    rw [zero_pow (by omega)] at h1
    exact zero_ne_one h1
  let αu : Fˣ := Units.mk0 α hα_ne
  have hαu : IsPrimitiveRoot αu (Fintype.card Fˣ) := by
    rw [Fintype.card_units, hcard]
    refine ⟨?_, fun l hl ↦ ?_⟩
    · ext
      simp [αu, hα.pow_eq_one]
    · apply hα.dvd_of_pow_eq_one l
      have hv := congrArg Units.val hl
      simpa [αu, Units.val_pow_eq_pow_val] using hv
  have hsub_inv : ∀ (y : (subFieldM F m)ˣ) (x : F), f ((y : F) * x) = f x := by
    intro y x
    let yF : Fˣ := Units.map (subFieldM F m).subtype.toMonoidHom y
    have hzpow : Subgroup.zpowers αu = ⊤ :=
      Subgroup.eq_top_of_card_eq _
        ((Nat.card_zpowers αu).trans
          (hαu.eq_orderOf.symm.trans
            ((congrArg (@Fintype.card Fˣ) (Subsingleton.elim _ _)).trans
              (Nat.card_eq_fintype_card (α := Fˣ)).symm)))
    have hymem : yF ∈ Subgroup.zpowers αu := hzpow ▸ Subgroup.mem_top yF
    obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp hymem
    have hex_nat : ∃ k : ℕ, αu ^ k = yF := by
      rcases z with n | n
      · exact ⟨n, by simpa using hz⟩
      · refine ⟨(Fintype.card Fˣ - 1) * (n + 1), ?_⟩
        rw [pow_mul]
        have hinv : αu ^ (Fintype.card Fˣ - 1) = αu⁻¹ := by
          apply mul_left_cancel (a := αu)
          rw [mul_inv_cancel, ← pow_succ', Nat.sub_add_cancel Fintype.card_pos, pow_card_eq_one]
        rw [hinv, ← zpow_natCast, inv_zpow, ← zpow_neg]
        exact hz
    obtain ⟨k, hk⟩ := hex_nat
    have hk_val : α ^ k = ((y : subFieldM F m) : F) := by
      have hv := congrArg Units.val hk
      simp only [αu, yF, Units.val_pow_eq_pow_val, Units.val_mk0, Units.coe_map] at hv
      exact hv
    have hy2m : ((y : subFieldM F m) : F) ^ (2 ^ m - 1) = 1 := by
      let _ := Fintype.ofFinite (subFieldM F m)ˣ
      have h' : y ^ Nat.card (subFieldM F m)ˣ = 1 := by
        rw [Nat.card_eq_fintype_card]
        exact pow_card_eq_one
      rw [Nat.card_units, card_subFieldM hcard'] at h'
      have h'' := congrArg (fun z : (subFieldM F m)ˣ ↦ ((z : subFieldM F m) : F)) h'
      simpa using h''
    rw [← hk_val, ← pow_mul] at hy2m
    have hdvd : 2 ^ (2 * m) - 1 ∣ k * (2 ^ m - 1) := hα.dvd_of_pow_eq_one _ hy2m
    have hprod : 2 ^ (2 * m) - 1 = (2 ^ m + 1) * (2 ^ m - 1) := by
      rw [show 2 * m = m + m by omega, pow_add]
      have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
        Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
      zify [Nat.one_le_two_pow (n := m), hpos2]
      ring
    rw [hprod] at hdvd
    have hpos : 0 < 2 ^ m - 1 := by
      have : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨t, ht⟩ := (Nat.mul_dvd_mul_iff_right hpos).mp hdvd
    rw [← hk_val, ht, pow_mul]
    clear hk hk_val hy2m hdvd ht
    induction t with
    | zero => simp
    | succ t iht => rw [pow_succ', mul_assoc, hfinv, iht]
  rw [isHyperBent_iff_hyperBentSum_eq_one hm hcard hf0 hsub_inv]
  have hsum_eq : (2 ^ m - 1 : ℤ) * hyperBentSum m f =
      (2 ^ m - 1 : ℤ) * ∑ i ∈ Finset.range (2 ^ m + 1), signChar (f (α ^ i)) := by
    have h1 : (2 ^ m - 1 : ℤ) * hyperBentSum m f = ∑ x : Fˣ, signChar (f (x : F)) := by
      have h0 := extendedWalshTransform_zero_eq (by omega : 0 < m) hcard hf0 hsub_inv 1
      rw [extendedWalshTransform_def] at h0
      simp only [zero_mul, absTrace_zero, add_zero] at h0
      have hsplit : ∑ x : F, signChar (f x) =
          signChar (f 0) + ∑ x : Fˣ, signChar (f (x : F)) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : F)), add_right_inj]
        refine Finset.sum_bij (fun x hx ↦ Units.mk0 x (Finset.ne_of_mem_erase hx)) ?_ ?_ ?_ ?_
        · intro x _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact congrArg Units.val h
        · intro u _
          refine ⟨(u : F), Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩, by ext; rfl⟩
        · intro x _; rfl
      rw [hsplit, hf0, signChar_zero] at h0
      linarith
    have h2 : ∑ x : Fˣ, signChar (f (x : F)) =
        (2 ^ m - 1 : ℤ) * ∑ i ∈ Finset.range (2 ^ m + 1), signChar (f (α ^ i)) := by
      let e : Fin (2 ^ m - 1) × Fin (2 ^ m + 1) ≃ Fˣ :=
        Equiv.ofBijective
          (fun p ↦ αu ^ (p.1.1 * (2 ^ m + 1) + p.2.1))
          ((Fintype.bijective_iff_injective_and_card _).mpr
            ⟨by
              rintro ⟨⟨j₁, hj₁⟩, ⟨i₁, hi₁⟩⟩ ⟨⟨j₂, hj₂⟩, ⟨i₂, hi₂⟩⟩ heq
              have hval : α ^ (j₁ * (2 ^ m + 1) + i₁) = α ^ (j₂ * (2 ^ m + 1) + i₂) := by
                have hv := congrArg Units.val heq
                simpa [αu, Units.val_pow_eq_pow_val] using hv
              have hlt1 : j₁ * (2 ^ m + 1) + i₁ < 2 ^ (2 * m) - 1 := by
                have hprod : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
                  rw [show 2 * m = m + m by omega, pow_add]
                  have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
                    Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
                  zify [Nat.one_le_two_pow (n := m), hpos2]; ring
                rw [hprod]
                nlinarith
              have hlt2 : j₂ * (2 ^ m + 1) + i₂ < 2 ^ (2 * m) - 1 := by
                have hprod : 2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
                  rw [show 2 * m = m + m by omega, pow_add]
                  have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
                    Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
                  zify [Nat.one_le_two_pow (n := m), hpos2]; ring
                rw [hprod]
                nlinarith
              have heqexp : j₁ * (2 ^ m + 1) + i₁ = j₂ * (2 ^ m + 1) + i₂ :=
                hα.pow_inj hlt1 hlt2 hval
              have hi_eq : i₁ = i₂ := by
                have := congrArg (· % (2 ^ m + 1)) heqexp
                simpa [Nat.mod_eq_of_lt hi₁, Nat.mod_eq_of_lt hi₂] using this
              subst hi_eq
              have hj_eq : j₁ = j₂ := by
                have hmul : j₁ * (2 ^ m + 1) = j₂ * (2 ^ m + 1) := by omega
                exact Nat.mul_right_cancel (Nat.succ_pos _) hmul
              subst hj_eq
              rfl,
             by
              rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card,
                Nat.card_units, hcard']
              rw [show 2 * m = m + m by omega, pow_add]
              have hpos2 : 1 ≤ 2 ^ m * 2 ^ m :=
                Nat.succ_le_of_lt (mul_pos Nat.one_le_two_pow Nat.one_le_two_pow)
              zify [Nat.one_le_two_pow (n := m), hpos2]; ring⟩)
      rw [← e.sum_comp, Fintype.sum_prod_type]
      have hterm : ∀ (j : Fin (2 ^ m - 1)) (i : Fin (2 ^ m + 1)),
          signChar (f ((e (j, i) : Fˣ) : F)) = signChar (f (α ^ i.1)) := by
        intro j i
        congr 1
        have hcoe : ((e (j, i) : Fˣ) : F) = α ^ (j.1 * (2 ^ m + 1) + i.1) := by
          simp [e, αu]
        rw [hcoe, pow_add, mul_comm j.1 (2 ^ m + 1), pow_mul]
        have hstep : ∀ (t : ℕ) (z : F), f ((α ^ (2 ^ m + 1)) ^ t * z) = f z := by
          intro t z
          induction t with
          | zero => simp
          | succ t iht => rw [pow_succ', mul_assoc, hfinv, iht]
        exact hstep j.1 (α ^ i.1)
      simp_rw [hterm]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Fin.sum_univ_eq_sum_range (fun i ↦ signChar (f (α ^ i)))]
      push_cast [Nat.one_le_two_pow (n := m)]
      rfl
    exact h1.trans h2
  have hne : (2 : ℤ) ^ m - 1 ≠ 0 := by
    have : (2 : ℤ) ^ 3 ≤ (2 : ℤ) ^ m := pow_le_pow_right₀ (by decide) hm
    omega
  have hsum_range : hyperBentSum m f = ∑ i ∈ Finset.range (2 ^ m + 1), signChar (f (α ^ i)) :=
    mul_left_cancel₀ hne hsum_eq
  rw [hsum_range]
  have hwt : ∑ i ∈ Finset.range (2 ^ m + 1), signChar (f (α ^ i)) =
      ((2 ^ m + 1 : ℕ) : ℤ) -
        2 * (Finset.card ((Finset.range (2 ^ m + 1)).filter fun i ↦ f (α ^ i) = 1) : ℤ) := by
    let S := Finset.range (2 ^ m + 1)
    have hpart : ∑ i ∈ S, signChar (f (α ^ i)) =
        (∑ i ∈ S.filter (fun i ↦ f (α ^ i) = 0), signChar (f (α ^ i))) +
        (∑ i ∈ S.filter (fun i ↦ f (α ^ i) ≠ 0), signChar (f (α ^ i))) :=
      (Finset.sum_filter_add_sum_filter_not S (fun i ↦ f (α ^ i) = 0) _).symm
    have h0 : ∑ i ∈ S.filter (fun i ↦ f (α ^ i) = 0), signChar (f (α ^ i)) =
        (Finset.card (S.filter fun i ↦ f (α ^ i) = 0) : ℤ) := by
      rw [Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, signChar_zero],
        Finset.sum_const, nsmul_eq_mul, mul_one]
    have hne_f : S.filter (fun i ↦ f (α ^ i) ≠ 0) = S.filter (fun i ↦ f (α ^ i) = 1) := by
      ext i
      simp only [Finset.mem_filter]
      refine and_congr_right fun _ ↦ ?_
      have hv : f (α ^ i) = 0 ∨ f (α ^ i) = 1 := by
        generalize f (α ^ i) = v
        revert v
        decide
      rcases hv with hv | hv <;> simp [hv]
    have h1 : ∑ i ∈ S.filter (fun i ↦ f (α ^ i) ≠ 0), signChar (f (α ^ i)) =
        -(Finset.card (S.filter fun i ↦ f (α ^ i) = 1) : ℤ) := by
      rw [hne_f, Finset.sum_congr rfl fun i hi ↦ by
        rw [(Finset.mem_filter.mp hi).2, signChar_one],
        Finset.sum_const, nsmul_eq_mul, mul_neg_one]
    have hcardS : Finset.card (S.filter fun i ↦ f (α ^ i) = 0) +
        Finset.card (S.filter fun i ↦ f (α ^ i) = 1) = 2 ^ m + 1 := by
      rw [← hne_f, Finset.card_filter_add_card_filter_not]
      simp [S]
    dsimp only [S] at hpart h0 h1 hcardS
    rw [hpart, h0, h1]
    omega
  rw [hwt]
  push_cast
  have hpow2 : (2 : ℤ) ^ m = 2 * ((2 ^ (m - 1) : ℕ) : ℤ) := by
    exact_mod_cast (show 2 ^ m = 2 * 2 ^ (m - 1) by rw [← pow_succ', Nat.sub_add_cancel (by omega)])
  have hpos2 : (1 : ℤ) ≤ ((2 ^ (m - 1) : ℕ) : ℤ) := by exact_mod_cast Nat.one_le_two_pow
  rw [hpow2]
  omega

end MultipleTrace

end Papers.arxiv_2407_01946

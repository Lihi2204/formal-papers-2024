module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayan Goswami, "Restricted van der Waerden
   Theorem for Nilprogressions", arXiv:2408.13974, https://arxiv.org/abs/2408.13974, DOI:
   https://doi.org/10.37236/13512. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13974.StepThreeRestrictedVdW

import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Ring

/-!
# Quotient Mod Constants of the Polynomial Shift-Translation Groups and Exact Nilpotency Class `k`

This module constructs the quotient mod constant polynomials of the rank-two and $\binom{d}{2}$-pair
polynomial permutation groups (`pairPolyShiftQuotSubgroup d k`) for Sayan Goswami, *"Restricted van
der Waerden theorem for nilprogressions"* (`arXiv:2408.13974`), under standard Lean axioms:

1. **Zero-constant polynomial subgroup and mod-constant permutation action**: Defining
   `zeroConstSubgroup` as polynomials with `p.eval 0 = 0` and `toZeroConst p = p - C (p.eval 0)`,
   every permutation in `polyShiftSubgroup k` commutes with constant shifts and hence induces a
   well-defined homomorphism `modConstHom k : polyShiftSubgroup k →* Equiv.Perm zeroConstSubgroup`.
   Its kernel consists precisely of constant translations `polyTrans (C c)`.
2. **Higher-rank quotient group `pairPolyShiftQuotSubgroup d k`**: Applying `modConstHom k`
   coordinatewise across `OrderedPair d` defines `pairModConstHom d k` with range
   `pairPolyShiftQuotSubgroup d k`. For all `2 ≤ d` and `1 ≤ k`, `pairPolyShiftQuotSubgroup d k`
   has an exact `d`-element generating set (`hasExactGenerators_pairPolyShiftQuotSubgroup`) and
   exact nilpotency class `k` (`nilpotencyClass_pairPolyShiftQuotSubgroup`).
3. **Rolle-based scaled word injectivity mod constants (`3 ≤ k`)**: Using Newton's identities,
   Vieta's formulas, root multiplicity in derivatives, Rolle's theorem on `ℝ`, and alternating
   parity evaluation, we prove scaled word injectivity modulo constants on `boundedWords 2 (k + 1)`
   for every `3 ≤ k` (`eq_of_count_and_scaled_sum_X_add_C_pow_mod_const`).
4. **Step monotonicity of `RestrictedNilprogressionVdW`**: `RestrictedNilprogressionVdW.mono_step`
   records upward monotonicity in the nilpotency step parameter `s`.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2408_13974

/-! ### 1. Zero-constant polynomials and the rank-two mod-constant action -/

section ZeroConstAction

/-- Additive subgroup of integer polynomials vanishing at `0`. -/
noncomputable def zeroConstSubgroup : AddSubgroup (Polynomial ℤ) :=
  AddMonoidHom.ker (Polynomial.evalRingHom (0 : ℤ)).toAddMonoidHom

@[simp, grind =]
theorem mem_zeroConstSubgroup {p : Polynomial ℤ} :
    p ∈ zeroConstSubgroup ↔ p.eval 0 = 0 := Iff.rfl

/-- Additive projection sending `p : Polynomial ℤ` to `p - C (p.eval 0) ∈ zeroConstSubgroup`. -/
noncomputable def toZeroConst : Polynomial ℤ →+ zeroConstSubgroup where
  toFun p := ⟨p - Polynomial.C (p.eval 0), by simp [mem_zeroConstSubgroup]⟩
  map_zero' := by ext1; simp
  map_add' p q := by ext1; simp; ring

@[simp]
theorem toZeroConst_coe (p : Polynomial ℤ) :
    (toZeroConst p : Polynomial ℤ) = p - Polynomial.C (p.eval 0) := by rfl

theorem toZeroConst_add_C (p : Polynomial ℤ) (c : ℤ) :
    toZeroConst (p + Polynomial.C c) = toZeroConst p := by
  ext1; simp

theorem toZeroConst_C (c : ℤ) : toZeroConst (Polynomial.C c) = 0 := by
  ext1; simp

@[simp]
theorem toZeroConst_subtype (p : zeroConstSubgroup) : toZeroConst p.1 = p := by
  ext1; simp [mem_zeroConstSubgroup.mp p.2]

theorem toZeroConst_eq_iff {p q : Polynomial ℤ} :
    toZeroConst p = toZeroConst q ↔ ∃ c : ℤ, p = q + Polynomial.C c := by
  constructor
  · intro h
    have h1 : p - Polynomial.C (p.eval 0) = q - Polynomial.C (q.eval 0) := congrArg Subtype.val h
    refine ⟨p.eval 0 - q.eval 0, ?_⟩
    rw [map_sub]
    calc p = (p - Polynomial.C (p.eval 0)) + Polynomial.C (p.eval 0) := (sub_add_cancel _ _).symm
      _ = (q - Polynomial.C (q.eval 0)) + Polynomial.C (p.eval 0) := by rw [h1]
      _ = q + (Polynomial.C (p.eval 0) - Polynomial.C (q.eval 0)) := by ring
  · rintro ⟨c, rfl⟩; rw [toZeroConst_add_C]

theorem coeff_eq_of_toZeroConst_eq {p q : Polynomial ℤ}
    (h : toZeroConst p = toZeroConst q) {i : ℕ} (hi : 1 ≤ i) :
    p.coeff i = q.coeff i := by
  rcases toZeroConst_eq_iff.mp h with ⟨c, rfl⟩
  rw [Polynomial.coeff_add, Polynomial.coeff_C]
  simp [show i ≠ 0 by omega]

private lemma X_mem_zeroConstSubgroup : Polynomial.X ∈ zeroConstSubgroup := by
  simp [mem_zeroConstSubgroup]

private lemma X_sq_mem_zeroConstSubgroup :
    (Polynomial.X : Polynomial ℤ) ^ 2 ∈ zeroConstSubgroup := by
  simp [mem_zeroConstSubgroup]

private lemma zero_mem_zeroConstSubgroup : (0 : Polynomial ℤ) ∈ zeroConstSubgroup :=
  zeroConstSubgroup.zero_mem

private lemma polyShiftSubgroup_add_C {k : ℕ} (g : polyShiftSubgroup k) (p : Polynomial ℤ)
    (c : ℤ) :
    (g : Equiv.Perm (Polynomial ℤ)) (p + Polynomial.C c) =
      (g : Equiv.Perm (Polynomial ℤ)) p + Polynomial.C c := by
  have hcl : ∀ x ∈ Subgroup.closure (Set.range (polyShiftGen k)), ∀ p c : ℤ,
      ∀ P : Polynomial ℤ, x (P + Polynomial.C c) = x P + Polynomial.C c := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      intro _ c P
      fin_cases i
      · simp [polyShiftGen_zero, polyAddXPow_apply]; ring
      · simp [polyShiftGen_one, polyShiftOne_apply]
    | one => intro _ _ P; simp
    | mul x y _ _ ihx ihy =>
      intro _ c P
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      rw [ihy 0 c P, ihx 0 c (y P)]
    | inv x _ ihx =>
      intro _ c P
      have heq := ihx 0 c (x.symm P)
      apply x.injective
      change x (x.symm (P + Polynomial.C c)) = x (x.symm P + Polynomial.C c)
      rw [x.apply_symm_apply, heq, x.apply_symm_apply]
  have hmem : g.1 ∈ Subgroup.closure (Set.range (polyShiftGen k)) := by
    rw [← polyShiftSubgroup_def]
    exact g.2
  exact hcl g.1 hmem 0 c p

/-- Every `g : polyShiftSubgroup k` preserves constant shifts, inducing an automorphism of
`zeroConstSubgroup`. -/
noncomputable def modConstHom (k : ℕ) : polyShiftSubgroup k →* Equiv.Perm zeroConstSubgroup where
  toFun g :=
    { toFun := fun p ↦ toZeroConst ((g : Equiv.Perm (Polynomial ℤ)) p.1)
      invFun := fun p ↦ toZeroConst ((g⁻¹ : polyShiftSubgroup k).1 p.1)
      left_inv := fun p ↦ by
        simp only [toZeroConst_coe]
        have h : (g⁻¹ : polyShiftSubgroup k).1
            ((g : Equiv.Perm (Polynomial ℤ)) p.1 -
              Polynomial.C ((g.1 p.1).eval 0)) =
            (g⁻¹ : polyShiftSubgroup k).1 (g.1 p.1) +
              Polynomial.C (-((g.1 p.1).eval 0)) := by
          rw [sub_eq_add_neg, ← map_neg]
          exact polyShiftSubgroup_add_C g⁻¹ (g.1 p.1) (-((g.1 p.1).eval 0))
        rw [h, toZeroConst_add_C]
        have hinv : (g⁻¹ : polyShiftSubgroup k).1 (g.1 p.1) = p.1 := by
          change ((g⁻¹ * g : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ)) p.1 = p.1
          simp
        rw [hinv, toZeroConst_subtype]
      right_inv := fun p ↦ by
        simp only [toZeroConst_coe]
        have h : (g : Equiv.Perm (Polynomial ℤ))
            ((g⁻¹ : polyShiftSubgroup k).1 p.1 -
              Polynomial.C (((g⁻¹ : polyShiftSubgroup k).1 p.1).eval 0)) =
            g.1 ((g⁻¹ : polyShiftSubgroup k).1 p.1) +
              Polynomial.C (-(((g⁻¹ : polyShiftSubgroup k).1 p.1).eval 0)) := by
          rw [sub_eq_add_neg, ← map_neg]
          exact polyShiftSubgroup_add_C g _ _
        rw [h, toZeroConst_add_C]
        have hinv : g.1 ((g⁻¹ : polyShiftSubgroup k).1 p.1) = p.1 := by
          change ((g * g⁻¹ : polyShiftSubgroup k) : Equiv.Perm (Polynomial ℤ)) p.1 = p.1
          simp
        rw [hinv, toZeroConst_subtype] }
  map_one' := by ext1 p; simp
  map_mul' g₁ g₂ := by
    ext1 p
    simp only [Equiv.Perm.coe_mul, Function.comp_apply, Equiv.coe_fn_mk, Subgroup.coe_mul]
    simp only [toZeroConst_coe]
    have h := polyShiftSubgroup_add_C g₁ (g₂.1 p.1) (-((g₂.1 p.1).eval 0))
    rw [sub_eq_add_neg, ← map_neg, h, toZeroConst_add_C]

@[simp, grind =]
theorem modConstHom_apply (k : ℕ) (g : polyShiftSubgroup k) (p : zeroConstSubgroup) :
    modConstHom k g p = toZeroConst ((g : Equiv.Perm (Polynomial ℤ)) p.1) := by rfl

private lemma polyShiftSubgroup_exists_trans_shift {k : ℕ} (g : polyShiftSubgroup k) :
    ∃ (q : Polynomial ℤ) (m : ℤ), q.natDegree ≤ k ∧
      (g : Equiv.Perm (Polynomial ℤ)) = polyTrans q * polyShift m := by
  have hcl : ∀ x ∈ Subgroup.closure (Set.range (polyShiftGen k)),
      ∃ (q : Polynomial ℤ) (m : ℤ), q.natDegree ≤ k ∧ x = polyTrans q * polyShift m := by
    intro x hx
    induction hx using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with ⟨i, rfl⟩
      fin_cases i
      · exact ⟨Polynomial.X ^ k, 0, by simp, by simp [polyShiftGen_zero, polyAddXPow_def]⟩
      · exact ⟨0, 1, by simp, by simp [polyShiftGen_one, polyShiftOne_def]⟩
    | one => exact ⟨0, 0, by simp, by simp⟩
    | mul _ _ _ _ ihx ihy =>
      rcases ihx with ⟨q₁, m₁, hq₁, rfl⟩
      rcases ihy with ⟨q₂, m₂, hq₂, rfl⟩
      refine ⟨q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁), m₁ + m₂, ?_, ?_⟩
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le hq₁ ?_)
        have hdeg := Polynomial.natDegree_comp_le (p := q₂) (q := Polynomial.X + Polynomial.C m₁)
        have hX : (Polynomial.X + Polynomial.C m₁).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
        exact hdeg.trans (by nlinarith)
      · ext P
        simp [polyTrans_apply, polyShift_apply, Polynomial.add_comp, Polynomial.comp_assoc,
          add_assoc]
        ring
    | inv _ _ ihx =>
      rcases ihx with ⟨q, m, hq, rfl⟩
      refine ⟨(-q).comp (Polynomial.X + Polynomial.C (-m)), -m, ?_, ?_⟩
      · have hdeg := Polynomial.natDegree_comp_le (p := -q) (q := Polynomial.X + Polynomial.C (-m))
        have hX : (Polynomial.X + Polynomial.C (-m)).natDegree ≤ 1 :=
          (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) (by simp))
        refine hdeg.trans ?_
        have : (-q).natDegree ≤ k := by simpa using hq
        nlinarith
      · rw [mul_inv_rev, ← polyTrans_neg, ← polyShift_neg]
        ext P
        simp [polyTrans_apply, polyShift_apply]
  have hmem : g.1 ∈ Subgroup.closure (Set.range (polyShiftGen k)) := by
    rw [← polyShiftSubgroup_def]
    exact g.2
  exact hcl g.1 hmem

theorem modConstHom_eq_one_iff {k : ℕ} {g : polyShiftSubgroup k} :
    modConstHom k g = 1 ↔
      ∃ c : ℤ, (g : Equiv.Perm (Polynomial ℤ)) = polyTrans (Polynomial.C c) := by
  constructor
  · intro hg
    rcases polyShiftSubgroup_exists_trans_shift g with ⟨q, m, _, hgm⟩
    have h0 := congrArg
      (fun φ : Equiv.Perm zeroConstSubgroup ↦ φ ⟨0, zero_mem_zeroConstSubgroup⟩) hg
    simp only [modConstHom_apply, hgm, Equiv.Perm.coe_mul, Function.comp_apply, polyShift_apply,
      Polynomial.zero_comp, polyTrans_apply, zero_add, Equiv.Perm.coe_one, id_eq] at h0
    have hqC : q = Polynomial.C (q.eval 0) := by
      have hval := congrArg Subtype.val h0
      rw [toZeroConst_coe] at hval
      exact sub_eq_zero.mp hval
    have hlhs : ((modConstHom k g ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1).coeff 1 =
        2 * m := by
      rw [modConstHom_apply, toZeroConst_coe, hgm, Equiv.Perm.coe_mul, Function.comp_apply,
        polyShift_apply, Polynomial.pow_comp, Polynomial.X_comp, polyTrans_apply]
      have hexp : (Polynomial.X + Polynomial.C m) ^ 2 =
          Polynomial.X ^ 2 + Polynomial.C (2 * m) * Polynomial.X + Polynomial.C (m ^ 2) := by
        rw [add_sq, map_mul, map_pow, show Polynomial.C (2 : ℤ) = 2 from rfl]
        ring
      conv_lhs => rw [hqC, hexp]
      rw [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_add,
        Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_C_mul_X,
        Polynomial.coeff_C, Polynomial.coeff_C, Polynomial.coeff_C]
      simp
    have hrhs : (((1 : Equiv.Perm zeroConstSubgroup) ⟨Polynomial.X ^ 2,
        X_sq_mem_zeroConstSubgroup⟩).1).coeff 1 = 0 := by
      simp [Polynomial.coeff_X_pow]
    have hcoeff : 2 * m = 0 := by
      rw [← hlhs, hg, hrhs]
    have hm0 : m = 0 := by omega
    refine ⟨q.eval 0, ?_⟩
    conv_lhs => rw [hgm, hqC, hm0, polyShift_zero, mul_one]
  · rintro ⟨c, hc⟩
    ext1 p
    rw [modConstHom_apply, hc]
    simp only [polyTrans_apply, Equiv.Perm.coe_one, id_eq]
    rw [toZeroConst_add_C, toZeroConst_subtype]

/-- Surjective quotient homomorphism `polyShiftSubgroup k →* (modConstHom k).range`. -/
noncomputable def modConstSurjHom (k : ℕ) : polyShiftSubgroup k →* (modConstHom k).range :=
  (modConstHom k).rangeRestrict

@[simp, grind =]
theorem modConstSurjHom_coe (k : ℕ) (g : polyShiftSubgroup k) :
    (modConstSurjHom k g : Equiv.Perm zeroConstSubgroup) = modConstHom k g := by rfl

private lemma eval_double_modConstHom {k : ℕ} (q : Polynomial ℤ) (m : ℤ)
    (g : polyShiftSubgroup k) (hgm : g.1 = polyTrans q * polyShift m) :
    ((modConstHom k g ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1.coeff 1 -
      (modConstHom k g ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1) = 2 * m := by
  rw [modConstHom_apply, modConstHom_apply, toZeroConst_coe, toZeroConst_coe, hgm]
  simp only [Equiv.Perm.coe_mul, Function.comp_apply, polyShift_apply,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.zero_comp, polyTrans_apply, zero_add]
  have hexp : (Polynomial.X + Polynomial.C m) ^ 2 =
      Polynomial.X ^ 2 + Polynomial.C (2 * m) * Polynomial.X + Polynomial.C (m ^ 2) := by
    rw [add_sq, map_mul, map_pow, show Polynomial.C (2 : ℤ) = 2 from rfl]
    ring
  rw [hexp]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_X_pow,
    Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
  simp

/-- Shift-extraction homomorphism on `(modConstHom k).range` returning `2 * m` for
`modConstHom k (polyTrans q * polyShift m)`. -/
noncomputable def doubleShiftOfModConst (k : ℕ) :
    (modConstHom k).range →* Multiplicative ℤ where
  toFun h := Multiplicative.ofAdd
    ((h.1 ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1.coeff 1 -
      (h.1 ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1)
  map_one' := by simp
  map_mul' h₁ h₂ := by
    rcases h₁.2 with ⟨g₁, hg₁⟩
    rcases h₂.2 with ⟨g₂, hg₂⟩
    rcases polyShiftSubgroup_exists_trans_shift g₁ with ⟨q₁, m₁, _, hgm₁⟩
    rcases polyShiftSubgroup_exists_trans_shift g₂ with ⟨q₂, m₂, _, hgm₂⟩
    have hgm12 : (g₁ * g₂ : polyShiftSubgroup k).1 =
        polyTrans (q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁)) * polyShift (m₁ + m₂) := by
      rw [Subgroup.coe_mul, hgm₁, hgm₂]
      ext P
      simp [polyTrans_apply, polyShift_apply, Polynomial.add_comp, Polynomial.comp_assoc,
        add_assoc]
      ring
    have hmul : (h₁ * h₂).1 = modConstHom k (g₁ * g₂) := by
      rw [Subgroup.coe_mul, ← hg₁, ← hg₂, map_mul]
    have e1 := eval_double_modConstHom q₁ m₁ g₁ hgm₁
    have e2 := eval_double_modConstHom q₂ m₂ g₂ hgm₂
    have e12 := eval_double_modConstHom (q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁)) (m₁ + m₂)
      (g₁ * g₂) hgm12
    change Multiplicative.ofAdd
        (((h₁ * h₂).1 ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1.coeff 1 -
          ((h₁ * h₂).1 ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1) =
      Multiplicative.ofAdd
          ((h₁.1 ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1.coeff 1 -
            (h₁.1 ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1) *
        Multiplicative.ofAdd
          ((h₂.1 ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1.coeff 1 -
            (h₂.1 ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1)
    rw [hmul, ← hg₁, ← hg₂, e1, e2, e12, ← ofAdd_add]
    congr 1; ring

theorem doubleShiftOfModConst_modConstSurjHom (k : ℕ) (q : Polynomial ℤ) (m : ℤ)
    (g : polyShiftSubgroup k) (hg : (g : Equiv.Perm (Polynomial ℤ)) = polyTrans q * polyShift m) :
    doubleShiftOfModConst k (modConstSurjHom k g) = Multiplicative.ofAdd (2 * m) := by
  change Multiplicative.ofAdd
      (((modConstHom k g) ⟨Polynomial.X ^ 2, X_sq_mem_zeroConstSubgroup⟩).1.coeff 1 -
        ((modConstHom k g) ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1) = _
  rw [eval_double_modConstHom q m g hg]

theorem commute_modConst_of_doubleShift_eq_one {k : ℕ} {h₁ h₂ : (modConstHom k).range}
    (hh₁ : doubleShiftOfModConst k h₁ = 1) (hh₂ : doubleShiftOfModConst k h₂ = 1) :
    h₁ * h₂ = h₂ * h₁ := by
  rcases h₁.2 with ⟨g₁, hg₁⟩
  rcases h₂.2 with ⟨g₂, hg₂⟩
  rcases polyShiftSubgroup_exists_trans_shift g₁ with ⟨q₁, m₁, _, hgm₁⟩
  rcases polyShiftSubgroup_exists_trans_shift g₂ with ⟨q₂, m₂, _, hgm₂⟩
  have e1 := doubleShiftOfModConst_modConstSurjHom k q₁ m₁ g₁ hgm₁
  have e2 := doubleShiftOfModConst_modConstSurjHom k q₂ m₂ g₂ hgm₂
  have hh1' : doubleShiftOfModConst k (modConstSurjHom k g₁) = 1 := by
    rw [show modConstSurjHom k g₁ = h₁ from Subtype.ext hg₁]; exact hh₁
  have hh2' : doubleShiftOfModConst k (modConstSurjHom k g₂) = 1 := by
    rw [show modConstSurjHom k g₂ = h₂ from Subtype.ext hg₂]; exact hh₂
  have hm1 : m₁ = 0 := by
    have hadd := congrArg Multiplicative.toAdd (e1.symm.trans hh1')
    simp only [toAdd_ofAdd, toAdd_one] at hadd; omega
  have hm2 : m₂ = 0 := by
    have hadd := congrArg Multiplicative.toAdd (e2.symm.trans hh2')
    simp only [toAdd_ofAdd, toAdd_one] at hadd; omega
  have hg12 : g₁ * g₂ = g₂ * g₁ := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hgm₁, hgm₂, hm1, hm2, polyShift_zero, mul_one, mul_one]
    exact polyTrans_comm q₁ q₂
  apply Subtype.ext
  rw [Subgroup.coe_mul, Subgroup.coe_mul, ← hg₁, ← hg₂, ← map_mul, ← map_mul, hg12]

end ZeroConstAction

/-! ### 2. Higher-rank quotient `pairPolyShiftQuotSubgroup d k` and exact nilpotency class `k` -/

section HigherRankQuotient

/-- Homomorphism sending `g : pairPolyShiftSubgroup d k` to its coordinatewise mod-constant action
on `OrderedPair d → zeroConstSubgroup`. -/
noncomputable def pairModConstHom (d k : ℕ) :
    pairPolyShiftSubgroup d k →* Equiv.Perm (OrderedPair d → zeroConstSubgroup) where
  toFun g := coordPermHom (OrderedPair d) zeroConstSubgroup
    (fun p ↦ modConstHom k (pairCoordHom d k p g))
  map_one' := by
    have : (fun p ↦ modConstHom k (pairCoordHom d k p 1)) = 1 := funext fun p ↦ by simp
    rw [this, map_one]
  map_mul' g₁ g₂ := by
    have : (fun p ↦ modConstHom k (pairCoordHom d k p (g₁ * g₂))) =
        (fun p ↦ modConstHom k (pairCoordHom d k p g₁)) *
        (fun p ↦ modConstHom k (pairCoordHom d k p g₂)) :=
      funext fun p ↦ by simp [map_mul]
    rw [this, map_mul]

/-- The quotient mod constants of `pairPolyShiftSubgroup d k`, realized as a subgroup of
`Equiv.Perm (OrderedPair d → zeroConstSubgroup)`. -/
noncomputable def pairPolyShiftQuotSubgroup (d k : ℕ) :
    Subgroup (Equiv.Perm (OrderedPair d → zeroConstSubgroup)) :=
  (pairModConstHom d k).range

/-- Surjective quotient map from `pairPolyShiftSubgroup d k` onto
`pairPolyShiftQuotSubgroup d k`. -/
noncomputable def pairModConstSurjHom (d k : ℕ) :
    pairPolyShiftSubgroup d k →* pairPolyShiftQuotSubgroup d k :=
  (pairModConstHom d k).rangeRestrict

theorem surjective_pairModConstSurjHom (d k : ℕ) :
    Function.Surjective (pairModConstSurjHom d k) :=
  (pairModConstHom d k).rangeRestrict_surjective

/-- Canonical `d`-element generating family of `pairPolyShiftQuotSubgroup d k`. -/
noncomputable def pairPolyShiftQuotGen (d k : ℕ) (r : Fin d) :
    pairPolyShiftQuotSubgroup d k :=
  pairModConstSurjHom d k (pairPolyShiftSubgroupGen d k r)

theorem closure_range_pairPolyShiftQuotGen (d k : ℕ) :
    Subgroup.closure (Set.range (pairPolyShiftQuotGen d k)) = ⊤ := by
  rw [eq_top_iff]
  rintro q -
  rcases surjective_pairModConstSurjHom d k q with ⟨g, rfl⟩
  have hg : g ∈ Subgroup.closure (Set.range (pairPolyShiftSubgroupGen d k)) := by
    rw [closure_range_pairPolyShiftSubgroupGen]; exact Subgroup.mem_top g
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with ⟨r, rfl⟩
    exact Subgroup.subset_closure ⟨r, rfl⟩
  | one => simpa only [map_one] using Subgroup.one_mem _
  | mul a b _ _ iha ihb =>
    rw [map_mul]; exact Subgroup.mul_mem _ iha ihb
  | inv a _ iha =>
    rw [map_inv]; exact Subgroup.inv_mem _ iha

private lemma pairPolyShiftQuotSubgroup_le_range (d k : ℕ) :
    pairPolyShiftQuotSubgroup d k ≤
      (coordSubgroupProdHom (fun _ : OrderedPair d ↦ (modConstHom k).range)).range := by
  rintro _ ⟨g, rfl⟩
  refine ⟨fun p ↦ (modConstHom k).rangeRestrict (pairCoordHom d k p g), ?_⟩
  refine Equiv.Perm.ext fun P ↦ funext fun p ↦ ?_
  rw [coordSubgroupProdHom_apply,
    show pairModConstHom d k g = coordPermHom (OrderedPair d) zeroConstSubgroup
      (fun q ↦ modConstHom k (pairCoordHom d k q g)) from rfl,
    coordPermHom_apply]
  rfl

/-- Coordinate projection from `pairPolyShiftQuotSubgroup d k` onto `(modConstHom k).range`. -/
noncomputable def pairQuotCoordHom (d k : ℕ) (p : OrderedPair d) :
    pairPolyShiftQuotSubgroup d k →* (modConstHom k).range :=
  (Pi.evalMonoidHom (fun _ : OrderedPair d ↦ (modConstHom k).range) p).comp
    (coordSubgroupLift (pairPolyShiftQuotSubgroup_le_range d k))

theorem pairQuotCoordHom_injective (d k : ℕ) :
    Function.Injective (fun (g : pairPolyShiftQuotSubgroup d k) (p : OrderedPair d) ↦
      pairQuotCoordHom d k p g) :=
  coordSubgroupLift_injective (pairPolyShiftQuotSubgroup_le_range d k)

theorem pairQuotCoordHom_pairModConstSurjHom (d k : ℕ) (p : OrderedPair d)
    (g : pairPolyShiftSubgroup d k) :
    pairQuotCoordHom d k p (pairModConstSurjHom d k g) =
      modConstSurjHom k (pairCoordHom d k p g) := by
  apply Subtype.ext
  have hg : ((pairModConstSurjHom d k g : pairPolyShiftQuotSubgroup d k) :
      Equiv.Perm (OrderedPair d → zeroConstSubgroup)) =
      coordPermHom (OrderedPair d) zeroConstSubgroup
        (fun q ↦ modConstHom k (pairCoordHom d k q g)) := rfl
  exact coe_coordSubgroupLift_of_eq_coordPermHom (pairPolyShiftQuotSubgroup_le_range d k) hg p

/-- Double-shift homomorphism on `pairPolyShiftQuotSubgroup d k` at coordinate `p`. -/
noncomputable def quotDoubleShiftOf (d k : ℕ) (p : OrderedPair d) :
    pairPolyShiftQuotSubgroup d k →* Multiplicative ℤ :=
  (doubleShiftOfModConst k).comp (pairQuotCoordHom d k p)

@[simp, grind =]
theorem quotDoubleShiftOf_apply (d k : ℕ) (p : OrderedPair d)
    (g : pairPolyShiftQuotSubgroup d k) :
    quotDoubleShiftOf d k p g = doubleShiftOfModConst k (pairQuotCoordHom d k p g) := by rfl

private lemma modConst_polyAddXPow_ne_polyShiftOne {k : ℕ} (hk : 1 ≤ k) :
    modConstHom k (polyShiftSubgroupGen k 0) ≠ modConstHom k (polyShiftSubgroupGen k 1) := by
  intro h
  have h0 := congrArg
    (fun φ : Equiv.Perm zeroConstSubgroup ↦ (φ ⟨Polynomial.X, X_mem_zeroConstSubgroup⟩).1) h
  simp only [modConstHom_apply, coe_polyShiftSubgroupGen, polyShiftGen_zero, polyShiftGen_one,
    polyAddXPow_apply, polyShiftOne_apply, Polynomial.X_comp, toZeroConst_coe,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_pow, zero_pow (by omega : k ≠ 0),
    add_zero, Polynomial.eval_one, zero_add, map_one, add_sub_cancel_right] at h0
  have hdeg := congrArg (fun q : Polynomial ℤ ↦ q.coeff k) h0
  rcases eq_or_lt_of_le hk with rfl | hk1
  · simp at hdeg
  · simp [Polynomial.coeff_X, Polynomial.coeff_X_pow, show 1 ≠ k by omega] at hdeg

private lemma pairPolyShiftQuotGen_injective {d k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (pairPolyShiftQuotGen d k) := by
  intro r₁ r₂ heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · let p : OrderedPair d := ⟨(r₁, r₂), hlt⟩
    have hp := congrArg (fun q ↦ (pairQuotCoordHom d k p q).1) heq
    rw [pairPolyShiftQuotGen, pairPolyShiftQuotGen, pairQuotCoordHom_pairModConstSurjHom,
      pairQuotCoordHom_pairModConstSurjHom] at hp
    change modConstHom k (pairCoordHom d k p (pairPolyShiftSubgroupGen d k p.1.1)) =
      modConstHom k (pairCoordHom d k p (pairPolyShiftSubgroupGen d k p.1.2)) at hp
    rw [pairCoordHom_gen_fst, pairCoordHom_gen_snd] at hp
    exact modConst_polyAddXPow_ne_polyShiftOne hk hp
  · let p : OrderedPair d := ⟨(r₂, r₁), hgt⟩
    have hp := congrArg (fun q ↦ (pairQuotCoordHom d k p q).1) heq
    rw [pairPolyShiftQuotGen, pairPolyShiftQuotGen, pairQuotCoordHom_pairModConstSurjHom,
      pairQuotCoordHom_pairModConstSurjHom] at hp
    change modConstHom k (pairCoordHom d k p (pairPolyShiftSubgroupGen d k p.1.2)) =
      modConstHom k (pairCoordHom d k p (pairPolyShiftSubgroupGen d k p.1.1)) at hp
    rw [pairCoordHom_gen_fst, pairCoordHom_gen_snd] at hp
    exact modConst_polyAddXPow_ne_polyShiftOne hk hp.symm

/-- For every `d : ℕ` and `1 ≤ k`, `pairPolyShiftQuotSubgroup d k` has an exact `d`-element
generating set. -/
theorem hasExactGenerators_pairPolyShiftQuotSubgroup (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    HasExactGenerators d (pairPolyShiftQuotSubgroup d k) :=
  hasExactGenerators_of_injective_closure (pairPolyShiftQuotGen_injective hk)
    (closure_range_pairPolyShiftQuotGen d k)

private lemma coeff_X_pow_sub_X_add_C_pow_eq_zero_quot (m : ℤ) {i j : ℕ} (hij : i ≤ j) :
    ((Polynomial.X : Polynomial ℤ) ^ i - (Polynomial.X + Polynomial.C m) ^ i).coeff j = 0 := by
  rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X_add_C_pow]
  rcases eq_or_lt_of_le hij with rfl | hlt
  · simp
  · have hne : j ≠ i := hlt.ne'
    simp [hne, Nat.choose_eq_zero_of_lt hlt]

private lemma coeff_sub_comp_X_add_C_eq_zero_quot {q : Polynomial ℤ} {m : ℤ} {n j : ℕ}
    (hq : q.natDegree ≤ n) (hj : n ≤ j) :
    (q - q.comp (Polynomial.X + Polynomial.C m)).coeff j = 0 := by
  conv_lhs => rw [q.as_sum_range' (n + 1) (Nat.lt_succ_of_le hq)]
  rw [Polynomial.sum_comp, ← Finset.sum_sub_distrib, Polynomial.finsetSum_coeff]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.pow_comp, Polynomial.X_comp, ← mul_sub, Polynomial.coeff_C_mul,
    coeff_X_pow_sub_X_add_C_pow_eq_zero_quot m (by omega), mul_zero]

private lemma natDegree_sub_comp_X_add_C_le_quot {q : Polynomial ℤ} (m : ℤ) {n : ℕ} (hn : 1 ≤ n)
    (hq : q.natDegree ≤ n) :
    (q - q.comp (Polynomial.X + Polynomial.C m)).natDegree ≤ n - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro j hj
  exact coeff_sub_comp_X_add_C_eq_zero_quot hq (by omega)

private lemma polyTrans_mul_polyShift_mul_quot (q₁ : Polynomial ℤ) (m₁ : ℤ)
    (q₂ : Polynomial ℤ) (m₂ : ℤ) :
    (polyTrans q₁ * polyShift m₁) * (polyTrans q₂ * polyShift m₂) =
      polyTrans (q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁)) * polyShift (m₁ + m₂) := by
  have hconj : polyShift m₁ * polyTrans q₂ =
      polyTrans (q₂.comp (Polynomial.X + Polynomial.C m₁)) * polyShift m₁ := by
    rw [← polyShift_mul_polyTrans_mul_inv]
    simp [mul_assoc]
  calc
    (polyTrans q₁ * polyShift m₁) * (polyTrans q₂ * polyShift m₂)
        = polyTrans q₁ * (polyShift m₁ * polyTrans q₂) * polyShift m₂ := by simp [mul_assoc]
    _ = polyTrans q₁ * polyTrans (q₂.comp (Polynomial.X + Polynomial.C m₁)) *
          (polyShift m₁ * polyShift m₂) := by rw [hconj]; simp [mul_assoc]
    _ = polyTrans (q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁)) * polyShift (m₁ + m₂) := by
          rw [← polyTrans_add, ← polyShift_add]

private lemma commutatorElement_polyTrans_mul_polyShift_quot (q₁ : Polynomial ℤ) (m₁ : ℤ)
    (q₂ : Polynomial ℤ) (m₂ : ℤ) :
    ⁅polyTrans q₁ * polyShift m₁, polyTrans q₂ * polyShift m₂⁆ =
      polyTrans ((q₁ - q₁.comp (Polynomial.X + Polynomial.C m₂)) -
        (q₂ - q₂.comp (Polynomial.X + Polynomial.C m₁))) := by
  have h12 := polyTrans_mul_polyShift_mul_quot q₁ m₁ q₂ m₂
  have h21 := polyTrans_mul_polyShift_mul_quot q₂ m₂ q₁ m₁
  rw [add_comm m₂ m₁] at h21
  calc
    ⁅polyTrans q₁ * polyShift m₁, polyTrans q₂ * polyShift m₂⁆
        = ((polyTrans q₁ * polyShift m₁) * (polyTrans q₂ * polyShift m₂)) *
            ((polyTrans q₂ * polyShift m₂) * (polyTrans q₁ * polyShift m₁))⁻¹ := by
          simp [commutatorElement_def, mul_assoc]
    _ = (polyTrans (q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁)) * polyShift (m₁ + m₂)) *
          (polyTrans (q₂ + q₁.comp (Polynomial.X + Polynomial.C m₂)) * polyShift (m₁ + m₂))⁻¹ := by
          rw [h12, h21]
    _ = polyTrans (q₁ + q₂.comp (Polynomial.X + Polynomial.C m₁)) *
          (polyTrans (q₂ + q₁.comp (Polynomial.X + Polynomial.C m₂)))⁻¹ := by
          simp [mul_assoc]
    _ = polyTrans ((q₁ - q₁.comp (Polynomial.X + Polynomial.C m₂)) -
          (q₂ - q₂.comp (Polynomial.X + Polynomial.C m₁))) := by
          rw [← polyTrans_neg, ← polyTrans_add]
          congr 1; ring

private noncomputable def transDegSubgroupQ (k n : ℕ) : Subgroup (polyShiftSubgroup k) where
  carrier := {g | ∃ q : Polynomial ℤ, q.natDegree ≤ n ∧
    (g : Equiv.Perm (Polynomial ℤ)) = polyTrans q}
  one_mem' := ⟨0, by simp, by simp⟩
  mul_mem' := by
    rintro g₁ g₂ ⟨q₁, hq₁, h1⟩ ⟨q₂, hq₂, h2⟩
    refine ⟨q₁ + q₂, (Polynomial.natDegree_add_le _ _).trans (max_le hq₁ hq₂), ?_⟩
    rw [Subgroup.coe_mul, h1, h2, polyTrans_add]
  inv_mem' := by
    rintro g ⟨q, hq, h1⟩
    refine ⟨-q, by simpa using hq, ?_⟩
    rw [Subgroup.coe_inv, h1, polyTrans_neg]

private lemma lowerCentralSeries_top_polyShiftSubgroup_le (k n : ℕ) (hn1 : 1 ≤ n) (hnk : n ≤ k) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup (polyShiftSubgroup k)) n ≤
      transDegSubgroupQ k (k - n) := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro g₁ hg₁ g₂ _
    rcases polyShiftSubgroup_exists_trans_shift g₂ with ⟨q₂, m₂, hq₂, hg₂⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · rcases polyShiftSubgroup_exists_trans_shift g₁ with ⟨q₁, m₁, hq₁, hg₁'⟩
      refine ⟨(q₁ - q₁.comp (Polynomial.X + Polynomial.C m₂)) -
          (q₂ - q₂.comp (Polynomial.X + Polynomial.C m₁)), ?_, ?_⟩
      · exact (Polynomial.natDegree_sub_le _ _).trans
          (max_le (natDegree_sub_comp_X_add_C_le_quot m₂ hnk hq₁)
            (natDegree_sub_comp_X_add_C_le_quot m₁ hnk hq₂))
      · rw [show (⁅g₁, g₂⁆ : polyShiftSubgroup k).1 =
            ⁅(g₁ : Equiv.Perm (Polynomial ℤ)), (g₂ : Equiv.Perm (Polynomial ℤ))⁆ from rfl,
          hg₁', hg₂]
        exact commutatorElement_polyTrans_mul_polyShift_quot q₁ m₁ q₂ m₂
    · have hg₁_le := ih hn_pos (by omega) hg₁
      rcases hg₁_le with ⟨q₁, hq₁, hg₁'⟩
      refine ⟨q₁ - q₁.comp (Polynomial.X + Polynomial.C m₂), ?_, ?_⟩
      · have hdeg := natDegree_sub_comp_X_add_C_le_quot m₂ (by omega : 1 ≤ k - n) hq₁
        omega
      · rw [show (⁅g₁, g₂⁆ : polyShiftSubgroup k).1 =
            ⁅(g₁ : Equiv.Perm (Polynomial ℤ)), (g₂ : Equiv.Perm (Polynomial ℤ))⁆ from rfl,
          hg₁', hg₂]
        have h := commutatorElement_polyTrans_mul_polyShift_quot q₁ 0 q₂ m₂
        simpa using h

private lemma lowerCentralSeries_map_le {G Q : Type*} [Group G] [Group Q] (φ : G →* Q)
    (hsurj : Function.Surjective φ) (n : ℕ) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup Q) n ≤
      (Subgroup.lowerCentralSeries (⊤ : Subgroup G) n).map φ := by
  induction n with
  | zero =>
    intro y _
    rcases hsurj y with ⟨x, rfl⟩
    exact ⟨x, Subgroup.mem_top x, rfl⟩
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro y₁ hy₁ y₂ _
    rcases ih hy₁ with ⟨x₁, hx₁, rfl⟩
    rcases hsurj y₂ with ⟨x₂, rfl⟩
    refine ⟨⁅x₁, x₂⁆, ?_, map_commutatorElement φ x₁ x₂⟩
    rw [Subgroup.lowerCentralSeries_succ]
    exact Subgroup.commutator_mem_commutator hx₁ (Subgroup.mem_top x₂)

private lemma map_lowerCentralSeries_le {G Q : Type*} [Group G] [Group Q] (φ : G →* Q) (n : ℕ) :
    (Subgroup.lowerCentralSeries (⊤ : Subgroup G) n).map φ ≤
      Subgroup.lowerCentralSeries (⊤ : Subgroup Q) n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_succ,
      Subgroup.map_le_iff_le_comap, Subgroup.commutator_le]
    intro u hu v _
    rw [Subgroup.mem_comap, map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (ih ⟨u, hu, rfl⟩) (Subgroup.mem_top _)

private lemma lowerCentralSeries_pairPolyShiftQuotSubgroup_eq_bot (d : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup (pairPolyShiftQuotSubgroup d k)) k = ⊥ := by
  rw [eq_bot_iff]
  intro q hq
  rcases lowerCentralSeries_map_le (pairModConstSurjHom d k) (surjective_pairModConstSurjHom d k) k
      hq with ⟨g, hg, rfl⟩
  rw [Subgroup.mem_bot]
  apply pairQuotCoordHom_injective d k
  ext1 p
  dsimp only
  rw [map_one, pairQuotCoordHom_pairModConstSurjHom]
  have hp_mem : pairCoordHom d k p g ∈
      Subgroup.lowerCentralSeries (⊤ : Subgroup (polyShiftSubgroup k)) k :=
    map_lowerCentralSeries_le (pairCoordHom d k p) k ⟨g, hg, rfl⟩
  rcases lowerCentralSeries_top_polyShiftSubgroup_le k k hk le_rfl hp_mem with ⟨r, hr, hcoe⟩
  rw [Nat.sub_self] at hr
  have hrC : r = Polynomial.C (r.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero hr
  rw [hrC] at hcoe
  apply Subtype.ext
  exact modConstHom_eq_one_iff.mpr ⟨r.coeff 0, hcoe⟩

private noncomputable def iterDiffPolyQ (k : ℕ) : ℕ → Polynomial ℤ
  | 0 => Polynomial.X ^ k
  | d + 1 => iterDiffPolyQ k d - (iterDiffPolyQ k d).comp (Polynomial.X + 1)

private lemma iterDiffPolyQ_mem_lowerCentralSeries (k d : ℕ) :
    polyTrans (iterDiffPolyQ k d) ∈ Subgroup.lowerCentralSeries (polyShiftSubgroup k) d := by
  induction d with
  | zero =>
    simpa [iterDiffPolyQ, ← polyAddXPow_def] using polyAddXPow_mem_polyShiftSubgroup k
  | succ d ih =>
    rw [Subgroup.lowerCentralSeries_succ]
    have hcomm : ⁅polyTrans (iterDiffPolyQ k d), polyShiftOne⁆ =
        polyTrans (iterDiffPolyQ k (d + 1)) := by
      simpa [polyShiftOne_def, iterDiffPolyQ] using
        commutatorElement_polyTrans_polyShift (iterDiffPolyQ k d) 1
    rw [← hcomm]
    exact Subgroup.commutator_mem_commutator ih (polyShiftOne_mem_polyShiftSubgroup k)

private lemma natDegree_and_coeff_iterDiffPolyQ (k : ℕ) :
    ∀ d ≤ k, (iterDiffPolyQ k d).natDegree ≤ k - d ∧
      (iterDiffPolyQ k d).coeff (k - d) = (-1 : ℤ) ^ d * (Nat.descFactorial k d : ℤ)
  | 0, _ => by simp [iterDiffPolyQ]
  | d + 1, hd => by
    obtain ⟨hdeg, hcoeff⟩ := natDegree_and_coeff_iterDiffPolyQ k d (by omega)
    set q := iterDiffPolyQ k d
    set n := k - d
    have hn : 1 ≤ n := by omega
    have hdeg' : (iterDiffPolyQ k (d + 1)).natDegree ≤ k - (d + 1) := by
      have h1 : (q - q.comp (Polynomial.X + Polynomial.C 1)).natDegree ≤ n - 1 :=
        natDegree_sub_comp_X_add_C_le_quot 1 hn hdeg
      have hsub : n - 1 = k - (d + 1) := by omega
      simpa [iterDiffPolyQ, q, hsub] using h1
    refine ⟨hdeg', ?_⟩
    set r := q - Polynomial.C (q.coeff n) * Polynomial.X ^ n
    have hrdeg : r.natDegree ≤ n - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      rcases eq_or_lt_of_le (show n ≤ j by omega) with rfl | hlt
      · simp
      · simp [hlt.ne', Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg hlt)]
    have hrcoeff : (r - r.comp (Polynomial.X + Polynomial.C 1)).coeff (n - 1) = 0 :=
      coeff_sub_comp_X_add_C_eq_zero_quot hrdeg le_rfl
    have hqdecomp : q - q.comp (Polynomial.X + 1) =
        Polynomial.C (q.coeff n) * (Polynomial.X ^ n - (Polynomial.X + 1) ^ n) +
          (r - r.comp (Polynomial.X + Polynomial.C 1)) := by
      have hqeq : q = Polynomial.C (q.coeff n) * Polynomial.X ^ n + r := by simp [r]
      conv_lhs => rw [hqeq]
      simp [Polynomial.add_comp, Polynomial.mul_comp, add_sub_add_comm, mul_sub]
    have hsub : k - (d + 1) = n - 1 := by omega
    rw [iterDiffPolyQ, hsub, hqdecomp, Polynomial.coeff_add, hrcoeff, add_zero,
      Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_add_one_pow]
    have hne : n - 1 ≠ n := by omega
    have hchoose : n.choose (n - 1) = n := by
      simpa using Nat.choose_symm (show 1 ≤ n from hn)
    rw [ite_eq_right hne, hchoose, zero_sub, mul_neg, hcoeff, Nat.descFactorial_succ]
    push_cast; ring

instance isNilpotent_pairPolyShiftQuotSubgroup (d k : ℕ) :
    Group.IsNilpotent (pairPolyShiftQuotSubgroup d k) :=
  Group.nilpotent_of_surjective (pairModConstSurjHom d k) (surjective_pairModConstSurjHom d k)

/-- `pairPolyShiftQuotSubgroup d k` is nilpotent for every `d` and `1 ≤ k`. -/
theorem isNilpotent_and_nilpotencyClass_le_pairPolyShiftQuotSubgroup (d : ℕ) {k : ℕ}
    (hk : 1 ≤ k) :
    Group.IsNilpotent (pairPolyShiftQuotSubgroup d k) ∧
      Group.nilpotencyClass (pairPolyShiftQuotSubgroup d k) ≤ k := by
  have hle : Group.nilpotencyClass (pairPolyShiftQuotSubgroup d k) ≤ k := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
    exact lowerCentralSeries_pairPolyShiftQuotSubgroup_eq_bot d hk
  exact ⟨inferInstance, hle⟩

private lemma lowerCentralSeries_le_self {G : Type*} [Group G] (H : Subgroup G) (n : ℕ) :
    Subgroup.lowerCentralSeries H n ≤ H := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Subgroup.lowerCentralSeries_succ, Subgroup.commutator_le]
    intro x hx y hy
    rw [commutatorElement_def]
    exact H.mul_mem (H.mul_mem (H.mul_mem (ih hx) hy) (H.inv_mem (ih hx))) (H.inv_mem hy)

/-- For every `2 ≤ d` and `1 ≤ k`, `pairPolyShiftQuotSubgroup d k` has exact nilpotency class
`k`. -/
theorem nilpotencyClass_pairPolyShiftQuotSubgroup {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    Group.nilpotencyClass (pairPolyShiftQuotSubgroup d k) = k := by
  have hle := (isNilpotent_and_nilpotencyClass_le_pairPolyShiftQuotSubgroup d hk).2
  have hnot : ¬ Group.nilpotencyClass (pairPolyShiftQuotSubgroup d k) ≤ k - 1 := by
    intro hle'
    have hbot : Subgroup.lowerCentralSeries (⊤ : Subgroup (pairPolyShiftQuotSubgroup d k))
        (k - 1) = ⊥ :=
      (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mpr hle'
    have hmem_sub : (⟨polyTrans (iterDiffPolyQ k (k - 1)),
        lowerCentralSeries_le_self (polyShiftSubgroup k) (k - 1)
          (iterDiffPolyQ_mem_lowerCentralSeries k (k - 1))⟩ :
        polyShiftSubgroup k) ∈
        Subgroup.lowerCentralSeries (⊤ : Subgroup (polyShiftSubgroup k)) (k - 1) := by
      have hsub := Subgroup.top_subtype_lowerCentralSeries (polyShiftSubgroup k) (k - 1)
      have hmem : polyTrans (iterDiffPolyQ k (k - 1)) ∈
          (Subgroup.lowerCentralSeries (⊤ : Subgroup (polyShiftSubgroup k)) (k - 1)).map
            (polyShiftSubgroup k).subtype := by
        rw [hsub]
        exact iterDiffPolyQ_mem_lowerCentralSeries k (k - 1)
      rcases hmem with ⟨y, hy, hycoe⟩
      have hy_eq : y = ⟨polyTrans (iterDiffPolyQ k (k - 1)),
          lowerCentralSeries_le_self (polyShiftSubgroup k) (k - 1)
            (iterDiffPolyQ_mem_lowerCentralSeries k (k - 1))⟩ :=
        Subtype.ext (by simpa using hycoe)
      rwa [← hy_eq]
    let p : OrderedPair d := ⟨(⟨0, by omega⟩, ⟨1, by omega⟩), by simp⟩
    have hsurj : Function.Surjective (pairCoordHom d k p) := surjective_pairCoordHom d k p
    obtain ⟨g, hg, hgp⟩ := lowerCentralSeries_map_le (pairCoordHom d k p) hsurj (k - 1) hmem_sub
    have hq_mem : pairModConstSurjHom d k g ∈
        Subgroup.lowerCentralSeries (⊤ : Subgroup (pairPolyShiftQuotSubgroup d k)) (k - 1) :=
      map_lowerCentralSeries_le (pairModConstSurjHom d k) (k - 1) ⟨g, hg, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hq_mem
    have hp_one : pairQuotCoordHom d k p (pairModConstSurjHom d k g) = 1 := by
      rw [hq_mem, map_one]
    rw [pairQuotCoordHom_pairModConstSurjHom, hgp] at hp_one
    have hcoeff1 : (iterDiffPolyQ k (k - 1)).coeff 1 =
        (-1 : ℤ) ^ (k - 1) * (Nat.descFactorial k (k - 1) : ℤ) := by
      have h := (natDegree_and_coeff_iterDiffPolyQ k (k - 1) (by omega)).2
      rwa [show k - (k - 1) = 1 by omega] at h
    have hev0 := congrArg
      (fun φ : (modConstHom k).range ↦ (φ.1 ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1) hp_one
    have hlhs : ((modConstSurjHom k ⟨polyTrans (iterDiffPolyQ k (k - 1)),
        lowerCentralSeries_le_self (polyShiftSubgroup k) (k - 1)
          (iterDiffPolyQ_mem_lowerCentralSeries k (k - 1))⟩).1
        ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1 = (iterDiffPolyQ k (k - 1)).coeff 1 := by
      change (toZeroConst (polyTrans (iterDiffPolyQ k (k - 1)) 0)).1.coeff 1 = _
      rw [polyTrans_apply, zero_add, toZeroConst_coe, Polynomial.coeff_sub, Polynomial.coeff_C]
      simp
    have hrhs : (((1 : (modConstHom k).range).1)
        ⟨0, zero_mem_zeroConstSubgroup⟩).1.coeff 1 = 0 := by simp
    rw [hlhs, hrhs, hcoeff1] at hev0
    have hpos : (Nat.descFactorial k (k - 1) : ℤ) ≠ 0 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
      have hc : 0 < k.choose (k - 1) := Nat.choose_pos (by omega)
      have hf : 0 < (k - 1).factorial := Nat.factorial_pos _
      positivity
    exact mul_ne_zero (pow_ne_zero _ (by decide)) hpos hev0
  omega

end HigherRankQuotient

/-! ### 3. Rolle-based scaled word injectivity mod constants for `3 ≤ k` -/

section RolleScaledInjectivity

private lemma coeff_multiset_sum_X_add_C_pow_quot (M : Multiset ℕ) (k i : ℕ) :
    ((M.map (fun u : ℕ ↦ (Polynomial.X + Polynomial.C (u : ℤ)) ^ k)).sum).coeff i =
      (k.choose i : ℤ) * (M.map (fun u : ℕ ↦ (u : ℤ) ^ (k - i))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Polynomial.coeff_add,
      Polynomial.coeff_X_add_C_pow, ih, Multiset.map_cons, Multiset.sum_cons]
    ring

private lemma univ_val_map_getElem_quot (L : List ℚ) :
    (Finset.univ : Finset (Fin L.length)).val.map (fun i ↦ L[i.1]) = Multiset.ofList L := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, Finset.map_val, Multiset.map_map]
    change x ::ₘ (Finset.univ : Finset (Fin xs.length)).val.map (fun i ↦ xs[i.1]) =
      x ::ₘ Multiset.ofList xs
    rw [ih]

private lemma multiset_mul_esymm_eq_sum_quot (M : Multiset ℚ) (j : ℕ) :
    (j : ℚ) * M.esymm j =
      (-1 : ℚ) ^ (j + 1) *
        ∑ a ∈ (Finset.antidiagonal j).filter (fun a : ℕ × ℕ ↦ a.1 < j),
          (-1 : ℚ) ^ a.1 * M.esymm a.1 * (M.map (fun x : ℚ ↦ x ^ a.2)).sum := by
  let L : List ℚ := M.toList
  have hL : Multiset.ofList L = M := Multiset.coe_toList M
  let u : Fin L.length → ℚ := fun i ↦ L[i.1]
  have hu : (Finset.univ : Finset (Fin L.length)).val.map u = M :=
    (univ_val_map_getElem_quot L).trans hL
  have hnewton :=
    congrArg (MvPolynomial.aeval u) (MvPolynomial.mul_esymm_eq_sum (Fin L.length) ℚ j)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, hu] at hnewton
  rw [hnewton]
  congr 1
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  simp only [MvPolynomial.psum, map_sum, map_pow, MvPolynomial.aeval_X]
  rw [← hu, Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

private lemma esymm_eq_of_power_sums_eq_quot {A B : Multiset ℚ} {k : ℕ}
    (hpow : ∀ j, 1 ≤ j → j ≤ k →
      (A.map (fun x : ℚ ↦ x ^ j)).sum = (B.map (fun x : ℚ ↦ x ^ j)).sum) :
    ∀ j ≤ k, A.esymm j = B.esymm j := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hjpos
    · simp
    · have hA := multiset_mul_esymm_eq_sum_quot A j
      have hB := multiset_mul_esymm_eq_sum_quot B j
      have hsum :
          (∑ a ∈ (Finset.antidiagonal j).filter (fun a : ℕ × ℕ ↦ a.1 < j),
            (-1 : ℚ) ^ a.1 * A.esymm a.1 * (A.map (fun x : ℚ ↦ x ^ a.2)).sum) =
          (∑ a ∈ (Finset.antidiagonal j).filter (fun a : ℕ × ℕ ↦ a.1 < j),
            (-1 : ℚ) ^ a.1 * B.esymm a.1 * (B.map (fun x : ℚ ↦ x ^ a.2)).sum) := by
        refine Finset.sum_congr rfl fun a ha ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at ha
        rw [ih a.1 ha.2 (by omega), hpow a.2 (by omega) (by omega)]
      rw [hsum, ← hB] at hA
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hjpos.ne') hA

private lemma count_sub_one_le_count_roots_derivative_quot (M : Multiset ℕ) {u : ℕ}
    (hf0 : (Polynomial.derivative ((M.map (Nat.cast : ℕ → ℚ)).map
      (fun t ↦ Polynomial.X - Polynomial.C t)).prod) ≠ 0) :
    M.count u - 1 ≤
      (Polynomial.derivative ((M.map (Nat.cast : ℕ → ℚ)).map
        (fun t ↦ Polynomial.X - Polynomial.C t)).prod).roots.count (u : ℚ) := by
  let MQ : Multiset ℚ := M.map Nat.cast
  let f : Polynomial ℚ := (MQ.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod
  change f.derivative ≠ 0 at hf0
  change M.count u - 1 ≤ f.derivative.roots.count (u : ℚ)
  have hroots : f.roots = MQ := Polynomial.roots_multiset_prod_X_sub_C MQ
  have hcnt : M.count u = Polynomial.rootMultiplicity (u : ℚ) f := by
    rw [← Polynomial.count_roots, hroots]
    exact (Multiset.count_map_eq_count' Nat.cast M Nat.cast_injective u).symm
  rw [Polynomial.count_roots, Polynomial.le_rootMultiplicity_iff hf0, hcnt]
  exact Polynomial.pow_sub_one_dvd_derivative_of_pow_dvd
    (Polynomial.pow_rootMultiplicity_dvd f (u : ℚ))

private lemma sum_toFinset_count_sub_one {M : Multiset ℕ} :
    ∑ u ∈ M.toFinset, (M.count u - 1) = M.card - M.toFinset.card := by
  have hle : M.toFinset.card ≤ M.card := by
    calc M.toFinset.card = ∑ _u ∈ M.toFinset, 1 := by simp
      _ ≤ ∑ u ∈ M.toFinset, M.count u :=
          Finset.sum_le_sum fun u hu ↦ Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hu)
      _ = M.card := Multiset.toFinset_sum_count_eq M
  have hsum : ∑ u ∈ M.toFinset, (M.count u - 1) + M.toFinset.card = M.card := by
    calc ∑ u ∈ M.toFinset, (M.count u - 1) + M.toFinset.card
        = ∑ u ∈ M.toFinset, (M.count u - 1) + ∑ _u ∈ M.toFinset, 1 := by simp
      _ = ∑ u ∈ M.toFinset, (M.count u - 1 + 1) := (Finset.sum_add_distrib).symm
      _ = ∑ u ∈ M.toFinset, M.count u := by
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hp : 1 ≤ M.count u := Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hu)
          omega
      _ = M.card := Multiset.toFinset_sum_count_eq M
  omega

private lemma eval_real_map_eq_zero_of_mem {M : Multiset ℕ} {u : ℕ} (hu : u ∈ M) :
    ((((M.map (Nat.cast : ℕ → ℚ)).map
      (fun t ↦ Polynomial.X - Polynomial.C t)).prod).map (Rat.castHom ℝ)).eval (u : ℝ) = 0 := by
  rw [Polynomial.map_multiset_prod, Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
  refine Multiset.mem_map.mpr ⟨(Polynomial.X - Polynomial.C (u : ℚ)).map (Rat.castHom ℝ), ?_, ?_⟩
  · exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (u : ℚ),
      Multiset.mem_map.mpr ⟨(u : ℚ), Multiset.mem_map.mpr ⟨u, hu, rfl⟩, rfl⟩, rfl⟩
  · simp

private lemma mem_range_of_mem_roots_eq_sum_count {k : ℕ} {p : Polynomial ℚ}
    (hp : p.roots.card = ∑ u ∈ Finset.range (k + 1), p.roots.count (u : ℚ))
    {q : ℚ} (hq : q ∈ p.roots) :
    ∃ u ∈ Finset.range (k + 1), q = (u : ℚ) := by
  classical
  let S : Finset ℚ := (Finset.range (k + 1)).image Nat.cast
  have hS : ∑ z ∈ S, p.roots.count z = p.roots.card := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ Nat.cast_injective h), ← hp]
  let T : Finset ℚ := S ∪ p.roots.toFinset
  have hT : ∑ z ∈ T, p.roots.count z = p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq p.roots]
    symm
    refine Finset.sum_subset Finset.subset_union_right fun z _ hz ↦ ?_
    exact Multiset.count_eq_zero.mpr (by rwa [Multiset.mem_toFinset] at hz)
  have hdiff : ∑ z ∈ T \ S, p.roots.count z = 0 := by
    have hsplit := Finset.sum_sdiff (f := fun z ↦ p.roots.count z)
      (Finset.subset_union_left : S ⊆ T)
    linarith
  by_contra hnot
  have hqS : q ∉ S := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨u, hu, rfl⟩
    exact hnot ⟨u, hu, rfl⟩
  have hqTS : q ∈ T \ S :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hq), hqS⟩
  have hq0 := Finset.sum_eq_zero_iff.mp hdiff q hqTS
  exact absurd (Multiset.count_pos.mpr hq) (by omega)

private lemma not_mem_and_succ_of_rolle {k : ℕ} {M : Multiset ℕ}
    (hcard : M.card = k) (hk : 1 ≤ k)
    (hroots_range : (Polynomial.derivative ((M.map (Nat.cast : ℕ → ℚ)).map
        (fun t ↦ Polynomial.X - Polynomial.C t)).prod).roots.card =
      ∑ u ∈ Finset.range (k + 1),
        (Polynomial.derivative ((M.map (Nat.cast : ℕ → ℚ)).map
          (fun t ↦ Polynomial.X - Polynomial.C t)).prod).roots.count (u : ℚ))
    (hroots_deg : (Polynomial.derivative ((M.map (Nat.cast : ℕ → ℚ)).map
        (fun t ↦ Polynomial.X - Polynomial.C t)).prod).roots.card =
      (Polynomial.derivative ((M.map (Nat.cast : ℕ → ℚ)).map
        (fun t ↦ Polynomial.X - Polynomial.C t)).prod).natDegree)
    {i : ℕ} (hi : i ∈ M) (hi1 : i + 1 ∈ M) : False := by
  let MQ : Multiset ℚ := M.map Nat.cast
  let f : Polynomial ℚ := (MQ.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod
  have hdf : f.natDegree = k :=
    (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card MQ).trans
      ((Multiset.card_map _ _).trans hcard)
  have hfderiv_ne : f.derivative ≠ 0 := by
    rw [Polynomial.derivative_ne_zero, hdf]; omega
  let fR : Polynomial ℝ := f.map (Rat.castHom ℝ)
  have hab : (i : ℝ) < ((i + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self i
  have hf0 : fR.eval (i : ℝ) = 0 := eval_real_map_eq_zero_of_mem hi
  have hf1 : fR.eval ((i + 1 : ℕ) : ℝ) = 0 := eval_real_map_eq_zero_of_mem hi1
  obtain ⟨c, hc, hderiv_c⟩ := exists_hasDerivAt_eq_zero hab
    (fun x _ ↦ (fR.hasDerivAt x).continuousAt.continuousWithinAt) (hf0.trans hf1.symm)
    (fun x _ ↦ fR.hasDerivAt x)
  have hsplits : f.derivative.Splits := Polynomial.splits_iff_card_roots.mpr hroots_deg
  have heq_prod := hsplits.eq_prod_roots
  have hfR_deriv : fR.derivative =
      Polynomial.C (f.derivative.leadingCoeff : ℝ) *
        (f.derivative.roots.map (fun q : ℚ ↦ Polynomial.X - Polynomial.C (q : ℝ))).prod := by
    rw [show fR.derivative = f.derivative.map (Rat.castHom ℝ) from Polynomial.derivative_map f _]
    conv_lhs => rw [heq_prod]
    rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_multiset_prod, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl fun q _ ↦ by
      simp only [Function.comp_apply, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
      rfl
  rw [hfR_deriv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod] at hderiv_c
  have hlc : (f.derivative.leadingCoeff : ℝ) ≠ 0 :=
    Rat.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hfderiv_ne)
  rcases mul_eq_zero.mp hderiv_c with h0 | hprod
  · exact hlc h0
  · rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod
    rcases hprod with ⟨p, hp_mem, hqc⟩
    rcases Multiset.mem_map.mp hp_mem with ⟨q, hq_root, rfl⟩
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hqc
    obtain ⟨u, _, rfl⟩ := mem_range_of_mem_roots_eq_sum_count hroots_range hq_root
    have hcu : c = (u : ℝ) := hqc.trans (by norm_cast)
    rw [hcu] at hc
    have hlt1 : i < u := by exact_mod_cast hc.1
    have hlt2 : u < i + 1 := by exact_mod_cast hc.2
    omega

private lemma parity_mem_of_alternating {k : ℕ} {A B : Multiset ℕ}
    (hAB_union : ∀ u ∈ Finset.range (k + 1), u ∈ A ∨ u ∈ B)
    (_hdisj : Disjoint A B)
    (hA_no_cons : ∀ i, i ∈ A → i + 1 ∈ A → False)
    (hB_no_cons : ∀ i, i ∈ B → i + 1 ∈ B → False)
    (h0A : 0 ∈ A) :
    ∀ u ≤ k, (u % 2 = 0 → u ∈ A) ∧ (u % 2 = 1 → u ∈ B) := by
  intro u hu
  induction u with
  | zero => exact ⟨fun _ ↦ h0A, fun h ↦ by simp at h⟩
  | succ u ih =>
    have hu' := ih (by omega)
    have hmem : u + 1 ∈ A ∨ u + 1 ∈ B := hAB_union (u + 1) (Finset.mem_range.mpr (by omega))
    rcases Nat.mod_two_eq_zero_or_one u with hu0 | hu1
    · have huA : u ∈ A := hu'.1 hu0
      have hnotA : u + 1 ∉ A := fun h ↦ hA_no_cons u huA h
      have hu1B : u + 1 ∈ B := hmem.resolve_left hnotA
      have hm1 : (u + 1) % 2 = 1 := by omega
      exact ⟨fun h ↦ by omega, fun _ ↦ hu1B⟩
    · have huB : u ∈ B := hu'.2 hu1
      have hnotB : u + 1 ∉ B := fun h ↦ hB_no_cons u huB h
      have hu1A : u + 1 ∈ A := hmem.resolve_right hnotB
      have hm0 : (u + 1) % 2 = 0 := by omega
      exact ⟨fun _ ↦ hu1A, fun h ↦ by omega⟩

private lemma abs_eval_two_lt_abs_eval_zero_of_odds {B : Multiset ℕ} (h3 : 3 ∈ B)
    (hodd : ∀ b ∈ B, b % 2 = 1) :
    |((B.map (fun b : ℕ ↦ (2 : ℚ) - (b : ℚ))).prod)| <
      |((B.map (fun b : ℕ ↦ (0 : ℚ) - (b : ℚ))).prod)| := by
  have hB : B = 3 ::ₘ (B.erase 3) := (Multiset.cons_erase h3).symm
  let R := B.erase 3
  have hR_odd : ∀ b ∈ R, b % 2 = 1 := fun b hb ↦ hodd b (Multiset.mem_of_mem_erase hb)
  have habs_prod : ∀ (x : ℚ) (M : Multiset ℕ),
      |(M.map (fun b : ℕ ↦ x - (b : ℚ))).prod| =
        (M.map (fun b : ℕ ↦ |x - (b : ℚ)|)).prod := by
    intro x M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a s ih => simp [abs_mul, ih]
  rw [hB, Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
    abs_mul, abs_mul, habs_prod, habs_prod]
  have h3_lt : |(2 : ℚ) - (3 : ℕ)| < |(0 : ℚ) - (3 : ℕ)| := by norm_num
  have hR_le : (R.map (fun b : ℕ ↦ |(2 : ℚ) - (b : ℚ)|)).prod ≤
      (R.map (fun b : ℕ ↦ |(0 : ℚ) - (b : ℚ)|)).prod := by
    suffices ∀ S : Multiset ℕ, (∀ b ∈ S, b % 2 = 1) →
        (S.map (fun b : ℕ ↦ |(2 : ℚ) - (b : ℚ)|)).prod ≤
          (S.map (fun b : ℕ ↦ |(0 : ℚ) - (b : ℚ)|)).prod from this R hR_odd
    intro S hS_odd
    induction S using Multiset.induction_on with
    | empty => simp
    | cons b s ih =>
      have hb_odd : b % 2 = 1 := hS_odd b (Multiset.mem_cons_self b s)
      have hs_odd : ∀ x ∈ s, x % 2 = 1 := fun x hx ↦ hS_odd x (Multiset.mem_cons_of_mem hx)
      have hb_le : |(2 : ℚ) - (b : ℚ)| ≤ |(0 : ℚ) - (b : ℚ)| := by
        rcases eq_or_lt_of_le (show 1 ≤ b by omega) with rfl | hb3
        · norm_num
        · have hb_ge3 : (3 : ℚ) ≤ (b : ℚ) := by exact_mod_cast (by omega : 3 ≤ b)
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
      have hs_nn : 0 ≤ (s.map (fun c : ℕ ↦ |(2 : ℚ) - (c : ℚ)|)).prod :=
        Multiset.prod_nonneg
          fun y hy ↦ by rcases Multiset.mem_map.mp hy with ⟨c, _, rfl⟩; exact abs_nonneg _
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact mul_le_mul hb_le (ih hs_odd) hs_nn (abs_nonneg _)
  have hR_pos : 0 < (R.map (fun b : ℕ ↦ |(2 : ℚ) - (b : ℚ)|)).prod := by
    refine Multiset.prod_pos fun y hy ↦ ?_
    rcases Multiset.mem_map.mp hy with ⟨b, hb, rfl⟩
    have hb_odd : b % 2 = 1 := hR_odd b hb
    have hb_ne2 : (b : ℚ) ≠ 2 := by exact_mod_cast (by omega : b ≠ 2)
    exact abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hb_ne2))
  have hlt_mul : |(2 : ℚ) - (3 : ℕ)| * (R.map (fun b : ℕ ↦ |(2 : ℚ) - (b : ℚ)|)).prod <
      |(0 : ℚ) - (3 : ℕ)| * (R.map (fun b : ℕ ↦ |(0 : ℚ) - (b : ℚ)|)).prod := by
    calc |(2 : ℚ) - (3 : ℕ)| * (R.map (fun b : ℕ ↦ |(2 : ℚ) - (b : ℚ)|)).prod
        < |(0 : ℚ) - (3 : ℕ)| * (R.map (fun b : ℕ ↦ |(2 : ℚ) - (b : ℚ)|)).prod :=
          mul_lt_mul_of_pos_right h3_lt hR_pos
      _ ≤ |(0 : ℚ) - (3 : ℕ)| * (R.map (fun b : ℕ ↦ |(0 : ℚ) - (b : ℚ)|)).prod :=
          mul_le_mul_of_nonneg_left hR_le (abs_nonneg _)
  simpa [R] using hlt_mul

private lemma sum_range_count_le_roots_card (p : Polynomial ℚ) (n : ℕ) :
    ∑ u ∈ Finset.range n, p.roots.count (u : ℚ) ≤ p.roots.card := by
  classical
  let S : Finset ℚ := (Finset.range n).image Nat.cast
  have h1 : (∑ u ∈ Finset.range n, p.roots.count (u : ℚ)) = ∑ z ∈ S, p.roots.count z :=
    (Finset.sum_image (f := fun z : ℚ ↦ p.roots.count z)
      fun _ _ _ _ h ↦ Nat.cast_injective h).symm
  rw [h1]
  let T : Finset ℚ := S ∪ p.roots.toFinset
  have hsub : ∑ z ∈ S, p.roots.count z ≤ ∑ z ∈ T, p.roots.count z :=
    Finset.sum_le_sum_of_subset Finset.subset_union_left
  have hT : ∑ z ∈ T, p.roots.count z = p.roots.card := by
    rw [← Multiset.toFinset_sum_count_eq p.roots]
    symm
    refine Finset.sum_subset Finset.subset_union_right fun z _ hz ↦ ?_
    exact Multiset.count_eq_zero.mpr (by rwa [Multiset.mem_toFinset] at hz)
  exact hsub.trans_eq hT

private lemma absurd_disjoint_diff_constant {k : ℕ} (hk : 3 ≤ k) {A B : Multiset ℕ}
    (hA0 : A ≠ 0) (hm_eq : A.card = B.card) (hm_le : A.card ≤ k)
    (hdisj : Disjoint A B)
    (hA_bound : ∀ u ∈ A, u < k + 1) (hB_bound : ∀ u ∈ B, u < k + 1)
    (hpowZ : ∀ j, 1 ≤ j → j ≤ k - 1 →
      (A.map (fun u : ℕ ↦ (u : ℤ) ^ j)).sum = (B.map (fun u : ℕ ↦ (u : ℤ) ^ j)).sum) :
    False := by
  let AQ : Multiset ℚ := A.map Nat.cast
  let BQ : Multiset ℚ := B.map Nat.cast
  have hpowQ : ∀ j, 1 ≤ j → j ≤ k - 1 →
      (AQ.map (fun x : ℚ ↦ x ^ j)).sum = (BQ.map (fun x : ℚ ↦ x ^ j)).sum := by
    intro j hj1 hjk
    have hcast := congrArg (Int.cast : ℤ → ℚ) (hpowZ j hj1 hjk)
    simpa [AQ, BQ, Multiset.map_map] using hcast
  have hesymm := esymm_eq_of_power_sums_eq_quot hpowQ
  let f : Polynomial ℚ := (AQ.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod
  let g : Polynomial ℚ := (BQ.map (fun t ↦ Polynomial.X - Polynomial.C t)).prod
  rcases lt_or_eq_of_le hm_le with hmlt | hmeq
  · have hfg : f = g := by
      dsimp only [f, g]
      rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm]
      have hcAQ : AQ.card = A.card := Multiset.card_map _ _
      have hcBQ : BQ.card = A.card := (Multiset.card_map _ _).trans hm_eq.symm
      rw [hcAQ, hcBQ]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [hesymm j (by omega)]
    have hroots : AQ = BQ := by simpa [f, g] using congrArg Polynomial.roots hfg
    have hAB : A = B := Multiset.map_injective Nat.cast_injective hroots
    obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hA0
    exact Multiset.disjoint_left.mp hdisj hx (hAB ▸ hx)
  · have hcAQ : AQ.card = k := (Multiset.card_map _ _).trans hmeq
    have hcBQ : BQ.card = k := (Multiset.card_map _ _).trans (hm_eq.symm.trans hmeq)
    have hdf : f.natDegree = k := (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card AQ).trans hcAQ
    have hdg : g.natDegree = k := (Polynomial.natDegree_multiset_prod_X_sub_C_eq_card BQ).trans hcBQ
    have hderiv_eq : f.derivative = g.derivative := by
      ext i
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative]
      congr 1
      by_cases hi : i + 1 ≤ k
      · have hiA : i + 1 ≤ AQ.card := hcAQ.symm ▸ hi
        have hiB : i + 1 ≤ BQ.card := hcBQ.symm ▸ hi
        dsimp only [f, g]
        rw [Multiset.prod_X_sub_C_coeff AQ hiA, Multiset.prod_X_sub_C_coeff BQ hiB, hcAQ, hcBQ,
          hesymm (k - (i + 1)) (by omega)]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    have hfderiv_ne : f.derivative ≠ 0 := by rw [Polynomial.derivative_ne_zero, hdf]; omega
    have hgderiv_ne : g.derivative ≠ 0 := hderiv_eq ▸ hfderiv_ne
    have hfg_const : f - g = Polynomial.C ((f - g).coeff 0) := by
      refine Polynomial.eq_C_of_natDegree_le_zero ?_
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro j hj
      have hj1 : 1 ≤ j := by omega
      have hder := congrArg (fun p : Polynomial ℚ ↦ p.coeff (j - 1)) hderiv_eq
      have hcast_eq : ((j - 1 : ℕ) : ℚ) + 1 = (j : ℚ) := by
        exact_mod_cast (show j - 1 + 1 = j by omega)
      rw [Polynomial.coeff_derivative, Polynomial.coeff_derivative, show j - 1 + 1 = j by omega,
        hcast_eq, mul_comm (f.coeff j), mul_comm (g.coeff j)] at hder
      have hcast_ne : (j : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcj : f.coeff j = g.coeff j := mul_left_cancel₀ hcast_ne hder
      rw [Polynomial.coeff_sub, hcj, sub_self]
    have hSA_sub : A.toFinset ⊆ Finset.range (k + 1) := fun u hu ↦
      Finset.mem_range.mpr (hA_bound u (Multiset.mem_toFinset.mp hu))
    have hSB_sub : B.toFinset ⊆ Finset.range (k + 1) := fun u hu ↦
      Finset.mem_range.mpr (hB_bound u (Multiset.mem_toFinset.mp hu))
    have hSAB_disj : Disjoint A.toFinset B.toFinset :=
      Finset.disjoint_left.mpr fun u huA huB ↦
        Multiset.disjoint_left.mp hdisj (Multiset.mem_toFinset.mp huA)
          (Multiset.mem_toFinset.mp huB)
    have hsumA_le : k - A.toFinset.card ≤ ∑ u ∈ A.toFinset, f.derivative.roots.count (u : ℚ) := by
      rw [← hmeq, ← sum_toFinset_count_sub_one]
      exact Finset.sum_le_sum fun u _ ↦
        count_sub_one_le_count_roots_derivative_quot A hfderiv_ne
    have hsumB_le : k - B.toFinset.card ≤ ∑ u ∈ B.toFinset, f.derivative.roots.count (u : ℚ) := by
      rw [← hm_eq.symm.trans hmeq, ← sum_toFinset_count_sub_one]
      refine Finset.sum_le_sum fun u _ ↦ ?_
      have hle := count_sub_one_le_count_roots_derivative_quot B hgderiv_ne (u := u)
      change _ ≤ g.derivative.roots.count (u : ℚ) at hle
      rwa [← hderiv_eq] at hle
    have hsum_union_eq :
        ∑ u ∈ A.toFinset ∪ B.toFinset, f.derivative.roots.count (u : ℚ) =
          (∑ u ∈ A.toFinset, f.derivative.roots.count (u : ℚ)) +
            ∑ u ∈ B.toFinset, f.derivative.roots.count (u : ℚ) :=
      Finset.sum_union hSAB_disj
    have hsum_range_le :
        ∑ u ∈ A.toFinset ∪ B.toFinset, f.derivative.roots.count (u : ℚ) ≤
          ∑ u ∈ Finset.range (k + 1), f.derivative.roots.count (u : ℚ) :=
      Finset.sum_le_sum_of_subset (Finset.union_subset hSA_sub hSB_sub)
    have hroots_le : ∑ u ∈ Finset.range (k + 1), f.derivative.roots.count (u : ℚ) ≤ k - 1 := by
      calc ∑ u ∈ Finset.range (k + 1), f.derivative.roots.count (u : ℚ)
          ≤ f.derivative.roots.card := sum_range_count_le_roots_card f.derivative (k + 1)
        _ ≤ f.derivative.natDegree := Polynomial.card_roots' f.derivative
        _ = k - 1 := by rw [Polynomial.natDegree_derivative, hdf]
    have hcard_union : (A.toFinset ∪ B.toFinset).card ≤ k + 1 :=
      (Finset.card_le_card (Finset.union_subset hSA_sub hSB_sub)).trans (by simp)
    rw [Finset.card_union_of_disjoint hSAB_disj] at hcard_union
    have hcard_ge : k + 1 ≤ A.toFinset.card + B.toFinset.card := by omega
    have hcard_eq : (A.toFinset ∪ B.toFinset).card = (Finset.range (k + 1)).card := by
      rw [Finset.card_union_of_disjoint hSAB_disj, Finset.card_range]; omega
    have hunion_eq : A.toFinset ∪ B.toFinset = Finset.range (k + 1) :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hSA_sub hSB_sub) hcard_eq.ge
    have hroots_card_eq : f.derivative.roots.card = k - 1 := by
      have h1 : k - 1 ≤ f.derivative.roots.card :=
        (show k - 1 ≤ ∑ u ∈ Finset.range (k + 1), f.derivative.roots.count (u : ℚ) by omega).trans
          (sum_range_count_le_roots_card f.derivative (k + 1))
      have h2 : f.derivative.roots.card ≤ k - 1 :=
        (Polynomial.card_roots' f.derivative).trans (by rw [Polynomial.natDegree_derivative, hdf])
      omega
    have hf_roots_range :
        f.derivative.roots.card = ∑ u ∈ Finset.range (k + 1), f.derivative.roots.count (u : ℚ) := by
      omega
    have hf_roots_deg : f.derivative.roots.card = f.derivative.natDegree := by
      rw [hroots_card_eq, Polynomial.natDegree_derivative, hdf]
    have hg_roots_range :
        g.derivative.roots.card = ∑ u ∈ Finset.range (k + 1), g.derivative.roots.count (u : ℚ) := by
      rwa [← hderiv_eq]
    have hg_roots_deg : g.derivative.roots.card = g.derivative.natDegree := by
      rwa [← hderiv_eq]
    have hA_no_cons : ∀ i, i ∈ A → i + 1 ∈ A → False := fun i hi hi1 ↦
      not_mem_and_succ_of_rolle hmeq (by omega) hf_roots_range hf_roots_deg hi hi1
    have hB_no_cons : ∀ i, i ∈ B → i + 1 ∈ B → False := fun i hi hi1 ↦
      not_mem_and_succ_of_rolle (hm_eq.symm.trans hmeq) (by omega) hg_roots_range hg_roots_deg
        hi hi1
    have hAB_mem : ∀ u ∈ Finset.range (k + 1), u ∈ A ∨ u ∈ B := by
      intro u hu
      rw [← hunion_eq, Finset.mem_union, Multiset.mem_toFinset, Multiset.mem_toFinset] at hu
      exact hu
    have heval_eq : ∀ {P Q : Multiset ℕ},
        0 ∈ P → 2 ∈ P → 3 ∈ Q → (∀ b ∈ Q, b % 2 = 1) →
        let fp : Polynomial ℚ := ((P.map Nat.cast).map (fun t ↦ Polynomial.X - Polynomial.C t)).prod
        let gp : Polynomial ℚ := ((Q.map Nat.cast).map (fun t ↦ Polynomial.X - Polynomial.C t)).prod
        fp - gp = Polynomial.C ((fp - gp).coeff 0) → False := by
      intro P Q h0P h2P h3Q hQ_odd fp gp hconst
      have hf0 : fp.eval (0 : ℚ) = 0 := by
        dsimp only [fp]
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (0 : ℚ),
          Multiset.mem_map.mpr ⟨(0 : ℚ), Multiset.mem_map.mpr ⟨0, h0P, rfl⟩, rfl⟩, by simp⟩
      have hf2 : fp.eval (2 : ℚ) = 0 := by
        dsimp only [fp]
        rw [Polynomial.eval_multiset_prod, Multiset.prod_eq_zero_iff]
        exact Multiset.mem_map.mpr ⟨Polynomial.X - Polynomial.C (2 : ℚ),
          Multiset.mem_map.mpr ⟨(2 : ℚ), Multiset.mem_map.mpr ⟨2, h2P, rfl⟩, rfl⟩, by simp⟩
      have hdiff0 : (fp - gp).eval (0 : ℚ) = (fp - gp).coeff 0 := by
        conv_lhs => rw [hconst]
        rw [Polynomial.eval_C]
      have hdiff2 : (fp - gp).eval (2 : ℚ) = (fp - gp).coeff 0 := by
        conv_lhs => rw [hconst]
        rw [Polynomial.eval_C]
      simp only [Polynomial.eval_sub, hf0, hf2, zero_sub] at hdiff0 hdiff2
      have hgp02 : gp.eval (0 : ℚ) = gp.eval (2 : ℚ) := by linarith
      have hgp_prod : ∀ x : ℚ,
          gp.eval x = (Q.map (fun b : ℕ ↦ x - (b : ℚ))).prod := fun x ↦ by
        dsimp only [gp]
        rw [Polynomial.eval_multiset_prod, Multiset.map_map, Multiset.map_map]
        congr 1
        exact Multiset.map_congr rfl fun b _ ↦ by
          simp only [Function.comp_apply, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      rw [hgp_prod 0, hgp_prod 2] at hgp02
      have hlt := abs_eval_two_lt_abs_eval_zero_of_odds h3Q hQ_odd
      rw [hgp02] at hlt
      exact lt_irrefl _ hlt
    rcases hAB_mem 0 (Finset.mem_range.mpr (by omega)) with h0A | h0B
    · have halt := parity_mem_of_alternating hAB_mem hdisj hA_no_cons hB_no_cons h0A
      have h0A' : 0 ∈ A := (halt 0 (by omega)).1 rfl
      have h2A' : 2 ∈ A := (halt 2 (by omega)).1 rfl
      have h3B' : 3 ∈ B := (halt 3 (by omega)).2 rfl
      have hB_odd : ∀ b ∈ B, b % 2 = 1 := fun b hb ↦ by
        have hlt := hB_bound b hb
        rcases Nat.mod_two_eq_zero_or_one b with hb0 | hb1
        · exact absurd hb (Multiset.disjoint_left.mp hdisj ((halt b (by omega)).1 hb0))
        · exact hb1
      exact heval_eq h0A' h2A' h3B' hB_odd hfg_const
    · have halt := parity_mem_of_alternating (fun u hu ↦ (hAB_mem u hu).symm)
        hdisj.symm hB_no_cons hA_no_cons h0B
      have h0B' : 0 ∈ B := (halt 0 (by omega)).1 rfl
      have h2B' : 2 ∈ B := (halt 2 (by omega)).1 rfl
      have h3A' : 3 ∈ A := (halt 3 (by omega)).2 rfl
      have hA_odd : ∀ a ∈ A, a % 2 = 1 := fun a ha ↦ by
        have hlt := hA_bound a ha
        rcases Nat.mod_two_eq_zero_or_one a with ha0 | ha1
        · exact absurd ha (Multiset.disjoint_right.mp hdisj ((halt a (by omega)).1 ha0))
        · exact ha1
      have hgf_const : g - f = Polynomial.C ((g - f).coeff 0) := by
        rw [show g - f = -(f - g) by ring, hfg_const, ← map_neg]; simp
      exact heval_eq h0B' h2B' h3A' hA_odd hgf_const

private lemma multiset_eq_of_toZeroConst_sum_X_add_C_pow_eq {k : ℕ} (hk : 3 ≤ k)
    {M₁ M₂ : Multiset ℕ} (_hc₁ : M₁.card ≤ k) (_hc₂ : M₂.card ≤ k)
    (hM₁ : ∀ u ∈ M₁, u < k + 1) (hM₂ : ∀ u ∈ M₂, u < k + 1)
    (hpoly : toZeroConst (M₁.map (fun u : ℕ ↦ (Polynomial.X + Polynomial.C (u : ℤ)) ^ k)).sum =
      toZeroConst (M₂.map (fun u : ℕ ↦ (Polynomial.X + Polynomial.C (u : ℤ)) ^ k)).sum) :
    M₁ = M₂ := by
  have hcard : M₁.card = M₂.card := by
    have hck := coeff_eq_of_toZeroConst_eq hpoly (by omega : 1 ≤ k)
    rw [coeff_multiset_sum_X_add_C_pow_quot, coeff_multiset_sum_X_add_C_pow_quot] at hck
    simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero,
      Multiset.map_const', Multiset.sum_replicate, nsmul_one] at hck
    exact Nat.cast_injective hck
  have hpowZ : ∀ j, 1 ≤ j → j ≤ k - 1 →
      (M₁.map (fun u : ℕ ↦ (u : ℤ) ^ j)).sum = (M₂.map (fun u : ℕ ↦ (u : ℤ) ^ j)).sum := by
    intro j hj1 hjk
    have hc := coeff_eq_of_toZeroConst_eq hpoly (by omega : 1 ≤ k - j)
    rw [coeff_multiset_sum_X_add_C_pow_quot, coeff_multiset_sum_X_add_C_pow_quot] at hc
    rw [show k - (k - j) = j by omega] at hc
    have hpos : (k.choose (k - j) : ℤ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    exact mul_left_cancel₀ hpos hc
  set C : Multiset ℕ := M₁ ∩ M₂
  set A : Multiset ℕ := M₁ - C
  set B : Multiset ℕ := M₂ - C
  have hM₁_decomp : A + C = M₁ := Multiset.sub_add_cancel Multiset.inter_le_left
  have hM₂_decomp : B + C = M₂ := Multiset.sub_add_cancel Multiset.inter_le_right
  have hdisj : Disjoint A B := by
    rw [Multiset.disjoint_iff_ne]
    intro a ha b hb hab
    subst hab
    have hcntA := Multiset.count_pos.mpr ha
    have hcntB := Multiset.count_pos.mpr hb
    simp only [A, B, C, Multiset.count_sub, Multiset.count_inter] at hcntA hcntB
    omega
  by_cases hA0 : A = 0
  · have hB0 : B = 0 := by
      have hcardAB : A.card = B.card := by
        have h1 : A.card + C.card = B.card + C.card := by
          rw [← Multiset.card_add, ← Multiset.card_add, hM₁_decomp, hM₂_decomp, hcard]
        omega
      simpa [hA0] using hcardAB.symm
    rw [← hM₁_decomp, ← hM₂_decomp, hA0, hB0]
  · exfalso
    have hm_eq : A.card = B.card := by
      have h1 : A.card + C.card = B.card + C.card := by
        rw [← Multiset.card_add, ← Multiset.card_add, hM₁_decomp, hM₂_decomp, hcard]
      omega
    have hm_le : A.card ≤ k := by
      have h1 : A.card + C.card = M₁.card := by rw [← Multiset.card_add, hM₁_decomp]
      omega
    have hA_bound : ∀ u ∈ A, u < k + 1 := fun u hu ↦
      hM₁ u (hM₁_decomp ▸ Multiset.mem_add.mpr (Or.inl hu))
    have hB_bound : ∀ u ∈ B, u < k + 1 := fun u hu ↦
      hM₂ u (hM₂_decomp ▸ Multiset.mem_add.mpr (Or.inl hu))
    have hpowAB : ∀ j, 1 ≤ j → j ≤ k - 1 →
        (A.map (fun u : ℕ ↦ (u : ℤ) ^ j)).sum = (B.map (fun u : ℕ ↦ (u : ℤ) ^ j)).sum := by
      intro j hj1 hjk
      have hz := hpowZ j hj1 hjk
      rw [← hM₁_decomp, ← hM₂_decomp, Multiset.map_add, Multiset.map_add,
        Multiset.sum_add, Multiset.sum_add] at hz
      exact add_right_cancel hz
    exact absurd_disjoint_diff_constant hk hA0 hm_eq hm_le hdisj hA_bound hB_bound hpowAB

private lemma coeff_list_sum_scaled_X_add_C_pow_quot (L : List ℕ) (n : ℤ) (k i : ℕ) :
    (((L.map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum).coeff i) =
      n ^ (k - i + 1) *
        (((L.map (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum).coeff i) := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.map_cons, List.sum_cons, Polynomial.coeff_add, ih, List.map_cons, List.sum_cons,
      Polynomial.coeff_add, mul_add]
    congr 1
    simp only [zsmul_eq_mul, Polynomial.coeff_intCast_mul, Int.cast_id,
      Polynomial.coeff_X_add_C_pow]
    rw [mul_pow, show n ^ (k - i + 1) = n ^ (k - i) * n from pow_succ n (k - i)]
    ring

/-- **Scaled Rank-Two Word Injectivity Mod Constants (`3 ≤ k`)**: for every `3 ≤ k`, nonzero
step `n : ℤ`, and words `u₁, u₂ ∈ boundedWords 2 (k + 1)`, equality of `(u.count 1 : ℤ) * n` and
equality modulo constants of `∑ s ∈ rShiftList u, n • (X + C (s * n)) ^ k` forces `u₁ = u₂`. -/
theorem eq_of_count_and_scaled_sum_X_add_C_pow_mod_const {k : ℕ} (hk : 3 ≤ k) {n : ℤ}
    (hn : n ≠ 0) {u₁ u₂ : List (Fin 2)} (hu₁ : u₁ ∈ boundedWords 2 (k + 1))
    (hu₂ : u₂ ∈ boundedWords 2 (k + 1))
    (hcnt : (u₁.count 1 : ℤ) * n = (u₂.count 1 : ℤ) * n)
    (hsum : toZeroConst ((rShiftList u₁).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum =
      toZeroConst ((rShiftList u₂).map (fun s : ℕ ↦
        n • (Polynomial.X + Polynomial.C ((s : ℤ) * n)) ^ k)).sum) :
    u₁ = u₂ := by
  have hc1 : u₁.count 1 = u₂.count 1 := Int.natCast_inj.mp (mul_right_cancel₀ hn hcnt)
  have hL_unscaled : toZeroConst ((rShiftList u₁).map
      (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum =
      toZeroConst ((rShiftList u₂).map
      (fun s : ℕ ↦ (Polynomial.X + Polynomial.C (s : ℤ)) ^ k)).sum := by
    apply Subtype.ext
    ext i
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · have h0 : ∀ p : Polynomial ℤ, (toZeroConst p).1.coeff 0 = 0 := fun p ↦ by
        rw [toZeroConst_coe, Polynomial.coeff_sub, Polynomial.coeff_C_zero, sub_eq_zero]
        rw [Polynomial.eval_eq_sum_range, Finset.sum_eq_single 0]
        · simp
        · intro b _ hb0
          simp [zero_pow hb0]
        · intro hnot
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt
            (by rw [Finset.mem_range, not_lt] at hnot; omega : p.natDegree < 0)]
      rw [h0 _, h0 _]
    · rw [toZeroConst_coe, toZeroConst_coe, Polynomial.coeff_sub, Polynomial.coeff_sub,
        Polynomial.coeff_C, Polynomial.coeff_C]
      simp only [show i ≠ 0 by omega, ↓reduceIte, sub_zero]
      have hci := coeff_eq_of_toZeroConst_eq hsum hi
      rw [coeff_list_sum_scaled_X_add_C_pow_quot, coeff_list_sum_scaled_X_add_C_pow_quot] at hci
      exact mul_left_cancel₀ (pow_ne_zero _ hn) hci
  have hM : Multiset.ofList (rShiftList u₁) = Multiset.ofList (rShiftList u₂) := by
    refine multiset_eq_of_toZeroConst_sum_X_add_C_pow_eq hk ?_ ?_ ?_ ?_ ?_
    · rw [Multiset.coe_card, length_rShiftList]
      have := (mem_boundedWords.mp hu₁) 0
      omega
    · rw [Multiset.coe_card, length_rShiftList]
      have := (mem_boundedWords.mp hu₂) 0
      omega
    · intro u hu
      have hle := le_count_one_of_mem_rShiftList (Multiset.mem_coe.mp hu)
      have := (mem_boundedWords.mp hu₁) 1
      omega
    · intro u hu
      have hle := le_count_one_of_mem_rShiftList (Multiset.mem_coe.mp hu)
      have := (mem_boundedWords.mp hu₂) 1
      omega
    · simpa [Multiset.map_coe, Multiset.sum_coe] using hL_unscaled
  rw [Multiset.coe_eq_coe] at hM
  have hr : rShiftList u₁ = rShiftList u₂ :=
    hM.eq_of_pairwise' (pairwise_le_rShiftList u₁) (pairwise_le_rShiftList u₂)
  exact eq_of_count_one_eq_of_rShiftList_eq hc1 hr

end RolleScaledInjectivity

/-! ### 4. Step monotonicity of `RestrictedNilprogressionVdW` -/

section Monotonicity

/-- `RestrictedNilprogressionVdW` is monotone upward in the nilpotency step `s`. -/
theorem RestrictedNilprogressionVdW.mono_step {s₁ s₂ k d : ℕ} (hs : s₁ ≤ s₂)
    (h : RestrictedNilprogressionVdW s₁ k d) : RestrictedNilprogressionVdW s₂ k d := by
  rw [restrictedNilprogressionVdW_iff] at h ⊢
  rcases h with ⟨G, _, hNil, hClass, hGen, V, hAvoid, hPart⟩
  refine ⟨G, ‹_›, hNil, hClass.trans hs, hGen, V, fun A hAV hN ↦ ?_, fun P hP ↦ ?_⟩
  · rw [isNondegNilprogression_iff, isNilprogression_iff] at hN
    exact hAvoid A hAV
      (isNondegNilprogression_iff.mpr ⟨isNilprogression_iff.mpr ⟨hN.1.1, hClass, hN.1.2.2⟩, hN.2⟩)
  · rcases hPart P hP with ⟨C, hC, A, hAC, hN⟩
    rw [isNondegNilprogression_iff, isNilprogression_iff] at hN
    exact ⟨C, hC, A, hAC,
      isNondegNilprogression_iff.mpr
        ⟨isNilprogression_iff.mpr ⟨hN.1.1, hN.1.2.1.trans hs, hN.1.2.2⟩, hN.2⟩⟩

end Monotonicity

end Papers.arxiv_2408_13974

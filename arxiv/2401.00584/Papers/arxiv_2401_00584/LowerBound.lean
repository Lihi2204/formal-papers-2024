/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Hassi, H. S. V. de Snoo, "Representing
   maps for semibounded forms and their Lebesgue‐type decompositions", arXiv:2401.00584,
   https://arxiv.org/abs/2401.00584, DOI: https://doi.org/10.1112/jlms.70368. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_00584.Defs

/-!
# Semiboundedness, Shifts, and Lower Bounds of Sesquilinear Forms

Hilbert-space form operations: shifted forms `shiftSub` (`t - c`) and `shiftAdd` (`t + c`),
`HasLowerBound`, `IsSemibounded`, `IsNonnegative`, `IsBounded`, form Cauchy–Schwarz, the kernel
`ker` of a nonnegative form, the greatest lower bound `lowerBound` (`m(t)`), and shift invariance
of `FormLe`.

Following Mathlib's `InnerProductSpace ℂ H` convention (conjugate-linear in the first entry,
linear in the second), the paper's inner product `(φ, ψ)` corresponds to `⟪ψ, φ⟫_ℂ`.

## Main declarations

* `Papers.arxiv_2401_00584.SesquilinearForm.shiftSub`, `shiftAdd`: scalar-shifted forms.
* `Papers.arxiv_2401_00584.SesquilinearForm.HasLowerBound`, `IsSemibounded`, `IsNonnegative`,
  `IsBounded`: boundedness and semiboundedness predicates.
* `Papers.arxiv_2401_00584.SesquilinearForm.IsNonnegative.norm_form_sq_le`, `ker`:
  Cauchy–Schwarz inequality and form kernel.
* `Papers.arxiv_2401_00584.SesquilinearForm.lowerBound`: greatest lower bound `m(t)`.
* `Papers.arxiv_2401_00584.formLe_shiftSub_iff`, `formLe_shiftAdd_iff`: shift invariance of
  form order.

## Source correspondence

Corresponds to Section 2 of `arXiv:2401.00584` (`main.tex:402-450`).

## Formalization Notes

None in these foundational definitions.
-/

public section

noncomputable section

open Complex
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section HilbertDef

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

namespace SesquilinearForm

/-- The shifted form `t - c` with `(t - c)[φ, ψ] = t[φ, ψ] - c (φ, ψ)`. -/
@[expose]
def shiftSub (t : SesquilinearForm H) (c : ℝ) : SesquilinearForm H where
  domain := t.domain
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ t.form φ ψ - (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ
          map_add' := fun ψ₁ ψ₂ ↦ by
            simp only [Submodule.coe_add, map_add, inner_add_left]
            ring
          map_smul' := fun a ψ ↦ by
            simp only [SetLike.val_smul, map_smulₛₗ, inner_smul_left, smul_eq_mul]
            ring }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp only [Submodule.coe_add, LinearMap.coe_mk, AddHom.coe_mk, map_add,
          LinearMap.add_apply, inner_add_right]
        ring
      map_smul' := fun a φ ↦ by
        ext ψ
        simp only [SetLike.val_smul, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
          LinearMap.smul_apply, inner_smul_right, smul_eq_mul, RingHom.id_apply]
        ring }

@[simp]
theorem shiftSub_domain (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftSub c).domain = t.domain := rfl

theorem shiftSub_form (t : SesquilinearForm H) (c : ℝ) (φ ψ : (t.shiftSub c).domain) :
    (t.shiftSub c).form φ ψ = t.form φ ψ - (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ := rfl

@[simp]
theorem shiftSub_diag (t : SesquilinearForm H) (c : ℝ) (φ : (t.shiftSub c).domain) :
    (t.shiftSub c).diag φ = t.diag φ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) := by
  change t.form φ φ - (c : ℂ) * ⟪(φ : H), (φ : H)⟫_ℂ = t.form φ φ - _
  rw [inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- The shifted form `t + c` with `(t + c)[φ, ψ] = t[φ, ψ] + c (φ, ψ)`. -/
@[expose]
def shiftAdd (t : SesquilinearForm H) (c : ℝ) : SesquilinearForm H :=
  t.shiftSub (-c)

theorem shiftAdd_def (t : SesquilinearForm H) (c : ℝ) :
    t.shiftAdd c = t.shiftSub (-c) := rfl

@[simp]
theorem shiftAdd_domain (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftAdd c).domain = t.domain := rfl

theorem shiftAdd_form (t : SesquilinearForm H) (c : ℝ) (φ ψ : (t.shiftAdd c).domain) :
    (t.shiftAdd c).form φ ψ = t.form φ ψ + (c : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ := by
  change t.form φ ψ - ((-c : ℝ) : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ = _
  push_cast
  ring

@[simp]
theorem shiftAdd_diag (t : SesquilinearForm H) (c : ℝ) (φ : (t.shiftAdd c).domain) :
    (t.shiftAdd c).diag φ = t.diag φ + ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) := by
  have h := shiftSub_diag t (-c) φ
  simp only [neg_mul, Complex.ofReal_neg, sub_neg_eq_add] at h
  exact h

@[simp]
theorem shiftSub_zero (t : SesquilinearForm H) : t.shiftSub 0 = t := by
  rcases t with ⟨D, f⟩
  refine SesquilinearForm.ext rfl (heq_of_eq ?_)
  ext φ ψ
  change f φ ψ - ((0 : ℝ) : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ = f φ ψ
  simp

@[simp]
theorem shiftAdd_zero (t : SesquilinearForm H) : t.shiftAdd 0 = t := by
  simp [shiftAdd_def]

@[simp]
theorem shiftSub_shiftSub (t : SesquilinearForm H) (a b : ℝ) :
    (t.shiftSub a).shiftSub b = t.shiftSub (a + b) := by
  rcases t with ⟨D, f⟩
  refine SesquilinearForm.ext rfl (heq_of_eq ?_)
  ext φ ψ
  change (f φ ψ - (a : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ) - (b : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ =
    f φ ψ - ((a + b : ℝ) : ℂ) * ⟪(ψ : H), (φ : H)⟫_ℂ
  push_cast
  ring

@[simp]
theorem shiftAdd_shiftSub (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftAdd c).shiftSub c = t := by
  rw [shiftAdd_def, shiftSub_shiftSub, neg_add_cancel, shiftSub_zero]

@[simp]
theorem shiftSub_shiftAdd (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftSub c).shiftAdd c = t := by
  rw [shiftAdd_def, shiftSub_shiftSub, add_neg_cancel, shiftSub_zero]

theorem isSymmetric_shiftSub_iff (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftSub c).IsSymmetric ↔ t.IsSymmetric := by
  rw [isSymmetric_iff_forall_im_eq_zero, isSymmetric_iff_forall_im_eq_zero]
  refine forall_congr' fun φ ↦ ?_
  simp only [shiftSub_diag, Complex.sub_im, Complex.ofReal_im, sub_zero]

theorem isSymmetric_shiftAdd_iff (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftAdd c).IsSymmetric ↔ t.IsSymmetric :=
  isSymmetric_shiftSub_iff t (-c)

/-- A sesquilinear form `t` is bounded from below by `c : ℝ` if `t[φ] ∈ ℝ` and
`c * ‖φ‖^2 ≤ (t[φ]).re` for every `φ ∈ t.domain`. -/
def HasLowerBound (t : SesquilinearForm H) (c : ℝ) : Prop :=
  ∀ φ : t.domain, (t.diag φ).im = 0 ∧ c * ‖(φ : H)‖ ^ 2 ≤ (t.diag φ).re

theorem hasLowerBound_def (t : SesquilinearForm H) (c : ℝ) :
    t.HasLowerBound c ↔
      ∀ φ : t.domain, (t.diag φ).im = 0 ∧ c * ‖(φ : H)‖ ^ 2 ≤ (t.diag φ).re := Iff.rfl

theorem HasLowerBound.isSymmetric {t : SesquilinearForm H} {c : ℝ} (h : t.HasLowerBound c) :
    t.IsSymmetric :=
  (isSymmetric_iff_forall_im_eq_zero t).mpr fun φ ↦ (h φ).1

theorem HasLowerBound.mono {t : SesquilinearForm H} {c₁ c₂ : ℝ}
    (h : t.HasLowerBound c₂) (hc : c₁ ≤ c₂) : t.HasLowerBound c₁ := fun φ ↦
  ⟨(h φ).1, (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans (h φ).2⟩

theorem HasLowerBound.of_formLe {t₁ t₂ : SesquilinearForm H} {c : ℝ}
    (hle : FormLe t₁ t₂) (hc : t₁.HasLowerBound c) : t₂.HasLowerBound c := by
  obtain ⟨hdom, hdiag⟩ := (formLe_def t₁ t₂).mp hle
  intro φ
  obtain ⟨_, him2, hre⟩ := hdiag φ
  exact ⟨him2, (hc ⟨φ.1, hdom φ.2⟩).2.trans hre⟩

theorem HasLowerBound.restrict {t : SesquilinearForm H} {c : ℝ} (hc : t.HasLowerBound c)
    (D : Submodule ℂ H) : (t.restrict D).HasLowerBound c := fun φ ↦
  hc ⟨φ.1, φ.2.1⟩

theorem hasLowerBound_shiftSub_iff (t : SesquilinearForm H) (c a : ℝ) :
    (t.shiftSub c).HasLowerBound a ↔ t.HasLowerBound (c + a) := by
  refine forall_congr' fun φ ↦ ?_
  simp only [shiftSub_diag, Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
    Complex.ofReal_re, add_mul, le_sub_iff_add_le']

theorem hasLowerBound_shiftAdd_iff (t : SesquilinearForm H) (c a : ℝ) :
    (t.shiftAdd c).HasLowerBound a ↔ t.HasLowerBound (a - c) := by
  rw [shiftAdd_def, hasLowerBound_shiftSub_iff, neg_add_eq_sub]

theorem hasLowerBound_add {t₁ t₂ : SesquilinearForm H} {c₁ c₂ : ℝ}
    (h₁ : t₁.HasLowerBound c₁) (h₂ : t₂.HasLowerBound c₂) :
    (t₁ + t₂).HasLowerBound (c₁ + c₂) := fun φ ↦ by
  obtain ⟨hi1, hr1⟩ := h₁ ⟨φ.1, φ.2.1⟩
  obtain ⟨hi2, hr2⟩ := h₂ ⟨φ.1, φ.2.2⟩
  refine ⟨by simp [hi1, hi2], ?_⟩
  simp only [add_diag, Complex.add_re]
  linarith

/-- A sesquilinear form `t` is semibounded (from below) if it admits some real lower bound. -/
def IsSemibounded (t : SesquilinearForm H) : Prop :=
  ∃ c : ℝ, t.HasLowerBound c

theorem isSemibounded_def (t : SesquilinearForm H) :
    t.IsSemibounded ↔ ∃ c : ℝ, t.HasLowerBound c := Iff.rfl

theorem IsSemibounded.isSymmetric {t : SesquilinearForm H} (h : t.IsSemibounded) :
    t.IsSymmetric :=
  let ⟨_, hc⟩ := h; hc.isSymmetric

theorem IsSemibounded.add {t₁ t₂ : SesquilinearForm H}
    (h₁ : t₁.IsSemibounded) (h₂ : t₂.IsSemibounded) : (t₁ + t₂).IsSemibounded :=
  let ⟨c₁, hc₁⟩ := h₁
  let ⟨c₂, hc₂⟩ := h₂
  ⟨c₁ + c₂, hasLowerBound_add hc₁ hc₂⟩

theorem IsSemibounded.restrict {t : SesquilinearForm H} (h : t.IsSemibounded)
    (D : Submodule ℂ H) : (t.restrict D).IsSemibounded :=
  let ⟨c, hc⟩ := h; ⟨c, hc.restrict D⟩

theorem isSemibounded_shiftSub_iff (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftSub c).IsSemibounded ↔ t.IsSemibounded := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨c + a, (hasLowerBound_shiftSub_iff t c a).mp ha⟩
  · rintro ⟨a, ha⟩
    exact ⟨a - c, (hasLowerBound_shiftSub_iff t c (a - c)).mpr (by simpa using ha)⟩

theorem isSemibounded_shiftAdd_iff (t : SesquilinearForm H) (c : ℝ) :
    (t.shiftAdd c).IsSemibounded ↔ t.IsSemibounded :=
  isSemibounded_shiftSub_iff t (-c)

/-- A sesquilinear form `t` is nonnegative (`\label{lb}` with `c = 0`) if `t.HasLowerBound 0`. -/
def IsNonnegative (t : SesquilinearForm H) : Prop :=
  t.HasLowerBound 0

theorem isNonnegative_def (t : SesquilinearForm H) :
    t.IsNonnegative ↔ t.HasLowerBound 0 := Iff.rfl

theorem isNonnegative_iff (t : SesquilinearForm H) :
    t.IsNonnegative ↔ ∀ φ : t.domain, (t.diag φ).im = 0 ∧ 0 ≤ (t.diag φ).re := by
  simp [isNonnegative_def, hasLowerBound_def]

theorem IsNonnegative.isSemibounded {t : SesquilinearForm H} (h : t.IsNonnegative) :
    t.IsSemibounded := ⟨0, h⟩

theorem IsNonnegative.isSymmetric {t : SesquilinearForm H} (h : t.IsNonnegative) :
    t.IsSymmetric := HasLowerBound.isSymmetric h

theorem IsNonnegative.shiftSub {t : SesquilinearForm H} {c : ℝ} (h : t.HasLowerBound c) :
    (t.shiftSub c).IsNonnegative := by
  rw [isNonnegative_def, hasLowerBound_shiftSub_iff, add_zero]
  exact h

theorem IsNonnegative.add {t₁ t₂ : SesquilinearForm H}
    (h₁ : t₁.IsNonnegative) (h₂ : t₂.IsNonnegative) : (t₁ + t₂).IsNonnegative := by
  rw [isNonnegative_def]
  simpa using hasLowerBound_add h₁ h₂

theorem IsNonnegative.restrict {t : SesquilinearForm H} (h : t.IsNonnegative)
    (D : Submodule ℂ H) : (t.restrict D).IsNonnegative :=
  HasLowerBound.restrict h D

/-- A sesquilinear form `t` is bounded if there exists `a ≥ 0` with
`‖t.diag φ‖ ≤ a * ‖(φ : H)‖ ^ 2` for all `φ ∈ t.domain`. -/
def IsBounded (t : SesquilinearForm H) : Prop :=
  ∃ a : ℝ, 0 ≤ a ∧ ∀ φ : t.domain, ‖t.diag φ‖ ≤ a * ‖(φ : H)‖ ^ 2

theorem isBounded_def (t : SesquilinearForm H) :
    t.IsBounded ↔ ∃ a : ℝ, 0 ≤ a ∧ ∀ φ : t.domain, ‖t.diag φ‖ ≤ a * ‖(φ : H)‖ ^ 2 := Iff.rfl

theorem IsBounded.hasLowerBound_neg {t : SesquilinearForm H} (hsym : t.IsSymmetric)
    (hb : t.IsBounded) : ∃ a : ℝ, 0 ≤ a ∧ t.HasLowerBound (-a) := by
  obtain ⟨a, ha, hbd⟩ := hb
  refine ⟨a, ha, fun φ ↦ ⟨(isSymmetric_iff_forall_im_eq_zero t).mp hsym φ, ?_⟩⟩
  have hre : -(t.diag φ).re ≤ ‖t.diag φ‖ :=
    (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  linarith [hbd φ]

/-- For a nonnegative sesquilinear form `t`, Cauchy–Schwarz holds on `t.domain`:
`‖t[φ, ψ]‖ ^ 2 ≤ (t[φ]).re * (t[ψ]).re`. -/
theorem IsNonnegative.norm_form_sq_le {t : SesquilinearForm H} (ht : t.IsNonnegative)
    (φ ψ : t.domain) :
    ‖t.form φ ψ‖ ^ 2 ≤ (t.diag φ).re * (t.diag ψ).re := by
  have hsym := ht.isSymmetric
  have hre_nonneg (x : t.domain) : 0 ≤ (t.diag x).re := ((isNonnegative_iff t).mp ht x).2
  set d : ℝ := ‖t.form φ ψ‖
  set a : ℝ := (t.diag φ).re
  set b : ℝ := (t.diag ψ).re
  by_cases hq : t.form φ ψ = 0
  · rw [show d = 0 from norm_eq_zero.mpr hq, zero_pow two_ne_zero]
    exact mul_nonneg (hre_nonneg φ) (hre_nonneg ψ)
  · have hd_pos : 0 < d := norm_pos_iff.mpr hq
    set u : ℂ := t.form φ ψ / (d : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le, div_self hd_pos.ne']
    have hu_mul : u * t.form ψ φ = (d : ℂ) := by
      have hmul : t.form φ ψ * t.form ψ φ = ((d ^ 2 : ℝ) : ℂ) := by
        rw [(SesquilinearForm.isSymmetric_def t).mp hsym ψ φ, Complex.star_def, Complex.mul_conj',
          Complex.ofReal_pow]
      calc u * t.form ψ φ = (t.form φ ψ * t.form ψ φ) / (d : ℂ) := by dsimp [u]; ring
        _ = ((d : ℂ) ^ 2) / (d : ℂ) := by rw [hmul, Complex.ofReal_pow]
        _ = (d : ℂ) := by field_simp [Complex.ofReal_ne_zero.mpr hd_pos.ne']
    have hu_conj_mul : star u * t.form φ ψ = (d : ℂ) := by
      have h := congrArg star hu_mul
      rw [star_mul, ← (SesquilinearForm.isSymmetric_def t).mp hsym φ ψ,
        show star (d : ℂ) = (d : ℂ) by simp, mul_comm] at h
      exact h
    have hdiag_quad (r : ℝ) : 0 ≤ r ^ 2 * b - 2 * r * d + a := by
      have h0 := hre_nonneg (φ - ((r : ℂ) * u) • ψ)
      have h1 : t.diag (φ - ((r : ℂ) * u) • ψ) =
          t.diag φ - ((r : ℂ) * u) * t.form ψ φ - star ((r : ℂ) * u) * t.form φ ψ +
            ((‖(r : ℂ) * u‖ ^ 2 : ℝ) : ℂ) * t.diag ψ := by
        rw [diag_sub, t.form.map_smul ((r : ℂ) * u) ψ, LinearMap.smul_apply, map_smulₛₗ,
          smul_eq_mul, smul_eq_mul, ← Complex.star_def, diag_smul]
        ring
      have h2 : ((r : ℂ) * u) * t.form ψ φ = ((r * d : ℝ) : ℂ) := by
        rw [mul_assoc, hu_mul, Complex.ofReal_mul]
      have h3 : star ((r : ℂ) * u) * t.form φ ψ = ((r * d : ℝ) : ℂ) := by
        rw [star_mul, show star (r : ℂ) = (r : ℂ) by simp, mul_comm (star u) (r : ℂ), mul_assoc,
          hu_conj_mul, Complex.ofReal_mul]
      have h4 : ‖(r : ℂ) * u‖ ^ 2 = r ^ 2 := by
        rw [norm_mul, hu_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, sq_abs]
      rw [h1, h2, h3, h4] at h0
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.mul_re,
        Complex.ofReal_im, zero_mul, sub_zero] at h0
      linarith
    rcases eq_or_lt_of_le (hre_nonneg ψ) with hb0 | hb_pos
    · exfalso
      have hcontra := hdiag_quad ((a + 1) / (2 * d))
      rw [show b = 0 from hb0.symm, mul_zero, zero_sub] at hcontra
      have hsimp : -2 * ((a + 1) / (2 * d)) * d + a = -1 := by
        field_simp [hd_pos.ne']; ring
      linarith
    · have hquad := hdiag_quad (d / b)
      have hcalc : (d / b) ^ 2 * b - 2 * (d / b) * d + a = a - d ^ 2 / b := by
        field_simp [hb_pos.ne']; ring
      rw [hcalc] at hquad
      exact (div_le_iff₀ hb_pos).mp (by linarith)

/-- For a nonnegative form `t`, `t[φ, ψ] = 0` whenever `(t[φ]).re = 0` or `(t[ψ]).re = 0`. -/
theorem IsNonnegative.form_eq_zero_of_diag_re_eq_zero_left {t : SesquilinearForm H}
    (ht : t.IsNonnegative) {φ : t.domain} (hφ : (t.diag φ).re = 0) (ψ : t.domain) :
    t.form φ ψ = 0 := by
  have h := ht.norm_form_sq_le φ ψ
  rw [hφ, zero_mul] at h
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))

theorem IsNonnegative.form_eq_zero_of_diag_re_eq_zero_right {t : SesquilinearForm H}
    (ht : t.IsNonnegative) (φ : t.domain) {ψ : t.domain} (hψ : (t.diag ψ).re = 0) :
    t.form φ ψ = 0 := by
  rw [(SesquilinearForm.isSymmetric_def t).mp ht.isSymmetric φ ψ,
    ht.form_eq_zero_of_diag_re_eq_zero_left hψ φ, star_zero]

/-- The kernel `ker t = { φ ∈ t.domain | t[φ] = 0 }` of a nonnegative sesquilinear form `t` as a
submodule of `t.domain`. -/
def ker {t : SesquilinearForm H} (ht : t.IsNonnegative) : Submodule ℂ t.domain where
  carrier := { φ : t.domain | t.diag φ = 0 }
  zero_mem' := t.diag_zero
  add_mem' {φ ψ} hφ hψ := by
    change t.diag (φ + ψ) = 0
    have hre1 : (t.diag φ).re = 0 := by rw [hφ, Complex.zero_re]
    have hre2 : (t.diag ψ).re = 0 := by rw [hψ, Complex.zero_re]
    rw [t.diag_add, hφ, hψ, ht.form_eq_zero_of_diag_re_eq_zero_left hre1 ψ,
      ht.form_eq_zero_of_diag_re_eq_zero_left hre2 φ]
    simp
  smul_mem' c {φ} hφ := by
    change t.diag (c • φ) = 0
    rw [t.diag_smul, hφ, mul_zero]

@[simp]
theorem mem_ker_iff {t : SesquilinearForm H} (ht : t.IsNonnegative) (φ : t.domain) :
    φ ∈ t.ker ht ↔ t.diag φ = 0 := Iff.rfl

theorem mem_ker_iff_re_eq_zero {t : SesquilinearForm H} (ht : t.IsNonnegative) (φ : t.domain) :
    φ ∈ t.ker ht ↔ (t.diag φ).re = 0 := by
  rw [mem_ker_iff]
  refine ⟨fun h ↦ by rw [h, Complex.zero_re], fun h ↦ Complex.ext h ?_⟩
  exact ((isNonnegative_iff t).mp ht φ).1

/-- The greatest lower bound `m(t) = inf { t[φ] / ‖φ‖² | φ ∈ t.domain, φ ≠ 0 }` (`0` when
`t.domain = ⊥`). -/
def lowerBound (t : SesquilinearForm H) : ℝ :=
  sInf { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 }

theorem lowerBound_def (t : SesquilinearForm H) :
    t.lowerBound =
      sInf { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 } := by
  rw [lowerBound]

private theorem lowerBound_set_nonempty {t : SesquilinearForm H} (hne : t.domain ≠ ⊥) :
    { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 }.Nonempty := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff t.domain).mp hne
  exact ⟨_, ⟨⟨x, hx⟩, hx0, rfl⟩⟩

private theorem lowerBound_set_bddBelow {t : SesquilinearForm H} {c : ℝ}
    (hc : t.HasLowerBound c) :
    BddBelow { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 } :=
  ⟨c, fun _ ⟨φ, hφ, hr⟩ ↦ by
    rw [hr, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hφ) 2)]
    exact (hc φ).2⟩

theorem le_lowerBound_of_hasLowerBound {t : SesquilinearForm H} {c : ℝ}
    (hc : t.HasLowerBound c) (hne : t.domain ≠ ⊥) : c ≤ t.lowerBound :=
  le_csInf (lowerBound_set_nonempty hne) fun _ ⟨φ, hφ, hr⟩ ↦ by
    rw [hr, le_div_iff₀ (pow_pos (norm_pos_iff.mpr hφ) 2)]
    exact (hc φ).2

theorem hasLowerBound_lowerBound {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) : t.HasLowerBound t.lowerBound := by
  obtain ⟨c, hc⟩ := hsem
  intro φ
  refine ⟨(hc φ).1, ?_⟩
  by_cases hφ : (φ : H) = 0
  · have hφ0 : φ = 0 := Subtype.ext hφ
    subst hφ0
    simp
  · exact (le_div_iff₀ (pow_pos (norm_pos_iff.mpr hφ) 2)).mp
      (csInf_le (lowerBound_set_bddBelow hc) ⟨φ, hφ, rfl⟩)

theorem hasLowerBound_iff_le_lowerBound {t : SesquilinearForm H}
    (hsem : t.IsSemibounded) (hne : t.domain ≠ ⊥) (c : ℝ) :
    t.HasLowerBound c ↔ c ≤ t.lowerBound :=
  ⟨fun hc ↦ le_lowerBound_of_hasLowerBound hc hne,
    fun hle ↦ (hasLowerBound_lowerBound hsem).mono hle⟩

theorem lowerBound_shiftSub {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (hne : t.domain ≠ ⊥) (c : ℝ) :
    (t.shiftSub c).lowerBound = t.lowerBound - c := by
  obtain ⟨c₀, hc₀⟩ := hsem
  have hbd : BddBelow
      { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 } :=
    lowerBound_set_bddBelow hc₀
  have heq : { r : ℝ | ∃ φ : (t.shiftSub c).domain,
      (φ : H) ≠ 0 ∧ r = ((t.shiftSub c).diag φ).re / ‖(φ : H)‖ ^ 2 } =
      (fun x : ℝ ↦ x - c) ''
        { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 } := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_image, shiftSub_diag, Complex.sub_re,
      Complex.ofReal_re]
    constructor
    · rintro ⟨φ, hφ, rfl⟩
      refine ⟨(t.diag φ).re / ‖(φ : H)‖ ^ 2, ⟨φ, hφ, rfl⟩, ?_⟩
      have hn : ‖(φ : H)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
      field_simp [hn]
    · rintro ⟨x, ⟨φ, hφ, rfl⟩, rfl⟩
      refine ⟨φ, hφ, ?_⟩
      have hn : ‖(φ : H)‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hφ)
      field_simp [hn]
  rw [lowerBound_def, heq, lowerBound_def]
  apply le_antisymm
  · refine le_sub_iff_add_le.mpr (le_csInf (lowerBound_set_nonempty hne) fun y hy ↦ ?_)
    have hmem : y - c ∈ (fun x : ℝ ↦ x - c) ''
        { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 } :=
      ⟨y, hy, rfl⟩
    have hb' : BddBelow ((fun x : ℝ ↦ x - c) ''
        { r : ℝ | ∃ φ : t.domain, (φ : H) ≠ 0 ∧ r = (t.diag φ).re / ‖(φ : H)‖ ^ 2 }) := by
      obtain ⟨m, hm⟩ := hbd
      exact ⟨m - c, fun _ ⟨z, hz, hzr⟩ ↦ hzr ▸ sub_le_sub_right (hm hz) c⟩
    linarith [csInf_le hb' hmem]
  · refine le_csInf ((lowerBound_set_nonempty hne).image _) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact sub_le_sub_right (csInf_le hbd hx) c

theorem lowerBound_shiftAdd {t : SesquilinearForm H} (hsem : t.IsSemibounded)
    (hne : t.domain ≠ ⊥) (c : ℝ) :
    (t.shiftAdd c).lowerBound = t.lowerBound + c := by
  rw [shiftAdd_def, lowerBound_shiftSub hsem hne (-c), sub_neg_eq_add]

end SesquilinearForm

/-- Form shift invariance for `FormLe`: `(t₁ - c) ≤ (t₂ - c) ↔ t₁ ≤ t₂`. -/
theorem formLe_shiftSub_iff (t₁ t₂ : SesquilinearForm H) (c : ℝ) :
    FormLe (t₁.shiftSub c) (t₂.shiftSub c) ↔ FormLe t₁ t₂ := by
  rw [formLe_def, formLe_def]
  constructor
  · rintro ⟨hdom, h⟩
    refine ⟨hdom, fun φ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := h ⟨φ.1, φ.2⟩
    have hd1 : (t₁.shiftSub c).diag ⟨φ.1, hdom φ.2⟩ =
        t₁.diag ⟨φ.1, hdom φ.2⟩ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) :=
      SesquilinearForm.shiftSub_diag t₁ c ⟨φ.1, hdom φ.2⟩
    have hd2 : (t₂.shiftSub c).diag ⟨φ.1, φ.2⟩ =
        t₂.diag φ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) :=
      SesquilinearForm.shiftSub_diag t₂ c ⟨φ.1, φ.2⟩
    have him1 := congrArg Complex.im hd1
    have him2 := congrArg Complex.im hd2
    have hre1 := congrArg Complex.re hd1
    have hre2 := congrArg Complex.re hd2
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
      Complex.ofReal_re] at him1 him2 hre1 hre2
    refine ⟨?_, ?_, ?_⟩
    · exact him1.symm.trans h1
    · exact him2.symm.trans h2
    · linarith
  · rintro ⟨hdom, h⟩
    refine ⟨hdom, fun φ ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := h ⟨φ.1, φ.2⟩
    have hd1 : (t₁.shiftSub c).diag ⟨φ.1, hdom φ.2⟩ =
        t₁.diag ⟨φ.1, hdom φ.2⟩ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) :=
      SesquilinearForm.shiftSub_diag t₁ c ⟨φ.1, hdom φ.2⟩
    have hd2 : (t₂.shiftSub c).diag φ =
        t₂.diag ⟨φ.1, φ.2⟩ - ((c * ‖(φ : H)‖ ^ 2 : ℝ) : ℂ) :=
      SesquilinearForm.shiftSub_diag t₂ c φ
    have him1 := congrArg Complex.im hd1
    have him2 := congrArg Complex.im hd2
    have hre1 := congrArg Complex.re hd1
    have hre2 := congrArg Complex.re hd2
    simp only [Complex.sub_im, Complex.ofReal_im, sub_zero, Complex.sub_re,
      Complex.ofReal_re] at him1 him2 hre1 hre2
    refine ⟨?_, ?_, ?_⟩
    · exact him1.trans h1
    · exact him2.trans h2
    · linarith

theorem formLe_shiftAdd_iff (t₁ t₂ : SesquilinearForm H) (c : ℝ) :
    FormLe (t₁.shiftAdd c) (t₂.shiftAdd c) ↔ FormLe t₁ t₂ :=
  formLe_shiftSub_iff t₁ t₂ (-c)

end HilbertDef

end Papers.arxiv_2401_00584

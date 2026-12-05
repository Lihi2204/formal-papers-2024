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

public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Sesquilinear Forms, Symmetry, and Form Order

Core definitions and algebraic API for sesquilinear forms `t ∈ F(H)` on a complex vector space
`H`, including the diagonal `diag`, algebraic combinators (`zero`, `add`, `restrict`, `smulReal`,
`sub`), symmetry and complex polarization, form extension `FormExtends`, and form order `FormLe`.

## Main declarations

* `Papers.arxiv_2401_00584.SesquilinearForm`: sesquilinear form on a subspace `domain ≤ H`.
* `Papers.arxiv_2401_00584.SesquilinearForm.diag`, `zero`, `add`, `smulReal`, `sub`,
  `restrict`: diagonal quadratic form and algebraic operations.
* `Papers.arxiv_2401_00584.SesquilinearForm.IsSymmetric`,
  `four_mul_form_eq_polarization`, `isSymmetric_iff_forall_im_eq_zero`: symmetry and complex
  polarization.
* `Papers.arxiv_2401_00584.FormExtends`, `FormLe`: form extension `t₂ ⊂ t₁` and order `t₁ ≤ t₂`.

## Source correspondence

Corresponds to the introductory form definitions in Section 2 of
`arXiv:2401.00584` (`main.tex:382-415`).

## Formalization Notes

None in these foundational definitions.
-/

public section

noncomputable section

open Complex Filter Topology
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2401_00584

section CoreDef

universe u

/-- A sesquilinear form `t ∈ F(H)` on a complex vector space `H`, consisting of a linear subspace
`domain : Submodule ℂ H` and a sesquilinear pairing `form : domain →ₗ[ℂ] domain →ₗ⋆[ℂ] ℂ`
that is linear in the first argument and conjugate-linear in the second. -/
@[ext]
structure SesquilinearForm (H : Type u) [AddCommGroup H] [Module ℂ H] where
  /-- The linear domain `dom t ≤ H` of the sesquilinear form. -/
  domain : Submodule ℂ H
  /-- The sesquilinear pairing `t[φ, ψ]`, linear in `φ` and antilinear in `ψ`. -/
  form : domain →ₗ[ℂ] domain →ₗ⋆[ℂ] ℂ

variable {H : Type u} [AddCommGroup H] [Module ℂ H]

namespace SesquilinearForm

/-- The diagonal quadratic form `t[φ] = t[φ, φ]` for `φ ∈ t.domain`. -/
@[expose]
def diag (t : SesquilinearForm H) (φ : t.domain) : ℂ :=
  t.form φ φ

theorem diag_def (t : SesquilinearForm H) (φ : t.domain) :
    t.diag φ = t.form φ φ := rfl

@[simp]
theorem diag_zero (t : SesquilinearForm H) : t.diag 0 = 0 := by
  simp [diag_def]

@[simp]
theorem diag_smul (t : SesquilinearForm H) (c : ℂ) (φ : t.domain) :
    t.diag (c • φ) = ((‖c‖ ^ 2 : ℝ) : ℂ) * t.diag φ := by
  rw [diag_def, t.form.map_smul c φ, LinearMap.smul_apply, map_smulₛₗ, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, Complex.mul_conj', Complex.ofReal_pow, diag_def]

theorem diag_add (t : SesquilinearForm H) (φ ψ : t.domain) :
    t.diag (φ + ψ) = t.diag φ + t.form φ ψ + t.form ψ φ + t.diag ψ := by
  simp only [diag_def, map_add, LinearMap.add_apply]
  ring

theorem diag_sub (t : SesquilinearForm H) (φ ψ : t.domain) :
    t.diag (φ - ψ) = t.diag φ - t.form φ ψ - t.form ψ φ + t.diag ψ := by
  simp only [diag_def, map_sub, LinearMap.sub_apply]
  ring

theorem parallelogram (t : SesquilinearForm H) (φ ψ : t.domain) :
    t.diag (φ + ψ) + t.diag (φ - ψ) = 2 * t.diag φ + 2 * t.diag ψ := by
  rw [diag_add, diag_sub]; ring

/-- Complex polarization identity recovering `4 * t[φ, ψ]` from the diagonal `t.diag`. -/
theorem four_mul_form_eq_polarization (t : SesquilinearForm H) (φ ψ : t.domain) :
    4 * t.form φ ψ =
      (t.diag (φ + ψ) - t.diag (φ - ψ)) +
        Complex.I * (t.diag (φ + Complex.I • ψ) - t.diag (φ - Complex.I • ψ)) := by
  simp only [diag_add, diag_sub, map_smul, LinearMap.smul_apply, map_smulₛₗ, Complex.conj_I,
    smul_eq_mul]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination (4 * t.form φ ψ - 4 * t.form ψ φ) * hI2 +
    (-2 * t.form φ ψ + 2 * t.form ψ φ) * hI2

/-- The zero sesquilinear form on the whole space `⊤`. -/
@[expose]
def zero : SesquilinearForm H where
  domain := ⊤
  form := 0

@[simp]
theorem zero_domain : (zero : SesquilinearForm H).domain = ⊤ := rfl

theorem zero_form (φ ψ : (zero : SesquilinearForm H).domain) :
    (zero : SesquilinearForm H).form φ ψ = 0 := rfl

@[simp]
theorem zero_diag (φ : (zero : SesquilinearForm H).domain) :
    (zero : SesquilinearForm H).diag φ = 0 := rfl

/-- The sum `t₁ + t₂` of two sesquilinear forms, defined on `t₁.domain ⊓ t₂.domain`. -/
@[expose]
def add (t₁ t₂ : SesquilinearForm H) : SesquilinearForm H where
  domain := t₁.domain ⊓ t₂.domain
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦
            t₁.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩ + t₂.form ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩
          map_add' := fun ψ₁ ψ₂ ↦ by
            have h1 : (⟨(ψ₁ + ψ₂ : ↥(t₁.domain ⊓ t₂.domain)).1, (ψ₁ + ψ₂).2.1⟩ : t₁.domain) =
                ⟨ψ₁.1, ψ₁.2.1⟩ + ⟨ψ₂.1, ψ₂.2.1⟩ := rfl
            have h2 : (⟨(ψ₁ + ψ₂ : ↥(t₁.domain ⊓ t₂.domain)).1, (ψ₁ + ψ₂).2.2⟩ : t₂.domain) =
                ⟨ψ₁.1, ψ₁.2.2⟩ + ⟨ψ₂.1, ψ₂.2.2⟩ := rfl
            rw [h1, h2, map_add, map_add]
            abel
          map_smul' := fun c ψ ↦ by
            have h1 : (⟨(c • ψ : ↥(t₁.domain ⊓ t₂.domain)).1, (c • ψ).2.1⟩ : t₁.domain) =
                c • ⟨ψ.1, ψ.2.1⟩ := rfl
            have h2 : (⟨(c • ψ : ↥(t₁.domain ⊓ t₂.domain)).1, (c • ψ).2.2⟩ : t₂.domain) =
                c • ⟨ψ.1, ψ.2.2⟩ := rfl
            rw [h1, h2, map_smulₛₗ, map_smulₛₗ, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_add] }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        have h1 : (⟨(φ₁ + φ₂ : ↥(t₁.domain ⊓ t₂.domain)).1, (φ₁ + φ₂).2.1⟩ : t₁.domain) =
            ⟨φ₁.1, φ₁.2.1⟩ + ⟨φ₂.1, φ₂.2.1⟩ := rfl
        have h2 : (⟨(φ₁ + φ₂ : ↥(t₁.domain ⊓ t₂.domain)).1, (φ₁ + φ₂).2.2⟩ : t₂.domain) =
            ⟨φ₁.1, φ₁.2.2⟩ + ⟨φ₂.1, φ₂.2.2⟩ := rfl
        rw [h1, h2, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply]
        abel
      map_smul' := fun c φ ↦ by
        ext ψ
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        have h1 : (⟨(c • φ : ↥(t₁.domain ⊓ t₂.domain)).1, (c • φ).2.1⟩ : t₁.domain) =
            c • ⟨φ.1, φ.2.1⟩ := rfl
        have h2 : (⟨(c • φ : ↥(t₁.domain ⊓ t₂.domain)).1, (c • φ).2.2⟩ : t₂.domain) =
            c • ⟨φ.1, φ.2.2⟩ := rfl
        rw [h1, h2, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_add] }

instance instAdd : Add (SesquilinearForm H) where
  add := add

theorem add_def (t₁ t₂ : SesquilinearForm H) : t₁ + t₂ = add t₁ t₂ := rfl

@[simp]
theorem add_domain (t₁ t₂ : SesquilinearForm H) :
    (t₁ + t₂).domain = t₁.domain ⊓ t₂.domain := rfl

theorem add_form (t₁ t₂ : SesquilinearForm H) (φ ψ : (t₁ + t₂).domain) :
    (t₁ + t₂).form φ ψ =
      t₁.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩ + t₂.form ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩ := rfl

@[simp]
theorem add_diag (t₁ t₂ : SesquilinearForm H) (φ : (t₁ + t₂).domain) :
    (t₁ + t₂).diag φ = t₁.diag ⟨φ.1, φ.2.1⟩ + t₂.diag ⟨φ.1, φ.2.2⟩ := rfl

/-- Restricting a sesquilinear form `t` to a submodule `D` (intersection `t.domain ⊓ D`). -/
@[expose]
def restrict (t : SesquilinearForm H) (D : Submodule ℂ H) : SesquilinearForm H where
  domain := t.domain ⊓ D
  form :=
    { toFun := fun φ ↦
        { toFun := fun ψ ↦ t.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩
          map_add' := fun ψ₁ ψ₂ ↦ by
            have h : (⟨(ψ₁ + ψ₂ : ↥(t.domain ⊓ D)).1, (ψ₁ + ψ₂).2.1⟩ : t.domain) =
                ⟨ψ₁.1, ψ₁.2.1⟩ + ⟨ψ₂.1, ψ₂.2.1⟩ := rfl
            change t.form ⟨φ.1, φ.2.1⟩ ⟨(ψ₁ + ψ₂).1, (ψ₁ + ψ₂).2.1⟩ =
              t.form ⟨φ.1, φ.2.1⟩ ⟨ψ₁.1, ψ₁.2.1⟩ + t.form ⟨φ.1, φ.2.1⟩ ⟨ψ₂.1, ψ₂.2.1⟩
            rw [h, map_add]
          map_smul' := fun c ψ ↦ by
            have h : (⟨(c • ψ : ↥(t.domain ⊓ D)).1, (c • ψ).2.1⟩ : t.domain) =
                c • ⟨ψ.1, ψ.2.1⟩ := rfl
            change t.form ⟨φ.1, φ.2.1⟩ ⟨(c • ψ).1, (c • ψ).2.1⟩ =
              (starRingEnd ℂ c) • t.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩
            rw [h, map_smulₛₗ] }
      map_add' := fun φ₁ φ₂ ↦ by
        ext ψ
        have h : (⟨(φ₁ + φ₂ : ↥(t.domain ⊓ D)).1, (φ₁ + φ₂).2.1⟩ : t.domain) =
            ⟨φ₁.1, φ₁.2.1⟩ + ⟨φ₂.1, φ₂.2.1⟩ := rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [h, map_add, LinearMap.add_apply]
      map_smul' := fun c φ ↦ by
        ext ψ
        have h : (⟨(c • φ : ↥(t.domain ⊓ D)).1, (c • φ).2.1⟩ : t.domain) =
            c • ⟨φ.1, φ.2.1⟩ := rfl
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_eq_mul,
          RingHom.id_apply]
        rw [h, map_smul, LinearMap.smul_apply, smul_eq_mul] }

@[simp]
theorem restrict_domain (t : SesquilinearForm H) (D : Submodule ℂ H) :
    (t.restrict D).domain = t.domain ⊓ D := rfl

theorem restrict_form (t : SesquilinearForm H) (D : Submodule ℂ H)
    (φ ψ : (t.restrict D).domain) :
    (t.restrict D).form φ ψ = t.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩ := rfl

@[simp]
theorem restrict_diag (t : SesquilinearForm H) (D : Submodule ℂ H)
    (φ : (t.restrict D).domain) :
    (t.restrict D).diag φ = t.diag ⟨φ.1, φ.2.1⟩ := rfl

/-- Real scalar multiple `a • t` of a sesquilinear form (preserving domain). -/
@[expose]
def smulReal (a : ℝ) (t : SesquilinearForm H) : SesquilinearForm H where
  domain := t.domain
  form := (a : ℂ) • t.form

@[simp]
theorem smulReal_domain (a : ℝ) (t : SesquilinearForm H) :
    (t.smulReal a).domain = t.domain := rfl

theorem smulReal_form (a : ℝ) (t : SesquilinearForm H) (φ ψ : (t.smulReal a).domain) :
    (t.smulReal a).form φ ψ = (a : ℂ) * t.form φ ψ := rfl

@[simp]
theorem smulReal_diag (a : ℝ) (t : SesquilinearForm H) (φ : (t.smulReal a).domain) :
    (t.smulReal a).diag φ = (a : ℂ) * t.diag φ := rfl

/-- The difference `t₁ - t₂ = t₁ + (-1) • t₂` of two sesquilinear forms. -/
@[expose]
def sub (t₁ t₂ : SesquilinearForm H) : SesquilinearForm H :=
  t₁ + t₂.smulReal (-1)

instance instSub : Sub (SesquilinearForm H) where
  sub := sub

theorem sub_def (t₁ t₂ : SesquilinearForm H) : t₁ - t₂ = t₁ + t₂.smulReal (-1) := rfl

@[simp]
theorem sub_domain (t₁ t₂ : SesquilinearForm H) :
    (t₁ - t₂).domain = t₁.domain ⊓ t₂.domain := rfl

theorem sub_form (t₁ t₂ : SesquilinearForm H) (φ ψ : (t₁ - t₂).domain) :
    (t₁ - t₂).form φ ψ =
      t₁.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩ - t₂.form ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩ := by
  change t₁.form ⟨φ.1, φ.2.1⟩ ⟨ψ.1, ψ.2.1⟩ + ((-1 : ℝ) : ℂ) * t₂.form ⟨φ.1, φ.2.2⟩ ⟨ψ.1, ψ.2.2⟩ = _
  push_cast
  ring

@[simp]
theorem sub_diag (t₁ t₂ : SesquilinearForm H) (φ : (t₁ - t₂).domain) :
    (t₁ - t₂).diag φ = t₁.diag ⟨φ.1, φ.2.1⟩ - t₂.diag ⟨φ.1, φ.2.2⟩ := by
  rw [diag_def, sub_form, diag_def, diag_def]

/-- A sesquilinear form `t` is symmetric if `t[φ, ψ] = star (t[ψ, φ])` for all `φ, ψ ∈ t.domain`.
-/
def IsSymmetric (t : SesquilinearForm H) : Prop :=
  ∀ φ ψ : t.domain, t.form φ ψ = star (t.form ψ φ)

theorem isSymmetric_def (t : SesquilinearForm H) :
    t.IsSymmetric ↔ ∀ φ ψ : t.domain, t.form φ ψ = star (t.form ψ φ) := Iff.rfl

/-- Symmetry of a sesquilinear form over `ℂ` is equivalent to reality of its diagonal `t.diag`. -/
theorem isSymmetric_iff_forall_im_eq_zero (t : SesquilinearForm H) :
    t.IsSymmetric ↔ ∀ φ : t.domain, (t.diag φ).im = 0 := by
  constructor
  · intro h φ
    have hself : t.diag φ = star (t.diag φ) := h φ φ
    have him := congrArg Complex.im hself
    rw [Complex.star_def, Complex.conj_im] at him
    linarith
  · intro him φ ψ
    have h4 : (4 : ℂ) ≠ 0 := by norm_num
    apply mul_left_cancel₀ h4
    rw [four_mul_form_eq_polarization]
    have h4' := congrArg star (four_mul_form_eq_polarization t ψ φ)
    rw [star_mul, show star (4 : ℂ) = 4 by norm_num, mul_comm _ (4 : ℂ), star_add, star_mul,
      star_sub, star_sub, show star Complex.I = -Complex.I by simp,
      show star (t.diag (ψ + φ)) = t.diag (ψ + φ) from
        Complex.conj_eq_iff_im.mpr (him (ψ + φ)),
      show star (t.diag (ψ - φ)) = t.diag (ψ - φ) from
        Complex.conj_eq_iff_im.mpr (him (ψ - φ)),
      show star (t.diag (ψ + Complex.I • φ)) = t.diag (ψ + Complex.I • φ) from
        Complex.conj_eq_iff_im.mpr (him (ψ + Complex.I • φ)),
      show star (t.diag (ψ - Complex.I • φ)) = t.diag (ψ - Complex.I • φ) from
        Complex.conj_eq_iff_im.mpr (him (ψ - Complex.I • φ))] at h4'
    rw [h4']
    have ha : t.diag (φ + ψ) = t.diag (ψ + φ) := by rw [add_comm]
    have hb : t.diag (φ - ψ) = t.diag (ψ - φ) := by
      rw [show φ - ψ = (-1 : ℂ) • (ψ - φ) by module, diag_smul]
      simp
    have hc : t.diag (φ + Complex.I • ψ) = t.diag (ψ - Complex.I • φ) := by
      rw [show φ + Complex.I • ψ = Complex.I • (ψ - Complex.I • φ) by
        rw [smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm],
        diag_smul]
      simp
    have hd : t.diag (φ - Complex.I • ψ) = t.diag (ψ + Complex.I • φ) := by
      rw [show φ - Complex.I • ψ = (-Complex.I) • (ψ + Complex.I • φ) by
        rw [smul_add, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul, neg_smul,
          add_comm, sub_eq_add_neg],
        diag_smul]
      simp
    rw [ha, hb, hc, hd]
    ring

/-- Two symmetric sesquilinear forms with the same domain and equal diagonals are equal. -/
theorem eq_of_isSymmetric_of_diag_eq {t₁ t₂ : SesquilinearForm H}
    (_h₁ : t₁.IsSymmetric) (_h₂ : t₂.IsSymmetric)
    (hdom : t₁.domain = t₂.domain)
    (hdiag : ∀ φ : t₂.domain, t₁.diag ⟨φ.1, by rw [hdom]; exact φ.2⟩ = t₂.diag φ) :
    t₁ = t₂ := by
  rcases t₁ with ⟨D₁, f₁⟩
  rcases t₂ with ⟨D₂, f₂⟩
  dsimp only at hdom
  subst hdom
  congr 1
  ext φ ψ
  have hp := four_mul_form_eq_polarization ⟨D₁, f₁⟩ φ ψ
  have hq := four_mul_form_eq_polarization ⟨D₁, f₂⟩ φ ψ
  have heq (x : D₁) : (⟨D₁, f₁⟩ : SesquilinearForm H).diag x =
      (⟨D₁, f₂⟩ : SesquilinearForm H).diag x := hdiag x
  have h4 : (4 : ℂ) ≠ 0 := by norm_num
  apply mul_left_cancel₀ h4
  change 4 * (⟨D₁, f₁⟩ : SesquilinearForm H).form φ ψ =
    4 * (⟨D₁, f₂⟩ : SesquilinearForm H).form φ ψ
  rw [hp, hq, heq (φ + ψ), heq (φ - ψ), heq (φ + Complex.I • ψ), heq (φ - Complex.I • ψ)]

theorem IsSymmetric.add {t₁ t₂ : SesquilinearForm H} (h₁ : t₁.IsSymmetric) (h₂ : t₂.IsSymmetric) :
    (t₁ + t₂).IsSymmetric := by
  rw [isSymmetric_iff_forall_im_eq_zero] at h₁ h₂ ⊢
  intro φ
  simp [h₁ ⟨φ.1, φ.2.1⟩, h₂ ⟨φ.1, φ.2.2⟩]

theorem IsSymmetric.smulReal {t : SesquilinearForm H} (h : t.IsSymmetric) (a : ℝ) :
    (t.smulReal a).IsSymmetric := by
  rw [isSymmetric_iff_forall_im_eq_zero] at h ⊢
  intro φ
  simp [h φ]

theorem IsSymmetric.sub {t₁ t₂ : SesquilinearForm H} (h₁ : t₁.IsSymmetric) (h₂ : t₂.IsSymmetric) :
    (t₁ - t₂).IsSymmetric :=
  h₁.add (h₂.smulReal (-1))

theorem IsSymmetric.restrict {t : SesquilinearForm H} (h : t.IsSymmetric) (D : Submodule ℂ H) :
    (t.restrict D).IsSymmetric := by
  rw [isSymmetric_iff_forall_im_eq_zero] at h ⊢
  intro φ
  simp [h ⟨φ.1, φ.2.1⟩]

end SesquilinearForm

/-- Form extension `t₂ ⊂ t₁` (`t₁` extends `t₂`), meaning `t₂.domain ≤ t₁.domain` and `t₁` agrees
with `t₂` on `t₂.domain`. -/
def FormExtends (t₂ t₁ : SesquilinearForm H) : Prop :=
  ∃ h : t₂.domain ≤ t₁.domain,
    ∀ φ ψ : t₂.domain, t₁.form ⟨φ.1, h φ.2⟩ ⟨ψ.1, h ψ.2⟩ = t₂.form φ ψ

theorem formExtends_def (t₂ t₁ : SesquilinearForm H) :
    FormExtends t₂ t₁ ↔
      ∃ h : t₂.domain ≤ t₁.domain,
        ∀ φ ψ : t₂.domain, t₁.form ⟨φ.1, h φ.2⟩ ⟨ψ.1, h ψ.2⟩ = t₂.form φ ψ := Iff.rfl

theorem formExtends_refl (t : SesquilinearForm H) : FormExtends t t :=
  ⟨le_rfl, fun _ _ ↦ rfl⟩

theorem formExtends_trans {t₁ t₂ t₃ : SesquilinearForm H}
    (h₁₂ : FormExtends t₁ t₂) (h₂₃ : FormExtends t₂ t₃) : FormExtends t₁ t₃ := by
  obtain ⟨d₁₂, h12⟩ := h₁₂
  obtain ⟨d₂₃, h23⟩ := h₂₃
  refine ⟨d₁₂.trans d₂₃, fun φ ψ ↦ ?_⟩
  rw [h23 ⟨φ.1, d₁₂ φ.2⟩ ⟨ψ.1, d₁₂ ψ.2⟩, h12 φ ψ]

theorem formExtends_antisymm {t₁ t₂ : SesquilinearForm H}
    (h₁₂ : FormExtends t₁ t₂) (h₂₁ : FormExtends t₂ t₁) : t₁ = t₂ := by
  obtain ⟨d₁₂, h12⟩ := h₁₂
  obtain ⟨d₂₁, _⟩ := h₂₁
  have hdom : t₁.domain = t₂.domain := le_antisymm d₁₂ d₂₁
  rcases t₁ with ⟨D₁, f₁⟩
  rcases t₂ with ⟨D₂, f₂⟩
  dsimp only at hdom d₁₂
  subst hdom
  congr 1
  ext φ ψ
  exact (h12 φ ψ).symm

/-- Form inequality `t₁ ≤ t₂`, defined by `t₂.domain ≤ t₁.domain` together with realness and
`t₁[φ] ≤ t₂[φ]` for all `φ ∈ t₂.domain`. -/
def FormLe (t₁ t₂ : SesquilinearForm H) : Prop :=
  ∃ h : t₂.domain ≤ t₁.domain,
    ∀ φ : t₂.domain,
      (t₁.diag ⟨φ.1, h φ.2⟩).im = 0 ∧ (t₂.diag φ).im = 0 ∧
        (t₁.diag ⟨φ.1, h φ.2⟩).re ≤ (t₂.diag φ).re

theorem formLe_def (t₁ t₂ : SesquilinearForm H) :
    FormLe t₁ t₂ ↔
      ∃ h : t₂.domain ≤ t₁.domain,
        ∀ φ : t₂.domain,
          (t₁.diag ⟨φ.1, h φ.2⟩).im = 0 ∧ (t₂.diag φ).im = 0 ∧
            (t₁.diag ⟨φ.1, h φ.2⟩).re ≤ (t₂.diag φ).re := Iff.rfl

theorem formLe_refl_of_isSymmetric {t : SesquilinearForm H} (hsym : t.IsSymmetric) :
    FormLe t t := by
  have him := (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero t).mp hsym
  exact ⟨le_rfl, fun φ ↦ ⟨him φ, him φ, le_rfl⟩⟩

theorem formLe_trans {t₁ t₂ t₃ : SesquilinearForm H}
    (h₁₂ : FormLe t₁ t₂) (h₂₃ : FormLe t₂ t₃) : FormLe t₁ t₃ := by
  obtain ⟨d₂₁, h12⟩ := h₁₂
  obtain ⟨d₃₂, h23⟩ := h₂₃
  refine ⟨d₃₂.trans d₂₁, fun φ ↦ ?_⟩
  obtain ⟨him1, _, hle1⟩ := h12 ⟨φ.1, d₃₂ φ.2⟩
  obtain ⟨_, him3, hle2⟩ := h23 φ
  exact ⟨him1, him3, hle1.trans hle2⟩

theorem formLe_antisymm_of_isSymmetric {t₁ t₂ : SesquilinearForm H}
    (hs₁ : t₁.IsSymmetric) (hs₂ : t₂.IsSymmetric)
    (h₁₂ : FormLe t₁ t₂) (h₂₁ : FormLe t₂ t₁) : t₁ = t₂ := by
  obtain ⟨d₂₁, h12⟩ := h₁₂
  obtain ⟨d₁₂, h21⟩ := h₂₁
  have hdom : t₁.domain = t₂.domain := le_antisymm d₁₂ d₂₁
  refine SesquilinearForm.eq_of_isSymmetric_of_diag_eq hs₁ hs₂ hdom fun φ ↦ ?_
  have h1 := h12 φ
  have h2 := h21 ⟨φ.1, by rw [hdom]; exact φ.2⟩
  apply Complex.ext
  · exact le_antisymm h1.2.2 h2.2.2
  · rw [h1.1, h1.2.1]

theorem FormExtends.formLe_of_isSymmetric {t₁ t₂ : SesquilinearForm H}
    (hext : FormExtends t₂ t₁) (hsym : t₁.IsSymmetric) : FormLe t₁ t₂ := by
  obtain ⟨hdom, hagree⟩ := hext
  have him := (SesquilinearForm.isSymmetric_iff_forall_im_eq_zero t₁).mp hsym
  refine ⟨hdom, fun φ ↦ ?_⟩
  have hdiag : t₁.diag ⟨φ.1, hdom φ.2⟩ = t₂.diag φ := hagree φ φ
  have him1 := him ⟨φ.1, hdom φ.2⟩
  exact ⟨him1, by rw [← hdiag, him1], by rw [hdiag]⟩

theorem FormLe.add {t₁ t₂ u₁ u₂ : SesquilinearForm H}
    (h₁ : FormLe t₁ u₁) (h₂ : FormLe t₂ u₂) : FormLe (t₁ + t₂) (u₁ + u₂) := by
  obtain ⟨d₁, h1⟩ := h₁
  obtain ⟨d₂, h2⟩ := h₂
  refine ⟨inf_le_inf d₁ d₂, fun φ ↦ ?_⟩
  obtain ⟨i1, i1', r1⟩ := h1 ⟨φ.1, φ.2.1⟩
  obtain ⟨i2, i2', r2⟩ := h2 ⟨φ.1, φ.2.2⟩
  simp only [SesquilinearForm.add_diag, Complex.add_im, Complex.add_re]
  exact ⟨by rw [i1, i2, add_zero], by rw [i1', i2', add_zero], add_le_add r1 r2⟩

end CoreDef

end Papers.arxiv_2401_00584

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshui Ma, Feiyan Song, "Admissible
   Yang-Baxter equation for Nijenhuis perm algebras", arXiv:2410.07496,
   https://arxiv.org/abs/2410.07496, DOI: https://doi.org/10.5802/jolt.1436. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.PermAlgebra.Basic

import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Nijenhuis Perm Algebras, Representations, and Admissible Operators

Formalization of the foundational theory of Nijenhuis perm algebras, their representations,
infinitesimal deformations, semidirect products, dual representations, and admissible operators
over an arbitrary field `K`, building on `PaperLib.Algebra.NonAssociative.PermAlgebra.Basic`
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2410_07496.isRep_perm_iff`,
  `Papers.arxiv_2410_07496.isRep_permAlgebra_iff`,
  `Papers.arxiv_2410_07496.isRepHom_perm_iff`: direct bridges to `PermAlgebra.IsRep` and
  `PermAlgebra.IsRepHom`.
- `Papers.arxiv_2410_07496.deformMul`, `Papers.arxiv_2410_07496.deformOp`,
  `Papers.arxiv_2410_07496.isPermMul_deformMul_iff`,
  `Papers.arxiv_2410_07496.isRep_deformOp_iff`,
  `Papers.arxiv_2410_07496.isRepHom_deform_iff`: infinitesimal deformation characterizations of
  perm multiplications, representations, and representation homomorphisms.
- `Papers.arxiv_2410_07496.IsNijenhuisOp`, `Papers.arxiv_2410_07496.IsNijenhuisPermAlg`,
  `Papers.arxiv_2410_07496.nijenhuisDeformMul`,
  `Papers.arxiv_2410_07496.map_nijenhuisDeformMul`,
  `Papers.arxiv_2410_07496.isPermMul_nijenhuisDeformMul`: Nijenhuis operators on perm algebras
  and the induced deformed perm multiplication.
- `Papers.arxiv_2410_07496.IsNijenhuisRep`,
  `Papers.arxiv_2410_07496.nijenhuisDeformOp`,
  `Papers.arxiv_2410_07496.IsNijenhuisRepHom`,
  `Papers.arxiv_2410_07496.IsNijenhuisRepEquiv`,
  `Papers.arxiv_2410_07496.isNijenhuisRep_adjoint`,
  `Papers.arxiv_2410_07496.prodEnd`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_semidirect_iff`: Nijenhuis representations,
  morphisms, equivalences, adjoint representation, and semidirect product characterization.
- `Papers.arxiv_2410_07496.IsAdmissibleOn`, `Papers.arxiv_2410_07496.IsAdmissible`,
  `Papers.arxiv_2410_07496.isNijenhuisRep_dual_iff_eqs`,
  `Papers.arxiv_2410_07496.isNijenhuisRep_dual_iff`,
  `Papers.arxiv_2410_07496.isAdmissible_iff`,
  `Papers.arxiv_2410_07496.isNijenhuisRep_coadjoint_iff`: dual Nijenhuis representations and
  admissibility conditions.
- `Papers.arxiv_2410_07496.upperTriEnd`,
  `Papers.arxiv_2410_07496.isNijenhuisPermAlg_rightProjPermMul_upperTriEnd`,
  `Papers.arxiv_2410_07496.rightProj_admissible_witness`: non-vacuity witness on `ℚ × ℚ`.
-/

public section

namespace Papers.arxiv_2410_07496

open PermAlgebra

/-! ### 1. Representations, Morphisms, and Infinitesimal Deformations -/

section RepBridge

variable {K g V g₁ V₁ g₂ V₂ : Type*} [Field K]
  [AddCommGroup g] [Module K g] [AddCommGroup V] [Module K V]
  [AddCommGroup g₁] [Module K g₁] [AddCommGroup V₁] [Module K V₁]
  [AddCommGroup g₂] [Module K g₂] [AddCommGroup V₂] [Module K V₂]

/-- A pair `(l, r)` of linear maps `g →ₗ[K] Module.End K V` is a representation of `(g, mul)`
iff the perm-representation identities hold for all `x, y : g` and `v : V`. -/
theorem isRep_perm_iff (mul : g →ₗ[K] g →ₗ[K] g) (l r : g →ₗ[K] Module.End K V) :
    IsRep mul l r ↔
      (∀ x y : g, ∀ v : V, r (mul x y) v = r y (r x v) ∧ r y (r x v) = r x (r y v)) ∧
        (∀ x y : g, ∀ v : V, l (mul x y) v = l x (l y v) ∧ l x (l y v) = l x (r y v) ∧
          l x (r y v) = r y (l x v)) :=
  isRep_iff

/-- A pair `(φ, f)` is a homomorphism of perm-algebra representations iff `φ` preserves
multiplication and `f` intertwines both actions along `φ`. -/
theorem isRepHom_perm_iff (mul₁ : g₁ →ₗ[K] g₁ →ₗ[K] g₁) (l₁ r₁ : g₁ →ₗ[K] Module.End K V₁)
    (mul₂ : g₂ →ₗ[K] g₂ →ₗ[K] g₂) (l₂ r₂ : g₂ →ₗ[K] Module.End K V₂)
    (φ : g₁ →ₗ[K] g₂) (f : V₁ →ₗ[K] V₂) :
    IsRepHom mul₁ l₁ r₁ mul₂ l₂ r₂ φ f ↔
      (∀ x y : g₁, φ (mul₁ x y) = mul₂ (φ x) (φ y)) ∧
        ∀ x : g₁, ∀ v : V₁, f (l₁ x v) = l₂ (φ x) (f v) ∧ f (r₁ x v) = r₂ (φ x) (f v) :=
  isRepHom_iff

end RepBridge

section PermAlgebraBridge

variable (K g : Type*) {V : Type*} [Field K] [PermRing g] [PermAlgebra K g] [AddCommGroup V]
  [Module K V]

/-- Characterization of a representation of a bundled `PermAlgebra K g`. -/
theorem isRep_permAlgebra_iff (l r : g →ₗ[K] Module.End K V) :
    IsRep (PermAlgebra.mul K g) l r ↔
      (∀ x y : g, ∀ v : V, r (x * y) v = r y (r x v) ∧ r y (r x v) = r x (r y v)) ∧
        (∀ x y : g, ∀ v : V, l (x * y) v = l x (l y v) ∧ l x (l y v) = l x (r y v) ∧
          l x (r y v) = r y (l x v)) := by
  simp only [isRep_iff, PermAlgebra.mul_apply]

end PermAlgebraBridge

section InfinitesimalDeformation

variable {K g V : Type*} [Field K] [AddCommGroup g] [Module K g] [AddCommGroup V] [Module K V]

/-- Deformed bilinear multiplication `s • mul₁ + t • mul₂` with parameters `s, t : K`. -/
def deformMul (s t : K) (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g) : g →ₗ[K] g →ₗ[K] g :=
  s • mul₁ + t • mul₂

/-- Definitional unfolding of `deformMul`. -/
theorem deformMul_def (s t : K) (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g) :
    deformMul s t mul₁ mul₂ = s • mul₁ + t • mul₂ := by rfl

/-- Evaluation formula for `deformMul`. -/
@[simp, grind =]
theorem deformMul_apply (s t : K) (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g) (x y : g) :
    deformMul s t mul₁ mul₂ x y = s • mul₁ x y + t • mul₂ x y := by
  simp only [deformMul_def, LinearMap.add_apply, LinearMap.smul_apply]

@[simp, grind =]
theorem deformMul_one_zero (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g) :
    deformMul (1 : K) 0 mul₁ mul₂ = mul₁ := by
  ext x y; simp

@[simp, grind =]
theorem deformMul_zero_one (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g) :
    deformMul (0 : K) 1 mul₁ mul₂ = mul₂ := by
  ext x y; simp

/-- Deformed action `s • f₁ + t • f₂` with parameters `s, t : K`. -/
def deformOp (s t : K) (f₁ f₂ : g →ₗ[K] Module.End K V) : g →ₗ[K] Module.End K V :=
  s • f₁ + t • f₂

/-- Definitional unfolding of `deformOp`. -/
theorem deformOp_def (s t : K) (f₁ f₂ : g →ₗ[K] Module.End K V) :
    deformOp s t f₁ f₂ = s • f₁ + t • f₂ := by rfl

/-- Evaluation formula for `deformOp`. -/
@[simp, grind =]
theorem deformOp_apply (s t : K) (f₁ f₂ : g →ₗ[K] Module.End K V) (x : g) (v : V) :
    deformOp s t f₁ f₂ x v = s • f₁ x v + t • f₂ x v := by
  simp only [deformOp_def, LinearMap.add_apply, LinearMap.smul_apply]

@[simp, grind =]
theorem deformOp_one_zero (f₁ f₂ : g →ₗ[K] Module.End K V) :
    deformOp (1 : K) 0 f₁ f₂ = f₁ := by
  ext x v; simp

@[simp, grind =]
theorem deformOp_zero_one (f₁ f₂ : g →ₗ[K] Module.End K V) :
    deformOp (0 : K) 1 f₁ f₂ = f₂ := by
  ext x v; simp

private lemma quad_eq_symm {M : Type*} [AddCommGroup M] [Module K M] (s t : K)
    {a₁ a₂ b₁ c₁ b₂ c₂ d₁ d₂ : M} (ha : a₁ = a₂) (hbc : b₁ + c₁ = b₂ + c₂) (hd : d₁ = d₂) :
    (s * s) • a₁ + (s * t) • c₁ + ((s * t) • b₁ + (t * t) • d₁) =
      (s * s) • a₂ + (s * t) • c₂ + ((s * t) • b₂ + (t * t) • d₂) := by
  have hst := congrArg (fun v ↦ (s * t) • v) hbc
  simp only [smul_add] at hst
  calc
    (s * s) • a₁ + (s * t) • c₁ + ((s * t) • b₁ + (t * t) • d₁)
      = (s * s) • a₁ + ((s * t) • b₁ + (s * t) • c₁) + (t * t) • d₁ := by abel
    _ = (s * s) • a₂ + ((s * t) • b₂ + (s * t) • c₂) + (t * t) • d₂ := by rw [ha, hst, hd]
    _ = (s * s) • a₂ + (s * t) • c₂ + ((s * t) • b₂ + (t * t) • d₂) := by abel

/-- Characterization of when `deformMul s t mul₁ mul₂` is a perm multiplication for all
`s, t : K` (valid in every characteristic, including characteristic `2`). -/
theorem isPermMul_deformMul_iff (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g) :
    (∀ s t : K, LinearMap.IsPermMul (deformMul s t mul₁ mul₂)) ↔
      LinearMap.IsPermMul mul₁ ∧ LinearMap.IsPermMul mul₂ ∧
        ∀ x y z : g,
          mul₁ (mul₂ x y) z + mul₂ (mul₁ x y) z = mul₁ x (mul₂ y z) + mul₂ x (mul₁ y z) ∧
            mul₁ x (mul₂ y z) + mul₂ x (mul₁ y z) = mul₁ x (mul₂ z y) + mul₂ x (mul₁ z y) := by
  constructor
  · intro h
    have h1 : LinearMap.IsPermMul mul₁ := by simpa only [deformMul_one_zero] using h 1 0
    have h2 : LinearMap.IsPermMul mul₂ := by simpa only [deformMul_zero_one] using h 0 1
    have h11 := h 1 1
    refine ⟨h1, h2, fun x y z ↦ ⟨?_, ?_⟩⟩
    · have ha := h11.mul_assoc x y z
      simp only [deformMul_apply, one_smul, map_add, LinearMap.add_apply] at ha
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr ha, h1.mul_assoc x y z, h2.mul_assoc x y z]; abel
    · have hr := h11.mul_right_comm x y z
      simp only [deformMul_apply, one_smul, map_add] at hr
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hr, h1.mul_right_comm x y z, h2.mul_right_comm x y z]; abel
  · rintro ⟨h1, h2, hcompat⟩ s t
    have hts : t * s = s * t := mul_comm t s
    rw [LinearMap.isPermMul_iff]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · simp only [deformMul_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
        smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.mul_assoc x y z) (hcompat x y z).1 (h2.mul_assoc x y z)
    · simp only [deformMul_apply, map_add, map_smul, smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.mul_right_comm x y z) (hcompat x y z).2 (h2.mul_right_comm x y z)

/-- Characterization of when `(deformOp s t l₁ l₂, deformOp s t r₁ r₂)` is a representation of
`deformMul s t mul₁ mul₂` for all `s, t : K`. -/
theorem isRep_deformOp_iff (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g)
    (l₁ r₁ l₂ r₂ : g →ₗ[K] Module.End K V) :
    (∀ s t : K, IsRep (deformMul s t mul₁ mul₂) (deformOp s t l₁ l₂) (deformOp s t r₁ r₂)) ↔
      IsRep mul₁ l₁ r₁ ∧ IsRep mul₂ l₂ r₂ ∧
        (∀ x y : g, ∀ u : V,
          l₁ (mul₂ x y) u + l₂ (mul₁ x y) u = l₁ x (l₂ y u) + l₂ x (l₁ y u) ∧
          l₁ x (l₂ y u) + l₂ x (l₁ y u) = l₁ x (r₂ y u) + l₂ x (r₁ y u) ∧
          l₁ x (r₂ y u) + l₂ x (r₁ y u) = r₁ y (l₂ x u) + r₂ y (l₁ x u)) ∧
        (∀ x y : g, ∀ u : V,
          r₁ (mul₂ x y) u + r₂ (mul₁ x y) u = r₁ x (r₂ y u) + r₂ x (r₁ y u) ∧
          r₁ x (r₂ y u) + r₂ x (r₁ y u) = r₁ y (r₂ x u) + r₂ y (r₁ x u)) := by
  constructor
  · intro h
    have h1 : IsRep mul₁ l₁ r₁ := by
      simpa only [deformMul_one_zero, deformOp_one_zero] using h 1 0
    have h2 : IsRep mul₂ l₂ r₂ := by
      simpa only [deformMul_zero_one, deformOp_zero_one] using h 0 1
    have h11 := h 1 1
    refine ⟨h1, h2, fun x y u ↦ ⟨?_, ?_, ?_⟩, fun x y u ↦ ⟨?_, ?_⟩⟩
    · have hl := h11.l_mul x y u
      simp only [deformOp_apply, deformMul_apply, one_smul, map_add, LinearMap.add_apply] at hl
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hl, h1.l_mul x y u, h2.l_mul x y u]; abel
    · have hlr := h11.l_comp_l_eq_l_comp_r x y u
      simp only [deformOp_apply, one_smul, map_add] at hlr
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hlr, h1.l_comp_l_eq_l_comp_r x y u,
        h2.l_comp_l_eq_l_comp_r x y u]; abel
    · have hrl := h11.l_comp_r_eq_r_comp_l x y u
      simp only [deformOp_apply, one_smul, map_add] at hrl
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hrl, h1.l_comp_r_eq_r_comp_l x y u,
        h2.l_comp_r_eq_r_comp_l x y u]; abel
    · have hr := (h11.r_mul x y u).trans (h11.r_comm x y u)
      simp only [deformOp_apply, deformMul_apply, one_smul, map_add, LinearMap.add_apply] at hr
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hr, h1.r_mul x y u, h1.r_comm x y u,
        h2.r_mul x y u, h2.r_comm x y u]; abel
    · have hrc := h11.r_comm y x u
      simp only [deformOp_apply, one_smul, map_add] at hrc
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hrc, h1.r_comm x y u, h2.r_comm x y u]; abel
  · rintro ⟨h1, h2, hL, hR⟩ s t
    have hts : t * s = s * t := mul_comm t s
    rw [isRep_iff]
    refine ⟨fun x y u ↦ ⟨?_, ?_⟩, fun x y u ↦ ⟨?_, ?_, ?_⟩⟩
    · simp only [deformOp_apply, deformMul_apply, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.r_mul x y u) ((hR x y u).1.trans (hR x y u).2) (h2.r_mul x y u)
    · simp only [deformOp_apply, map_add, map_smul, smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.r_comm x y u) (hR x y u).2.symm (h2.r_comm x y u)
    · simp only [deformOp_apply, deformMul_apply, map_add, map_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.l_mul x y u) (hL x y u).1 (h2.l_mul x y u)
    · simp only [deformOp_apply, map_add, map_smul, smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.l_comp_l_eq_l_comp_r x y u) (hL x y u).2.1
        (h2.l_comp_l_eq_l_comp_r x y u)
    · simp only [deformOp_apply, map_add, map_smul, smul_add, smul_smul]
      simp only [hts]
      exact quad_eq_symm s t (h1.l_comp_r_eq_r_comp_l x y u) (hL x y u).2.2
        (h2.l_comp_r_eq_r_comp_l x y u)

/-- Equivalence characterizing when `(s • id + t • N, s • id + t • α)` is a representation
homomorphism from `(deformMul s t mul₁ mul₂, deformOp s t ηl τl, deformOp s t ηr τr)` to
`(mul₁, ηl, ηr)` for all `s, t : K`. -/
theorem isRepHom_deform_iff (mul₁ mul₂ : g →ₗ[K] g →ₗ[K] g)
    (ηl ηr τl τr : g →ₗ[K] Module.End K V) (N : g →ₗ[K] g) (α : V →ₗ[K] V) :
    (∀ s t : K, IsRepHom (deformMul s t mul₁ mul₂) (deformOp s t ηl τl) (deformOp s t ηr τr)
        mul₁ ηl ηr (s • LinearMap.id + t • N) (s • LinearMap.id + t • α)) ↔
      (∀ x y : g, mul₂ x y = mul₁ (N x) y + mul₁ x (N y) - N (mul₁ x y)) ∧
      (∀ x y : g, N (mul₂ x y) = mul₁ (N x) (N y)) ∧
      (∀ x : g, τl x = ηl (N x) + ηl x ∘ₗ α - α ∘ₗ ηl x) ∧
      (∀ x : g, ηl (N x) ∘ₗ α = α ∘ₗ τl x) ∧
      (∀ x : g, τr x = ηr (N x) + ηr x ∘ₗ α - α ∘ₗ ηr x) ∧
      (∀ x : g, ηr (N x) ∘ₗ α = α ∘ₗ τr x) := by
  constructor
  · intro h
    have h01 := h 0 1
    have h11 := h 1 1
    simp only [deformMul_zero_one, deformOp_zero_one, zero_smul, zero_add, one_smul] at h01
    have hNy : ∀ x y : g, N (mul₂ x y) = mul₁ (N x) (N y) := h01.map_mul
    have hlcomp : ∀ x : g, ηl (N x) ∘ₗ α = α ∘ₗ τl x := fun x ↦ by
      ext v; exact (h01.map_l x v).symm
    have hrcomp : ∀ x : g, ηr (N x) ∘ₗ α = α ∘ₗ τr x := fun x ↦ by
      ext v; exact (h01.map_r x v).symm
    refine ⟨fun x y ↦ ?_, hNy, fun x ↦ ?_, hlcomp, fun x ↦ ?_, hrcomp⟩
    · have hm := h11.map_mul x y
      simp only [deformMul_apply, one_smul, LinearMap.add_apply, LinearMap.id_apply,
        map_add] at hm
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr hm, hNy x y]; abel
    · ext v
      have hl := h11.map_l x v
      simp only [deformOp_apply, one_smul, LinearMap.add_apply, LinearMap.id_apply, map_add] at hl
      have hl0 := congrArg (fun f ↦ f v) (hlcomp x)
      simp only [LinearMap.comp_apply] at hl0
      apply eq_of_sub_eq_zero
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
      rw [← sub_eq_zero.mpr hl, hl0]; abel
    · ext v
      have hr := h11.map_r x v
      simp only [deformOp_apply, one_smul, LinearMap.add_apply, LinearMap.id_apply, map_add] at hr
      have hr0 := congrArg (fun f ↦ f v) (hrcomp x)
      simp only [LinearMap.comp_apply] at hr0
      apply eq_of_sub_eq_zero
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply]
      rw [← sub_eq_zero.mpr hr, hr0]; abel
  · rintro ⟨hmul, hNy, htl, hlc, htr, hrc⟩ s t
    rw [isRepHom_iff]
    refine ⟨fun x y ↦ ?_, fun x v ↦ ⟨?_, ?_⟩⟩
    · simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, deformMul_apply,
        map_add, map_smul, smul_add, smul_smul]
      rw [hNy x y, hmul x y, smul_sub, smul_add]
      have hts : t * s = s * t := mul_comm t s
      rw [hts]; abel
    · have hl1 := congrArg (fun f ↦ f v) (htl x)
      have hl2 := congrArg (fun f ↦ f v) (hlc x)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hl1 hl2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, deformOp_apply,
        map_add, map_smul, smul_add, smul_smul]
      rw [← hl2, hl1, smul_sub, smul_add]
      have hts : t * s = s * t := mul_comm t s
      rw [hts]; abel
    · have hr1 := congrArg (fun f ↦ f v) (htr x)
      have hr2 := congrArg (fun f ↦ f v) (hrc x)
      simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply] at hr1 hr2
      simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.id_apply, deformOp_apply,
        map_add, map_smul, smul_add, smul_smul]
      rw [← hr2, hr1, smul_sub, smul_add]
      have hts : t * s = s * t := mul_comm t s
      rw [hts]; abel

end InfinitesimalDeformation

/-! ### 2. Nijenhuis Perm Algebras, Representations, and Semidirect Products -/

section NijenhuisPermAlg

variable {K g : Type*} [Field K] [AddCommGroup g] [Module K g]

/-- A linear map `N : g →ₗ[K] g` is a *Nijenhuis operator* on `(g, mul)` if
`mul (N x) (N y) + N (N (mul x y)) = N (mul (N x) y) + N (mul x (N y))` for all `x, y : g`. -/
def IsNijenhuisOp (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) : Prop :=
  ∀ x y : g, mul (N x) (N y) + N (N (mul x y)) = N (mul (N x) y) + N (mul x (N y))

/-- Definitional unfolding of `IsNijenhuisOp`. -/
theorem isNijenhuisOp_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) :
    IsNijenhuisOp mul N =
      (∀ x y : g, mul (N x) (N y) + N (N (mul x y)) = N (mul (N x) y) + N (mul x (N y))) := by
  rfl

/-- Equivalence characterization of `IsNijenhuisOp`. -/
@[simp, grind =]
theorem isNijenhuisOp_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g} :
    IsNijenhuisOp mul N ↔
      ∀ x y : g, mul (N x) (N y) + N (N (mul x y)) = N (mul (N x) y) + N (mul x (N y)) := by
  rfl

theorem isNijenhuisOp_zero (mul : g →ₗ[K] g →ₗ[K] g) :
    IsNijenhuisOp mul (0 : g →ₗ[K] g) := fun x y ↦ by simp

theorem isNijenhuisOp_id (mul : g →ₗ[K] g →ₗ[K] g) :
    IsNijenhuisOp mul (LinearMap.id : g →ₗ[K] g) := fun x y ↦ by simp

/-- A pair `(mul, N)` is a *Nijenhuis perm algebra* if `mul` is a perm multiplication and `N`
is a Nijenhuis operator on `(g, mul)`. -/
def IsNijenhuisPermAlg (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) : Prop :=
  LinearMap.IsPermMul mul ∧ IsNijenhuisOp mul N

/-- Definitional unfolding of `IsNijenhuisPermAlg`. -/
theorem isNijenhuisPermAlg_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) :
    IsNijenhuisPermAlg mul N = (LinearMap.IsPermMul mul ∧ IsNijenhuisOp mul N) := by rfl

/-- Equivalence characterization of `IsNijenhuisPermAlg`. -/
@[simp, grind =]
theorem isNijenhuisPermAlg_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g} :
    IsNijenhuisPermAlg mul N ↔ LinearMap.IsPermMul mul ∧ IsNijenhuisOp mul N := by rfl

theorem IsNijenhuisPermAlg.isPermMul {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (h : IsNijenhuisPermAlg mul N) : LinearMap.IsPermMul mul := h.1

theorem IsNijenhuisPermAlg.isNijenhuisOp {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (h : IsNijenhuisPermAlg mul N) : IsNijenhuisOp mul N := h.2

/-- The deformed multiplication `(x, y) ↦ mul (N x) y + mul x (N y) - N (mul x y)` induced by
a linear endomorphism `N`. -/
def nijenhuisDeformMul (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) : g →ₗ[K] g →ₗ[K] g :=
  LinearMap.mk₂ K (fun x y ↦ mul (N x) y + mul x (N y) - N (mul x y))
    (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
    (fun c x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
    (fun x y₁ y₂ ↦ by simp only [map_add]; abel)
    (fun c x y ↦ by simp only [map_smul, smul_add, smul_sub])

/-- Definitional unfolding of `nijenhuisDeformMul`. -/
theorem nijenhuisDeformMul_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) :
    nijenhuisDeformMul mul N =
      LinearMap.mk₂ K (fun x y : g ↦ mul (N x) y + mul x (N y) - N (mul x y))
        (fun x₁ x₂ y ↦ by simp only [map_add, LinearMap.add_apply]; abel)
        (fun c x y ↦ by simp only [map_smul, LinearMap.smul_apply, smul_add, smul_sub])
        (fun x y₁ y₂ ↦ by simp only [map_add]; abel)
        (fun c x y ↦ by simp only [map_smul, smul_add, smul_sub]) := by rfl

/-- Evaluation formula for `nijenhuisDeformMul`. -/
@[simp, grind =]
theorem nijenhuisDeformMul_apply (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) (x y : g) :
    nijenhuisDeformMul mul N x y = mul (N x) y + mul x (N y) - N (mul x y) := by rfl

/-- When `N` is a Nijenhuis operator for `mul`, `N` intertwines `nijenhuisDeformMul mul N`
with `mul`. -/
theorem map_nijenhuisDeformMul {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (hN : IsNijenhuisOp mul N) (x y : g) :
    N (nijenhuisDeformMul mul N x y) = mul (N x) (N y) := by
  simp only [nijenhuisDeformMul_apply, map_sub, map_add]
  exact sub_eq_of_eq_add (hN x y).symm

/-- The Nijenhuis deformed multiplication of a Nijenhuis perm algebra is again a perm
multiplication. -/
theorem isPermMul_nijenhuisDeformMul {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (hN : IsNijenhuisOp mul N) (hmul : LinearMap.IsPermMul mul) :
    LinearMap.IsPermMul (nijenhuisDeformMul mul N) := by
  rw [LinearMap.isPermMul_iff]
  have hExpr (x y z : g) :
      nijenhuisDeformMul mul N x (nijenhuisDeformMul mul N y z) =
        mul (N x) (mul (N y) z) + mul (N x) (mul y (N z)) + mul x (mul (N y) (N z)) +
          N (N (mul x (mul y z))) -
          N (mul (N x) (mul y z)) - N (mul x (mul (N y) z)) - N (mul x (mul y (N z))) := by
    apply eq_of_sub_eq_zero
    have hNx := hN x (mul y z)
    rw [nijenhuisDeformMul_apply, map_nijenhuisDeformMul hN, nijenhuisDeformMul_apply]
    simp only [map_add, map_sub]
    rw [← sub_eq_zero.mpr hNx.symm]; abel
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · rw [hExpr x y z]
    apply eq_of_sub_eq_zero
    have hNxy := hN (mul x y) z
    rw [nijenhuisDeformMul_apply, map_nijenhuisDeformMul hN, nijenhuisDeformMul_apply]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [← sub_eq_zero.mpr hNxy.symm, hmul.mul_assoc (N x) (N y) z, hmul.mul_assoc (N x) y (N z),
      hmul.mul_assoc x (N y) (N z), hmul.mul_assoc (N x) y z, hmul.mul_assoc x (N y) z,
      hmul.mul_assoc x y (N z), hmul.mul_assoc x y z]
    abel
  · rw [hExpr x y z, hExpr x z y, hmul.mul_right_comm (N x) (N y) z,
      hmul.mul_right_comm (N x) y (N z), hmul.mul_right_comm x (N y) (N z),
      hmul.mul_right_comm x y z, hmul.mul_right_comm (N x) y z,
      hmul.mul_right_comm x (N y) z, hmul.mul_right_comm x y (N z)]
    abel

/-- Every linear combination `deformMul s t mul (nijenhuisDeformMul mul N)` of a Nijenhuis
perm algebra and its deformed product is a perm multiplication. -/
theorem isPermMul_deformMul_nijenhuisDeformMul {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (hN : IsNijenhuisPermAlg mul N) (s t : K) :
    LinearMap.IsPermMul (deformMul s t mul (nijenhuisDeformMul mul N)) := by
  refine (isPermMul_deformMul_iff mul (nijenhuisDeformMul mul N)).mpr
    ⟨hN.isPermMul, isPermMul_nijenhuisDeformMul hN.isNijenhuisOp hN.isPermMul, fun x y z ↦ ?_⟩ s t
  have hL : mul (nijenhuisDeformMul mul N x y) z + nijenhuisDeformMul mul N (mul x y) z =
      mul (N x) (mul y z) + mul x (mul (N y) z) + mul x (mul y (N z)) -
        N (mul x (mul y z)) := by
    simp only [nijenhuisDeformMul_apply, map_add, map_sub, LinearMap.add_apply,
      LinearMap.sub_apply, hN.isPermMul.mul_assoc]
    abel
  have hR (a b c : g) :
      mul a (nijenhuisDeformMul mul N b c) + nijenhuisDeformMul mul N a (mul b c) =
        mul (N a) (mul b c) + mul a (mul (N b) c) + mul a (mul b (N c)) -
          N (mul a (mul b c)) := by
    simp only [nijenhuisDeformMul_apply, map_add, map_sub]; abel
  refine ⟨hL.trans (hR x y z).symm, ?_⟩
  rw [hR x y z, hR x z y, hN.isPermMul.mul_right_comm (N x) y z,
    hN.isPermMul.mul_right_comm x (N y) z, hN.isPermMul.mul_right_comm x y (N z),
    hN.isPermMul.mul_right_comm x y z]
  abel

end NijenhuisPermAlg

section NijenhuisRepDefs

variable {K g V V₁ V₂ V₃ : Type*} [Field K]
  [AddCommGroup g] [Module K g] [AddCommGroup V] [Module K V]
  [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
  [AddCommGroup V₃] [Module K V₃]

/-- A quadruple `(l, r, α)` on `V` is a *representation* of `(g, mul, N)` if `(l, r)` is a
perm-algebra representation of `(g, mul)` and `α : V →ₗ[K] V` satisfies the left and right
Nijenhuis module compatibility identities. -/
def IsNijenhuisRep (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) : Prop :=
  IsRep mul l r ∧
    (∀ x : g, ∀ v : V, l (N x) (α v) + α (α (l x v)) = α (l (N x) v) + α (l x (α v))) ∧
    (∀ x : g, ∀ v : V, r (N x) (α v) + α (α (r x v)) = α (r (N x) v) + α (r x (α v)))

/-- Definitional unfolding of `IsNijenhuisRep`. -/
theorem isNijenhuisRep_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) :
    IsNijenhuisRep mul N l r α =
      (IsRep mul l r ∧
        (∀ x : g, ∀ v : V, l (N x) (α v) + α (α (l x v)) = α (l (N x) v) + α (l x (α v))) ∧
        (∀ x : g, ∀ v : V, r (N x) (α v) + α (α (r x v)) = α (r (N x) v) + α (r x (α v)))) := by
  rfl

/-- Equivalence characterization of `IsNijenhuisRep`. -/
@[simp, grind =]
theorem isNijenhuisRep_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} :
    IsNijenhuisRep mul N l r α ↔
      IsRep mul l r ∧
        (∀ x : g, ∀ v : V, l (N x) (α v) + α (α (l x v)) = α (l (N x) v) + α (l x (α v))) ∧
        (∀ x : g, ∀ v : V, r (N x) (α v) + α (α (r x v)) = α (r (N x) v) + α (r x (α v))) := by
  rfl

theorem IsNijenhuisRep.isRep {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} (h : IsNijenhuisRep mul N l r α) :
    IsRep mul l r := h.1

theorem IsNijenhuisRep.l_nijenhuis {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} (h : IsNijenhuisRep mul N l r α)
    (x : g) (v : V) :
    l (N x) (α v) + α (α (l x v)) = α (l (N x) v) + α (l x (α v)) := h.2.1 x v

theorem IsNijenhuisRep.r_nijenhuis {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} (h : IsNijenhuisRep mul N l r α)
    (x : g) (v : V) :
    r (N x) (α v) + α (α (r x v)) = α (r (N x) v) + α (r x (α v)) := h.2.2 x v

/-- Deformed action `x ↦ f (N x) + f x ∘ₗ α - α ∘ₗ f x` induced by `(N, α)`. -/
def nijenhuisDeformOp (f : g →ₗ[K] Module.End K V) (N : g →ₗ[K] g) (α : V →ₗ[K] V) :
    g →ₗ[K] Module.End K V where
  toFun x := f (N x) + f x ∘ₗ α - α ∘ₗ f x
  map_add' x y := by
    ext v
    simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply]
    abel
  map_smul' c x := by
    ext v
    simp only [map_smul, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, RingHom.id_apply, smul_add, smul_sub]

/-- Definitional unfolding of `nijenhuisDeformOp`. -/
theorem nijenhuisDeformOp_def (f : g →ₗ[K] Module.End K V) (N : g →ₗ[K] g) (α : V →ₗ[K] V) :
    nijenhuisDeformOp f N α =
      { toFun := fun x ↦ f (N x) + f x ∘ₗ α - α ∘ₗ f x
        map_add' := fun x y ↦ by
          ext v; simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.comp_apply]; abel
        map_smul' := fun c x ↦ by
          ext v; simp only [map_smul, LinearMap.add_apply, LinearMap.sub_apply,
            LinearMap.smul_apply, LinearMap.comp_apply, RingHom.id_apply, smul_add,
            smul_sub] } := by
  rfl

/-- Evaluation formula for `nijenhuisDeformOp`. -/
@[simp, grind =]
theorem nijenhuisDeformOp_apply (f : g →ₗ[K] Module.End K V) (N : g →ₗ[K] g) (α : V →ₗ[K] V)
    (x : g) (v : V) :
    nijenhuisDeformOp f N α x v = f (N x) v + f x (α v) - α (f x v) := by
  rfl

/-- A linear map `f : V₁ →ₗ[K] V₂` is a *homomorphism of Nijenhuis representations* if it
intertwines both actions and the endomorphisms `α₁, α₂`. -/
def IsNijenhuisRepHom (l₁ r₁ : g →ₗ[K] Module.End K V₁) (α₁ : V₁ →ₗ[K] V₁)
    (l₂ r₂ : g →ₗ[K] Module.End K V₂) (α₂ : V₂ →ₗ[K] V₂) (f : V₁ →ₗ[K] V₂) : Prop :=
  (∀ x : g, ∀ u : V₁, f (l₁ x u) = l₂ x (f u) ∧ f (r₁ x u) = r₂ x (f u)) ∧
    ∀ u : V₁, f (α₁ u) = α₂ (f u)

/-- Definitional unfolding of `IsNijenhuisRepHom`. -/
theorem isNijenhuisRepHom_def (l₁ r₁ : g →ₗ[K] Module.End K V₁) (α₁ : V₁ →ₗ[K] V₁)
    (l₂ r₂ : g →ₗ[K] Module.End K V₂) (α₂ : V₂ →ₗ[K] V₂) (f : V₁ →ₗ[K] V₂) :
    IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f =
      ((∀ x : g, ∀ u : V₁, f (l₁ x u) = l₂ x (f u) ∧ f (r₁ x u) = r₂ x (f u)) ∧
        ∀ u : V₁, f (α₁ u) = α₂ (f u)) := by rfl

/-- Equivalence characterization of `IsNijenhuisRepHom`. -/
@[simp, grind =]
theorem isNijenhuisRepHom_iff {l₁ r₁ : g →ₗ[K] Module.End K V₁} {α₁ : V₁ →ₗ[K] V₁}
    {l₂ r₂ : g →ₗ[K] Module.End K V₂} {α₂ : V₂ →ₗ[K] V₂} {f : V₁ →ₗ[K] V₂} :
    IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f ↔
      (∀ x : g, ∀ u : V₁, f (l₁ x u) = l₂ x (f u) ∧ f (r₁ x u) = r₂ x (f u)) ∧
        ∀ u : V₁, f (α₁ u) = α₂ (f u) := by rfl

section
variable {l₁ r₁ : g →ₗ[K] Module.End K V₁} {α₁ : V₁ →ₗ[K] V₁}
  {l₂ r₂ : g →ₗ[K] Module.End K V₂} {α₂ : V₂ →ₗ[K] V₂}
  {l₃ r₃ : g →ₗ[K] Module.End K V₃} {α₃ : V₃ →ₗ[K] V₃} {f : V₁ →ₗ[K] V₂}

theorem IsNijenhuisRepHom.map_l (h : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f) (x : g) (u : V₁) :
    f (l₁ x u) = l₂ x (f u) := (h.1 x u).1

theorem IsNijenhuisRepHom.map_r (h : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f) (x : g) (u : V₁) :
    f (r₁ x u) = r₂ x (f u) := (h.1 x u).2

theorem IsNijenhuisRepHom.map_alpha (h : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f) (u : V₁) :
    f (α₁ u) = α₂ (f u) := h.2 u

theorem IsNijenhuisRepHom.isRepHom (h : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f)
    (mul : g →ₗ[K] g →ₗ[K] g) : IsRepHom mul l₁ r₁ mul l₂ r₂ LinearMap.id f :=
  isRepHom_iff.mpr ⟨fun _ _ ↦ rfl, h.1⟩

theorem IsNijenhuisRepHom.id (l₁ r₁ : g →ₗ[K] Module.End K V₁) (α₁ : V₁ →ₗ[K] V₁) :
    IsNijenhuisRepHom l₁ r₁ α₁ l₁ r₁ α₁ LinearMap.id :=
  ⟨fun _ _ ↦ ⟨rfl, rfl⟩, fun _ ↦ rfl⟩

theorem IsNijenhuisRepHom.comp {f₂ : V₂ →ₗ[K] V₃}
    (h₂ : IsNijenhuisRepHom l₂ r₂ α₂ l₃ r₃ α₃ f₂) (h₁ : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f) :
    IsNijenhuisRepHom l₁ r₁ α₁ l₃ r₃ α₃ (f₂.comp f) :=
  ⟨fun x u ↦ ⟨by simp only [LinearMap.comp_apply, h₁.map_l, h₂.map_l],
    by simp only [LinearMap.comp_apply, h₁.map_r, h₂.map_r]⟩,
   fun u ↦ by simp only [LinearMap.comp_apply, h₁.map_alpha, h₂.map_alpha]⟩

theorem IsNijenhuisRepHom.isNijenhuisRep_of_injective {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (h : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f) (hf : Function.Injective f)
    (h₂ : IsNijenhuisRep mul N l₂ r₂ α₂) : IsNijenhuisRep mul N l₁ r₁ α₁ := by
  refine ⟨(h.isRepHom mul).isRep_of_injective hf h₂.isRep, fun x u ↦ hf ?_, fun x u ↦ hf ?_⟩
  · simp only [map_add, h.map_l, h.map_alpha, h₂.l_nijenhuis]
  · simp only [map_add, h.map_r, h.map_alpha, h₂.r_nijenhuis]

theorem IsNijenhuisRepHom.isNijenhuisRep_of_surjective {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (h : IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f) (hf : Function.Surjective f)
    (h₁ : IsNijenhuisRep mul N l₁ r₁ α₁) : IsNijenhuisRep mul N l₂ r₂ α₂ := by
  refine ⟨(h.isRepHom mul).isRep_of_surjective Function.surjective_id hf h₁.isRep,
    fun x v' ↦ ?_, fun x v' ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := hf v'
    simp only [← h.map_alpha, ← h.map_l, ← map_add, h₁.l_nijenhuis]
  · obtain ⟨u, rfl⟩ := hf v'
    simp only [← h.map_alpha, ← h.map_r, ← map_add, h₁.r_nijenhuis]

end

/-- Equivalence of Nijenhuis representations along a linear isomorphism `f : V₁ ≃ₗ[K] V₂`. -/
def IsNijenhuisRepEquiv (l₁ r₁ : g →ₗ[K] Module.End K V₁) (α₁ : V₁ →ₗ[K] V₁)
    (l₂ r₂ : g →ₗ[K] Module.End K V₂) (α₂ : V₂ →ₗ[K] V₂) (f : V₁ ≃ₗ[K] V₂) : Prop :=
  IsRepEquiv l₁ r₁ l₂ r₂ f ∧ ∀ u : V₁, f (α₁ u) = α₂ (f u)

/-- Definitional unfolding of `IsNijenhuisRepEquiv`. -/
theorem isNijenhuisRepEquiv_def (l₁ r₁ : g →ₗ[K] Module.End K V₁) (α₁ : V₁ →ₗ[K] V₁)
    (l₂ r₂ : g →ₗ[K] Module.End K V₂) (α₂ : V₂ →ₗ[K] V₂) (f : V₁ ≃ₗ[K] V₂) :
    IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f =
      (IsRepEquiv l₁ r₁ l₂ r₂ f ∧ ∀ u : V₁, f (α₁ u) = α₂ (f u)) := by rfl

/-- Equivalence characterization of `IsNijenhuisRepEquiv`. -/
@[simp, grind =]
theorem isNijenhuisRepEquiv_iff {l₁ r₁ : g →ₗ[K] Module.End K V₁} {α₁ : V₁ →ₗ[K] V₁}
    {l₂ r₂ : g →ₗ[K] Module.End K V₂} {α₂ : V₂ →ₗ[K] V₂} {f : V₁ ≃ₗ[K] V₂} :
    IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f ↔
      IsRepEquiv l₁ r₁ l₂ r₂ f ∧ ∀ u : V₁, f (α₁ u) = α₂ (f u) := by rfl

section
variable {l₁ r₁ : g →ₗ[K] Module.End K V₁} {α₁ : V₁ →ₗ[K] V₁}
  {l₂ r₂ : g →ₗ[K] Module.End K V₂} {α₂ : V₂ →ₗ[K] V₂}
  {l₃ r₃ : g →ₗ[K] Module.End K V₃} {α₃ : V₃ →ₗ[K] V₃} {f : V₁ ≃ₗ[K] V₂}

theorem IsNijenhuisRepEquiv.isRepEquiv (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f) :
    IsRepEquiv l₁ r₁ l₂ r₂ f := h.1

theorem IsNijenhuisRepEquiv.map_l (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f) (x : g) (u : V₁) :
    f (l₁ x u) = l₂ x (f u) := h.1.map_l x u

theorem IsNijenhuisRepEquiv.map_r (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f) (x : g) (u : V₁) :
    f (r₁ x u) = r₂ x (f u) := h.1.map_r x u

theorem IsNijenhuisRepEquiv.map_alpha (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f) (u : V₁) :
    f (α₁ u) = α₂ (f u) := h.2 u

theorem IsNijenhuisRepEquiv.refl (l₁ r₁ : g →ₗ[K] Module.End K V₁) (α₁ : V₁ →ₗ[K] V₁) :
    IsNijenhuisRepEquiv l₁ r₁ α₁ l₁ r₁ α₁ (LinearEquiv.refl K V₁) :=
  ⟨IsRepEquiv.refl l₁ r₁, fun _ ↦ rfl⟩

theorem IsNijenhuisRepEquiv.symm (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f) :
    IsNijenhuisRepEquiv l₂ r₂ α₂ l₁ r₁ α₁ f.symm :=
  ⟨h.isRepEquiv.symm, fun v' ↦ f.injective (by simp only [LinearEquiv.apply_symm_apply,
    h.map_alpha])⟩

theorem IsNijenhuisRepEquiv.trans {e : V₂ ≃ₗ[K] V₃}
    (h₁ : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f)
    (h₂ : IsNijenhuisRepEquiv l₂ r₂ α₂ l₃ r₃ α₃ e) :
    IsNijenhuisRepEquiv l₁ r₁ α₁ l₃ r₃ α₃ (f.trans e) :=
  ⟨h₁.isRepEquiv.trans h₂.isRepEquiv,
   fun u ↦ by simp only [LinearEquiv.trans_apply, h₁.map_alpha, h₂.map_alpha]⟩

theorem IsNijenhuisRepEquiv.isNijenhuisRepHom (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f) :
    IsNijenhuisRepHom l₁ r₁ α₁ l₂ r₂ α₂ f.toLinearMap :=
  ⟨isRepEquiv_iff.mp h.1, h.2⟩

theorem IsNijenhuisRepEquiv.isNijenhuisRep_iff (h : IsNijenhuisRepEquiv l₁ r₁ α₁ l₂ r₂ α₂ f)
    (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g) :
    IsNijenhuisRep mul N l₁ r₁ α₁ ↔ IsNijenhuisRep mul N l₂ r₂ α₂ :=
  ⟨fun h₁ ↦ h.isNijenhuisRepHom.isNijenhuisRep_of_surjective f.surjective h₁,
   fun h₂ ↦ h.isNijenhuisRepHom.isNijenhuisRep_of_injective f.injective h₂⟩

end

/-- **Adjoint representation**: any Nijenhuis perm algebra `(g, mul, N)` acts on itself via
`(leftMul mul, rightMul mul, N)`. -/
theorem isNijenhuisRep_adjoint {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (h : IsNijenhuisPermAlg mul N) :
    IsNijenhuisRep mul N (leftMul mul) (rightMul mul) N := by
  refine ⟨isRep_adjoint h.isPermMul, fun x v ↦ ?_, fun x v ↦ ?_⟩
  · simpa only [leftMul_apply] using h.isNijenhuisOp x v
  · simpa only [rightMul_apply, add_comm] using h.isNijenhuisOp v x

/-- Direct-sum endomorphism `(x, u) ↦ (N x, α u)` on `g × V`. -/
def prodEnd (N : g →ₗ[K] g) (α : V →ₗ[K] V) : (g × V) →ₗ[K] (g × V) :=
  LinearMap.prodMap N α

/-- Definitional unfolding of `prodEnd`. -/
theorem prodEnd_def (N : g →ₗ[K] g) (α : V →ₗ[K] V) :
    prodEnd N α = LinearMap.prodMap N α := by rfl

/-- Evaluation formula for `prodEnd`. -/
@[simp, grind =]
theorem prodEnd_apply (N : g →ₗ[K] g) (α : V →ₗ[K] V) (p : g × V) :
    prodEnd N α p = (N p.1, α p.2) := by rfl

/-- Characterization of when `prodEnd N α` is a Nijenhuis operator for `semidirectMul mul l r`. -/
theorem isNijenhuisOp_semidirectMul_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (hN : IsNijenhuisOp mul N) (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) :
    IsNijenhuisOp (semidirectMul mul l r) (prodEnd N α) ↔
      (∀ x : g, ∀ v : V, l (N x) (α v) + α (α (l x v)) = α (l (N x) v) + α (l x (α v))) ∧
      (∀ x : g, ∀ v : V, r (N x) (α v) + α (α (r x v)) = α (r (N x) v) + α (r x (α v))) := by
  constructor
  · intro h
    refine ⟨fun x v ↦ ?_, fun x v ↦ ?_⟩
    · have hp := congrArg Prod.snd (h (x, 0) (0, v))
      simpa only [prodEnd_apply, semidirectMul_apply, Prod.snd_add, map_zero, add_zero,
        zero_add] using hp
    · have hp := congrArg Prod.snd (h (0, v) (x, 0))
      simpa only [prodEnd_apply, semidirectMul_apply, Prod.snd_add, map_zero, add_zero,
        zero_add, add_comm] using hp
  · rintro ⟨hL, hR⟩ p q
    ext
    · simp only [prodEnd_apply, semidirectMul_apply, Prod.fst_add]
      exact hN p.1 q.1
    · simp only [prodEnd_apply, semidirectMul_apply, map_add, Prod.snd_add]
      have h12 := congrArg₂ (· + ·) (hL p.1 q.2) (hR q.1 p.2)
      apply eq_of_sub_eq_zero
      rw [← sub_eq_zero.mpr h12]; abel

/-- **Semidirect product characterization**: for a Nijenhuis perm algebra `(g, mul, N)`,
`(semidirectMul mul l r, prodEnd N α)` is a Nijenhuis perm algebra iff `(l, r, α)` is a
Nijenhuis representation of `(g, mul, N)`. -/
theorem isNijenhuisPermAlg_semidirect_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (hN : IsNijenhuisPermAlg mul N) (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) :
    IsNijenhuisPermAlg (semidirectMul mul l r) (prodEnd N α) ↔ IsNijenhuisRep mul N l r α := by
  rw [isNijenhuisPermAlg_iff, isPermMul_semidirectMul_iff hN.isPermMul l r,
    isNijenhuisOp_semidirectMul_iff hN.isNijenhuisOp l r α, isNijenhuisRep_iff]

/-- The deformed semidirect product multiplication equals the semidirect product of the deformed
multiplication and deformed actions. -/
theorem nijenhuisDeformMul_semidirectMul (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (α : V →ₗ[K] V) :
    nijenhuisDeformMul (semidirectMul mul l r) (prodEnd N α) =
      semidirectMul (nijenhuisDeformMul mul N) (nijenhuisDeformOp l N α)
        (nijenhuisDeformOp r N α) := by
  apply LinearMap.ext; intro p; apply LinearMap.ext; intro q; ext
  · simp only [nijenhuisDeformMul_apply, semidirectMul_apply, prodEnd_apply, Prod.fst_sub,
      Prod.fst_add]
  · simp only [nijenhuisDeformMul_apply, semidirectMul_apply, prodEnd_apply,
      nijenhuisDeformOp_apply, map_add, Prod.snd_sub, Prod.snd_add]
    abel

/-- A Nijenhuis representation induces a representation of the Nijenhuis deformed perm algebra.
-/
theorem IsNijenhuisRep.isRep_deform {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {α : V →ₗ[K] V} (hN : IsNijenhuisPermAlg mul N)
    (hRep : IsNijenhuisRep mul N l r α) :
    IsRep (nijenhuisDeformMul mul N) (nijenhuisDeformOp l N α) (nijenhuisDeformOp r N α) := by
  have hSemi := (isNijenhuisPermAlg_semidirect_iff hN l r α).mpr hRep
  have hDef := isPermMul_nijenhuisDeformMul hSemi.isNijenhuisOp hSemi.isPermMul
  rw [nijenhuisDeformMul_semidirectMul] at hDef
  exact (isPermMul_semidirectMul_iff (isPermMul_nijenhuisDeformMul hN.isNijenhuisOp hN.isPermMul)
    (nijenhuisDeformOp l N α) (nijenhuisDeformOp r N α)).mp hDef

end NijenhuisRepDefs

/-! ### 3. Dual Representations and Admissible Operators -/

section DualAndAdmissible

variable {K g V : Type*} [Field K] [AddCommGroup g] [Module K g] [AddCommGroup V] [Module K V]

/-- **Dual Nijenhuis representation**: for a perm-algebra representation `(l, r)` on `V` and
`β : V →ₗ[K] V`, `(dualAction r - dualAction l, dualAction r, β.dualMap)` is a Nijenhuis
representation of `(g, mul, N)` iff the two admissibility equations hold on `(V, l, r)`. -/
theorem isNijenhuisRep_dual_iff_eqs (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    {l r : g →ₗ[K] Module.End K V} (hRep : IsRep mul l r) (β : V →ₗ[K] V) :
    IsNijenhuisRep mul N (dualAction (r - l)) (dualAction r) β.dualMap ↔
      (∀ x : g, ∀ u : V, β (l (N x) u) + l x (β (β u)) - l (N x) (β u) - β (l x (β u)) = 0) ∧
      (∀ x : g, ∀ u : V, β (r (N x) u) + r x (β (β u)) - r (N x) (β u) - β (r x (β u)) = 0) := by
  have hEval : Function.Injective (Module.Dual.eval K V) :=
    (Module.Free.chooseBasis K V).eval_injective
  have hDualL (x : g) (ξ : Module.Dual K V) (v : V) :
      (dualAction (r - l) (N x) (β.dualMap ξ) +
          β.dualMap (β.dualMap (dualAction (r - l) x ξ)) -
          (β.dualMap (dualAction (r - l) (N x) ξ) +
            β.dualMap (dualAction (r - l) x (β.dualMap ξ)))) v =
        ξ (β (r (N x) v) + r x (β (β v)) - r (N x) (β v) - β (r x (β v))) -
          ξ (β (l (N x) v) + l x (β (β v)) - l (N x) (β v) - β (l x (β v))) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply,
      LinearMap.dualMap_apply, map_add, map_sub]
    abel
  have hDualR (x : g) (ξ : Module.Dual K V) (v : V) :
      (dualAction r (N x) (β.dualMap ξ) + β.dualMap (β.dualMap (dualAction r x ξ)) -
          (β.dualMap (dualAction r (N x) ξ) + β.dualMap (dualAction r x (β.dualMap ξ)))) v =
        ξ (β (r (N x) v) + r x (β (β v)) - r (N x) (β v) - β (r x (β v))) := by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, dualAction_apply,
      LinearMap.dualMap_apply, map_add, map_sub]
    abel
  constructor
  · intro hd
    have hR : ∀ x : g, ∀ u : V,
        β (r (N x) u) + r x (β (β u)) - r (N x) (β u) - β (r x (β u)) = 0 := fun x u ↦ hEval <| by
      ext ξ
      have heq := DFunLike.congr_fun (sub_eq_zero.mpr (hd.r_nijenhuis x ξ)) u
      have hv := (hDualR x ξ u).symm.trans heq
      simpa only [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply] using hv
    refine ⟨fun x u ↦ hEval <| by
      ext ξ
      have heq := DFunLike.congr_fun (sub_eq_zero.mpr (hd.l_nijenhuis x ξ)) u
      have hv := (hDualL x ξ u).symm.trans heq
      rw [hR x u, map_zero, zero_sub, LinearMap.zero_apply, neg_eq_zero] at hv
      simp only [Module.Dual.eval_apply, map_zero, LinearMap.zero_apply]; exact hv, hR⟩
  · rintro ⟨hL, hR⟩
    refine ⟨by rw [dualAction_sub]; exact isRep_dual_of_isRep hRep, fun x ξ ↦ ?_, fun x ξ ↦ ?_⟩
    · apply eq_of_sub_eq_zero; ext v
      rw [LinearMap.zero_apply, hDualL x ξ v, hR x v, hL x v, map_zero, sub_self]
    · apply eq_of_sub_eq_zero; ext v
      rw [LinearMap.zero_apply, hDualR x ξ v, hR x v, map_zero]

/-- A linear map `β : V →ₗ[K] V` is *admissible* to `(g, mul, N)` on `(V, l, r)` if it
satisfies the two dual-Nijenhuis compatibility equations. -/
def IsAdmissibleOn (_mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (β : V →ₗ[K] V) : Prop :=
  (∀ x : g, ∀ u : V, β (l (N x) u) + l x (β (β u)) - l (N x) (β u) - β (l x (β u)) = 0) ∧
    (∀ x : g, ∀ u : V, β (r (N x) u) + r x (β (β u)) - r (N x) (β u) - β (r x (β u)) = 0)

/-- Definitional unfolding of `IsAdmissibleOn`. -/
theorem isAdmissibleOn_def (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    (l r : g →ₗ[K] Module.End K V) (β : V →ₗ[K] V) :
    IsAdmissibleOn mul N l r β =
      ((∀ x : g, ∀ u : V, β (l (N x) u) + l x (β (β u)) - l (N x) (β u) - β (l x (β u)) = 0) ∧
        (∀ x : g, ∀ u : V, β (r (N x) u) + r x (β (β u)) - r (N x) (β u) - β (r x (β u)) = 0)) :=
  by rfl

/-- Equivalence characterization of `IsAdmissibleOn`. -/
@[simp, grind =]
theorem isAdmissibleOn_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    {l r : g →ₗ[K] Module.End K V} {β : V →ₗ[K] V} :
    IsAdmissibleOn mul N l r β ↔
      (∀ x : g, ∀ u : V, β (l (N x) u) + l x (β (β u)) - l (N x) (β u) - β (l x (β u)) = 0) ∧
        (∀ x : g, ∀ u : V, β (r (N x) u) + r x (β (β u)) - r (N x) (β u) - β (r x (β u)) = 0) :=
  by rfl

/-- Characterization of dual Nijenhuis representations in terms of `IsAdmissibleOn`. -/
theorem isNijenhuisRep_dual_iff (mul : g →ₗ[K] g →ₗ[K] g) (N : g →ₗ[K] g)
    {l r : g →ₗ[K] Module.End K V} (hRep : IsRep mul l r) (β : V →ₗ[K] V) :
    IsNijenhuisRep mul N (dualAction (r - l)) (dualAction r) β.dualMap ↔
      IsAdmissibleOn mul N l r β :=
  isNijenhuisRep_dual_iff_eqs mul N hRep β

/-- A linear map `S : g →ₗ[K] g` is *admissible* to `(g, mul, N)` if it is admissible on the
adjoint representation `(leftMul mul, rightMul mul)`. -/
def IsAdmissible (mul : g →ₗ[K] g →ₗ[K] g) (N S : g →ₗ[K] g) : Prop :=
  IsAdmissibleOn mul N (leftMul mul) (rightMul mul) S

/-- Definitional unfolding of `IsAdmissible`. -/
theorem isAdmissible_def (mul : g →ₗ[K] g →ₗ[K] g) (N S : g →ₗ[K] g) :
    IsAdmissible mul N S = IsAdmissibleOn mul N (leftMul mul) (rightMul mul) S := by rfl

/-- Explicit characterization of `IsAdmissible` in terms of `mul`, `N`, and `S`. -/
@[simp, grind =]
theorem isAdmissible_iff {mul : g →ₗ[K] g →ₗ[K] g} {N S : g →ₗ[K] g} :
    IsAdmissible mul N S ↔
      (∀ x y : g, S (mul (N x) y) + mul x (S (S y)) - mul (N x) (S y) - S (mul x (S y)) = 0) ∧
      (∀ x y : g, S (mul x (N y)) + mul (S (S x)) y - mul (S x) (N y) - S (mul (S x) y) = 0) := by
  simp only [isAdmissible_def, isAdmissibleOn_iff, leftMul_apply, rightMul_apply]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun x y ↦ h2 y x⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, fun x y ↦ h2 y x⟩⟩

/-- Admissibility of `S` to a Nijenhuis perm algebra `(g, mul, N)` is equivalent to the dual
coadjoint action with `S.dualMap` forming a Nijenhuis representation of `(g, mul, N)`. -/
theorem isNijenhuisRep_coadjoint_iff {mul : g →ₗ[K] g →ₗ[K] g} {N : g →ₗ[K] g}
    (hN : IsNijenhuisPermAlg mul N) (S : g →ₗ[K] g) :
    IsAdmissible mul N S ↔
      IsNijenhuisRep mul N (dualAction (rightMul mul - leftMul mul))
        (dualAction (rightMul mul)) S.dualMap :=
  (isNijenhuisRep_dual_iff mul N (isRep_adjoint hN.isPermMul) S).symm

end DualAndAdmissible

/-! ### 4. Non-Vacuity Witness -/

section Witness

/-- Upper-triangular endomorphism `(x₁, x₂) ↦ (a * x₁, b * x₁ + c * x₂)` on `K × K`. -/
def upperTriEnd {K : Type*} [CommRing K] (a b c : K) : (K × K) →ₗ[K] (K × K) where
  toFun p := (a * p.1, b * p.1 + c * p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' r p := by ext <;> simp [smul_eq_mul] <;> ring

/-- Definitional unfolding of `upperTriEnd`. -/
theorem upperTriEnd_def {K : Type*} [CommRing K] (a b c : K) :
    upperTriEnd a b c =
      { toFun := fun p : K × K ↦ (a * p.1, b * p.1 + c * p.2)
        map_add' := fun p q ↦ by ext <;> simp <;> ring
        map_smul' := fun r p ↦ by ext <;> simp [smul_eq_mul] <;> ring } := by rfl

/-- Evaluation formula for `upperTriEnd`. -/
@[simp, grind =]
theorem upperTriEnd_apply {K : Type*} [CommRing K] (a b c : K) (p : K × K) :
    upperTriEnd a b c p = (a * p.1, b * p.1 + c * p.2) := by rfl

/-- On `(K × K, rightProjPermMul K)`, every `upperTriEnd a b c` is a Nijenhuis operator. -/
theorem isNijenhuisPermAlg_rightProjPermMul_upperTriEnd {K : Type*} [Field K] (a b c : K) :
    IsNijenhuisPermAlg (rightProjPermMul K) (upperTriEnd a b c) := by
  refine ⟨isPermMul_rightProjPermMul K, fun x y ↦ ?_⟩
  ext <;> simp only [Prod.fst_add, Prod.snd_add, rightProjPermMul_apply,
    upperTriEnd_apply] <;> ring

/-- Over `ℚ × ℚ` with `rightProjPermMul ℚ`, there exist nontrivial distinct operators `N` and `S`
such that `(rightProjPermMul ℚ, N)` is a Nijenhuis perm algebra, `S` is admissible to it, and the
coadjoint dual representation with `S.dualMap` is a Nijenhuis representation. -/
theorem rightProj_admissible_witness :
    let m := rightProjPermMul ℚ
    let N := upperTriEnd (1 : ℚ) 1 1
    let S := upperTriEnd (1 : ℚ) 2 1
    m ≠ 0 ∧ N ≠ 0 ∧ N ≠ LinearMap.id ∧ S ≠ 0 ∧ S ≠ LinearMap.id ∧ N ≠ S ∧
      IsNijenhuisPermAlg m N ∧ IsAdmissible m N S ∧
        IsNijenhuisRep m N (dualAction (rightMul m - leftMul m))
          (dualAction (rightMul m)) S.dualMap := by
  intro m N S
  have hm : m ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun fn ↦ fn (1, 0) (1, 0)) h
    simp only [m, rightProjPermMul_apply, LinearMap.zero_apply, mul_one] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  have hN0 : N ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (1, 0)) h
    simp only [N, upperTriEnd_apply, LinearMap.zero_apply, one_mul] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  have hNid : N ≠ LinearMap.id := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (1, 0)) h
    simp only [N, upperTriEnd_apply, LinearMap.id_apply, one_mul, mul_zero, add_zero] at h1
    exact one_ne_zero (congrArg Prod.snd h1)
  have hS0 : S ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (1, 0)) h
    simp only [S, upperTriEnd_apply, LinearMap.zero_apply, one_mul] at h1
    exact one_ne_zero (congrArg Prod.fst h1)
  have hSid : S ≠ LinearMap.id := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (1, 0)) h
    simp only [S, upperTriEnd_apply, LinearMap.id_apply, one_mul, mul_zero, add_zero] at h1
    norm_num at h1
  have hNS : N ≠ S := fun h ↦ by
    have h1 := congrArg (fun f ↦ f (1, 0)) h
    simp only [N, S, upperTriEnd_apply, one_mul, mul_zero, add_zero] at h1
    norm_num at h1
  have hNP : IsNijenhuisPermAlg m N := isNijenhuisPermAlg_rightProjPermMul_upperTriEnd 1 1 1
  have hAdm : IsAdmissible m N S := by
    rw [isAdmissible_iff]
    refine ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩ <;> ext <;>
      simp only [m, N, S, rightProjPermMul_apply, upperTriEnd_apply, Prod.fst_sub, Prod.fst_add,
        Prod.snd_sub, Prod.snd_add, Prod.fst_zero, Prod.snd_zero] <;> ring
  exact ⟨hm, hN0, hNid, hS0, hSid, hNS, hNP, hAdm, (isNijenhuisRep_coadjoint_iff hNP S).mp hAdm⟩

end Witness

end Papers.arxiv_2410_07496

end

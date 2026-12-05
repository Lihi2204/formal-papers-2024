module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sally Andria, Jacqueline Rojas, and
Wállace Mangueira, "Maximal number of Skew lines on Fermat Surfaces", arXiv:2403.15666 (v1),
https://arxiv.org/abs/2403.15666v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See Papers/arxiv-2403.15666/README.md.
-/
public import PaperLib.AlgebraicGeometry.ProjectiveSpace.HypersurfaceSplit

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Fermat Surfaces, Line Families, and Skew-Line Invariants

Foundational definitions and algebraic-combinatorial infrastructure for lines and pairwise disjoint
(skew) line families on the complex projective Fermat surface `F_d ⊆ ℙ³(ℂ)` cut out by
`x^d - y^d - z^d + w^d = 0`, following Sally Andria, Jacqueline Rojas, and Wállace Mangueira,
*Maximal number of Skew lines on Fermat Surfaces* (`arXiv:2403.15666v1`).

## Main declarations

- **Projective lines in `ℙ ℂ (Fin 4 → ℂ)`**: `IsProjectiveLine`, `projectiveSubspace_coe_injective`,
  `projectivization_coe_eq_iff`, `disjoint_projectivization_iff`,
  `nonempty_inter_projectivization_iff`, `IsProjectiveLine.nonempty`,
  `isProjectiveLine_projectivization_range`, `refLineXYSubmodule`, `refLineXY`,
  `isProjectiveLine_refLineXY`.
- **Fermat surface `F_d` and line locus `Φ(F_d)`**: `fermatSurfacePoly`,
  `isHomogeneous_fermatSurfacePoly`, `isSmoothHypersurfaceForm_fermatSurfacePoly`, `fermatSurface`,
  `projectivization_subset_fermatSurface_iff`, `fermatLines`, `not_refLineXY_mem_fermatLines`.
- **Explicit lines `L^s_{k,i}`, families `L^s`, and columns `L^s_k`**: `fermatLine0Submodule`,
  `fermatLine1Submodule`, `fermatLine2Submodule`, `fermatLine0`, `fermatLine1`, `fermatLine2`,
  `fermatLine`, `isProjectiveLine_fermatLine`, `fermatLine_mod`, `fermatLine_mem_fermatLines`,
  `fermatFamily0`, `fermatFamily1`, `fermatFamily2`, `fermatFamily`, `fermatColumn`,
  `fermatFamily_eq_iUnion_fermatColumn`, `fermatLine0_injective`, `fermatLine1_injective`,
  `fermatLine2_injective`, `fermatLine_injective`, `ncard_fermatFamily0`, `ncard_fermatFamily1`,
  `ncard_fermatFamily2`, `ncard_fermatFamily`, `ncard_fermatColumn`,
  `exists_isPrimitiveRoot_complex`, `exists_pow_eq_neg_one_complex`.
- **Skew-line families and maximal skew-line cardinality `s(X)`**: `IsSkewFamily`, `IsSkewFamilyIn`,
  `skewCardSet`, `maxSkewCard`, `fermatMaxSkew`, `zero_mem_skewCardSet`, `skewCardSet_nonempty`,
  `bddAbove_skewCardSet_of_finite`, `isGreatest_maxSkewCard_of_finite`,
  `le_maxSkewCard_of_isSkewFamilyIn`, `maxSkewCard_le_iff_of_finite`,
  `maxSkewCard_eq_iff_of_finite`, `maxSkewCard_mono_of_finite`, `maxSkewCard_union_le_of_finite`.
- **Modular remainder map `r_d`, index maps `ψ_d`, `φ_{d,±}`, diagonals, and pair extraction**:
  `modRem`, `coe_modRem_modEq`, `modRem_eq_iff_modEq`, `val_modRem_eq_zmod_val`, `finEquivZMod`,
  `psiMap`, `phiPlusMap`, `phiMinusMap`, `phiRevMinusMap`, `diagFamily12`, `diagFamily0Plus`,
  `diagFamily0Minus`, `linePairs`, `card_linePairs_eq_ncard_inter`,
  `card_linePairs_eq_ncard_of_subset`.

## Source correspondence

- Section 1 (`Lines on Fermat surfaces`, equation `\label{retasL0L1L2}` and proof of
  `\label{prop:3d2lines}`): `IsProjectiveLine`, `refLineXY`, `fermatSurfacePoly`, `fermatSurface`,
  `fermatLines`, `not_refLineXY_mem_fermatLines`, `fermatLine0`, `fermatLine1`, `fermatLine2`,
  `fermatLine`, `fermatFamily0`, `fermatFamily1`, `fermatFamily2`, `fermatFamily`,
  `ncard_fermatFamily0`, `ncard_fermatFamily1`, `ncard_fermatFamily2`, `ncard_fermatFamily`.
- Section 2 (`Characterizing sets of skew lines on F_d`, `\label{PropPsiPhis}`, and Section 2.0.1
  remarks on columns `\mathcal{L}^s_k` and pair identification): `IsSkewFamily`, `IsSkewFamilyIn`,
  `skewCardSet`, `maxSkewCard`, `fermatMaxSkew`, `fermatColumn`, `modRem`, `psiMap`, `phiPlusMap`,
  `phiMinusMap`, `phiRevMinusMap`, `diagFamily12`, `diagFamily0Plus`, `diagFamily0Minus`,
  `linePairs`, `card_linePairs_eq_ncard_inter`.
-/

public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2403_15666

/-! ### Part 1: Projective lines in `ℙ ℂ (Fin 4 → ℂ)` and the reference line `Z(x, y)` -/

section ProjectiveLines

/-- A subset `ℓ ⊆ ℙ ℂ (Fin 4 → ℂ)` is a projective line if it is the projectivization of a
two-dimensional `ℂ`-linear subspace of `Fin 4 → ℂ`. -/
def IsProjectiveLine (ℓ : Set (ℙ ℂ (Fin 4 → ℂ))) : Prop :=
  ∃ W : Submodule ℂ (Fin 4 → ℂ),
    Module.finrank ℂ W = 2 ∧ ℓ = (W.projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))
/-- Definitional unfolding of `IsProjectiveLine`. -/
theorem isProjectiveLine_def (ℓ : Set (ℙ ℂ (Fin 4 → ℂ))) : IsProjectiveLine ℓ =
    (∃ W : Submodule ℂ (Fin 4 → ℂ),
      Module.finrank ℂ W = 2 ∧ ℓ = (W.projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))) := by rfl
@[simp, grind =] theorem isProjectiveLine_iff {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} : IsProjectiveLine ℓ ↔
    ∃ W : Submodule ℂ (Fin 4 → ℂ),
      Module.finrank ℂ W = 2 ∧ ℓ = (W.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by rfl

/-- Sending a `ℂ`-linear subspace `W ≤ (Fin 4 → ℂ)` to the point set of its projectivization in
`ℙ ℂ (Fin 4 → ℂ)` is injective. -/
theorem projectiveSubspace_coe_injective : Function.Injective
    (fun W : Submodule ℂ (Fin 4 → ℂ) ↦ (W.projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))) :=
  (SetLike.coe_injective (A := Projectivization.Subspace ℂ (Fin 4 → ℂ))).comp
    Submodule.projectivization.injective
/-- Two subspaces of `Fin 4 → ℂ` have the same projectivized point set iff they are equal. -/
theorem projectivization_coe_eq_iff {W₁ W₂ : Submodule ℂ (Fin 4 → ℂ)} :
    (W₁.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) =
      (W₂.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) ↔ W₁ = W₂ :=
  projectiveSubspace_coe_injective.eq_iff

/-- Two projectivized subspaces in `ℙ ℂ (Fin 4 → ℂ)` are disjoint if and only if their underlying
subspaces have trivial intersection. -/
theorem disjoint_projectivization_iff {W₁ W₂ : Submodule ℂ (Fin 4 → ℂ)} :
    Disjoint (W₁.projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))
      (W₂.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) ↔ W₁ ⊓ W₂ = ⊥ := by
  rw [Set.disjoint_iff, Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ ?_, fun h p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  · by_contra hv0
    exact h ⟨(Submodule.mk_mem_projectivization_iff W₁ hv0).mpr hv.1,
      (Submodule.mk_mem_projectivization_iff W₂ hv0).mpr hv.2⟩
  · induction p using Projectivization.ind with | h v hv =>
    exact hv (h v ⟨(Submodule.mk_mem_projectivization_iff W₁ hv).mp hp₁,
      (Submodule.mk_mem_projectivization_iff W₂ hv).mp hp₂⟩)

/-- Two projectivized subspaces in `ℙ ℂ (Fin 4 → ℂ)` meet if and only if their underlying subspaces
share a nonzero vector. -/
theorem nonempty_inter_projectivization_iff {W₁ W₂ : Submodule ℂ (Fin 4 → ℂ)} :
    ((W₁.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) ∩
      (W₂.projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))).Nonempty ↔
      ∃ x : Fin 4 → ℂ, x ≠ 0 ∧ x ∈ W₁ ∧ x ∈ W₂ := by
  refine ⟨fun ⟨p, hp₁, hp₂⟩ ↦ ?_, fun ⟨x, hx, hx₁, hx₂⟩ ↦ ?_⟩
  · induction p using Projectivization.ind with | h x hx =>
    exact ⟨x, hx, (Submodule.mk_mem_projectivization_iff W₁ hx).mp hp₁,
      (Submodule.mk_mem_projectivization_iff W₂ hx).mp hp₂⟩
  · exact ⟨Projectivization.mk ℂ x hx, (Submodule.mk_mem_projectivization_iff W₁ hx).mpr hx₁,
      (Submodule.mk_mem_projectivization_iff W₂ hx).mpr hx₂⟩

/-- Every projective line in `ℙ ℂ (Fin 4 → ℂ)` is nonempty. -/
theorem IsProjectiveLine.nonempty {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} (hℓ : IsProjectiveLine ℓ) :
    ℓ.Nonempty := by
  obtain ⟨W, hW, rfl⟩ := hℓ
  have hne : W ≠ ⊥ := by rintro rfl; simp at hW
  obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  exact ⟨Projectivization.mk ℂ x hx0, (Submodule.mk_mem_projectivization_iff W hx0).mpr hxW⟩
/-- The projectivization of the range of any injective `ℂ`-linear map `(ℂ × ℂ) →ₗ[ℂ] (Fin 4 → ℂ)`
is a projective line in `ℙ ℂ (Fin 4 → ℂ)`. -/
theorem isProjectiveLine_projectivization_range {f : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → ℂ)}
    (hf : Function.Injective f) :
    IsProjectiveLine ((LinearMap.range f).projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by
  refine ⟨LinearMap.range f, ?_, rfl⟩
  rw [← (LinearEquiv.ofInjective f hf).finrank_eq, Module.finrank_prod, Module.finrank_self]
private noncomputable def pairSpanMap (v₁ v₂ : Fin 4 → ℂ) : (ℂ × ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (LinearMap.fst ℂ ℂ ℂ).smulRight v₁ + (LinearMap.snd ℂ ℂ ℂ).smulRight v₂
private lemma pairSpanMap_apply (v₁ v₂ : Fin 4 → ℂ) (p : ℂ × ℂ) (j : Fin 4) :
    pairSpanMap v₁ v₂ p j = p.1 * v₁ j + p.2 * v₂ j := rfl
private lemma isProjectiveLine_of_pairSpan {W : Submodule ℂ (Fin 4 → ℂ)}
    (v₁ v₂ : Fin 4 → ℂ) (j₁ j₂ : Fin 4)
    (h₁₁ : v₁ j₁ = 1) (h₁₂ : v₁ j₂ = 0) (h₂₁ : v₂ j₁ = 0) (h₂₂ : v₂ j₂ = 1)
    (hv₁ : v₁ ∈ W) (hv₂ : v₂ ∈ W)
    (hspan : ∀ x ∈ W, x = pairSpanMap v₁ v₂ (x j₁, x j₂)) :
    IsProjectiveLine (W.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by
  have hinj : Function.Injective (pairSpanMap v₁ v₂) := by
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; have ha := congrFun h j₁; have hb := congrFun h j₂
    simp only [pairSpanMap_apply, h₁₁, h₁₂, h₂₁, h₂₂, mul_one, mul_zero, add_zero, zero_add]
      at ha hb
    exact Prod.ext ha hb
  have hrange : W = LinearMap.range (pairSpanMap v₁ v₂) := by
    ext x; refine ⟨fun hx ↦ ⟨(x j₁, x j₂), (hspan x hx).symm⟩, ?_⟩
    rintro ⟨⟨a, b⟩, rfl⟩; exact W.add_mem (W.smul_mem a hv₁) (W.smul_mem b hv₂)
  exact hrange ▸ isProjectiveLine_projectivization_range hinj

/-- Two-dimensional subspace `{x | x 0 = 0 ∧ x 1 = 0}` cutting out `Z(x, y) ⊆ ℙ ℂ (Fin 4 → ℂ)`. -/
noncomputable def refLineXYSubmodule : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {x | x 0 = 0 ∧ x 1 = 0}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
/-- Definitional unfolding of `refLineXYSubmodule`. -/
theorem refLineXYSubmodule_def :
    (refLineXYSubmodule : Set (Fin 4 → ℂ)) = {x | x 0 = 0 ∧ x 1 = 0} := by rfl
@[simp, grind =] theorem mem_refLineXYSubmodule_iff {x : Fin 4 → ℂ} :
    x ∈ refLineXYSubmodule ↔ x 0 = 0 ∧ x 1 = 0 := by rfl

/-- The reference coordinate line `L = Z(x, y) ⊆ ℙ ℂ (Fin 4 → ℂ)` given by `x 0 = 0 ∧ x 1 = 0`. -/
noncomputable def refLineXY : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  (refLineXYSubmodule.projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))
/-- Definitional unfolding of `refLineXY`. -/
theorem refLineXY_def :
    refLineXY = (refLineXYSubmodule.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by rfl
@[simp] theorem mk_mem_refLineXY_iff (x : Fin 4 → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ refLineXY ↔ x 0 = 0 ∧ x 1 = 0 := by rfl
/-- The reference coordinate locus `refLineXY` is a projective line in `ℙ ℂ (Fin 4 → ℂ)`. -/
theorem isProjectiveLine_refLineXY : IsProjectiveLine refLineXY :=
  isProjectiveLine_of_pairSpan ![0, 0, 1, 0] ![0, 0, 0, 1] 2 3 rfl rfl rfl rfl
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩ fun x hx ↦ by ext j; fin_cases j <;> simp [pairSpanMap_apply, hx.1, hx.2]

end ProjectiveLines

/-! ### Part 2: Fermat surface `F_d` and its set of lines `Φ(F_d)` -/

section FermatSurface

/-- Degree-`d` homogeneous polynomial `X 0 ^ d - X 1 ^ d - X 2 ^ d + X 3 ^ d` of `F_d`. -/
noncomputable def fermatSurfacePoly (d : ℕ) : MvPolynomial (Fin 4) ℂ :=
  MvPolynomial.X 0 ^ d - MvPolynomial.X 1 ^ d - MvPolynomial.X 2 ^ d + MvPolynomial.X 3 ^ d
/-- Definitional unfolding of `fermatSurfacePoly`. -/
theorem fermatSurfacePoly_def (d : ℕ) : fermatSurfacePoly d = MvPolynomial.X 0 ^ d -
    MvPolynomial.X 1 ^ d - MvPolynomial.X 2 ^ d + MvPolynomial.X 3 ^ d := by rfl
@[simp, grind =] theorem eval_fermatSurfacePoly (d : ℕ) (x : Fin 4 → ℂ) :
    MvPolynomial.eval x (fermatSurfacePoly d) = x 0 ^ d - x 1 ^ d - x 2 ^ d + x 3 ^ d := by
  simp [fermatSurfacePoly_def]
/-- For every `d : ℕ`, `fermatSurfacePoly d` is homogeneous of degree `d`. -/
theorem isHomogeneous_fermatSurfacePoly (d : ℕ) : (fermatSurfacePoly d).IsHomogeneous d :=
  (((MvPolynomial.isHomogeneous_X_pow (R := ℂ) (0 : Fin 4) d).sub
      (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (1 : Fin 4) d)).sub
    (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (2 : Fin 4) d)).add
    (MvPolynomial.isHomogeneous_X_pow (R := ℂ) (3 : Fin 4) d)

/-- For `1 ≤ d`, `fermatSurfacePoly d` cuts out a smooth degree-`d` projective hypersurface. -/
theorem isSmoothHypersurfaceForm_fermatSurfacePoly {d : ℕ} (hd : 1 ≤ d) :
    (fermatSurfacePoly d).IsSmoothHypersurfaceForm d := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [MvPolynomial.isSmoothHypersurfaceForm_iff]
  refine ⟨isHomogeneous_fermatSurfacePoly d, fun v hv _ ↦ ?_⟩
  obtain ⟨i, hvi⟩ := Function.ne_iff.mp hv
  have hterm : (d : ℂ) * v i ^ (d - 1) ≠ 0 := mul_ne_zero hd0 (pow_ne_zero _ hvi)
  refine ⟨i, ?_⟩
  fin_cases i <;>
    simpa [fermatSurfacePoly_def, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X] using hterm

/-- The degree-`d` Fermat surface `F_d ⊆ ℙ ℂ (Fin 4 → ℂ)` cut out by `x^d - y^d - z^d + w^d = 0`. -/
noncomputable def fermatSurface (d : ℕ) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  (fermatSurfacePoly d).hypersurfaceLocus
/-- Definitional unfolding of `fermatSurface`. -/
theorem fermatSurface_def (d : ℕ) :
    fermatSurface d = (fermatSurfacePoly d).hypersurfaceLocus := by rfl
/-- Membership of `p ∈ ℙ ℂ (Fin 4 → ℂ)` in `fermatSurface d` via `p.submodule`. -/
theorem mem_fermatSurface_iff {d : ℕ} {p : ℙ ℂ (Fin 4 → ℂ)} :
    p ∈ fermatSurface d ↔ ∀ x ∈ p.submodule, x 0 ^ d - x 1 ^ d - x 2 ^ d + x 3 ^ d = 0 := by
  simp [fermatSurface_def]
@[simp] theorem mk_mem_fermatSurface_iff (d : ℕ) (x : Fin 4 → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ fermatSurface d ↔ x 0 ^ d - x 1 ^ d - x 2 ^ d + x 3 ^ d = 0 := by
  rw [fermatSurface_def,
    MvPolynomial.mk_mem_hypersurfaceLocus_iff (isHomogeneous_fermatSurfacePoly d) x hx,
    eval_fermatSurfacePoly]

/-- A projectivized subspace lies in `fermatSurface d` iff `x^d - y^d - z^d + w^d = 0` on `W`. -/
theorem projectivization_subset_fermatSurface_iff {d : ℕ} {W : Submodule ℂ (Fin 4 → ℂ)} :
    (W.projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) ⊆ fermatSurface d ↔
      ∀ x ∈ W, x 0 ^ d - x 1 ^ d - x 2 ^ d + x 3 ^ d = 0 := by
  refine ⟨fun h x hxW ↦ ?_, fun h p hp ↦ ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx0
    · rcases eq_or_ne d 0 with rfl | hd0 <;> simp [zero_pow, *]
    · exact (mk_mem_fermatSurface_iff d x hx0).mp
        (h ((Submodule.mk_mem_projectivization_iff W hx0).mpr hxW))
  · induction p using Projectivization.ind with | h x hx0 =>
    exact (mk_mem_fermatSurface_iff d x hx0).mpr
      (h x ((Submodule.mk_mem_projectivization_iff W hx0).mp hp))

/-- The set `Φ(F_d)` of all projective lines in `ℙ ℂ (Fin 4 → ℂ)` contained in `fermatSurface d`. -/
def fermatLines (d : ℕ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | IsProjectiveLine ℓ ∧ ℓ ⊆ fermatSurface d}
/-- Definitional unfolding of `fermatLines`. -/
theorem fermatLines_def (d : ℕ) :
    fermatLines d = {ℓ | IsProjectiveLine ℓ ∧ ℓ ⊆ fermatSurface d} := by rfl
@[simp, grind =] theorem mem_fermatLines_iff {d : ℕ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ fermatLines d ↔ IsProjectiveLine ℓ ∧ ℓ ⊆ fermatSurface d := by rfl

/-- For `1 ≤ d`, the reference line `refLineXY = Z(x, y)` does not lie on `fermatSurface d`. -/
theorem not_refLineXY_mem_fermatLines {d : ℕ} (hd : 1 ≤ d) : refLineXY ∉ fermatLines d := by
  intro h; let x : Fin 4 → ℂ := ![0, 0, 1, 0]
  have hx : x ≠ 0 := fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (congrFun h0 2)
  have hmem : Projectivization.mk ℂ x hx ∈ fermatSurface d :=
    h.2 ((mk_mem_refLineXY_iff x hx).mpr ⟨rfl, rfl⟩)
  rw [mk_mem_fermatSurface_iff] at hmem
  change (0 : ℂ) ^ d - 0 ^ d - 1 ^ d + 0 ^ d = 0 at hmem
  rw [zero_pow (by omega : d ≠ 0), one_pow] at hmem; norm_num at hmem

end FermatSurface

/-! ### Part 3: Explicit lines `L^s_{k,i}`, families `L^s`, and column slices `L^s_k` -/

section ExplicitFermatLines

/-- Underlying `ℂ`-linear subspace `{x | x 1 = η ^ i * x 0 ∧ x 3 = η ^ k * x 2}` of `L^0_{k,i}`. -/
noncomputable def fermatLine0Submodule (η : ℂ) (k i : ℕ) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {x | x 1 = η ^ i * x 0 ∧ x 3 = η ^ k * x 2}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1, mul_add], by simp [ha.2, hb.2, mul_add]⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨by simp [hx.1, mul_left_comm], by simp [hx.2, mul_left_comm]⟩
/-- Definitional unfolding of `fermatLine0Submodule`. -/
theorem fermatLine0Submodule_def (η : ℂ) (k i : ℕ) :
    (fermatLine0Submodule η k i : Set (Fin 4 → ℂ)) =
      {x | x 1 = η ^ i * x 0 ∧ x 3 = η ^ k * x 2} := by rfl
@[simp, grind =] theorem mem_fermatLine0Submodule_iff {η : ℂ} {k i : ℕ} {x : Fin 4 → ℂ} :
    x ∈ fermatLine0Submodule η k i ↔ x 1 = η ^ i * x 0 ∧ x 3 = η ^ k * x 2 := by rfl
/-- Underlying `ℂ`-linear subspace `{x | x 0 = η ^ (k + i) * x 2 ∧ x 1 = η ^ i * x 3}` of
`L^1_{k,i}`. -/
noncomputable def fermatLine1Submodule (η : ℂ) (k i : ℕ) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {x | x 0 = η ^ (k + i) * x 2 ∧ x 1 = η ^ i * x 3}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1, mul_add], by simp [ha.2, hb.2, mul_add]⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨by simp [hx.1, mul_left_comm], by simp [hx.2, mul_left_comm]⟩
/-- Definitional unfolding of `fermatLine1Submodule`. -/
theorem fermatLine1Submodule_def (η : ℂ) (k i : ℕ) :
    (fermatLine1Submodule η k i : Set (Fin 4 → ℂ)) =
      {x | x 0 = η ^ (k + i) * x 2 ∧ x 1 = η ^ i * x 3} := by rfl
@[simp, grind =] theorem mem_fermatLine1Submodule_iff {η : ℂ} {k i : ℕ} {x : Fin 4 → ℂ} :
    x ∈ fermatLine1Submodule η k i ↔ x 0 = η ^ (k + i) * x 2 ∧ x 1 = η ^ i * x 3 := by rfl
/-- Underlying `ℂ`-linear subspace `{x | x 0 = v * η ^ i * x 3 ∧ x 1 = v * η ^ (k + i) * x 2}` of
`L^2_{k,i}`. -/
noncomputable def fermatLine2Submodule (η v : ℂ) (k i : ℕ) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {x | x 0 = v * η ^ i * x 3 ∧ x 1 = v * η ^ (k + i) * x 2}
  add_mem' ha hb := ⟨by simp [ha.1, hb.1, mul_add], by simp [ha.2, hb.2, mul_add]⟩
  zero_mem' := by simp
  smul_mem' c x hx := ⟨by simp [hx.1, mul_left_comm], by simp [hx.2, mul_left_comm]⟩
/-- Definitional unfolding of `fermatLine2Submodule`. -/
theorem fermatLine2Submodule_def (η v : ℂ) (k i : ℕ) :
    (fermatLine2Submodule η v k i : Set (Fin 4 → ℂ)) =
      {x | x 0 = v * η ^ i * x 3 ∧ x 1 = v * η ^ (k + i) * x 2} := by rfl
@[simp, grind =] theorem mem_fermatLine2Submodule_iff {η v : ℂ} {k i : ℕ} {x : Fin 4 → ℂ} :
    x ∈ fermatLine2Submodule η v k i ↔
      x 0 = v * η ^ i * x 3 ∧ x 1 = v * η ^ (k + i) * x 2 := by rfl

/-- First-family line `L^0_{k,i} = {y = η^i x, w = η^k z}` in `ℙ ℂ (Fin 4 → ℂ)`. -/
noncomputable def fermatLine0 (η : ℂ) (k i : ℕ) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  ((fermatLine0Submodule η k i).projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))
/-- Definitional unfolding of `fermatLine0`. -/
theorem fermatLine0_def (η : ℂ) (k i : ℕ) : fermatLine0 η k i =
    ((fermatLine0Submodule η k i).projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by rfl
@[simp] theorem mk_mem_fermatLine0_iff (η : ℂ) (k i : ℕ) (x : Fin 4 → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ fermatLine0 η k i ↔
      x 1 = η ^ i * x 0 ∧ x 3 = η ^ k * x 2 := by rfl
/-- Second-family line `L^1_{k,i} = {x = η^{k+i} z, y = η^i w}` in `ℙ ℂ (Fin 4 → ℂ)`. -/
noncomputable def fermatLine1 (η : ℂ) (k i : ℕ) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  ((fermatLine1Submodule η k i).projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))
/-- Definitional unfolding of `fermatLine1`. -/
theorem fermatLine1_def (η : ℂ) (k i : ℕ) : fermatLine1 η k i =
    ((fermatLine1Submodule η k i).projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by rfl
@[simp] theorem mk_mem_fermatLine1_iff (η : ℂ) (k i : ℕ) (x : Fin 4 → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ fermatLine1 η k i ↔
      x 0 = η ^ (k + i) * x 2 ∧ x 1 = η ^ i * x 3 := by rfl
/-- Third-family line `L^2_{k,i} = {x = v η^i w, y = v η^{k+i} z}` in `ℙ ℂ (Fin 4 → ℂ)`. -/
noncomputable def fermatLine2 (η v : ℂ) (k i : ℕ) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  ((fermatLine2Submodule η v k i).projectivization : Set (ℙ ℂ (Fin 4 → ℂ)))
/-- Definitional unfolding of `fermatLine2`. -/
theorem fermatLine2_def (η v : ℂ) (k i : ℕ) : fermatLine2 η v k i =
    ((fermatLine2Submodule η v k i).projectivization : Set (ℙ ℂ (Fin 4 → ℂ))) := by rfl
@[simp] theorem mk_mem_fermatLine2_iff (η v : ℂ) (k i : ℕ) (x : Fin 4 → ℂ) (hx : x ≠ 0) :
    Projectivization.mk ℂ x hx ∈ fermatLine2 η v k i ↔
      x 0 = v * η ^ i * x 3 ∧ x 1 = v * η ^ (k + i) * x 2 := by rfl

/-- Unified line `L^s_{k,i}` indexed by family `s : Fin 3`. -/
noncomputable def fermatLine (s : Fin 3) (η v : ℂ) (k i : ℕ) : Set (ℙ ℂ (Fin 4 → ℂ)) :=
  match s with
  | ⟨0, _⟩ => fermatLine0 η k i
  | ⟨1, _⟩ => fermatLine1 η k i
  | ⟨2, _⟩ => fermatLine2 η v k i
/-- Definitional unfolding of `fermatLine`. -/
theorem fermatLine_def (s : Fin 3) (η v : ℂ) (k i : ℕ) : fermatLine s η v k i =
    match s with
    | ⟨0, _⟩ => fermatLine0 η k i
    | ⟨1, _⟩ => fermatLine1 η k i
    | ⟨2, _⟩ => fermatLine2 η v k i := by rfl
@[simp, grind =] theorem fermatLine_zero (η v : ℂ) (k i : ℕ) :
    fermatLine 0 η v k i = fermatLine0 η k i := by rfl
@[simp, grind =] theorem fermatLine_one (η v : ℂ) (k i : ℕ) :
    fermatLine 1 η v k i = fermatLine1 η k i := by rfl
@[simp, grind =] theorem fermatLine_two (η v : ℂ) (k i : ℕ) :
    fermatLine 2 η v k i = fermatLine2 η v k i := by rfl

/-- Every `fermatLine0 η k i` is a projective line in `ℙ ℂ (Fin 4 → ℂ)`. -/
theorem isProjectiveLine_fermatLine0 (η : ℂ) (k i : ℕ) : IsProjectiveLine (fermatLine0 η k i) :=
  isProjectiveLine_of_pairSpan ![1, η ^ i, 0, 0] ![0, 0, 1, η ^ k] 0 2 rfl rfl rfl rfl
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ fun x hx ↦ by
      ext j; fin_cases j <;> simp [pairSpanMap_apply, hx.1, hx.2, mul_comm]
/-- Every `fermatLine1 η k i` is a projective line in `ℙ ℂ (Fin 4 → ℂ)`. -/
theorem isProjectiveLine_fermatLine1 (η : ℂ) (k i : ℕ) : IsProjectiveLine (fermatLine1 η k i) :=
  isProjectiveLine_of_pairSpan ![η ^ (k + i), 0, 1, 0] ![0, η ^ i, 0, 1] 2 3 rfl rfl rfl rfl
    ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ fun x hx ↦ by
      ext j; fin_cases j <;> simp [pairSpanMap_apply, hx.1, hx.2, mul_comm]
/-- Every `fermatLine2 η v k i` is a projective line in `ℙ ℂ (Fin 4 → ℂ)`. -/
theorem isProjectiveLine_fermatLine2 (η v : ℂ) (k i : ℕ) :
    IsProjectiveLine (fermatLine2 η v k i) :=
  isProjectiveLine_of_pairSpan ![0, v * η ^ (k + i), 1, 0] ![v * η ^ i, 0, 0, 1] 2 3
    rfl rfl rfl rfl ⟨by simp, by simp⟩ ⟨by simp, by simp⟩ fun x hx ↦ by
      ext j; fin_cases j <;> simp [pairSpanMap_apply, hx.1, hx.2, mul_comm]
/-- Every `fermatLine s η v k i` is a projective line in `ℙ ℂ (Fin 4 → ℂ)`. -/
theorem isProjectiveLine_fermatLine (s : Fin 3) (η v : ℂ) (k i : ℕ) :
    IsProjectiveLine (fermatLine s η v k i) := by
  fin_cases s <;>
    [exact isProjectiveLine_fermatLine0 η k i; exact isProjectiveLine_fermatLine1 η k i;
     exact isProjectiveLine_fermatLine2 η v k i]

private lemma pow_mod_eq_pow {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (n : ℕ) : η ^ (n % d) = η ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n d]
  rw [pow_add, pow_mul, hη, one_pow, one_mul]

/-- When `η ^ d = 1`, the indices of `fermatLine0 η k i` depend only on `k % d` and `i % d`. -/
theorem fermatLine0_mod {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine0 η (k % d) (i % d) = fermatLine0 η k i := by
  simp only [fermatLine0_def, projectivization_coe_eq_iff, Submodule.ext_iff,
    mem_fermatLine0Submodule_iff, pow_mod_eq_pow hη, implies_true]
/-- When `η ^ d = 1`, the indices of `fermatLine1 η k i` depend only on `k % d` and `i % d`. -/
theorem fermatLine1_mod {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine1 η (k % d) (i % d) = fermatLine1 η k i := by
  have hsum : η ^ (k % d + i % d) = η ^ (k + i) := by
    rw [pow_add, pow_mod_eq_pow hη, pow_mod_eq_pow hη, ← pow_add]
  simp only [fermatLine1_def, projectivization_coe_eq_iff, Submodule.ext_iff,
    mem_fermatLine1Submodule_iff, hsum, pow_mod_eq_pow hη, implies_true]
/-- When `η ^ d = 1`, the indices of `fermatLine2 η v k i` depend only on `k % d` and `i % d`. -/
theorem fermatLine2_mod {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (v : ℂ) (k i : ℕ) :
    fermatLine2 η v (k % d) (i % d) = fermatLine2 η v k i := by
  have hsum : η ^ (k % d + i % d) = η ^ (k + i) := by
    rw [pow_add, pow_mod_eq_pow hη, pow_mod_eq_pow hη, ← pow_add]
  simp only [fermatLine2_def, projectivization_coe_eq_iff, Submodule.ext_iff,
    mem_fermatLine2Submodule_iff, hsum, pow_mod_eq_pow hη, implies_true]
/-- When `η ^ d = 1`, the indices of `fermatLine s η v k i` depend only on `k % d` and `i % d`. -/
theorem fermatLine_mod (s : Fin 3) {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (v : ℂ) (k i : ℕ) :
    fermatLine s η v (k % d) (i % d) = fermatLine s η v k i := by
  fin_cases s <;>
    [exact fermatLine0_mod hη k i; exact fermatLine1_mod hη k i; exact fermatLine2_mod hη v k i]

/-- When `η ^ d = 1`, every `fermatLine0 η k i` is contained in `fermatSurface d`. -/
theorem fermatLine0_subset_fermatSurface {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine0 η k i ⊆ fermatSurface d := by
  rw [fermatLine0_def, projectivization_subset_fermatSurface_iff]; rintro x ⟨hx1, hx3⟩
  rw [hx1, hx3, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm i d, mul_comm k d,
    pow_mul, pow_mul, hη, one_pow, one_pow, one_mul, one_mul]; ring
/-- When `η ^ d = 1`, every `fermatLine1 η k i` is contained in `fermatSurface d`. -/
theorem fermatLine1_subset_fermatSurface {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine1 η k i ⊆ fermatSurface d := by
  rw [fermatLine1_def, projectivization_subset_fermatSurface_iff]; rintro x ⟨hx0, hx1⟩
  rw [hx0, hx1, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm (k + i) d, mul_comm i d,
    pow_mul, pow_mul, hη, one_pow, one_pow, one_mul, one_mul]; ring
/-- When `η ^ d = 1` and `v ^ d = -1`, `fermatLine2 η v k i` lies in `fermatSurface d`. -/
theorem fermatLine2_subset_fermatSurface {d : ℕ} {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) (k i : ℕ) : fermatLine2 η v k i ⊆ fermatSurface d := by
  rw [fermatLine2_def, projectivization_subset_fermatSurface_iff]; rintro x ⟨hx0, hx1⟩
  rw [hx0, hx1, mul_pow, mul_pow, mul_pow, mul_pow, hv, ← pow_mul, ← pow_mul,
    mul_comm i d, mul_comm (k + i) d, pow_mul, pow_mul, hη, one_pow, one_pow]; ring
/-- When `η ^ d = 1` and `v ^ d = -1`, `fermatLine s η v k i` lies in `fermatSurface d`. -/
theorem fermatLine_subset_fermatSurface (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) (k i : ℕ) : fermatLine s η v k i ⊆ fermatSurface d := by
  fin_cases s <;>
    [exact fermatLine0_subset_fermatSurface hη k i;
     exact fermatLine1_subset_fermatSurface hη k i;
     exact fermatLine2_subset_fermatSurface hη hv k i]

/-- When `η ^ d = 1`, `fermatLine0 η k i` belongs to `fermatLines d`. -/
theorem fermatLine0_mem_fermatLines {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine0 η k i ∈ fermatLines d :=
  ⟨isProjectiveLine_fermatLine0 η k i, fermatLine0_subset_fermatSurface hη k i⟩
/-- When `η ^ d = 1`, `fermatLine1 η k i` belongs to `fermatLines d`. -/
theorem fermatLine1_mem_fermatLines {d : ℕ} {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine1 η k i ∈ fermatLines d :=
  ⟨isProjectiveLine_fermatLine1 η k i, fermatLine1_subset_fermatSurface hη k i⟩
/-- When `η ^ d = 1` and `v ^ d = -1`, `fermatLine2 η v k i` belongs to `fermatLines d`. -/
theorem fermatLine2_mem_fermatLines {d : ℕ} {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) (k i : ℕ) : fermatLine2 η v k i ∈ fermatLines d :=
  ⟨isProjectiveLine_fermatLine2 η v k i, fermatLine2_subset_fermatSurface hη hv k i⟩
/-- When `η ^ d = 1` and `v ^ d = -1`, `fermatLine s η v k i` belongs to `fermatLines d`. -/
theorem fermatLine_mem_fermatLines (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) (k i : ℕ) : fermatLine s η v k i ∈ fermatLines d :=
  ⟨isProjectiveLine_fermatLine s η v k i, fermatLine_subset_fermatSurface s hη hv k i⟩

/-- First family `L^0 = {L^0_{k,i} | k, i ∈ Fin d}` of lines on `F_d`. -/
def fermatFamily0 (d : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ p : Fin d × Fin d, ℓ = fermatLine0 η p.1 p.2}
/-- Definitional unfolding of `fermatFamily0`. -/
theorem fermatFamily0_def (d : ℕ) (η : ℂ) :
    fermatFamily0 d η = {ℓ | ∃ p : Fin d × Fin d, ℓ = fermatLine0 η p.1 p.2} := by rfl
@[simp, grind =] theorem mem_fermatFamily0_iff {d : ℕ} {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ fermatFamily0 d η ↔ ∃ p : Fin d × Fin d, ℓ = fermatLine0 η p.1 p.2 := by rfl
/-- Second family `L^1 = {L^1_{k,i} | k, i ∈ Fin d}` of lines on `F_d`. -/
def fermatFamily1 (d : ℕ) (η : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ p : Fin d × Fin d, ℓ = fermatLine1 η p.1 p.2}
/-- Definitional unfolding of `fermatFamily1`. -/
theorem fermatFamily1_def (d : ℕ) (η : ℂ) :
    fermatFamily1 d η = {ℓ | ∃ p : Fin d × Fin d, ℓ = fermatLine1 η p.1 p.2} := by rfl
@[simp, grind =] theorem mem_fermatFamily1_iff {d : ℕ} {η : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ fermatFamily1 d η ↔ ∃ p : Fin d × Fin d, ℓ = fermatLine1 η p.1 p.2 := by rfl
/-- Third family `L^2 = {L^2_{k,i} | k, i ∈ Fin d}` of lines on `F_d`. -/
def fermatFamily2 (d : ℕ) (η v : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ p : Fin d × Fin d, ℓ = fermatLine2 η v p.1 p.2}
/-- Definitional unfolding of `fermatFamily2`. -/
theorem fermatFamily2_def (d : ℕ) (η v : ℂ) :
    fermatFamily2 d η v = {ℓ | ∃ p : Fin d × Fin d, ℓ = fermatLine2 η v p.1 p.2} := by rfl
@[simp, grind =] theorem mem_fermatFamily2_iff {d : ℕ} {η v : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ fermatFamily2 d η v ↔ ∃ p : Fin d × Fin d, ℓ = fermatLine2 η v p.1 p.2 := by rfl

/-- Unified line family `L^s` (`s : Fin 3`) on `F_d`. -/
def fermatFamily (s : Fin 3) (d : ℕ) (η v : ℂ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  match s with
  | ⟨0, _⟩ => fermatFamily0 d η
  | ⟨1, _⟩ => fermatFamily1 d η
  | ⟨2, _⟩ => fermatFamily2 d η v
/-- Definitional unfolding of `fermatFamily`. -/
theorem fermatFamily_def (s : Fin 3) (d : ℕ) (η v : ℂ) : fermatFamily s d η v =
    match s with
    | ⟨0, _⟩ => fermatFamily0 d η
    | ⟨1, _⟩ => fermatFamily1 d η
    | ⟨2, _⟩ => fermatFamily2 d η v := by rfl
@[simp, grind =] theorem fermatFamily_zero (d : ℕ) (η v : ℂ) :
    fermatFamily 0 d η v = fermatFamily0 d η := by rfl
@[simp, grind =] theorem fermatFamily_one (d : ℕ) (η v : ℂ) :
    fermatFamily 1 d η v = fermatFamily1 d η := by rfl
@[simp, grind =] theorem fermatFamily_two (d : ℕ) (η v : ℂ) :
    fermatFamily 2 d η v = fermatFamily2 d η v := by rfl
/-- Unified membership characterization of `fermatFamily s d η v`. -/
theorem mem_fermatFamily_iff {s : Fin 3} {d : ℕ} {η v : ℂ} {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ fermatFamily s d η v ↔ ∃ p : Fin d × Fin d, ℓ = fermatLine s η v p.1 p.2 := by
  fin_cases s <;> simp

/-- Column slice `L^s_k = {L^s_{k,i} | i ∈ Fin d}` of the `s`-th line family. -/
def fermatColumn (s : Fin 3) (d : ℕ) (η v : ℂ) (k : ℕ) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ i : Fin d, ℓ = fermatLine s η v k i}
/-- Definitional unfolding of `fermatColumn`. -/
theorem fermatColumn_def (s : Fin 3) (d : ℕ) (η v : ℂ) (k : ℕ) :
    fermatColumn s d η v k = {ℓ | ∃ i : Fin d, ℓ = fermatLine s η v k i} := by rfl
@[simp, grind =] theorem mem_fermatColumn_iff {s : Fin 3} {d : ℕ} {η v : ℂ} {k : ℕ}
    {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ fermatColumn s d η v k ↔ ∃ i : Fin d, ℓ = fermatLine s η v k i := by rfl

/-- When `0 < d` and `η ^ d = 1`, `fermatLine0 η k i` lies in `fermatFamily0 d η`. -/
theorem fermatLine0_mem_fermatFamily0 {d : ℕ} (hd : 0 < d) {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine0 η k i ∈ fermatFamily0 d η :=
  ⟨(⟨k % d, Nat.mod_lt k hd⟩, ⟨i % d, Nat.mod_lt i hd⟩), (fermatLine0_mod hη k i).symm⟩
/-- When `0 < d` and `η ^ d = 1`, `fermatLine1 η k i` lies in `fermatFamily1 d η`. -/
theorem fermatLine1_mem_fermatFamily1 {d : ℕ} (hd : 0 < d) {η : ℂ} (hη : η ^ d = 1) (k i : ℕ) :
    fermatLine1 η k i ∈ fermatFamily1 d η :=
  ⟨(⟨k % d, Nat.mod_lt k hd⟩, ⟨i % d, Nat.mod_lt i hd⟩), (fermatLine1_mod hη k i).symm⟩
/-- When `0 < d` and `η ^ d = 1`, `fermatLine2 η v k i` lies in `fermatFamily2 d η v`. -/
theorem fermatLine2_mem_fermatFamily2 {d : ℕ} (hd : 0 < d) {η : ℂ} (hη : η ^ d = 1)
    (v : ℂ) (k i : ℕ) : fermatLine2 η v k i ∈ fermatFamily2 d η v :=
  ⟨(⟨k % d, Nat.mod_lt k hd⟩, ⟨i % d, Nat.mod_lt i hd⟩), (fermatLine2_mod hη v k i).symm⟩
/-- When `0 < d` and `η ^ d = 1`, `fermatLine s η v k i` lies in `fermatFamily s d η v`. -/
theorem fermatLine_mem_fermatFamily (s : Fin 3) {d : ℕ} (hd : 0 < d) {η : ℂ} (hη : η ^ d = 1)
    (v : ℂ) (k i : ℕ) : fermatLine s η v k i ∈ fermatFamily s d η v :=
  mem_fermatFamily_iff.mpr
    ⟨(⟨k % d, Nat.mod_lt k hd⟩, ⟨i % d, Nat.mod_lt i hd⟩), (fermatLine_mod s hη v k i).symm⟩

/-- When `η ^ d = 1`, `fermatFamily0 d η` is contained in `fermatLines d`. -/
theorem fermatFamily0_subset_fermatLines {d : ℕ} {η : ℂ} (hη : η ^ d = 1) :
    fermatFamily0 d η ⊆ fermatLines d := by
  rintro _ ⟨p, rfl⟩; exact fermatLine0_mem_fermatLines hη p.1 p.2
/-- When `η ^ d = 1`, `fermatFamily1 d η` is contained in `fermatLines d`. -/
theorem fermatFamily1_subset_fermatLines {d : ℕ} {η : ℂ} (hη : η ^ d = 1) :
    fermatFamily1 d η ⊆ fermatLines d := by
  rintro _ ⟨p, rfl⟩; exact fermatLine1_mem_fermatLines hη p.1 p.2
/-- When `η ^ d = 1` and `v ^ d = -1`, `fermatFamily2 d η v` is contained in `fermatLines d`. -/
theorem fermatFamily2_subset_fermatLines {d : ℕ} {η v : ℂ} (hη : η ^ d = 1) (hv : v ^ d = -1) :
    fermatFamily2 d η v ⊆ fermatLines d := by
  rintro _ ⟨p, rfl⟩; exact fermatLine2_mem_fermatLines hη hv p.1 p.2
/-- When `η ^ d = 1` and `v ^ d = -1`, `fermatFamily s d η v` is contained in `fermatLines d`. -/
theorem fermatFamily_subset_fermatLines (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : η ^ d = 1) (hv : v ^ d = -1) : fermatFamily s d η v ⊆ fermatLines d := by
  rintro _ hℓ; obtain ⟨p, rfl⟩ := mem_fermatFamily_iff.mp hℓ
  exact fermatLine_mem_fermatLines s hη hv p.1 p.2

private lemma setOf_exists_eq_eq_range {ι α : Type*} (f : ι → α) :
    {x : α | ∃ i : ι, x = f i} = Set.range f := by ext x; simp [eq_comm]

/-- For every `d : ℕ` and `η : ℂ`, `fermatFamily0 d η` is finite. -/
theorem finite_fermatFamily0 (d : ℕ) (η : ℂ) : (fermatFamily0 d η).Finite := by
  rw [fermatFamily0_def, setOf_exists_eq_eq_range]; exact Set.finite_range _
/-- For every `d : ℕ` and `η : ℂ`, `fermatFamily1 d η` is finite. -/
theorem finite_fermatFamily1 (d : ℕ) (η : ℂ) : (fermatFamily1 d η).Finite := by
  rw [fermatFamily1_def, setOf_exists_eq_eq_range]; exact Set.finite_range _
/-- For every `d : ℕ` and `η v : ℂ`, `fermatFamily2 d η v` is finite. -/
theorem finite_fermatFamily2 (d : ℕ) (η v : ℂ) : (fermatFamily2 d η v).Finite := by
  rw [fermatFamily2_def, setOf_exists_eq_eq_range]; exact Set.finite_range _
/-- For every `s : Fin 3`, `d : ℕ`, and `η v : ℂ`, `fermatFamily s d η v` is finite. -/
theorem finite_fermatFamily (s : Fin 3) (d : ℕ) (η v : ℂ) : (fermatFamily s d η v).Finite := by
  fin_cases s <;>
    [exact finite_fermatFamily0 d η; exact finite_fermatFamily1 d η;
     exact finite_fermatFamily2 d η v]
/-- Every column slice `fermatColumn s d η v k` is finite. -/
theorem finite_fermatColumn (s : Fin 3) (d : ℕ) (η v : ℂ) (k : ℕ) :
    (fermatColumn s d η v k).Finite := by
  rw [fermatColumn_def, setOf_exists_eq_eq_range]; exact Set.finite_range _

/-- Each `fermatFamily s d η v` is the union of its `d` column slices `fermatColumn s d η v k`. -/
theorem fermatFamily_eq_iUnion_fermatColumn (s : Fin 3) (d : ℕ) (η v : ℂ) :
    fermatFamily s d η v = ⋃ k : Fin d, fermatColumn s d η v k := by
  ext ℓ; simp [mem_fermatFamily_iff, Prod.exists]
/-- Each column slice `fermatColumn s d η v k` (`k : Fin d`) lies in `fermatFamily s d η v`. -/
theorem fermatColumn_subset_fermatFamily (s : Fin 3) (d : ℕ) (η v : ℂ) (k : Fin d) :
    fermatColumn s d η v k ⊆ fermatFamily s d η v := by
  rw [fermatFamily_eq_iUnion_fermatColumn]
  exact Set.subset_iUnion (fun j : Fin d ↦ fermatColumn s d η v j) k

private lemma ne_zero_of_isPrimitiveRoot_of_lt {d a : ℕ} {η : ℂ}
    (hη : IsPrimitiveRoot η d) (ha : a < d) : η ≠ 0 := by
  rintro rfl; have h1 := hη.pow_eq_one; rw [zero_pow (by omega : d ≠ 0)] at h1
  exact zero_ne_one h1
private lemma ne_zero_of_pow_eq_neg_one_complex {d : ℕ} {v : ℂ} (hv : v ^ d = -1) : v ≠ 0 := by
  rintro rfl
  rcases eq_or_ne d 0 with rfl | hd
  · norm_num at hv
  · rw [zero_pow hd] at hv; norm_num at hv

/-- When `IsPrimitiveRoot η d`, `p ↦ fermatLine0 η p.1 p.2` on `Fin d × Fin d` is injective. -/
theorem fermatLine0_injective {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    Function.Injective (fun p : Fin d × Fin d ↦ fermatLine0 η p.1 p.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  have hsub := Submodule.ext_iff.mp
    (projectiveSubspace_coe_injective (by simpa [fermatLine0_def] using h))
  have hi : η ^ (i₁ : ℕ) = η ^ (i₂ : ℕ) := by
    simpa using ((hsub ![1, η ^ (i₁ : ℕ), 0, 0]).mp ⟨by simp, by simp⟩).1
  have hk : η ^ (k₁ : ℕ) = η ^ (k₂ : ℕ) := by
    simpa using ((hsub ![0, 0, 1, η ^ (k₁ : ℕ)]).mp ⟨by simp, by simp⟩).2
  exact Prod.ext (Fin.ext (hη.pow_inj k₁.isLt k₂.isLt hk))
    (Fin.ext (hη.pow_inj i₁.isLt i₂.isLt hi))
/-- When `IsPrimitiveRoot η d`, `p ↦ fermatLine1 η p.1 p.2` on `Fin d × Fin d` is injective. -/
theorem fermatLine1_injective {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    Function.Injective (fun p : Fin d × Fin d ↦ fermatLine1 η p.1 p.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_of_lt hη k₁.isLt
  have hsub := Submodule.ext_iff.mp
    (projectiveSubspace_coe_injective (by simpa [fermatLine1_def] using h))
  have hi : η ^ (i₁ : ℕ) = η ^ (i₂ : ℕ) := by
    simpa using ((hsub ![0, η ^ (i₁ : ℕ), 0, 1]).mp ⟨by simp, by simp⟩).2
  have hi_eq : i₁ = i₂ := Fin.ext (hη.pow_inj i₁.isLt i₂.isLt hi); subst hi_eq
  have hk : η ^ (k₁ : ℕ) = η ^ (k₂ : ℕ) := by
    have hki : η ^ ((k₁ : ℕ) + (i₁ : ℕ)) = η ^ ((k₂ : ℕ) + (i₁ : ℕ)) := by
      simpa using ((hsub ![η ^ ((k₁ : ℕ) + (i₁ : ℕ)), 0, 1, 0]).mp ⟨by simp, by simp⟩).1
    rw [pow_add, pow_add] at hki; exact mul_right_cancel₀ (pow_ne_zero _ hη0) hki
  exact Prod.ext (Fin.ext (hη.pow_inj k₁.isLt k₂.isLt hk)) rfl
/-- When `IsPrimitiveRoot η d` and `v ≠ 0`, `p ↦ fermatLine2 η v p.1 p.2` is injective. -/
theorem fermatLine2_injective {d : ℕ} {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) :
    Function.Injective (fun p : Fin d × Fin d ↦ fermatLine2 η v p.1 p.2) := by
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ h
  have hη0 : η ≠ 0 := ne_zero_of_isPrimitiveRoot_of_lt hη k₁.isLt
  have hsub := Submodule.ext_iff.mp
    (projectiveSubspace_coe_injective (by simpa [fermatLine2_def] using h))
  have hi : η ^ (i₁ : ℕ) = η ^ (i₂ : ℕ) := mul_left_cancel₀ hv
    (by simpa using ((hsub ![v * η ^ (i₁ : ℕ), 0, 0, 1]).mp ⟨by simp, by simp⟩).1)
  have hi_eq : i₁ = i₂ := Fin.ext (hη.pow_inj i₁.isLt i₂.isLt hi); subst hi_eq
  have hk : η ^ (k₁ : ℕ) = η ^ (k₂ : ℕ) := by
    have hki : η ^ ((k₁ : ℕ) + (i₁ : ℕ)) = η ^ ((k₂ : ℕ) + (i₁ : ℕ)) := mul_left_cancel₀ hv
      (by simpa using ((hsub ![0, v * η ^ ((k₁ : ℕ) + (i₁ : ℕ)), 1, 0]).mp ⟨by simp, by simp⟩).2)
    rw [pow_add, pow_add] at hki; exact mul_right_cancel₀ (pow_ne_zero _ hη0) hki
  exact Prod.ext (Fin.ext (hη.pow_inj k₁.isLt k₂.isLt hk)) rfl
/-- When `IsPrimitiveRoot η d` and `v ≠ 0`, `p ↦ fermatLine s η v p.1 p.2` is injective. -/
theorem fermatLine_injective (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) :
    Function.Injective (fun p : Fin d × Fin d ↦ fermatLine s η v p.1 p.2) := by
  fin_cases s <;>
    [exact fermatLine0_injective hη; exact fermatLine1_injective hη;
     exact fermatLine2_injective hη hv]
private lemma ncard_setOf_exists_fin_prod {α : Type*} {d : ℕ} {f : Fin d × Fin d → α}
    (hf : Function.Injective f) :
    ({x : α | ∃ p : Fin d × Fin d, x = f p} : Set α).ncard = d ^ 2 := by
  rw [setOf_exists_eq_eq_range, Set.ncard_range_of_injective hf, Nat.card_prod,
    Nat.card_eq_fintype_card, Fintype.card_fin, sq]

/-- When `IsPrimitiveRoot η d`, `fermatFamily0 d η` has cardinality `d ^ 2`. -/
theorem ncard_fermatFamily0 {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    (fermatFamily0 d η).ncard = d ^ 2 :=
  ncard_setOf_exists_fin_prod (fermatLine0_injective hη)
/-- When `IsPrimitiveRoot η d`, `fermatFamily1 d η` has cardinality `d ^ 2`. -/
theorem ncard_fermatFamily1 {d : ℕ} {η : ℂ} (hη : IsPrimitiveRoot η d) :
    (fermatFamily1 d η).ncard = d ^ 2 :=
  ncard_setOf_exists_fin_prod (fermatLine1_injective hη)
/-- When `IsPrimitiveRoot η d` and `v ≠ 0`, `fermatFamily2 d η v` has cardinality `d ^ 2`. -/
theorem ncard_fermatFamily2 {d : ℕ} {η v : ℂ} (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) :
    (fermatFamily2 d η v).ncard = d ^ 2 :=
  ncard_setOf_exists_fin_prod (fermatLine2_injective hη hv)
/-- When `IsPrimitiveRoot η d` and `v ^ d = -1`, `fermatFamily s d η v` has cardinality `d ^ 2`. -/
theorem ncard_fermatFamily (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) :
    (fermatFamily s d η v).ncard = d ^ 2 := by
  fin_cases s <;>
    [exact ncard_fermatFamily0 hη; exact ncard_fermatFamily1 hη;
     exact ncard_fermatFamily2 hη (ne_zero_of_pow_eq_neg_one_complex hv)]

/-- When `IsPrimitiveRoot η d` and `v ≠ 0`, every `fermatColumn s d η v k` has cardinality `d`. -/
theorem ncard_fermatColumn (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ≠ 0) (k : ℕ) : (fermatColumn s d η v k).ncard = d := by
  rw [fermatColumn_def, setOf_exists_eq_eq_range, Set.ncard_range_of_injective]
  · simp
  · intro i₁ i₂ h; dsimp only at h
    have hmod : fermatLine s η v (k % d) (i₁ : ℕ) = fermatLine s η v (k % d) (i₂ : ℕ) := by
      rwa [← fermatLine_mod s hη.pow_eq_one v k i₁, Nat.mod_eq_of_lt i₁.isLt,
        ← fermatLine_mod s hη.pow_eq_one v k i₂, Nat.mod_eq_of_lt i₂.isLt] at h
    have hklt : k % d < d := Nat.mod_lt k (Nat.zero_lt_of_lt i₁.isLt)
    exact (Prod.mk.inj
      (@fermatLine_injective s d η v hη hv (⟨k % d, hklt⟩, i₁) (⟨k % d, hklt⟩, i₂) hmod)).2

/-- For every `1 ≤ d`, `ℂ` contains a primitive `d`-th root of unity. -/
theorem exists_isPrimitiveRoot_complex {d : ℕ} (hd : 1 ≤ d) : ∃ η : ℂ, IsPrimitiveRoot η d :=
  ⟨Complex.exp (2 * Real.pi * Complex.I / d), Complex.isPrimitiveRoot_exp d (by omega)⟩
/-- For every `1 ≤ d`, `ℂ` contains an element `v` satisfying `v ^ d = -1`. -/
theorem exists_pow_eq_neg_one_complex {d : ℕ} (hd : 1 ≤ d) : ∃ v : ℂ, v ^ d = -1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine ⟨Complex.exp (Real.pi * Complex.I / d), ?_⟩
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hd0, Complex.exp_pi_mul_I]

end ExplicitFermatLines

/-! ### Part 4: Skew-line families and maximal number of skew lines `s(X)` -/

section SkewLines

/-- A collection `C` of sets in `ℙ ℂ (Fin 4 → ℂ)` is skew if distinct members are disjoint. -/
def IsSkewFamily (C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : Prop := C.Pairwise Disjoint
/-- Definitional unfolding of `IsSkewFamily`. -/
theorem isSkewFamily_def (C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :
    IsSkewFamily C = C.Pairwise Disjoint := by rfl
@[simp, grind =] theorem isSkewFamily_iff {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} :
    IsSkewFamily C ↔ C.Pairwise Disjoint := by rfl
/-- Passing to a subset preserves `IsSkewFamily`. -/
theorem IsSkewFamily.mono {C₁ C₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (h : C₁ ⊆ C₂) (hC₂ : IsSkewFamily C₂) : IsSkewFamily C₁ := by exact Set.Pairwise.mono h hC₂
/-- The empty family of sets is vacuously skew. -/
theorem isSkewFamily_empty : IsSkewFamily (∅ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :=
  Set.pairwise_empty Disjoint
/-- Any singleton family of sets is vacuously skew. -/
theorem isSkewFamily_singleton (ℓ : Set (ℙ ℂ (Fin 4 → ℂ))) :
    IsSkewFamily ({ℓ} : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) := Set.pairwise_singleton ℓ Disjoint

/-- `C` is a skew family in `ℱ` if `C ⊆ ℱ` and distinct members of `C` are disjoint. -/
def IsSkewFamilyIn (ℱ C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : Prop := C ⊆ ℱ ∧ C.Pairwise Disjoint
/-- Definitional unfolding of `IsSkewFamilyIn`. -/
theorem isSkewFamilyIn_def (ℱ C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :
    IsSkewFamilyIn ℱ C = (C ⊆ ℱ ∧ C.Pairwise Disjoint) := by rfl
@[simp, grind =] theorem isSkewFamilyIn_iff {ℱ C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} :
    IsSkewFamilyIn ℱ C ↔ C ⊆ ℱ ∧ C.Pairwise Disjoint := by rfl
/-- The empty set is a skew subfamily of any `ℱ`. -/
theorem isSkewFamilyIn_empty (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : IsSkewFamilyIn ℱ ∅ :=
  ⟨Set.empty_subset ℱ, Set.pairwise_empty Disjoint⟩

/-- Set of all cardinalities of finite skew subfamilies contained in `ℱ`. -/
def skewCardSet (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : Set ℕ :=
  {n : ℕ | ∃ C : Set (Set (ℙ ℂ (Fin 4 → ℂ))), C.Finite ∧ IsSkewFamilyIn ℱ C ∧ C.ncard = n}
/-- Definitional unfolding of `skewCardSet`. -/
theorem skewCardSet_def (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : skewCardSet ℱ =
    {n : ℕ | ∃ C : Set (Set (ℙ ℂ (Fin 4 → ℂ))),
      C.Finite ∧ IsSkewFamilyIn ℱ C ∧ C.ncard = n} := by rfl
@[simp, grind =] theorem mem_skewCardSet_iff {ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} {n : ℕ} :
    n ∈ skewCardSet ℱ ↔
      ∃ C : Set (Set (ℙ ℂ (Fin 4 → ℂ))), C.Finite ∧ IsSkewFamilyIn ℱ C ∧ C.ncard = n := by rfl

/-- Maximal cardinality `s(ℱ)` of a finite skew subfamily of `ℱ`. -/
noncomputable def maxSkewCard (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : ℕ := sSup (skewCardSet ℱ)
/-- Definitional unfolding of `maxSkewCard`. -/
theorem maxSkewCard_def (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :
    maxSkewCard ℱ = sSup (skewCardSet ℱ) := by rfl
/-- Maximal number `s(F_d)` of pairwise disjoint projective lines on `fermatSurface d`. -/
noncomputable def fermatMaxSkew (d : ℕ) : ℕ := maxSkewCard (fermatLines d)
/-- Definitional unfolding of `fermatMaxSkew`. -/
theorem fermatMaxSkew_def (d : ℕ) : fermatMaxSkew d = maxSkewCard (fermatLines d) := by rfl

/-- Zero always belongs to `skewCardSet ℱ` (witnessed by the empty family). -/
theorem zero_mem_skewCardSet (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : 0 ∈ skewCardSet ℱ :=
  ⟨∅, Set.finite_empty, isSkewFamilyIn_empty ℱ, Set.ncard_empty _⟩
/-- For every family `ℱ`, `skewCardSet ℱ` is nonempty. -/
theorem skewCardSet_nonempty (ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : (skewCardSet ℱ).Nonempty :=
  ⟨0, zero_mem_skewCardSet ℱ⟩
/-- When `ℱ` is finite, `skewCardSet ℱ` is bounded above by `ℱ.ncard`. -/
theorem bddAbove_skewCardSet_of_finite {ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hℱ : ℱ.Finite) :
    BddAbove (skewCardSet ℱ) := by
  refine ⟨ℱ.ncard, ?_⟩; rintro _ ⟨C, _, ⟨hCℱ, _⟩, rfl⟩; exact Set.ncard_le_ncard hCℱ hℱ

/-- When `ℱ` is finite, `maxSkewCard ℱ` is the greatest element of `skewCardSet ℱ`. -/
theorem isGreatest_maxSkewCard_of_finite {ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hℱ : ℱ.Finite) :
    IsGreatest (skewCardSet ℱ) (maxSkewCard ℱ) := by
  have hbdd := bddAbove_skewCardSet_of_finite hℱ
  exact ⟨Nat.sSup_mem (skewCardSet_nonempty ℱ) hbdd, fun _ hn ↦ le_csSup hbdd hn⟩

/-- Whenever `skewCardSet ℱ` is bounded above, every finite skew subfamily `C` of `ℱ` satisfies
`C.ncard ≤ maxSkewCard ℱ`. -/
theorem le_maxSkewCard_of_bddAbove {ℱ C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hbdd : BddAbove (skewCardSet ℱ)) (hCfin : C.Finite) (hC : IsSkewFamilyIn ℱ C) :
    C.ncard ≤ maxSkewCard ℱ := le_csSup hbdd ⟨C, hCfin, hC, rfl⟩
/-- When `ℱ` is finite, every skew subfamily `C` of `ℱ` satisfies `C.ncard ≤ maxSkewCard ℱ`. -/
theorem le_maxSkewCard_of_isSkewFamilyIn {ℱ C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (hℱ : ℱ.Finite) (hC : IsSkewFamilyIn ℱ C) : C.ncard ≤ maxSkewCard ℱ :=
  le_maxSkewCard_of_bddAbove (bddAbove_skewCardSet_of_finite hℱ) (hℱ.subset hC.1) hC

/-- Upper-bound characterization of `maxSkewCard ℱ` for finite `ℱ`. -/
theorem maxSkewCard_le_iff_of_finite {ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hℱ : ℱ.Finite) {m : ℕ} :
    maxSkewCard ℱ ≤ m ↔ ∀ C, IsSkewFamilyIn ℱ C → C.ncard ≤ m := by
  refine ⟨fun hm C hC ↦ (le_maxSkewCard_of_isSkewFamilyIn hℱ hC).trans hm, fun hall ↦ ?_⟩
  obtain ⟨⟨C, _, hC, hcard⟩, _⟩ := isGreatest_maxSkewCard_of_finite hℱ
  exact hcard ▸ hall C hC

/-- Exact-value characterization of `maxSkewCard ℱ = m` for finite `ℱ`. -/
theorem maxSkewCard_eq_iff_of_finite {ℱ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hℱ : ℱ.Finite) {m : ℕ} :
    maxSkewCard ℱ = m ↔
      (∃ C, IsSkewFamilyIn ℱ C ∧ C.ncard = m) ∧ ∀ C, IsSkewFamilyIn ℱ C → C.ncard ≤ m := by
  constructor
  · rintro rfl; obtain ⟨⟨C, _, hC, hcard⟩, _⟩ := isGreatest_maxSkewCard_of_finite hℱ
    exact ⟨⟨C, hC, hcard⟩, fun C' hC' ↦ le_maxSkewCard_of_isSkewFamilyIn hℱ hC'⟩
  · rintro ⟨⟨C, hC, rfl⟩, hall⟩
    exact le_antisymm ((maxSkewCard_le_iff_of_finite hℱ).mpr hall)
      (le_maxSkewCard_of_isSkewFamilyIn hℱ hC)

/-- Monotonicity of `maxSkewCard` under inclusion inside a finite ambient family. -/
theorem maxSkewCard_mono_of_finite {ℱ₁ ℱ₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (h₁₂ : ℱ₁ ⊆ ℱ₂) (h₂ : ℱ₂.Finite) : maxSkewCard ℱ₁ ≤ maxSkewCard ℱ₂ :=
  (maxSkewCard_le_iff_of_finite (h₂.subset h₁₂)).mpr fun _ hC ↦
    le_maxSkewCard_of_isSkewFamilyIn h₂ ⟨hC.1.trans h₁₂, hC.2⟩

/-- Subadditivity of `maxSkewCard` across unions of finite ambient families. -/
theorem maxSkewCard_union_le_of_finite {ℱ₁ ℱ₂ : Set (Set (ℙ ℂ (Fin 4 → ℂ)))}
    (h₁ : ℱ₁.Finite) (h₂ : ℱ₂.Finite) :
    maxSkewCard (ℱ₁ ∪ ℱ₂) ≤ maxSkewCard ℱ₁ + maxSkewCard ℱ₂ := by
  rw [maxSkewCard_le_iff_of_finite (h₁.union h₂)]; intro C hC
  have hdecomp : C = C ∩ ℱ₁ ∪ C ∩ ℱ₂ := by
    rw [← Set.inter_union_distrib_left, Set.inter_eq_self_of_subset_left hC.1]
  have hC₁ : IsSkewFamilyIn ℱ₁ (C ∩ ℱ₁) :=
    ⟨Set.inter_subset_right, hC.2.mono Set.inter_subset_left⟩
  have hC₂ : IsSkewFamilyIn ℱ₂ (C ∩ ℱ₂) :=
    ⟨Set.inter_subset_right, hC.2.mono Set.inter_subset_left⟩
  calc
    C.ncard = (C ∩ ℱ₁ ∪ C ∩ ℱ₂).ncard := congrArg Set.ncard hdecomp
    _ ≤ (C ∩ ℱ₁).ncard + (C ∩ ℱ₂).ncard := Set.ncard_union_le _ _
    _ ≤ maxSkewCard ℱ₁ + maxSkewCard ℱ₂ :=
      Nat.add_le_add (le_maxSkewCard_of_isSkewFamilyIn h₁ hC₁)
        (le_maxSkewCard_of_isSkewFamilyIn h₂ hC₂)

end SkewLines

/-! ### Part 5: Remainder map `r_d`, index maps `ψ_d`, `φ_{d,±}`, diagonals, and `linePairs` -/

section ModularMapsAndDiagonals

/-- Modular remainder map `r_d : ℤ → Fin d` (`[NeZero d]`) sending `a` to `a mod d`. -/
def modRem (d : ℕ) [NeZero d] (a : ℤ) : Fin d :=
  ⟨(a % (d : ℤ)).toNat, by
    have hd : 0 < (d : ℤ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne d))
    have hlt := Int.emod_lt_of_pos a hd; have hnn := Int.emod_nonneg a (ne_of_gt hd); omega⟩
/-- Definitional unfolding of the natural-number value of `modRem d a`. -/
theorem modRem_def (d : ℕ) [NeZero d] (a : ℤ) : (modRem d a : ℕ) = (a % (d : ℤ)).toNat := by rfl
@[simp, grind =] theorem intCast_val_modRem (d : ℕ) [NeZero d] (a : ℤ) :
    ((modRem d a : ℕ) : ℤ) = a % (d : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (Nat.cast_ne_zero.mpr (NeZero.ne d)))
/-- The integer cast of `modRem d a` is congruent to `a` modulo `d`. -/
theorem coe_modRem_modEq (d : ℕ) [NeZero d] (a : ℤ) :
    ((modRem d a : ℕ) : ℤ) ≡ a [ZMOD (d : ℤ)] := by
  rw [intCast_val_modRem]; exact Int.mod_modEq a d
/-- Two integers have the same `modRem d` value iff they are congruent modulo `d`. -/
theorem modRem_eq_iff_modEq {d : ℕ} [NeZero d] {a b : ℤ} :
    modRem d a = modRem d b ↔ a ≡ b [ZMOD (d : ℤ)] := by
  rw [Fin.ext_iff, ← Int.ofNat_inj, intCast_val_modRem, intCast_val_modRem]; rfl
@[simp] theorem modRem_natCast_of_lt {d : ℕ} [NeZero d] {a : ℕ} (ha : a < d) :
    modRem d (a : ℤ) = ⟨a, ha⟩ := by
  ext; simp [modRem_def, Int.emod_eq_of_lt (Nat.cast_nonneg a) (Int.ofNat_lt.mpr ha)]
/-- Reducing `(r : ℤ)` modulo `d` recovers `r : Fin d`. -/
theorem modRem_fin (d : ℕ) [NeZero d] (r : Fin d) : modRem d (r : ℤ) = r :=
  modRem_natCast_of_lt r.isLt

/-- Canonical equivalence `Fin d ≃ ZMod d` for `[NeZero d]` via natural-number representatives. -/
def finEquivZMod (d : ℕ) [NeZero d] : Fin d ≃ ZMod d where
  toFun r := (r : ZMod d)
  invFun z := ⟨z.val, z.val_lt⟩
  left_inv r := by ext; exact ZMod.val_natCast_of_lt r.isLt
  right_inv z := ZMod.natCast_zmod_val z
/-- Evaluation of `finEquivZMod d` on `r : Fin d`. -/
theorem finEquivZMod_apply (d : ℕ) [NeZero d] (r : Fin d) :
    finEquivZMod d r = (r : ZMod d) := by rfl
/-- Evaluation of `(finEquivZMod d).symm` on `z : ZMod d`. -/
theorem finEquivZMod_symm_apply (d : ℕ) [NeZero d] (z : ZMod d) :
    (finEquivZMod d).symm z = ⟨z.val, z.val_lt⟩ := by rfl
@[simp, grind =] theorem finEquivZMod_modRem (d : ℕ) [NeZero d] (a : ℤ) :
    finEquivZMod d (modRem d a) = (a : ZMod d) := by
  rw [finEquivZMod_apply, ← Int.cast_natCast, intCast_val_modRem, ZMod.intCast_mod]
/-- Expressing `modRem d a` via `(finEquivZMod d).symm`. -/
theorem modRem_eq_finEquivZMod_symm (d : ℕ) [NeZero d] (a : ℤ) :
    modRem d a = (finEquivZMod d).symm (a : ZMod d) :=
  ((finEquivZMod d).eq_symm_apply).mpr (finEquivZMod_modRem d a)
/-- Underlying natural-number agreement between `modRem d a` and `(a : ZMod d).val`. -/
theorem val_modRem_eq_zmod_val (d : ℕ) [NeZero d] (a : ℤ) :
    (modRem d a : ℕ) = (a : ZMod d).val := by
  rw [modRem_eq_finEquivZMod_symm, finEquivZMod_symm_apply]

/-- Index map `ψ_d : Fin d × Fin d → Fin d` sending `(k, i) ↦ r_d(k + 2i)`. -/
def psiMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) : Fin d :=
  modRem d ((p.1 : ℤ) + 2 * (p.2 : ℤ))
/-- Definitional unfolding of `psiMap`. -/
theorem psiMap_def (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    psiMap d p = modRem d ((p.1 : ℤ) + 2 * (p.2 : ℤ)) := by rfl
@[simp, grind =] theorem finEquivZMod_psiMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    finEquivZMod d (psiMap d p) = (p.1 : ZMod d) + 2 * (p.2 : ZMod d) := by
  rw [psiMap_def, finEquivZMod_modRem]; push_cast; rfl
/-- Congruence characterization of `psiMap d p = psiMap d q`. -/
theorem psiMap_eq_iff_modEq {d : ℕ} [NeZero d] {p q : Fin d × Fin d} :
    psiMap d p = psiMap d q ↔
      (p.1 : ℤ) + 2 * (p.2 : ℤ) ≡ (q.1 : ℤ) + 2 * (q.2 : ℤ) [ZMOD (d : ℤ)] := modRem_eq_iff_modEq
/-- Anti-diagonal index map `φ_{d,+} : Fin d × Fin d → Fin d` sending `(k, i) ↦ r_d(i + k)`. -/
def phiPlusMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) : Fin d :=
  modRem d ((p.2 : ℤ) + (p.1 : ℤ))
/-- Definitional unfolding of `phiPlusMap`. -/
theorem phiPlusMap_def (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    phiPlusMap d p = modRem d ((p.2 : ℤ) + (p.1 : ℤ)) := by rfl
@[simp, grind =] theorem finEquivZMod_phiPlusMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    finEquivZMod d (phiPlusMap d p) = (p.2 : ZMod d) + (p.1 : ZMod d) := by
  rw [phiPlusMap_def, finEquivZMod_modRem]; push_cast; rfl
/-- Congruence characterization of `phiPlusMap d p = phiPlusMap d q`. -/
theorem phiPlusMap_eq_iff_modEq {d : ℕ} [NeZero d] {p q : Fin d × Fin d} :
    phiPlusMap d p = phiPlusMap d q ↔
      (p.2 : ℤ) + (p.1 : ℤ) ≡ (q.2 : ℤ) + (q.1 : ℤ) [ZMOD (d : ℤ)] := modRem_eq_iff_modEq
/-- Diagonal index map `φ_{d,-} : Fin d × Fin d → Fin d` sending `(k, i) ↦ r_d(i - k)`. -/
def phiMinusMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) : Fin d :=
  modRem d ((p.2 : ℤ) - (p.1 : ℤ))
/-- Definitional unfolding of `phiMinusMap`. -/
theorem phiMinusMap_def (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    phiMinusMap d p = modRem d ((p.2 : ℤ) - (p.1 : ℤ)) := by rfl
@[simp, grind =] theorem finEquivZMod_phiMinusMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    finEquivZMod d (phiMinusMap d p) = (p.2 : ZMod d) - (p.1 : ZMod d) := by
  rw [phiMinusMap_def, finEquivZMod_modRem]; push_cast; rfl
/-- Congruence characterization of `phiMinusMap d p = phiMinusMap d q`. -/
theorem phiMinusMap_eq_iff_modEq {d : ℕ} [NeZero d] {p q : Fin d × Fin d} :
    phiMinusMap d p = phiMinusMap d q ↔
      (p.2 : ℤ) - (p.1 : ℤ) ≡ (q.2 : ℤ) - (q.1 : ℤ) [ZMOD (d : ℤ)] := modRem_eq_iff_modEq
/-- Reversed-difference index map `Fin d × Fin d → Fin d` sending `(k, i) ↦ r_d(k - i)`. -/
def phiRevMinusMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) : Fin d :=
  modRem d ((p.1 : ℤ) - (p.2 : ℤ))
/-- Definitional unfolding of `phiRevMinusMap`. -/
theorem phiRevMinusMap_def (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    phiRevMinusMap d p = modRem d ((p.1 : ℤ) - (p.2 : ℤ)) := by rfl
@[simp, grind =] theorem finEquivZMod_phiRevMinusMap (d : ℕ) [NeZero d] (p : Fin d × Fin d) :
    finEquivZMod d (phiRevMinusMap d p) = (p.1 : ZMod d) - (p.2 : ZMod d) := by
  rw [phiRevMinusMap_def, finEquivZMod_modRem]; push_cast; rfl
/-- Congruence characterization of `phiRevMinusMap d p = phiRevMinusMap d q`. -/
theorem phiRevMinusMap_eq_iff_modEq {d : ℕ} [NeZero d] {p q : Fin d × Fin d} :
    phiRevMinusMap d p = phiRevMinusMap d q ↔
      (p.1 : ℤ) - (p.2 : ℤ) ≡ (q.1 : ℤ) - (q.2 : ℤ) [ZMOD (d : ℤ)] := modRem_eq_iff_modEq

/-- Fiber subfamily `D^s_u = {L^s_{k,i} | ψ_d(k, i) = u}` inside `fermatFamily s d η v`. -/
def diagFamily12 (s : Fin 3) (d : ℕ) [NeZero d] (η v : ℂ) (u : Fin d) :
    Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ p : Fin d × Fin d, psiMap d p = u ∧ ℓ = fermatLine s η v p.1 p.2}
/-- Definitional unfolding of `diagFamily12`. -/
theorem diagFamily12_def (s : Fin 3) (d : ℕ) [NeZero d] (η v : ℂ) (u : Fin d) :
    diagFamily12 s d η v u =
      {ℓ | ∃ p : Fin d × Fin d, psiMap d p = u ∧ ℓ = fermatLine s η v p.1 p.2} := by rfl
@[simp, grind =] theorem mem_diagFamily12_iff {s : Fin 3} {d : ℕ} [NeZero d] {η v : ℂ} {u : Fin d}
    {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} :
    ℓ ∈ diagFamily12 s d η v u ↔
      ∃ p : Fin d × Fin d, psiMap d p = u ∧ ℓ = fermatLine s η v p.1 p.2 := by rfl
/-- `diagFamily12 s d η v u` is contained in `fermatFamily s d η v`. -/
theorem diagFamily12_subset_fermatFamily (s : Fin 3) (d : ℕ) [NeZero d] (η v : ℂ) (u : Fin d) :
    diagFamily12 s d η v u ⊆ fermatFamily s d η v := by
  rintro _ ⟨p, _, rfl⟩; exact mem_fermatFamily_iff.mpr ⟨p, rfl⟩
/-- Anti-diagonal fiber subfamily `D^0_{u,+} = {L^0_{k,i} | φ_{d,+}(k, i) = u}` inside `L^0`. -/
def diagFamily0Plus (d : ℕ) [NeZero d] (η : ℂ) (u : Fin d) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ p : Fin d × Fin d, phiPlusMap d p = u ∧ ℓ = fermatLine0 η p.1 p.2}
/-- Definitional unfolding of `diagFamily0Plus`. -/
theorem diagFamily0Plus_def (d : ℕ) [NeZero d] (η : ℂ) (u : Fin d) : diagFamily0Plus d η u =
    {ℓ | ∃ p : Fin d × Fin d, phiPlusMap d p = u ∧ ℓ = fermatLine0 η p.1 p.2} := by rfl
@[simp, grind =] theorem mem_diagFamily0Plus_iff {d : ℕ} [NeZero d] {η : ℂ} {u : Fin d}
    {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} : ℓ ∈ diagFamily0Plus d η u ↔
      ∃ p : Fin d × Fin d, phiPlusMap d p = u ∧ ℓ = fermatLine0 η p.1 p.2 := by rfl
/-- `diagFamily0Plus d η u` is contained in `fermatFamily0 d η`. -/
theorem diagFamily0Plus_subset_fermatFamily0 (d : ℕ) [NeZero d] (η : ℂ) (u : Fin d) :
    diagFamily0Plus d η u ⊆ fermatFamily0 d η := by rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩
/-- Diagonal fiber subfamily `D^0_{u,-} = {L^0_{k,i} | φ_{d,-}(k, i) = u}` inside `L^0`. -/
def diagFamily0Minus (d : ℕ) [NeZero d] (η : ℂ) (u : Fin d) : Set (Set (ℙ ℂ (Fin 4 → ℂ))) :=
  {ℓ | ∃ p : Fin d × Fin d, phiMinusMap d p = u ∧ ℓ = fermatLine0 η p.1 p.2}
/-- Definitional unfolding of `diagFamily0Minus`. -/
theorem diagFamily0Minus_def (d : ℕ) [NeZero d] (η : ℂ) (u : Fin d) : diagFamily0Minus d η u =
    {ℓ | ∃ p : Fin d × Fin d, phiMinusMap d p = u ∧ ℓ = fermatLine0 η p.1 p.2} := by rfl
@[simp, grind =] theorem mem_diagFamily0Minus_iff {d : ℕ} [NeZero d] {η : ℂ} {u : Fin d}
    {ℓ : Set (ℙ ℂ (Fin 4 → ℂ))} : ℓ ∈ diagFamily0Minus d η u ↔
      ∃ p : Fin d × Fin d, phiMinusMap d p = u ∧ ℓ = fermatLine0 η p.1 p.2 := by rfl
/-- `diagFamily0Minus d η u` is contained in `fermatFamily0 d η`. -/
theorem diagFamily0Minus_subset_fermatFamily0 (d : ℕ) [NeZero d] (η : ℂ) (u : Fin d) :
    diagFamily0Minus d η u ⊆ fermatFamily0 d η := by rintro _ ⟨p, _, rfl⟩; exact ⟨p, rfl⟩

/-- Finite set of index pairs `(k, i) ∈ Fin d × Fin d` with `fermatLine s η v k i ∈ C`. -/
noncomputable def linePairs (s : Fin 3) (d : ℕ) (η v : ℂ)
    (C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) : Finset (Fin d × Fin d) := by
  classical exact Finset.univ.filter fun p ↦ fermatLine s η v p.1 p.2 ∈ C
/-- Definitional unfolding of `linePairs` as a filtered `Finset.univ`. -/
theorem linePairs_def (s : Fin 3) (d : ℕ) (η v : ℂ) (C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :
    linePairs s d η v C = @Finset.filter (Fin d × Fin d) (fun p ↦ fermatLine s η v p.1 p.2 ∈ C)
      (Classical.decPred _) Finset.univ := by simp [linePairs]
@[simp, grind =] theorem mem_linePairs_iff {s : Fin 3} {d : ℕ} {η v : ℂ}
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} {p : Fin d × Fin d} :
    p ∈ linePairs s d η v C ↔ fermatLine s η v p.1 p.2 ∈ C := by simp [linePairs]

/-- When `IsPrimitiveRoot η d` and `v ^ d = -1`, `(linePairs s d η v C).card` equals
`(C ∩ fermatFamily s d η v).ncard`. -/
theorem card_linePairs_eq_ncard_inter (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1) (C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))) :
    (linePairs s d η v C).card = (C ∩ fermatFamily s d η v).ncard := by
  have hinj := fermatLine_injective s hη (ne_zero_of_pow_eq_neg_one_complex hv)
  have himg : (fun p : Fin d × Fin d ↦ fermatLine s η v p.1 p.2) '' (linePairs s d η v C : Set _) =
      C ∩ fermatFamily s d η v := by
    ext ℓ; simp only [Set.mem_image, Finset.mem_coe, mem_linePairs_iff, Set.mem_inter_iff,
      mem_fermatFamily_iff]
    exact ⟨fun ⟨p, hpC, hpℓ⟩ ↦ ⟨hpℓ ▸ hpC, ⟨p, hpℓ.symm⟩⟩,
      fun ⟨hC, ⟨p, hpℓ⟩⟩ ↦ ⟨p, hpℓ ▸ hC, hpℓ.symm⟩⟩
  rw [← himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
/-- When `IsPrimitiveRoot η d`, `v ^ d = -1`, and `C ⊆ fermatFamily s d η v`,
`(linePairs s d η v C).card = C.ncard`. -/
theorem card_linePairs_eq_ncard_of_subset (s : Fin 3) {d : ℕ} {η v : ℂ}
    (hη : IsPrimitiveRoot η d) (hv : v ^ d = -1)
    {C : Set (Set (ℙ ℂ (Fin 4 → ℂ)))} (hC : C ⊆ fermatFamily s d η v) :
    (linePairs s d η v C).card = C.ncard := by
  rw [card_linePairs_eq_ncard_inter s hη hv C, Set.inter_eq_self_of_subset_left hC]

end ModularMapsAndDiagonals

end Papers.arxiv_2403_15666

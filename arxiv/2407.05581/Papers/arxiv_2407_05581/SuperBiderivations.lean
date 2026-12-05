module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liu Shiyuan, Liu Dong, Zhao Yueqiang,
   "Symmetric Biderivations on Complex Semisimple Lie Algebras", arXiv:2407.05581,
   https://arxiv.org/abs/2407.05581v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_05581.FaithfulReduction
public import PaperLib.Algebra.LieSuperalgebra.Basic
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Reductive.Basic

/-!
# Symmetric Super-Biderivations on Lie Superalgebras (`arXiv:2407.05581` §4.6)

Formalizes Section 4.6 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`, lines 680–796), defining graded super-biderivations
and super-symmetric biderivations on a `ZMod 2`-graded Lie superalgebra `ℒ` and proving that
every super-symmetric biderivation on a finite-dimensional perfect complex Lie superalgebra with
reductive even part `ℒ 0` and `dim Z_{ℒ 1}([ℒ 0, ℒ 0]) ≤ 1` is trivial.

## Main declarations

- `Papers.arxiv_2407_05581.IsSuperBiderivation`: parity-`d` graded super-biderivations on
  `(L, ℒ)`.
- `Papers.arxiv_2407_05581.IsSymmetricSuperBiderivation`: super-symmetric biderivations
  satisfying `δ x y = koszulSign i j • δ y x` on homogeneous elements.
- `Papers.arxiv_2407_05581.instEvenLieRing`,
  `Papers.arxiv_2407_05581.instEvenLieAlgebra`,
  `Papers.arxiv_2407_05581.instEvenAmbLieRingModule`,
  `Papers.arxiv_2407_05581.instEvenAmbLieModule`,
  `Papers.arxiv_2407_05581.instEvenOddLieRingModule`,
  `Papers.arxiv_2407_05581.instEvenOddLieModule`: scoped Lie algebra and Lie module structures
  for the even part `ℒ 0` acting on itself, on `L`, and on `ℒ 1`.
- `Papers.arxiv_2407_05581.evenRestrictBilinear`,
  `Papers.arxiv_2407_05581.IsSymmetricSuperBiderivation.isSymmetricBiderivation_evenRestrict`:
  restriction of a super-symmetric biderivation to the even subalgebra `ℒ 0`.
- `Papers.arxiv_2407_05581.symmetric_superBiderivation_eq_zero`: main theorem of Section 4.6.

## Source correspondence

- Section 4.6 (`main.tex`, lines 680–796):
  - Super-biderivation definition (lines 682–687): `IsSuperBiderivation`
  - Even-part remark (lines 687–688): `evenRestrictBilinear`,
    `IsSymmetricSuperBiderivation.isSymmetricBiderivation_evenRestrict`
  - Super-symmetric biderivation definition (lines 694–697): `IsSymmetricSuperBiderivation`
  - Theorem (lines 710–795): `symmetric_superBiderivation_eq_zero`

## Formalization notes

Minor typographical slip corrected in formalization:
- In the proof of the Section 4.6 theorem (`main.tex`, line 741),
  the citation `Proposition \ref{P4.3}` is a misprint for Proposition 3.1 (,
  `bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation`), while Proposition 4.3
  is subsequently invoked on line 765.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti Superalgebra

/-! ### Super-biderivations and super-symmetric biderivations -/

section SuperBiderivations

variable {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- A parity-`d` homogeneous `R`-bilinear map `δ : L →ₗ[R] L →ₗ[R] L` is a
**super-biderivation** of `(L, ℒ)` if it satisfies the graded left and right Leibniz laws on
homogeneous inputs `x ∈ ℒ i`, `y ∈ ℒ j`, `z ∈ ℒ k` (`main.tex` §4.6, eqs. 684–685). -/
def IsSuperBiderivation (d : ZMod 2) (δ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsHomogeneousBilinearMap ℒ d δ ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      δ (LieSuperalgebra.bracket ℒ x y) z =
        koszulSign d i • LieSuperalgebra.bracket ℒ x (δ y z) -
          koszulSign j (d + i) • LieSuperalgebra.bracket ℒ y (δ x z)) ∧
    (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
      δ x (LieSuperalgebra.bracket ℒ y z) =
        koszulSign (d + i) j • LieSuperalgebra.bracket ℒ y (δ x z) -
          koszulSign k (d + i + j) • LieSuperalgebra.bracket ℒ z (δ x y))

theorem isSuperBiderivation_def (d : ZMod 2) (δ : L →ₗ[R] L →ₗ[R] L) :
    IsSuperBiderivation ℒ d δ =
      (IsHomogeneousBilinearMap ℒ d δ ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
          δ (LieSuperalgebra.bracket ℒ x y) z =
            koszulSign d i • LieSuperalgebra.bracket ℒ x (δ y z) -
              koszulSign j (d + i) • LieSuperalgebra.bracket ℒ y (δ x z)) ∧
        (∀ ⦃i j k : ZMod 2⦄ ⦃x y z : L⦄, x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
          δ x (LieSuperalgebra.bracket ℒ y z) =
            koszulSign (d + i) j • LieSuperalgebra.bracket ℒ y (δ x z) -
              koszulSign k (d + i + j) • LieSuperalgebra.bracket ℒ z (δ x y))) := by rfl

@[simp, grind =]
theorem isSuperBiderivation_iff {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L} :
    IsSuperBiderivation ℒ d δ ↔
      IsHomogeneousBilinearMap ℒ d δ ∧
        (∀ (i j k : ZMod 2) (x y z : L), x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
          δ (LieSuperalgebra.bracket ℒ x y) z =
            koszulSign d i • LieSuperalgebra.bracket ℒ x (δ y z) -
              koszulSign j (d + i) • LieSuperalgebra.bracket ℒ y (δ x z)) ∧
        (∀ (i j k : ZMod 2) (x y z : L), x ∈ ℒ i → y ∈ ℒ j → z ∈ ℒ k →
          δ x (LieSuperalgebra.bracket ℒ y z) =
            koszulSign (d + i) j • LieSuperalgebra.bracket ℒ y (δ x z) -
              koszulSign k (d + i + j) • LieSuperalgebra.bracket ℒ z (δ x y)) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 hx hy hz, fun _ _ _ _ _ _ hx hy hz ↦ h3 hx hy hz⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, fun _ _ _ _ _ _ hx hy hz ↦ h2 _ _ _ _ _ _ hx hy hz,
      fun _ _ _ _ _ _ hx hy hz ↦ h3 _ _ _ _ _ _ hx hy hz⟩

/-- A parity-`d` super-biderivation `δ` of `(L, ℒ)` is **super-symmetric** if
`δ(x, y) = (-1)^(|x||y|) • δ(y, x)` for all homogeneous `x ∈ ℒ i`, `y ∈ ℒ j`. -/
def IsSymmetricSuperBiderivation (d : ZMod 2) (δ : L →ₗ[R] L →ₗ[R] L) : Prop :=
  IsSuperBiderivation ℒ d δ ∧
    ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j → δ x y = koszulSign i j • δ y x

theorem isSymmetricSuperBiderivation_def (d : ZMod 2) (δ : L →ₗ[R] L →ₗ[R] L) :
    IsSymmetricSuperBiderivation ℒ d δ =
      (IsSuperBiderivation ℒ d δ ∧
        ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄, x ∈ ℒ i → y ∈ ℒ j →
          δ x y = koszulSign i j • δ y x) := by rfl

@[simp, grind =]
theorem isSymmetricSuperBiderivation_iff {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L} :
    IsSymmetricSuperBiderivation ℒ d δ ↔
      IsSuperBiderivation ℒ d δ ∧
        ∀ (i j : ZMod 2) (x y : L), x ∈ ℒ i → y ∈ ℒ j →
          δ x y = koszulSign i j • δ y x := by
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun _ _ _ _ hx hy ↦ h2 hx hy⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun _ _ _ _ hx hy ↦ h2 _ _ _ _ hx hy⟩

variable {ℒ}

theorem IsSuperBiderivation.isHomogeneous {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSuperBiderivation ℒ d δ) : IsHomogeneousBilinearMap ℒ d δ := hδ.1

theorem IsSuperBiderivation.apply_mem {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSuperBiderivation ℒ d δ) {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    δ x y ∈ ℒ (i + j + d) := hδ.1 hx hy

theorem IsSuperBiderivation.leibniz_left {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSuperBiderivation ℒ d δ) {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hz : z ∈ ℒ k) :
    δ (LieSuperalgebra.bracket ℒ x y) z =
      koszulSign d i • LieSuperalgebra.bracket ℒ x (δ y z) -
        koszulSign j (d + i) • LieSuperalgebra.bracket ℒ y (δ x z) := hδ.2.1 hx hy hz

theorem IsSuperBiderivation.leibniz_right {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSuperBiderivation ℒ d δ) {i j k : ZMod 2} {x y z : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (hz : z ∈ ℒ k) :
    δ x (LieSuperalgebra.bracket ℒ y z) =
      koszulSign (d + i) j • LieSuperalgebra.bracket ℒ y (δ x z) -
        koszulSign k (d + i + j) • LieSuperalgebra.bracket ℒ z (δ x y) := hδ.2.2 hx hy hz

/-- Left graded Leibniz law of a super-biderivation with an arbitrary third argument `z : L`. -/
theorem IsSuperBiderivation.leibniz_left_hom {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSuperBiderivation ℒ d δ) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) (z : L) :
    δ (LieSuperalgebra.bracket ℒ x y) z =
      koszulSign d i • LieSuperalgebra.bracket ℒ x (δ y z) -
        koszulSign j (d + i) • LieSuperalgebra.bracket ℒ y (δ x z) := by
  have h0 := hδ.leibniz_left hx hy (proj_mem ℒ 0 z)
  have h1 := hδ.leibniz_left hx hy (proj_mem ℒ 1 z)
  rw [← proj_zero_add_proj_one ℒ z]
  simp only [map_add, smul_add, h0, h1]
  abel

theorem IsSymmetricSuperBiderivation.isSuperBiderivation {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) : IsSuperBiderivation ℒ d δ := hδ.1

theorem IsSymmetricSuperBiderivation.symm {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) {i j : ZMod 2} {x y : L}
    (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) : δ x y = koszulSign i j • δ y x := hδ.2 hx hy

/-- An even element `x ∈ ℒ 0` commutes symmetrically with every element `y : L` under a
super-symmetric biderivation. -/
theorem IsSymmetricSuperBiderivation.symm_zero_left {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) {x : L} (hx : x ∈ ℒ 0) (y : L) :
    δ x y = δ y x := by
  have h0 := hδ.symm hx (proj_mem ℒ 0 y)
  have h1 := hδ.symm hx (proj_mem ℒ 1 y)
  rw [koszulSign_zero_left, one_smul] at h0 h1
  conv_lhs => rw [← proj_zero_add_proj_one ℒ y]
  conv_rhs => rw [← proj_zero_add_proj_one ℒ y]
  simp only [map_add, LinearMap.add_apply, h0, h1]

/-- An even element `y ∈ ℒ 0` commutes symmetrically with every element `x : L` under a
super-symmetric biderivation. -/
theorem IsSymmetricSuperBiderivation.symm_zero_right {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) (x : L) {y : L} (hy : y ∈ ℒ 0) :
    δ x y = δ y x := (hδ.symm_zero_left hy x).symm

end SuperBiderivations

/-! ### Scoped Lie algebra and Lie module structures on `ℒ 0`, `L`, and `ℒ 1` -/

section EvenLieInstances

variable {R L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Scoped Lie ring structure on the even subspace `↥(ℒ 0)` induced by the superbracket. -/
scoped instance instEvenLieRing : LieRing ↥(ℒ 0) where
  bracket x y := ⟨LieSuperalgebra.bracket ℒ x.1 y.1, by
    simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading x.2 y.2⟩
  add_lie _ _ _ := Subtype.ext (by simp)
  lie_add _ _ _ := Subtype.ext (by simp)
  lie_self x := Subtype.ext (LieSuperalgebra.bracket_self_eq_zero_of_mem_zero ℒ x.2)
  leibniz_lie x y z := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ x.1 (LieSuperalgebra.bracket ℒ y.1 z.1) =
      LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 y.1) z.1 +
        LieSuperalgebra.bracket ℒ y.1 (LieSuperalgebra.bracket ℒ x.1 z.1)
    simpa using LieSuperalgebra.bracket_jacobi z.1 x.2 y.2

open scoped Papers.arxiv_2407_05581 in
/-- Scoped Lie `R`-algebra structure on the even subspace `↥(ℒ 0)`. -/
scoped instance instEvenLieAlgebra : LieAlgebra R ↥(ℒ 0) where
  lie_smul t x y := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ x.1 (t • y).1 = t • LieSuperalgebra.bracket ℒ x.1 y.1
    simp

open scoped Papers.arxiv_2407_05581 in
/-- Scoped Lie ring module structure on the ambient Lie superalgebra `L` over `↥(ℒ 0)`. -/
scoped instance instEvenAmbLieRingModule : LieRingModule ↥(ℒ 0) L where
  bracket x z := LieSuperalgebra.bracket ℒ x.1 z
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  leibniz_lie x y z := by
    change LieSuperalgebra.bracket ℒ x.1 (LieSuperalgebra.bracket ℒ y.1 z) =
      LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 y.1) z +
        LieSuperalgebra.bracket ℒ y.1 (LieSuperalgebra.bracket ℒ x.1 z)
    simpa using LieSuperalgebra.bracket_jacobi z x.2 y.2

open scoped Papers.arxiv_2407_05581 in
/-- Scoped Lie `R`-module structure on `L` over `↥(ℒ 0)`. -/
scoped instance instEvenAmbLieModule : LieModule R ↥(ℒ 0) L where
  smul_lie t x z := by
    change LieSuperalgebra.bracket ℒ (t • x).1 z = t • LieSuperalgebra.bracket ℒ x.1 z
    simp
  lie_smul t x z := by
    change LieSuperalgebra.bracket ℒ x.1 (t • z) = t • LieSuperalgebra.bracket ℒ x.1 z
    simp

open scoped Papers.arxiv_2407_05581 in
/-- Scoped Lie ring module structure on the odd subspace `↥(ℒ 1)` over `↥(ℒ 0)`. -/
scoped instance instEvenOddLieRingModule : LieRingModule ↥(ℒ 0) ↥(ℒ 1) where
  bracket x v := ⟨LieSuperalgebra.bracket ℒ x.1 v.1, by
    simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading x.2 v.2⟩
  add_lie _ _ _ := Subtype.ext (by simp)
  lie_add _ _ _ := Subtype.ext (by simp)
  leibniz_lie x y v := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ x.1 (LieSuperalgebra.bracket ℒ y.1 v.1) =
      LieSuperalgebra.bracket ℒ (LieSuperalgebra.bracket ℒ x.1 y.1) v.1 +
        LieSuperalgebra.bracket ℒ y.1 (LieSuperalgebra.bracket ℒ x.1 v.1)
    simpa using LieSuperalgebra.bracket_jacobi v.1 x.2 y.2

open scoped Papers.arxiv_2407_05581 in
/-- Scoped Lie `R`-module structure on `↥(ℒ 1)` over `↥(ℒ 0)`. -/
scoped instance instEvenOddLieModule : LieModule R ↥(ℒ 0) ↥(ℒ 1) where
  smul_lie t x v := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ (t • x).1 v.1 = t • LieSuperalgebra.bracket ℒ x.1 v.1
    simp
  lie_smul t x v := Subtype.ext <| by
    change LieSuperalgebra.bracket ℒ x.1 (t • v).1 = t • LieSuperalgebra.bracket ℒ x.1 v.1
    simp

end EvenLieInstances

open scoped Papers.arxiv_2407_05581

section EvenLieAPI

variable {R L : Type*} [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L]
  (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

@[simp, grind =]
theorem coe_evenBracket (x y : ↥(ℒ 0)) :
    ((⁅x, y⁆ : ↥(ℒ 0)) : L) = LieSuperalgebra.bracket ℒ x.1 y.1 := by rfl

@[simp, grind =]
theorem evenBracket_amb_apply (x : ↥(ℒ 0)) (z : L) :
    ⁅x, z⁆ = LieSuperalgebra.bracket ℒ x.1 z := by rfl

@[simp, grind =]
theorem coe_evenBracket_odd (x : ↥(ℒ 0)) (v : ↥(ℒ 1)) :
    ((⁅x, v⁆ : ↥(ℒ 1)) : L) = LieSuperalgebra.bracket ℒ x.1 v.1 := by rfl

end EvenLieAPI

/-! ### Even-part biderivation and reductive-splitting bridges -/

section EvenPartBridges

/-- Restriction of an `R`-bilinear map `δ : L →ₗ[R] L →ₗ[R] L` to the even subspace `↥(ℒ 0)`. -/
def evenRestrictBilinear {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) (δ : L →ₗ[R] L →ₗ[R] L) :
    ↥(ℒ 0) →ₗ[R] ↥(ℒ 0) →ₗ[R] L :=
  LinearMap.mk₂ R (fun x y : ↥(ℒ 0) ↦ δ x.1 y.1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

theorem evenRestrictBilinear_def {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) (δ : L →ₗ[R] L →ₗ[R] L) :
    evenRestrictBilinear ℒ δ =
      LinearMap.mk₂ R (fun x y : ↥(ℒ 0) ↦ δ x.1 y.1)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) := by rfl

@[simp, grind =]
theorem evenRestrictBilinear_apply {R L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
    (ℒ : ZMod 2 → Submodule R L) (δ : L →ₗ[R] L →ₗ[R] L) (x y : ↥(ℒ 0)) :
    evenRestrictBilinear ℒ δ x y = δ x.1 y.1 := by rfl

/-- Restricting a parity-`d` super-biderivation of `(L, ℒ)` to `ℒ 0 × ℒ 0` produces an ordinary
module-valued Lie biderivation from `↥(ℒ 0)` to `L`, for either parity `d ∈ {0, 1}`. -/
theorem IsSuperBiderivation.isBiderivation_evenRestrict {R L : Type*} [CommRing R]
    [Invertible (2 : R)] [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSuperBiderivation ℒ d δ) : IsBiderivation (evenRestrictBilinear ℒ δ) := by
  refine (isBiderivation_iff).mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simpa [coe_evenBracket, evenBracket_amb_apply] using hδ.leibniz_left x.2 y.2 z.2
  · simpa [coe_evenBracket, evenBracket_amb_apply] using hδ.leibniz_right x.2 y.2 z.2

/-- Restricting a super-symmetric biderivation of `(L, ℒ)` to `ℒ 0 × ℒ 0` produces an ordinary
symmetric Lie biderivation from `↥(ℒ 0)` to `L`, for either parity `d ∈ {0, 1}`. -/
theorem IsSymmetricSuperBiderivation.isSymmetricBiderivation_evenRestrict {R L : Type*}
    [CommRing R] [Invertible (2 : R)] [AddCommGroup L] [Module R L] (ℒ : ZMod 2 → Submodule R L)
    [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ] {d : ZMod 2} {δ : L →ₗ[R] L →ₗ[R] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) :
    IsSymmetricBiderivation (evenRestrictBilinear ℒ δ) := by
  refine (isSymmetricBiderivation_iff).mpr
    ⟨hδ.isSuperBiderivation.isBiderivation_evenRestrict ℒ, fun x y ↦ ?_⟩
  simpa using hδ.symm x.2 y.2

section ReductiveEven

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
  [FiniteDimensional K L] (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ]
  [LieSuperalgebra K ℒ] [LieAlgebra.HasCentralRadical K ↥(ℒ 0)]

/-- When `ℒ 0` is reductive (`HasCentralRadical`), its derived ideal `[ℒ 0, ℒ 0]` has
nondegenerate Killing form (`LieAlgebra.IsKilling`). -/
theorem isKilling_derivedSeries_even :
    LieAlgebra.IsKilling K (LieAlgebra.derivedSeries K ↥(ℒ 0) 1) :=
  TauCeti.isKilling_derivedSeries

/-- When `ℒ 0` is reductive (`HasCentralRadical`), its derived ideal `[ℒ 0, ℒ 0]` is semisimple. -/
theorem isSemisimple_derivedSeries_even :
    LieAlgebra.IsSemisimple K (LieAlgebra.derivedSeries K ↥(ℒ 0) 1) := by
  have _inst : LieAlgebra.IsKilling K (LieAlgebra.derivedSeries K ↥(ℒ 0) 1) :=
    isKilling_derivedSeries_even ℒ
  exact inferInstance

/-- When `ℒ 0` is reductive (`HasCentralRadical`), `ℒ 0` splits internally as
`center ℒ 0 ⊕ [ℒ 0, ℒ 0]`. -/
theorem isCompl_center_derivedSeries_even :
    IsCompl (LieAlgebra.center K ↥(ℒ 0)) (LieAlgebra.derivedSeries K ↥(ℒ 0) 1) :=
  TauCeti.isCompl_center_derivedSeries K ↥(ℒ 0)

end ReductiveEven

end EvenPartBridges

/-! ### Section 4.6 Main Theorem: Super-symmetric biderivations vanish -/

section MainTheorem

private theorem one_le_finrank_of_isIrreducible {K g V : Type*} [Field K] [LieRing g]
    [AddCommGroup V] [Module K V] [LieRingModule g V]
    [LieModule.IsIrreducible K g V] [FiniteDimensional K V] :
    1 ≤ Module.finrank K V := by
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    have hbot_top : (⊥ : LieSubmodule K g V) = ⊤ := by
      ext v
      simp [Subsingleton.elim v 0]
    exact (IsSimpleOrder.bot_ne_top : (⊥ : LieSubmodule K g V) ≠ ⊤) hbot_top
  exact Module.finrank_pos

private theorem isTrivial_of_finrank_le_one_of_isKilling {K g V : Type*} [Field K] [LieRing g]
    [LieAlgebra K g] [LieAlgebra.IsKilling K g] [AddCommGroup V] [Module K V] [LieRingModule g V]
    [LieModule K g V] [FiniteDimensional K V] (hdim : Module.finrank K V ≤ 1) :
    ∀ (x : g) (v : V), ⁅x, v⁆ = 0 := by
  by_cases hsub : Subsingleton V
  · intro _ _
    exact Subsingleton.elim _ _
  have hnt : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hdim1 : Module.finrank K V = 1 := le_antisymm hdim Module.finrank_pos
  have hspan : Submodule.span K ({v₀} : Set V) = ⊤ :=
    (finrank_eq_one_iff_of_ne_zero v₀ hv₀).mp hdim1
  have hmem (u : V) : ∃ a : K, a • v₀ = u := by
    have hu : u ∈ Submodule.span K ({v₀} : Set V) := by rw [hspan]; trivial
    exact Submodule.mem_span_singleton.mp hu
  have hbr_zero (x y : g) : ⁅⁅x, y⁆, v₀⁆ = 0 := by
    obtain ⟨a, ha⟩ := hmem ⁅x, v₀⁆
    obtain ⟨b, hb⟩ := hmem ⁅y, v₀⁆
    have hleib : ⁅⁅x, y⁆, v₀⁆ = ⁅x, ⁅y, v₀⁆⁆ - ⁅y, ⁅x, v₀⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie x y v₀).symm
    rw [hleib, ← ha, ← hb, lie_smul, lie_smul, ← ha, ← hb, smul_smul, smul_smul, mul_comm b a,
      sub_self]
  have hperf : LieAlgebra.derivedSeries K g 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling (K := K) (L := g)
  have hv₀_zero (z : g) : ⁅z, v₀⁆ = 0 := by
    have hz : z ∈ (LieAlgebra.derivedSeries K g 1 : Submodule K g) := by rw [hperf]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, y, rfl⟩ := h
      exact hbr_zero x y
    | zero => exact zero_lie _
    | add _ _ _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul _ _ _ ha => rw [smul_lie, ha, smul_zero]
  intro z v
  obtain ⟨c, rfl⟩ := hmem v
  rw [lie_smul, hv₀_zero z, smul_zero]

private theorem isFaithfulModule_of_isIrreducible_of_one_lt_finrank {K g V : Type*} [Field K]
    [LieRing g] [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V]
    [LieModule K g V] [LieModule.IsIrreducible K g V] [FiniteDimensional K V]
    (hdim : 1 < Module.finrank K V) :
    IsFaithfulModule K g V := by
  rw [isFaithfulModule_def]
  refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun htop ↦ ?_
  have htriv : ∀ (x : g) (v : V), ⁅x, v⁆ = 0 := fun x v ↦
    (LieModule.mem_maxTrivSubmodule K g V v).mp (by rw [htop]; trivial) x
  have hpos : 0 < Module.finrank K V := lt_trans zero_lt_one hdim
  have hnt : Nontrivial V := Module.finrank_pos_iff.mp hpos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let S : LieSubmodule K g V :=
    { Submodule.span K ({v₀} : Set V) with
      lie_mem := fun {x m} _ ↦ by
        rw [htriv x m]
        exact Submodule.zero_mem _ }
  have hS_ne_bot : S ≠ ⊥ := by
    intro hbot
    have hv₀_mem : v₀ ∈ S := Submodule.subset_span rfl
    rw [hbot, LieSubmodule.mem_bot] at hv₀_mem
    exact hv₀ hv₀_mem
  have hS_top : S = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top S).resolve_left hS_ne_bot
  have hfin_le : Module.finrank K V ≤ 1 := by
    have htop_sub : Submodule.span K ({v₀} : Set V) = ⊤ := by
      have := congrArg LieSubmodule.toSubmodule hS_top
      simpa [S] using this
    rw [← finrank_top K V, ← htop_sub]
    exact (finrank_span_singleton hv₀).le
  exact (not_le_of_gt hdim) hfin_le

/-- **Section 4.6 Theorem (`main.tex` lines 710–795)**: let `L = ℒ 0 ⊕ ℒ 1` be a finite-dimensional
perfect complex Lie superalgebra with reductive even part `ℒ 0` (`HasCentralRadical`), and let
`g₀ = [ℒ 0, ℒ 0]`. If `dim Z_{ℒ 1}(g₀) ≤ 1`, then every super-symmetric biderivation `δ` of
`(L, ℒ)` is zero. -/
theorem symmetric_superBiderivation_eq_zero
    {L : Type*} [AddCommGroup L] [Module ℂ L] [FiniteDimensional ℂ L]
    (ℒ : ZMod 2 → Submodule ℂ L) [DirectSum.Decomposition ℒ] [LieSuperalgebra ℂ ℒ]
    (hperf : LieSuperalgebra.derivedSubmodule ℒ = ⊤)
    [LieAlgebra.HasCentralRadical ℂ ↥(ℒ 0)]
    (hcent_dim : Module.finrank ℂ
      (LieModule.maxTrivSubmodule ℂ (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1) ↥(ℒ 1)) ≤ 1)
    {d : ZMod 2} {δ : L →ₗ[ℂ] L →ₗ[ℂ] L}
    (hδ : IsSymmetricSuperBiderivation ℒ d δ) : δ = 0 := by
  let g₀ : LieIdeal ℂ ↥(ℒ 0) := LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1
  have _instKilling_g₀ : LieAlgebra.IsKilling ℂ g₀ := isKilling_derivedSeries_even ℒ
  have _instSemi_g₀ : LieAlgebra.IsSemisimple ℂ g₀ := isSemisimple_derivedSeries_even ℒ
  have hcompl_even : IsCompl (LieAlgebra.center ℂ ↥(ℒ 0)) g₀ :=
    isCompl_center_derivedSeries_even ℒ
  have hδ_even : IsSymmetricBiderivation (evenRestrictBilinear ℒ δ) :=
    hδ.isSymmetricBiderivation_evenRestrict ℒ
  -- Step 1: `δ(g₀, g₀) = 0` (Theorem 3.2) and `δ(g₀, c) = 0` (Proposition 4.2),
  -- hence `δ(g₀, ℒ 0) = 0`.
  have h_g₀_g₀ : ∀ x y : g₀, δ x.1.1 y.1.1 = 0 := by
    let δ₀₀ : g₀ →ₗ[ℂ] g₀ →ₗ[ℂ] L :=
      LinearMap.mk₂ ℂ (fun x y : g₀ ↦ δ x.1.1 y.1.1)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have hδ₀₀ : IsSymmetricBiderivation δ₀₀ := by
      refine isSymmetricBiderivation_iff.mpr
        ⟨isBiderivation_iff.mpr ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
      · simpa [δ₀₀] using hδ.1.leibniz_left x.1.2 y.1.2 z.1.2
      · simpa [δ₀₀] using hδ.1.leibniz_right x.1.2 y.1.2 z.1.2
      · simpa [δ₀₀] using hδ.symm x.1.2 y.1.2
    have h0 := symmetric_biderivation_semisimple_eq_zero hδ₀₀
    intro x y
    exact LinearMap.congr_fun (LinearMap.congr_fun h0 x) y
  have h_g₀_center : ∀ x : g₀, ∀ c ∈ LieAlgebra.center ℂ ↥(ℒ 0), δ x.1.1 c.1 = 0 := by
    intro x c hc
    exact hδ_even.apply_derivedSeries_center_eq_zero x.2 hc
  have h_g₀_even (x : g₀) (y : ↥(ℒ 0)) : δ x.1.1 y.1 = 0 := by
    have hy : y ∈ LieAlgebra.center ℂ ↥(ℒ 0) ⊔ g₀ := by
      rw [hcompl_even.sup_eq_top]; trivial
    obtain ⟨c, hc, g, hg, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hy
    rw [Submodule.coe_add, map_add, h_g₀_center x c hc, h_g₀_g₀ x ⟨g, hg⟩, add_zero]
  -- Step 2: `δ(g₀, ℒ 1) = 0` and `δ(ℒ 1, g₀) = 0` via Proposition 3.1.
  have h_g₀_odd : ∀ x : g₀, ∀ v : ↥(ℒ 1), δ x.1.1 v.1 = 0 := by
    let δ₀₁ : g₀ →ₗ[ℂ] ↥(ℒ 1) →ₗ[ℂ] L :=
      LinearMap.mk₂ ℂ (fun (x : g₀) (v : ↥(ℒ 1)) ↦ δ x.1.1 v.1)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have h0 : δ₀₁ = 0 := by
      refine bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation
        (g := g₀) (V := ↥(ℒ 1)) (W := L) (δ := δ₀₁) (fun x y v ↦ ?_) (fun v x y ↦ ?_)
      · have hr := hδ.1.leibniz_right x.1.2 y.1.2 v.2
        have hxy : δ x.1.1 y.1.1 = 0 := h_g₀_g₀ x y
        change δ x.1.1 (LieSuperalgebra.bracket ℒ y.1.1 v.1) =
          LieSuperalgebra.bracket ℒ y.1.1 (δ x.1.1 v.1)
        simp only [add_zero, koszulSign_zero_right, one_smul] at hr
        rw [hr, hxy, map_zero, smul_zero, sub_zero]
      · have hl := hδ.1.leibniz_left x.1.2 y.1.2 v.2
        change δ (LieSuperalgebra.bracket ℒ x.1.1 y.1.1) v.1 =
          LieSuperalgebra.bracket ℒ x.1.1 (δ y.1.1 v.1) -
            LieSuperalgebra.bracket ℒ y.1.1 (δ x.1.1 v.1)
        rw [hl, koszulSign_zero_right, one_smul, add_zero, koszulSign_zero_left, one_smul]
    intro x v
    exact LinearMap.congr_fun (LinearMap.congr_fun h0 x) v
  have h_odd_g₀ (v : ↥(ℒ 1)) (x : g₀) : δ v.1 x.1.1 = 0 := by
    rw [hδ.symm_zero_right v.1 x.1.2, h_g₀_odd x v]
  -- Step 3: `δ(ℒ 1, ℒ 1) = 0` via Weyl's theorem, Proposition 4.3, and `koszulSign 1 1 = -1`.
  have h_odd_odd_homL (x : g₀) (w v : ↥(ℒ 1)) :
      δ (LieSuperalgebra.bracket ℒ x.1.1 w.1) v.1 =
        LieSuperalgebra.bracket ℒ x.1.1 (δ w.1 v.1) := by
    have hl := hδ.1.leibniz_left x.1.2 w.2 v.2
    rw [hl, h_g₀_odd x v, map_zero, smul_zero, sub_zero, koszulSign_zero_right, one_smul]
  have h_odd_odd_homR (x : g₀) (v w : ↥(ℒ 1)) :
      δ v.1 (LieSuperalgebra.bracket ℒ x.1.1 w.1) =
        LieSuperalgebra.bracket ℒ x.1.1 (δ v.1 w.1) := by
    have hbr_mem : LieSuperalgebra.bracket ℒ x.1.1 w.1 ∈ ℒ 1 := by
      simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading x.1.2 w.2
    rw [hδ.symm v.2 hbr_mem, koszulSign_one_one, Units.smul_def,
      h_odd_odd_homL x w v, hδ.symm w.2 v.2, koszulSign_one_one, Units.smul_def]
    simp only [Units.val_neg, Units.val_one, neg_smul, one_smul, map_neg, neg_neg]
  have h_odd_odd : ∀ v w : ↥(ℒ 1), δ v.1 w.1 = 0 := by
    obtain ⟨k, V, hV_int, hV_irr⟩ :=
      weyl_exists_isInternal_isIrreducible (K := ℂ) (L := g₀) (V := ↥(ℒ 1))
    have htriv_of_le (i : Fin k) (hle : Module.finrank ℂ (V i) ≤ 1) :
        ∀ (x : g₀) (u : V i), ⁅x, u⁆ = 0 :=
      isTrivial_of_finrank_le_one_of_isKilling hle
    have hle_maxTriv (i : Fin k) (hle : Module.finrank ℂ (V i) ≤ 1) :
        (V i).toSubmodule ≤
          (LieModule.maxTrivSubmodule ℂ g₀ ↥(ℒ 1)).toSubmodule := by
      intro u hu
      rw [LieSubmodule.mem_toSubmodule, LieModule.mem_maxTrivSubmodule]
      intro x
      have h0 : ⁅x, (⟨u, hu⟩ : V i)⁆ = 0 := htriv_of_le i hle x ⟨u, hu⟩
      exact congrArg Subtype.val h0
    have h_unique_one : ∀ i j : Fin k,
        Module.finrank ℂ (V i) ≤ 1 → Module.finrank ℂ (V j) ≤ 1 → i = j := by
      intro i j hi hj
      by_contra hne
      have _instI : LieModule.IsIrreducible ℂ g₀ (V i) := hV_irr i
      have _instJ : LieModule.IsIrreducible ℂ g₀ (V j) := hV_irr j
      have hi1 : Module.finrank ℂ (V i) = 1 :=
        le_antisymm hi (one_le_finrank_of_isIrreducible (g := g₀))
      have hj1 : Module.finrank ℂ (V j) = 1 :=
        le_antisymm hj (one_le_finrank_of_isIrreducible (g := g₀))
      have hdisj : Disjoint (V i).toSubmodule (V j).toSubmodule :=
        hV_int.submodule_iSupIndep.pairwiseDisjoint hne
      have hsup_le : (V i).toSubmodule ⊔ (V j).toSubmodule ≤
          (LieModule.maxTrivSubmodule ℂ g₀ ↥(ℒ 1)).toSubmodule :=
        sup_le (hle_maxTriv i hi) (hle_maxTriv j hj)
      have hfin_sup : Module.finrank ℂ ↥((V i).toSubmodule ⊔ (V j).toSubmodule) = 2 := by
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq (V i).toSubmodule (V j).toSubmodule
        rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
        have hfi : Module.finrank ℂ ↥(V i).toSubmodule = 1 := by
          rw [← hi1]
          exact LinearEquiv.finrank_eq
            { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        have hfj : Module.finrank ℂ ↥(V j).toSubmodule = 1 := by
          rw [← hj1]
          exact LinearEquiv.finrank_eq
            { toFun := fun x ↦ ⟨x.1, x.2⟩, invFun := fun x ↦ ⟨x.1, x.2⟩,
              left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
              map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
        omega
      have h2_le : 2 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ g₀ ↥(ℒ 1)) :=
        calc 2 = Module.finrank ℂ ↥((V i).toSubmodule ⊔ (V j).toSubmodule) := hfin_sup.symm
          _ ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ g₀ ↥(ℒ 1)) :=
            Submodule.finrank_mono hsup_le
      have hcent' : Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ g₀ ↥(ℒ 1)) ≤ 1 := hcent_dim
      omega
    have hcomp_gt_right (i j : Fin k) (hj : 1 < Module.finrank ℂ (V j))
        (v : V i) (w : V j) : δ (v : ↥(ℒ 1)).1 (w : ↥(ℒ 1)).1 = 0 := by
      have _instIrrJ : LieModule.IsIrreducible ℂ g₀ (V j) := hV_irr j
      have hfaith : IsFaithfulModule ℂ g₀ (V j) :=
        isFaithfulModule_of_isIrreducible_of_one_lt_finrank hj
      let δij : V i →ₗ[ℂ] V j →ₗ[ℂ] L :=
        LinearMap.mk₂ ℂ (fun (a : V i) (b : V j) ↦ δ (a : ↥(ℒ 1)).1 (b : ↥(ℒ 1)).1)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
          (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
      have h0 : δij = 0 := by
        refine bilinear_eq_zero_of_isLieModuleHom_of_isFaithful
          (g := g₀) (W := V i) (V := V j) (U := L) hfaith (fun a x b ↦ ?_) (fun b x a ↦ ?_)
        · exact h_odd_odd_homR x (a : ↥(ℒ 1)) (b : ↥(ℒ 1))
        · exact h_odd_odd_homL x (a : ↥(ℒ 1)) (b : ↥(ℒ 1))
      exact LinearMap.congr_fun (LinearMap.congr_fun h0 v) w
    have hcomp (i j : Fin k) (v : V i) (w : V j) :
        δ (v : ↥(ℒ 1)).1 (w : ↥(ℒ 1)).1 = 0 := by
      by_cases hj : 1 < Module.finrank ℂ (V j)
      · exact hcomp_gt_right i j hj v w
      · by_cases hi : 1 < Module.finrank ℂ (V i)
        · have hji := hcomp_gt_right j i hi w v
          rw [hδ.symm (v : ↥(ℒ 1)).2 (w : ↥(ℒ 1)).2, hji, smul_zero]
        · have hij : i = j := h_unique_one i j (not_lt.mp hi) (not_lt.mp hj)
          subst hij
          have _instIrrI : LieModule.IsIrreducible ℂ g₀ (V i) := hV_irr i
          have hi1 : Module.finrank ℂ (V i) = 1 :=
            le_antisymm (not_lt.mp hi) (one_le_finrank_of_isIrreducible (g := g₀))
          by_cases hw0 : w = 0
          · simp [hw0]
          · have hspan : Submodule.span ℂ ({w} : Set (V i)) = ⊤ :=
              (finrank_eq_one_iff_of_ne_zero w hw0).mp hi1
            have hv_mem : v ∈ Submodule.span ℂ ({w} : Set (V i)) := by rw [hspan]; trivial
            obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv_mem
            have hww_neg : δ (w : ↥(ℒ 1)).1 (w : ↥(ℒ 1)).1 =
                -δ (w : ↥(ℒ 1)).1 (w : ↥(ℒ 1)).1 := by
              have hs := hδ.symm (w : ↥(ℒ 1)).2 (w : ↥(ℒ 1)).2
              simpa [koszulSign_one_one] using hs
            have hww0 : δ (w : ↥(ℒ 1)).1 (w : ↥(ℒ 1)).1 = 0 := by
              have h2 : (2 : ℂ) • δ (w : ↥(ℒ 1)).1 (w : ↥(ℒ 1)).1 = 0 := by
                rw [two_smul]
                conv_lhs => rhs; rw [hww_neg]
                exact add_neg_cancel _
              have h2' := congrArg (fun u : L ↦ (2 : ℂ)⁻¹ • u) h2
              simpa [smul_smul] using h2'
            rw [← ha]
            change δ (a • (w : ↥(ℒ 1)).1) (w : ↥(ℒ 1)).1 = 0
            rw [map_smul, LinearMap.smul_apply, hww0, smul_zero]
    intro v w
    have hv_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV_int v).symm
    have hw_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hV_int w).symm
    calc δ v.1 w.1
        = δ (∑ i : Fin k, (hV_int.lieModuleProjection i v).1)
            (∑ j : Fin k, (hV_int.lieModuleProjection j w).1) := by
          conv_lhs => rw [hv_sum, hw_sum]
          simp only [Submodule.coe_sum]
      _ = ∑ j : Fin k, ∑ i : Fin k,
            δ (hV_int.lieModuleProjection i v).1 (hV_int.lieModuleProjection j w).1 := by
          simp only [map_sum, LinearMap.sum_apply]
      _ = ∑ _j : Fin k, ∑ _i : Fin k, (0 : L) := by
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          have hmi : hV_int.lieModuleProjection i v ∈ V i := by
            rw [← DirectSum.IsInternal.lieModuleProjection_range hV_int i]
            exact ⟨v, rfl⟩
          have hmj : hV_int.lieModuleProjection j w ∈ V j := by
            rw [← DirectSum.IsInternal.lieModuleProjection_range hV_int j]
            exact ⟨w, rfl⟩
          exact hcomp i j ⟨hV_int.lieModuleProjection i v, hmi⟩
            ⟨hV_int.lieModuleProjection j w, hmj⟩
      _ = 0 := by simp
  -- Step 4: Project `[L, L] = ⊤` onto `ℒ 0` to decompose `ℒ 0 = g₀ + [ℒ 1, ℒ 1]`,
  -- then kill `δ(c, ℒ 1)`, `δ(ℒ 1, c)`, and `δ(c₁, c₂)` for `c, c₁, c₂ ∈ center ℂ ↥(ℒ 0)`.
  let S₁ : Submodule ℂ L :=
    Submodule.span ℂ {z : L | ∃ u v : ↥(ℒ 1), LieSuperalgebra.bracket ℒ u.1 v.1 = z}
  have h_even_decomp (x : ↥(ℒ 0)) : ∃ g : g₀, ∃ s ∈ S₁, x.1 = g.1.1 + s := by
    let G₀ : Submodule ℂ L := (g₀.toSubmodule).map (ℒ 0).subtype
    have hproj_mem : ∀ y ∈ LieSuperalgebra.derivedSubmodule ℒ, proj ℒ 0 y ∈ G₀ ⊔ S₁ := by
      intro y hy
      rw [LieSuperalgebra.derivedSubmodule_def] at hy
      induction hy using Submodule.span_induction with
      | mem _ h =>
        obtain ⟨a, b, rfl⟩ := h
        let a₀ := proj ℒ 0 a
        let a₁ := proj ℒ 1 a
        let b₀ := proj ℒ 0 b
        let b₁ := proj ℒ 1 b
        have ha : a = a₀ + a₁ := (proj_zero_add_proj_one ℒ a).symm
        have hb : b = b₀ + b₁ := (proj_zero_add_proj_one ℒ b).symm
        have ha₀ : a₀ ∈ ℒ 0 := proj_mem ℒ 0 a
        have ha₁ : a₁ ∈ ℒ 1 := proj_mem ℒ 1 a
        have hb₀ : b₀ ∈ ℒ 0 := proj_mem ℒ 0 b
        have hb₁ : b₁ ∈ ℒ 1 := proj_mem ℒ 1 b
        have hp00 : proj ℒ 0 (LieSuperalgebra.bracket ℒ a₀ b₀) ∈ G₀ ⊔ S₁ := by
          have hmem0 : LieSuperalgebra.bracket ℒ a₀ b₀ ∈ ℒ 0 := by
            simpa only [zero_add] using LieSuperalgebra.bracket_mem_grading ha₀ hb₀
          rw [proj_of_mem_same ℒ hmem0]
          refine Submodule.mem_sup_left ⟨⁅(⟨a₀, ha₀⟩ : ↥(ℒ 0)), ⟨b₀, hb₀⟩⁆, ?_, rfl⟩
          change ⁅(⟨a₀, ha₀⟩ : ↥(ℒ 0)), ⟨b₀, hb₀⟩⁆ ∈
            (LieAlgebra.derivedSeries ℂ ↥(ℒ 0) 1 : Submodule ℂ ↥(ℒ 0))
          rw [LieAlgebra.coe_derivedSeries_one_eq]
          exact Submodule.subset_span ⟨⟨a₀, ha₀⟩, ⟨b₀, hb₀⟩, rfl⟩
        have hp01 : proj ℒ 0 (LieSuperalgebra.bracket ℒ a₀ b₁) = 0 :=
          proj_of_mem_ne ℒ (by simpa only [zero_add] using
            LieSuperalgebra.bracket_mem_grading ha₀ hb₁) (by decide)
        have hp10 : proj ℒ 0 (LieSuperalgebra.bracket ℒ a₁ b₀) = 0 :=
          proj_of_mem_ne ℒ (by simpa only [add_zero] using
            LieSuperalgebra.bracket_mem_grading ha₁ hb₀) (by decide)
        have hp11 : proj ℒ 0 (LieSuperalgebra.bracket ℒ a₁ b₁) ∈ G₀ ⊔ S₁ := by
          have hmem0 : LieSuperalgebra.bracket ℒ a₁ b₁ ∈ ℒ 0 := by
            simpa only [show (1 : ZMod 2) + 1 = 0 by decide] using
              LieSuperalgebra.bracket_mem_grading ha₁ hb₁
          rw [proj_of_mem_same ℒ hmem0]
          exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩, rfl⟩)
        have hbr : proj ℒ 0 (LieSuperalgebra.bracket ℒ a b) =
            proj ℒ 0 (LieSuperalgebra.bracket ℒ a₀ b₀) +
              proj ℒ 0 (LieSuperalgebra.bracket ℒ a₁ b₁) := by
          conv_lhs => rw [ha, hb]
          simp only [map_add, LinearMap.add_apply, hp01, hp10, add_zero, zero_add]
        rw [hbr]
        exact add_mem hp00 hp11
      | zero => simp
      | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
      | smul _ _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
    have hproj := hproj_mem x.1 (by rw [hperf]; trivial)
    rw [proj_of_mem_same ℒ x.2] at hproj
    rcases Submodule.mem_sup.mp hproj with ⟨g', hg', s, hs, hgs⟩
    obtain ⟨g, hg, rfl⟩ := hg'
    exact ⟨⟨g, hg⟩, s, hs, hgs.symm⟩
  have h_span_on_odd (s : L) (hs : s ∈ S₁) (w : ↥(ℒ 1)) : δ s w.1 = 0 := by
    induction hs using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, v, rfl⟩ := h
      have hl := hδ.1.leibniz_left u.2 v.2 w.2
      rw [hl, h_odd_odd v w, h_odd_odd u w, map_zero, map_zero, smul_zero, smul_zero, sub_zero]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul _ _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have h_center_odd (c : ↥(ℒ 0)) (_ : c ∈ LieAlgebra.center ℂ ↥(ℒ 0)) (w : ↥(ℒ 1)) :
      δ c.1 w.1 = 0 := by
    obtain ⟨g, s, hs, hc_eq⟩ := h_even_decomp c
    rw [hc_eq, map_add, LinearMap.add_apply, h_g₀_odd g w, h_span_on_odd s hs w, add_zero]
  have h_even_odd (x : ↥(ℒ 0)) (w : ↥(ℒ 1)) : δ x.1 w.1 = 0 := by
    have hx : x ∈ LieAlgebra.center ℂ ↥(ℒ 0) ⊔ g₀ := by
      rw [hcompl_even.sup_eq_top]; trivial
    obtain ⟨c, hc, g, hg, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
    rw [Submodule.coe_add, map_add, LinearMap.add_apply, h_center_odd c hc w,
      h_g₀_odd ⟨g, hg⟩ w, add_zero]
  have h_odd_even (w : ↥(ℒ 1)) (x : ↥(ℒ 0)) : δ w.1 x.1 = 0 := by
    rw [hδ.symm_zero_right w.1 x.2, h_even_odd x w]
  have h_span_on_even (s : L) (hs : s ∈ S₁) (y : ↥(ℒ 0)) : δ s y.1 = 0 := by
    induction hs using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨u, v, rfl⟩ := h
      have hl := hδ.1.leibniz_left u.2 v.2 y.2
      rw [hl, h_odd_even v y, h_odd_even u y, map_zero, map_zero, smul_zero, smul_zero, sub_zero]
    | zero => simp
    | add _ _ _ _ ha hb => rw [map_add, LinearMap.add_apply, ha, hb, add_zero]
    | smul _ _ _ ha => rw [map_smul, LinearMap.smul_apply, ha, smul_zero]
  have h_center_even (c : ↥(ℒ 0)) (_ : c ∈ LieAlgebra.center ℂ ↥(ℒ 0)) (y : ↥(ℒ 0)) :
      δ c.1 y.1 = 0 := by
    obtain ⟨g, s, hs, hc_eq⟩ := h_even_decomp c
    rw [hc_eq, map_add, LinearMap.add_apply, h_g₀_even g y, h_span_on_even s hs y, add_zero]
  have h_even_even (x y : ↥(ℒ 0)) : δ x.1 y.1 = 0 := by
    have hx : x ∈ LieAlgebra.center ℂ ↥(ℒ 0) ⊔ g₀ := by
      rw [hcompl_even.sup_eq_top]; trivial
    obtain ⟨c, hc, g, hg, rfl⟩ := (LieSubmodule.mem_sup _ _ _).mp hx
    rw [Submodule.coe_add, map_add, LinearMap.add_apply, h_center_even c hc y,
      h_g₀_even ⟨g, hg⟩ y, add_zero]
  refine bilinearMap_ext_of_mem ℒ fun i j x hx y hy ↦ ?_
  rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
  · exact h_even_even ⟨x, hx⟩ ⟨y, hy⟩
  · exact h_even_odd ⟨x, hx⟩ ⟨y, hy⟩
  · exact h_odd_even ⟨x, hx⟩ ⟨y, hy⟩
  · exact h_odd_odd ⟨x, hx⟩ ⟨y, hy⟩

end MainTheorem

end Papers.arxiv_2407_05581

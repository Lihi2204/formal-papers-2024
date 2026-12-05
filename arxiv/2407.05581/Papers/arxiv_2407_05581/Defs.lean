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

public import Mathlib.Algebra.Lie.CartanCriterion
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Algebra.Lie.Derivation.Basic
public import Mathlib.Algebra.Lie.Semisimple.Basic
public import Mathlib.Analysis.Complex.Basic
public import PaperLib.Algebra.LieSuperalgebra.Basic
public import TauCeti.Algebra.Lie.HighestWeight.CompleteReducibility
public import TauCeti.Algebra.Lie.Submodule.DirectSum
public import TauCeti.Algebra.Lie.Whitehead
import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Foundations for Module-Valued Lie Biderivations (`arXiv:2407.05581`)

Core definitions and foundational lemmas for module-valued Lie derivations and biderivations
following Sections 2 and 4.1 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`).

## Main declarations

- `Papers.arxiv_2407_05581.isKilling_of_isSemisimple`,
  `Papers.arxiv_2407_05581.whitehead_first_lemma`,
  `Papers.arxiv_2407_05581.weyl_exists_isCompl`,
  `Papers.arxiv_2407_05581.weyl_exists_isInternal_isIrreducible`: bridges from
  `LieAlgebra.IsSemisimple` in characteristic zero to `LieAlgebra.IsKilling`, Whitehead's first
  lemma, and Weyl's complete reducibility theorem.
- `Papers.arxiv_2407_05581.IsBiderivation`,
  `Papers.arxiv_2407_05581.IsSymmetricBiderivation`,
  `Papers.arxiv_2407_05581.IsSkewSymmetricBiderivation`: module-valued Lie biderivations
  `δ : g →ₗ[R] g →ₗ[R] V` and their characterization via left and right derivations.
- `Papers.arxiv_2407_05581.IsFaithfulModule`: modules with trivial invariants `Z_V(g) = {0}`.
- `Papers.arxiv_2407_05581.skew_symmetric_biderivation_eq_comp_bracket`: Brešar–Zhao's
  structure theorem for skew-symmetric biderivations on perfect Lie algebras.
- `Papers.arxiv_2407_05581.IsSymmetricBiderivation.cyclic_bracket_eq_zero`,
  `Papers.arxiv_2407_05581.IsSymmetricBiderivation.apply_derivedSeries_center_eq_zero`:
  cyclic Jacobi-like identity and vanishing on `[g, g] × Z(g)`.
- `Papers.arxiv_2407_05581.sl2_adjoint_bracket_isBiderivation_ne_zero`: counterexample on
  `sl (Fin 2) ℂ` showing that non-symmetric biderivations need not vanish on irreducible
  `sl₂(ℂ)`-modules.

## Source correspondence

- Section 2 (`main.tex`, lines 199–250):
  - Theorem 2.1: `whitehead_first_lemma`
  - Definition 2.1: `IsBiderivation`, `IsSymmetricBiderivation`, `IsSkewSymmetricBiderivation`
  - Theorem 2.2: `skew_symmetric_biderivation_eq_comp_bracket`
  - Unamended Lemma 2.3 / Corollary 2.4 counterexample:
    `sl2_adjoint_bracket_isBiderivation_ne_zero`
- Section 4.1 (`main.tex`, lines 438–466):
  - Lemma 4.1: `IsSymmetricBiderivation.cyclic_bracket_eq_zero`
  - Proposition 4.2: `IsSymmetricBiderivation.apply_derivedSeries_center_eq_zero`
  - Definition of faithful `g`-module (`Z_V(g) = 0`): `IsFaithfulModule`

## Formalization notes

Lemma 2.3 and Corollary 2.4 omit the hypothesis that the
biderivation is symmetric; `sl2_adjoint_bracket_isBiderivation_ne_zero` exhibits the adjoint Lie
bracket on `sl (Fin 2) ℂ` as a nonzero skew-symmetric biderivation into an irreducible
finite-dimensional `sl₂(ℂ)`-module.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule

/-! ### Semisimple Lie algebras in characteristic zero: Whitehead and Weyl -/

section SemisimpleBridges

variable {K L V : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [LieAlgebra.IsSemisimple K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]

/-- In characteristic zero, a finite-dimensional semisimple Lie algebra has nondegenerate Killing
form (`LieAlgebra.IsKilling`). -/
theorem isKilling_of_isSemisimple : LieAlgebra.IsKilling K L :=
  (LieAlgebra.hasTrivialRadical_iff_isKilling K L).mp inferInstance

/-- **Whitehead's first lemma** (Theorem 2.1, ): over a field of characteristic zero,
every derivation from a finite-dimensional semisimple Lie algebra `L` into a finite-dimensional
`L`-module `V` is inner. -/
theorem whitehead_first_lemma [FiniteDimensional K V] (D : LieDerivation K L V) :
    ∃ v : V, LieDerivation.inner K L V v = D := by
  have _inst : LieAlgebra.IsKilling K L := isKilling_of_isSemisimple
  exact LieDerivation.IsKilling.exists_eq_inner D

/-- **Weyl's complete reducibility theorem** (complement form): every Lie submodule of a
finite-dimensional module over a finite-dimensional semisimple Lie algebra in characteristic zero
admits a complementary Lie submodule. -/
theorem weyl_exists_isCompl [FiniteDimensional K V] (N : LieSubmodule K L V) :
    ∃ N' : LieSubmodule K L V, IsCompl N N' := by
  have _inst : LieAlgebra.IsKilling K L := isKilling_of_isSemisimple
  exact TauCeti.exists_isCompl_of_isKilling N

/-- **Weyl's complete reducibility theorem** (direct-sum form): every finite-dimensional module
over a finite-dimensional semisimple Lie algebra in characteristic zero is an internal direct sum
of irreducible Lie submodules. -/
theorem weyl_exists_isInternal_isIrreducible [FiniteDimensional K V] :
    ∃ (k : ℕ) (N : Fin k → LieSubmodule K L V),
      DirectSum.IsInternal (fun i ↦ (N i).toSubmodule) ∧
        ∀ i, LieModule.IsIrreducible K L (N i) := by
  have _inst : LieAlgebra.IsKilling K L := isKilling_of_isSemisimple
  exact TauCeti.exists_isInternal_isIrreducible_of_isKilling K L V

end SemisimpleBridges

/-! ### Module-valued Lie biderivations -/

section BiderivationsBase

variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V]

/-- An `R`-bilinear map `δ : g →ₗ[R] g →ₗ[R] V` is a **biderivation** from `g` to `V` if
`δ([x, y], z) = x • δ(y, z) - y • δ(x, z)` and `δ(x, [y, z]) = y • δ(x, z) - z • δ(x, y)` for
all `x, y, z : g` (Definition 2.1). -/
def IsBiderivation (δ : g →ₗ[R] g →ₗ[R] V) : Prop :=
  (∀ x y z : g, δ ⁅x, y⁆ z = ⁅x, δ y z⁆ - ⁅y, δ x z⁆) ∧
    (∀ x y z : g, δ x ⁅y, z⁆ = ⁅y, δ x z⁆ - ⁅z, δ x y⁆)

theorem isBiderivation_def (δ : g →ₗ[R] g →ₗ[R] V) :
    IsBiderivation δ =
      ((∀ x y z : g, δ ⁅x, y⁆ z = ⁅x, δ y z⁆ - ⁅y, δ x z⁆) ∧
        (∀ x y z : g, δ x ⁅y, z⁆ = ⁅y, δ x z⁆ - ⁅z, δ x y⁆)) := by rfl

@[simp, grind =]
theorem isBiderivation_iff {δ : g →ₗ[R] g →ₗ[R] V} :
    IsBiderivation δ ↔
      (∀ x y z : g, δ ⁅x, y⁆ z = ⁅x, δ y z⁆ - ⁅y, δ x z⁆) ∧
        (∀ x y z : g, δ x ⁅y, z⁆ = ⁅y, δ x z⁆ - ⁅z, δ x y⁆) := by rfl

/-- Fixing the right argument `z` of a biderivation `δ` yields a `LieDerivation R g V`. -/
def IsBiderivation.toLieDerivationRight [LieModule R g V] {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsBiderivation δ) (z : g) : LieDerivation R g V where
  toLinearMap := δ.flip z
  leibniz' x y := hδ.1 x y z

@[simp, grind =]
theorem IsBiderivation.toLieDerivationRight_apply [LieModule R g V] {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsBiderivation δ) (z x : g) : hδ.toLieDerivationRight z x = δ x z := by rfl

/-- Fixing the left argument `x` of a biderivation `δ` yields a `LieDerivation R g V`. -/
def IsBiderivation.toLieDerivationLeft [LieModule R g V] {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsBiderivation δ) (x : g) : LieDerivation R g V where
  toLinearMap := δ x
  leibniz' y z := hδ.2 x y z

@[simp, grind =]
theorem IsBiderivation.toLieDerivationLeft_apply [LieModule R g V] {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsBiderivation δ) (x y : g) : hδ.toLieDerivationLeft x y = δ x y := by rfl

/-- A bilinear map `δ : g →ₗ[R] g →ₗ[R] V` is a biderivation if and only if both partial maps
`δ(·, z)` and `δ(x, ·)` are Lie derivations from `g` to `V` for every `x, z : g`. -/
theorem isBiderivation_iff_forall_lieDerivation [LieModule R g V] {δ : g →ₗ[R] g →ₗ[R] V} :
    IsBiderivation δ ↔
      (∀ z : g, ∃ D₁ : LieDerivation R g V, ∀ x : g, D₁ x = δ x z) ∧
        (∀ x : g, ∃ D₂ : LieDerivation R g V, ∀ y : g, D₂ y = δ x y) := by
  refine ⟨fun h ↦ ⟨fun z ↦ ⟨h.toLieDerivationRight z, fun _ ↦ rfl⟩,
      fun x ↦ ⟨h.toLieDerivationLeft x, fun _ ↦ rfl⟩⟩, ?_⟩
  rintro ⟨h1, h2⟩
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · obtain ⟨D₁, hD₁⟩ := h1 z
    have hleib : D₁ ⁅x, y⁆ = ⁅x, D₁ y⁆ - ⁅y, D₁ x⁆ := LieDerivation.leibniz' D₁ x y
    simpa only [hD₁] using hleib
  · obtain ⟨D₂, hD₂⟩ := h2 x
    have hleib : D₂ ⁅y, z⁆ = ⁅y, D₂ z⁆ - ⁅z, D₂ y⁆ := LieDerivation.leibniz' D₂ y z
    simpa only [hD₂] using hleib

/-- A biderivation `δ : g →ₗ[R] g →ₗ[R] V` is **symmetric** if `δ(x, y) = δ(y, x)` for all
`x, y : g`. -/
def IsSymmetricBiderivation (δ : g →ₗ[R] g →ₗ[R] V) : Prop :=
  IsBiderivation δ ∧ ∀ x y : g, δ x y = δ y x

theorem isSymmetricBiderivation_def (δ : g →ₗ[R] g →ₗ[R] V) :
    IsSymmetricBiderivation δ = (IsBiderivation δ ∧ ∀ x y : g, δ x y = δ y x) := by rfl

@[simp, grind =]
theorem isSymmetricBiderivation_iff {δ : g →ₗ[R] g →ₗ[R] V} :
    IsSymmetricBiderivation δ ↔ IsBiderivation δ ∧ ∀ x y : g, δ x y = δ y x := by rfl

/-- A biderivation `δ : g →ₗ[R] g →ₗ[R] V` is **skew-symmetric** if `δ(x, y) = -δ(y, x)` for all
`x, y : g`. -/
def IsSkewSymmetricBiderivation (δ : g →ₗ[R] g →ₗ[R] V) : Prop :=
  IsBiderivation δ ∧ ∀ x y : g, δ x y = -δ y x

theorem isSkewSymmetricBiderivation_def (δ : g →ₗ[R] g →ₗ[R] V) :
    IsSkewSymmetricBiderivation δ = (IsBiderivation δ ∧ ∀ x y : g, δ x y = -δ y x) := by rfl

@[simp, grind =]
theorem isSkewSymmetricBiderivation_iff {δ : g →ₗ[R] g →ₗ[R] V} :
    IsSkewSymmetricBiderivation δ ↔ IsBiderivation δ ∧ ∀ x y : g, δ x y = -δ y x := by rfl

/-- A symmetric bilinear map that is a derivation in its left argument is a symmetric
biderivation. -/
theorem isSymmetricBiderivation_of_left_of_symm {δ : g →ₗ[R] g →ₗ[R] V}
    (hleft : ∀ x y z : g, δ ⁅x, y⁆ z = ⁅x, δ y z⁆ - ⁅y, δ x z⁆)
    (hsymm : ∀ x y : g, δ x y = δ y x) : IsSymmetricBiderivation δ :=
  ⟨⟨hleft, fun x y z ↦ by rw [hsymm x ⁅y, z⁆, hleft y z x, hsymm z x, hsymm y x]⟩, hsymm⟩

/-- Composing a biderivation `δ : g →ₗ[R] g →ₗ[R] V` with a `g`-module homomorphism
`γ : V →ₗ⁅R,g⁆ W` yields a biderivation from `g` to `W`. -/
theorem IsBiderivation.comp_lieModuleHom {W : Type*} [AddCommGroup W]
    [Module R W] [LieRingModule g W] {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsBiderivation δ) (γ : V →ₗ⁅R,g⁆ W) :
    IsBiderivation (δ.compr₂ γ.toLinearMap) := by
  refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
  · simp only [LinearMap.compr₂_apply, LieModuleHom.coe_toLinearMap, hδ.1 x y z, map_sub,
      LieModuleHom.map_lie]
  · simp only [LinearMap.compr₂_apply, LieModuleHom.coe_toLinearMap, hδ.2 x y z, map_sub,
      LieModuleHom.map_lie]

/-- Composing a symmetric biderivation with a `g`-module homomorphism yields a symmetric
biderivation. -/
theorem IsSymmetricBiderivation.comp_lieModuleHom {W : Type*} [AddCommGroup W]
    [Module R W] [LieRingModule g W] {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsSymmetricBiderivation δ) (γ : V →ₗ⁅R,g⁆ W) :
    IsSymmetricBiderivation (δ.compr₂ γ.toLinearMap) :=
  ⟨hδ.1.comp_lieModuleHom γ, fun x y ↦ by
    simp only [LinearMap.compr₂_apply, hδ.2 x y]⟩

/-- Restricting a biderivation `δ : g →ₗ[R] g →ₗ[R] V` to a Lie subalgebra `g₀ : LieSubalgebra R g`
yields a biderivation from `g₀` to `V`. -/
def restrictBilinear (g₀ : LieSubalgebra R g) (δ : g →ₗ[R] g →ₗ[R] V) :
    g₀ →ₗ[R] g₀ →ₗ[R] V :=
  LinearMap.mk₂ R (fun x y : g₀ ↦ δ x.1 y.1)
    (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)

omit [LieRingModule g V] in
@[simp, grind =]
theorem restrictBilinear_apply (g₀ : LieSubalgebra R g) (δ : g →ₗ[R] g →ₗ[R] V) (x y : g₀) :
    restrictBilinear g₀ δ x y = δ x.1 y.1 := by rfl

theorem IsBiderivation.restrict (g₀ : LieSubalgebra R g) {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsBiderivation δ) : IsBiderivation (restrictBilinear g₀ δ) :=
  ⟨fun x y z ↦ hδ.1 x.1 y.1 z.1, fun x y z ↦ hδ.2 x.1 y.1 z.1⟩

theorem IsSymmetricBiderivation.restrict (g₀ : LieSubalgebra R g) {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsSymmetricBiderivation δ) : IsSymmetricBiderivation (restrictBilinear g₀ δ) :=
  ⟨hδ.1.restrict g₀, fun x y ↦ hδ.2 x.1 y.1⟩

/-- If `V` is an internal direct sum of `g`-submodules `N i` and `δ` vanishes after projecting onto
every `N i`, then `δ = 0`. -/
theorem eq_zero_of_forall_proj_comp_eq_zero {ι : Type*} [DecidableEq ι]
    [Finite ι] {N : ι → LieSubmodule R g V}
    (hN : DirectSum.IsInternal (fun i ↦ (N i).toSubmodule)) {δ : g →ₗ[R] g →ₗ[R] V}
    (hzero : ∀ i : ι, δ.compr₂ (hN.lieModuleProjection i).toLinearMap = 0) :
    δ = 0 := by
  let _inst : Fintype ι := Fintype.ofFinite ι
  ext x y
  calc (δ x) y
      = ∑ i : ι, (hN.lieModuleProjection i) ((δ x) y) :=
        (DirectSum.IsInternal.sum_lieModuleProjection_apply hN ((δ x) y)).symm
    _ = ∑ _i : ι, (0 : V) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi := LinearMap.congr_fun (LinearMap.congr_fun (hzero i) x) y
        simp only [LinearMap.compr₂_apply, LinearMap.zero_apply,
          LieModuleHom.coe_toLinearMap] at hi
        exact hi
    _ = (0 : g →ₗ[R] g →ₗ[R] V) x y := by simp

/-- The symmetric part `(1 / 2) • (δ + δ.flip)` of a bilinear map over a ring with `2`
invertible. -/
def symmetricPart [Invertible (2 : R)] (δ : g →ₗ[R] g →ₗ[R] V) : g →ₗ[R] g →ₗ[R] V :=
  (⅟(2 : R)) • (δ + δ.flip)

/-- The skew-symmetric part `(1 / 2) • (δ - δ.flip)` of a bilinear map over a ring with `2`
invertible. -/
def skewSymmetricPart [Invertible (2 : R)] (δ : g →ₗ[R] g →ₗ[R] V) :
    g →ₗ[R] g →ₗ[R] V :=
  (⅟(2 : R)) • (δ - δ.flip)

omit [LieRingModule g V] in
@[simp]
theorem symmetricPart_apply [Invertible (2 : R)] (δ : g →ₗ[R] g →ₗ[R] V) (x y : g) :
    symmetricPart δ x y = (⅟(2 : R)) • (δ x y + δ y x) := by
  simp [symmetricPart]

omit [LieRingModule g V] in
@[simp]
theorem skewSymmetricPart_apply [Invertible (2 : R)] (δ : g →ₗ[R] g →ₗ[R] V) (x y : g) :
    skewSymmetricPart δ x y = (⅟(2 : R)) • (δ x y - δ y x) := by
  simp [skewSymmetricPart]

omit [LieRingModule g V] in
theorem symmetricPart_add_skewSymmetricPart [Invertible (2 : R)] (δ : g →ₗ[R] g →ₗ[R] V) :
    symmetricPart δ + skewSymmetricPart δ = δ := by
  ext x y
  simp only [LinearMap.add_apply, symmetricPart_apply, skewSymmetricPart_apply, ← smul_add,
    add_add_sub_cancel, ← two_smul R, smul_smul, invOf_mul_self, one_smul]

theorem IsBiderivation.isSymmetricBiderivation_symmetricPart [LieModule R g V] [Invertible (2 : R)]
    {δ : g →ₗ[R] g →ₗ[R] V} (hδ : IsBiderivation δ) :
    IsSymmetricBiderivation (symmetricPart δ) := by
  refine ⟨⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
  · simp only [symmetricPart_apply, hδ.1 x y z, hδ.2 z x y]
    rw [LieModule.lie_smul, LieModule.lie_smul, ← smul_sub]
    congr 1
    rw [lie_add, lie_add]
    abel
  · simp only [symmetricPart_apply, hδ.2 x y z, hδ.1 y z x]
    rw [LieModule.lie_smul, LieModule.lie_smul, ← smul_sub]
    congr 1
    rw [lie_add, lie_add]
    abel
  · simp only [symmetricPart_apply, add_comm]

theorem IsBiderivation.isSkewSymmetricBiderivation_skewSymmetricPart [LieModule R g V]
    [Invertible (2 : R)] {δ : g →ₗ[R] g →ₗ[R] V} (hδ : IsBiderivation δ) :
    IsSkewSymmetricBiderivation (skewSymmetricPart δ) := by
  refine ⟨⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩, fun x y ↦ ?_⟩
  · simp only [skewSymmetricPart_apply, hδ.1 x y z, hδ.2 z x y]
    rw [LieModule.lie_smul, LieModule.lie_smul, ← smul_sub]
    congr 1
    rw [lie_sub, lie_sub]
    abel
  · simp only [skewSymmetricPart_apply, hδ.2 x y z, hδ.1 y z x]
    rw [LieModule.lie_smul, LieModule.lie_smul, ← smul_sub]
    congr 1
    rw [lie_sub, lie_sub]
    abel
  · simp only [skewSymmetricPart_apply, ← smul_neg, neg_sub]

end BiderivationsBase

section BiderivationsAdjoint

variable {R g : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]

/-- For the adjoint representation `V = g`, module-valued biderivations agree with
`LieAlgebra.IsBiderivation`. -/
theorem isBiderivation_adjoint_iff (δ : g →ₗ[R] g →ₗ[R] g) :
    IsBiderivation δ ↔ LieAlgebra.IsBiderivation δ := by
  rw [isBiderivation_iff, LieAlgebra.isBiderivation_iff]
  refine ⟨fun ⟨hL, hR⟩ ↦ ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩,
    fun ⟨hR, hL⟩ ↦ ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩⟩
  · rw [hR x y z, sub_eq_add_neg, add_comm, lie_skew]
  · rw [hL x y z, sub_eq_add_neg, add_comm, lie_skew]
  · rw [hL x y z, sub_eq_add_neg, add_comm, lie_skew]
  · rw [hR x y z, sub_eq_add_neg, add_comm, lie_skew]

end BiderivationsAdjoint

/-! ### Faithful modules, Brešar–Zhao theorem, and Section 4.1 preliminaries -/

section Preliminaries

/-- A `g`-module `V` is **faithful** in the sense of Section 4.1 (`Z_V(g) = {0}`) if its
submodule of `g`-invariants `LieModule.maxTrivSubmodule R g V` is trivial. -/
def IsFaithfulModule (R g V : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V] : Prop :=
  LieModule.maxTrivSubmodule R g V = ⊥

theorem isFaithfulModule_def (R g V : Type*) [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V] :
    IsFaithfulModule R g V = (LieModule.maxTrivSubmodule R g V = ⊥) := by rfl

@[simp, grind =]
theorem isFaithfulModule_iff {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
    [AddCommGroup V] [Module R V] [LieRingModule g V] [LieModule R g V] :
    IsFaithfulModule R g V ↔ ∀ v : V, (∀ x : g, ⁅x, v⁆ = 0) → v = 0 := by
  rw [IsFaithfulModule, eq_bot_iff]
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · exact (LieSubmodule.mem_bot _).mp (h ((LieModule.mem_maxTrivSubmodule R g V v).mpr hv))
  · exact (LieSubmodule.mem_bot _).mpr (h v ((LieModule.mem_maxTrivSubmodule R g V v).mp hv))

/-- **Brešar–Zhao theorem** (Theorem 2.2, , `[B18, Theorem 3.2]`): if `g` is a
perfect Lie algebra over a field of characteristic zero and `V` is a `g`-module with
`Z_V(g) = {0}`, then every skew-symmetric biderivation `δ : g →ₗ[K] g →ₗ[K] V` is of the form
`δ(x, y) = γ([x, y])` for some `g`-module homomorphism `γ : g →ₗ⁅K,g⁆ V`. -/
theorem skew_symmetric_biderivation_eq_comp_bracket {K g V : Type*} [Field K] [CharZero K]
    [LieRing g] [LieAlgebra K g] [AddCommGroup V] [Module K V] [LieRingModule g V]
    [LieModule K g V] (hperf : LieAlgebra.derivedSeries K g 1 = ⊤)
    (hfaith : IsFaithfulModule K g V) {δ : g →ₗ[K] g →ₗ[K] V}
    (hδ : IsSkewSymmetricBiderivation δ) :
    ∃ γ : g →ₗ⁅K,g⁆ V, ∀ x y : g, δ x y = γ ⁅x, y⁆ := by
  have hfour (x y u v : g) :
      ⁅⁅x, u⁆, δ y v⁆ - ⁅⁅x, v⁆, δ y u⁆ - ⁅⁅y, u⁆, δ x v⁆ + ⁅⁅y, v⁆, δ x u⁆ = 0 := by
    have h1 : δ ⁅x, y⁆ ⁅u, v⁆ =
        ⁅x, ⁅u, δ y v⁆⁆ - ⁅x, ⁅v, δ y u⁆⁆ - (⁅y, ⁅u, δ x v⁆⁆ - ⁅y, ⁅v, δ x u⁆⁆) := by
      rw [hδ.1.1 x y ⁅u, v⁆, hδ.1.2 y u v, hδ.1.2 x u v, lie_sub, lie_sub]
    have h2 : δ ⁅x, y⁆ ⁅u, v⁆ =
        (⁅⁅u, x⁆, δ y v⁆ + ⁅x, ⁅u, δ y v⁆⁆) - (⁅⁅u, y⁆, δ x v⁆ + ⁅y, ⁅u, δ x v⁆⁆) -
          ((⁅⁅v, x⁆, δ y u⁆ + ⁅x, ⁅v, δ y u⁆⁆) - (⁅⁅v, y⁆, δ x u⁆ + ⁅y, ⁅v, δ x u⁆⁆)) := by
      rw [hδ.1.2 ⁅x, y⁆ u v, hδ.1.1 x y v, hδ.1.1 x y u, lie_sub, lie_sub,
        leibniz_lie u x (δ y v), leibniz_lie u y (δ x v),
        leibniz_lie v x (δ y u), leibniz_lie v y (δ x u)]
    have hsub := sub_eq_zero.mpr (h1.symm.trans h2)
    rw [← lie_skew u x, ← lie_skew u y, ← lie_skew v x, ← lie_skew v y,
      neg_lie, neg_lie, neg_lie, neg_lie] at hsub
    convert hsub using 1
    abel
  have hself (x u : g) : ⁅⁅x, u⁆, δ u x⁆ = 0 := by
    have h := hfour x u u x
    rw [lie_self, zero_lie, lie_self, zero_lie, sub_zero, sub_zero,
      ← lie_skew u x, hδ.2 x u, neg_lie, lie_neg, neg_neg, ← two_smul K] at h
    have h' := congrArg (fun z : V ↦ (2 : K)⁻¹ • z) h
    simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul, smul_zero] using h'
  have hpolar_x (x y u : g) : ⁅⁅x, u⁆, δ y u⁆ + ⁅⁅y, u⁆, δ x u⁆ = 0 := by
    have h := hself (x + y) u
    simp only [add_lie, map_add, lie_add] at h
    rw [hself x u, hself y u, hδ.2 u y, hδ.2 u x, lie_neg, lie_neg] at h
    have hneg : ⁅⁅x, u⁆, δ y u⁆ + ⁅⁅y, u⁆, δ x u⁆ =
        -(0 + -⁅⁅y, u⁆, δ x u⁆ + (-⁅⁅x, u⁆, δ y u⁆ + 0)) := by abel
    rw [hneg, h, neg_zero]
  have hpolar_u (x y u v : g) :
      ⁅⁅x, u⁆, δ y v⁆ + ⁅⁅x, v⁆, δ y u⁆ + ⁅⁅y, u⁆, δ x v⁆ + ⁅⁅y, v⁆, δ x u⁆ = 0 := by
    have h := hpolar_x x y (u + v)
    simp only [lie_add, map_add, add_lie] at h
    calc ⁅⁅x, u⁆, δ y v⁆ + ⁅⁅x, v⁆, δ y u⁆ + ⁅⁅y, u⁆, δ x v⁆ + ⁅⁅y, v⁆, δ x u⁆
        = ((⁅⁅x, u⁆, δ y u⁆ + ⁅⁅x, v⁆, δ y u⁆ + (⁅⁅x, u⁆, δ y v⁆ + ⁅⁅x, v⁆, δ y v⁆)) +
            (⁅⁅y, u⁆, δ x u⁆ + ⁅⁅y, v⁆, δ x u⁆ + (⁅⁅y, u⁆, δ x v⁆ + ⁅⁅y, v⁆, δ x v⁆))) -
            (⁅⁅x, u⁆, δ y u⁆ + ⁅⁅y, u⁆, δ x u⁆) -
            (⁅⁅x, v⁆, δ y v⁆ + ⁅⁅y, u⁆, δ x v⁆ - ⁅⁅y, u⁆, δ x v⁆ + ⁅⁅y, v⁆, δ x v⁆) := by abel
      _ = 0 - 0 - (⁅⁅x, v⁆, δ y v⁆ + ⁅⁅y, v⁆, δ x v⁆) := by
          rw [h, hpolar_x x y u]
          congr 1
          abel
      _ = 0 := by rw [sub_zero, zero_sub, hpolar_x x y v, neg_zero]
  have hanti (u v x y : g) : ⁅⁅u, v⁆, δ x y⁆ = -⁅⁅x, y⁆, δ u v⁆ := by
    have h1 := hfour u x v y
    have h2 := hpolar_u u x v y
    have h3 : (2 : K) • (⁅⁅u, v⁆, δ x y⁆ + ⁅⁅x, y⁆, δ u v⁆) = 0 := by
      rw [two_smul]
      calc (⁅⁅u, v⁆, δ x y⁆ + ⁅⁅x, y⁆, δ u v⁆) + (⁅⁅u, v⁆, δ x y⁆ + ⁅⁅x, y⁆, δ u v⁆)
          = (⁅⁅u, v⁆, δ x y⁆ - ⁅⁅u, y⁆, δ x v⁆ - ⁅⁅x, v⁆, δ u y⁆ + ⁅⁅x, y⁆, δ u v⁆) +
              (⁅⁅u, v⁆, δ x y⁆ + ⁅⁅u, y⁆, δ x v⁆ + ⁅⁅x, v⁆, δ u y⁆ + ⁅⁅x, y⁆, δ u v⁆) := by abel
        _ = 0 := by rw [h1, h2, add_zero]
    have h3' := congrArg (fun z : V ↦ (2 : K)⁻¹ • z) h3
    rw [smul_smul, inv_mul_cancel₀ (two_ne_zero (α := K)), one_smul, smul_zero] at h3'
    exact eq_neg_of_add_eq_zero_left h3'
  let br : TensorProduct K g g →ₗ[K] g :=
    TensorProduct.lift (LinearMap.mk₂ K (fun x y : g ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul)
  have hbr_tmul (x y : g) : br (x ⊗ₜ[K] y) = ⁅x, y⁆ := by
    simp only [br, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
  have hwell (t : TensorProduct K g g) (ht : br t = 0) : TensorProduct.lift δ t = 0 := by
    refine (isFaithfulModule_iff.mp hfaith) _ fun z ↦ ?_
    have hz : z ∈ (LieAlgebra.derivedSeries K g 1 : Submodule K g) := by
      rw [hperf]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, v, rfl⟩ := hw
      have h1 : ∀ s : TensorProduct K g g,
          ⁅⁅u, v⁆, TensorProduct.lift δ s⁆ = -⁅br s, δ u v⁆ := by
        intro s
        induction s using TensorProduct.inductionOn with
        | tmul x y =>
          rw [TensorProduct.lift.tmul, hbr_tmul, hanti]
        | add s₁ s₂ hs₁ hs₂ =>
          simp only [map_add, lie_add, add_lie, hs₁, hs₂]
          abel
      rw [h1 t, ht, zero_lie, neg_zero]
    | zero => simp only [zero_lie]
    | add z₁ z₂ _ _ hz₁ hz₂ => rw [add_lie, hz₁, hz₂, add_zero]
    | smul c z₁ _ hz₁ => rw [smul_lie, hz₁, smul_zero]
  have hbr_surj : Function.Surjective br := by
    have htop : (LieAlgebra.derivedSeries K g 1 : Submodule K g) = ⊤ :=
      congrArg LieSubmodule.toSubmodule hperf
    rw [← LinearMap.range_eq_top, eq_top_iff, ← htop, LieAlgebra.coe_derivedSeries_one_eq,
      Submodule.span_le]
    rintro _ ⟨a, b, rfl⟩
    exact ⟨a ⊗ₜ[K] b, hbr_tmul a b⟩
  let e : (TensorProduct K g g ⧸ LinearMap.ker br) ≃ₗ[K] g :=
    LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker br) br (le_rfl))
      ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
       fun y ↦ by obtain ⟨z, rfl⟩ := hbr_surj y; exact ⟨Submodule.Quotient.mk z, rfl⟩⟩
  let γ₀ : g →ₗ[K] V :=
    (Submodule.liftQ (LinearMap.ker br) (TensorProduct.lift δ) fun z hz ↦
      LinearMap.mem_ker.mpr (hwell z (LinearMap.mem_ker.mp hz))).comp e.symm.toLinearMap
  have hγ₀ (x y : g) : δ x y = γ₀ ⁅x, y⁆ := by
    have heq : e (Submodule.Quotient.mk (x ⊗ₜ[K] y)) = ⁅x, y⁆ := by
      change Submodule.liftQ (LinearMap.ker br) br le_rfl
        (Submodule.Quotient.mk (x ⊗ₜ[K] y)) = ⁅x, y⁆
      rw [Submodule.liftQ_apply, hbr_tmul]
    rw [← heq, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    simp only [Submodule.liftQ_apply, TensorProduct.lift.tmul]
  refine ⟨{
    toFun := γ₀
    map_add' := γ₀.map_add
    map_smul' := γ₀.map_smul
    map_lie' := fun {z w} ↦ ?_ }, hγ₀⟩
  let f : g → g → g → V := fun a x y ↦ γ₀ ⁅a, ⁅x, y⁆⁆ - ⁅a, δ x y⁆
  have hf_eq (a x y : g) : f a x y = ⁅a, δ x y⁆ + ⁅x, δ y a⁆ + ⁅y, δ a x⁆ := by
    have hjac : ⁅a, ⁅x, y⁆⁆ = ⁅⁅a, x⁆, y⁆ + ⁅x, ⁅a, y⁆⁆ := by
      rw [leibniz_lie]
    dsimp only [f]
    rw [hjac, map_add, ← hγ₀ ⁅a, x⁆ y, ← hγ₀ x ⁅a, y⁆, hδ.1.1 a x y, hδ.1.2 x a y,
      hδ.2 a y, hδ.2 x a, lie_neg, lie_neg]
    abel
  have hf_swap12 (a x y : g) : f a x y = -f x a y := by
    rw [hf_eq a x y, hf_eq x a y, hδ.2 a x, hδ.2 x y, hδ.2 y a, lie_neg, lie_neg, lie_neg]
    abel
  have hf_swap23 (a x y : g) : f a x y = -f a y x := by
    rw [hf_eq a x y, hf_eq a y x, hδ.2 x y, hδ.2 y a, hδ.2 a x, lie_neg, lie_neg, lie_neg]
    abel
  have hleibL (p q : g) (r : V) : ⁅⁅p, q⁆, r⁆ = ⁅p, ⁅q, r⁆⁆ - ⁅q, ⁅p, r⁆⁆ :=
    eq_sub_of_add_eq (leibniz_lie p q r).symm
  have hbr_f (u v a x y : g) : ⁅⁅u, v⁆, f a x y⁆ = -⁅⁅x, y⁆, f a u v⁆ := by
    dsimp only [f]
    have h1 : ∀ u' v' s : g, ⁅⁅u', v'⁆, γ₀ s⁆ = -⁅s, δ u' v'⁆ := by
      intro u' v' s
      have hs : s ∈ (LieAlgebra.derivedSeries K g 1 : Submodule K g) := by
        rw [hperf]; trivial
      rw [LieAlgebra.coe_derivedSeries_one_eq] at hs
      induction hs using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨p, q, rfl⟩ := hw
        rw [← hγ₀ p q, hanti u' v' p q]
      | zero => simp only [map_zero, lie_zero, zero_lie, neg_zero]
      | add s₁ s₂ _ _ hs₁ hs₂ => simp only [map_add, lie_add, add_lie, hs₁, hs₂]; abel
      | smul c s₁ _ hs₁ => simp only [map_smul, lie_smul, smul_lie, hs₁, smul_neg]
    rw [lie_sub, h1 u v ⁅a, ⁅x, y⁆⁆, lie_sub, h1 x y ⁅a, ⁅u, v⁆⁆,
      hleibL a ⁅x, y⁆ (δ u v), hleibL a ⁅u, v⁆ (δ x y),
      leibniz_lie ⁅u, v⁆ a (δ x y), leibniz_lie ⁅x, y⁆ a (δ u v),
      hanti u v x y, hanti ⁅u, v⁆ a x y, hδ.2 ⁅u, v⁆ a]
    simp only [lie_neg]
    abel
  have hswap_ux (u v a x y : g) : ⁅⁅u, v⁆, f a x y⁆ = -⁅⁅x, v⁆, f a u y⁆ := by
    calc ⁅⁅u, v⁆, f a x y⁆
        = -⁅⁅u, v⁆, f x a y⁆ := by rw [hf_swap12 a x y, lie_neg]
      _ = ⁅⁅a, y⁆, f x u v⁆ := by rw [hbr_f u v x a y, neg_neg]
      _ = -⁅⁅a, y⁆, f u x v⁆ := by rw [hf_swap12 x u v, lie_neg]
      _ = ⁅⁅x, v⁆, f u a y⁆ := by rw [hbr_f a y u x v, neg_neg]
      _ = -⁅⁅x, v⁆, f a u y⁆ := by rw [hf_swap12 u a y, lie_neg]
  have hswap_vy (u v a x y : g) : ⁅⁅u, v⁆, f a x y⁆ = -⁅⁅u, y⁆, f a x v⁆ := by
    calc ⁅⁅u, v⁆, f a x y⁆
        = -⁅⁅v, u⁆, f a x y⁆ := by rw [← lie_skew u v, neg_lie]
      _ = ⁅⁅x, u⁆, f a v y⁆ := by rw [hswap_ux v u a x y, neg_neg]
      _ = -⁅⁅x, u⁆, f a y v⁆ := by rw [hf_swap23 a v y, lie_neg]
      _ = ⁅⁅y, u⁆, f a x v⁆ := by rw [hswap_ux x u a y v, neg_neg]
      _ = -⁅⁅u, y⁆, f a x v⁆ := by rw [← lie_skew u y, neg_lie, neg_neg]
  have hf_zero (a x y : g) : f a x y = 0 := by
    refine (isFaithfulModule_iff.mp hfaith) _ fun u₀ ↦ ?_
    have hu₀ : u₀ ∈ (LieAlgebra.derivedSeries K g 1 : Submodule K g) := by
      rw [hperf]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hu₀
    induction hu₀ using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨u, v, rfl⟩ := hw
      have h2 : (2 : K) • ⁅⁅u, v⁆, f a x y⁆ = 0 := by
        have hneg : ⁅⁅u, v⁆, f a x y⁆ = -⁅⁅u, v⁆, f a x y⁆ := by
          calc ⁅⁅u, v⁆, f a x y⁆
              = -⁅⁅x, v⁆, f a u y⁆ := hswap_ux u v a x y
            _ = ⁅⁅x, y⁆, f a u v⁆ := by rw [hswap_vy x v a u y, neg_neg]
            _ = -⁅⁅u, v⁆, f a x y⁆ := hbr_f x y a u v
        rw [two_smul]
        conv_lhs => rhs; rw [hneg]
        exact add_neg_cancel _
      have h2' := congrArg (fun q : V ↦ (2 : K)⁻¹ • q) h2
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul, smul_zero] at h2'
    | zero => simp only [zero_lie]
    | add z₁ z₂ _ _ hz₁ hz₂ => rw [add_lie, hz₁, hz₂, add_zero]
    | smul c z₁ _ hz₁ => rw [smul_lie, hz₁, smul_zero]
  change γ₀ ⁅z, w⁆ = ⁅z, γ₀ w⁆
  have hw : w ∈ (LieAlgebra.derivedSeries K g 1 : Submodule K g) := by
    rw [hperf]; trivial
  rw [LieAlgebra.coe_derivedSeries_one_eq] at hw
  induction hw using Submodule.span_induction with
  | mem w₀ hw₀ =>
    obtain ⟨x, y, rfl⟩ := hw₀
    have h0 := sub_eq_zero.mp (hf_zero z x y)
    rw [← hγ₀ x y]
    exact h0
  | zero => simp only [lie_zero, map_zero]
  | add x₁ x₂ _ _ ha hb =>
    rw [lie_add, map_add, map_add, lie_add, ha, hb]
  | smul c x₁ _ ha =>
    rw [lie_smul, map_smul, map_smul, lie_smul, ha]

section CyclicAndCenter

variable {R g V : Type*} [CommRing R] [LieRing g] [LieAlgebra R g]
  [AddCommGroup V] [Module R V] [LieRingModule g V]

/-- **Cyclic identity for symmetric biderivations** (Lemma 4.1, ): if `δ` is a
symmetric biderivation from `g` to `V`, then
`δ(x, [y, z]) + δ(y, [z, x]) + δ(z, [x, y]) = 0` for all `x, y, z : g`. -/
theorem IsSymmetricBiderivation.cyclic_bracket_eq_zero {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsSymmetricBiderivation δ) (x y z : g) :
    δ x ⁅y, z⁆ + δ y ⁅z, x⁆ + δ z ⁅x, y⁆ = 0 := by
  rw [hδ.1.2 x y z, hδ.1.2 y z x, hδ.1.2 z x y, hδ.2 x z, hδ.2 y x, hδ.2 z y]
  abel

/-- **Central annihilator on the derived ideal** (Proposition 4.2, ): if `δ` is a
symmetric biderivation from `g` to `V`, `u ∈ [g, g]` (`LieAlgebra.derivedSeries R g 1`), and
`c ∈ LieAlgebra.center R g`, then `δ(u, c) = 0` and `δ(c, u) = 0`. -/
theorem IsSymmetricBiderivation.apply_derivedSeries_center_eq_zero {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsSymmetricBiderivation δ) {u c : g}
    (hu : u ∈ LieAlgebra.derivedSeries R g 1) (hc : c ∈ LieAlgebra.center R g) :
    δ u c = 0 := by
  have hc' : ∀ z : g, ⁅z, c⁆ = 0 := (LieModule.mem_maxTrivSubmodule R g g c).mp hc
  have hgen : u ∈ Submodule.span R {w : g | ∃ x y : g, ⁅x, y⁆ = w} := by
    rw [← LieAlgebra.coe_derivedSeries_one_eq]
    exact hu
  clear hu
  induction hgen using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, y, rfl⟩ := hw
    have hcyc := hδ.cyclic_bracket_eq_zero c x y
    rw [hc' y, ← lie_skew c x, hc' x, neg_zero, map_zero, map_zero, add_zero, add_zero,
      hδ.2 c ⁅x, y⁆] at hcyc
    exact hcyc
  | zero => simp
  | add w₁ w₂ _ _ hw₁ hw₂ => rw [map_add, LinearMap.add_apply, hw₁, hw₂, add_zero]
  | smul r w _ hw => rw [map_smul, LinearMap.smul_apply, hw, smul_zero]

theorem IsSymmetricBiderivation.apply_center_derivedSeries_eq_zero {δ : g →ₗ[R] g →ₗ[R] V}
    (hδ : IsSymmetricBiderivation δ) {c u : g}
    (hc : c ∈ LieAlgebra.center R g) (hu : u ∈ LieAlgebra.derivedSeries R g 1) :
    δ c u = 0 := by
  rw [hδ.2 c u]
  exact hδ.apply_derivedSeries_center_eq_zero hu hc

end CyclicAndCenter

end Preliminaries

/-! ### Counterexample to unamended Lemma 2.3 / Corollary 2.4 -/

section Counterexample

/-- **Counterexample for unamended Lemma 2.3 and Corollary 2.4**:
viewing `sl₂(ℂ)` (`LieAlgebra.SpecialLinear.sl (Fin 2) ℂ`) as its own finite-dimensional
irreducible adjoint module, the Lie bracket `(x, y) ↦ ⁅x, y⁆` is a **nonzero** biderivation.
Thus Lemma 2.3 and Corollary 2.4 require the hypothesis that the biderivation be **symmetric**. -/
theorem sl2_adjoint_bracket_isBiderivation_ne_zero :
    let L := LieAlgebra.SpecialLinear.sl (Fin 2) ℂ
    let br : L →ₗ[ℂ] L →ₗ[ℂ] L :=
      LinearMap.mk₂ ℂ (fun x y ↦ ⁅x, y⁆) add_lie smul_lie lie_add lie_smul
    FiniteDimensional ℂ L ∧ LieModule.IsIrreducible ℂ L L ∧ IsBiderivation br ∧ br ≠ 0 := by
  intro L br
  let b : Module.Basis (Fin 3) ℂ L := TauCeti.slFinTwoBasis ℂ
  have hEF : ⁅b 0, b 1⁆ = b 2 := TauCeti.lie_slFinTwoBasis_zero_one ℂ
  have hHE : ⁅b 2, b 0⁆ = (2 : ℂ) • b 0 := TauCeti.lie_slFinTwoBasis_two_zero ℂ
  have hHF : ⁅b 2, b 1⁆ = -((2 : ℂ) • b 1) := TauCeti.lie_slFinTwoBasis_two_one ℂ
  have hspan_top (I : LieIdeal ℂ L) (hE : b 0 ∈ I) (hF : b 1 ∈ I) (hH : b 2 ∈ I) : I = ⊤ := by
    rw [eq_top_iff]
    intro x _
    rw [← b.sum_repr x, Fin.sum_univ_three]
    exact I.add_mem (I.add_mem (I.smul_mem _ hE) (I.smul_mem _ hF)) (I.smul_mem _ hH)
  have hfromE (I : LieIdeal ℂ L) (hE : b 0 ∈ I) : I = ⊤ := by
    have hH : b 2 ∈ I := by
      rw [← hEF, ← lie_skew (b 0) (b 1)]
      exact I.neg_mem (I.lie_mem hE)
    have hF2 : -((2 : ℂ) • b 1) ∈ I := by
      rw [← hHF, ← lie_skew (b 2) (b 1)]
      exact I.neg_mem (I.lie_mem hH)
    have hF : b 1 ∈ I := by
      have h1 : (-(2 : ℂ)⁻¹) • (-((2 : ℂ) • b 1)) ∈ I := I.smul_mem _ hF2
      rwa [smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h1
    exact hspan_top I hE hF hH
  have hfromF (I : LieIdeal ℂ L) (hF : b 1 ∈ I) : I = ⊤ := by
    have hH : b 2 ∈ I := by
      rw [← hEF]
      exact I.lie_mem hF
    have hE2 : (2 : ℂ) • b 0 ∈ I := by
      rw [← hHE, ← lie_skew (b 2) (b 0)]
      exact I.neg_mem (I.lie_mem hH)
    have hE : b 0 ∈ I := by
      have h1 : ((2 : ℂ)⁻¹) • ((2 : ℂ) • b 0) ∈ I := I.smul_mem _ hE2
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h1
    exact hspan_top I hE hF hH
  have : Nontrivial (LieSubmodule ℂ L L) :=
    ⟨⟨⊥, ⊤, fun h ↦ b.ne_zero 0 ((LieSubmodule.mem_bot _).mp
      (h ▸ LieSubmodule.mem_top (b 0)))⟩⟩
  have hirr : LieModule.IsIrreducible ℂ L L := by
    refine IsSimpleOrder.of_forall_eq_top fun I hI ↦ ?_
    have hne : ∃ x : L, x ∈ I ∧ x ≠ 0 := by
      by_contra hcon
      push Not at hcon
      exact hI ((LieSubmodule.eq_bot_iff I).mpr hcon)
    obtain ⟨x, hxI, hx0⟩ := hne
    have hrepr : x = b.repr x 0 • b 0 + b.repr x 1 • b 1 + b.repr x 2 • b 2 := by
      conv_lhs => rw [← b.sum_repr x, Fin.sum_univ_three]
    have hHx : ⁅b 2, x⁆ ∈ I := I.lie_mem hxI
    have hHHx : ⁅b 2, ⁅b 2, x⁆⁆ ∈ I := I.lie_mem hHx
    have hHx_eq : ⁅b 2, x⁆ = (2 * b.repr x 0) • b 0 + (-2 * b.repr x 1) • b 1 := by
      conv_lhs => rw [hrepr]
      simp only [lie_add, lie_smul, hHE, hHF, lie_self, smul_zero, add_zero]
      module
    have hHHx_eq : ⁅b 2, ⁅b 2, x⁆⁆ = (4 * b.repr x 0) • b 0 + (4 * b.repr x 1) • b 1 := by
      rw [hHx_eq]
      simp only [lie_add, lie_smul, hHE, hHF]
      module
    by_cases hc0 : b.repr x 0 ≠ 0
    · have h8E : (8 * b.repr x 0) • b 0 ∈ I := by
        have hsum : ⁅b 2, ⁅b 2, x⁆⁆ + (2 : ℂ) • ⁅b 2, x⁆ ∈ I := I.add_mem hHHx (I.smul_mem 2 hHx)
        rw [hHHx_eq, hHx_eq] at hsum
        convert hsum using 1
        module
      have hE : b 0 ∈ I := by
        have h1 : ((8 * b.repr x 0)⁻¹) • ((8 * b.repr x 0) • b 0) ∈ I := I.smul_mem _ h8E
        rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc0), one_smul] at h1
      exact hfromE I hE
    · push Not at hc0
      by_cases hc1 : b.repr x 1 ≠ 0
      · have h8F : (8 * b.repr x 1) • b 1 ∈ I := by
          have hsub : ⁅b 2, ⁅b 2, x⁆⁆ - (2 : ℂ) • ⁅b 2, x⁆ ∈ I := I.sub_mem hHHx (I.smul_mem 2 hHx)
          rw [hHHx_eq, hHx_eq] at hsub
          convert hsub using 1
          module
        have hF : b 1 ∈ I := by
          have h1 : ((8 * b.repr x 1)⁻¹) • ((8 * b.repr x 1) • b 1) ∈ I := I.smul_mem _ h8F
          rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc1), one_smul] at h1
        exact hfromF I hF
      · push Not at hc1
        have hc2 : b.repr x 2 ≠ 0 := by
          intro h2
          apply hx0
          rw [hrepr, hc0, hc1, h2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]
        have hH : b 2 ∈ I := by
          have hxH : b.repr x 2 • b 2 ∈ I := by
            have h0 : b.repr x 0 • b 0 = 0 := by rw [hc0, zero_smul]
            have h1 : b.repr x 1 • b 1 = 0 := by rw [hc1, zero_smul]
            rwa [hrepr, h0, h1, zero_add, zero_add] at hxI
          have h1 : ((b.repr x 2)⁻¹) • (b.repr x 2 • b 2) ∈ I := I.smul_mem _ hxH
          rwa [smul_smul, inv_mul_cancel₀ hc2, one_smul] at h1
        have hE2 : (2 : ℂ) • b 0 ∈ I := by
          rw [← hHE, ← lie_skew (b 2) (b 0)]
          exact I.neg_mem (I.lie_mem hH)
        exact hfromE I (by
          have h1 : ((2 : ℂ)⁻¹) • ((2 : ℂ) • b 0) ∈ I := I.smul_mem _ hE2
          rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h1)
  refine ⟨inferInstance, hirr, ?_, ?_⟩
  · rw [isBiderivation_adjoint_iff, LieAlgebra.isBiderivation_iff]
    refine ⟨fun x y z ↦ ?_, fun x y z ↦ ?_⟩
    · change ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆
      rw [leibniz_lie]
    · change ⁅⁅x, y⁆, z⁆ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆
      calc ⁅⁅x, y⁆, z⁆
          = (⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆) - ⁅y, ⁅x, z⁆⁆ := by abel
        _ = ⁅x, ⁅y, z⁆⁆ - ⁅y, ⁅x, z⁆⁆ := by rw [← leibniz_lie]
        _ = ⁅⁅x, z⁆, y⁆ + ⁅x, ⁅y, z⁆⁆ := by
            rw [sub_eq_add_neg, ← lie_skew ⁅x, z⁆ y, add_comm]
  · intro h0
    have hval := LinearMap.congr_fun (LinearMap.congr_fun h0 (b 0)) (b 1)
    change ⁅b 0, b 1⁆ = 0 at hval
    rw [hEF] at hval
    exact b.ne_zero 2 hval

end Counterexample

end Papers.arxiv_2407_05581

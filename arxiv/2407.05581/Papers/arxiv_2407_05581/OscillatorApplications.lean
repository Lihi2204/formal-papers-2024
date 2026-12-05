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

public import Papers.arxiv_2407_05581.Heisenberg
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Symplectic.Basic

/-!
# Symplectic Oscillator Lie Algebras (`arXiv:2407.05581` §4.4)

Formalizes Section 4.4 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2407_05581.symplecticHeisenbergDeriv`,
  `Papers.arxiv_2407_05581.SymplecticOscillator`: the derivation action of `sp l R` on
  `HeisenbergAlg l R` and the symplectic oscillator Lie algebra `g_l = H_l ⋊ sp_{2n}`.
- `Papers.arxiv_2407_05581.mem_center_symplecticOscillator_iff`,
  `Papers.arxiv_2407_05581.derivedSeries_symplecticOscillator_eq_top`,
  `Papers.arxiv_2407_05581.not_isSemisimple_symplecticOscillator`,
  `Papers.arxiv_2407_05581.maxTrivSubmodule_symplecticOscillator_eq_center`: proof that `g_l`
  is finite-dimensional, perfect, and non-semisimple, with `Z_{g_l}(sp_{2n}(ℂ)) = ℂ z = Z(g_l)`.
- `Papers.arxiv_2407_05581.symmetric_biderivation_symplecticOscillator_eq_zero`,
  `Papers.arxiv_2407_05581.symmetric_biderivation_symplecticOscillator_adjoint_eq_zero`:
  Section 4.4 proof that every symmetric biderivation on `g_l` is trivial.
- `Papers.arxiv_2407_05581.symplecticOscillator_fin_two_witness`: concrete rank-`2`
  (`sp_4(ℂ) ⋉ H_2`) non-vacuity witness.

## Source correspondence

- Section 4.4 (`main.tex`, lines 618–653):
  - Symplectic oscillator algebra `g_n = sp_{2n}(ℂ) ⋉ H_n`: `SymplecticOscillator`,
    `derivedSeries_symplecticOscillator_eq_top`, `not_isSemisimple_symplecticOscillator`,
    `maxTrivSubmodule_symplecticOscillator_eq_center`
  - Theorem (triviality of symmetric biderivations on `g_n`):
    `symmetric_biderivation_symplecticOscillator_adjoint_eq_zero` (and general module form
    `symmetric_biderivation_symplecticOscillator_eq_zero`)

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule Matrix TauCeti

/-! ### Section 4.4: The symplectic oscillator algebras -/

section SymplecticOscillatorSection

/-- The derivation action of `LieAlgebra.Symplectic.sp l R` on `HeisenbergAlg l R`:
`X` acts on `(v, c)` as `(X *ᵥ v, 0)`. -/
def symplecticHeisenbergDeriv (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R] :
    LieAlgebra.Symplectic.sp l R →ₗ⁅R⁆
      LieDerivation R (HeisenbergAlg l R) (HeisenbergAlg l R) where
  toFun X :=
    { toFun := fun u ↦ ⟨X.1 *ᵥ u.vec, 0⟩
      map_add' := fun u v ↦ by ext <;> simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by ext <;> simp [Matrix.mulVec_smul]
      leibniz' := fun u v ↦ by
        ext
        · simp [Matrix.mulVec_zero]
        · change (0 : R) =
            (X.1 *ᵥ v.vec) ⬝ᵥ (Matrix.J l R *ᵥ u.vec) -
              (X.1 *ᵥ u.vec) ⬝ᵥ (Matrix.J l R *ᵥ v.vec)
          have hmem : X.1ᵀ * Matrix.J l R = -(Matrix.J l R * X.1) :=
            (LieAlgebra.Symplectic.mem_sp X.1).mp X.2
          have h1 : (X.1 *ᵥ v.vec) ⬝ᵥ (Matrix.J l R *ᵥ u.vec) =
              -(v.vec ⬝ᵥ (Matrix.J l R *ᵥ (X.1 *ᵥ u.vec))) := by
            rw [← Matrix.vecMul_transpose X.1 v.vec, ← dotProduct_mulVec, Matrix.mulVec_mulVec,
              hmem, Matrix.neg_mulVec, dotProduct_neg, Matrix.mulVec_mulVec]
          have h2 : (X.1 *ᵥ u.vec) ⬝ᵥ (Matrix.J l R *ᵥ v.vec) =
              -(v.vec ⬝ᵥ (Matrix.J l R *ᵥ (X.1 *ᵥ u.vec))) := by
            have hskew := congrArg HeisenbergAlg.cent
              (lie_skew (⟨v.vec, 0⟩ : HeisenbergAlg l R) ⟨X.1 *ᵥ u.vec, 0⟩)
            simp only [HeisenbergAlg.lie_cent, HeisenbergAlg.neg_cent] at hskew
            exact hskew.symm
          rw [h1, h2, sub_self] }
  map_add' X Y := by
    ext u <;> simp [Matrix.add_mulVec]
  map_smul' c X := by
    ext u <;> simp [Matrix.smul_mulVec]
  map_lie' {X Y} := by
    apply LieDerivation.ext
    intro u
    refine HeisenbergAlg.ext ?_ (by simp)
    change (X.1 * Y.1 - Y.1 * X.1) *ᵥ u.vec =
      X.1 *ᵥ (Y.1 *ᵥ u.vec) - Y.1 *ᵥ (X.1 *ᵥ u.vec)
    rw [Matrix.sub_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem symplecticHeisenbergDeriv_toLinearMap (l R : Type*) [Fintype l] [DecidableEq l]
    [CommRing R] (X : LieAlgebra.Symplectic.sp l R) :
    (symplecticHeisenbergDeriv l R X : HeisenbergAlg l R →ₗ[R] HeisenbergAlg l R) =
      { toFun := fun u ↦ ⟨X.1 *ᵥ u.vec, 0⟩
        map_add' := fun u v ↦ by ext <;> simp [Matrix.mulVec_add]
        map_smul' := fun c u ↦ by ext <;> simp [Matrix.mulVec_smul] } := by
  ext u <;> rfl

@[simp, grind =]
theorem symplecticHeisenbergDeriv_apply {l R : Type*} [Fintype l] [DecidableEq l] [CommRing R]
    (X : LieAlgebra.Symplectic.sp l R) (u : HeisenbergAlg l R) :
    symplecticHeisenbergDeriv l R X u = ⟨X.1 *ᵥ u.vec, 0⟩ := by rfl

/-- The **symplectic oscillator Lie algebra**
`g_l = H_l ⋊ sp_{2n}(R) = LieAlgebra.Symplectic.sp l R ⋉ HeisenbergAlg l R` (`main.tex` §4.4). -/
abbrev SymplecticOscillator (l R : Type*) [Fintype l] [DecidableEq l] [CommRing R] :=
  HeisenbergAlg l R ⋊⁅symplecticHeisenbergDeriv l R⁆ LieAlgebra.Symplectic.sp l R

instance instFiniteDimensionalSymplecticOscillator {l K : Type*} [Fintype l] [DecidableEq l]
    [Field K] : FiniteDimensional K (SymplecticOscillator l K) :=
  (LieAlgebra.SemiDirectSum.toProdl (symplecticHeisenbergDeriv l K)).symm.finiteDimensional

/-- An element of `SymplecticOscillator l ℂ` (`l` nonempty) lies in the center iff its vector
component and `sp_{2n}` component both vanish (i.e. it lies in `ℂ z`). -/
theorem mem_center_symplecticOscillator_iff {l : Type*} [Fintype l] [DecidableEq l] [Nonempty l]
    (u : SymplecticOscillator l ℂ) :
    u ∈ LieAlgebra.center ℂ (SymplecticOscillator l ℂ) ↔ u.left.vec = 0 ∧ u.right = 0 := by
  constructor
  · intro hu
    have hact (X : LieAlgebra.Symplectic.sp l ℂ) :
        ⁅(⟨0, X⟩ : SymplecticOscillator l ℂ), u⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule ℂ _ _ u).mp hu ⟨0, X⟩
    have hvec : u.left.vec = 0 := vec_eq_zero_of_forall_sp_mulVec_eq_zero fun X ↦ by
      simpa using congrArg (fun z : SymplecticOscillator l ℂ ↦ z.left.vec) (hact X)
    have hright : u.right = 0 := by
      have _instS := isSemisimple_sp l
      have _instT : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.Symplectic.sp l ℂ) := inferInstance
      have hcent : u.right ∈ LieAlgebra.center ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
        rw [LieModule.mem_maxTrivSubmodule]
        intro X
        have h := congrArg (fun z : SymplecticOscillator l ℂ ↦ z.right) (hact X)
        simpa using h
      rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hcent
    exact ⟨hvec, hright⟩
  · rintro ⟨hvec, hright⟩
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    ext <;> simp [hvec, hright, Matrix.mulVec_zero]

/-- For nonempty `l`, the symplectic oscillator algebra `SymplecticOscillator l ℂ` is **perfect**
(`main.tex` §4.4). -/
theorem derivedSeries_symplecticOscillator_eq_top (l : Type*) [Fintype l] [DecidableEq l]
    [Nonempty l] :
    LieAlgebra.derivedSeries ℂ (SymplecticOscillator l ℂ) 1 = ⊤ := by
  have _instS := isSemisimple_sp l
  have _instK : LieAlgebra.IsKilling ℂ (LieAlgebra.Symplectic.sp l ℂ) :=
    isKilling_of_isSemisimple
  exact heisenberg_semidirect_derivedSeries_eq_top (symplecticHeisenbergDeriv l ℂ)
    (TauCeti.derivedSeries_one_eq_top_of_isKilling ℂ _) LieHom.id (fun _ _ ↦ rfl)

/-- The symplectic oscillator algebra `SymplecticOscillator l ℂ` is **not semisimple**, since
`z = (⟨0, 1⟩, 0)` is a nonzero central element. -/
theorem not_isSemisimple_symplecticOscillator (l : Type*) [Fintype l] [DecidableEq l] :
    ¬ LieAlgebra.IsSemisimple ℂ (SymplecticOscillator l ℂ) := by
  intro _instS
  have _instT : LieAlgebra.HasTrivialRadical ℂ (SymplecticOscillator l ℂ) := inferInstance
  let z₀ : SymplecticOscillator l ℂ := ⟨heisenbergZ, 0⟩
  have hz_cent : z₀ ∈ LieAlgebra.center ℂ (SymplecticOscillator l ℂ) := by
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    ext <;> simp [z₀, Matrix.mulVec_zero]
  rw [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hz_cent
  have h0 := congrArg (fun u : SymplecticOscillator l ℂ ↦ u.left.cent) hz_cent
  simp [z₀] at h0

/-- In `SymplecticOscillator l ℂ` (`l` nonempty), the centralizer of the semisimple subalgebra
`sp l ℂ` equals the center `ℂ z` (`main.tex` §4.4, `Z_{g_n}(sp_{2n}(ℂ)) = ℂ z`). -/
theorem maxTrivSubmodule_symplecticOscillator_eq_center (l : Type*) [Fintype l] [DecidableEq l]
    [Nonempty l] :
    let g₀ := (LieAlgebra.SemiDirectSum.inr (symplecticHeisenbergDeriv l ℂ)).range
    LieModule.maxTrivSubmodule ℂ g₀ (SymplecticOscillator l ℂ) =
      (LieAlgebra.center ℂ (SymplecticOscillator l ℂ)).restr g₀ := by
  intro g₀
  ext u
  rw [LieModule.mem_maxTrivSubmodule]
  change (∀ y : g₀, ⁅(y : SymplecticOscillator l ℂ), u⁆ = 0) ↔
    u ∈ LieAlgebra.center ℂ (SymplecticOscillator l ℂ)
  rw [mem_center_symplecticOscillator_iff]
  constructor
  · intro hu
    have hact (X : LieAlgebra.Symplectic.sp l ℂ) :
        ⁅(⟨0, X⟩ : SymplecticOscillator l ℂ), u⁆ = 0 :=
      hu ⟨⟨0, X⟩, ⟨X, rfl⟩⟩
    have hvec : u.left.vec = 0 := vec_eq_zero_of_forall_sp_mulVec_eq_zero fun X ↦ by
      simpa using congrArg (fun z : SymplecticOscillator l ℂ ↦ z.left.vec) (hact X)
    have hright : u.right = 0 := by
      have _instS := isSemisimple_sp l
      have _instT : LieAlgebra.HasTrivialRadical ℂ (LieAlgebra.Symplectic.sp l ℂ) := inferInstance
      have hcent : u.right ∈ LieAlgebra.center ℂ (LieAlgebra.Symplectic.sp l ℂ) := by
        rw [LieModule.mem_maxTrivSubmodule]
        intro X
        have h := congrArg (fun z : SymplecticOscillator l ℂ ↦ z.right) (hact X)
        simpa using h
      rwa [LieAlgebra.center_eq_bot, LieSubmodule.mem_bot] at hcent
    exact ⟨hvec, hright⟩
  · rintro ⟨hvec, hright⟩ ⟨_, ⟨X, rfl⟩⟩
    ext <;> simp [hvec, hright]

/-- Every symmetric biderivation from `SymplecticOscillator l ℂ` (`l` nonempty) into any
finite-dimensional module is trivial, via Theorem 4.5. -/
theorem symmetric_biderivation_symplecticOscillator_eq_zero {l V : Type*}
    [Fintype l] [DecidableEq l] [Nonempty l]
    [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SymplecticOscillator l ℂ) V]
    [LieModule ℂ (SymplecticOscillator l ℂ) V] [FiniteDimensional ℂ V]
    {δ : SymplecticOscillator l ℂ →ₗ[ℂ] SymplecticOscillator l ℂ →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  let inr := LieAlgebra.SemiDirectSum.inr (symplecticHeisenbergDeriv l ℂ)
  let g₀ : LieSubalgebra ℂ (SymplecticOscillator l ℂ) := inr.range
  have hinj : Function.Injective inr := fun _ _ h ↦ congrArg LieAlgebra.SemiDirectSum.right h
  let e : LieAlgebra.Symplectic.sp l ℂ ≃ₗ⁅ℂ⁆ g₀ :=
    LieHom.equivRangeOfInjective inr hinj
  have _instSp := isSemisimple_sp l
  have _instG₀ : LieAlgebra.IsSemisimple ℂ g₀ := isSemisimple_of_lieEquiv e
  exact symmetric_biderivation_eq_zero_of_isPerfect_of_centralizer_eq_center
    (derivedSeries_symplecticOscillator_eq_top l) g₀
    (maxTrivSubmodule_symplecticOscillator_eq_center l) hδ

/-- **Section 4.4 Theorem**: all symmetric biderivations of the symplectic oscillator Lie algebra
`SymplecticOscillator l ℂ` (`l` nonempty) are trivial. -/
theorem symmetric_biderivation_symplecticOscillator_adjoint_eq_zero {l : Type*}
    [Fintype l] [DecidableEq l] [Nonempty l]
    {δ : SymplecticOscillator l ℂ →ₗ[ℂ]
      SymplecticOscillator l ℂ →ₗ[ℂ] SymplecticOscillator l ℂ}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 :=
  symmetric_biderivation_symplecticOscillator_eq_zero hδ

/-- Non-vacuity witness at rank `Fin 2`: `SymplecticOscillator (Fin 2) ℂ` (`sp_4(ℂ) ⋉ H_2`) is
finite-dimensional, perfect, non-semisimple, satisfies `⁅e_i, e_{2+i}⁆ = z ≠ 0`, and admits only
trivial symmetric biderivations. -/
theorem symplecticOscillator_fin_two_witness :
    ⁅(heisenbergVecL (0 : Fin 2) : HeisenbergAlg (Fin 2) ℂ),
        (heisenbergVecR 0 : HeisenbergAlg (Fin 2) ℂ)⁆ = heisenbergZ ∧
      ⁅(heisenbergVecL (1 : Fin 2) : HeisenbergAlg (Fin 2) ℂ),
          (heisenbergVecR 1 : HeisenbergAlg (Fin 2) ℂ)⁆ = heisenbergZ ∧
      (heisenbergZ : HeisenbergAlg (Fin 2) ℂ) ≠ 0 ∧
      FiniteDimensional ℂ (SymplecticOscillator (Fin 2) ℂ) ∧
      LieAlgebra.derivedSeries ℂ (SymplecticOscillator (Fin 2) ℂ) 1 = ⊤ ∧
      ¬ LieAlgebra.IsSemisimple ℂ (SymplecticOscillator (Fin 2) ℂ) ∧
      (∀ δ : SymplecticOscillator (Fin 2) ℂ →ₗ[ℂ]
          SymplecticOscillator (Fin 2) ℂ →ₗ[ℂ] SymplecticOscillator (Fin 2) ℂ,
        IsSymmetricBiderivation δ → δ = 0) :=
  ⟨bracket_heisenbergVecL_heisenbergVecR 0,
    bracket_heisenbergVecL_heisenbergVecR 1,
    heisenbergZ_ne_zero,
    inferInstance,
    derivedSeries_symplecticOscillator_eq_top (Fin 2),
    not_isSemisimple_symplecticOscillator (Fin 2),
    fun _ hδ ↦ symmetric_biderivation_symplecticOscillator_adjoint_eq_zero hδ⟩

end SymplecticOscillatorSection

end Papers.arxiv_2407_05581

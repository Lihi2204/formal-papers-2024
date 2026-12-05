module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Basdouri Imed, Jean Lerbet, Bouzid Mosbahi,
   "Quasi-Centroids and Quasi-Derivations of low-dimensional Zinbiel algebras",
   arXiv:2411.09532, https://arxiv.org/abs/2411.09532. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_09532.GeneralTheory
public import Mathlib.Algebra.DirectSum.Decomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Direct-Sum Decomposition of Quasi-Centroids, Indecomposability, and Smallness Criteria

Formalization of `Theorem t5` and its `Corollary` from Section 3 of Basdouri, Lerbet, and
Mosbahi (`arXiv:2411.09532`), together with the Case-1 repair of the `C₁` typo, and general
indecomposability, isomorphism-invariance, and smallness infrastructure for Zinbiel algebras.

## Main results

- `idealProj`, `idealProj_idealIncl_self`, `idealProj_idealIncl_ne`,
  `sum_idealIncl_comp_idealProj`: canonical projections for an internal direct sum of ideals.
- `diagQuasiCentroidPiece`, `crossQuasiCentroidPiece`, `cor_L457_quasiCentroid_decomp`,
  `quasiCentroidDecompEquiv`: general `m`-fold direct-sum decomposition of `QΓ(Z)` with joint
  independence and explicit linear equivalence.
- `thm_t5_quasiCentroid_decomp`, `thm_t5_quasiCentroidEquiv`, `thm_t5_C1_typo_example`:
  binary direct-sum decomposition (`Theorem t5`) and Case-1 demonstration of the `ϕ(Z₁) = 0` typo.
- `ideal_inter_center_ne_bot_of_isZinbielNilpotent`,
  `isIndecomposable_of_nilpotent_center_le_span`, `isIndecomposable_of_fin4_center_and_det`:
  nilpotent-ideal center intersection and indecomposability criteria.
- `isIndecomposable_congr`, `isSmallQuasiCentroidIndec_congr`, `isSmallQuasiCentroid_congr`:
  invariance under `ZinbielEquiv`.
- `isSmallQuasiCentroidIndec_of_finrank_le_one`, `isSmallQuasiCentroid_of_zero_mul`:
  smallness for 1-dimensional and zero-multiplication Zinbiel algebras.

## Source correspondence

- `main.tex` (`arXiv:2411.09532`):
  - `L446–455`: binary direct-sum decomposition of `QΓ(Z)` (Case-1 `ϕ(Z₁) = 0`
    typo at `L453`).
  - `L457–463`: `m`-fold direct-sum corollary for `QΓ(Z)`.
  - `L466–471`: smallness definitions for indecomposable and decomposable Zinbiel algebras.

## Formalization notes

See `Papers/arxiv_2411_09532/README.md` (`## Formalization Notes`) for the Case-1 `ϕ(Z₁) = 0`
typo at `main.tex:453` in `\label{t5}` and its formal repair.
-/

public section

namespace Papers.arxiv_2411_09532

section DirectSumProjections

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Canonical `R`-linear projection from `algRing Z` onto the `i`-th ideal summand
`algRing (idealZinbiel Z (hI i))` for an internal direct sum `Z = ⨁ i, U i`. -/
noncomputable def idealProj (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) :
    algRing Z →ₗ[R] algRing (idealZinbiel Z (hI i)) :=
  let : DirectSum.Decomposition U :=
    DirectSum.IsInternal.chooseDecomposition U
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hsup htop)
  (LinearMap.toBilinAlg (idealZinbiel Z (hI i)).prec).toLinearMap.comp
    ((DirectSum.component R (Fin m) (fun j ↦ U j) i).comp
      (DirectSum.decomposeLinearEquiv U).toLinearMap)

theorem idealProj_idealIncl_self (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m)
    (y : algRing (idealZinbiel Z (hI i))) :
    idealProj Z hI hsup htop i (idealIncl Z (hI i) y) = y := by
  let : DirectSum.Decomposition U :=
    DirectSum.IsInternal.chooseDecomposition U
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hsup htop)
  let y' : U i := LinearMap.ofBilinAlg (idealZinbiel Z (hI i)).prec y
  have hincl : idealIncl Z (hI i) y = (y' : algRing Z) := idealIncl_apply Z (hI i) y
  simp only [idealProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hincl]
  rw [DirectSum.decomposeLinearEquiv_apply_coe U i y', DirectSum.component.lof_self]
  exact LinearMap.toBilinAlg_ofBilinAlg y

theorem idealProj_idealIncl_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i j : Fin m} (hij : i ≠ j)
    (y : algRing (idealZinbiel Z (hI j))) :
    idealProj Z hI hsup htop i (idealIncl Z (hI j) y) = 0 := by
  let : DirectSum.Decomposition U :=
    DirectSum.IsInternal.chooseDecomposition U
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hsup htop)
  let y' : U j := LinearMap.ofBilinAlg (idealZinbiel Z (hI j)).prec y
  have hincl : idealIncl Z (hI j) y = (y' : algRing Z) := idealIncl_apply Z (hI j) y
  simp only [idealProj, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hincl]
  rw [DirectSum.decomposeLinearEquiv_apply_coe U j y', DirectSum.component.of]
  simp [hij.symm]

theorem sum_idealIncl_comp_idealProj (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) :
    ∑ i : Fin m, (idealIncl Z (hI i)).comp (idealProj Z hI hsup htop i) = LinearMap.id := by
  let : DirectSum.Decomposition U :=
    DirectSum.IsInternal.chooseDecomposition U
      (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hsup htop)
  refine DirectSum.decompose_lhom_ext (ℳ := U) fun j ↦ ?_
  ext u
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.id_apply,
    Submodule.coe_subtype]
  let u' : algRing (idealZinbiel Z (hI j)) :=
    LinearMap.toBilinAlg (idealZinbiel Z (hI j)).prec u
  have hu : (u : algRing Z) = idealIncl Z (hI j) u' := by
    simp [idealIncl_apply, u', LinearMap.toBilinAlg_val]
  rw [hu, Finset.sum_eq_single j]
  · rw [idealProj_idealIncl_self]
  · intro i _ hij
    rw [idealProj_idealIncl_ne Z hI hsup htop hij, map_zero]
  · intro hj
    exact (hj (Finset.mem_univ j)).elim

theorem sum_idealIncl_idealProj_apply (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (x : algRing Z) :
    ∑ i : Fin m, idealIncl Z (hI i) (idealProj Z hI hsup htop i x) = x := by
  have h := LinearMap.congr_fun (sum_idealIncl_comp_idealProj Z hI hsup htop) x
  simpa [LinearMap.sum_apply, LinearMap.comp_apply] using h

theorem idealIncl_mul_idealIncl_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) {i j : Fin m} (hij : i ≠ j)
    (x : algRing (idealZinbiel Z (hI i))) (y : algRing (idealZinbiel Z (hI j))) :
    idealIncl Z (hI i) x * idealIncl Z (hI j) y = 0 := by
  have hmemi : idealIncl Z (hI i) x * idealIncl Z (hI j) y ∈ U i :=
    (hI i).2 _ (idealIncl_mem Z (hI i) x) _
  have hmemj : idealIncl Z (hI i) x * idealIncl Z (hI j) y ∈ U j :=
    (hI j).1 _ _ (idealIncl_mem Z (hI j) y)
  exact (Submodule.disjoint_def.mp (hsup.pairwiseDisjoint hij)) _ hmemi hmemj

theorem idealProj_mul (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) (x y : algRing Z) :
    idealProj Z hI hsup htop i (x * y) =
      idealProj Z hI hsup htop i x * idealProj Z hI hsup htop i y := by
  have hx := (sum_idealIncl_idealProj_apply Z hI hsup htop x).symm
  have hy := (sum_idealIncl_idealProj_apply Z hI hsup htop y).symm
  conv_lhs => rw [hx, hy]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single i]
    · rw [← idealIncl_mul, idealProj_idealIncl_self]
    · intro b _ hbi
      rw [idealIncl_mul_idealIncl_ne Z hI hsup hbi, map_zero]
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  · intro a _ hai
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    by_cases hab : a = b
    · subst hab
      rw [← idealIncl_mul, idealProj_idealIncl_ne Z hI hsup htop hai.symm]
    · rw [idealIncl_mul_idealIncl_ne Z hI hsup (Ne.symm hab), map_zero]
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem idealIncl_idealProj_of_mem (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i : Fin m} {x : algRing Z} (hx : x ∈ U i) :
    idealIncl Z (hI i) (idealProj Z hI hsup htop i x) = x := by
  let x' : algRing (idealZinbiel Z (hI i)) :=
    LinearMap.toBilinAlg (idealZinbiel Z (hI i)).prec ⟨x, hx⟩
  have hx' : x = idealIncl Z (hI i) x' := by simp [idealIncl_apply, x', LinearMap.toBilinAlg_val]
  conv_lhs => rw [hx', idealProj_idealIncl_self]
  exact hx'.symm

theorem idealProj_of_mem_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i j : Fin m} (hij : i ≠ j)
    {x : algRing Z} (hx : x ∈ U j) :
    idealProj Z hI hsup htop i x = 0 := by
  let x' : algRing (idealZinbiel Z (hI j)) :=
    LinearMap.toBilinAlg (idealZinbiel Z (hI j)).prec ⟨x, hx⟩
  have hx' : x = idealIncl Z (hI j) x' := by simp [idealIncl_apply, x', LinearMap.toBilinAlg_val]
  rw [hx', idealProj_idealIncl_ne Z hI hsup htop hij]

end DirectSumProjections

section QuasiCentroidDecomposition

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- Embedding of `End_R(U_i)` into `End_R(Z)` via `idealIncl` and `idealProj`. -/
noncomputable def diagQuasiCentroidEmbed (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) :
    Module.End R (algRing (idealZinbiel Z (hI i))) →ₗ[R] Module.End R (algRing Z) where
  toFun ψ := (idealIncl Z (hI i)).comp (ψ.comp (idealProj Z hI hsup htop i))
  map_add' ψ₁ ψ₂ := by ext x; simp
  map_smul' r ψ := by ext x; simp

theorem diagQuasiCentroidEmbed_def (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m)
    (ψ : Module.End R (algRing (idealZinbiel Z (hI i)))) :
    diagQuasiCentroidEmbed Z hI hsup htop i ψ =
      (idealIncl Z (hI i)).comp (ψ.comp (idealProj Z hI hsup htop i)) := (rfl)

@[simp]
theorem diagQuasiCentroidEmbed_apply (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m)
    (ψ : Module.End R (algRing (idealZinbiel Z (hI i)))) (x : algRing Z) :
    diagQuasiCentroidEmbed Z hI hsup htop i ψ x =
      idealIncl Z (hI i) (ψ (idealProj Z hI hsup htop i x)) := (rfl)

/-- The `i`-th diagonal piece of `QΓ(Z)` corresponding to `QΓ(U_i)`. -/
noncomputable def diagQuasiCentroidPiece (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) :
    Submodule R (Module.End R (algRing Z)) :=
  (zinbielQuasiCentroid (idealZinbiel Z (hI i))).map (diagQuasiCentroidEmbed Z hI hsup htop i)

theorem diagQuasiCentroidPiece_def (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) :
    diagQuasiCentroidPiece Z hI hsup htop i =
      (zinbielQuasiCentroid (idealZinbiel Z (hI i))).map
        (diagQuasiCentroidEmbed Z hI hsup htop i) := (rfl)

theorem mem_diagQuasiCentroidPiece_iff (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) {φ : Module.End R (algRing Z)} :
    φ ∈ diagQuasiCentroidPiece Z hI hsup htop i ↔
      ∃ ψ ∈ zinbielQuasiCentroid (idealZinbiel Z (hI i)),
        (idealIncl Z (hI i)).comp (ψ.comp (idealProj Z hI hsup htop i)) = φ := Iff.rfl

/-- Submodule of `R`-linear maps `U_i →ₗ[R] U_j` taking values in `C(U_j)`. -/
def crossCenterHomSubmodule (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i)) (i j : Fin m) :
    Submodule R (algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j))) where
  carrier := {θ | ∀ x, θ x ∈ zinbielCenter (idealZinbiel Z (hI j))}
  zero_mem' _ := Submodule.zero_mem _
  add_mem' h₁ h₂ x := Submodule.add_mem _ (h₁ x) (h₂ x)
  smul_mem' r _ h x := Submodule.smul_mem _ r (h x)

@[simp]
theorem mem_crossCenterHomSubmodule_iff (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i)) (i j : Fin m)
    {θ : algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j))} :
    θ ∈ crossCenterHomSubmodule Z hI i j ↔
      ∀ x, θ x ∈ zinbielCenter (idealZinbiel Z (hI j)) := Iff.rfl

/-- Embedding of `Hom_R(U_i, U_j)` into `End_R(Z)` via `idealIncl` and `idealProj`. -/
noncomputable def crossQuasiCentroidEmbed (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i j : Fin m) :
    (algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j))) →ₗ[R]
      Module.End R (algRing Z) where
  toFun θ := (idealIncl Z (hI j)).comp (θ.comp (idealProj Z hI hsup htop i))
  map_add' θ₁ θ₂ := by ext x; simp
  map_smul' r θ := by ext x; simp

@[simp]
theorem crossQuasiCentroidEmbed_apply (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i j : Fin m)
    (θ : algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j)))
    (x : algRing Z) :
    crossQuasiCentroidEmbed Z hI hsup htop i j θ x =
      idealIncl Z (hI j) (θ (idealProj Z hI hsup htop i x)) := (rfl)

/-- The off-diagonal piece `C_{ij}` inside `End_R(Z)`: `⊥` when `i = j`, and the embedded image
of `Hom_R(U_i, C(U_j))` when `i ≠ j`. -/
noncomputable def crossQuasiCentroidPiece (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i j : Fin m) :
    Submodule R (Module.End R (algRing Z)) :=
  if i = j then ⊥
  else (crossCenterHomSubmodule Z hI i j).map (crossQuasiCentroidEmbed Z hI hsup htop i j)

@[simp]
theorem crossQuasiCentroidPiece_self (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) :
    crossQuasiCentroidPiece Z hI hsup htop i i = ⊥ := by
  simp [crossQuasiCentroidPiece]

theorem crossQuasiCentroidPiece_of_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i j : Fin m} (hij : i ≠ j) :
    crossQuasiCentroidPiece Z hI hsup htop i j =
      (crossCenterHomSubmodule Z hI i j).map (crossQuasiCentroidEmbed Z hI hsup htop i j) := by
  simp [crossQuasiCentroidPiece, hij]

theorem mem_crossQuasiCentroidPiece_of_ne_iff (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i j : Fin m} (hij : i ≠ j)
    {φ : Module.End R (algRing Z)} :
    φ ∈ crossQuasiCentroidPiece Z hI hsup htop i j ↔
      ∃ θ : algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j)),
        (∀ x, θ x ∈ zinbielCenter (idealZinbiel Z (hI j))) ∧
        (idealIncl Z (hI j)).comp (θ.comp (idealProj Z hI hsup htop i)) = φ := by
  rw [crossQuasiCentroidPiece_of_ne Z hI hsup htop hij, Submodule.mem_map]
  rfl

private theorem diagQuasiCentroidPiece_le (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m) :
    diagQuasiCentroidPiece Z hI hsup htop i ≤ zinbielQuasiCentroid Z := by
  intro φ hφ
  rw [mem_diagQuasiCentroidPiece_iff] at hφ
  rcases hφ with ⟨ψ, hψ, rfl⟩
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hψ ⊢
  intro x y
  have hy := (sum_idealIncl_idealProj_apply Z hI hsup htop y).symm
  have hx := (sum_idealIncl_idealProj_apply Z hI hsup htop x).symm
  have hL : idealIncl Z (hI i) (ψ (idealProj Z hI hsup htop i x)) * y =
      idealIncl Z (hI i) (ψ (idealProj Z hI hsup htop i x) * idealProj Z hI hsup htop i y) := by
    conv_lhs => rw [hy, Finset.mul_sum]
    rw [Finset.sum_eq_single i]
    · exact (idealIncl_mul Z (hI i) _ _).symm
    · intro k _ hki
      exact idealIncl_mul_idealIncl_ne Z hI hsup hki.symm _ _
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  have hR : x * idealIncl Z (hI i) (ψ (idealProj Z hI hsup htop i y)) =
      idealIncl Z (hI i) (idealProj Z hI hsup htop i x * ψ (idealProj Z hI hsup htop i y)) := by
    conv_lhs => rw [hx, Finset.sum_mul]
    rw [Finset.sum_eq_single i]
    · exact (idealIncl_mul Z (hI i) _ _).symm
    · intro k _ hki
      exact idealIncl_mul_idealIncl_ne Z hI hsup hki _ _
    · intro hi
      exact (hi (Finset.mem_univ i)).elim
  simp only [LinearMap.comp_apply]
  rw [hL, hR, hψ]

private theorem crossQuasiCentroidPiece_le (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i j : Fin m) :
    crossQuasiCentroidPiece Z hI hsup htop i j ≤ zinbielQuasiCentroid Z := by
  by_cases hij : i = j
  · subst hij
    rw [crossQuasiCentroidPiece_self]
    exact bot_le
  · intro φ hφ
    rw [mem_crossQuasiCentroidPiece_of_ne_iff Z hI hsup htop hij] at hφ
    rcases hφ with ⟨θ, hθ, rfl⟩
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff]
    intro x y
    have hL : idealIncl Z (hI j) (θ (idealProj Z hI hsup htop i x)) * y = 0 := by
      conv_lhs => rw [← sum_idealIncl_idealProj_apply Z hI hsup htop y, Finset.mul_sum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : j = k
      · subst hkj
        rw [← idealIncl_mul]
        have hmem := (NonAssocAlgebra.mem_annihilator_iff.mp (hθ (idealProj Z hI hsup htop i x))
          (idealProj Z hI hsup htop j y)).1
        rw [hmem, map_zero]
      · exact idealIncl_mul_idealIncl_ne Z hI hsup hkj _ _
    have hR : x * idealIncl Z (hI j) (θ (idealProj Z hI hsup htop i y)) = 0 := by
      conv_lhs => rw [← sum_idealIncl_idealProj_apply Z hI hsup htop x, Finset.sum_mul]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj
        rw [← idealIncl_mul]
        have hmem := (NonAssocAlgebra.mem_annihilator_iff.mp (hθ (idealProj Z hI hsup htop i y))
          (idealProj Z hI hsup htop k x)).2
        rw [hmem, map_zero]
      · exact idealIncl_mul_idealIncl_ne Z hI hsup hkj _ _
    simp only [LinearMap.comp_apply]
    rw [hL, hR]

private noncomputable def blockHom (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (a b : Fin m) :
    Module.End R (algRing Z) →ₗ[R]
      (algRing (idealZinbiel Z (hI a)) →ₗ[R] algRing (idealZinbiel Z (hI b))) where
  toFun φ := (idealProj Z hI hsup htop b).comp (φ.comp (idealIncl Z (hI a)))
  map_add' φ₁ φ₂ := by ext x; simp
  map_smul' r φ := by ext x; simp

private theorem blockHom_diag_mem_quasiCentroid (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {φ : Module.End R (algRing Z)}
    (hφ : φ ∈ zinbielQuasiCentroid Z) (i : Fin m) :
    blockHom Z hI hsup htop i i φ ∈ zinbielQuasiCentroid (idealZinbiel Z (hI i)) := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hφ ⊢
  intro x y
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  calc
    idealProj Z hI hsup htop i (φ (idealIncl Z (hI i) x)) * y
        = idealProj Z hI hsup htop i (φ (idealIncl Z (hI i) x)) *
            idealProj Z hI hsup htop i (idealIncl Z (hI i) y) := by
          rw [idealProj_idealIncl_self]
    _ = idealProj Z hI hsup htop i (φ (idealIncl Z (hI i) x) * idealIncl Z (hI i) y) :=
          (idealProj_mul Z hI hsup htop i _ _).symm
    _ = idealProj Z hI hsup htop i (idealIncl Z (hI i) x * φ (idealIncl Z (hI i) y)) := by
          rw [hφ]
    _ = idealProj Z hI hsup htop i (idealIncl Z (hI i) x) *
          idealProj Z hI hsup htop i (φ (idealIncl Z (hI i) y)) :=
          idealProj_mul Z hI hsup htop i _ _
    _ = x * idealProj Z hI hsup htop i (φ (idealIncl Z (hI i) y)) := by
          rw [idealProj_idealIncl_self]

private theorem blockHom_cross_mem_center (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {φ : Module.End R (algRing Z)}
    (hφ : φ ∈ zinbielQuasiCentroid Z) {i j : Fin m} (hij : i ≠ j)
    (x : algRing (idealZinbiel Z (hI i))) :
    blockHom Z hI hsup htop i j φ x ∈ zinbielCenter (idealZinbiel Z (hI j)) := by
  rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
    PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hφ
  rw [NonAssocAlgebra.mem_annihilator_iff]
  intro y
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply]
  have hdisj := Submodule.disjoint_def.mp (hsup.pairwiseDisjoint hij)
  have h1 : φ (idealIncl Z (hI i) x) * idealIncl Z (hI j) y = 0 := by
    have heq := hφ (idealIncl Z (hI i) x) (idealIncl Z (hI j) y)
    have hmem_i : idealIncl Z (hI i) x * φ (idealIncl Z (hI j) y) ∈ U i :=
      (hI i).2 _ (idealIncl_mem Z (hI i) x) _
    have hmem_j : φ (idealIncl Z (hI i) x) * idealIncl Z (hI j) y ∈ U j :=
      (hI j).1 _ _ (idealIncl_mem Z (hI j) y)
    exact hdisj _ (heq ▸ hmem_i) hmem_j
  have h2 : idealIncl Z (hI j) y * φ (idealIncl Z (hI i) x) = 0 := by
    have heq := hφ (idealIncl Z (hI j) y) (idealIncl Z (hI i) x)
    have hmem_i : φ (idealIncl Z (hI j) y) * idealIncl Z (hI i) x ∈ U i :=
      (hI i).1 _ _ (idealIncl_mem Z (hI i) x)
    have hmem_j : idealIncl Z (hI j) y * φ (idealIncl Z (hI i) x) ∈ U j :=
      (hI j).2 _ (idealIncl_mem Z (hI j) y) _
    exact hdisj _ (heq ▸ hmem_i) hmem_j
  constructor
  · rw [← idealProj_idealIncl_self Z hI hsup htop j y, ← idealProj_mul, h1, map_zero]
  · rw [← idealProj_idealIncl_self Z hI hsup htop j y, ← idealProj_mul, h2, map_zero]

private theorem end_eq_sum_blockHom (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (φ : Module.End R (algRing Z)) :
    φ = ∑ i : Fin m, ∑ j : Fin m,
      (idealIncl Z (hI j)).comp
        ((blockHom Z hI hsup htop i j φ).comp (idealProj Z hI hsup htop i)) := by
  ext x
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, blockHom, LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [Finset.sum_comm]
  have hinner : ∀ j : Fin m,
      ∑ i : Fin m, idealIncl Z (hI j) (idealProj Z hI hsup htop j
        (φ (idealIncl Z (hI i) (idealProj Z hI hsup htop i x)))) =
      idealIncl Z (hI j) (idealProj Z hI hsup htop j (φ x)) := by
    intro j
    rw [← map_sum, ← map_sum, ← map_sum, sum_idealIncl_idealProj_apply]
  simp_rw [hinner, sum_idealIncl_idealProj_apply]

private theorem blockHom_diagPiece_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i a b : Fin m} (hab : a ≠ i ∨ b ≠ i)
    {φ : Module.End R (algRing Z)} (hφ : φ ∈ diagQuasiCentroidPiece Z hI hsup htop i) :
    blockHom Z hI hsup htop a b φ = 0 := by
  rw [mem_diagQuasiCentroidPiece_iff] at hφ
  rcases hφ with ⟨ψ, _, rfl⟩
  ext x
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.zero_apply]
  rcases hab with ha | hb
  · rw [idealProj_idealIncl_ne Z hI hsup htop ha.symm, map_zero, map_zero, map_zero]
  · rw [idealProj_idealIncl_ne Z hI hsup htop hb]

private theorem blockHom_crossPiece_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i j a b : Fin m}
    (hij : i ≠ j) (hab : a ≠ i ∨ b ≠ j)
    {φ : Module.End R (algRing Z)} (hφ : φ ∈ crossQuasiCentroidPiece Z hI hsup htop i j) :
    blockHom Z hI hsup htop a b φ = 0 := by
  rw [mem_crossQuasiCentroidPiece_of_ne_iff Z hI hsup htop hij] at hφ
  rcases hφ with ⟨θ, _, rfl⟩
  ext x
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply, LinearMap.zero_apply]
  rcases hab with ha | hb
  · rw [idealProj_idealIncl_ne Z hI hsup htop ha.symm, map_zero, map_zero, map_zero]
  · rw [idealProj_idealIncl_ne Z hI hsup htop hb]

/-- `m`-fold direct-sum decomposition of `QΓ(Z)` (`main.tex` Corollary after `Theorem t5`):
`QΓ(Z)` is the internal direct sum of the diagonal `QΓ(U_i)` pieces and the off-diagonal
`C_{ij} = Hom_R(U_i, C(U_j))` (`i ≠ j`) pieces. -/
theorem cor_L457_quasiCentroid_decomp (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) :
    zinbielQuasiCentroid Z =
        (⨆ i : Fin m, diagQuasiCentroidPiece Z hI hsup htop i) ⊔
        (⨆ i : Fin m, ⨆ j : Fin m, crossQuasiCentroidPiece Z hI hsup htop i j) ∧
      iSupIndep
        (Sum.elim
          (fun i : Fin m ↦ diagQuasiCentroidPiece Z hI hsup htop i)
          (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦
            crossQuasiCentroidPiece Z hI hsup htop p.1.1 p.1.2)) := by
  constructor
  · refine le_antisymm ?_ ?_
    · intro φ hφ
      rw [end_eq_sum_blockHom Z hI hsup htop φ]
      refine Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ ?_
      by_cases hij : i = j
      · subst hij
        refine Submodule.mem_sup_left (Submodule.mem_iSup_of_mem i ?_)
        exact (mem_diagQuasiCentroidPiece_iff Z hI hsup htop i).mpr
          ⟨blockHom Z hI hsup htop i i φ, blockHom_diag_mem_quasiCentroid Z hI hsup htop hφ i, rfl⟩
      · refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem i
          (Submodule.mem_iSup_of_mem j ?_))
        rw [mem_crossQuasiCentroidPiece_of_ne_iff Z hI hsup htop hij]
        exact ⟨blockHom Z hI hsup htop i j φ,
          blockHom_cross_mem_center Z hI hsup htop hφ hij, rfl⟩
    · refine sup_le (iSup_le fun i ↦ diagQuasiCentroidPiece_le Z hI hsup htop i)
        (iSup₂_le fun i j ↦ crossQuasiCentroidPiece_le Z hI hsup htop i j)
  · rw [iSupIndep_def]
    intro k
    let pieces := Sum.elim
      (fun i : Fin m ↦ diagQuasiCentroidPiece Z hI hsup htop i)
      (fun p : {p : Fin m × Fin m // p.1 ≠ p.2} ↦
        crossQuasiCentroidPiece Z hI hsup htop p.1.1 p.1.2)
    let coords : Fin m ⊕ {p : Fin m × Fin m // p.1 ≠ p.2} → Fin m × Fin m
      | Sum.inl i => (i, i)
      | Sum.inr p => p.1
    have hker : ⨆ (l) (_ : l ≠ k), pieces l ≤
        LinearMap.ker (blockHom Z hI hsup htop (coords k).1 (coords k).2) := by
      refine iSup₂_le fun l hlk φ hφ ↦ ?_
      rw [LinearMap.mem_ker]
      rcases l with i | p <;> rcases k with i' | p'
      · have hii' : i ≠ i' := fun h ↦ hlk (congrArg Sum.inl h)
        exact blockHom_diagPiece_ne Z hI hsup htop (Or.inl hii'.symm) hφ
      · have hne : p'.1.1 ≠ i ∨ p'.1.2 ≠ i := by
          by_contra h
          push Not at h
          exact p'.2 (h.1.trans h.2.symm)
        exact blockHom_diagPiece_ne Z hI hsup htop hne hφ
      · have hne : i' ≠ p.1.1 ∨ i' ≠ p.1.2 := by
          by_contra h
          push Not at h
          exact p.2 (h.1.symm.trans h.2)
        exact blockHom_crossPiece_ne Z hI hsup htop p.2 hne hφ
      · have hpp' : (p'.1.1 ≠ p.1.1 ∨ p'.1.2 ≠ p.1.2) := by
          by_contra h
          push Not at h
          exact hlk (congrArg Sum.inr (Subtype.ext (Prod.ext h.1.symm h.2.symm)))
        exact blockHom_crossPiece_ne Z hI hsup htop p.2 hpp' hφ
    rw [Submodule.disjoint_def]
    intro φ hφk hφrest
    have hzero_k : blockHom Z hI hsup htop (coords k).1 (coords k).2 φ = 0 :=
      LinearMap.mem_ker.mp (hker hφrest)
    have hzero_all : ∀ a b : Fin m, blockHom Z hI hsup htop a b φ = 0 := by
      intro a b
      by_cases hab : (a, b) = coords k
      · have ha : a = (coords k).1 := congrArg Prod.fst hab
        have hb : b = (coords k).2 := congrArg Prod.snd hab
        subst ha hb
        exact hzero_k
      · rcases k with i | p
        · have hor : a ≠ i ∨ b ≠ i := by
            by_contra h
            push Not at h
            exact hab (Prod.ext h.1 h.2)
          exact blockHom_diagPiece_ne Z hI hsup htop hor hφk
        · have hor : a ≠ p.1.1 ∨ b ≠ p.1.2 := by
            by_contra h
            push Not at h
            exact hab (Prod.ext h.1 h.2)
          exact blockHom_crossPiece_ne Z hI hsup htop p.2 hor hφk
    rw [end_eq_sum_blockHom Z hI hsup htop φ]
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦ ?_
    rw [hzero_all a b]
    ext x
    simp

private theorem eq_of_blockHom_eq (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {φ₁ φ₂ : Module.End R (algRing Z)}
    (h : ∀ a b : Fin m, blockHom Z hI hsup htop a b φ₁ = blockHom Z hI hsup htop a b φ₂) :
    φ₁ = φ₂ := by
  rw [end_eq_sum_blockHom Z hI hsup htop φ₁, end_eq_sum_blockHom Z hI hsup htop φ₂]
  simp_rw [h]

private theorem blockHom_diagQuasiCentroidEmbed_self (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i : Fin m)
    (ψ : Module.End R (algRing (idealZinbiel Z (hI i)))) :
    blockHom Z hI hsup htop i i (diagQuasiCentroidEmbed Z hI hsup htop i ψ) = ψ := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    diagQuasiCentroidEmbed_apply, idealProj_idealIncl_self]

private theorem blockHom_diagQuasiCentroidEmbed_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i a b : Fin m} (hab : a ≠ i ∨ b ≠ i)
    (ψ : Module.End R (algRing (idealZinbiel Z (hI i)))) :
    blockHom Z hI hsup htop a b (diagQuasiCentroidEmbed Z hI hsup htop i ψ) = 0 := by
  ext x
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    diagQuasiCentroidEmbed_apply, LinearMap.zero_apply]
  rcases hab with ha | hb
  · rw [idealProj_idealIncl_ne Z hI hsup htop ha.symm, map_zero, map_zero, map_zero]
  · rw [idealProj_idealIncl_ne Z hI hsup htop hb]

private theorem blockHom_crossQuasiCentroidEmbed_self (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) (i j : Fin m)
    (θ : algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j))) :
    blockHom Z hI hsup htop i j (crossQuasiCentroidEmbed Z hI hsup htop i j θ) = θ := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    crossQuasiCentroidEmbed_apply, idealProj_idealIncl_self]

private theorem blockHom_crossQuasiCentroidEmbed_ne (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) {i j a b : Fin m} (hab : a ≠ i ∨ b ≠ j)
    (θ : algRing (idealZinbiel Z (hI i)) →ₗ[R] algRing (idealZinbiel Z (hI j))) :
    blockHom Z hI hsup htop a b (crossQuasiCentroidEmbed Z hI hsup htop i j θ) = 0 := by
  ext x
  simp only [blockHom, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
    crossQuasiCentroidEmbed_apply, LinearMap.zero_apply]
  rcases hab with ha | hb
  · rw [idealProj_idealIncl_ne Z hI hsup htop ha.symm, map_zero, map_zero, map_zero]
  · rw [idealProj_idealIncl_ne Z hI hsup htop hb]

/-- Explicit `R`-linear isomorphism between `QΓ(Z)` and the product of the diagonal
`QΓ(U_i)` pieces and the off-diagonal `Hom_R(U_i, C(U_j))` pieces (`i ≠ j`). -/
noncomputable def quasiCentroidDecompEquiv (Z : ZinbielAlgebra R A) {m : ℕ}
    {U : Fin m → Submodule R (algRing Z)} (hI : ∀ i, IsZinbielIdeal Z (U i))
    (hsup : iSupIndep U) (htop : ⨆ i, U i = ⊤) :
    zinbielQuasiCentroid Z ≃ₗ[R]
      (∀ i : Fin m, zinbielQuasiCentroid (idealZinbiel Z (hI i))) ×
      (∀ p : {p : Fin m × Fin m // p.1 ≠ p.2},
        algRing (idealZinbiel Z (hI p.1.1)) →ₗ[R]
          zinbielCenter (idealZinbiel Z (hI p.1.2))) where
  toFun φ :=
    (fun i ↦ ⟨blockHom Z hI hsup htop i i φ.1,
        blockHom_diag_mem_quasiCentroid Z hI hsup htop φ.2 i⟩,
     fun p ↦
        { toFun x := ⟨blockHom Z hI hsup htop p.1.1 p.1.2 φ.1 x,
            blockHom_cross_mem_center Z hI hsup htop φ.2 p.2 x⟩
          map_add' x y := Subtype.ext (map_add _ x y)
          map_smul' r x := Subtype.ext (map_smul _ r x) })
  invFun dc :=
    ⟨(∑ i : Fin m, diagQuasiCentroidEmbed Z hI hsup htop i (dc.1 i).1) +
      (∑ p : {p : Fin m × Fin m // p.1 ≠ p.2},
        crossQuasiCentroidEmbed Z hI hsup htop p.1.1 p.1.2
          ((zinbielCenter (idealZinbiel Z (hI p.1.2))).subtype.comp (dc.2 p))),
      Submodule.add_mem _
        (Submodule.sum_mem _ fun i _ ↦
          diagQuasiCentroidPiece_le Z hI hsup htop i
            ((mem_diagQuasiCentroidPiece_iff Z hI hsup htop i).mpr ⟨(dc.1 i).1, (dc.1 i).2, rfl⟩))
        (Submodule.sum_mem _ fun p _ ↦
          crossQuasiCentroidPiece_le Z hI hsup htop p.1.1 p.1.2
            ((mem_crossQuasiCentroidPiece_of_ne_iff Z hI hsup htop p.2).mpr
              ⟨(zinbielCenter (idealZinbiel Z (hI p.1.2))).subtype.comp (dc.2 p),
                fun x ↦ (dc.2 p x).2, rfl⟩))⟩
  map_add' φ₁ φ₂ := by
    ext i x <;> simp [blockHom]
  map_smul' r φ := by
    ext i x <;> simp [blockHom]
  left_inv φ := by
    refine Subtype.ext (eq_of_blockHom_eq Z hI hsup htop fun a b ↦ ?_)
    simp only [map_add, map_sum]
    by_cases hab : a = b
    · subst hab
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
      · rw [Finset.sum_eq_single a]
        · exact blockHom_diagQuasiCentroidEmbed_self Z hI hsup htop a _
        · intro i _ hia
          exact blockHom_diagQuasiCentroidEmbed_ne Z hI hsup htop (Or.inl hia.symm) _
        · intro ha
          exact (ha (Finset.mem_univ a)).elim
      · refine Finset.sum_eq_zero fun p _ ↦ ?_
        have hne : a ≠ p.1.1 ∨ a ≠ p.1.2 := by
          by_contra h
          push Not at h
          exact p.2 (h.1.symm.trans h.2)
        exact blockHom_crossQuasiCentroidEmbed_ne Z hI hsup htop hne _
    · refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
      · refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hne : a ≠ i ∨ b ≠ i := by
          by_contra h
          push Not at h
          exact hab (h.1.trans h.2.symm)
        exact blockHom_diagQuasiCentroidEmbed_ne Z hI hsup htop hne _
      · rw [Finset.sum_eq_single ⟨(a, b), hab⟩]
        · rw [blockHom_crossQuasiCentroidEmbed_self]
          ext x
          rfl
        · intro p _ hp
          have hne : a ≠ p.1.1 ∨ b ≠ p.1.2 := by
            by_contra h
            push Not at h
            exact hp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          exact blockHom_crossQuasiCentroidEmbed_ne Z hI hsup htop hne _
        · intro hp
          exact (hp (Finset.mem_univ _)).elim
  right_inv dc := by
    refine Prod.ext (funext fun i ↦ Subtype.ext ?_)
      (funext fun p ↦ LinearMap.ext fun x ↦ Subtype.ext ?_)
    · simp only [map_add, map_sum]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (add_zero _)
      · rw [Finset.sum_eq_single i]
        · exact blockHom_diagQuasiCentroidEmbed_self Z hI hsup htop i _
        · intro j _ hji
          exact blockHom_diagQuasiCentroidEmbed_ne Z hI hsup htop (Or.inl hji.symm) _
        · intro hi
          exact (hi (Finset.mem_univ i)).elim
      · refine Finset.sum_eq_zero fun q _ ↦ ?_
        have hne : i ≠ q.1.1 ∨ i ≠ q.1.2 := by
          by_contra h
          push Not at h
          exact q.2 (h.1.symm.trans h.2)
        exact blockHom_crossQuasiCentroidEmbed_ne Z hI hsup htop hne _
    · suffices h : blockHom Z hI hsup htop p.1.1 p.1.2 _ =
          (zinbielCenter (idealZinbiel Z (hI p.1.2))).subtype.comp (dc.2 p) from
        LinearMap.congr_fun h x
      simp only [map_add, map_sum]
      refine (congrArg₂ (· + ·) ?_ ?_).trans (zero_add _)
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        have hne : p.1.1 ≠ j ∨ p.1.2 ≠ j := by
          by_contra h
          push Not at h
          exact p.2 (h.1.trans h.2.symm)
        exact blockHom_diagQuasiCentroidEmbed_ne Z hI hsup htop hne _
      · rw [Finset.sum_eq_single p]
        · exact blockHom_crossQuasiCentroidEmbed_self Z hI hsup htop p.1.1 p.1.2 _
        · intro q _ hqp
          have hne : p.1.1 ≠ q.1.1 ∨ p.1.2 ≠ q.1.2 := by
            by_contra h
            push Not at h
            exact hqp (Subtype.ext (Prod.ext h.1.symm h.2.symm))
          exact blockHom_crossQuasiCentroidEmbed_ne Z hI hsup htop hne _
        · intro hp
          exact (hp (Finset.mem_univ p)).elim

/-- Binary submodule family `![U, V]` indexed by `Fin 2`. -/
def binPair {Z : ZinbielAlgebra R A} (U V : Submodule R (algRing Z)) :
    Fin 2 → Submodule R (algRing Z) :=
  fun i ↦ if i = 0 then U else V

/-- Two-sided ideal condition for `binPair U V`. -/
theorem binPair_ideal {Z : ZinbielAlgebra R A} {U V : Submodule R (algRing Z)}
    (hU : IsZinbielIdeal Z U) (hV : IsZinbielIdeal Z V) :
    ∀ i : Fin 2, IsZinbielIdeal Z (binPair U V i) := by
  intro i
  fin_cases i
  · simpa [binPair] using hU
  · simpa [binPair] using hV

/-- Independence for `binPair U V` when `IsCompl U V`. -/
theorem binPair_iSupIndep {Z : ZinbielAlgebra R A} {U V : Submodule R (algRing Z)}
    (hcomp : IsCompl U V) :
    iSupIndep (binPair U V) := by
  rw [iSupIndep_def]
  intro i
  fin_cases i <;> dsimp
  · have hsup : (⨆ (j : Fin 2) (_ : j ≠ 0), binPair U V j) = V := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun j hj ↦ ?_
        fin_cases j
        · exact (hj rfl).elim
        · simp [binPair]
      · exact le_iSup_of_le (1 : Fin 2) (le_iSup (fun _ : (1 : Fin 2) ≠ 0 ↦ binPair U V 1)
          (by decide))
    rw [hsup]
    exact hcomp.disjoint
  · have hsup : (⨆ (j : Fin 2) (_ : j ≠ 1), binPair U V j) = U := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun j hj ↦ ?_
        fin_cases j
        · simp [binPair]
        · exact (hj rfl).elim
      · exact le_iSup_of_le (0 : Fin 2) (le_iSup (fun _ : (0 : Fin 2) ≠ 1 ↦ binPair U V 0)
          (by decide))
    rw [hsup]
    exact hcomp.disjoint.symm

/-- Spanning top property for `binPair U V` when `IsCompl U V`. -/
theorem binPair_iSup_eq_top {Z : ZinbielAlgebra R A} {U V : Submodule R (algRing Z)}
    (hcomp : IsCompl U V) :
    ⨆ i : Fin 2, binPair U V i = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← hcomp.codisjoint.eq_top, sup_le_iff]
  exact ⟨le_iSup (binPair U V) (0 : Fin 2), le_iSup (binPair U V) (1 : Fin 2)⟩

/-- Binary direct-sum decomposition of `QΓ(Z)` (`Theorem t5`, `main.tex:446–455`, with the
repaired `C₁` definition): for `Z = U ⊕ V`, `QΓ(Z)` is the internal direct sum of `QΓ(U)`,
`QΓ(V)`, `C₁ = Hom_R(U, C(V))`, and `C₂ = Hom_R(V, C(U))` inside `End_R(Z)`. -/
theorem thm_t5_quasiCentroid_decomp (Z : ZinbielAlgebra R A)
    {U V : Submodule R (algRing Z)} (hU : IsZinbielIdeal Z U) (hV : IsZinbielIdeal Z V)
    (hcomp : IsCompl U V) :
    let hI := binPair_ideal hU hV
    let hsup := binPair_iSupIndep hcomp
    let htop := binPair_iSup_eq_top hcomp
    let pieces : Fin 4 → Submodule R (Module.End R (algRing Z)) :=
      ![diagQuasiCentroidPiece Z hI hsup htop 0,
        diagQuasiCentroidPiece Z hI hsup htop 1,
        crossQuasiCentroidPiece Z hI hsup htop 0 1,
        crossQuasiCentroidPiece Z hI hsup htop 1 0]
    zinbielQuasiCentroid Z = pieces 0 ⊔ pieces 1 ⊔ pieces 2 ⊔ pieces 3 ∧
      iSupIndep pieces := by
  intro hI hsup htop pieces
  obtain ⟨hdec, hind⟩ := cor_L457_quasiCentroid_decomp Z hI hsup htop
  refine ⟨?_, ?_⟩
  · rw [hdec]
    have hd : (⨆ i : Fin 2, diagQuasiCentroidPiece Z hI hsup htop i) = pieces 0 ⊔ pieces 1 := by
      refine le_antisymm
        (iSup_le fun i ↦ by fin_cases i <;> [exact le_sup_left; exact le_sup_right])
        (sup_le (le_iSup (diagQuasiCentroidPiece Z hI hsup htop) 0)
          (le_iSup (diagQuasiCentroidPiece Z hI hsup htop) 1))
    have hc : (⨆ i : Fin 2, ⨆ j : Fin 2, crossQuasiCentroidPiece Z hI hsup htop i j) =
        pieces 2 ⊔ pieces 3 := by
      refine le_antisymm ?_
        (sup_le
          (le_iSup_of_le (0 : Fin 2) (le_iSup (crossQuasiCentroidPiece Z hI hsup htop 0) 1))
          (le_iSup_of_le (1 : Fin 2) (le_iSup (crossQuasiCentroidPiece Z hI hsup htop 1) 0)))
      refine iSup₂_le fun i j ↦ ?_
      fin_cases i <;> fin_cases j
      · simp
      · exact le_sup_left
      · exact le_sup_right
      · simp
    rw [hd, hc, ← sup_assoc]
  · let f : Fin 4 → Fin 2 ⊕ {p : Fin 2 × Fin 2 // p.1 ≠ p.2} :=
      ![Sum.inl 0, Sum.inl 1, Sum.inr ⟨(0, 1), by decide⟩, Sum.inr ⟨(1, 0), by decide⟩]
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [f]
    have heq : pieces =
        (Sum.elim
          (fun i : Fin 2 ↦ diagQuasiCentroidPiece Z hI hsup htop i)
          (fun p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2} ↦
            crossQuasiCentroidPiece Z hI hsup htop p.1.1 p.1.2)) ∘ f := by
      ext k
      fin_cases k <;> rfl
    rw [heq]
    exact hind.comp hfinj

/-- Explicit `R`-linear equivalence for `Theorem t5` (`main.tex:446–455`):
`QΓ(Z) ≃ₗ[R] QΓ(U) × QΓ(V) × Hom_R(U, C(V)) × Hom_R(V, C(U))`. -/
noncomputable def thm_t5_quasiCentroidEquiv (Z : ZinbielAlgebra R A)
    {U V : Submodule R (algRing Z)} (hU : IsZinbielIdeal Z U) (hV : IsZinbielIdeal Z V)
    (hcomp : IsCompl U V) :
    zinbielQuasiCentroid Z ≃ₗ[R]
      zinbielQuasiCentroid (idealZinbiel Z hU) ×
      zinbielQuasiCentroid (idealZinbiel Z hV) ×
      (algRing (idealZinbiel Z hU) →ₗ[R] zinbielCenter (idealZinbiel Z hV)) ×
      (algRing (idealZinbiel Z hV) →ₗ[R] zinbielCenter (idealZinbiel Z hU)) :=
  let hI := binPair_ideal hU hV
  let hsup := binPair_iSupIndep hcomp
  let htop := binPair_iSup_eq_top hcomp
  let e := quasiCentroidDecompEquiv Z hI hsup htop
  let eProd :
      ((∀ i : Fin 2, zinbielQuasiCentroid (idealZinbiel Z (hI i))) ×
        (∀ p : {p : Fin 2 × Fin 2 // p.1 ≠ p.2},
          algRing (idealZinbiel Z (hI p.1.1)) →ₗ[R]
            zinbielCenter (idealZinbiel Z (hI p.1.2)))) ≃ₗ[R]
      zinbielQuasiCentroid (idealZinbiel Z hU) ×
      zinbielQuasiCentroid (idealZinbiel Z hV) ×
      (algRing (idealZinbiel Z hU) →ₗ[R] zinbielCenter (idealZinbiel Z hV)) ×
      (algRing (idealZinbiel Z hV) →ₗ[R] zinbielCenter (idealZinbiel Z hU)) :=
    { toFun dc := (dc.1 0, dc.1 1, dc.2 ⟨(0, 1), by decide⟩, dc.2 ⟨(1, 0), by decide⟩)
      invFun t :=
        (fun i ↦ match i with | 0 => t.1 | 1 => t.2.1,
         fun p ↦ match p with
           | ⟨(0, 1), _⟩ => t.2.2.1
           | ⟨(1, 0), _⟩ => t.2.2.2
           | ⟨(0, 0), h⟩ => (h rfl).elim
           | ⟨(1, 1), h⟩ => (h rfl).elim)
      left_inv dc := by
        ext i x
        · fin_cases i <;> rfl
        · rcases i with ⟨⟨a, b⟩, hab⟩
          fin_cases a <;> fin_cases b
          · exact (hab rfl).elim
          · rfl
          · rfl
          · exact (hab rfl).elim
      right_inv t := by rcases t with ⟨a, b, c, d⟩; rfl
      map_add' x y := rfl
      map_smul' r x := rfl }
  e.trans eProd

private noncomputable def z2OneDSumStruct (i j k : Fin 4) : ℂ :=
  if (i = 0 ∧ j = 0 ∧ k = 1) ∨ (i = 2 ∧ j = 2 ∧ k = 3) then 1 else 0

private theorem isZinbielOp_z2OneDSumStruct : IsZinbielOp (structBil z2OneDSumStruct) := by
  rw [isZinbielOp_structBil_iff]
  intro i j k p
  have hL : ∀ t : Fin 4, z2OneDSumStruct i j t * z2OneDSumStruct t k p = 0 := fun t ↦ by
    fin_cases t <;> simp [z2OneDSumStruct]
  have hR : ∀ t : Fin 4,
      z2OneDSumStruct i t p * (z2OneDSumStruct j k t + z2OneDSumStruct k j t) = 0 := fun t ↦ by
    fin_cases t <;> simp [z2OneDSumStruct]
  simp only [hL, hR, Finset.sum_const_zero]

private noncomputable def z2OneDSumC : ZinbielAlgebra ℂ (Fin 4 → ℂ) :=
  structZinbiel z2OneDSumStruct isZinbielOp_z2OneDSumStruct

private theorem z2OneDSumC_prec_apply (x y : Fin 4 → ℂ) :
    z2OneDSumC.prec x y = structBil z2OneDSumStruct x y := by
  rw [z2OneDSumC, structZinbiel_prec]

/-- Case-1 counterexample for the literal `ϕ(Z₁) = 0` typo in `C_i` (`Theorem t5`,
`main.tex:453`): imposing `∀ x ∈ U, φ x = 0` on `C₁` collapses it to `⊥`, whereas on
`z2One ℂ ⊕ z2One ℂ` there is a nonzero `φ ∈ C₁ ⊆ QΓ(Z)` mapping `e₀ ↦ e₃` (`e₁, e₂, e₃ ↦ 0`). -/
theorem thm_t5_C1_typo_example :
    (∀ (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)) {U V : Submodule ℂ (algRing Z)}
      (hU : IsZinbielIdeal Z U) (hV : IsZinbielIdeal Z V) (hcomp : IsCompl U V)
      {φ : Module.End ℂ (algRing Z)},
      φ ∈ crossQuasiCentroidPiece Z (binPair_ideal hU hV) (binPair_iSupIndep hcomp)
        (binPair_iSup_eq_top hcomp) 0 1 →
      (∀ x ∈ U, φ x = 0) → φ = 0) ∧
    (∃ (Z : ZinbielAlgebra ℂ (Fin 4 → ℂ)) (U V : Submodule ℂ (algRing Z))
      (hU : IsZinbielIdeal Z U) (hV : IsZinbielIdeal Z V)
      (hcomp : IsCompl U V) (φ : Module.End ℂ (algRing Z)),
      φ ∈ crossQuasiCentroidPiece Z (binPair_ideal hU hV) (binPair_iSupIndep hcomp)
        (binPair_iSup_eq_top hcomp) 0 1 ∧
      φ ∈ zinbielQuasiCentroid Z ∧
      φ (structBasis Z 0) = structBasis Z 3 ∧ φ ≠ 0) := by
  refine ⟨?_, ?_⟩
  · intro Z U V hU hV hcomp φ hφ hU0
    have hV0 : ∀ y ∈ V, φ y = 0 := by
      rw [mem_crossQuasiCentroidPiece_of_ne_iff _ _ _ _ (by decide)] at hφ
      rcases hφ with ⟨θ, _, rfl⟩
      intro y hy
      simp only [LinearMap.comp_apply]
      rw [idealProj_of_mem_ne Z (binPair_ideal hU hV) (binPair_iSupIndep hcomp)
        (binPair_iSup_eq_top hcomp) (by decide : (0 : Fin 2) ≠ 1) (by simpa [binPair] using hy),
        map_zero, map_zero]
    ext x
    have hx : x ∈ U ⊔ V := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
    simp [map_add, hU0 u hu, hV0 v hv]
  · refine ⟨z2OneDSumC, ?_⟩
    let e0 := structBasis z2OneDSumC 0
    let e1 := structBasis z2OneDSumC 1
    let e2 := structBasis z2OneDSumC 2
    let e3 := structBasis z2OneDSumC 3
    let U : Submodule ℂ (algRing z2OneDSumC) := Submodule.span ℂ {e0, e1}
    let V : Submodule ℂ (algRing z2OneDSumC) := Submodule.span ℂ {e2, e3}
    have hU_coords : ∀ x ∈ U, x.val 2 = 0 ∧ x.val 3 = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun u _ ↦ u.val 2 = 0 ∧ u.val 3 = 0) ?_ ⟨rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
        (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hx
      intro u hu; rcases hu with rfl | rfl <;> simp [e0, e1]
    have hV_coords : ∀ x ∈ V, x.val 0 = 0 ∧ x.val 1 = 0 := by
      intro x hx
      refine Submodule.span_induction (p := fun u _ ↦ u.val 0 = 0 ∧ u.val 1 = 0) ?_ ⟨rfl, rfl⟩
        (fun u v _ _ hu hv ↦ ⟨by simp [hu.1, hv.1], by simp [hu.2, hv.2]⟩)
        (fun r u _ hu ↦ ⟨by simp [hu.1], by simp [hu.2]⟩) hx
      intro u hu; rcases hu with rfl | rfl <;> simp [e2, e3]
    have hU_mem : ∀ z : algRing z2OneDSumC, z.val 2 = 0 → z.val 3 = 0 → z ∈ U := by
      intro z h2 h3
      have hz : z = z.val 0 • e0 + z.val 1 • e1 := by ext k; fin_cases k <;> simp [e0, e1, h2, h3]
      rw [hz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hV_mem : ∀ z : algRing z2OneDSumC, z.val 0 = 0 → z.val 1 = 0 → z ∈ V := by
      intro z h0 h1
      have hz : z = z.val 2 • e2 + z.val 3 • e3 := by ext k; fin_cases k <;> simp [e2, e3, h0, h1]
      rw [hz]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
    have hU : IsZinbielIdeal z2OneDSumC U := by
      refine ⟨fun a x hx ↦ hU_mem (a * x) ?_ ?_, fun x hx a ↦ hU_mem (x * a) ?_ ?_⟩
      all_goals
        have hxc := hU_coords x hx
        simp [z2OneDSumC_prec_apply, z2OneDSumStruct, Fin.sum_univ_four, hxc.1]
    have hV : IsZinbielIdeal z2OneDSumC V := by
      refine ⟨fun a x hx ↦ hV_mem (a * x) ?_ ?_, fun x hx a ↦ hV_mem (x * a) ?_ ?_⟩
      all_goals
        have hxc := hV_coords x hx
        simp [z2OneDSumC_prec_apply, z2OneDSumStruct, Fin.sum_univ_four, hxc.1]
    have hcomp : IsCompl U V := by
      rw [isCompl_iff]
      refine ⟨Submodule.disjoint_def.mpr fun x hxU hxV ↦ ?_, codisjoint_iff.mpr ?_⟩
      · have hUc := hU_coords x hxU
        have hVc := hV_coords x hxV
        ext k; fin_cases k <;> simp [hUc.1, hUc.2, hVc.1, hVc.2]
      · rw [eq_top_iff]
        intro x _
        have hx : x = (x.val 0 • e0 + x.val 1 • e1) + (x.val 2 • e2 + x.val 3 • e3) := by
          ext k; fin_cases k <;> simp [e0, e1, e2, e3]
        rw [hx]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (hU_mem _ (by simp [e0, e1]) (by simp [e0, e1])))
          (Submodule.mem_sup_right (hV_mem _ (by simp [e2, e3]) (by simp [e2, e3])))
    let hI := binPair_ideal hU hV
    let hsup := binPair_iSupIndep hcomp
    let htop := binPair_iSup_eq_top hcomp
    let e3V : algRing (idealZinbiel z2OneDSumC (hI 1)) :=
      LinearMap.toBilinAlg (idealZinbiel z2OneDSumC (hI 1)).prec
        ⟨e3, Submodule.subset_span (Set.mem_insert_of_mem _ rfl)⟩
    let θ : algRing (idealZinbiel z2OneDSumC (hI 0)) →ₗ[ℂ]
        algRing (idealZinbiel z2OneDSumC (hI 1)) :=
      { toFun x := x.val.1.val 0 • e3V
        map_add' x y := by simp [add_smul]
        map_smul' r x := by simp [smul_smul] }
    let φ := crossQuasiCentroidEmbed z2OneDSumC hI hsup htop 0 1 θ
    have he3_cent : e3 ∈ zinbielCenter z2OneDSumC := by
      rw [NonAssocAlgebra.mem_annihilator_iff]
      intro w
      constructor <;> ext k <;> fin_cases k <;>
        simp [e3, z2OneDSumC_prec_apply, z2OneDSumStruct, Fin.sum_univ_four]
    have he3V_incl : idealIncl z2OneDSumC (hI 1) e3V = e3 := by
      simp [e3V, idealIncl_apply, LinearMap.toBilinAlg_val]
    have he3V_cent : e3V ∈ zinbielCenter (idealZinbiel z2OneDSumC (hI 1)) := by
      rw [NonAssocAlgebra.mem_annihilator_iff]
      intro w
      have hw := (NonAssocAlgebra.mem_annihilator_iff.mp he3_cent) (idealIncl z2OneDSumC (hI 1) w)
      exact ⟨idealIncl_injective z2OneDSumC (hI 1) (by
        rw [idealIncl_mul, map_zero, he3V_incl]; exact hw.1),
        idealIncl_injective z2OneDSumC (hI 1) (by
        rw [idealIncl_mul, map_zero, he3V_incl]; exact hw.2)⟩
    have hθ_center : ∀ x, θ x ∈ zinbielCenter (idealZinbiel z2OneDSumC (hI 1)) := fun _ ↦
      Submodule.smul_mem _ _ he3V_cent
    have hφ_piece : φ ∈ crossQuasiCentroidPiece z2OneDSumC hI hsup htop 0 1 :=
      (mem_crossQuasiCentroidPiece_of_ne_iff z2OneDSumC hI hsup htop (by decide)).mpr
        ⟨θ, hθ_center, rfl⟩
    have hφ_qgamma : φ ∈ zinbielQuasiCentroid z2OneDSumC :=
      crossQuasiCentroidPiece_le z2OneDSumC hI hsup htop 0 1 hφ_piece
    have he0_mem : e0 ∈ binPair U V 0 := Submodule.subset_span (Set.mem_insert _ _)
    have hφe0 : φ e0 = e3 := by
      have he0_incl : e0 = idealIncl z2OneDSumC (hI 0)
          (LinearMap.toBilinAlg (idealZinbiel z2OneDSumC (hI 0)).prec ⟨e0, he0_mem⟩) := by
        simp [idealIncl_apply, LinearMap.toBilinAlg_val]
      dsimp only [φ]
      rw [crossQuasiCentroidEmbed_apply, he0_incl, idealProj_idealIncl_self]
      simp [θ, e0, e3V, idealIncl_apply, LinearMap.toBilinAlg_val]
    have hφ_ne : φ ≠ 0 := by
      intro h0
      have he3_zero : e3 = 0 := by
        rw [← hφe0, h0]
        simp
      have h3 := congrArg (fun x : algRing z2OneDSumC ↦ x.val 3) he3_zero
      simp [e3] at h3
    exact ⟨U, V, hU, hV, hcomp, φ, hφ_piece, hφ_qgamma, hφe0, hφ_ne⟩

end QuasiCentroidDecomposition

section IndecomposabilityAndSmallness

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- In any nilpotent Zinbiel algebra, every nonzero two-sided ideal intersects the annihilator
center `C(Z)` nontrivially. -/
theorem ideal_inter_center_ne_bot_of_isZinbielNilpotent (Z : ZinbielAlgebra R A)
    (hnil : IsZinbielNilpotent Z) {I : Submodule R (algRing Z)}
    (hI : IsZinbielIdeal Z I) (hIne : I ≠ ⊥) :
    I ⊓ zinbielCenter Z ≠ ⊥ := by
  classical
  rcases (isZinbielNilpotent_iff Z).mp hnil with ⟨s, hs, hs0⟩
  have hP : ∃ k : ℕ, 1 ≤ k ∧ I ⊓ NonAssocAlgebra.lowerPower R (algRing Z) k = ⊥ :=
    ⟨s, hs, by rw [← zinbielPower_eq_lowerPower Z hs, hs0, inf_bot_eq]⟩
  let m := Nat.find hP
  have hm : 1 ≤ m ∧ I ⊓ NonAssocAlgebra.lowerPower R (algRing Z) m = ⊥ := Nat.find_spec hP
  have hm_gt : 1 < m := by
    by_contra hm1
    have hmeq : m = 1 := by omega
    have h1 := hm.2
    rw [hmeq, NonAssocAlgebra.lowerPower_one, inf_top_eq] at h1
    exact hIne h1
  let k := m - 1
  have hk1 : 1 ≤ k := by omega
  have hkm : k < m := by omega
  have hk_ne : I ⊓ NonAssocAlgebra.lowerPower R (algRing Z) k ≠ ⊥ := by
    intro hk0
    exact Nat.find_min hP hkm ⟨hk1, hk0⟩
  have hk_succ : I ⊓ NonAssocAlgebra.lowerPower R (algRing Z) (k + 1) = ⊥ := by
    simpa [k, show k + 1 = m by omega] using hm.2
  rw [Ne, Submodule.eq_bot_iff] at hk_ne
  push Not at hk_ne
  rcases hk_ne with ⟨x, hx, hx0⟩
  rcases Submodule.mem_inf.mp hx with ⟨hxI, hxlp⟩
  have hxC : x ∈ zinbielCenter Z := by
    rw [NonAssocAlgebra.mem_annihilator_iff]
    intro y
    have hy1 : y ∈ NonAssocAlgebra.lowerPower R (algRing Z) 1 := by
      rw [NonAssocAlgebra.lowerPower_one]
      exact Submodule.mem_top
    have hxy : x * y = 0 := by
      rw [← Submodule.mem_bot R, ← hk_succ, Submodule.mem_inf]
      exact ⟨hI.2 x hxI y, NonAssocAlgebra.mul_mem_lowerPower hk1 (by omega) hxlp hy1⟩
    have hyx : y * x = 0 := by
      rw [← Submodule.mem_bot R, ← hk_succ, Submodule.mem_inf]
      have h1k : 1 + k = k + 1 := by omega
      exact ⟨hI.1 y x hxI, h1k ▸ NonAssocAlgebra.mul_mem_lowerPower (by omega) hk1 hy1 hxlp⟩
    exact ⟨hxy, hyx⟩
  intro hbot
  have hx_mem : x ∈ I ⊓ zinbielCenter Z := ⟨hxI, hxC⟩
  rw [hbot, Submodule.mem_bot] at hx_mem
  exact hx0 hx_mem

/-- Over a field `K`, any nilpotent Zinbiel algebra whose center `C(Z)` is contained in a
1-dimensional span `K · w` is indecomposable. -/
theorem isIndecomposable_of_nilpotent_center_le_span {K : Type*} [Field K]
    [Module K A] (Z : ZinbielAlgebra K A) (hnil : IsZinbielNilpotent Z)
    (hspan : ∃ w : algRing Z, zinbielCenter Z ≤ Submodule.span K {w}) :
    IsIndecomposable Z := by
  rcases hspan with ⟨w, hw⟩
  rw [isIndecomposable_iff]
  rintro ⟨U, V, hU, hV, hUne, hVne, hcomp⟩
  have hUC := ideal_inter_center_ne_bot_of_isZinbielNilpotent Z hnil hU hUne
  have hVC := ideal_inter_center_ne_bot_of_isZinbielNilpotent Z hnil hV hVne
  rw [Ne, Submodule.eq_bot_iff] at hUC hVC
  push Not at hUC hVC
  rcases hUC with ⟨u, ⟨huU, huC⟩, hu0⟩
  rcases hVC with ⟨v, ⟨hvV, hvC⟩, hv0⟩
  rcases Submodule.mem_span_singleton.mp (hw huC) with ⟨a, rfl⟩
  rcases Submodule.mem_span_singleton.mp (hw hvC) with ⟨b, rfl⟩
  have ha0 : a ≠ 0 := fun ha ↦ hu0 (by simp [ha])
  have hb0 : b ≠ 0 := fun hb ↦ hv0 (by simp [hb])
  have hwU : w ∈ U := by
    simpa [ha0] using U.smul_mem a⁻¹ huU
  have hwV : w ∈ V := by
    simpa [hb0] using V.smul_mem b⁻¹ hvV
  have hw0 : w = 0 := (Submodule.disjoint_def.mp hcomp.disjoint) w hwU hwV
  exact hu0 (by simp [hw0])

/-- Indecomposability criterion on `Fin 4 → K`: if `span{e₂, e₃} ⊆ C(Z) ∩ (Z · Z)` and any pair
`(u, v)` with `u * v = 0 ∧ v * u = 0` satisfies `u₀ v₁ - u₁ v₀ = 0`, then `Z` is
indecomposable. -/
theorem isIndecomposable_of_fin4_center_and_det {K : Type*} [Field K]
    (Z : ZinbielAlgebra K (Fin 4 → K))
    (he2 : structBasis Z 2 ∈ zinbielCenter Z)
    (he3 : structBasis Z 3 ∈ zinbielCenter Z)
    (he2mul : structBasis Z 2 ∈ NonAssocAlgebra.mulSubmodule K ⊤ ⊤)
    (he3mul : structBasis Z 3 ∈ NonAssocAlgebra.mulSubmodule K ⊤ ⊤)
    (hdet : ∀ u v : algRing Z, u * v = 0 → v * u = 0 → u.val 0 * v.val 1 - u.val 1 * v.val 0 = 0) :
    IsIndecomposable Z := by
  rw [isIndecomposable_iff]
  rintro ⟨U, V, hU, hV, hUne, hVne, hcomp⟩
  have hkill : ∀ u ∈ U, ∀ v ∈ V, u * v = 0 ∧ v * u = 0 := fun u hu v hv ↦
    ⟨(Submodule.disjoint_def.mp hcomp.disjoint) _ (hU.2 u hu v) (hV.1 u v hv),
     (Submodule.disjoint_def.mp hcomp.disjoint) _ (hU.1 v u hu) (hV.2 v hv u)⟩
  have hdet_UV : ∀ u ∈ U, ∀ v ∈ V, u.val 0 * v.val 1 - u.val 1 * v.val 0 = 0 := fun u hu v hv ↦
    hdet u v (hkill u hu v hv).1 (hkill u hu v hv).2
  have hUV_zero : (∀ u ∈ U, u.val 0 = 0 ∧ u.val 1 = 0) ∨
      (∀ v ∈ V, v.val 0 = 0 ∧ v.val 1 = 0) := by
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨⟨u, hu, hu_nz⟩, ⟨v, hv, hv_nz⟩⟩
    have hu01 : u.val 0 ≠ 0 ∨ u.val 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hu_nz h.1 h.2
    have hv01 : v.val 0 ≠ 0 ∨ v.val 1 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_nz h.1 h.2
    have h0top : structBasis Z 0 ∈ U ⊔ V := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
    have h1top : structBasis Z 1 ∈ U ⊔ V := hcomp.codisjoint.eq_top ▸ Submodule.mem_top
    rcases Submodule.mem_sup.mp h0top with ⟨u₀, hu₀, v₀, hv₀, he₀⟩
    rcases Submodule.mem_sup.mp h1top with ⟨u₁, hu₁, v₁, hv₁, he₁⟩
    have huv := hdet_UV u hu v hv
    have hu0v := hdet_UV u₀ hu₀ v hv
    have hu1v := hdet_UV u₁ hu₁ v hv
    have huv0 := hdet_UV u hu v₀ hv₀
    have huv1 := hdet_UV u hu v₁ hv₁
    have hdot_v : ∀ w : algRing Z, u.val 0 * w.val 1 - u.val 1 * w.val 0 = 0 →
        (-v.val 1) * w.val 0 + v.val 0 * w.val 1 = 0 := fun w hw ↦ by
      rcases hu01 with ha | hb
      · have hmul : u.val 0 * ((-v.val 1) * w.val 0 + v.val 0 * w.val 1) = 0 := by
          linear_combination -w.val 0 * huv + v.val 0 * hw
        exact (mul_eq_zero.mp hmul).resolve_left ha
      · have hmul : u.val 1 * ((-v.val 1) * w.val 0 + v.val 0 * w.val 1) = 0 := by
          linear_combination -w.val 1 * huv + v.val 1 * hw
        exact (mul_eq_zero.mp hmul).resolve_left hb
    have hdot0 : (-v.val 1) * (structBasis Z 0).val 0 + v.val 0 * (structBasis Z 0).val 1 = 0 := by
      have h0 : (-v.val 1) * u₀.val 0 + v.val 0 * u₀.val 1 = 0 := by linear_combination -hu0v
      have h1 : (-v.val 1) * v₀.val 0 + v.val 0 * v₀.val 1 = 0 := hdot_v v₀ huv0
      rw [← he₀, LinearMap.BilinAlg.add_val, Pi.add_apply, Pi.add_apply]
      linear_combination h0 + h1
    have hdot1 : (-v.val 1) * (structBasis Z 1).val 0 + v.val 0 * (structBasis Z 1).val 1 = 0 := by
      have h0 : (-v.val 1) * u₁.val 0 + v.val 0 * u₁.val 1 = 0 := by linear_combination -hu1v
      have h1 : (-v.val 1) * v₁.val 0 + v.val 0 * v₁.val 1 = 0 := hdot_v v₁ huv1
      rw [← he₁, LinearMap.BilinAlg.add_val, Pi.add_apply, Pi.add_apply]
      linear_combination h0 + h1
    simp only [structBasis_val, Pi.single_apply] at hdot0 hdot1
    rcases hv01 with hv0_ne | hv1_ne
    · exact hv0_ne (by simpa using hdot1)
    · exact hv1_ne (neg_eq_zero.mp (by simpa using hdot0))
  have hcontra : ∀ (X Y : Submodule K (algRing Z)), IsZinbielIdeal Z Y → Disjoint X Y →
      X ⊔ Y = ⊤ → X ≠ ⊥ → (∀ x ∈ X, x.val 0 = 0 ∧ x.val 1 = 0) → False := by
    intro X Y hY hXY hXYtop hXne hX01
    have hX_cent : ∀ x ∈ X, x ∈ zinbielCenter Z := by
      intro x hx
      have hx01 := hX01 x hx
      have hxeq : x = x.val 2 • structBasis Z 2 + x.val 3 • structBasis Z 3 := by
        ext k; fin_cases k <;> simp [hx01.1, hx01.2]
      rw [hxeq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ he2) (Submodule.smul_mem _ _ he3)
    have hmul_le_Y : NonAssocAlgebra.mulSubmodule K (⊤ : Submodule K (algRing Z)) ⊤ ≤ Y := by
      rw [NonAssocAlgebra.mulSubmodule_le_iff]
      intro a _ b _
      have ha : a ∈ X ⊔ Y := hXYtop ▸ Submodule.mem_top
      have hb : b ∈ X ⊔ Y := hXYtop ▸ Submodule.mem_top
      rcases Submodule.mem_sup.mp ha with ⟨xa, hxa, ya, hya, rfl⟩
      rcases Submodule.mem_sup.mp hb with ⟨xb, hxb, yb, hyb, rfl⟩
      have h1 : xa * (xb + yb) = 0 :=
        ((NonAssocAlgebra.mem_annihilator_iff.mp (hX_cent xa hxa)) _).1
      have h2 : ya * xb = 0 := ((NonAssocAlgebra.mem_annihilator_iff.mp (hX_cent xb hxb)) ya).2
      rw [add_mul, h1, zero_add, mul_add, h2, zero_add]
      exact hY.1 ya yb hyb
    have he2Y : structBasis Z 2 ∈ Y := hmul_le_Y he2mul
    have he3Y : structBasis Z 3 ∈ Y := hmul_le_Y he3mul
    have hXY_le : X ≤ Y := by
      intro x hx
      have hx01 := hX01 x hx
      have hxeq : x = x.val 2 • structBasis Z 2 + x.val 3 • structBasis Z 3 := by
        ext k; fin_cases k <;> simp [hx01.1, hx01.2]
      rw [hxeq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ he2Y) (Submodule.smul_mem _ _ he3Y)
    exact hXne (le_antisymm (le_inf le_rfl hXY_le |>.trans hXY.le_bot) bot_le)
  rcases hUV_zero with hU01 | hV01
  · exact hcontra U V hV hcomp.disjoint hcomp.codisjoint.eq_top hUne hU01
  · exact hcontra V U hU hcomp.disjoint.symm
      ((sup_comm (a := V) (b := U)).trans hcomp.codisjoint.eq_top) hVne hV01

/-- Extracts the underlying `R`-linear equivalence of a `ZinbielEquiv`. -/
def zinbielEquivToLinearEquiv {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : algRing Z₁ ≃ₗ[R] algRing Z₂ where
  toFun := e
  invFun := e.symm
  left_inv := e.left_inv
  right_inv := e.right_inv
  map_add' := map_add e
  map_smul' := map_smul e

@[simp]
theorem zinbielEquivToLinearEquiv_apply {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (x : algRing Z₁) :
    zinbielEquivToLinearEquiv e x = e x := (rfl)

@[simp]
theorem zinbielEquivToLinearEquiv_symm_apply {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) (y : algRing Z₂) :
    (zinbielEquivToLinearEquiv e).symm y = e.symm y := (rfl)

private theorem map_isZinbielIdeal {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) {U : Submodule R (algRing Z₁)} (hU : IsZinbielIdeal Z₁ U) :
    IsZinbielIdeal Z₂ (U.map (zinbielEquivToLinearEquiv e).toLinearMap) := by
  refine ⟨fun a x hx ↦ ?_, fun x hx a ↦ ?_⟩
  · rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    refine Submodule.mem_map.mpr ⟨e.symm a * u, hU.1 _ _ hu, ?_⟩
    simp [map_mul]
  · rcases Submodule.mem_map.mp hx with ⟨u, hu, rfl⟩
    refine Submodule.mem_map.mpr ⟨u * e.symm a, hU.2 _ hu _, ?_⟩
    simp [map_mul]

private theorem isIndecomposable_congr_dir {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (f : ZinbielEquiv Z₁ Z₂) (h2 : IsIndecomposable Z₂) : IsIndecomposable Z₁ := by
  rw [isIndecomposable_iff] at h2 ⊢
  rintro ⟨U, V, hU, hV, hUne, hVne, hcomp⟩
  let fL := zinbielEquivToLinearEquiv f
  have hmap_ne : ∀ W : Submodule R (algRing Z₁), W ≠ ⊥ → W.map fL.toLinearMap ≠ ⊥ := by
    intro W hW hbot
    apply hW
    rw [eq_bot_iff]
    intro w hw
    have hmem : fL w ∈ (⊥ : Submodule R (algRing Z₂)) := hbot ▸ Submodule.mem_map_of_mem hw
    rw [Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    exact fL.injective (hmem.trans (map_zero fL).symm)
  refine h2 ⟨U.map fL.toLinearMap, V.map fL.toLinearMap, map_isZinbielIdeal f hU,
    map_isZinbielIdeal f hV, hmap_ne U hUne, hmap_ne V hVne,
    hcomp.map (Submodule.orderIsoMapComap fL)⟩

/-- `IsIndecomposable` is preserved under `ZinbielEquiv`. -/
theorem isIndecomposable_congr {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : IsIndecomposable Z₁ ↔ IsIndecomposable Z₂ :=
  ⟨isIndecomposable_congr_dir e.symm, isIndecomposable_congr_dir e⟩

private theorem isSmallQuasiCentroidIndec_congr_dir
    {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (f : ZinbielEquiv Z₁ Z₂) (h1 : IsSmallQuasiCentroidIndec Z₁) :
    IsSmallQuasiCentroidIndec Z₂ := by
  rw [isSmallQuasiCentroidIndec_iff] at h1 ⊢
  intro φ hφ
  let fL := zinbielEquivToLinearEquiv f
  let ψ := fL.symm.conj φ
  have hψ : ψ ∈ zinbielQuasiCentroid Z₁ := by
    rw [PaperLib.NonAssocRing.mem_quasiCentroidSubmodule_iff,
      PaperLib.NonAssocRing.isQuasiCentroidMap_iff] at hφ ⊢
    intro x y
    apply f.injective
    simpa [ψ, fL, LinearEquiv.conj_apply_apply] using hφ (f x) (f y)
  rcases Submodule.mem_sup.mp (h1 hψ) with ⟨ψ₀, hψ₀, θ, hθ, hsum⟩
  rcases Submodule.mem_span_singleton.mp hθ with ⟨c, rfl⟩
  refine Submodule.mem_sup.mpr ⟨fL.conj ψ₀, ?_, c • LinearMap.id,
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
  · rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff] at hψ₀ ⊢
    intro p q
    have hcd := hψ₀ (f.symm p) (f.symm q)
    exact ⟨by simpa [fL, LinearEquiv.conj_apply_apply] using congrArg f hcd.1,
      by simpa [fL, LinearEquiv.conj_apply_apply] using congrArg f hcd.2⟩
  · refine LinearMap.ext fun p ↦ ?_
    have hp := congrArg f (LinearMap.congr_fun hsum (f.symm p))
    simpa [ψ, fL, LinearEquiv.conj_apply_apply] using hp

/-- `IsSmallQuasiCentroidIndec` is preserved under `ZinbielEquiv`. -/
theorem isSmallQuasiCentroidIndec_congr {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : IsSmallQuasiCentroidIndec Z₁ ↔ IsSmallQuasiCentroidIndec Z₂ :=
  ⟨isSmallQuasiCentroidIndec_congr_dir e, isSmallQuasiCentroidIndec_congr_dir e.symm⟩

private noncomputable def idealEquivOfZinbielEquiv {Z₁ : ZinbielAlgebra R A}
    {Z₂ : ZinbielAlgebra R B} (e : ZinbielEquiv Z₁ Z₂) {U : Submodule R (algRing Z₁)}
    (hU : IsZinbielIdeal Z₁ U)
    (hU' : IsZinbielIdeal Z₂ (U.map (zinbielEquivToLinearEquiv e).toLinearMap)) :
    ZinbielEquiv (idealZinbiel Z₁ hU) (idealZinbiel Z₂ hU') where
  toFun x := LinearMap.toBilinAlg (idealZinbiel Z₂ hU').prec
    ⟨e x.val.1, Submodule.mem_map.mpr ⟨x.val.1, x.val.2, rfl⟩⟩
  invFun y := LinearMap.toBilinAlg (idealZinbiel Z₁ hU).prec
    ⟨e.symm y.val.1, by
      rcases Submodule.mem_map.mp y.val.2 with ⟨u, hu, hu_eq⟩
      have : e.symm y.val.1 = u := by
        simpa using congrArg e.symm hu_eq.symm
      exact this ▸ hu⟩
  left_inv x := by ext; simp [LinearMap.toBilinAlg_val]
  right_inv y := by ext; simp [LinearMap.toBilinAlg_val]
  map_add' x y := by ext; simp [LinearMap.toBilinAlg_val]
  map_smul' r x := by ext; simp [LinearMap.toBilinAlg_val]
  map_mul' x y := by
    ext
    simp [LinearMap.toBilinAlg_val]

private theorem isSmallQuasiCentroid_congr_dir {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (f : ZinbielEquiv Z₁ Z₂) (h1 : IsSmallQuasiCentroid Z₁) : IsSmallQuasiCentroid Z₂ := by
  rw [isSmallQuasiCentroid_iff] at h1 ⊢
  intro m U hI hne hind hsup htop i
  let fL := zinbielEquivToLinearEquiv f
  let U' : Fin m → Submodule R (algRing Z₁) := fun j ↦ (U j).map fL.symm.toLinearMap
  have hI' : ∀ j, IsZinbielIdeal Z₁ (U' j) := fun j ↦ map_isZinbielIdeal f.symm (hI j)
  have hne' : ∀ j, U' j ≠ ⊥ := by
    intro j hbot
    apply hne j
    rw [eq_bot_iff]
    intro u hu
    have hmem : fL.symm u ∈ (⊥ : Submodule R (algRing Z₁)) :=
      hbot ▸ Submodule.mem_map_of_mem hu
    rw [Submodule.mem_bot] at hmem
    rw [Submodule.mem_bot]
    exact fL.symm.injective (hmem.trans (map_zero fL.symm).symm)
  have hmap : ∀ j, (U' j).map fL.toLinearMap = U j := fun j ↦ by
    ext x
    simp [U', fL]
  have heq_iso : ∀ j, Nonempty (ZinbielEquiv (idealZinbiel Z₁ (hI' j)) (idealZinbiel Z₂ (hI j))) :=
    fun j ↦ by
      let hj := map_isZinbielIdeal f (hI' j)
      let e1 := idealEquivOfZinbielEquiv f (hI' j) hj
      let e2 : ZinbielEquiv (idealZinbiel Z₂ hj) (idealZinbiel Z₂ (hI j)) :=
        { toFun x := LinearMap.toBilinAlg (idealZinbiel Z₂ (hI j)).prec
            ⟨x.val.1, (hmap j) ▸ x.val.2⟩
          invFun y := LinearMap.toBilinAlg (idealZinbiel Z₂ hj).prec
            ⟨y.val.1, (hmap j).symm ▸ y.val.2⟩
          left_inv _ := by ext; simp [LinearMap.toBilinAlg_val]
          right_inv _ := by ext; simp [LinearMap.toBilinAlg_val]
          map_add' _ _ := by ext; simp [LinearMap.toBilinAlg_val]
          map_smul' _ _ := by ext; simp [LinearMap.toBilinAlg_val]
          map_mul' _ _ := by ext; simp [LinearMap.toBilinAlg_val] }
      exact ⟨e1.trans e2⟩
  have hind' : ∀ j, IsIndecomposable (idealZinbiel Z₁ (hI' j)) := fun j ↦ by
    obtain ⟨ej⟩ := heq_iso j
    exact (isIndecomposable_congr ej).mpr (hind j)
  have hsup' : iSupIndep U' := iSupIndep.map_orderIso (Submodule.orderIsoMapComap fL.symm) hsup
  have htop' : ⨆ j, U' j = ⊤ := by
    have h := congrArg (Submodule.map fL.symm.toLinearMap) htop
    simpa [U', Submodule.map_iSup] using h
  obtain ⟨ei⟩ := heq_iso i
  exact (isSmallQuasiCentroidIndec_congr ei).mp (h1 m U' hI' hne' hind' hsup' htop' i)

/-- `IsSmallQuasiCentroid` is preserved under `ZinbielEquiv`. -/
theorem isSmallQuasiCentroid_congr {Z₁ : ZinbielAlgebra R A} {Z₂ : ZinbielAlgebra R B}
    (e : ZinbielEquiv Z₁ Z₂) : IsSmallQuasiCentroid Z₁ ↔ IsSmallQuasiCentroid Z₂ :=
  ⟨isSmallQuasiCentroid_congr_dir e, isSmallQuasiCentroid_congr_dir e.symm⟩

/-- Over a field `K`, any Zinbiel algebra generated by a single element (in particular any algebra
of dimension `≤ 1`) has small quasi-centroid. -/
theorem isSmallQuasiCentroidIndec_of_span_singleton {K : Type*} [Field K]
    [Module K A] (Z : ZinbielAlgebra K A) (hspan : ∃ w : algRing Z, Submodule.span K {w} = ⊤) :
    IsSmallQuasiCentroidIndec Z := by
  rcases hspan with ⟨w, hw⟩
  rw [isSmallQuasiCentroidIndec_iff]
  intro φ _
  have hfw : φ w ∈ Submodule.span K {w} := hw.symm ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hfw with ⟨c, hcw⟩
  refine Submodule.mem_sup.mpr ⟨0, Submodule.zero_mem _, c • LinearMap.id,
    Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton _)), ?_⟩
  ext x
  have hx : x ∈ Submodule.span K {w} := hw.symm ▸ Submodule.mem_top
  rcases Submodule.mem_span_singleton.mp hx with ⟨a, rfl⟩
  simp [map_smul, ← hcw, smul_comm a c w]

/-- Over a field `K`, any finite-dimensional Zinbiel algebra of dimension `≤ 1` has small
quasi-centroid (`IsSmallQuasiCentroidIndec`). -/
theorem isSmallQuasiCentroidIndec_of_finrank_le_one {K : Type*} [Field K]
    [Module K A] [Module.Finite K A] (Z : ZinbielAlgebra K A)
    (hdim : Module.finrank K (algRing Z) ≤ 1) :
    IsSmallQuasiCentroidIndec Z := by
  have : Module.Finite K (algRing Z) := Module.Finite.equiv (LinearMap.toBilinAlg Z.prec)
  obtain ⟨w, hw⟩ := finrank_le_one_iff.mp hdim
  refine isSmallQuasiCentroidIndec_of_span_singleton Z ⟨w, eq_top_iff.mpr fun x _ ↦ ?_⟩
  rcases hw x with ⟨c, rfl⟩
  exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton w))

/-- Over a field `K`, any two-sided ideal of dimension `≤ 1` in a finite-dimensional Zinbiel
algebra has small quasi-centroid (`IsSmallQuasiCentroidIndec`). -/
theorem isSmallQuasiCentroidIndec_ideal_of_finrank_le_one {K : Type*} [Field K]
    [Module K A] [Module.Finite K A] (Z : ZinbielAlgebra K A) {U : Submodule K (algRing Z)}
    (hU : IsZinbielIdeal Z U) (hdim : Module.finrank K U ≤ 1) :
    IsSmallQuasiCentroidIndec (idealZinbiel Z hU) := by
  have hfinZ : Module.Finite K (algRing Z) := Module.Finite.equiv (LinearMap.toBilinAlg Z.prec)
  have : Module.Finite K U :=
    @FiniteDimensional.finiteDimensional_submodule K (algRing Z) _ _ _ hfinZ U
  have hdim' : Module.finrank K (algRing (idealZinbiel Z hU)) ≤ 1 := by
    rw [LinearEquiv.finrank_eq (LinearMap.ofBilinAlg (idealZinbiel Z hU).prec)]
    exact hdim
  exact isSmallQuasiCentroidIndec_of_finrank_le_one (idealZinbiel Z hU) hdim'

/-- Every zero-multiplication Zinbiel algebra satisfies `C_d(Z) = ⊤` and has small quasi-centroid
(`IsSmallQuasiCentroid Z`). -/
theorem isSmallQuasiCentroid_of_zero_mul (Z : ZinbielAlgebra R A)
    (hz : ∀ x y : algRing Z, x * y = 0) :
    zinbielCentralDeriv Z = ⊤ ∧ IsSmallQuasiCentroid Z := by
  refine ⟨eq_top_iff.mpr fun φ _ ↦ ?_, ?_⟩
  · rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
    intro p q
    exact ⟨hz _ _, hz _ _⟩
  · rw [isSmallQuasiCentroid_iff]
    intro m U hI _ _ _ _ i
    rw [isSmallQuasiCentroidIndec_iff]
    intro φ _
    refine Submodule.mem_sup.mpr ⟨φ, ?_, 0, Submodule.zero_mem _, by simp⟩
    rw [mem_zinbielCentralDeriv_iff, isCentralDeriv_iff]
    intro p q
    constructor <;> exact idealIncl_injective Z (hI i) (by
      rw [idealIncl_mul, map_zero]
      exact hz _ _)

end IndecomposabilityAndSmallness

end Papers.arxiv_2411_09532

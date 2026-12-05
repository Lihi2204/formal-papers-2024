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

public import Papers.arxiv_2407_05581.MainResult
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.HighestWeight.LowestWeight
import TauCeti.Algebra.Lie.Killing.Perfect
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.Weights.Sl2System

/-!
# Faithful Reduction Criteria for Symmetric Biderivations (`arXiv:2407.05581` §4.1)

Formalizes the remainder of Section 4.1 of Shiyuan Liu, Dong Liu, and Zhao Yueqiang,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`), namely Proposition 4.3,
Theorem 4.4, and Theorem 4.5.
(Lemma 4.1, Proposition 4.2, and `IsFaithfulModule` live in
`Papers.arxiv_2407_05581.Defs`.)

## Main declarations

- `bilinear_eq_zero_of_isLieModuleHom_of_isFaithful`: Proposition 4.3: any `ℂ`-bilinear map `δ :
  W →ₗ[ℂ] V →ₗ[ℂ] U` between modules over a
  finite-dimensional complex semisimple Lie algebra `g` such that both partial maps are
  `g`-module homomorphisms vanishes whenever `W` and `V` are finite-dimensional and `V` is
  faithful (`Z_V(g) = {0}`).
- `Papers.arxiv_2407_05581.symmetric_biderivation_eq_zero_of_isFaithfulSubalgebra`:
  Theorem 4.4: if a finite-dimensional complex Lie algebra `g` contains a
  semisimple subalgebra `g₀` acting faithfully on `g` (`Z_g(g₀) = {0}`), then every symmetric
  biderivation from `g` into a finite-dimensional `g`-module `V` is trivial.
- `Papers.arxiv_2407_05581.symmetric_biderivation_eq_zero_of_isPerfect_of_centralizer_eq_center`:
  Theorem 4.5: if `g` is a finite-dimensional complex perfect Lie algebra
  containing a semisimple subalgebra `g₀` whose centralizer `Z_g(g₀)` equals the center
  `LieAlgebra.center ℂ g`, then every symmetric biderivation from `g` into a finite-dimensional
  `g`-module `V` is trivial.

## Source correspondence

- Section 4.1 (`main.tex`, lines 467–558):
  - Proposition 4.3: `bilinear_eq_zero_of_isLieModuleHom_of_isFaithful`
  - Theorem 4.4: `symmetric_biderivation_eq_zero_of_isFaithfulSubalgebra`
  - Theorem 4.5:
    `symmetric_biderivation_eq_zero_of_isPerfect_of_centralizer_eq_center`

## Formalization notes

Minor typographical slips corrected in formalization:
- In Proposition 4.3 (, line 471), condition (2) prints `δ(·, v) : V → U` instead
  of `W → U`.
- In Theorem 4.5 (, line 528), the condition in the definition of `Z_g(g₀)` prints
  `for all y ∈ g` instead of `for all y ∈ g₀`.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti

/-! ### Proposition 4.3: Bilinear `g`-homomorphisms from faithful modules -/

section Prop43

/-- **Proposition 4.3**: let `g` be a finite-dimensional complex semisimple Lie
algebra and `W, V, U` be `g`-modules with `V` finite-dimensional and faithful (`Z_V(g) = {0}`).
If `δ : W →ₗ[ℂ] V →ₗ[ℂ] U` is a `g`-module homomorphism in each argument separately, then
`δ = 0`. -/
theorem bilinear_eq_zero_of_isLieModuleHom_of_isFaithful
    {g W V U : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] [AddCommGroup W] [Module ℂ W] [LieRingModule g W]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V]
    [FiniteDimensional ℂ V] [AddCommGroup U] [Module ℂ U] [LieRingModule g U]
    [LieModule ℂ g U] (hfaith : IsFaithfulModule ℂ g V) {δ : W →ₗ[ℂ] V →ₗ[ℂ] U}
    (hhomR : ∀ w : W, ∀ (x : g) (v : V), δ w ⁅x, v⁆ = ⁅x, δ w v⁆)
    (hhomL : ∀ v : V, ∀ (x : g) (w : W), δ ⁅x, w⁆ v = ⁅x, δ w v⁆) :
    δ = 0 := by
  have _instKilling : LieAlgebra.IsKilling ℂ g := isKilling_of_isSemisimple
  have hperf : LieAlgebra.derivedSeries ℂ g 1 = ⊤ :=
    TauCeti.derivedSeries_one_eq_top_of_isKilling (K := ℂ) (L := g)
  have hbr_zero (x y : g) (w : W) (v : V) : ⁅⁅x, y⁆, δ w v⁆ = 0 := by
    have hleib : ⁅⁅x, y⁆, δ w v⁆ = ⁅x, ⁅y, δ w v⁆⁆ - ⁅y, ⁅x, δ w v⁆⁆ :=
      eq_sub_of_add_eq (leibniz_lie x y (δ w v)).symm
    rw [hleib, ← hhomR w y v, ← hhomL ⁅y, v⁆ x w, ← hhomL v x w, ← hhomR ⁅x, w⁆ y v, sub_self]
  have hact_zero (z : g) (w : W) (v : V) : ⁅z, δ w v⁆ = 0 := by
    have hz : z ∈ (LieAlgebra.derivedSeries ℂ g 1 : Submodule ℂ g) := by rw [hperf]; trivial
    rw [LieAlgebra.coe_derivedSeries_one_eq] at hz
    induction hz using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨x, y, rfl⟩ := h
      exact hbr_zero x y w v
    | zero => exact zero_lie _
    | add a b _ _ ha hb => rw [add_lie, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_lie, ha, smul_zero]
  have h_lie_top : ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieSubmodule ℂ g V)⁆ = ⊤ := by
    obtain ⟨N', hN'⟩ := weyl_exists_isCompl (K := ℂ) (L := g) (V := V)
      ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieSubmodule ℂ g V)⁆
    have hN'_bot : N' = ⊥ := by
      rw [eq_bot_iff]
      intro u hu
      rw [LieSubmodule.mem_bot]
      refine (isFaithfulModule_iff.mp hfaith) u fun x ↦ ?_
      have hx1 : ⁅x, u⁆ ∈ ⁅(⊤ : LieIdeal ℂ g), (⊤ : LieSubmodule ℂ g V)⁆ :=
        LieSubmodule.lie_mem_lie trivial trivial
      have hx2 : ⁅x, u⁆ ∈ N' := N'.lie_mem hu
      exact (LieSubmodule.mem_bot _).mp (hN'.disjoint.le_bot ⟨hx1, hx2⟩)
    rw [hN'_bot] at hN'
    exact eq_top_of_isCompl_bot hN'
  ext w v
  have hv : v ∈ (⁅(⊤ : LieIdeal ℂ g), (⊤ : LieSubmodule ℂ g V)⁆ : LieSubmodule ℂ g V) := by
    rw [h_lie_top]; trivial
  have hv' : v ∈ (⁅(⊤ : LieIdeal ℂ g), (⊤ : LieSubmodule ℂ g V)⁆ :
      LieSubmodule ℂ g V).toSubmodule := hv
  rw [LieSubmodule.lieIdeal_oper_eq_linear_span'] at hv'
  clear hv
  change δ w v = 0
  induction hv' using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x, -, v₀, -, rfl⟩ := h
    rw [hhomR w x v₀, hact_zero x w v₀]
  | zero => simp
  | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [map_smul, ha, smul_zero]

end Prop43

/-! ### Theorems 4.4 and 4.5: Faithful subalgebra and centralizer-center criteria -/

section FaithfulCriteria

/-- **Theorem 4.4**: if a finite-dimensional complex Lie algebra `g` contains
a semisimple Lie subalgebra `g₀` such that `g` is faithful as a `g₀`-module (`Z_g(g₀) = {0}`),
then every symmetric biderivation from `g` into any finite-dimensional `g`-module `V` is
trivial. -/
theorem symmetric_biderivation_eq_zero_of_isFaithfulSubalgebra
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V]
    (g₀ : LieSubalgebra ℂ g) [LieAlgebra.IsSemisimple ℂ g₀]
    (hfaith : IsFaithfulModule ℂ g₀ g) {δ : g →ₗ[ℂ] g →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have hg₀_zero {y : g₀} (z : g) : δ y.1 z = 0 :=
    symmetric_biderivation_apply_semisimpleSubalgebra_eq_zero g₀ hδ y.2 z
  have hsymm : ∀ a b : g, δ a b = δ b a := (isSymmetricBiderivation_iff.mp hδ).2
  have hbid := isBiderivation_iff.mp (isSymmetricBiderivation_iff.mp hδ).1
  let _instLgV : LieModule ℂ g₀ V := LieModule.compLieHom V g₀.incl
  refine bilinear_eq_zero_of_isLieModuleHom_of_isFaithful (g := g₀) (W := g) (V := g) (U := V)
    hfaith (fun w x v ↦ ?_) (fun v x w ↦ ?_)
  · change δ w ⁅x.1, v⁆ = ⁅x.1, δ w v⁆
    rw [hbid.2 w x.1 v, hsymm w x.1, hg₀_zero w, lie_zero, sub_zero]
  · change δ ⁅x.1, w⁆ v = ⁅x.1, δ w v⁆
    rw [hbid.1 x.1 w v, hg₀_zero v, lie_zero, sub_zero]

/-- **Theorem 4.5**: let `g` be a finite-dimensional complex perfect Lie algebra
containing a semisimple Lie subalgebra `g₀` whose centralizer in `g` equals the center
`LieAlgebra.center ℂ g` (`∀ x : g, (∀ y ∈ g₀, ⁅y, x⁆ = 0) → x ∈ LieAlgebra.center ℂ g`). Then
every symmetric biderivation from `g` into any finite-dimensional `g`-module `V` is trivial. -/
theorem symmetric_biderivation_eq_zero_of_isPerfect_of_centralizer_eq_center
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V]
    (hperf : LieAlgebra.derivedSeries ℂ g 1 = ⊤) (g₀ : LieSubalgebra ℂ g)
    [LieAlgebra.IsSemisimple ℂ g₀]
    (hcent : LieModule.maxTrivSubmodule ℂ g₀ g = (LieAlgebra.center ℂ g).restr g₀)
    {δ : g →ₗ[ℂ] g →ₗ[ℂ] V} (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  let Z : LieSubmodule ℂ g₀ g := LieModule.maxTrivSubmodule ℂ g₀ g
  obtain ⟨W, hW⟩ := weyl_exists_isCompl (K := ℂ) (L := g₀) (V := g) Z
  have hfaithW : IsFaithfulModule ℂ g₀ W := by
    rw [isFaithfulModule_iff]
    intro w hw
    ext
    have hwZ : (w : g) ∈ Z := by
      rw [LieModule.mem_maxTrivSubmodule]
      intro y
      exact congrArg (fun u : W ↦ (u : g)) (hw y)
    have hbot := hW.disjoint.le_bot ⟨hwZ, w.2⟩
    exact (LieSubmodule.mem_bot _).mp hbot
  have hg₀_zero {y : g₀} (z : g) : δ y.1 z = 0 :=
    symmetric_biderivation_apply_semisimpleSubalgebra_eq_zero g₀ hδ y.2 z
  have hsymm : ∀ a b : g, δ a b = δ b a := (isSymmetricBiderivation_iff.mp hδ).2
  have hbid := isBiderivation_iff.mp (isSymmetricBiderivation_iff.mp hδ).1
  let _instLgV : LieModule ℂ g₀ V := LieModule.compLieHom V g₀.incl
  let δ' : g →ₗ[ℂ] ↥W →ₗ[ℂ] V :=
    LinearMap.mk₂ ℂ (fun x (w : W) ↦ δ x w.1)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hδ'_zero : δ' = 0 := by
    refine bilinear_eq_zero_of_isLieModuleHom_of_isFaithful (g := g₀) (W := g) (V := ↥W) (U := V)
      hfaithW (fun x y w ↦ ?_) (fun w y x ↦ ?_)
    · change δ x ⁅y.1, w.1⁆ = ⁅y.1, δ x w.1⁆
      rw [hbid.2 x y.1 w.1, hsymm x y.1, hg₀_zero x, lie_zero, sub_zero]
    · change δ ⁅y.1, x⁆ w.1 = ⁅y.1, δ x w.1⁆
      rw [hbid.1 y.1 x w.1, hg₀_zero w.1, lie_zero, sub_zero]
  have hW_zero (x : g) {w : g} (hw : w ∈ W) : δ x w = 0 := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hδ'_zero x) ⟨w, hw⟩
    simpa [δ'] using h
  have hZ_zero (x : g) {c : g} (hc : c ∈ Z) : δ x c = 0 := by
    have hc_center : c ∈ LieAlgebra.center ℂ g := by
      have hc' : c ∈ (LieAlgebra.center ℂ g).restr g₀ := by rwa [← hcent]
      exact hc'
    have hx_perf : x ∈ LieAlgebra.derivedSeries ℂ g 1 := by rw [hperf]; trivial
    exact hδ.apply_derivedSeries_center_eq_zero hx_perf hc_center
  ext x y
  have hy_top : y ∈ Z.toSubmodule ⊔ W.toSubmodule := by
    have htop := hW.codisjoint.eq_top
    change y ∈ ((Z ⊔ W : LieSubmodule ℂ g₀ g) : Submodule ℂ g)
    rw [htop]; trivial
  rcases Submodule.mem_sup.mp hy_top with ⟨c, hc, w, hw, rfl⟩
  simp [hZ_zero x hc, hW_zero x hw]

end FaithfulCriteria

end Papers.arxiv_2407_05581

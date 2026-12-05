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

public import Papers.arxiv_2407_05581.Sl2Biderivations
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Lie.CartanExists
import TauCeti.Algebra.Lie.HighestWeight.Existence
import TauCeti.Algebra.Lie.HighestWeight.LowestWeight
import TauCeti.Algebra.Lie.Submodule.Atom
import TauCeti.Algebra.Lie.Weights.Sl2System

/-!
# Triviality of Symmetric Biderivations on Semisimple Lie Algebras (`arXiv:2407.05581` §3)

Formalizes Section 3 of Shiyuan Liu, Dong Liu, and Yueqiang Zhao,
*Symmetric Biderivations on Complex Semisimple Lie Algebras*, `arXiv:2407.05581`
(`main.tex`), establishing Proposition 3.1, the
main theorem (Theorem 3.2, ), and Corollaries 3.3 and 3.4.

## Main declarations

- `Papers.arxiv_2407_05581.bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation`:
  Proposition 3.1: any bilinear map `δ : g →ₗ[ℂ] V →ₗ[ℂ] W` that is a
  `g`-module homomorphism in `V` and a Lie derivation in `g` vanishes when `g` is
  finite-dimensional semisimple over `ℂ` and `V` is finite-dimensional.
- `symmetric_biderivation_semisimple_eq_zero`: Theorem 3.2: every symmetric biderivation from a
  finite-dimensional complex semisimple
  Lie algebra `g` into a finite-dimensional `g`-module `V` is trivial.
- `Papers.arxiv_2407_05581.symmetric_biderivation_semisimple_adjoint_eq_zero`: Corollary 3.3:
  every symmetric biderivation on a finite-dimensional complex semisimple Lie algebra `g`
  (adjoint module) is trivial.
- `Papers.arxiv_2407_05581.symmetric_biderivation_apply_semisimpleSubalgebra_eq_zero`:
  Corollary 3.4: if a finite-dimensional complex Lie algebra `g` contains a
  semisimple subalgebra `g₀` and `V` is a finite-dimensional `g`-module, then any symmetric
  biderivation `δ : g →ₗ[ℂ] g →ₗ[ℂ] V` vanishes on `g₀ × g` (and by symmetry on `g × g₀`).

## Source correspondence

- Section 3 (`main.tex`, lines 312–408):
  - Proposition 3.1:
    `bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation`
  - Theorem 3.2: `symmetric_biderivation_semisimple_eq_zero`
  - Unnumbered Corollary (`T18(1)`): `symmetric_biderivation_semisimple_adjoint_eq_zero`
  - Corollary 3.4:
    `symmetric_biderivation_apply_semisimpleSubalgebra_eq_zero`

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2407_05581

open LieAlgebra LieModule TauCeti

/-! ### Proposition 3.1: Mixed derivation / homomorphism pairings -/

section Prop31

private theorem bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation_irred
    {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] [LieModule.IsIrreducible ℂ g V]
    [AddCommGroup W] [Module ℂ W] [LieRingModule g W] [LieModule ℂ g W]
    {δ : g →ₗ[ℂ] V →ₗ[ℂ] W}
    (hhom : ∀ x : g, ∀ (y : g) (v : V), δ x ⁅y, v⁆ = ⁅y, δ x v⁆)
    (hder : ∀ v : V, ∀ x y : g, δ ⁅x, y⁆ v = ⁅x, δ y v⁆ - ⁅y, δ x v⁆) :
    δ = 0 := by
  classical
  have _instKilling : LieAlgebra.IsKilling ℂ g := isKilling_of_isSemisimple
  obtain ⟨H, hH_csa, ⟨b⟩⟩ := TauCeti.exists_isCartanSubalgebra_base (K := ℂ) (L := g)
  have _instH : H.IsCartanSubalgebra := hH_csa
  obtain ⟨xroot, hxroot⟩ := TauCeti.exists_isSl2System (K := ℂ) (H := H) (L := g)
  obtain ⟨lam, v, hv_hw, hlam_dom⟩ :=
    TauCeti.exists_isHighestWeightVector_and_isDominantIntegral_of_irreducible
      (K := ℂ) (L := g) (H := H) (M := V) (b := b)
  have hv_span : LieSubmodule.lieSpan ℂ g {v} = ⊤ :=
    TauCeti.lieSpan_singleton_eq_top_of_ne_zero hv_hw.ne_zero
  let mu : Module.Dual ℂ H := longestElement (IsKilling.rootSystem H) b • lam
  have hmu_ne_bot : genWeightSpace V (mu : H → ℂ) ≠ ⊥ := by
    have hlam_ne : genWeightSpace V (lam : H → ℂ) ≠ ⊥ := hv_hw.genWeightSpace_ne_bot
    exact TauCeti.genWeightSpace_weylGroup_smul_ne_bot hv_hw hlam_dom
      (longestElement (IsKilling.rootSystem H) b) hlam_ne
  obtain ⟨v', hv'_mem, hv'_ne0⟩ : ∃ v' ∈ genWeightSpace V (mu : H → ℂ), v' ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hmu_ne_bot
    rw [eq_bot_iff]
    intro y hy
    rw [LieSubmodule.mem_bot]
    exact hcon y hy
  have _instTriH_g : IsTriangularizable ℂ H g := TauCeti.instIsTriangularizableCartan
  have _instTriH_V : IsTriangularizable ℂ H V := TauCeti.instIsTriangularizableCartan
  let W' : LieSubmodule ℂ g W :=
    LieSubmodule.lieSpan ℂ g {u : W | ∃ x : g, ∃ u₀ : V, δ x u₀ = u}
  have hmem_W' (x : g) (u₀ : V) : δ x u₀ ∈ W' :=
    LieSubmodule.subset_lieSpan ⟨x, u₀, rfl⟩
  have hfin_W' : FiniteDimensional ℂ W' := by
    let Φ : TensorProduct ℂ g V →ₗ[ℂ] W := TensorProduct.lift δ
    let Rsub : LieSubmodule ℂ g W :=
      { toSubmodule := LinearMap.range Φ
        lie_mem := by
          intro y w hw
          change w ∈ LinearMap.range Φ at hw
          rw [LinearMap.mem_range] at hw
          change ⁅y, w⁆ ∈ LinearMap.range Φ
          rw [LinearMap.mem_range]
          obtain ⟨t, rfl⟩ := hw
          induction t using TensorProduct.inductionOn with
          | tmul x u₀ =>
            simp only [Φ, TensorProduct.lift.tmul]
            rw [← hhom x y u₀]
            exact ⟨x ⊗ₜ[ℂ] ⁅y, u₀⁆, by simp⟩
          | add t₁ t₂ ht₁ ht₂ =>
            rw [map_add, lie_add]
            obtain ⟨s₁, hs₁⟩ := ht₁
            obtain ⟨s₂, hs₂⟩ := ht₂
            exact ⟨s₁ + s₂, by rw [map_add, hs₁, hs₂]⟩ }
    have hle : W' ≤ Rsub := LieSubmodule.lieSpan_le.mpr (by
      rintro u ⟨x, u₀, rfl⟩
      exact ⟨x ⊗ₜ[ℂ] u₀, by simp [Φ]⟩)
    exact Submodule.finiteDimensional_of_le hle
  let mkHom (u₀ : V) : g →ₗ[ℂ] W' :=
    { toFun := fun x ↦ ⟨δ x u₀, hmem_W' x u₀⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun c x ↦ by ext; simp }
  let mkDer (u₀ : V) : LieDerivation ℂ g W' :=
    { toLinearMap := mkHom u₀
      leibniz' := fun x y ↦ by
        ext
        simp [mkHom, hder u₀ x y] }
  have _instW' : FiniteDimensional ℂ W' := hfin_W'
  have _instTriH_W' : IsTriangularizable ℂ H W' := TauCeti.instIsTriangularizableCartan
  obtain ⟨w0, hw0⟩ := whitehead_first_lemma (K := ℂ) (L := g) (V := W') (mkDer v)
  obtain ⟨w0', hw0'⟩ := whitehead_first_lemma (K := ℂ) (L := g) (V := W') (mkDer v')
  have hw0_apply (x : g) : (⟨δ x v, hmem_W' x v⟩ : W') = ⁅x, w0⁆ := by
    have hx := congrArg (fun D : LieDerivation ℂ g W' ↦ D x) hw0
    simpa [mkDer, mkHom, LieDerivation.inner_apply_apply] using hx.symm
  have hw0'_apply (x : g) : (⟨δ x v', hmem_W' x v'⟩ : W') = ⁅x, w0'⁆ := by
    have hx := congrArg (fun D : LieDerivation ℂ g W' ↦ D x) hw0'
    simpa [mkDer, mkHom, LieDerivation.inner_apply_apply] using hx.symm
  let φV (x : g) : V →ₗ⁅ℂ, g⁆ W' :=
    { toFun := fun u₀ ↦ ⟨δ x u₀, hmem_W' x u₀⟩
      map_add' := fun u₁ u₂ ↦ by ext; simp
      map_smul' := fun c u₀ ↦ by ext; simp
      map_lie' := fun {y u₀} ↦ by ext; simp [hhom x y u₀] }
  have hW'_top_eq_iSup :
      (⊤ : LieSubmodule ℂ g W') = ⨆ x : g, LieSubmodule.map (φV x) ⊤ := by
    apply le_antisymm
    · intro w _
      have hw : (w : W) ∈ W' := w.2
      rw [← LieSubmodule.mem_toSubmodule] at hw
      have hgen_sub : W' ≤
          (⨆ x : g, LieSubmodule.map (φV x) ⊤ : LieSubmodule ℂ g W').map W'.incl := by
        refine LieSubmodule.lieSpan_le.mpr ?_
        rintro u ⟨x, u₀, rfl⟩
        refine ⟨⟨δ x u₀, hmem_W' x u₀⟩, ?_, rfl⟩
        exact LieSubmodule.mem_iSup_of_mem x ⟨u₀, LieSubmodule.mem_top _, rfl⟩
      have hw_map := hgen_sub hw
      obtain ⟨w₁, hw₁, hw₁_eq⟩ := hw_map
      have hw_eq : w = w₁ := Subtype.ext hw₁_eq.symm
      rwa [hw_eq]
    · exact le_top
  have hW'_span_V_weights :
      (⨆ η : Weight ℂ H V, (genWeightSpace W' (η : H → ℂ) : LieSubmodule ℂ H W')) = ⊤ := by
    rw [eq_top_iff]
    intro y _
    have hy_iSup : y ∈ (⨆ x : g, LieSubmodule.map (φV x) ⊤ : LieSubmodule ℂ g W') := by
      rw [← hW'_top_eq_iSup]; trivial
    have hle : (⨆ x : g, (LieSubmodule.map (φV x) ⊤).restr H : LieSubmodule ℂ H W') ≤
        ⨆ η : Weight ℂ H V, genWeightSpace W' (η : H → ℂ) := by
      refine iSup_le fun x ↦ ?_
      rintro w ⟨u₀, -, rfl⟩
      have hu₀_top : u₀ ∈ (⨆ η : Weight ℂ H V, genWeightSpace V (η : H → ℂ) :
          LieSubmodule ℂ H V) := by
        have htop : (⨆ η : Weight ℂ H V, (genWeightSpace V (η : H → ℂ)).toSubmodule) = ⊤ :=
          (TauCeti.isInternal_genWeightSpace (K := ℂ) (L := H) (M := V)).submodule_iSup_eq_top
        have htop' : (⨆ η : Weight ℂ H V, genWeightSpace V (η : H → ℂ)) = ⊤ := by
          apply LieSubmodule.toSubmodule_injective
          simpa using htop
        rw [htop']; trivial
      rw [← LieSubmodule.mem_toSubmodule] at hu₀_top
      have hu₀_span : u₀ ∈ ⨆ η : Weight ℂ H V, (genWeightSpace V (η : H → ℂ)).toSubmodule := by
        simpa using hu₀_top
      refine Submodule.iSup_induction
        (fun η : Weight ℂ H V ↦ (genWeightSpace V (η : H → ℂ)).toSubmodule)
        (motive := fun u₀ ↦ φV x u₀ ∈ ⨆ η : Weight ℂ H V, genWeightSpace W' (η : H → ℂ))
        hu₀_span (fun η m hm ↦ ?_) (by simp) (fun a b ha_ih hb_ih ↦ by
          rw [map_add]
          exact add_mem ha_ih hb_ih)
      have hm' : φV x m ∈ genWeightSpace W' (η : H → ℂ) :=
        LieModule.map_genWeightSpace_le ((φV x).restrictLie H) ⟨m, hm, rfl⟩
      exact LieSubmodule.mem_iSup_of_mem η hm'
    have hy_restr : y ∈ (⨆ x : g, (LieSubmodule.map (φV x) ⊤).restr H : LieSubmodule ℂ H W') := by
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule]
      have hy_sub : y ∈ (⨆ x : g, LieSubmodule.map (φV x) ⊤ : LieSubmodule ℂ g W').toSubmodule :=
        hy_iSup
      rw [LieSubmodule.iSup_toSubmodule] at hy_sub
      exact hy_sub
    exact hle hy_restr
  have hweight_in_V {chi : H → ℂ} (hchi : genWeightSpace W' chi ≠ ⊥) :
      genWeightSpace V chi ≠ ⊥ := by
    intro hV_bot
    have hdisj : Disjoint (genWeightSpace W' chi)
        (⨆ η : Weight ℂ H V, genWeightSpace W' (η : H → ℂ)) := by
      rw [disjoint_iff, eq_bot_iff]
      have hsub : (⨆ η : Weight ℂ H V, genWeightSpace W' (η : H → ℂ)) ≤
          ⨆ (chi' : H → ℂ) (_ : chi' ≠ chi), genWeightSpace W' chi' := by
        refine iSup_le fun η ↦ ?_
        have hne : (η : H → ℂ) ≠ chi := fun heq ↦ by
          apply η.genWeightSpace_ne_bot
          rw [heq]
          exact hV_bot
        exact le_iSup₂ (f := fun chi' (_ : chi' ≠ chi) ↦ genWeightSpace W' chi')
          (η : H → ℂ) hne
      have hdisj0 := LieModule.iSupIndep_genWeightSpace (R := ℂ) (L := H) (M := W') chi
      exact (inf_le_inf_left _ hsub).trans hdisj0.le_bot
    rw [hW'_span_V_weights, disjoint_top] at hdisj
    exact hchi hdisj
  have hW'_span_weights :
      (⨆ η : Weight ℂ H W', genWeightSpace W' (η : H → ℂ)) = ⊤ := by
    apply LieSubmodule.toSubmodule_injective
    simpa using
      (TauCeti.isInternal_genWeightSpace (K := ℂ) (L := H) (M := W')).submodule_iSup_eq_top
  have hneg_root_zero (α : H.root) (hα : α ∈ posRoots (IsKilling.rootSystem H) b) :
      δ (xroot (-α.1)) = 0 := by
    have hδv : δ (xroot (-α.1)) v = 0 := by
      have hw0_top : w0 ∈ ⨆ η : Weight ℂ H W', (genWeightSpace W' (η : H → ℂ)).toSubmodule := by
        have ht : w0 ∈ (⨆ η : Weight ℂ H W', genWeightSpace W' (η : H → ℂ)) := by
          rw [hW'_span_weights]; trivial
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at ht
        exact ht
      have hx_mem : ⁅xroot (-α.1), w0⁆ ∈
          ⨆ (η : Weight ℂ H W') (_ : (η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ) ≠ lam),
            genWeightSpace W' ((η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ)) := by
        refine Submodule.iSup_induction
          (fun η : Weight ℂ H W' ↦ (genWeightSpace W' (η : H → ℂ)).toSubmodule)
          (motive := fun w ↦ ⁅xroot (-α.1), w⁆ ∈
            ⨆ (η : Weight ℂ H W') (_ : (η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ) ≠ lam),
              genWeightSpace W' ((η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ)))
          hw0_top (fun η y hy ↦ ?_) (by simp) (fun a b ha_ih hb_ih ↦ by
            rw [lie_add]
            exact add_mem ha_ih hb_ih)
        have hV_η : genWeightSpace V (η : H → ℂ) ≠ ⊥ := hweight_in_V η.genWeightSpace_ne_bot
        have hlam_sub : lam - η.toLinear ∈ posRootCone (IsKilling.rootSystem H) b := by
          have hsub :=
            @sub_mem_posRootCone_of_genWeightSpace_ne_bot_of_isHighestWeightVector_of_lieSpan_eq_top
          refine hsub (K := ℂ) (L := g) (H := H) (M := V) (b := b) (lam := lam) (v := v)
            hv_hw hv_span (chi := η.toLinear) ?_
          simpa using hV_η
        have hne_lam : (η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ) ≠ lam := by
          intro heq
          have heq_dual : η.toLinear - (α : Weight ℂ H g).toLinear = lam := by
            ext h
            exact congrFun heq h
          have hzero : (α : Weight ℂ H g).toLinear + (lam - η.toLinear) = 0 := by
            rw [← heq_dual]; abel
          have hroot_def : (IsKilling.rootSystem H).root α = (α : Weight ℂ H g).toLinear := by
            rfl
          rw [← hroot_def] at hzero
          exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone
            (P := IsKilling.rootSystem H) (b := b) hα hlam_sub hzero
        have hmem_space : ⁅xroot (-α.1), y⁆ ∈
            genWeightSpace W' ((η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ)) := by
          have hx := hxroot.mem_rootSpace (-α.1)
          have hneg_sub : ((-α.1 : Weight ℂ H g) : H → ℂ) + (η : H → ℂ) =
              (η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ) := by
            ext h
            simp [sub_eq_add_neg, add_comm]
          rw [← hneg_sub]
          exact LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
        exact LieSubmodule.mem_iSup_of_mem η (LieSubmodule.mem_iSup_of_mem hne_lam hmem_space)
      have hw0_lam : ⁅xroot (-α.1), w0⁆ ∈ genWeightSpace W' (lam : H → ℂ) := by
        rw [← hw0_apply (xroot (-α.1)), TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]
        intro h
        ext
        change ⁅(h : g), δ (xroot (-α.1)) v⁆ = (lam h : ℂ) • δ (xroot (-α.1)) v
        rw [← hhom (xroot (-α.1)) (h : g) v, hv_hw.lie_eq_smul h, map_smul]
      have hdisj : Disjoint (genWeightSpace W' (lam : H → ℂ))
          (⨆ (η : Weight ℂ H W') (_ : (η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ) ≠ lam),
            genWeightSpace W' ((η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ))) := by
        refine (LieModule.iSupIndep_genWeightSpace (R := ℂ) (L := H) (M := W')
          (lam : H → ℂ)).mono_right ?_
        refine iSup₂_le fun η hne ↦ ?_
        exact le_iSup₂ (f := fun chi' (_ : chi' ≠ (lam : H → ℂ)) ↦ genWeightSpace W' chi')
          ((η : H → ℂ) - ((α : Weight ℂ H g) : H → ℂ)) hne
      have hbot : ⁅xroot (-α.1), w0⁆ = 0 :=
        (LieSubmodule.mem_bot _).mp (hdisj.le_bot ⟨hw0_lam, hx_mem⟩)
      have hsub := congrArg (fun u : W' ↦ (u : W)) hbot
      simpa [← hw0_apply (xroot (-α.1))] using hsub
    have hker_top : (φV (xroot (-α.1))).ker = ⊤ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ ?_
      have hv_ker : v ∈ (φV (xroot (-α.1))).ker := by
        rw [LieModuleHom.mem_ker]
        ext
        exact hδv
      rw [hbot] at hv_ker
      exact hv_hw.ne_zero ((LieSubmodule.mem_bot _).mp hv_ker)
    ext u₀
    have hu₀ : u₀ ∈ (φV (xroot (-α.1))).ker := by rw [hker_top]; trivial
    rw [LieModuleHom.mem_ker] at hu₀
    exact congrArg (fun u : W' ↦ (u : W)) hu₀
  have hpos_root_zero (α : H.root) (hα : α ∈ posRoots (IsKilling.rootSystem H) b) :
      δ (xroot α.1) = 0 := by
    have hδv' : δ (xroot α.1) v' = 0 := by
      have hw0'_top : w0' ∈ ⨆ η : Weight ℂ H W', (genWeightSpace W' (η : H → ℂ)).toSubmodule := by
        have ht : w0' ∈ (⨆ η : Weight ℂ H W', genWeightSpace W' (η : H → ℂ)) := by
          rw [hW'_span_weights]; trivial
        rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at ht
        exact ht
      have hx_mem : ⁅xroot α.1, w0'⁆ ∈
          ⨆ (η : Weight ℂ H W') (_ : ((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ) ≠ mu),
            genWeightSpace W' (((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ)) := by
        refine Submodule.iSup_induction
          (fun η : Weight ℂ H W' ↦ (genWeightSpace W' (η : H → ℂ)).toSubmodule)
          (motive := fun w ↦ ⁅xroot α.1, w⁆ ∈
            ⨆ (η : Weight ℂ H W') (_ : ((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ) ≠ mu),
              genWeightSpace W' (((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ)))
          hw0'_top (fun η y hy ↦ ?_) (by simp) (fun a b ha_ih hb_ih ↦ by
            rw [lie_add]
            exact add_mem ha_ih hb_ih)
        have hV_η : genWeightSpace V (η : H → ℂ) ≠ ⊥ := hweight_in_V η.genWeightSpace_ne_bot
        have hmu_sub : η.toLinear - mu ∈ posRootCone (IsKilling.rootSystem H) b := by
          refine TauCeti.sub_longestElement_smul_mem_posRootCone_of_genWeightSpace_ne_bot
            hv_hw hlam_dom (chi := η.toLinear) ?_
          simpa using hV_η
        have hne_mu : ((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ) ≠ mu := by
          intro heq
          have heq_dual : (α : Weight ℂ H g).toLinear + η.toLinear = mu := by
            ext h
            exact congrFun heq h
          have hzero : (α : Weight ℂ H g).toLinear + (η.toLinear - mu) = 0 := by
            rw [← heq_dual]; abel
          have hroot_def : (IsKilling.rootSystem H).root α = (α : Weight ℂ H g).toLinear := by
            rfl
          rw [← hroot_def] at hzero
          exact TauCeti.root_add_ne_zero_of_mem_posRoots_of_mem_posRootCone
            (P := IsKilling.rootSystem H) (b := b) hα hmu_sub hzero
        have hmem_space : ⁅xroot α.1, y⁆ ∈
            genWeightSpace W' (((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ)) :=
          LieAlgebra.lie_mem_genWeightSpace_of_mem_genWeightSpace (hxroot.mem_rootSpace α.1) hy
        exact LieSubmodule.mem_iSup_of_mem η (LieSubmodule.mem_iSup_of_mem hne_mu hmem_space)
      have hw0'_mu : ⁅xroot α.1, w0'⁆ ∈ genWeightSpace W' (mu : H → ℂ) := by
        rw [← hw0'_apply (xroot α.1), TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul]
        intro h
        ext
        change ⁅(h : g), δ (xroot α.1) v'⁆ = (mu h : ℂ) • δ (xroot α.1) v'
        have hv'_lie : ⁅(h : g), v'⁆ = (mu h : ℂ) • v' :=
          (TauCeti.mem_genWeightSpace_iff_forall_lie_eq_smul.mp hv'_mem) h
        rw [← hhom (xroot α.1) (h : g) v', hv'_lie, map_smul]
      have hdisj : Disjoint (genWeightSpace W' (mu : H → ℂ))
          (⨆ (η : Weight ℂ H W') (_ : ((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ) ≠ mu),
            genWeightSpace W' (((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ))) := by
        refine (LieModule.iSupIndep_genWeightSpace (R := ℂ) (L := H) (M := W')
          (mu : H → ℂ)).mono_right ?_
        refine iSup₂_le fun η hne ↦ ?_
        exact le_iSup₂ (f := fun chi' (_ : chi' ≠ (mu : H → ℂ)) ↦ genWeightSpace W' chi')
          (((α : Weight ℂ H g) : H → ℂ) + (η : H → ℂ)) hne
      have hbot : ⁅xroot α.1, w0'⁆ = 0 :=
        (LieSubmodule.mem_bot _).mp (hdisj.le_bot ⟨hw0'_mu, hx_mem⟩)
      have hsub := congrArg (fun u : W' ↦ (u : W)) hbot
      simpa [← hw0'_apply (xroot α.1)] using hsub
    have hker_top : (φV (xroot α.1)).ker = ⊤ := by
      refine (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hbot ↦ ?_
      have hv'_ker : v' ∈ (φV (xroot α.1)).ker := by
        rw [LieModuleHom.mem_ker]
        ext
        exact hδv'
      rw [hbot] at hv'_ker
      exact hv'_ne0 ((LieSubmodule.mem_bot _).mp hv'_ker)
    ext u₀
    have hu₀ : u₀ ∈ (φV (xroot α.1)).ker := by rw [hker_top]; trivial
    rw [LieModuleHom.mem_ker] at hu₀
    exact congrArg (fun u : W' ↦ (u : W)) hu₀
  have hroot_zero (α : Weight ℂ H g) (hα : α.IsNonZero) : δ (xroot α) = 0 := by
    let α' : H.root := ⟨α, by simpa using hα⟩
    rcases TauCeti.mem_posRoots_or_mem_negRoots (IsKilling.rootSystem H) b α' with hpos | hneg
    · exact hpos_root_zero α' hpos
    · have hpos_neg : -α' ∈ posRoots (IsKilling.rootSystem H) b :=
        TauCeti.neg_mem_posRoots_of_mem_negRoots (K := ℂ) (L := g) (H := H) (b := b) hneg
      have hneg_neg : -(-α').1 = α := neg_neg α
      simpa [hneg_neg] using hneg_root_zero (-α') hpos_neg
  have hcoroot_zero (α : Weight ℂ H g) (hα : α.IsNonZero) :
      δ (IsKilling.coroot α : g) = 0 := by
    have htr := hxroot.isSl2Triple α hα
    rw [← htr.lie_e_f]
    ext u₀
    rw [hder u₀ (xroot α) (xroot (-α)), hroot_zero α hα, hroot_zero (-α) hα.neg]
    simp
  have hcartan_zero (h : H) : δ (h : g) = 0 := by
    have hmem : h ∈ (⊤ : LieIdeal ℂ H) := trivial
    rw [← IsKilling.biSup_corootSpace_eq_top (K := ℂ) (H := H) (L := g)] at hmem
    have hmem' : h ∈ ⨆ (α : Weight ℂ H g),
        (⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule) := by
      have hle : (⨆ α : Weight ℂ H g,
          (⨆ (_ : α.IsNonZero), LieAlgebra.corootSpace α : LieIdeal ℂ H).toSubmodule) ≤
          ⨆ α : Weight ℂ H g, ⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule :=
        iSup_mono fun α ↦ by rw [LieSubmodule.iSup_toSubmodule]
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hmem
      exact hle hmem
    have hsub_zero : ∀ y ∈ ⨆ (α : Weight ℂ H g),
        (⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule), δ (y : g) = 0 := by
      intro y hy
      refine Submodule.iSup_induction
        (fun α : Weight ℂ H g ↦ ⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule)
        (motive := fun y ↦ δ (y : g) = 0)
        hy (fun α z hz ↦ ?_) (by simp) (fun a b ha hb ↦ by simp [ha, hb])
      refine Submodule.iSup_induction
        (fun (_ : α.IsNonZero) ↦ (LieAlgebra.corootSpace α).toSubmodule)
        (motive := fun z ↦ δ (z : g) = 0)
        hz (fun hα_nz x hx ↦ ?_) (by simp) (fun a b ha hb ↦ by simp [ha, hb])
      rw [LieAlgebra.IsKilling.coe_corootSpace_eq_span_singleton] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change δ (c • (IsKilling.coroot α : g)) = 0
      rw [map_smul, hcoroot_zero α hα_nz, smul_zero]
    exact hsub_zero h hmem'
  ext x u₀
  have hx_top : x ∈ Submodule.span ℂ (Set.range xroot) ⊔ (H : Submodule ℂ g) := by
    rw [hxroot.span_range_sup_toSubmodule_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_top with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add, LinearMap.add_apply]
  have hx₁_zero : δ x₁ = 0 := by
    clear hx_top hx₂
    induction hx₁ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      by_cases hα : α.IsZero
      · rw [hxroot.eq_zero_of_isZero α hα, map_zero]
      · exact hroot_zero α hα
    | zero => exact map_zero δ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hx₂_zero : δ x₂ = 0 := hcartan_zero ⟨x₂, hx₂⟩
  simp [hx₁_zero, hx₂_zero]

/-- **Proposition 3.1**: let `g` be a finite-dimensional complex semisimple Lie
algebra and `V, W` be `g`-modules with `V` finite-dimensional. If `δ : g →ₗ[ℂ] V →ₗ[ℂ] W`
satisfies that `δ x` is a `g`-module homomorphism `V →ₗ⁅ℂ,g⁆ W` for every `x : g` and
`δ (·) v` is a Lie derivation `g → W` for every `v : V`, then `δ = 0`. -/
theorem bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation
    {g V W : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] [AddCommGroup W] [Module ℂ W]
    [LieRingModule g W] [LieModule ℂ g W] {δ : g →ₗ[ℂ] V →ₗ[ℂ] W}
    (hhom : ∀ x : g, ∀ (y : g) (v : V), δ x ⁅y, v⁆ = ⁅y, δ x v⁆)
    (hder : ∀ v : V, ∀ x y : g, δ ⁅x, y⁆ v = ⁅x, δ y v⁆ - ⁅y, δ x v⁆) :
    δ = 0 := by
  obtain ⟨k, N, hN, hIrr⟩ := weyl_exists_isInternal_isIrreducible (K := ℂ) (L := g) (V := V)
  have hcomp_zero (i : Fin k) (x : g) (v : N i) : δ x (v : V) = 0 := by
    have _inst_irr : LieModule.IsIrreducible ℂ g (N i) := hIrr i
    let δᵢ : g →ₗ[ℂ] ↥(N i) →ₗ[ℂ] W :=
      LinearMap.mk₂ ℂ (fun x (v : N i) ↦ δ x (v : V))
        (fun x₁ x₂ v ↦ by simp) (fun c x v ↦ by simp)
        (fun x v₁ v₂ ↦ by simp) (fun c x v ↦ by simp)
    have hzeroᵢ :=
      bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation_irred
        (g := g) (V := ↥(N i)) (W := W) (δ := δᵢ)
        (fun x y v ↦ hhom x y (v : V)) (fun v x y ↦ hder (v : V) x y)
    exact LinearMap.congr_fun (LinearMap.congr_fun hzeroᵢ x) v
  ext x v
  have hv_sum := (DirectSum.IsInternal.sum_lieModuleProjection_apply hN v).symm
  calc δ x v
      = δ x (∑ i : Fin k, hN.lieModuleProjection i v) := by conv_lhs => rw [hv_sum]
    _ = ∑ i : Fin k, δ x (hN.lieModuleProjection i v) := map_sum (δ x) _ _
    _ = ∑ _i : Fin k, (0 : W) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hm : hN.lieModuleProjection i v ∈ N i := by
          rw [← DirectSum.IsInternal.lieModuleProjection_range hN i]
          exact ⟨v, rfl⟩
        exact hcomp_zero i x ⟨hN.lieModuleProjection i v, hm⟩
    _ = 0 := Finset.sum_const_zero

end Prop31

/-! ### Theorem 3.2 and Corollaries 3.3 and 3.4 -/

section MainTheorems

/-- **Theorem 3.2**: every symmetric biderivation from a finite-dimensional
complex semisimple Lie algebra `g` into a finite-dimensional `g`-module `V` is trivial. -/
theorem symmetric_biderivation_semisimple_eq_zero
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] [AddCommGroup V] [Module ℂ V] [LieRingModule g V]
    [LieModule ℂ g V] [FiniteDimensional ℂ V] {δ : g →ₗ[ℂ] g →ₗ[ℂ] V}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 := by
  have _instKilling : LieAlgebra.IsKilling ℂ g := isKilling_of_isSemisimple
  obtain ⟨H, hH_csa, -⟩ := TauCeti.exists_isCartanSubalgebra_base (K := ℂ) (L := g)
  have _instH : H.IsCartanSubalgebra := hH_csa
  obtain ⟨xroot, hxroot⟩ := TauCeti.exists_isSl2System (K := ℂ) (H := H) (L := g)
  have hbid := isBiderivation_iff.mp (isSymmetricBiderivation_iff.mp hδ).1
  have h_sl2_zero (α : Weight ℂ H g) (hα : α.IsNonZero) :
      let Sα := (hxroot.isSl2Triple α hα).toLieSubalgebra ℂ
      ∀ x ∈ Sα, ∀ z : g, δ x z = 0 := by
    intro Sα x hx
    have hSS : ∀ u ∈ Sα, ∀ v ∈ Sα, δ u v = 0 :=
      fun u hu v hv ↦
        symmetric_biderivation_eq_zero_on_isSl2Triple (hxroot.isSl2Triple α hα) hδ hu hv
    let δ' : Sα →ₗ[ℂ] g →ₗ[ℂ] V :=
      LinearMap.mk₂ ℂ (fun u z ↦ δ u.1 z)
        (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
    have _instSα_Killing : LieAlgebra.IsKilling ℂ Sα := by
      let _instSl2 : LieAlgebra.IsKilling ℂ (LieAlgebra.SpecialLinear.sl (Fin 2) ℂ) :=
        isKilling_sl2C
      exact LieAlgebra.isKilling_of_equiv ((hxroot.isSl2Triple α hα).toLieSubalgebraEquiv ℂ)
    have _instSα_semi : LieAlgebra.IsSemisimple ℂ Sα := inferInstance
    have hzero' : δ' = 0 := by
      refine bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation
        (g := Sα) (V := g) (W := V) (δ := δ') (fun u y z ↦ ?_) (fun z u₁ u₂ ↦ ?_)
      · change δ u.1 ⁅y.1, z⁆ = ⁅y.1, δ u.1 z⁆
        rw [hbid.2 u.1 y.1 z, hSS u.1 u.2 y.1 y.2, lie_zero, sub_zero]
      · change δ ⁅u₁.1, u₂.1⁆ z = ⁅u₁.1, δ u₂.1 z⁆ - ⁅u₂.1, δ u₁.1 z⁆
        exact hbid.1 u₁.1 u₂.1 z
    intro z
    have h0 := LinearMap.congr_fun (LinearMap.congr_fun hzero' ⟨x, hx⟩) z
    simpa [δ'] using h0
  have hroot_zero (α : Weight ℂ H g) (hα : α.IsNonZero) : δ (xroot α) = 0 := by
    ext z
    exact h_sl2_zero α hα (xroot α) (hxroot.isSl2Triple α hα).e_mem_toLieSubalgebra z
  have hcoroot_zero (α : Weight ℂ H g) (hα : α.IsNonZero) : δ (IsKilling.coroot α : g) = 0 := by
    ext z
    exact h_sl2_zero α hα (IsKilling.coroot α : g) (hxroot.isSl2Triple α hα).h_mem_toLieSubalgebra z
  have hcartan_zero (h : H) : δ (h : g) = 0 := by
    have hmem : h ∈ (⊤ : LieIdeal ℂ H) := trivial
    rw [← IsKilling.biSup_corootSpace_eq_top (K := ℂ) (H := H) (L := g)] at hmem
    have hmem' : h ∈ ⨆ (α : Weight ℂ H g),
        (⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule) := by
      have hle : (⨆ α : Weight ℂ H g,
          (⨆ (_ : α.IsNonZero), LieAlgebra.corootSpace α : LieIdeal ℂ H).toSubmodule) ≤
          ⨆ α : Weight ℂ H g, ⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule :=
        iSup_mono fun α ↦ by rw [LieSubmodule.iSup_toSubmodule]
      rw [← LieSubmodule.mem_toSubmodule, LieSubmodule.iSup_toSubmodule] at hmem
      exact hle hmem
    have hsub_zero : ∀ y ∈ ⨆ (α : Weight ℂ H g),
        (⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule), δ (y : g) = 0 := by
      intro y hy
      refine Submodule.iSup_induction
        (fun α : Weight ℂ H g ↦ ⨆ (_ : α.IsNonZero), (LieAlgebra.corootSpace α).toSubmodule)
        (motive := fun y ↦ δ (y : g) = 0)
        hy (fun α z hz ↦ ?_) (by simp) (fun a b ha hb ↦ by simp [ha, hb])
      refine Submodule.iSup_induction
        (fun (_ : α.IsNonZero) ↦ (LieAlgebra.corootSpace α).toSubmodule)
        (motive := fun z ↦ δ (z : g) = 0)
        hz (fun hα_nz x hx ↦ ?_) (by simp) (fun a b ha hb ↦ by simp [ha, hb])
      rw [LieAlgebra.IsKilling.coe_corootSpace_eq_span_singleton] at hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
      change δ (c • (IsKilling.coroot α : g)) = 0
      rw [map_smul, hcoroot_zero α hα_nz, smul_zero]
    exact hsub_zero h hmem'
  ext x z
  have hx_top : x ∈ Submodule.span ℂ (Set.range xroot) ⊔ (H : Submodule ℂ g) := by
    rw [hxroot.span_range_sup_toSubmodule_eq_top]; trivial
  rcases Submodule.mem_sup.mp hx_top with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
  rw [map_add, LinearMap.add_apply]
  have hx₁_zero : δ x₁ = 0 := by
    clear hx_top hx₂
    induction hx₁ using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨α, rfl⟩ := hy
      by_cases hα : α.IsZero
      · rw [hxroot.eq_zero_of_isZero α hα, map_zero]
      · exact hroot_zero α hα
    | zero => exact map_zero δ
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]
  have hx₂_zero : δ x₂ = 0 := hcartan_zero ⟨x₂, hx₂⟩
  simp [hx₁_zero, hx₂_zero]

/-- **Corollary 3.3 (`[T18(1)]`)**: every symmetric biderivation on a finite-dimensional complex
semisimple Lie algebra `g` (adjoint module `V = g`) is trivial. -/
theorem symmetric_biderivation_semisimple_adjoint_eq_zero
    {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [LieAlgebra.IsSemisimple ℂ g] {δ : g →ₗ[ℂ] g →ₗ[ℂ] g}
    (hδ : IsSymmetricBiderivation δ) : δ = 0 :=
  symmetric_biderivation_semisimple_eq_zero hδ

/-- **Corollary 3.4**: if a finite-dimensional complex Lie algebra `g` contains
a semisimple subalgebra `g₀` and `V` is a finite-dimensional `g`-module, then every symmetric
biderivation `δ : g →ₗ[ℂ] g →ₗ[ℂ] V` satisfies `δ x z = 0` for all `x ∈ g₀` and `z : g`. -/
theorem symmetric_biderivation_apply_semisimpleSubalgebra_eq_zero
    {g V : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
    [AddCommGroup V] [Module ℂ V] [LieRingModule g V] [LieModule ℂ g V] [FiniteDimensional ℂ V]
    (g₀ : LieSubalgebra ℂ g) [LieAlgebra.IsSemisimple ℂ g₀]
    {δ : g →ₗ[ℂ] g →ₗ[ℂ] V} (hδ : IsSymmetricBiderivation δ)
    {x : g} (hx : x ∈ g₀) (z : g) : δ x z = 0 := by
  have hg₀_zero : restrictBilinear g₀ δ = 0 :=
    symmetric_biderivation_semisimple_eq_zero (hδ.restrict g₀)
  have hg₀_apply {u w : g} (hu : u ∈ g₀) (hw : w ∈ g₀) : δ u w = 0 := by
    have h := LinearMap.congr_fun (LinearMap.congr_fun hg₀_zero ⟨u, hu⟩) ⟨w, hw⟩
    simpa [restrictBilinear_apply] using h
  let δ' : g₀ →ₗ[ℂ] g →ₗ[ℂ] V :=
    LinearMap.mk₂ ℂ (fun u w ↦ δ u.1 w)
      (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp) (fun _ _ _ ↦ by simp)
  have hbid := isBiderivation_iff.mp (isSymmetricBiderivation_iff.mp hδ).1
  have hzero' : δ' = 0 := by
    refine bilinear_eq_zero_of_isLieModuleHom_of_isLieDerivation
      (g := g₀) (V := g) (W := V) (δ := δ') (fun u y w ↦ ?_) (fun w u₁ u₂ ↦ ?_)
    · change δ u.1 ⁅y.1, w⁆ = ⁅y.1, δ u.1 w⁆
      rw [hbid.2 u.1 y.1 w, hg₀_apply u.2 y.2, lie_zero, sub_zero]
    · change δ ⁅u₁.1, u₂.1⁆ w = ⁅u₁.1, δ u₂.1 w⁆ - ⁅u₂.1, δ u₁.1 w⁆
      exact hbid.1 u₁.1 u₂.1 w
  have h0 := LinearMap.congr_fun (LinearMap.congr_fun hzero' ⟨x, hx⟩) z
  simpa [δ'] using h0

end MainTheorems

end Papers.arxiv_2407_05581

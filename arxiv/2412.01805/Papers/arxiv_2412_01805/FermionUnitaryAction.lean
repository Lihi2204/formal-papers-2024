module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Liebert, Federico Castillo,
   Jean-Philippe Labbé, Tomasz Maciazek, Christian Schilling, "Solving one-body ensemble
   N-representability problems with spin", arXiv:2412.01805 (v2),
   https://arxiv.org/abs/2412.01805v2, DOI: https://doi.org/10.22331/q-2025-12-02-1921. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2412_01805.FermionAlgebra
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Data.Fintype.BigOperators
import TauCeti.LinearAlgebra.ExteriorAlgebra.AlgebraMapInv
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction
import TauCeti.LinearAlgebra.ExteriorAlgebra.Coordinates
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Orbital Unitary Action on Fermionic Fock and Symmetry-Sector Spaces

Lifts orbital unitary transformations `U ∈ U(d)` to `OneParticleSpace d`, `FermionFockSpace d`,
`FermionHilbertSpace N d`, and spin symmetry sectors `symmSector N twoS twoM d`, proving exact
spin-generator commutation and the `U(d)` conjugation law on `oneBodyFermionOp` and `uGenOp`
from `w-spin-v5quantum.tex` (`arXiv:2412.01805v2`, §2.2), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open scoped ComplexConjugate InnerProductSpace TensorProduct

namespace Papers.arxiv_2412_01805

open Finset

section FockExteriorBridge

private noncomputable def fockEquivFunLocal (d : ℕ) :
    FermionFockSpace d ≃ₗ[ℂ] (Finset (SpinOrbital d) → ℂ) :=
  WithLp.linearEquiv 2 ℂ (Finset (SpinOrbital d) → ℂ)

private noncomputable def fockToExtAlg (d : ℕ) :
    FermionFockSpace d ≃ₗ[ℂ] ExteriorAlgebra ℂ (OneParticleSpace d) :=
  (fockEquivFunLocal d).trans
    ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.ExteriorAlgebra.equivFun.symm)

private lemma basisFun_apply_ite' {ι : Type*} [Fintype ι] [DecidableEq ι] (a b : ι) :
    EuclideanSpace.basisFun ι ℂ a b = if a = b then (1 : ℂ) else 0 := by
  rw [EuclideanSpace.basisFun_apply]; simp [EuclideanSpace.single, eq_comm]

private lemma fockToExtAlg_basisFun (d : ℕ) (s : Finset (SpinOrbital d)) :
    fockToExtAlg d (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s) =
      (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.ExteriorAlgebra s := by
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  change b1.ExteriorAlgebra.equivFun.symm
      (fockEquivFunLocal d (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s)) =
    b1.ExteriorAlgebra s
  apply b1.ExteriorAlgebra.equivFun.injective
  rw [LinearEquiv.apply_symm_apply]
  ext t
  change EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s t =
    b1.ExteriorAlgebra.equivFun (b1.ExteriorAlgebra s) t
  rw [basisFun_apply_ite', Module.Basis.equivFun_self]

private lemma equivFun_fockToExtAlg (d : ℕ) (Φ : FermionFockSpace d) :
    (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.ExteriorAlgebra.equivFun
        (fockToExtAlg d Φ) = fockEquivFunLocal d Φ := by
  rw [fockToExtAlg, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]

private lemma fockToExtAlg_fockCreation (d : ℕ) (i : Fin d) (σ : Fin 2)
    (Φ : FermionFockSpace d) :
    fockToExtAlg d (fockCreation i σ Φ) =
      ExteriorAlgebra.ι ℂ (EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (i, σ))) *
        fockToExtAlg d Φ := by
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  have hfun : fockEquivFunLocal d (fockCreation i σ Φ) =
      b1.exteriorCreation (toLex (i, σ)) (fockEquivFunLocal d Φ) := by
    ext s; change fockCreation i σ Φ s = _
    rw [fockCreation_apply, Module.Basis.exteriorCreation_apply,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    split_ifs <;> simp [Units.smul_def, zsmul_eq_mul, fockEquivFunLocal]
  have hcre := b1.exteriorCreation_equivFun (toLex (i, σ)) (fockToExtAlg d Φ)
  rw [equivFun_fockToExtAlg] at hcre
  apply b1.ExteriorAlgebra.equivFun.injective
  rw [equivFun_fockToExtAlg, hfun, hcre]
  rfl

private lemma fockToExtAlg_fockAnnihilation (d : ℕ) (i : Fin d) (σ : Fin 2)
    (Φ : FermionFockSpace d) :
    fockToExtAlg d (fockAnnihilation i σ Φ) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (OneParticleSpace d)))
        ((EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis.coord (toLex (i, σ)))
        (fockToExtAlg d Φ) := by
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  have hfun : fockEquivFunLocal d (fockAnnihilation i σ Φ) =
      b1.exteriorContraction (toLex (i, σ)) (fockEquivFunLocal d Φ) := by
    ext s; change fockAnnihilation i σ Φ s = _
    rw [fockAnnihilation_apply, Module.Basis.exteriorContraction_apply,
      TauCeti.ExteriorAlgebra.basisEraseSign_eq_neg_one_pow_card_filter_lt]
    split_ifs <;> simp [Finset.filter_insert, Units.smul_def, zsmul_eq_mul, fockEquivFunLocal]
  have hcon := b1.exteriorContraction_equivFun (toLex (i, σ)) (fockToExtAlg d Φ)
  rw [equivFun_fockToExtAlg] at hcon
  apply b1.ExteriorAlgebra.equivFun.injective
  rw [equivFun_fockToExtAlg, hfun, hcon]

private lemma fockToExtAlg_fockEmbed (N d : ℕ) (ψ : FermionHilbertSpace N d) :
    fockToExtAlg d (fockEmbed N d ψ) =
      ((fermionHilbertEquivExteriorPower N d ψ : ⋀[ℂ]^N (OneParticleSpace d)) :
        ExteriorAlgebra ℂ (OneParticleSpace d)) := by
  let bH := EuclideanSpace.basisFun { s : Finset (SpinOrbital d) // s.card = N } ℂ
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  have hbasis : ∀ s : { s : Finset (SpinOrbital d) // s.card = N },
      fockToExtAlg d (fockEmbed N d (bH s)) =
        ((fermionHilbertEquivExteriorPower N d (bH s) : ⋀[ℂ]^N (OneParticleSpace d)) :
          ExteriorAlgebra ℂ (OneParticleSpace d)) := fun s ↦ by
    have hemb : fockEmbed N d (bH s) =
        EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s.1 := by
      ext t; simp only [bH, fockEmbed_apply, basisFun_apply_ite']
      by_cases ht : t.card = N
      · simp only [ht, ↓reduceDIte, Subtype.ext_iff]
      · have hst : s.1 ≠ t := fun h ↦ ht (h ▸ s.2)
        simp [ht, hst]
    rw [hemb, fockToExtAlg_basisFun, fermionHilbertEquivExteriorPower_basisFun]
    simpa only [Subtype.coe_mk] using
      (ExteriorAlgebra.basis_eq_coe_basis (b := b1)
        (s := ⟨s.1, Set.powersetCard.mem_iff.mpr s.2⟩))
  have hL : (fockToExtAlg d).toLinearMap ∘ₗ fockEmbed N d =
      (Submodule.subtype _).comp (fermionHilbertEquivExteriorPower N d).toLinearMap := by
    refine bH.toBasis.ext fun s ↦ ?_
    simpa [LinearMap.comp_apply] using hbasis s
  exact LinearMap.congr_fun hL ψ

private lemma fockToExtAlg_symm_empty_apply (d : ℕ)
    (x : ExteriorAlgebra ℂ (OneParticleSpace d)) :
    (fockToExtAlg d).symm x ∅ = ExteriorAlgebra.algebraMapInv x := by
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  let φ₁ : ExteriorAlgebra ℂ (OneParticleSpace d) →ₗ[ℂ] ℂ :=
    { toFun := fun y ↦ (fockToExtAlg d).symm y ∅
      map_add' := fun x y ↦ by simp
      map_smul' := fun c x ↦ by simp }
  let φ₂ : ExteriorAlgebra ℂ (OneParticleSpace d) →ₗ[ℂ] ℂ :=
    ExteriorAlgebra.algebraMapInv.toLinearMap
  have heq : φ₁ = φ₂ := by
    refine b1.ExteriorAlgebra.ext fun s ↦ ?_
    change (fockToExtAlg d).symm (b1.ExteriorAlgebra s) ∅ = ExteriorAlgebra.algebraMapInv _
    have hinv : (fockToExtAlg d).symm (b1.ExteriorAlgebra s) =
        EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ s := by
      rw [← fockToExtAlg_basisFun, LinearEquiv.symm_apply_apply]
    rw [hinv, basisFun_apply_ite']
    by_cases hs : s = ∅
    · subst hs
      have hb : b1.ExteriorAlgebra ∅ = 1 := by
        rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp
      simp [hb]
    · have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
      rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
      have hsort : (s.sort (· ≤ ·)) ≠ [] := by
        intro hemp
        have := congrArg List.length hemp
        simp only [Finset.length_sort, List.length_nil] at this
        exact hne.card_pos.ne' this
      obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil hsort
      rw [hl, List.map_cons, List.map_cons, List.prod_cons, map_mul,
        ExteriorAlgebra.algebraMapInv_ι, zero_mul]
  exact LinearMap.congr_fun heq x

end FockExteriorBridge

section UnitaryOrbitalLift

/-- Unitary lift of `U : Matrix.unitaryGroup (Fin d) ℂ` to `OneParticleSpace d = ℂ^d ⊗ ℂ^2`. -/
noncomputable def uOrbSpin {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    OneParticleSpace d ≃ₗᵢ[ℂ] OneParticleSpace d :=
  ((oneParticleEquivTensor d).trans
    ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).rTensor SpinSpace)).trans
    (oneParticleEquivTensor d).symm

/-- Definitional unfolding of `uOrbSpin`. -/
theorem uOrbSpin_def {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbSpin U = ((oneParticleEquivTensor d).trans
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv U).rTensor SpinSpace)).trans
      (oneParticleEquivTensor d).symm := by rfl

/-- `uOrbSpin 1` is the identity isometry on `OneParticleSpace d`. -/
theorem uOrbSpin_one (d : ℕ) :
    uOrbSpin (1 : Matrix.unitaryGroup (Fin d) ℂ) = LinearIsometryEquiv.refl ℂ _ := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  have h1 : Matrix.UnitaryGroup.toLinearIsometryEquiv (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      LinearIsometryEquiv.refl ℂ (OrbitalSpace d) := by
    ext v i; simp
  rw [uOrbSpin_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, h1]
  have hid : ((LinearIsometryEquiv.refl ℂ (OrbitalSpace d)).rTensor SpinSpace)
      (oneParticleEquivTensor d x) = oneParticleEquivTensor d x := by
    rw [LinearIsometryEquiv.rTensor_apply]
    change LinearEquiv.rTensor SpinSpace (LinearEquiv.refl ℂ (OrbitalSpace d))
      (oneParticleEquivTensor d x) = _
    rw [LinearEquiv.rTensor_refl, LinearEquiv.refl_apply]
  rw [hid, LinearIsometryEquiv.symm_apply_apply]; rfl

/-- `uOrbSpin` respects unitary multiplication. -/
theorem uOrbSpin_mul {d : ℕ} (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbSpin (U * V) = (uOrbSpin V).trans (uOrbSpin U) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  simp only [uOrbSpin_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply]
  congr 1
  have hmul : Matrix.UnitaryGroup.toLinearIsometryEquiv (U * V) =
      (Matrix.UnitaryGroup.toLinearIsometryEquiv V).trans
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U) := by
    ext v i; simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.mulVec_mulVec]
  rw [hmul, LinearIsometryEquiv.rTensor_apply, LinearIsometryEquiv.rTensor_apply,
    LinearIsometryEquiv.rTensor_apply]
  change LinearEquiv.rTensor SpinSpace
      ((Matrix.UnitaryGroup.toLinearIsometryEquiv V).toLinearEquiv ≪≫ₗ
        (Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearEquiv)
      (oneParticleEquivTensor d x) = _
  rw [LinearEquiv.rTensor_trans, LinearEquiv.trans_apply]

/-- `uOrbSpin` sends `U⁻¹` to `(uOrbSpin U).symm`. -/
theorem uOrbSpin_inv {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbSpin U⁻¹ = (uOrbSpin U).symm := by
  refine LinearIsometryEquiv.ext fun x ↦ (LinearIsometryEquiv.eq_symm_apply (uOrbSpin U)).mpr ?_
  have hmul : (uOrbSpin U⁻¹).trans (uOrbSpin U) = uOrbSpin (U * U⁻¹) := (uOrbSpin_mul U U⁻¹).symm
  have h1 : (uOrbSpin (U * U⁻¹)) x = x := by
    rw [mul_inv_cancel, uOrbSpin_one, LinearIsometryEquiv.coe_refl, id_eq]
  rw [← hmul, LinearIsometryEquiv.trans_apply] at h1
  exact h1

/-- Action of `uOrbSpin U` on a standard spin-orbital basis vector. -/
theorem uOrbSpin_basisFun {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) (σ : Fin 2) :
    uOrbSpin U (EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (k, σ))) =
      ∑ i : Fin d, U.1 i k •
        EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (i, σ)) := by
  have he : Matrix.UnitaryGroup.toLinearIsometryEquiv U (EuclideanSpace.basisFun (Fin d) ℂ k) =
      ∑ i : Fin d, U.1 i k • EuclideanSpace.basisFun (Fin d) ℂ i := by
    ext i
    rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, WithLp.ofLp_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, basisFun_apply_ite', PiLp.smul_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single k (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hj)
        (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hj)
        (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  rw [uOrbSpin_def, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
    oneParticleEquivTensor_basisFun, LinearIsometryEquiv.rTensor_apply,
    LinearEquiv.rTensor_tmul, LinearIsometryEquiv.coe_toLinearEquiv, he,
    TensorProduct.sum_tmul, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm (c : ℂ) : (oneParticleEquivTensor d).symm
      ((c • EuclideanSpace.basisFun (Fin d) ℂ i) ⊗ₜ[ℂ] EuclideanSpace.basisFun (Fin 2) ℂ σ) =
      c • EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (i, σ)) := by
    rw [← TensorProduct.smul_tmul', map_smul, ← oneParticleEquivTensor_basisFun,
      LinearIsometryEquiv.symm_apply_apply]
  exact hterm (U.1 i k)

/-- Unitary lift of `U : Matrix.unitaryGroup (Fin d) ℂ` to `FermionFockSpace d`. -/
noncomputable def uOrbFockLin {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    FermionFockSpace d ≃ₗ[ℂ] FermionFockSpace d where
  toLinearMap :=
    (fockToExtAlg d).symm.toLinearMap ∘ₗ
      (ExteriorAlgebra.map (uOrbSpin U).toLinearMap).toLinearMap ∘ₗ (fockToExtAlg d).toLinearMap
  invFun Φ := (fockToExtAlg d).symm
    (ExteriorAlgebra.map (uOrbSpin U).symm.toLinearMap (fockToExtAlg d Φ))
  left_inv Φ := by
    change (fockToExtAlg d).symm (ExteriorAlgebra.map (uOrbSpin U).symm.toLinearMap
      (fockToExtAlg d ((fockToExtAlg d).symm
        (ExteriorAlgebra.map (uOrbSpin U).toLinearMap (fockToExtAlg d Φ))))) = Φ
    rw [LinearEquiv.apply_symm_apply]
    have hcomp : ExteriorAlgebra.map (uOrbSpin U).symm.toLinearMap
        (ExteriorAlgebra.map (uOrbSpin U).toLinearMap (fockToExtAlg d Φ)) =
        fockToExtAlg d Φ := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      have hid : (uOrbSpin U).symm.toLinearMap ∘ₗ (uOrbSpin U).toLinearMap = LinearMap.id := by
        refine LinearMap.ext fun x ↦ ?_; simp
      rw [hid, ExteriorAlgebra.map_id, AlgHom.id_apply]
    rw [hcomp, LinearEquiv.symm_apply_apply]
  right_inv Φ := by
    change (fockToExtAlg d).symm (ExteriorAlgebra.map (uOrbSpin U).toLinearMap
      (fockToExtAlg d ((fockToExtAlg d).symm
        (ExteriorAlgebra.map (uOrbSpin U).symm.toLinearMap (fockToExtAlg d Φ))))) = Φ
    rw [LinearEquiv.apply_symm_apply]
    have hcomp : ExteriorAlgebra.map (uOrbSpin U).toLinearMap
        (ExteriorAlgebra.map (uOrbSpin U).symm.toLinearMap (fockToExtAlg d Φ)) =
        fockToExtAlg d Φ := by
      rw [← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map]
      have hid : (uOrbSpin U).toLinearMap ∘ₗ (uOrbSpin U).symm.toLinearMap = LinearMap.id := by
        refine LinearMap.ext fun x ↦ ?_; simp
      rw [hid, ExteriorAlgebra.map_id, AlgHom.id_apply]
    rw [hcomp, LinearEquiv.symm_apply_apply]

private lemma uOrbFockLin_apply {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Φ : FermionFockSpace d) :
    uOrbFockLin U Φ =
      (fockToExtAlg d).symm (ExteriorAlgebra.map (uOrbSpin U).toLinearMap (fockToExtAlg d Φ)) :=
  rfl

private lemma fockToExtAlg_uOrbFockLin {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Φ : FermionFockSpace d) :
    fockToExtAlg d (uOrbFockLin U Φ) =
      ExteriorAlgebra.map (uOrbSpin U).toLinearMap (fockToExtAlg d Φ) := by
  rw [uOrbFockLin_apply, LinearEquiv.apply_symm_apply]

/-- `uOrbFockLin 1` is the identity equivalence on `FermionFockSpace d`. -/
theorem uOrbFockLin_one (d : ℕ) :
    uOrbFockLin (1 : Matrix.unitaryGroup (Fin d) ℂ) = LinearEquiv.refl ℂ _ := by
  refine LinearEquiv.ext fun Φ ↦ ?_
  rw [uOrbFockLin_apply]
  have hid : (uOrbSpin (1 : Matrix.unitaryGroup (Fin d) ℂ)).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    change uOrbSpin 1 x = x
    rw [uOrbSpin_one, LinearIsometryEquiv.coe_refl, id_eq]
  rw [hid, ExteriorAlgebra.map_id, AlgHom.id_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- `uOrbFockLin` respects unitary multiplication. -/
theorem uOrbFockLin_mul {d : ℕ} (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbFockLin (U * V) = (uOrbFockLin V).trans (uOrbFockLin U) := by
  refine LinearEquiv.ext fun Φ ↦ ?_
  have hcomp : (uOrbSpin (U * V)).toLinearMap =
      (uOrbSpin U).toLinearMap ∘ₗ (uOrbSpin V).toLinearMap :=
    LinearMap.ext fun x ↦ by simp [uOrbSpin_mul]
  rw [LinearEquiv.trans_apply, uOrbFockLin_apply, uOrbFockLin_apply, uOrbFockLin_apply,
    LinearEquiv.apply_symm_apply, ← AlgHom.comp_apply, ExteriorAlgebra.map_comp_map, hcomp]

/-- `(uOrbFockLin U).symm` equals `uOrbFockLin U⁻¹`. -/
theorem uOrbFockLin_symm {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (uOrbFockLin U).symm = uOrbFockLin U⁻¹ := by
  refine LinearEquiv.ext fun Φ ↦ ?_
  have hs : (uOrbSpin U).symm.toLinearMap = (uOrbSpin U⁻¹).toLinearMap :=
    LinearMap.ext fun x ↦ by
      change (uOrbSpin U).symm x = uOrbSpin U⁻¹ x
      rw [uOrbSpin_inv]
  change (fockToExtAlg d).symm
      (ExteriorAlgebra.map (uOrbSpin U).symm.toLinearMap (fockToExtAlg d Φ)) =
    uOrbFockLin U⁻¹ Φ
  rw [hs, uOrbFockLin_apply]

/-- Transformation of `fockCreation k σ` under `uOrbFockLin U`. -/
theorem uOrbFockLin_fockCreation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (k : Fin d) (σ : Fin 2) (Φ : FermionFockSpace d) :
    uOrbFockLin U (fockCreation k σ Φ) =
      ∑ i : Fin d, U.1 i k • fockCreation i σ (uOrbFockLin U Φ) := by
  apply (fockToExtAlg d).injective
  rw [fockToExtAlg_uOrbFockLin, fockToExtAlg_fockCreation, map_mul, ExteriorAlgebra.map_apply_ι,
    map_sum]
  have hu : (uOrbSpin U).toLinearMap
      (EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (k, σ))) =
      ∑ i : Fin d, U.1 i k • EuclideanSpace.basisFun (SpinOrbital d) ℂ (toLex (i, σ)) :=
    uOrbSpin_basisFun U k σ
  rw [hu, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, map_smul, fockToExtAlg_fockCreation, fockToExtAlg_uOrbFockLin, smul_mul_assoc]

private noncomputable def fockVecCreation {d : ℕ} (v : OneParticleSpace d) :
    FermionFockSpace d →ₗ[ℂ] FermionFockSpace d :=
  ∑ p : SpinOrbital d, v p • fockCreation (ofLex p).1 (ofLex p).2

private noncomputable def fockVecAnnihilation {d : ℕ} (v : OneParticleSpace d) :
    FermionFockSpace d →ₗ[ℂ] FermionFockSpace d :=
  ∑ p : SpinOrbital d, star (v p) • fockAnnihilation (ofLex p).1 (ofLex p).2

private lemma inner_fockVecCreation {d : ℕ} (v : OneParticleSpace d)
    (Φ Ψ : FermionFockSpace d) :
    ⟪fockVecCreation v Φ, Ψ⟫_ℂ = ⟪Φ, fockVecAnnihilation v Ψ⟫_ℂ := by
  simp only [fockVecCreation, fockVecAnnihilation, LinearMap.sum_apply, LinearMap.smul_apply,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [inner_fockCreation_eq]; rfl

private lemma fockToExtAlg_fockVecCreation {d : ℕ} (v : OneParticleSpace d)
    (Φ : FermionFockSpace d) :
    fockToExtAlg d (fockVecCreation v Φ) =
      ExteriorAlgebra.ι ℂ v * fockToExtAlg d Φ := by
  have hv : v = ∑ p : SpinOrbital d, v p • EuclideanSpace.basisFun (SpinOrbital d) ℂ p := by
    ext q
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, basisFun_apply_ite']
    rw [Finset.sum_eq_single q (fun x _ hx ↦ by simp [hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp
  conv_rhs => rw [hv]
  rw [map_sum, Finset.sum_mul, fockVecCreation, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, smul_mul_assoc]
  congr 1
  have hp : p = toLex ((ofLex p).1, (ofLex p).2) := by simp
  conv_rhs => rw [hp]
  exact fockToExtAlg_fockCreation d (ofLex p).1 (ofLex p).2 Φ

private lemma fockToExtAlg_fockVecAnnihilation {d : ℕ} (v : OneParticleSpace d)
    (Φ : FermionFockSpace d) :
    fockToExtAlg d (fockVecAnnihilation v Φ) =
      CliffordAlgebra.contractLeft (Q := (0 : QuadraticForm ℂ (OneParticleSpace d)))
        (innerSL ℂ v).toLinearMap (fockToExtAlg d Φ) := by
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  have hd : (innerSL ℂ v).toLinearMap = ∑ p : SpinOrbital d, star (v p) • b1.coord p := by
    refine b1.ext fun q ↦ ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.smul_apply, smul_eq_mul, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    change innerSL ℂ v (b1 q) = star (v q)
    rw [innerSL_apply_apply, OrthonormalBasis.coe_toBasis, PiLp.inner_apply]
    simp only [RCLike.inner_apply, basisFun_apply_ite', ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ _) h]
    rfl
  rw [hd, map_sum, LinearMap.sum_apply, fockVecAnnihilation, LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply]
  congr 1
  have hp : p = toLex ((ofLex p).1, (ofLex p).2) := by simp
  conv_rhs => rw [hp]
  exact fockToExtAlg_fockAnnihilation d (ofLex p).1 (ofLex p).2 Φ

private lemma uOrbFockLin_fockVecCreation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (v : OneParticleSpace d) (Φ : FermionFockSpace d) :
    uOrbFockLin U (fockVecCreation v Φ) =
      fockVecCreation (uOrbSpin U v) (uOrbFockLin U Φ) := by
  apply (fockToExtAlg d).injective
  rw [fockToExtAlg_uOrbFockLin, fockToExtAlg_fockVecCreation, map_mul,
    ExteriorAlgebra.map_apply_ι, fockToExtAlg_fockVecCreation, fockToExtAlg_uOrbFockLin]
  rfl

private lemma uOrbFockLin_fockVecAnnihilation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (v : OneParticleSpace d) (Φ : FermionFockSpace d) :
    uOrbFockLin U (fockVecAnnihilation v Φ) =
      fockVecAnnihilation (uOrbSpin U v) (uOrbFockLin U Φ) := by
  apply (fockToExtAlg d).injective
  rw [fockToExtAlg_uOrbFockLin, fockToExtAlg_fockVecAnnihilation, fockToExtAlg_fockVecAnnihilation]
  have hcomp : (innerSL ℂ (uOrbSpin U v)).toLinearMap ∘ₗ (uOrbSpin U).toLinearMap =
      (innerSL ℂ v).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_
    change ⟪uOrbSpin U v, uOrbSpin U x⟫_ℂ = ⟪v, x⟫_ℂ
    exact (uOrbSpin U).inner_map_map v x
  have hcon := ExteriorAlgebra.contractLeft_map (uOrbSpin U).toLinearMap
    (innerSL ℂ (uOrbSpin U v)).toLinearMap (fockToExtAlg d Φ)
  rw [hcomp] at hcon
  rw [← hcon, fockToExtAlg_uOrbFockLin]

/-- `uOrbFockLin U` has adjoint `uOrbFockLin U⁻¹`. -/
theorem inner_uOrbFockLin_eq {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (Φ Ψ : FermionFockSpace d) :
    ⟪uOrbFockLin U Φ, Ψ⟫_ℂ = ⟪Φ, uOrbFockLin U⁻¹ Ψ⟫_ℂ := by
  let b1 := (EuclideanSpace.basisFun (SpinOrbital d) ℂ).toBasis
  let P : ExteriorAlgebra ℂ (OneParticleSpace d) → Prop := fun x ↦
    ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (Ψ : FermionFockSpace d),
      ⟪uOrbFockLin U ((fockToExtAlg d).symm x), Ψ⟫_ℂ =
        ⟪(fockToExtAlg d).symm x, uOrbFockLin U⁻¹ Ψ⟫_ℂ
  have hP_add : ∀ x y, P x → P y → P (x + y) := fun x y hx hy U Ψ ↦ by
    simp only [map_add, inner_add_left, hx U Ψ, hy U Ψ]
  have hP_smul : ∀ (c : ℂ) x, P x → P (c • x) := fun c x hx U Ψ ↦ by
    simp only [map_smul, inner_smul_left, hx U Ψ]
  have hP_basis : ∀ s : Finset (SpinOrbital d), P (b1.ExteriorAlgebra s) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro V Ψ
      have hemb1 : (fockToExtAlg d).symm (b1.ExteriorAlgebra ∅) =
          EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ ∅ := by
        rw [← fockToExtAlg_basisFun, LinearEquiv.symm_apply_apply]
      have hfix : uOrbFockLin V (EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ ∅) =
          EuclideanSpace.basisFun (Finset (SpinOrbital d)) ℂ ∅ := by
        apply (fockToExtAlg d).injective
        have hb : b1.ExteriorAlgebra ∅ = 1 := by
          rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]; simp
        rw [fockToExtAlg_uOrbFockLin, fockToExtAlg_basisFun, hb, map_one, ← hb,
          ← fockToExtAlg_basisFun]
      rw [hemb1, hfix]
      simp only [PiLp.inner_apply, RCLike.inner_apply, basisFun_apply_ite']
      have hsum (Φ' : FermionFockSpace d) :
          ∑ x : Finset (SpinOrbital d), Φ' x * conj (if ∅ = x then (1 : ℂ) else 0) = Φ' ∅ := by
        rw [Finset.sum_eq_single ∅ (fun x _ hx ↦ by simp [Ne.symm hx])
          (fun h ↦ absurd (Finset.mem_univ _) h)]
        simp
      rw [hsum Ψ, hsum (uOrbFockLin V⁻¹ Ψ), uOrbFockLin_apply, fockToExtAlg_symm_empty_apply]
      conv_lhs => rw [← (fockToExtAlg d).symm_apply_apply Ψ, fockToExtAlg_symm_empty_apply]
      have hinv : ExteriorAlgebra.algebraMapInv.comp
          (ExteriorAlgebra.map (uOrbSpin V⁻¹).toLinearMap) = ExteriorAlgebra.algebraMapInv := by
        ext v; simp
      exact (AlgHom.congr_fun hinv (fockToExtAlg d Ψ)).symm
    | @insert a s ha ih =>
      intro V Ψ
      have hmul : b1.ExteriorAlgebra (insert a s) =
          ((TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) : ℤ) : ℂ) •
            (ExteriorAlgebra.ι ℂ (b1 a) * b1.ExteriorAlgebra s) := by
        have hι := TauCeti.ExteriorAlgebra.ι_mul_basis b1 a s
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ha)] at hι
        have hinv : (TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) : ℤ) *
            (TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) : ℤ) = 1 := by
          rcases Int.units_eq_one_or (TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s))
            with h | h <;> rw [h] <;> norm_num
        calc b1.ExteriorAlgebra (insert a s)
            = ((1 : ℤ) : ℂ) • b1.ExteriorAlgebra (insert a s) := by simp
          _ = (((TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) : ℤ) *
                (TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) : ℤ) : ℤ) : ℂ) •
                b1.ExteriorAlgebra (insert a s) := by rw [hinv]
          _ = ((TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) : ℤ) : ℂ) •
                (TauCeti.ExteriorAlgebra.basisEraseSign a (insert a s) •
                  b1.ExteriorAlgebra (insert a s)) := by
              push_cast; rw [mul_smul]; rfl
          _ = _ := by rw [← hι]
      rw [hmul]
      refine hP_smul _ _ (fun V' Ψ' ↦ ?_) V Ψ
      have hcre : (fockToExtAlg d).symm (ExteriorAlgebra.ι ℂ (b1 a) * b1.ExteriorAlgebra s) =
          fockVecCreation (b1 a) ((fockToExtAlg d).symm (b1.ExteriorAlgebra s)) := by
        apply (fockToExtAlg d).injective
        rw [fockToExtAlg_fockVecCreation, LinearEquiv.apply_symm_apply,
          LinearEquiv.apply_symm_apply]
      rw [hcre, uOrbFockLin_fockVecCreation, inner_fockVecCreation,
        ih V' (fockVecAnnihilation (uOrbSpin V' (b1 a)) Ψ'),
        uOrbFockLin_fockVecAnnihilation, uOrbSpin_inv, LinearIsometryEquiv.symm_apply_apply,
        ← inner_fockVecCreation]
  have hP_all : ∀ x, P x := fun x ↦ by
    have hrep : x = ∑ s : Finset (SpinOrbital d),
        b1.ExteriorAlgebra.equivFun x s • b1.ExteriorAlgebra s := by
      conv_lhs => rw [← b1.ExteriorAlgebra.sum_repr x]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Module.Basis.equivFun_apply]
    rw [hrep]
    exact Finset.sum_induction (fun s ↦ b1.ExteriorAlgebra.equivFun x s • b1.ExteriorAlgebra s) P
      hP_add (fun V Ψ ↦ by simp) fun s _ ↦ hP_smul _ _ (hP_basis s)
  simpa using hP_all (fockToExtAlg d Φ) U Ψ

/-- Transformation of `fockAnnihilation k σ` under `uOrbFockLin U`. -/
theorem uOrbFockLin_fockAnnihilation {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (k : Fin d) (σ : Fin 2) (Φ : FermionFockSpace d) :
    uOrbFockLin U (fockAnnihilation k σ Φ) =
      ∑ i : Fin d, star (U.1 i k) • fockAnnihilation i σ (uOrbFockLin U Φ) := by
  refine ext_inner_right ℂ fun Ψ ↦ ?_
  rw [inner_uOrbFockLin_eq, inner_fockAnnihilation_eq]
  have hid : Φ = uOrbFockLin U⁻¹ (uOrbFockLin U Φ) := by
    rw [← uOrbFockLin_symm, LinearEquiv.symm_apply_apply]
  calc ⟪Φ, fockCreation k σ (uOrbFockLin U⁻¹ Ψ)⟫_ℂ
      = ⟪uOrbFockLin U⁻¹ (uOrbFockLin U Φ), fockCreation k σ (uOrbFockLin U⁻¹ Ψ)⟫_ℂ := by
        rw [← hid]
    _ = ⟪uOrbFockLin U Φ, uOrbFockLin U (fockCreation k σ (uOrbFockLin U⁻¹ Ψ))⟫_ℂ := by
        rw [inner_uOrbFockLin_eq, inv_inv]
    _ = ⟪uOrbFockLin U Φ, ∑ i : Fin d, U.1 i k •
          fockCreation i σ (uOrbFockLin U (uOrbFockLin U⁻¹ Ψ))⟫_ℂ := by
        rw [uOrbFockLin_fockCreation]
    _ = ∑ i : Fin d, U.1 i k * ⟪uOrbFockLin U Φ, fockCreation i σ Ψ⟫_ℂ := by
        have hback : uOrbFockLin U (uOrbFockLin U⁻¹ Ψ) = Ψ := by
          rw [← uOrbFockLin_symm, LinearEquiv.apply_symm_apply]
        simp_rw [hback, inner_sum, inner_smul_right]
    _ = ⟪∑ i : Fin d, star (U.1 i k) • fockAnnihilation i σ (uOrbFockLin U Φ), Ψ⟫_ℂ := by
        simp only [sum_inner, inner_smul_left, starRingEnd_apply, star_star,
          inner_fockAnnihilation_eq]

end UnitaryOrbitalLift

section FermionHilbertUnitaryLift

/-- Unitary lift of `U : Matrix.unitaryGroup (Fin d) ℂ` to `FermionHilbertSpace N d`. -/
noncomputable def uOrbLift (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    FermionHilbertSpace N d ≃ₗᵢ[ℂ] FermionHilbertSpace N d where
  toLinearEquiv :=
    ((fermionHilbertEquivExteriorPower N d).trans
      ((uOrbSpin U).toLinearEquiv.exteriorPower N)).trans
      (fermionHilbertEquivExteriorPower N d).symm
  norm_map' ψ := by
    have hcomm : fockEmbed N d ((fermionHilbertEquivExteriorPower N d).symm
        (exteriorPower.map N (uOrbSpin U).toLinearMap
          (fermionHilbertEquivExteriorPower N d ψ))) =
        uOrbFockLin U (fockEmbed N d ψ) := by
      apply (fockToExtAlg d).injective
      rw [fockToExtAlg_fockEmbed, LinearEquiv.apply_symm_apply, exteriorPower.coe_map,
        fockToExtAlg_uOrbFockLin, ← fockToExtAlg_fockEmbed]
    have hsq (φ : FermionHilbertSpace N d) : ‖fockEmbed N d φ‖ ^ 2 = ‖φ‖ ^ 2 := by
      apply Complex.ofReal_injective
      calc ((‖fockEmbed N d φ‖ ^ 2 : ℝ) : ℂ)
          = ⟪fockEmbed N d φ, fockEmbed N d φ⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        _ = ⟪φ, φ⟫_ℂ := inner_fockEmbed_fockEmbed N d φ φ
        _ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hnorm : ‖uOrbFockLin U (fockEmbed N d ψ)‖ ^ 2 = ‖fockEmbed N d ψ‖ ^ 2 := by
      apply Complex.ofReal_injective
      calc ((‖uOrbFockLin U (fockEmbed N d ψ)‖ ^ 2 : ℝ) : ℂ)
          = ⟪uOrbFockLin U (fockEmbed N d ψ), uOrbFockLin U (fockEmbed N d ψ)⟫_ℂ := by
            rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        _ = ⟪fockEmbed N d ψ, fockEmbed N d ψ⟫_ℂ := by
            rw [inner_uOrbFockLin_eq, ← uOrbFockLin_symm, LinearEquiv.symm_apply_apply]
        _ = ((‖fockEmbed N d ψ‖ ^ 2 : ℝ) : ℂ) := by
            rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
    have hsq_eq :
        ‖(fermionHilbertEquivExteriorPower N d).symm
            (exteriorPower.map N (uOrbSpin U).toLinearMap
              (fermionHilbertEquivExteriorPower N d ψ))‖ ^ 2 = ‖ψ‖ ^ 2 := by
      calc ‖(fermionHilbertEquivExteriorPower N d).symm
              (exteriorPower.map N (uOrbSpin U).toLinearMap
                (fermionHilbertEquivExteriorPower N d ψ))‖ ^ 2
          = ‖fockEmbed N d ((fermionHilbertEquivExteriorPower N d).symm
              (exteriorPower.map N (uOrbSpin U).toLinearMap
                (fermionHilbertEquivExteriorPower N d ψ)))‖ ^ 2 := (hsq _).symm
        _ = ‖uOrbFockLin U (fockEmbed N d ψ)‖ ^ 2 := by rw [hcomm]
        _ = ‖fockEmbed N d ψ‖ ^ 2 := hnorm
        _ = ‖ψ‖ ^ 2 := hsq ψ
    change ‖(fermionHilbertEquivExteriorPower N d).symm
        (((uOrbSpin U).toLinearEquiv.exteriorPower N)
          (fermionHilbertEquivExteriorPower N d ψ))‖ = ‖ψ‖
    rw [← LinearEquiv.exteriorPower_toLinearMap] at hsq_eq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq_eq

private lemma uOrbLift_apply (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (ψ : FermionHilbertSpace N d) :
    uOrbLift N d U ψ = (fermionHilbertEquivExteriorPower N d).symm
      (exteriorPower.map N (uOrbSpin U).toLinearMap
        (fermionHilbertEquivExteriorPower N d ψ)) := by
  change (fermionHilbertEquivExteriorPower N d).symm
      (((uOrbSpin U).toLinearEquiv.exteriorPower N)
        (fermionHilbertEquivExteriorPower N d ψ)) = _
  rw [← LinearEquiv.exteriorPower_toLinearMap]
  rfl

/-- `uOrbLift N d 1` is the identity isometry on `FermionHilbertSpace N d`. -/
theorem uOrbLift_one (N d : ℕ) :
    uOrbLift N d (1 : Matrix.unitaryGroup (Fin d) ℂ) = LinearIsometryEquiv.refl ℂ _ := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  have hid : (uOrbSpin (1 : Matrix.unitaryGroup (Fin d) ℂ)).toLinearMap = LinearMap.id := by
    refine LinearMap.ext fun x ↦ ?_
    change uOrbSpin 1 x = x
    rw [uOrbSpin_one, LinearIsometryEquiv.coe_refl, id_eq]
  rw [uOrbLift_apply, hid, exteriorPower.map_id, LinearMap.id_apply, LinearEquiv.symm_apply_apply]
  rfl

/-- `uOrbLift` respects unitary multiplication. -/
theorem uOrbLift_mul (N d : ℕ) (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbLift N d (U * V) = (uOrbLift N d V).trans (uOrbLift N d U) := by
  refine LinearIsometryEquiv.ext fun ψ ↦ ?_
  have hcomp : (uOrbSpin (U * V)).toLinearMap =
      (uOrbSpin U).toLinearMap ∘ₗ (uOrbSpin V).toLinearMap := by
    refine LinearMap.ext fun x ↦ ?_; simp [uOrbSpin_mul]
  rw [uOrbLift_apply, hcomp, exteriorPower.map_comp, LinearIsometryEquiv.trans_apply,
    uOrbLift_apply, uOrbLift_apply, LinearEquiv.apply_symm_apply, LinearMap.comp_apply]

/-- `uOrbLift` sends `U⁻¹` to `(uOrbLift N d U).symm`. -/
theorem uOrbLift_inv (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbLift N d U⁻¹ = (uOrbLift N d U).symm := by
  refine LinearIsometryEquiv.ext fun ψ ↦ (LinearIsometryEquiv.eq_symm_apply (uOrbLift N d U)).mpr ?_
  have h : uOrbLift N d U (uOrbLift N d U⁻¹ ψ) = (uOrbLift N d (U * U⁻¹)) ψ := by
    rw [uOrbLift_mul, LinearIsometryEquiv.trans_apply]
  rw [h, mul_inv_cancel, uOrbLift_one]; rfl

/-- `fockEmbed` intertwines `uOrbLift N d U` and `uOrbFockLin U`. -/
theorem fockEmbed_uOrbLift (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    fockEmbed N d ∘ₗ (uOrbLift N d U).toLinearMap =
      (uOrbFockLin U).toLinearMap ∘ₗ fockEmbed N d := by
  refine LinearMap.ext fun ψ ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv]
  rw [uOrbLift_apply]
  apply (fockToExtAlg d).injective
  rw [fockToExtAlg_fockEmbed, LinearEquiv.apply_symm_apply, exteriorPower.coe_map,
    fockToExtAlg_uOrbFockLin, ← fockToExtAlg_fockEmbed]

private lemma fockEmbed_oneBodyFermionOp' (N d : ℕ) (p q : SpinOrbital d) :
    fockEmbed N d ∘ₗ oneBodyFermionOp N d p q = fockCreation (ofLex p).1 (ofLex p).2 ∘ₗ
      fockAnnihilation (ofLex q).1 (ofLex q).2 ∘ₗ fockEmbed N d := by
  ext ψ s; simp only [LinearMap.comp_apply, fockEmbed_apply]
  by_cases hs : s.card = N
  · simp [hs, oneBodyFermionOp_def]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hs, fockCreation_apply, toLex_ofLex]
    split_ifs with hp
    · rw [fockAnnihilation_apply, toLex_ofLex]; split_ifs with hq
      exacts [by simp, by simp [show (insert q (s.erase p)).card ≠ N by
        rw [Finset.card_insert_of_notMem hq, Finset.card_erase_add_one hp]; exact hs]]
    · rfl

/-- Unitary conjugation of `oneBodyFermionOp` under `uOrbLift N d U`. -/
theorem uOrbLift_oneBodyFermionOp_conj (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin d) (σ τ : Fin 2) :
    (uOrbLift N d U).symm.toLinearMap ∘ₗ
        oneBodyFermionOp N d (toLex (i, σ)) (toLex (j, τ)) ∘ₗ (uOrbLift N d U).toLinearMap =
      ∑ a : Fin d, ∑ b : Fin d,
        (star (U.1 i a) * U.1 j b) • oneBodyFermionOp N d (toLex (a, σ)) (toLex (b, τ)) := by
  refine LinearMap.ext fun ψ ↦ ?_
  have hid := fockProject_comp_fockEmbed N d
  have hinj : Function.Injective (fockEmbed N d) :=
    Function.LeftInverse.injective (fun φ ↦ LinearMap.congr_fun hid φ)
  apply hinj
  have hlhs : fockEmbed N d (((uOrbLift N d U).symm.toLinearMap ∘ₗ
      oneBodyFermionOp N d (toLex (i, σ)) (toLex (j, τ)) ∘ₗ (uOrbLift N d U).toLinearMap) ψ) =
      uOrbFockLin U⁻¹
        (fockCreation i σ (fockAnnihilation j τ (uOrbFockLin U (fockEmbed N d ψ)))) := by
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ← uOrbLift_inv]
    have h1 := LinearMap.congr_fun (fockEmbed_uOrbLift N d U⁻¹)
      (oneBodyFermionOp N d (toLex (i, σ)) (toLex (j, τ)) (uOrbLift N d U ψ))
    have h2 := LinearMap.congr_fun (fockEmbed_oneBodyFermionOp' N d (toLex (i, σ)) (toLex (j, τ)))
      (uOrbLift N d U ψ)
    have h3 := LinearMap.congr_fun (fockEmbed_uOrbLift N d U) ψ
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      ofLex_toLex] at h1 h2 h3
    rw [h1, h2, h3]
  rw [hlhs, uOrbFockLin_fockCreation U⁻¹ i σ]
  simp_rw [uOrbFockLin_fockAnnihilation U⁻¹ j τ, map_sum, map_smul]
  have hback : uOrbFockLin U⁻¹ (uOrbFockLin U (fockEmbed N d ψ)) = fockEmbed N d ψ := by
    rw [← uOrbFockLin_symm, LinearEquiv.symm_apply_apply]
  have hentry1 (b : Fin d) : star ((U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 b j) = U.1 j b := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_apply, star_star]
  have hentry2 (a : Fin d) : (U⁻¹ : Matrix.unitaryGroup (Fin d) ℂ).1 a i = star (U.1 i a) := by
    rw [Matrix.UnitaryGroup.inv_val, Matrix.star_apply]
  simp only [hback, hentry1, hentry2, Finset.smul_sum]
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [LinearMap.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hfb := LinearMap.congr_fun (fockEmbed_oneBodyFermionOp' N d (toLex (a, σ)) (toLex (b, τ))) ψ
  simp only [LinearMap.comp_apply, ofLex_toLex] at hfb
  rw [LinearMap.smul_apply, map_smul, hfb, smul_smul]

/-- Unitary conjugation of orbital `U(d)` generator `E_{ij}` (`uGenOp N d i j`). -/
theorem uOrbLift_uGenOp_conj (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    (uOrbLift N d U).symm.toLinearMap ∘ₗ uGenOp N d i j ∘ₗ (uOrbLift N d U).toLinearMap =
      ∑ a : Fin d, ∑ b : Fin d, (U.1 i a * star (U.1 j b)) • uGenOp N d a b := by
  rw [uGenOp_def, LinearMap.add_comp, LinearMap.comp_add, uOrbLift_oneBodyFermionOp_conj,
    uOrbLift_oneBodyFermionOp_conj]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b ↦ (star (U.1 j a) * U.1 i b) •
        oneBodyFermionOp N d (toLex (a, 0)) (toLex (b, 0))),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun a b ↦ (star (U.1 j a) * U.1 i b) •
        oneBodyFermionOp N d (toLex (a, 1)) (toLex (b, 1)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [mul_comm (U.1 i a), ← smul_add, ← uGenOp_def]

private lemma unitary_sum_star_mul_eq_ite {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ)
    (a b : Fin d) :
    ∑ i : Fin d, star (U.1 i a) * U.1 i b = if a = b then 1 else 0 := by
  have hU := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hab := congr_fun₂ hU a b
  simpa only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply] using hab

private lemma uOrbLift_conj_sum_diag_same (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (σ τ : Fin 2) :
    (uOrbLift N d U).symm.toLinearMap ∘ₗ
        (∑ i : Fin d, oneBodyFermionOp N d (toLex (i, σ)) (toLex (i, τ))) ∘ₗ
        (uOrbLift N d U).toLinearMap =
      ∑ a : Fin d, oneBodyFermionOp N d (toLex (a, σ)) (toLex (a, τ)) := by
  have hL : ∀ (e : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
      (f : Fin d → FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d),
      e ∘ₗ (∑ i : Fin d, f i) = ∑ i : Fin d, e ∘ₗ f i := fun e f ↦ by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]
  have hR : ∀ (f : Fin d → FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d)
      (e : FermionHilbertSpace N d →ₗ[ℂ] FermionHilbertSpace N d),
      (∑ i : Fin d, f i) ∘ₗ e = ∑ i : Fin d, f i ∘ₗ e := fun f e ↦ by
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply]
  rw [hR, hL]
  simp_rw [uOrbLift_oneBodyFermionOp_conj]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, unitary_sum_star_mul_eq_ite]
  rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba])
    (fun h ↦ absurd (Finset.mem_univ a) h)]
  simp

private lemma comm_of_symm_conj_eq {V : Type*} [AddCommGroup V] [Module ℂ V]
    (e eInv T : V →ₗ[ℂ] V) (hR : e ∘ₗ eInv = LinearMap.id) (h : eInv ∘ₗ T ∘ₗ e = T) :
    e ∘ₗ T = T ∘ₗ e := by
  have hc := congrArg (e ∘ₗ ·) h
  rw [← LinearMap.comp_assoc, hR, LinearMap.id_comp] at hc
  exact hc.symm

/-- `uOrbLift N d U` commutes with `spinSzOp N d`. -/
theorem uOrbLift_comm_spinSz (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (uOrbLift N d U).toLinearMap ∘ₗ spinSzOp N d =
      spinSzOp N d ∘ₗ (uOrbLift N d U).toLinearMap := by
  refine comm_of_symm_conj_eq (uOrbLift N d U).toLinearMap (uOrbLift N d U).symm.toLinearMap
    (spinSzOp N d) (LinearMap.ext fun x ↦ by simp) ?_
  rw [spinSzOp_def, LinearMap.smul_comp, LinearMap.comp_smul, Finset.sum_sub_distrib,
    LinearMap.sub_comp, LinearMap.comp_sub, uOrbLift_conj_sum_diag_same,
    uOrbLift_conj_sum_diag_same]

/-- `uOrbLift N d U` commutes with `spinSpOp N d`. -/
theorem uOrbLift_comm_spinSp (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (uOrbLift N d U).toLinearMap ∘ₗ spinSpOp N d =
      spinSpOp N d ∘ₗ (uOrbLift N d U).toLinearMap := by
  refine comm_of_symm_conj_eq (uOrbLift N d U).toLinearMap (uOrbLift N d U).symm.toLinearMap
    (spinSpOp N d) (LinearMap.ext fun x ↦ by simp) ?_
  rw [spinSpOp_def, uOrbLift_conj_sum_diag_same]

/-- `uOrbLift N d U` commutes with `spinSmOp N d`. -/
theorem uOrbLift_comm_spinSm (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (uOrbLift N d U).toLinearMap ∘ₗ spinSmOp N d =
      spinSmOp N d ∘ₗ (uOrbLift N d U).toLinearMap := by
  refine comm_of_symm_conj_eq (uOrbLift N d U).toLinearMap (uOrbLift N d U).symm.toLinearMap
    (spinSmOp N d) (LinearMap.ext fun x ↦ by simp) ?_
  rw [spinSmOp_def, uOrbLift_conj_sum_diag_same]

/-- `uOrbLift N d U` commutes with `spinCasimirOp N d`. -/
theorem uOrbLift_comm_spinCasimir (N d : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (uOrbLift N d U).toLinearMap ∘ₗ spinCasimirOp N d =
      spinCasimirOp N d ∘ₗ (uOrbLift N d U).toLinearMap := by
  rw [spinCasimirOp_def]
  exact Sl2StarRep.IsSl2StarRep.comm_casimirOp_of_comm (uOrbLift_comm_spinSz N d U)
    (uOrbLift_comm_spinSp N d U) (uOrbLift_comm_spinSm N d U)

/-- `uOrbLift N d U` preserves every `(twoS, twoM)` spin symmetry sector. -/
theorem uOrbLift_mem_symmSector {N twoS : ℕ} {twoM : ℤ} {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℂ) {v : FermionHilbertSpace N d}
    (hv : v ∈ symmSector N twoS twoM d) :
    uOrbLift N d U v ∈ symmSector N twoS twoM d :=
  Sl2StarRep.IsSl2StarRep.mem_sector_map_of_comm (uOrbLift_comm_spinSz N d U)
    (uOrbLift_comm_spinSp N d U) (uOrbLift_comm_spinSm N d U) hv

/-- Unitary lift of `U : Matrix.unitaryGroup (Fin d) ℂ` restricted to `symmSector N twoS twoM d`. -/
noncomputable def uOrbLiftSector (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ↥(symmSector N twoS twoM d) ≃ₗᵢ[ℂ] ↥(symmSector N twoS twoM d) where
  toFun v := ⟨uOrbLift N d U v.1, uOrbLift_mem_symmSector U v.2⟩
  map_add' x y := Subtype.ext (map_add (uOrbLift N d U) x.1 y.1)
  map_smul' a v := Subtype.ext (map_smul (uOrbLift N d U) a v.1)
  invFun v := ⟨uOrbLift N d U⁻¹ v.1, uOrbLift_mem_symmSector U⁻¹ v.2⟩
  left_inv v := Subtype.ext <| by
    dsimp only; rw [uOrbLift_inv, LinearIsometryEquiv.symm_apply_apply]
  right_inv v := Subtype.ext <| by
    dsimp only; rw [uOrbLift_inv, LinearIsometryEquiv.apply_symm_apply]
  norm_map' v := (uOrbLift N d U).norm_map v.1

/-- `uOrbLiftSector` evaluates by applying `uOrbLift` in the ambient Hilbert space. -/
@[simp] theorem coe_uOrbLiftSector_apply (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (v : ↥(symmSector N twoS twoM d)) :
    (uOrbLiftSector N twoS twoM d U v : FermionHilbertSpace N d) = uOrbLift N d U v.1 := by
  rw [uOrbLiftSector]; rfl

/-- `uOrbLiftSector N twoS twoM d 1` is the identity isometry on `symmSector N twoS twoM d`. -/
theorem uOrbLiftSector_one (N twoS : ℕ) (twoM : ℤ) (d : ℕ) :
    uOrbLiftSector N twoS twoM d (1 : Matrix.unitaryGroup (Fin d) ℂ) =
      LinearIsometryEquiv.refl ℂ _ := by
  refine LinearIsometryEquiv.ext fun v ↦ Subtype.ext ?_
  simp [uOrbLift_one]

/-- `uOrbLiftSector` respects unitary multiplication. -/
theorem uOrbLiftSector_mul (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (U V : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbLiftSector N twoS twoM d (U * V) =
      (uOrbLiftSector N twoS twoM d V).trans (uOrbLiftSector N twoS twoM d U) := by
  refine LinearIsometryEquiv.ext fun v ↦ Subtype.ext ?_
  simp [uOrbLift_mul]

/-- `uOrbLiftSector` sends `U⁻¹` to `(uOrbLiftSector N twoS twoM d U).symm`. -/
theorem uOrbLiftSector_inv (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    uOrbLiftSector N twoS twoM d U⁻¹ = (uOrbLiftSector N twoS twoM d U).symm := by
  refine LinearIsometryEquiv.ext fun v ↦ Subtype.ext ?_
  change uOrbLift N d U⁻¹ v.1 = ((uOrbLiftSector N twoS twoM d U).symm v).1
  rw [uOrbLiftSector]; rfl

/-- Unitary conjugation of sector-restricted `E_{ij}` under `uOrbLiftSector`. -/
theorem uOrbLiftSector_uGenOp_restrict_conj (N twoS : ℕ) (twoM : ℤ) (d : ℕ)
    (U : Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    (uOrbLiftSector N twoS twoM d U).symm.toLinearMap ∘ₗ
        ((uGenOp N d i j).restrict fun _ hv ↦ uGenOp_mem_symmSector i j hv) ∘ₗ
        (uOrbLiftSector N twoS twoM d U).toLinearMap =
      ∑ a : Fin d, ∑ b : Fin d, (U.1 i a * star (U.1 j b)) •
        ((uGenOp N d a b).restrict fun _ hv ↦ uGenOp_mem_symmSector a b hv) := by
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  have hconj := LinearMap.congr_fun (uOrbLift_uGenOp_conj N d U i j) v.1
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
    LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul_of_tower,
    LinearMap.restrict_apply, coe_uOrbLiftSector_apply] at hconj ⊢
  rw [← uOrbLiftSector_inv, coe_uOrbLiftSector_apply, uOrbLift_inv]
  exact hconj

end FermionHilbertUnitaryLift

end Papers.arxiv_2412_01805

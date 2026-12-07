/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anar Dosi, "Taylor spectrum of a Banach
   module over the quantum plane", arXiv:2412.04824, https://arxiv.org/abs/2412.04824. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_04824.QuantumPlaneDiscreteLift
import Papers.arxiv_2412_04824.QuantumPlaneHomotopyGe
import Papers.arxiv_2412_04824.QuantumPlaneHomotopyLt
import Mathlib.Topology.Algebra.Module.Equiv.Prod

/-!
# Admissible Free Resolution and Quantum Koszul Identification (`arXiv:2412.04824`)

Assembles the three-term admissible free left `QuantumPlaneAnalytic q`-module resolution
$\mathcal{R}(\mathcal{O}_q(\mathbb{C}^2) \widehat{\otimes} X)$ for any complete Hausdorff
polynormable continuous left `QuantumPlaneAnalytic q`-module `X` ($q \neq 0$), identifies its
balanced completed tensor product with the character module $\mathbb{C}(z)$ as the quantum Koszul
complex `quantumKoszulComplex`, and proves:
- `mem_resolventSet_iff_isExact`: characterization of `resolventSet q X` via exactness of the
  quantum Koszul complex.
- `lemma_lemRESTS_sharp_module` and `lemma_lemRESTS_sharp`: the sharp form
  $\sigma(T, S) = \mathbb{C}_{xy} \setminus \mathrm{res}(T, S)$ of Lemma `lemRESTS`.
- `erratum_lemRESTS_counterexample`: standard-Lean-axioms counterexample refuting the literal
  equality $\sigma(T, S) = \mathbb{C}^2 \setminus \mathrm{res}(T, S)$ at `(1, 1)` for `(0, 0)`.
-/

public section

open Filter Topology LocallyConvex
open scoped NNReal

namespace Papers.arxiv_2412_04824

open scoped resolutionCoeff

universe u

section ResolutionAssembly

private theorem subsingleton_freeLeftModule_high {q : ℂ} {X : Type u}
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] (n : ℕ) :
    Subsingleton (FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X (n + 3))) := by
  have hid : ContinuousLinearMap.id ℂ
      (FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X (n + 3))) = 0 :=
    FreeLeftModule.continuousLinearMap_ext fun a e ↦ by
      have he : e = 0 := Subsingleton.elim e 0
      rw [he, map_zero, ContinuousLinearMap.id_apply, zero_apply]
  exact ⟨fun u v ↦ by
    have hu : u = 0 := by simpa using DFunLike.congr_fun hid u
    have hv : v = 0 := by simpa using DFunLike.congr_fun hid v
    rw [hu, hv]⟩

private noncomputable def quantumPlaneResolutionOf (q : ℂ) (hq0 : q ≠ 0) (X : Type u)
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X]
    (s0' : FreeLeftModule ℂ (QuantumPlaneAnalytic q) X →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X))
    (s1' : FreeLeftModule ℂ (QuantumPlaneAnalytic q) (X × X) →L[ℂ]
      FreeLeftModule ℂ (QuantumPlaneAnalytic q) X)
    (hh0 : (resD0 q X).comp s0' + (resS0 q X).comp (resEps q X) = ContinuousLinearMap.id ℂ _)
    (hh1 : (resD1 q X).comp s1' + s0'.comp (resD0 q X) = ContinuousLinearMap.id ℂ _)
    (hh2 : s1'.comp (resD1 q X) = ContinuousLinearMap.id ℂ _) :
    AdmissibleFreeResolution (𝕜 := ℂ) (A := QuantumPlaneAnalytic q) X (resolutionCoeff X) where
  d := resD q X
  d_smul := resD_smul (X := X)
  d_comp_d n := by
    match n with
    | 0 =>
      rw [resD_zero, resD_one]
      exact resD0_comp_resD1 (X := X) hq0
    | 1 => simp [resD_succ_succ]
    | _ + 2 => simp [resD_succ_succ]
  ε := resEps q X
  ε_smul := resEps_smul (X := X)
  ε_comp_d0 := by
    rw [resD_zero]
    exact resEps_comp_resD0 (X := X)
  s0 := resS0 q X
  s n :=
    match n with
    | 0 => s0'
    | 1 => s1'
    | _ + 2 => 0
  ε_comp_s0 := resEps_comp_resS0 (X := X)
  homotopy_zero := by
    rw [resD_zero]
    exact hh0
  homotopy_succ n := by
    match n with
    | 0 =>
      change (resD q X 1).comp s1' + s0'.comp (resD q X 0) = ContinuousLinearMap.id ℂ _
      rw [resD_zero, resD_one]
      exact hh1
    | 1 =>
      change (resD q X 2).comp 0 + s1'.comp (resD q X 1) = ContinuousLinearMap.id ℂ _
      rw [resD_one, ContinuousLinearMap.comp_zero, zero_add]
      exact hh2
    | k + 2 =>
      have _ := subsingleton_freeLeftModule_high (q := q) (X := X) k
      refine ContinuousLinearMap.ext fun u ↦ Subsingleton.elim _ _

/-- The three-term admissible free left `QuantumPlaneAnalytic q`-module resolution
$\mathcal{R}(\mathcal{O}_q(\mathbb{C}^2) \widehat{\otimes} X)$ of a complete Hausdorff
polynormable continuous left `QuantumPlaneAnalytic q`-module `X` (with $q \neq 0$). -/
noncomputable def quantumPlaneResolution (q : ℂ) (hq0 : q ≠ 0) (X : Type u)
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] :
    AdmissibleFreeResolution (𝕜 := ℂ) (A := QuantumPlaneAnalytic q) X (resolutionCoeff X) :=
  if h : 1 ≤ ‖q‖ then
    quantumPlaneResolutionOf q hq0 X (resS0Case1 (X := X) h) (resS1Case1 (X := X) h)
      (homotopy0_case1 (X := X) h) (homotopy1_case1 (X := X) hq0 h)
      (homotopy2_case1 (X := X) hq0 h)
  else
    quantumPlaneResolutionOf q hq0 X
      (resS0Case2 (X := X) hq0 (not_le.mp h)) (resS1Case2 (X := X) hq0 (not_le.mp h))
      (homotopy0_case2 (X := X) hq0 (not_le.mp h))
      (homotopy1_case2 (X := X) hq0 (not_le.mp h))
      (homotopy2_case2 (X := X) hq0 (not_le.mp h))

/-- The differentials of `quantumPlaneResolution` agree with `resD q X` in every degree. -/
theorem quantumPlaneResolution_d (q : ℂ) (hq0 : q ≠ 0) (X : Type u)
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
    [Module (QuantumPlaneAnalytic q) X] [IsScalarTower ℂ (QuantumPlaneAnalytic q) X]
    [ContinuousSMul (QuantumPlaneAnalytic q) X] (n : ℕ) :
    (quantumPlaneResolution q hq0 X).d n = resD q X n := by
  unfold quantumPlaneResolution
  split_ifs <;> rfl

end ResolutionAssembly

section ResolventAndCounterexamples

private noncomputable def charTensorEquiv (q : ℂ) (z : ℂ × ℂ) (hz : z ∈ cxy) (X : Type u)
    [AddCommGroup X] [Module ℂ X] [UniformSpace X] [IsUniformAddGroup X]
    [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X] [ContinuousSMul ℂ X] (n : ℕ) :
    BalancedCompletedTensor ℂ (QuantumPlaneAnalytic q)
      (ArensMichael.CharacterModule (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ))
      (FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X n)) ≃L[ℂ]
      resolutionCoeff X n := by
  let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
  let _ : ContinuousSMul (QuantumPlaneAnalytic q)ᵐᵒᵖ (ArensMichael.CharacterModule γ) :=
    ArensMichael.CharacterModule.continuousSMul_op (charAlgHom q z hz).continuous
  exact (BalancedCompletedTensor.freeLeftEquiv ℂ (QuantumPlaneAnalytic q)
      (ArensMichael.CharacterModule γ) (resolutionCoeff X n)).trans
    ((CompletedProjectiveTensor.congr (ArensMichael.CharacterModule.equiv γ)
        (ContinuousLinearEquiv.refl ℂ (resolutionCoeff X n))).trans
      (CompletedProjectiveTensor.baseLeftEquiv ℂ (resolutionCoeff X n)))

private theorem charTensorEquiv_tmul {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [T2Space X] [CompleteSpace X]
    [PolynormableSpace ℂ X] [ContinuousSMul ℂ X] (z : ℂ × ℂ) (hz : z ∈ cxy) (n : ℕ)
    (m : ArensMichael.CharacterModule (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ))
    (a : QuantumPlaneAnalytic q) (e : resolutionCoeff X n) :
    charTensorEquiv q z hz X n
      (BalancedCompletedTensor.tmul ℂ (QuantumPlaneAnalytic q) _ _ m
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X n) a e)) =
      (charAlgHom q z hz a * m.toVal) • e := by
  let _ : ContinuousSMul (QuantumPlaneAnalytic q)ᵐᵒᵖ
      (ArensMichael.CharacterModule (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)) :=
    ArensMichael.CharacterModule.continuousSMul_op (charAlgHom q z hz).continuous
  unfold charTensorEquiv
  simp only [ContinuousLinearEquiv.trans_apply, BalancedCompletedTensor.freeLeftEquiv_tmul,
    CompletedProjectiveTensor.congr_tmul, ArensMichael.CharacterModule.equiv_apply,
    ContinuousLinearEquiv.refl_apply, CompletedProjectiveTensor.baseLeftEquiv_tmul,
    ArensMichael.CharacterModule.op_smul_def_toVal]
  rfl

private theorem charTensorEquiv_symm_apply {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X]
    [UniformSpace X] [IsUniformAddGroup X] [T2Space X] [CompleteSpace X]
    [PolynormableSpace ℂ X] [ContinuousSMul ℂ X] (z : ℂ × ℂ) (hz : z ∈ cxy) (n : ℕ)
    (e : resolutionCoeff X n) :
    (charTensorEquiv q z hz X n).symm e =
      BalancedCompletedTensor.tmul ℂ (QuantumPlaneAnalytic q) _ _
        ((ArensMichael.CharacterModule.equiv
          (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)).symm 1)
        (FreeLeftModule.tmul ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X n) 1 e) := by
  let _ : ContinuousSMul (QuantumPlaneAnalytic q)ᵐᵒᵖ
      (ArensMichael.CharacterModule (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)) :=
    ArensMichael.CharacterModule.continuousSMul_op (charAlgHom q z hz).continuous
  unfold charTensorEquiv
  simp only [ContinuousLinearEquiv.symm_trans_apply,
    CompletedProjectiveTensor.baseLeftEquiv_symm_apply,
    CompletedProjectiveTensor.congr_symm_apply, CompletedProjectiveTensor.map_tmul,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_symm,
    ContinuousLinearEquiv.refl_apply, BalancedCompletedTensor.freeLeftEquiv_symm_tmul,
    FreeLeftModule.unitCLM_apply]

variable {q : ℂ} {X : Type u} [AddCommGroup X] [Module ℂ X] [UniformSpace X]
  [IsUniformAddGroup X] [T2Space X] [CompleteSpace X] [PolynormableSpace ℂ X]
  [ContinuousSMul ℂ X] [Module (QuantumPlaneAnalytic q) X]
  [IsScalarTower ℂ (QuantumPlaneAnalytic q) X] [ContinuousSMul (QuantumPlaneAnalytic q) X]

private theorem charTensor_comm0 (hq0 : q ≠ 0) (z : ℂ × ℂ) (hz : z ∈ cxy) :
    let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
    let C := tensorComplex (ArensMichael.CharacterModule γ)
      (quantumPlaneResolution q hq0 X).toAModuleChainComplex
    let K := quantumKoszulComplex q (leftOpX q X) (leftOpY q X)
      (leftOpX_comp_leftOpY q X) hq0 ⟨z, hz⟩
    (charTensorEquiv q z hz X 0).toContinuousLinearMap.comp (C.d 0) =
      K.d1.comp (charTensorEquiv q z hz X 1).toContinuousLinearMap := by
  let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
  let C := tensorComplex (ArensMichael.CharacterModule γ)
    (quantumPlaneResolution q hq0 X).toAModuleChainComplex
  let K := quantumKoszulComplex q (leftOpX q X) (leftOpY q X)
    (leftOpX_comp_leftOpY q X) hq0 ⟨z, hz⟩
  refine ContinuousLinearMap.ext fun u ↦ ?_
  obtain ⟨⟨ξ, η⟩, rfl⟩ := (charTensorEquiv q z hz X 1).symm.surjective u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [charTensorEquiv_symm_apply]
  change charTensorEquiv q z hz X 0 (C.d 0 _) = _
  rw [tensorComplex_d_tmul]
  have hd0 : (quantumPlaneResolution q hq0 X).toAModuleChainComplex.d 0 = resD q X 0 :=
    (AdmissibleFreeResolution.toAModuleChainComplex_d _ 0).trans
      (quantumPlaneResolution_d q hq0 X 0)
  rw [hd0, resD_zero]
  have hm1 : ((ArensMichael.CharacterModule.equiv γ).symm (1 : ℂ)).toVal = 1 := by
    rw [← ArensMichael.CharacterModule.equiv_apply]
    exact (ArensMichael.CharacterModule.equiv γ).apply_symm_apply 1
  rw [resD0_tmul, BalancedCompletedTensor.tmul_add_right,
    BalancedCompletedTensor.tmul_sub_right, BalancedCompletedTensor.tmul_sub_right,
    map_add, map_sub, map_sub, charTensorEquiv_tmul, charTensorEquiv_tmul,
    charTensorEquiv_tmul, charTensorEquiv_tmul, hm1, one_mul, one_mul, map_one,
    charAlgHom_xHat, charAlgHom_yHat, quantumKoszulComplex_d1]
  simp

private theorem charTensor_comm1 (hq0 : q ≠ 0) (z : ℂ × ℂ) (hz : z ∈ cxy) :
    let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
    let C := tensorComplex (ArensMichael.CharacterModule γ)
      (quantumPlaneResolution q hq0 X).toAModuleChainComplex
    let K := quantumKoszulComplex q (leftOpX q X) (leftOpY q X)
      (leftOpX_comp_leftOpY q X) hq0 ⟨z, hz⟩
    (charTensorEquiv q z hz X 1).toContinuousLinearMap.comp (C.d 1) =
      K.d0.comp (charTensorEquiv q z hz X 2).toContinuousLinearMap := by
  let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
  let C := tensorComplex (ArensMichael.CharacterModule γ)
    (quantumPlaneResolution q hq0 X).toAModuleChainComplex
  let K := quantumKoszulComplex q (leftOpX q X) (leftOpY q X)
    (leftOpX_comp_leftOpY q X) hq0 ⟨z, hz⟩
  refine ContinuousLinearMap.ext fun u ↦ ?_
  obtain ⟨ξ, rfl⟩ := (charTensorEquiv q z hz X 2).symm.surjective u
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [charTensorEquiv_symm_apply]
  change charTensorEquiv q z hz X 1 (C.d 1 _) = _
  rw [tensorComplex_d_tmul]
  have hd1 : (quantumPlaneResolution q hq0 X).toAModuleChainComplex.d 1 = resD q X 1 :=
    (AdmissibleFreeResolution.toAModuleChainComplex_d _ 1).trans
      (quantumPlaneResolution_d q hq0 X 1)
  rw [hd1, resD_one]
  have hm1 : ((ArensMichael.CharacterModule.equiv γ).symm (1 : ℂ)).toVal = 1 := by
    rw [← ArensMichael.CharacterModule.equiv_apply]
    exact (ArensMichael.CharacterModule.equiv γ).apply_symm_apply 1
  rw [resD1_tmul, BalancedCompletedTensor.tmul_add_right,
    BalancedCompletedTensor.tmul_sub_right, BalancedCompletedTensor.tmul_sub_right,
    BalancedCompletedTensor.tmul_smul_right, BalancedCompletedTensor.tmul_smul_right,
    map_add, map_sub, map_sub, map_smul, map_smul,
    charTensorEquiv_tmul, charTensorEquiv_tmul, charTensorEquiv_tmul, charTensorEquiv_tmul,
    hm1, one_mul, one_mul, map_one, charAlgHom_xHat, charAlgHom_yHat, quantumKoszulComplex_d0]
  ext <;> simp [smul_smul]

private theorem isExact_iff_homology_subsingleton
    {P : ℕ → Type*} [∀ n, AddCommGroup (P n)] [∀ n, Module ℂ (P n)] [∀ n, TopologicalSpace (P n)]
    {X0 X1 X2 : Type*}
    [AddCommGroup X0] [Module ℂ X0] [TopologicalSpace X0]
    [AddCommGroup X1] [Module ℂ X1] [TopologicalSpace X1]
    [AddCommGroup X2] [Module ℂ X2] [TopologicalSpace X2]
    (C : LCChainComplex ℂ P) (K : BanachComplex.ThreeTermComplex ℂ X2 X1 X0)
    (e0 : P 0 ≃L[ℂ] X0) (e1 : P 1 ≃L[ℂ] X1) (e2 : P 2 ≃L[ℂ] X2)
    (hcomm0 : ∀ u, e0 (C.d 0 u) = K.d1 (e1 u))
    (hcomm1 : ∀ w, e1 (C.d 1 w) = K.d0 (e2 w))
    (hCd2 : C.d 2 = 0) :
    (Subsingleton (C.H 0) ∧ Subsingleton (C.H 1) ∧ Subsingleton (C.H 2)) ↔ K.IsExact := by
  have hH0 : Subsingleton (C.H 0) ↔ Function.Surjective K.d1 := by
    rw [LCChainComplex.H_zero, Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top]
    constructor
    · intro hsurj y
      obtain ⟨u, hu⟩ := hsurj (e0.symm y)
      refine ⟨e1 u, ?_⟩
      rw [← hcomm0 u]
      have hu' : C.d 0 u = e0.symm y := hu
      rw [hu', e0.apply_symm_apply]
    · intro hsurj v
      obtain ⟨p, hp⟩ := hsurj (e0 v)
      refine ⟨e1.symm p, ?_⟩
      change C.d 0 (e1.symm p) = v
      apply e0.injective
      rw [hcomm0 (e1.symm p), e1.apply_symm_apply]
      exact hp
  have hH1 : Subsingleton (C.H 1) ↔
      LinearMap.range K.d0.toLinearMap = LinearMap.ker K.d1.toLinearMap := by
    rw [LCChainComplex.H_succ, Submodule.Quotient.subsingleton_iff]
    constructor
    · intro htop
      refine le_antisymm K.range_d0_le_ker_d1 fun p hp ↦ ?_
      have hu_ker : e1.symm p ∈ LinearMap.ker (C.d 0).toLinearMap := by
        rw [LinearMap.mem_ker]
        change C.d 0 (e1.symm p) = 0
        apply e0.injective
        rw [map_zero, hcomm0 (e1.symm p), e1.apply_symm_apply]
        exact hp
      have hmem : (⟨e1.symm p, hu_ker⟩ : LinearMap.ker (C.d 0).toLinearMap) ∈
          (LinearMap.range (C.d 1).toLinearMap).comap
            (LinearMap.ker (C.d 0).toLinearMap).subtype := by
        rw [htop]; trivial
      obtain ⟨w, hw⟩ := hmem
      refine ⟨e2 w, ?_⟩
      change K.d0 (e2 w) = p
      have hw' : C.d 1 w = e1.symm p := hw
      rw [← hcomm1 w, hw', e1.apply_symm_apply]
    · intro hEq
      rw [eq_top_iff]
      rintro ⟨u, hu⟩ _
      have hp_ker : e1 u ∈ LinearMap.ker K.d1.toLinearMap := by
        rw [LinearMap.mem_ker]
        change K.d1 (e1 u) = 0
        have hu' : C.d 0 u = 0 := hu
        rw [← hcomm0 u, hu', map_zero]
      rw [← hEq] at hp_ker
      obtain ⟨ξ, hξ⟩ := hp_ker
      refine ⟨e2.symm ξ, ?_⟩
      change C.d 1 (e2.symm ξ) = u
      apply e1.injective
      rw [hcomm1 (e2.symm ξ), e2.apply_symm_apply]
      exact hξ
  have hH2 : Subsingleton (C.H 2) ↔ Function.Injective K.d0 := by
    rw [LCChainComplex.H_succ, Submodule.Quotient.subsingleton_iff]
    have hrange0 : LinearMap.range (C.d 2).toLinearMap = ⊥ := by
      rw [hCd2]; simp
    constructor
    · intro htop ξ₁ ξ₂ hEq
      have hsub : K.d0 (ξ₁ - ξ₂) = 0 := by rw [map_sub, hEq, sub_self]
      have hu_ker : e2.symm (ξ₁ - ξ₂) ∈ LinearMap.ker (C.d 1).toLinearMap := by
        rw [LinearMap.mem_ker]
        change C.d 1 (e2.symm (ξ₁ - ξ₂)) = 0
        apply e1.injective
        rw [map_zero, hcomm1 (e2.symm (ξ₁ - ξ₂)), e2.apply_symm_apply]
        exact hsub
      have hmem : (⟨e2.symm (ξ₁ - ξ₂), hu_ker⟩ : LinearMap.ker (C.d 1).toLinearMap) ∈
          (LinearMap.range (C.d 2).toLinearMap).comap
            (LinearMap.ker (C.d 1).toLinearMap).subtype := by
        rw [htop]; trivial
      rw [hrange0] at hmem
      have h0 : e2.symm (ξ₁ - ξ₂) = 0 := hmem
      have h1 : ξ₁ - ξ₂ = 0 := by
        have h2 := congrArg e2 h0
        rwa [e2.apply_symm_apply, map_zero] at h2
      exact sub_eq_zero.mp h1
    · intro hinj
      rw [eq_top_iff]
      rintro ⟨u, hu⟩ _
      rw [hrange0]
      change u = 0
      apply e2.injective
      apply hinj
      have hu' : C.d 1 u = 0 := hu
      rw [← hcomm1 u, hu', map_zero, map_zero, map_zero]
  rw [BanachComplex.ThreeTermComplex.isExact_def, hH0, hH1, hH2]
  tauto

/-- Characterization of the resolvent set `resolventSet q X` in terms of exactness of the
quantum Koszul complex `quantumKoszulComplex`. -/
theorem mem_resolventSet_iff_isExact (hq0 : q ≠ 0) (z : ℂ × ℂ) :
    z ∈ resolventSet q X ↔
      ∃ hz : z ∈ cxy,
        (quantumKoszulComplex q (leftOpX q X) (leftOpY q X)
          (leftOpX_comp_leftOpY q X) hq0 ⟨z, hz⟩).IsExact := by
  rw [mem_resolventSet_iff]
  refine exists_congr fun hz ↦ ?_
  let γ := (charAlgHom q z hz : QuantumPlaneAnalytic q →ₐ[ℂ] ℂ)
  let _ : ContinuousSMul (QuantumPlaneAnalytic q)ᵐᵒᵖ (ArensMichael.CharacterModule γ) :=
    ArensMichael.CharacterModule.continuousSMul_op (charAlgHom q z hz).continuous
  let R := quantumPlaneResolution q hq0 X
  let C := tensorComplex (ArensMichael.CharacterModule γ) R.toAModuleChainComplex
  let K := quantumKoszulComplex q (leftOpX q X) (leftOpY q X)
    (leftOpX_comp_leftOpY q X) hq0 ⟨z, hz⟩
  have htor : ∀ k : ℕ,
      Subsingleton (tor ℂ (QuantumPlaneAnalytic q) (ArensMichael.CharacterModule γ) X k) ↔
      Subsingleton (C.H k) := fun k ↦
    (torEquivOfAdmissibleFree (ArensMichael.CharacterModule γ) R k).toEquiv.subsingleton_congr
  have hCd2 : C.d 2 = 0 := by
    refine BalancedCompletedTensor.continuousLinearMap_ext fun m u ↦ ?_
    change C.d 2 (BalancedCompletedTensor.tmul ℂ (QuantumPlaneAnalytic q) _ _ m u) = 0
    rw [tensorComplex_d_tmul]
    have hd2 : R.toAModuleChainComplex.d 2 = resD q X (0 + 2) :=
      (AdmissibleFreeResolution.toAModuleChainComplex_d _ 2).trans
        (quantumPlaneResolution_d q hq0 X 2)
    rw [hd2, resD_succ_succ]
    simp
  have hlow := isExact_iff_homology_subsingleton C K
    (charTensorEquiv q z hz X 0) (charTensorEquiv q z hz X 1) (charTensorEquiv q z hz X 2)
    (fun u ↦ DFunLike.congr_fun (charTensor_comm0 hq0 z hz) u)
    (fun w ↦ DFunLike.congr_fun (charTensor_comm1 hq0 z hz) w)
    hCd2
  have hHhigh : ∀ k : ℕ, Subsingleton (C.H (k + 3)) := fun k ↦ by
    have hP : Subsingleton (BalancedCompletedTensor ℂ (QuantumPlaneAnalytic q)
        (ArensMichael.CharacterModule γ)
        (FreeLeftModule ℂ (QuantumPlaneAnalytic q) (resolutionCoeff X (k + 3)))) :=
      (charTensorEquiv q z hz X (k + 3)).toEquiv.subsingleton_congr.mpr
        (resolutionCoeff.instSubsingletonHigh k)
    rw [LCChainComplex.H_succ, Submodule.Quotient.subsingleton_iff, eq_top_iff]
    rintro ⟨x, _⟩ _
    have hx0 : x = 0 := Subsingleton.elim x 0
    subst hx0
    exact Submodule.zero_mem _
  rw [← hlow]
  constructor
  · intro hall
    exact ⟨(htor 0).mp (hall 0), (htor 1).mp (hall 1), (htor 2).mp (hall 2)⟩
  · rintro ⟨h0, h1, h2⟩ k
    rw [htor k]
    match k with
    | 0 => exact h0
    | 1 => exact h1
    | 2 => exact h2
    | k + 3 => exact hHhigh k

/-- Sharp form of Lemma `lemRESTS` for an arbitrary complete Hausdorff polynormable continuous
left `QuantumPlaneAnalytic q`-module `X` (with $q \neq 0$):
$\sigma(L_x, L_y) = \mathbb{C}_{xy} \setminus \mathrm{res}(X)$. -/
theorem lemma_lemRESTS_sharp_module (hq0 : q ≠ 0) :
    jointSpectrum q (leftOpX q X) (leftOpY q X) (leftOpX_comp_leftOpY q X) hq0 =
      cxy \ resolventSet q X := by
  ext z
  rw [mem_jointSpectrum_iff, Set.mem_sdiff, mem_resolventSet_iff_isExact hq0]
  constructor
  · rintro ⟨hz, hnot⟩
    exact ⟨hz, fun ⟨_, hex⟩ ↦ hnot hex⟩
  · rintro ⟨hz, hnot⟩
    exact ⟨hz, fun hex ↦ hnot ⟨hz, hex⟩⟩

/-- Sharp form of Lemma `lemRESTS` for a Banach-space operator pair `(T, S)` with
`T ∘ S = q⁻¹ • S ∘ T` ($q \neq 0$):
$\sigma(T, S) = \mathbb{C}_{xy} \setminus \mathrm{res}(T, S)$. -/
theorem lemma_lemRESTS_sharp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {q : ℂ} (hq0 : q ≠ 0) (T S : E →L[ℂ] E)
    (hTS : T.comp S = q⁻¹ • S.comp T) :
    jointSpectrum q T S hTS hq0 = cxy \ resolventSet q (QuantumPlaneModuleOfPair T S hTS) := by
  let M := QuantumPlaneModuleOfPair T S hTS
  let e : M ≃L[ℂ] E := QuantumPlaneModuleOfPair.linearIsometryEquiv.toContinuousLinearEquiv
  have hiso : ∀ γ : cxy,
      BanachComplex.ThreeTermComplexIso
        (quantumKoszulComplex q (leftOpX q M) (leftOpY q M) (leftOpX_comp_leftOpY q M) hq0 γ)
        (quantumKoszulComplex q T S hTS hq0 γ) := fun γ ↦
    { e0 := e
      e1 := e.prodCongr e
      e2 := e
      comm0 := by
        ext x
        · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.prodCongr_apply, quantumKoszulComplex_d0, e, M,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            QuantumPlaneModuleOfPair.linearIsometryEquiv_apply,
            QuantumPlaneModuleOfPair.toVal_sub, QuantumPlaneModuleOfPair.toVal_smul,
            QuantumPlaneModuleOfPair.leftOpY_toVal]
        · simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
            ContinuousLinearEquiv.prodCongr_apply, quantumKoszulComplex_d0, e, M,
            LinearIsometryEquiv.coe_toContinuousLinearEquiv,
            QuantumPlaneModuleOfPair.linearIsometryEquiv_apply,
            QuantumPlaneModuleOfPair.toVal_sub, QuantumPlaneModuleOfPair.toVal_smul,
            QuantumPlaneModuleOfPair.leftOpX_toVal]
      comm1 := ContinuousLinearMap.ext fun ⟨x, y⟩ ↦ by
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
          ContinuousLinearEquiv.prodCongr_apply, quantumKoszulComplex_d1, e, M,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv,
          QuantumPlaneModuleOfPair.linearIsometryEquiv_apply,
          QuantumPlaneModuleOfPair.toVal_add, QuantumPlaneModuleOfPair.toVal_sub,
          QuantumPlaneModuleOfPair.toVal_smul,
          QuantumPlaneModuleOfPair.leftOpX_toVal, QuantumPlaneModuleOfPair.leftOpY_toVal] }
  have hspec : jointSpectrum q (leftOpX q M) (leftOpY q M) (leftOpX_comp_leftOpY q M) hq0 =
      jointSpectrum q T S hTS hq0 := by
    ext z
    simp only [mem_jointSpectrum_iff]
    exact exists_congr fun hz ↦ not_congr (hiso ⟨z, hz⟩).isExact_iff
  rw [← hspec]
  exact lemma_lemRESTS_sharp_module (X := M) hq0

/-- Counterexample to the literal statement
$\sigma(T, S) = \mathbb{C}^2 \setminus \mathrm{res}(T, S)$ in Lemma `lemRESTS` (`main.tex:583`):
for the zero operator pair `(0, 0)` on `ℂ` (for any $q \neq 0$), the point `(1, 1) ∉ cxy` lies in
$\mathbb{C}^2 \setminus \mathrm{res}(0, 0)$ but not in $\sigma(0, 0) \subseteq \mathbb{C}_{xy}$. -/
theorem erratum_lemRESTS_counterexample {q : ℂ} (hq0 : q ≠ 0) :
    let hTS : (0 : ℂ →L[ℂ] ℂ).comp 0 = q⁻¹ • (0 : ℂ →L[ℂ] ℂ).comp 0 := by simp
    ((1 : ℂ), (1 : ℂ)) ∈
        (Set.univ \ resolventSet q (QuantumPlaneModuleOfPair (0 : ℂ →L[ℂ] ℂ) 0 hTS)) \
          jointSpectrum q (0 : ℂ →L[ℂ] ℂ) 0 hTS hq0 ∧
      jointSpectrum q (0 : ℂ →L[ℂ] ℂ) 0 hTS hq0 ≠
        Set.univ \ resolventSet q (QuantumPlaneModuleOfPair (0 : ℂ →L[ℂ] ℂ) 0 hTS) := by
  intro hTS
  have h11 : ((1 : ℂ), (1 : ℂ)) ∉ cxy := by
    simp [mem_cxy_iff]
  have hnot_res : ((1 : ℂ), (1 : ℂ)) ∉
      resolventSet q (QuantumPlaneModuleOfPair (0 : ℂ →L[ℂ] ℂ) 0 hTS) := by
    rw [mem_resolventSet_iff]
    rintro ⟨hmem, _⟩
    exact h11 hmem
  have hnot_spec : ((1 : ℂ), (1 : ℂ)) ∉ jointSpectrum q (0 : ℂ →L[ℂ] ℂ) 0 hTS hq0 :=
    fun hmem ↦ h11 (jointSpectrum_subset_cxy q (0 : ℂ →L[ℂ] ℂ) 0 hTS hq0 hmem)
  refine ⟨⟨⟨Set.mem_univ _, hnot_res⟩, hnot_spec⟩, ?_⟩
  intro hEq
  have hmem : ((1 : ℂ), (1 : ℂ)) ∈ jointSpectrum q (0 : ℂ →L[ℂ] ℂ) 0 hTS hq0 := by
    rw [hEq]
    exact ⟨Set.mem_univ _, hnot_res⟩
  exact hnot_spec hmem

end ResolventAndCounterexamples

end Papers.arxiv_2412_04824

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v3, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2408_03086.SecondOrderExpansion
public import Papers.arxiv_2408_03086.TimeDependentLindblad

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Zeroth-, First-, and Second-Order Open-System GKS Matrix Coefficients

Formalization of the coefficient calculation in Subsection 6.3 of
`GCI_8.tex` (arXiv:2408.03086) under standard Lean axioms: exact
zeroth-, first-, and second-order reduced derivatives and GKS matrices for a pure initial
environment state $\rho_E = |i_0\rangle\langle i_0|$, the eigenvalue and eigenvector structure of
$g_0$, Hermiticity of $g_1$ and $g_2$, the $(N^2 - 1) \times (N^2 - 1)$ dissipative Gram matrix
$D_{\alpha\beta}$, and positive semidefiniteness of the principal submatrix of $g_2$.
Rayleigh–Schrödinger perturbation theory, the quadratic positivity analysis, concrete single-qubit
counterexamples, mixed initial environment states, and semigroup comparisons appear in
`PerturbationPositivity`, `QuadraticPositivity`, `PauliUnitaryCounterexamples`, and
`MixedEnvAndSemigroups`.

## Main declarations

- **Zeroth-order GKS matrix**: `gksZeroOrder_eq_ite`, `gksZeroOrder_apply`,
  `isHermitian_gksZeroOrder`, `posSemidef_gksZeroOrder`, `gksZeroOrder_mulVec_deltaNone`,
  `gksZeroOrder_mulVec_of_none_eq_zero`, `gksZeroOrder_eigenvector_iff`,
  `map_eigenvalues_gksZeroOrder`, `count_eigenvalues_gksZeroOrder`.
- **First-order reduced derivatives and GKS matrix**: `reducedFirstDerivOp_eq_commutator`,
  `reducedFirstDerivOp_systemHamiltonian`, `reducedFirstDerivOp_envHamiltonian`,
  `reducedFirstDerivOp_interactionHamiltonian`, `reducedFirstDerivOp_totalHamiltonian`,
  `gksFirstOrder_totalHamiltonian_eq`, `gksFirstOrder_totalHamiltonian_apply`,
  `gksFirstOrder_some_eq_zero`, `isHermiticityPreserving_reducedFirstDerivOp`,
  `isHermitian_gksFirstOrder`.
- **Dissipative Gram matrix and second-order GKS submatrix**: `dissipativeGramMatrix`,
  `posSemidef_dissipativeGramMatrix`, `isHermitian_dissipativeGramMatrix`,
  `secondOrder_doubleComm_system`, `secondOrder_doubleComm_env_left`,
  `secondOrder_doubleComm_system_env`, `secondOrder_doubleComm_interaction_env`,
  `secondOrder_doubleComm_interaction_system`, `secondOrder_doubleComm_system_interaction`,
  `secondOrder_doubleComm_interaction_interaction`, `gksSecondOrder_totalHamiltonian_some`,
  `lindbladSubmatrix_gksSecondOrder_totalHamiltonian`,
  `posSemidef_lindbladSubmatrix_gksSecondOrder`, `isHermiticityPreserving_reducedSecondDerivOp`,
  `isHermitian_gksSecondOrder`.

## Source correspondence

Cites `GCI_8.tex`: Subsection 6.3,
 (`gksZeroOrder_eq_ite`, `posSemidef_gksZeroOrder`, `map_eigenvalues_gksZeroOrder`),
 (`reducedFirstDerivOp_systemHamiltonian`),
(`reducedFirstDerivOp_envHamiltonian`), –
(`reducedFirstDerivOp_interactionHamiltonian`),  (`gksFirstOrder_totalHamiltonian_eq`),
– (`secondOrder_doubleComm_system`), –
 (`secondOrder_doubleComm_interaction_system`),
(`secondOrder_doubleComm_system_interaction`), –
(`secondOrder_doubleComm_interaction_interaction`), and
(`gksSecondOrder_totalHamiltonian_some`, `lindbladSubmatrix_gksSecondOrder_totalHamiltonian`,
`posSemidef_lindbladSubmatrix_gksSecondOrder`).

## Formalization notes

None in the identities proved in this module; the / repair
appears in `PerturbationPositivity`, the $O(|t|^3)$ margin and strict-dissipation repair appear in
`QuadraticPositivity`, and single-qubit counterexamples appear in `PauliUnitaryCounterexamples`.
-/

public section

noncomputable section

open scoped Asymptotics ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology
  TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Exact 0th, 1st, and 2nd order reduced derivatives and GKS matrices -/

section Helpers

private lemma isSelfAdjoint_adapted_none {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) : IsSelfAdjoint (F none) := by
  rw [hF.2, IsSelfAdjoint, star_smul, star_one, Complex.star_def, Complex.conj_inv,
    Complex.conj_ofReal]

private lemma star_tensorMap {H H_E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E]
    [FiniteDimensional ℂ H_E] (A : H →ₗ[ℂ] H) (B : H_E →ₗ[ℂ] H_E) :
    star (TensorProduct.map A B) = TensorProduct.map (star A) (star B) := by
  rw [← tensorOpEquiv_tmul, ← map_star, TensorProduct.star_tmul, tensorOpEquiv_tmul]

private def leftMulLM {H : Type*} [AddCommGroup H] [Module ℂ H] (L : H →ₗ[ℂ] H) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ := L ∘ₗ ρ
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

private def rightMulLM {H : Type*} [AddCommGroup H] [Module ℂ H] (R : H →ₗ[ℂ] H) :
    (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ := ρ ∘ₗ R
  map_add' _ _ := by ext v; simp
  map_smul' _ _ := by ext v; simp

private def opCommutatorLM {M : Type*} [AddCommGroup M] [Module ℂ M] (A : M →ₗ[ℂ] M) :
    (M →ₗ[ℂ] M) →ₗ[ℂ] (M →ₗ[ℂ] M) where
  toFun ρ := opCommutator A ρ
  map_add' _ _ := by ext v; simp [opCommutator_def]; abel
  map_smul' _ _ := by ext v; simp [opCommutator_def]; module

private def negDoubleTraceLM {H H_E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E]
    [FiniteDimensional ℂ H_E] (A B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) where
  toFun ρ₀ := -partialTraceTwo (opCommutator A (opCommutator B (TensorProduct.map ρ₀ ρE)))
  map_add' _ _ := by
    simp only [opCommutator_def, TensorProduct.map_add_left, LinearMap.comp_add,
      LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp, map_add, map_sub]; abel
  map_smul' c _ := by
    simp only [opCommutator_def, TensorProduct.map_smul_left, LinearMap.comp_smul,
      LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp, map_smul, map_sub,
      RingHom.id_apply, smul_neg, smul_sub]

private lemma gksMatrix_add {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H)
    (ℰ₁ ℰ₂ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (a b : α) :
    gksMatrix F (ℰ₁ + ℰ₂) a b = gksMatrix F ℰ₁ a b + gksMatrix F ℰ₂ a b := by
  simp [gksMatrix_apply]

private lemma gksMatrix_smul {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H) (c : ℂ)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (a b : α) :
    gksMatrix F (c • ℰ) a b = c * gksMatrix F ℰ a b := by
  simp [gksMatrix_apply]

private lemma gksMatrix_zero {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H) (a b : α) :
    gksMatrix F 0 a b = 0 := by
  rw [← zero_smul ℂ (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)), gksMatrix_smul, zero_mul]

private lemma gksMatrix_neg {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H)
    (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (a b : α) :
    gksMatrix F (-ℰ) a b = -gksMatrix F ℰ a b := by
  rw [← neg_one_smul ℂ ℰ, gksMatrix_smul, neg_one_mul]

private lemma gksMatrix_sub {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H)
    (ℰ₁ ℰ₂ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (a b : α) :
    gksMatrix F (ℰ₁ - ℰ₂) a b = gksMatrix F ℰ₁ a b - gksMatrix F ℰ₂ a b := by
  rw [sub_eq_add_neg, gksMatrix_add, gksMatrix_neg, ← sub_eq_add_neg]

private lemma gksMatrix_sum {H α ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H) (s : Finset ι)
    (ℰ : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) (a b : α) :
    gksMatrix F (∑ i ∈ s, ℰ i) a b = ∑ i ∈ s, gksMatrix F (ℰ i) a b := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, gksMatrix_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, gksMatrix_add, ih, Finset.sum_insert hi]

private lemma opCommutator_tensorMap_id_right {H H_E : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup H_E] [Module ℂ H_E] (B : H_E →ₗ[ℂ] H_E) (A : H →ₗ[ℂ] H) (C : H_E →ₗ[ℂ] H_E) :
    opCommutator (TensorProduct.map (1 : H →ₗ[ℂ] H) B) (TensorProduct.map A C) =
      TensorProduct.map A (opCommutator B C) := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [opCommutator_def, TensorProduct.tmul_sub]

private lemma opCommutator_tensorMap_id_left {H H_E : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup H_E] [Module ℂ H_E] (A B : H →ₗ[ℂ] H) (C : H_E →ₗ[ℂ] H_E) :
    opCommutator (TensorProduct.map A (1 : H_E →ₗ[ℂ] H_E)) (TensorProduct.map B C) =
      TensorProduct.map (opCommutator A B) C := by
  refine TensorProduct.ext' fun x y ↦ ?_
  simp [opCommutator_def, TensorProduct.sub_tmul]

private lemma opCommutator_add_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A₁ A₂ B : M →ₗ[ℂ] M) :
    opCommutator (A₁ + A₂) B = opCommutator A₁ B + opCommutator A₂ B := by
  rw [opCommutator_def, opCommutator_def, opCommutator_def, LinearMap.add_comp, LinearMap.comp_add]
  abel

private lemma opCommutator_add_right {M : Type*} [AddCommGroup M] [Module ℂ M]
    (A B₁ B₂ : M →ₗ[ℂ] M) :
    opCommutator A (B₁ + B₂) = opCommutator A B₁ + opCommutator A B₂ := by
  rw [opCommutator_def, opCommutator_def, opCommutator_def, LinearMap.comp_add, LinearMap.add_comp]
  abel

private lemma opCommutator_sum_left {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Finset ι) (f : ι → M →ₗ[ℂ] M) (B : M →ₗ[ℂ] M) :
    opCommutator (∑ i ∈ s, f i) B = ∑ i ∈ s, opCommutator (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opCommutator_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, opCommutator_add_left, ih, Finset.sum_insert hi]

private lemma opCommutator_sum_right {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    (s : Finset ι) (A : M →ₗ[ℂ] M) (f : ι → M →ₗ[ℂ] M) :
    opCommutator A (∑ i ∈ s, f i) = ∑ i ∈ s, opCommutator A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opCommutator_def]
  | insert i s hi ih => rw [Finset.sum_insert hi, opCommutator_add_right, ih, Finset.sum_insert hi]

private lemma opCommutator_smul_left {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (A B : M →ₗ[ℂ] M) :
    opCommutator (c • A) B = c • opCommutator A B := by
  ext v; simp [opCommutator_def, smul_sub]

private lemma opCommutator_smul_right {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (A B : M →ₗ[ℂ] M) :
    opCommutator A (c • B) = c • opCommutator A B := by
  ext v; simp [opCommutator_def, smul_sub]

private lemma negDoubleTraceLM_add_left {H H_E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (A₁ A₂ B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) :
    negDoubleTraceLM (A₁ + A₂) B ρE =
      negDoubleTraceLM A₁ B ρE + negDoubleTraceLM A₂ B ρE := by
  ext ρ₀ v
  simp [negDoubleTraceLM, opCommutator_add_left]; abel

private lemma negDoubleTraceLM_add_right {H H_E : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (A B₁ B₂ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) :
    negDoubleTraceLM A (B₁ + B₂) ρE =
      negDoubleTraceLM A B₁ ρE + negDoubleTraceLM A B₂ ρE := by
  ext ρ₀ v
  simp [negDoubleTraceLM, opCommutator_add_left, opCommutator_add_right]; abel

private lemma partialTraceTwo_opCommutator_tensorMap_id {H H_E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (A : H →ₗ[ℂ] H) (Y : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
    partialTraceTwo (opCommutator (TensorProduct.map A 1) Y) =
      opCommutator A (partialTraceTwo Y) := by
  rw [opCommutator_def, map_sub, partialTraceTwo_tensorMap_id_comp,
    partialTraceTwo_comp_tensorMap_id, opCommutator_def]

private lemma partialTraceTwo_opCommutator_one_tensorMap {H H_E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (B : H_E →ₗ[ℂ] H_E) (Y : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
    partialTraceTwo (opCommutator (TensorProduct.map 1 B) Y) = 0 := by
  induction Y using forall_bipartite_of_tensorMap with
  | htmul C D =>
    have htr : (B ∘ₗ D).trace ℂ H_E = (D ∘ₗ B).trace ℂ H_E := LinearMap.trace_mul_comm ℂ B D
    rw [opCommutator_tensorMap_id_right, partialTraceTwo_tensorMap, opCommutator_def, map_sub]
    change ((B ∘ₗ D).trace ℂ H_E - (D ∘ₗ B).trace ℂ H_E) • C = 0
    rw [htr, sub_self, zero_smul]
  | hadd Y₁ Y₂ h₁ h₂ =>
    rw [opCommutator_add_right, map_add, h₁, h₂, add_zero]

private lemma gksMatrix_leftMul_some {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) (L : H →ₗ[ℂ] H)
    (α β : ι₀) :
    gksMatrix F (leftMulLM L) (some α) (some β) = 0 := by
  classical
  have : Finite (Option ι₀) := (FiniteDimensional.fintypeBasisIndex hF.1.toBasis).finite
  have : Finite ι₀ := Finite.of_injective Option.some (Option.some_injective ι₀)
  cases nonempty_fintype ι₀
  let sN : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ)
  have hsN : sN ≠ 0 := by
    have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
    dsimp [sN]
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have h1 : (1 : H →ₗ[ℂ] H) = sN • star (F none) := by
    rw [(isSelfAdjoint_adapted_none hF).star_eq, hF.2, smul_smul, mul_inv_cancel₀ hsN, one_smul]
  let G : Matrix (Option ι₀) (Option ι₀) ℂ :=
    Matrix.of fun a b ↦ if b = none then sN * hsInner (F a) L else 0
  have hG : gksMatrix F (leftMulLM L) = G := by
    rw [gksMatrix_eq_iff hF.1]
    intro ρ
    have hL : L = ∑ a : Option ι₀, hsInner (F a) L • F a := (hs_sum_repr hF.1 L).symm
    change L ∘ₗ ρ = _
    calc L ∘ₗ ρ = (∑ a : Option ι₀, hsInner (F a) L • F a) ∘ₗ ρ ∘ₗ (sN • star (F none)) := by
          rw [← hL, ← h1, Module.End.one_eq_id, LinearMap.comp_id]
      _ = ∑ a : Option ι₀, (sN * hsInner (F a) L) • (F a ∘ₗ ρ ∘ₗ star (F none)) := by
          ext v
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_smul,
            smul_smul, Finset.smul_sum, mul_comm sN]
      _ = ∑ a : Option ι₀, ∑ b : Option ι₀, G a b • (F a ∘ₗ ρ ∘ₗ star (F b)) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single none]
          · simp [G]
          · intro b _ hb; simp [G, hb]
          · intro hmem; exact False.elim (hmem (Finset.mem_univ none))
  rw [hG]
  simp [G]

private lemma gksMatrix_rightMul_some {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) (R : H →ₗ[ℂ] H)
    (α β : ι₀) :
    gksMatrix F (rightMulLM R) (some α) (some β) = 0 := by
  classical
  have : Finite (Option ι₀) := (FiniteDimensional.fintypeBasisIndex hF.1.toBasis).finite
  have : Finite ι₀ := Finite.of_injective Option.some (Option.some_injective ι₀)
  cases nonempty_fintype ι₀
  let sN : ℂ := (Real.sqrt (Module.finrank ℂ H) : ℂ)
  have hsN : sN ≠ 0 := by
    have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
    dsimp [sN]
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  have h1 : (1 : H →ₗ[ℂ] H) = sN • F none := by
    rw [hF.2, smul_smul, mul_inv_cancel₀ hsN, one_smul]
  let G : Matrix (Option ι₀) (Option ι₀) ℂ :=
    Matrix.of fun a b ↦ if a = none then sN * star (hsInner (F b) (star R)) else 0
  have hG : gksMatrix F (rightMulLM R) = G := by
    rw [gksMatrix_eq_iff hF.1]
    intro ρ
    have hR : R = ∑ b : Option ι₀, star (hsInner (F b) (star R)) • star (F b) := by
      have hsr : star R = ∑ b : Option ι₀, hsInner (F b) (star R) • F b :=
        (hs_sum_repr hF.1 (star R)).symm
      calc R = star (star R) := (star_star R).symm
        _ = star (∑ b : Option ι₀, hsInner (F b) (star R) • F b) := by rw [← hsr]
        _ = ∑ b : Option ι₀, star (hsInner (F b) (star R)) • star (F b) := by
            simp only [star_sum, star_smul]
    change ρ ∘ₗ R = _
    have hRsum : ∑ a : Option ι₀, ∑ b : Option ι₀, G a b • (F a ∘ₗ ρ ∘ₗ star (F b)) =
        ∑ b : Option ι₀, (sN * star (hsInner (F b) (star R))) • (F none ∘ₗ ρ ∘ₗ star (F b)) := by
      rw [Finset.sum_eq_single none]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp [G]
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ ↦ by simp [G, ha]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ none))
    rw [hRsum]
    calc ρ ∘ₗ R = (sN • F none) ∘ₗ ρ ∘ₗ (∑ b : Option ι₀,
            star (hsInner (F b) (star R)) • star (F b)) := by
          rw [← h1, ← hR, Module.End.one_eq_id, LinearMap.id_comp]
      _ = ∑ b : Option ι₀,
            (sN * star (hsInner (F b) (star R))) • (F none ∘ₗ ρ ∘ₗ star (F b)) := by
          ext v
          simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum,
            map_smul, smul_smul, mul_comm sN]
  rw [hG]
  simp [G]

private lemma gksMatrix_opCommutator_some {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) (X : H →ₗ[ℂ] H)
    (α β : ι₀) :
    gksMatrix F (opCommutatorLM X) (some α) (some β) = 0 := by
  have heq : opCommutatorLM X = leftMulLM X - rightMulLM X := by
    ext ρ v
    simp [opCommutatorLM, leftMulLM, rightMulLM]
  rw [heq, gksMatrix_sub, gksMatrix_leftMul_some hF X α β,
    gksMatrix_rightMul_some hF X α β, sub_zero]

private lemma gksMatrix_gksFamily {H ι₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [DecidableEq ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) (a b c d : Option ι₀) :
    gksMatrix F (gksFamily F a b) c d = if c = a ∧ d = b then 1 else 0 := by
  have : Finite (Option ι₀) := (FiniteDimensional.fintypeBasisIndex hF.1.toBasis).finite
  have : Finite ι₀ := Finite.of_injective Option.some (Option.some_injective ι₀)
  cases nonempty_fintype ι₀
  rw [gksMatrix_apply]
  simpa [Prod.ext_iff] using (isSuperHSOrthonormal_iff_ite _).mp
    (isSuperHSOrthonormalBasis_gksFamily hF.1).1 (c, d) (a, b)

private lemma gksMatrix_neg_double_opCommutator_some {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [DecidableEq ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (α₀ β₀ α β : ι₀) :
    gksMatrix F (-(opCommutatorLM (F (some α₀)) ∘ₗ opCommutatorLM (F (some β₀))))
        (some α) (some β) =
      (if α = α₀ ∧ β = β₀ then 1 else 0) + (if α = β₀ ∧ β = α₀ then 1 else 0) := by
  have heq : -(opCommutatorLM (F (some α₀)) ∘ₗ opCommutatorLM (F (some β₀))) =
      leftMulLM (-(F (some α₀) ∘ₗ F (some β₀))) + rightMulLM (-(F (some β₀) ∘ₗ F (some α₀))) +
        gksFamily F (some α₀) (some β₀) + gksFamily F (some β₀) (some α₀) := by
    ext ρ v
    simp only [opCommutatorLM, leftMulLM, rightMulLM, gksFamily_apply, opCommutator_def,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, LinearMap.comp_apply,
      LinearMap.add_apply, LinearMap.sub_apply, map_sub, map_neg, (hFsa α₀).star_eq,
      (hFsa β₀).star_eq]
    abel
  rw [heq, gksMatrix_add, gksMatrix_add, gksMatrix_add, gksMatrix_leftMul_some hF _ α β,
    gksMatrix_rightMul_some hF _ α β, zero_add, zero_add,
    gksMatrix_gksFamily hF, gksMatrix_gksFamily hF]
  simp

private lemma partialTraceTwo_opCommutator_tensorMap {H H_E : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρ₀ : H →ₗ[ℂ] H) (Z : H_E →ₗ[ℂ] H_E) :
    partialTraceTwo (opCommutator K₀ (TensorProduct.map ρ₀ Z)) =
      opCommutator (partialTraceTwo (K₀ ∘ₗ TensorProduct.map 1 Z)) ρ₀ := by
  induction K₀ using forall_bipartite_of_tensorMap with
  | htmul A B =>
    rw [← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id,
      partialTraceTwo_tensorMap, opCommutator_def]
    change partialTraceTwo (TensorProduct.map A B ∘ₗ TensorProduct.map ρ₀ Z -
      TensorProduct.map ρ₀ Z ∘ₗ TensorProduct.map A B) = _
    rw [← TensorProduct.map_comp, ← TensorProduct.map_comp, map_sub,
      partialTraceTwo_tensorMap, partialTraceTwo_tensorMap, opCommutator_def]
    have htr : (Z ∘ₗ B).trace ℂ H_E = (B ∘ₗ Z).trace ℂ H_E := LinearMap.trace_mul_comm ℂ Z B
    rw [htr]
    ext v; simp
  | hadd K₁ K₂ h₁ h₂ =>
    rw [opCommutator_add_left, map_add, h₁, h₂, LinearMap.add_comp, map_add, opCommutator_add_left]

private lemma gksMatrix_neg_double_opCommutator_linear_some {H ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (u w : ι₀ → ℂ)
    (𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    (h𝒯 : ∀ ρ₀, 𝒯 ρ₀ = -opCommutator (∑ α₀ : ι₀, u α₀ • F (some α₀))
      (opCommutator (∑ β₀ : ι₀, w β₀ • F (some β₀)) ρ₀)) (α β : ι₀) :
    gksMatrix F 𝒯 (some α) (some β) = u α * w β + u β * w α := by
  classical
  have hexp : 𝒯 = ∑ α₀ : ι₀, ∑ β₀ : ι₀, (u α₀ * w β₀) •
      (-(opCommutatorLM (F (some α₀)) ∘ₗ opCommutatorLM (F (some β₀)))) := by
    refine LinearMap.ext fun ρ₀ ↦ ?_
    rw [h𝒯 ρ₀, opCommutator_sum_left]
    simp_rw [opCommutator_sum_left, opCommutator_smul_left, opCommutator_sum_right,
      opCommutator_smul_right, Finset.smul_sum, smul_smul, ← Finset.sum_neg_distrib,
      LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply, LinearMap.comp_apply,
      opCommutatorLM, LinearMap.coe_mk, AddHom.coe_mk, smul_neg]
  rw [hexp, gksMatrix_sum]
  simp_rw [gksMatrix_sum, gksMatrix_smul, gksMatrix_neg_double_opCommutator_some hF hFsa,
    mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_eq_single α]
    · rw [Finset.sum_eq_single β]
      · simp
      · intro β₀ _ hβ₀; simp [hβ₀.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ β))
    · intro α₀ _ hα₀; exact Finset.sum_eq_zero fun β₀ _ ↦ by simp [hα₀.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
  · rw [Finset.sum_eq_single β]
    · rw [Finset.sum_eq_single α]
      · simp
      · intro α₀ _ hα₀; simp [hα₀.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ α))
    · intro β₀ _ hβ₀; exact Finset.sum_eq_zero fun α₀ _ ↦ by simp [hβ₀.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ β))

private lemma partialTraceTwo_interactionHamiltonian_comp_diag {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    [Fintype ι₀] [Fintype ιE] (F : Option ι₀ → H →ₗ[ℂ] H)
    (eE : OrthonormalBasis ιE ℂ H_E) (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    partialTraceTwo (interactionHamiltonian F eE v ∘ₗ
        TensorProduct.map (1 : H →ₗ[ℂ] H) (matrixUnitOp eE i₀ i₀)) =
      ∑ α₀ : ι₀, v α₀ (i₀, i₀) • F (some α₀) := by
  classical
  have hmul : interactionHamiltonian F eE v ∘ₗ
        TensorProduct.map (1 : H →ₗ[ℂ] H) (matrixUnitOp eE i₀ i₀) =
      ∑ α₀ : ι₀, ∑ p : ιE × ιE, v α₀ p •
        (TensorProduct.map (F (some α₀)) (envBasis eE p) ∘ₗ
          TensorProduct.map (1 : H →ₗ[ℂ] H) (matrixUnitOp eE i₀ i₀)) := by
    rw [interactionHamiltonian_def]
    refine LinearMap.ext fun x ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [hmul, map_sum]
  refine Finset.sum_congr rfl fun α₀ _ ↦ ?_
  rw [map_sum]
  simp_rw [map_smul, ← TensorProduct.map_comp, Module.End.one_eq_id, LinearMap.comp_id,
    partialTraceTwo_tensorMap, trace_envBasis_comp_rhoE]
  rw [Finset.sum_eq_single (i₀, i₀)]
  · simp
  · intro p _ hp; simp [hp]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ (i₀, i₀)))

end Helpers

section ZerothOrder
variable {H ι₀ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

/-- Explicit matrix entries of the zeroth-order GKS matrix `gksZeroOrder F` in an adapted
Hilbert–Schmidt orthonormal basis: $g_0^{00} = N$ and all other entries vanish. -/
theorem gksZeroOrder_eq_ite {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F) :
    gksZeroOrder F =
      Matrix.of fun a b : Option ι₀ ↦
        match a, b with
        | none, none => (Module.finrank ℂ H : ℂ)
        | _, _ => 0 := by
  have : Finite (Option ι₀) := (FiniteDimensional.fintypeBasisIndex hF.1.toBasis).finite
  have : Finite ι₀ := Finite.of_injective Option.some (Option.some_injective ι₀)
  cases nonempty_fintype ι₀
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hN0 : (Module.finrank ℂ H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [gksZeroOrder_def, gksMatrix_eq_iff hF.1]
  intro X
  have hsq : ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) *
      ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) = (Module.finrank ℂ H : ℂ)⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [Fintype.sum_option]
  simp only [Fintype.sum_option, Matrix.of_apply, zero_smul, Finset.sum_const_zero, add_zero]
  rw [LinearMap.id_apply, (isSelfAdjoint_adapted_none hF).star_eq, hF.2]
  ext v
  simp only [LinearMap.smul_apply, LinearMap.comp_apply, Module.End.one_eq_id,
    LinearMap.id_apply, map_smul, smul_smul, hsq, mul_inv_cancel₀ hN0, one_smul]

/-- Entrywise formula for `gksZeroOrder F` in an adapted basis. -/
theorem gksZeroOrder_apply {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (a b : Option ι₀) :
    gksZeroOrder F a b = if a = none ∧ b = none then (Module.finrank ℂ H : ℂ) else 0 := by
  rw [gksZeroOrder_eq_ite hF, Matrix.of_apply]
  cases a <;> cases b <;> simp

/-- `gksZeroOrder F` is Hermitian in an adapted basis. -/
theorem isHermitian_gksZeroOrder {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) : (gksZeroOrder F).IsHermitian := by
  ext a b
  rw [gksZeroOrder_eq_ite hF]
  cases a <;> cases b <;> simp

/-- `gksZeroOrder F` is positive semidefinite in an adapted basis. -/
theorem posSemidef_gksZeroOrder {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) : (gksZeroOrder F).PosSemidef := by
  classical
  have hdiag : gksZeroOrder F =
      Matrix.diagonal (fun a : Option ι₀ ↦
        match a with | none => (Module.finrank ℂ H : ℂ) | some _ => 0) := by
    ext a b
    rw [gksZeroOrder_eq_ite hF, Matrix.of_apply]
    cases a with
    | none => cases b <;> simp
    | some x => cases b with
      | none => simp
      | some y => by_cases hxy : x = y <;> simp [hxy]
  rw [hdiag]
  exact Matrix.PosSemidef.diagonal fun a ↦ by
    cases a
    · simp
    · exact le_rfl

/-- The zeroth basis vector $\delta_0$ is an eigenvector of `gksZeroOrder F` with eigenvalue
$N = \dim \mathcal{H}$. -/
theorem gksZeroOrder_mulVec_deltaNone [Fintype ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) :
    let δ₀ : Option ι₀ → ℂ := fun a ↦ match a with | none => 1 | some _ => 0
    gksZeroOrder F *ᵥ δ₀ = (Module.finrank ℂ H : ℂ) • δ₀ := by
  intro δ₀
  ext a
  rw [gksZeroOrder_eq_ite hF, Matrix.mulVec, dotProduct, Fintype.sum_option]
  cases a
  · simp [δ₀]
  · simp [δ₀]

/-- Every vector orthogonal to $\delta_0$ (i.e. $w_0 = 0$) lies in the kernel of
`gksZeroOrder F`. -/
theorem gksZeroOrder_mulVec_of_none_eq_zero [Fintype ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) {w : Option ι₀ → ℂ} (hw : w none = 0) :
    gksZeroOrder F *ᵥ w = 0 := by
  ext a
  rw [gksZeroOrder_eq_ite hF, Matrix.mulVec, dotProduct, Fintype.sum_option]
  cases a
  · simp [hw]
  · simp

/-- Complete eigenvector characterization for `gksZeroOrder F`. -/
theorem gksZeroOrder_eigenvector_iff [Fintype ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) {w : Option ι₀ → ℂ} (hw : w ≠ 0) (ε : ℝ) :
    gksZeroOrder F *ᵥ w = (ε : ℂ) • w ↔
      (ε = (Module.finrank ℂ H : ℝ) ∧ ∀ α : ι₀, w (some α) = 0) ∨
        (ε = 0 ∧ w none = 0) := by
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hmul : gksZeroOrder F *ᵥ w =
      fun a ↦ match a with | none => (Module.finrank ℂ H : ℂ) * w none | some _ => 0 := by
    ext a
    rw [gksZeroOrder_eq_ite hF, Matrix.mulVec, dotProduct, Fintype.sum_option]
    cases a <;> simp
  constructor
  · intro heq
    rw [hmul] at heq
    have h0 := congrFun heq none
    have hs (α : ι₀) := congrFun heq (some α)
    simp only [Pi.smul_apply, smul_eq_mul] at h0 hs
    by_cases hw0 : w none = 0
    · right
      have hex : ∃ α : ι₀, w (some α) ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hw
        ext a; cases a <;> simp [hw0, hno]
      rcases hex with ⟨α, hα⟩
      have hε : (ε : ℂ) = 0 := (mul_eq_zero.mp (hs α).symm).resolve_right hα
      exact ⟨Complex.ofReal_eq_zero.mp hε, hw0⟩
    · left
      have hε : (ε : ℂ) = (Module.finrank ℂ H : ℂ) := mul_right_cancel₀ hw0 h0.symm
      have hεR : ε = (Module.finrank ℂ H : ℝ) := Complex.ofReal_inj.mp hε
      have hε0 : (ε : ℂ) ≠ 0 := by
        rw [hε]; exact Nat.cast_ne_zero.mpr hN.ne'
      exact ⟨hεR, fun α ↦ (mul_eq_zero.mp (hs α).symm).resolve_left hε0⟩
  · rintro (⟨rfl, hsome⟩ | ⟨rfl, hnone⟩)
    · rw [hmul]
      ext a; cases a
      · simp
      · simp [hsome]
    · rw [gksZeroOrder_mulVec_of_none_eq_zero hF hnone]; simp

/-- Exact eigenvalue multiset of `gksZeroOrder F`: one simple eigenvalue $N$ and $N^2 - 1$ zeros. -/
theorem map_eigenvalues_gksZeroOrder [Fintype ι₀] [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) :
    Finset.univ.val.map (isHermitian_gksZeroOrder hF).eigenvalues =
      (Module.finrank ℂ H : ℝ) ::ₘ Multiset.replicate (Module.finrank ℂ H ^ 2 - 1) 0 := by
  let h0 := isHermitian_gksZeroOrder hF
  have hdiag : gksZeroOrder F =
      Matrix.diagonal (fun a : Option ι₀ ↦
        if a = none then (Module.finrank ℂ H : ℂ) else 0) := by
    ext a b
    rw [gksZeroOrder_apply hF]
    by_cases hab : a = b
    · subst hab; simp
    · simp only [Matrix.diagonal_apply_ne _ hab]
      split_ifs with h
      · exact False.elim (hab (h.1.trans h.2.symm))
      · rfl
  have hchar : (gksZeroOrder F).charpoly =
      (Polynomial.X - Polynomial.C (Module.finrank ℂ H : ℂ)) *
        Polynomial.X ^ (Module.finrank ℂ H ^ 2 - 1) := by
    rw [hdiag, Matrix.charpoly_diagonal, Fintype.prod_option]
    have hcard : Fintype.card ι₀ = Module.finrank ℂ H ^ 2 - 1 := by
      have hc := ((isHSOrthonormalBasis_iff_card F).mp hF.1).2
      rw [Fintype.card_option] at hc
      omega
    simp [hcard]
  have hroots : (gksZeroOrder F).charpoly.roots =
      ((Module.finrank ℂ H : ℂ) ::ₘ Multiset.replicate (Module.finrank ℂ H ^ 2 - 1) 0) := by
    rw [hchar, Polynomial.roots_mul, Polynomial.roots_X_sub_C, Polynomial.roots_pow,
      Polynomial.roots_X]
    · simp [Multiset.nsmul_singleton]
    · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (pow_ne_zero _ Polynomial.X_ne_zero)
  have heig : Finset.univ.val.map (Complex.ofReal ∘ h0.eigenvalues) =
      ((Module.finrank ℂ H : ℂ) ::ₘ Multiset.replicate (Module.finrank ℂ H ^ 2 - 1) 0) := by
    simpa [RCLike.ofReal_real_eq_id, ← hroots] using h0.roots_charpoly_eq_eigenvalues.symm
  have heig2 : (Finset.univ.val.map h0.eigenvalues).map Complex.ofReal =
      ((Module.finrank ℂ H : ℝ) ::ₘ
        Multiset.replicate (Module.finrank ℂ H ^ 2 - 1) 0).map Complex.ofReal := by
    simpa only [Multiset.map_map, Multiset.map_cons, Multiset.map_replicate,
      Complex.ofReal_natCast, Complex.ofReal_zero] using heig
  exact Multiset.map_injective Complex.ofReal_injective heig2

/-- Multiplicity counts of the eigenvalues $N$ (multiplicity $1$) and $0$ (multiplicity $N^2 - 1$)
of `gksZeroOrder F`. -/
theorem count_eigenvalues_gksZeroOrder [Fintype ι₀] [DecidableEq ι₀] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) :
    Multiset.count (Module.finrank ℂ H : ℝ)
        (Finset.univ.val.map (isHermitian_gksZeroOrder hF).eigenvalues) = 1 ∧
      Multiset.count (0 : ℝ)
        (Finset.univ.val.map (isHermitian_gksZeroOrder hF).eigenvalues) =
          Module.finrank ℂ H ^ 2 - 1 := by
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hne : (Module.finrank ℂ H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [map_eigenvalues_gksZeroOrder hF]
  refine ⟨?_, ?_⟩
  · simp [Multiset.mem_replicate, hne]
  · simp [hne.symm]

end ZerothOrder

section FirstOrder
variable {H H_E ι₀ ιE : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
  [Fintype ι₀] [Fintype ιE]

/-- General commutator reduction of `reducedFirstDerivOp K₀ ρE`: for every bipartite operator
`K₀` and environment operator `ρE`,
$\mathcal{V}'_0(\rho_0) = -\mathrm{i}\,[\mathrm{Tr}_E(K_0(\mathbbm{1} \otimes \rho_E)), \rho_0]$.
-/
theorem reducedFirstDerivOp_eq_commutator (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    reducedFirstDerivOp K₀ ρE ρ₀ =
      -(Complex.I • opCommutator (partialTraceTwo (K₀ ∘ₗ TensorProduct.map 1 ρE)) ρ₀) := by
  rw [reducedFirstDerivOp_apply, partialTraceTwo_opCommutator_tensorMap]

/-- System-Hamiltonian contribution to the first-order reduced derivative:
$-\mathrm{i}\,\mathrm{Tr}_E [H_S \otimes \mathbbm{1}_E, \rho_0 \otimes \rho_E] =
-\mathrm{i}\,[H_S, \rho_0] = -\mathrm{i}\sum_\alpha h^\alpha [F_\alpha, \rho_0]$. -/
theorem reducedFirstDerivOp_systemHamiltonian (F : Option ι₀ → H →ₗ[ℂ] H) (h : ι₀ → ℝ)
    {ρE : H_E →ₗ[ℂ] H_E} (htr : ρE.trace ℂ H_E = 1) (ρ₀ : H →ₗ[ℂ] H) :
    -(Complex.I • partialTraceTwo (opCommutator
        (TensorProduct.map (systemHamiltonian F h) (1 : H_E →ₗ[ℂ] H_E))
        (TensorProduct.map ρ₀ ρE))) =
      -(Complex.I • opCommutator (systemHamiltonian F h) ρ₀) ∧
      -(Complex.I • opCommutator (systemHamiltonian F h) ρ₀) =
        -(Complex.I • ∑ α : ι₀, (h α : ℂ) • opCommutator (F (some α)) ρ₀) := by
  have h1 : partialTraceTwo (opCommutator
      (TensorProduct.map (systemHamiltonian F h) (1 : H_E →ₗ[ℂ] H_E))
      (TensorProduct.map ρ₀ ρE)) = opCommutator (systemHamiltonian F h) ρ₀ := by
    rw [partialTraceTwo_opCommutator_tensorMap_id, partialTraceTwo_tensorMap, htr, one_smul]
  refine ⟨by rw [h1], ?_⟩
  congr 2
  rw [systemHamiltonian_def, opCommutator_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ opCommutator_smul_left (h α : ℂ) (F (some α)) ρ₀

/-- Environment-Hamiltonian contribution to the first-order reduced derivative
vanishes identically: $-\mathrm{i}\,\mathrm{Tr}_E [\mathbbm{1} \otimes H_E,
\rho_0 \otimes \rho_E] = 0$. -/
theorem reducedFirstDerivOp_envHamiltonian (eE : OrthonormalBasis ιE ℂ H_E)
    (hE : ιE × ιE → ℂ) (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    -(Complex.I • partialTraceTwo (opCommutator
        (TensorProduct.map (1 : H →ₗ[ℂ] H) (envHamiltonian eE hE))
        (TensorProduct.map ρ₀ ρE))) = 0 := by
  rw [partialTraceTwo_opCommutator_one_tensorMap, smul_zero, neg_zero]

/-- Interaction-Hamiltonian contribution (–) to the first-order
reduced derivative for pure $\rho_E = |i_0\rangle\langle i_0|$:
$-\mathrm{i}\,\mathrm{Tr}_E [H_{SE}, \rho_0 \otimes \rho_E] =
-\mathrm{i}\sum_\alpha v^{\alpha, (i_0, i_0)} [F_\alpha, \rho_0]$. -/
theorem reducedFirstDerivOp_interactionHamiltonian (F : Option ι₀ → H →ₗ[ℂ] H)
    (eE : OrthonormalBasis ιE ℂ H_E) (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) (ρ₀ : H →ₗ[ℂ] H) :
    -(Complex.I • partialTraceTwo (opCommutator (interactionHamiltonian F eE v)
        (TensorProduct.map ρ₀ (matrixUnitOp eE i₀ i₀)))) =
      -(Complex.I • ∑ α : ι₀, v α (i₀, i₀) • opCommutator (F (some α)) ρ₀) := by
  classical
  have hred := reducedFirstDerivOp_eq_commutator (interactionHamiltonian F eE v)
    (matrixUnitOp eE i₀ i₀) ρ₀
  rw [reducedFirstDerivOp_apply] at hred
  rw [hred]
  congr 2
  rw [partialTraceTwo_interactionHamiltonian_comp_diag F eE v i₀, opCommutator_sum_left]
  refine Finset.sum_congr rfl fun α _ ↦ opCommutator_smul_left (v α (i₀, i₀)) (F (some α)) ρ₀

/-- Total first-order reduced derivative at $t = 0$ for `totalHamiltonian F eE h hE v` and pure
environment state $|i_0\rangle\langle i_0|$. -/
theorem reducedFirstDerivOp_totalHamiltonian (F : Option ι₀ → H →ₗ[ℂ] H)
    (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ)
    (i₀ : ιE) (ρ₀ : H →ₗ[ℂ] H) :
    reducedFirstDerivOp (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) ρ₀ =
      -(Complex.I • ∑ α : ι₀, ((h α : ℂ) + v α (i₀, i₀)) • opCommutator (F (some α)) ρ₀) := by
  classical
  have htr : (matrixUnitOp eE i₀ i₀).trace ℂ H_E = 1 :=
    (isDensityOp_matrixUnitOp_diag eE i₀).2
  have hS := (reducedFirstDerivOp_systemHamiltonian F h htr ρ₀).1.trans
    (reducedFirstDerivOp_systemHamiltonian F h htr ρ₀).2
  have hE0 := reducedFirstDerivOp_envHamiltonian eE hE (matrixUnitOp eE i₀ i₀) ρ₀
  have hSE := reducedFirstDerivOp_interactionHamiltonian F eE v i₀ ρ₀
  rw [reducedFirstDerivOp_apply, totalHamiltonian_def, opCommutator_add_left,
    opCommutator_add_left, map_add, map_add, smul_add, smul_add, neg_add_rev, neg_add_rev,
    hSE, hE0, hS, zero_add]
  ext w
  simp only [LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, add_smul, Finset.sum_add_distrib, smul_add]
  abel

/-- Exact matrix entries of the first-order GKS matrix $g_1$:
$g_1^{0,\beta} = \mathrm{i}\sqrt{N}(h^\beta + v^{\beta,(i_0,i_0)})$,
$g_1^{\alpha,0} = -\mathrm{i}\sqrt{N}(h^\alpha + v^{\alpha,(i_0,i_0)})$, and all other entries
vanish. -/
theorem gksFirstOrder_totalHamiltonian_eq {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α)))
    (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ)
    (i₀ : ιE) :
    gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) =
      Matrix.of fun a b : Option ι₀ ↦
        match a, b with
        | none, some β =>
            Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * ((h β : ℂ) + v β (i₀, i₀))
        | some α, none =>
            -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * ((h α : ℂ) + v α (i₀, i₀)))
        | _, _ => 0 := by
  classical
  have hN : 0 < Module.finrank ℂ H := by have := hF.nontrivial; exact Module.finrank_pos
  have hsN : (Real.sqrt (Module.finrank ℂ H) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hN)).ne'
  rw [gksFirstOrder_def, gksMatrix_eq_iff hF.1]
  intro ρ₀
  rw [reducedFirstDerivOp_totalHamiltonian]
  let c : ι₀ → ℂ := fun α ↦ (h α : ℂ) + v α (i₀, i₀)
  have hcomm (α : ι₀) :
      -(Complex.I • c α • opCommutator (F (some α)) ρ₀) =
        (-(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α)) •
            (F (some α) ∘ₗ ρ₀ ∘ₗ star (F none)) +
          (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) •
            (F none ∘ₗ ρ₀ ∘ₗ star (F (some α))) := by
    ext w
    rw [opCommutator_def, (hFsa α).star_eq]
    have hl : (F (some α) ∘ₗ ρ₀ ∘ₗ star (F none)) w =
        ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • F (some α) (ρ₀ w) := by
      have hf : star (F none) = ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • (1 : H →ₗ[ℂ] H) := by
        rw [(isSelfAdjoint_adapted_none hF).star_eq, hF.2]
      simp [hf, LinearMap.comp_apply, map_smul]
    have hr : (F none ∘ₗ ρ₀ ∘ₗ F (some α)) w =
        ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) • ρ₀ (F (some α) w) := by
      simp [hF.2, LinearMap.comp_apply]
    simp only [LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.comp_apply, hl, hr, smul_smul]
    have hmul : (Real.sqrt (Module.finrank ℂ H) : ℂ) *
        ((Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) = 1 := mul_inv_cancel₀ hsN
    rw [show -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) *
          (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹ = -(Complex.I * c α) by
        calc -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) *
              (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹
            = -(Complex.I * c α) *
                ((Real.sqrt (Module.finrank ℂ H) : ℂ) *
                  (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) := by ring
          _ = -(Complex.I * c α) := by rw [hmul, mul_one],
      show (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) *
          (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹ = Complex.I * c α by
        calc (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α) *
              (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹
            = (Complex.I * c α) *
                ((Real.sqrt (Module.finrank ℂ H) : ℂ) *
                  (Real.sqrt (Module.finrank ℂ H) : ℂ)⁻¹) := by ring
          _ = Complex.I * c α := by rw [hmul, mul_one]]
    module
  have hL : -(Complex.I • ∑ α : ι₀, c α • opCommutator (F (some α)) ρ₀) =
      (∑ β : ι₀, (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c β) •
          (F none ∘ₗ ρ₀ ∘ₗ star (F (some β)))) +
        ∑ α : ι₀, (-(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α)) •
          (F (some α) ∘ₗ ρ₀ ∘ₗ star (F none)) := by
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    simp_rw [hcomm, Finset.sum_add_distrib]
    abel
  have hR : ∑ a : Option ι₀, ∑ b : Option ι₀,
      (match a, b with
        | none, some β => Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c β
        | some α, none => -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α)
        | _, _ => 0) • (F a ∘ₗ ρ₀ ∘ₗ star (F b)) =
      (∑ β : ι₀, (Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c β) •
          (F none ∘ₗ ρ₀ ∘ₗ star (F (some β)))) +
        ∑ α : ι₀, (-(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * c α)) •
          (F (some α) ∘ₗ ρ₀ ∘ₗ star (F none)) := by
    rw [Fintype.sum_option]
    congr 1
    · rw [Fintype.sum_option]; simp
    · refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Fintype.sum_option]
      simp
  exact hL.trans hR.symm

/-- Entrywise values of `gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀)`.
-/
theorem gksFirstOrder_totalHamiltonian_apply {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α)))
    (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) (v : ι₀ → ιE × ιE → ℂ)
    (i₀ : ιE) (a b : Option ι₀) :
    gksFirstOrder F (totalHamiltonian F eE h hE v) (matrixUnitOp eE i₀ i₀) a b =
      match a, b with
      | none, some β =>
          Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * ((h β : ℂ) + v β (i₀, i₀))
      | some α, none =>
          -(Complex.I * (Real.sqrt (Module.finrank ℂ H) : ℂ) * ((h α : ℂ) + v α (i₀, i₀)))
      | _, _ => 0 := by
  rw [gksFirstOrder_totalHamiltonian_eq hF hFsa eE h hE v i₀, Matrix.of_apply]

/-- For self-adjoint `K₀` and `ρE`, `reducedFirstDerivOp K₀ ρE` is Hermiticity-preserving. -/
theorem isHermiticityPreserving_reducedFirstDerivOp
    {K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK₀ : IsSelfAdjoint K₀)
    {ρE : H_E →ₗ[ℂ] H_E} (hρE : IsSelfAdjoint ρE) :
    IsHermiticityPreserving (reducedFirstDerivOp K₀ ρE) := by
  rw [isHermiticityPreserving_iff_map_star]
  intro X
  have hmap : star (TensorProduct.map X ρE) = TensorProduct.map (star X) ρE := by
    rw [star_tensorMap, hρE.star_eq]
  have hstar : star (opCommutator K₀ (TensorProduct.map X ρE)) =
      -(opCommutator K₀ (TensorProduct.map (star X) ρE)) := by
    rw [opCommutator_def, opCommutator_def, LinearMap.star_eq_adjoint, map_sub,
      LinearMap.adjoint_comp, LinearMap.adjoint_comp, ← LinearMap.star_eq_adjoint,
      ← LinearMap.star_eq_adjoint, hK₀.star_eq, hmap]
    abel
  rw [reducedFirstDerivOp_apply, reducedFirstDerivOp_apply, star_neg, star_smul,
    ← partialTraceTwo_star, hstar, map_neg, smul_neg, neg_neg, Complex.star_def, Complex.conj_I,
    neg_smul]

/-- For self-adjoint `K₀` and `ρE`, `gksFirstOrder F K₀ ρE` is Hermitian. -/
theorem isHermitian_gksFirstOrder {α : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK₀ : IsSelfAdjoint K₀)
    {ρE : H_E →ₗ[ℂ] H_E} (hρE : IsSelfAdjoint ρE) :
    (gksFirstOrder F K₀ ρE).IsHermitian := by
  rw [gksFirstOrder_def]
  exact (isHermiticityPreserving_iff_isHermitian_gksMatrix hF _).mp
    (isHermiticityPreserving_reducedFirstDerivOp hK₀ hρE)

end FirstOrder

/-- For any bipartite operator $K_0$ and environment operator $\rho_E$, every non-zeroth
principal submatrix entry `(some α, some β)` of `gksFirstOrder F K₀ ρE` vanishes. -/
theorem gksFirstOrder_some_eq_zero {H H_E ι₀ : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (α β : ι₀) :
    gksFirstOrder F K₀ ρE (some α) (some β) = 0 := by
  let X := partialTraceTwo (K₀ ∘ₗ TensorProduct.map 1 ρE)
  have heq : reducedFirstDerivOp K₀ ρE = -(Complex.I • opCommutatorLM X) :=
    LinearMap.ext fun ρ₀ ↦ reducedFirstDerivOp_eq_commutator K₀ ρE ρ₀
  rw [gksFirstOrder_def, heq, gksMatrix_neg, gksMatrix_smul,
    gksMatrix_opCommutator_some hF X α β, mul_zero, neg_zero]

section DissipativeGram
variable {ι₀ ιE : Type*} [Fintype ιE] [DecidableEq ιE]

/-- The $(N^2 - 1) \times (N^2 - 1)$ dissipative Gram matrix
$D_{\alpha\beta} = \sum_{j \ne i_0} v^{\alpha,(j,i_0)} \overline{v^{\beta,(j,i_0)}}$
governing the non-unitary part of the second-order GKS submatrix. -/
def dissipativeGramMatrix (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    Matrix ι₀ ι₀ ℂ :=
  Matrix.of fun α β ↦ ∑ j ∈ Finset.univ.erase i₀, v α (j, i₀) * star (v β (j, i₀))

theorem dissipativeGramMatrix_def (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    dissipativeGramMatrix v i₀ =
      Matrix.of fun α β ↦ ∑ j ∈ Finset.univ.erase i₀, v α (j, i₀) * star (v β (j, i₀)) := by
  rfl

@[simp, grind =] theorem dissipativeGramMatrix_apply (v : ι₀ → ιE × ιE → ℂ)
    (i₀ : ιE) (α β : ι₀) :
    dissipativeGramMatrix v i₀ α β =
      ∑ j ∈ Finset.univ.erase i₀, v α (j, i₀) * star (v β (j, i₀)) := by
  rfl

/-- `dissipativeGramMatrix v i₀` is always positive semidefinite. -/
theorem posSemidef_dissipativeGramMatrix [Finite ι₀] (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    (dissipativeGramMatrix v i₀).PosSemidef := by
  have heq : dissipativeGramMatrix v i₀ =
      ∑ j ∈ Finset.univ.erase i₀,
        Matrix.vecMulVec (fun α ↦ v α (j, i₀)) (star (fun α ↦ v α (j, i₀))) := by
    ext α β
    simp [dissipativeGramMatrix_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  rw [heq]
  exact Matrix.posSemidef_sum _ fun j _ ↦ Matrix.posSemidef_vecMulVec_self_star _

/-- `dissipativeGramMatrix v i₀` is always Hermitian. -/
theorem isHermitian_dissipativeGramMatrix (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    (dissipativeGramMatrix v i₀).IsHermitian := by
  ext α β
  simp [dissipativeGramMatrix_apply, mul_comm]

end DissipativeGram

section SecondOrder
variable {H H_E ι₀ ιE : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
  [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
  [Fintype ι₀] [Fintype ιE]

/-- Additivity of the reduced double-commutator map
$\rho_0 \mapsto -\mathrm{Tr}_E[A, [B, \rho_0 \otimes \rho_E]]$. -/
theorem negDoubleTrace_map_add (A B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (ρ₁ ρ₂ : H →ₗ[ℂ] H) :
    -partialTraceTwo (opCommutator A (opCommutator B (TensorProduct.map (ρ₁ + ρ₂) ρE))) =
      -partialTraceTwo (opCommutator A (opCommutator B (TensorProduct.map ρ₁ ρE))) +
        -partialTraceTwo (opCommutator A (opCommutator B (TensorProduct.map ρ₂ ρE))) := by
  simp only [opCommutator_def, TensorProduct.map_add_left, LinearMap.comp_add,
    LinearMap.add_comp, LinearMap.comp_sub, LinearMap.sub_comp, map_add, map_sub]
  abel

/-- Scalar homogeneity of the reduced double-commutator map
$\rho_0 \mapsto -\mathrm{Tr}_E[A, [B, \rho_0 \otimes \rho_E]]$. -/
theorem negDoubleTrace_map_smul (A B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (ρE : H_E →ₗ[ℂ] H_E) (c : ℂ) (ρ : H →ₗ[ℂ] H) :
    -partialTraceTwo (opCommutator A (opCommutator B (TensorProduct.map (c • ρ) ρE))) =
      c • -partialTraceTwo (opCommutator A (opCommutator B (TensorProduct.map ρ ρE))) := by
  simp only [opCommutator_def, TensorProduct.map_smul_left, LinearMap.comp_smul,
    LinearMap.smul_comp, LinearMap.comp_sub, LinearMap.sub_comp, map_smul, map_sub,
    ← smul_sub, smul_neg]

/-- System-system double-commutator term (–): its
`some α, some β` GKS submatrix entry equals $2 h^\alpha h^\beta$. -/
theorem secondOrder_doubleComm_system {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α)))
    (h : ι₀ → ℝ) {ρE : H_E →ₗ[ℂ] H_E} (htr : ρE.trace ℂ H_E = 1) :
    let K₁ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := TensorProduct.map (systemHamiltonian F h) 1
    let 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      { toFun ρ₀ := -partialTraceTwo (opCommutator K₁ (opCommutator K₁ (TensorProduct.map ρ₀ ρE)))
        map_add' := negDoubleTrace_map_add K₁ K₁ ρE
        map_smul' := negDoubleTrace_map_smul K₁ K₁ ρE }
    (∀ ρ₀, 𝒯 ρ₀ = -opCommutator (systemHamiltonian F h)
        (opCommutator (systemHamiltonian F h) ρ₀)) ∧
      ∀ α β : ι₀, gksMatrix F 𝒯 (some α) (some β) = 2 * (h α : ℂ) * (h β : ℂ) := by
  classical
  intro K₁ 𝒯
  have h𝒯 : ∀ ρ₀, 𝒯 ρ₀ = -opCommutator (systemHamiltonian F h)
      (opCommutator (systemHamiltonian F h) ρ₀) := fun ρ₀ ↦ by
    dsimp [𝒯, K₁]
    rw [partialTraceTwo_opCommutator_tensorMap_id, partialTraceTwo_opCommutator_tensorMap_id,
      partialTraceTwo_tensorMap, htr, one_smul]
  refine ⟨h𝒯, fun α β ↦ ?_⟩
  rw [gksMatrix_neg_double_opCommutator_linear_some hF hFsa (fun x ↦ (h x : ℂ))
    (fun x ↦ (h x : ℂ)) 𝒯 (fun ρ₀ ↦ by simpa only [systemHamiltonian_def] using h𝒯 ρ₀) α β]
  ring

/-- Any double commutator with outer operator $\mathbbm{1} \otimes H_E$ vanishes identically under
`partialTraceTwo`. -/
theorem secondOrder_doubleComm_env_left (eE : OrthonormalBasis ιE ℂ H_E) (hE : ιE × ιE → ℂ)
    (B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    -partialTraceTwo (opCommutator (TensorProduct.map (1 : H →ₗ[ℂ] H) (envHamiltonian eE hE))
        (opCommutator B (TensorProduct.map ρ₀ ρE))) = 0 := by
  rw [partialTraceTwo_opCommutator_one_tensorMap, neg_zero]

/-- The system–environment cross double-commutator $-\mathrm{Tr}_E[H_S \otimes \mathbbm{1}_E,
[\mathbbm{1} \otimes H_E, \rho_0 \otimes \rho_E]]$ vanishes identically. -/
theorem secondOrder_doubleComm_system_env (F : Option ι₀ → H →ₗ[ℂ] H) (h : ι₀ → ℝ)
    (eE : OrthonormalBasis ιE ℂ H_E) (hE : ιE × ιE → ℂ) (ρE : H_E →ₗ[ℂ] H_E) (ρ₀ : H →ₗ[ℂ] H) :
    -partialTraceTwo (opCommutator (TensorProduct.map (systemHamiltonian F h) 1)
        (opCommutator (TensorProduct.map 1 (envHamiltonian eE hE))
          (TensorProduct.map ρ₀ ρE))) = 0 := by
  have htr0 : (opCommutator (envHamiltonian eE hE) ρE).trace ℂ H_E = 0 := by
    rw [opCommutator_def, map_sub]
    change (envHamiltonian eE hE * ρE).trace ℂ H_E - (ρE * envHamiltonian eE hE).trace ℂ H_E = 0
    rw [LinearMap.trace_mul_comm, sub_self]
  rw [opCommutator_tensorMap_id_right, partialTraceTwo_opCommutator_tensorMap_id,
    partialTraceTwo_tensorMap, htr0, zero_smul, opCommutator_def, LinearMap.comp_zero,
    LinearMap.zero_comp, sub_self, neg_zero]

/-- The interaction–environment cross double-commutator $-\mathrm{Tr}_E[H_{SE},
[\mathbbm{1} \otimes H_E, \rho_0 \otimes \rho_E]]$ is a single commutator in $\rho_0$, so its
principal `(some α, some β)` GKS submatrix entries vanish. -/
theorem secondOrder_doubleComm_interaction_env {F : Option ι₀ → H →ₗ[ℂ] H}
    (hF : IsAdaptedHSOrthonormalBasis F) (eE : OrthonormalBasis ιE ℂ H_E) (hE : ιE × ιE → ℂ)
    (v : ι₀ → ιE × ιE → ℂ) (ρE : H_E →ₗ[ℂ] H_E) :
    let K₃ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := interactionHamiltonian F eE v
    let K₂ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := TensorProduct.map 1 (envHamiltonian eE hE)
    let 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      { toFun ρ₀ := -partialTraceTwo (opCommutator K₃ (opCommutator K₂ (TensorProduct.map ρ₀ ρE)))
        map_add' := negDoubleTrace_map_add K₃ K₂ ρE
        map_smul' := negDoubleTrace_map_smul K₃ K₂ ρE }
    ∀ α β : ι₀, gksMatrix F 𝒯 (some α) (some β) = 0 := by
  intro K₃ K₂ 𝒯 α β
  let Z : H_E →ₗ[ℂ] H_E := opCommutator (envHamiltonian eE hE) ρE
  let X : H →ₗ[ℂ] H := partialTraceTwo (K₃ ∘ₗ TensorProduct.map 1 Z)
  have h𝒯 : 𝒯 = -(opCommutatorLM X) := by
    refine LinearMap.ext fun ρ₀ ↦ ?_
    dsimp [𝒯, opCommutatorLM, X, Z, K₂]
    rw [opCommutator_tensorMap_id_right, partialTraceTwo_opCommutator_tensorMap]
  rw [h𝒯, gksMatrix_neg, gksMatrix_opCommutator_some hF X α β, neg_zero]

/-- Interaction–system double-commutator term (–): its
`some α, some β` GKS submatrix entry equals
$v^{\alpha,(i_0,i_0)} h^\beta + v^{\beta,(i_0,i_0)} h^\alpha$. -/
theorem secondOrder_doubleComm_interaction_system
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    let K₃ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := interactionHamiltonian F eE v
    let K₁ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := TensorProduct.map (systemHamiltonian F h) 1
    let ρE : H_E →ₗ[ℂ] H_E := matrixUnitOp eE i₀ i₀
    let 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      { toFun ρ₀ := -partialTraceTwo (opCommutator K₃ (opCommutator K₁ (TensorProduct.map ρ₀ ρE)))
        map_add' := negDoubleTrace_map_add K₃ K₁ ρE
        map_smul' := negDoubleTrace_map_smul K₃ K₁ ρE }
    (∀ ρ₀, 𝒯 ρ₀ = -opCommutator (∑ α₀ : ι₀, v α₀ (i₀, i₀) • F (some α₀))
        (opCommutator (systemHamiltonian F h) ρ₀)) ∧
      ∀ α β : ι₀, gksMatrix F 𝒯 (some α) (some β) =
        v α (i₀, i₀) * (h β : ℂ) + v β (i₀, i₀) * (h α : ℂ) := by
  classical
  intro K₃ K₁ ρE 𝒯
  have htr := partialTraceTwo_interactionHamiltonian_comp_diag F eE v i₀
  have h𝒯 : ∀ ρ₀, 𝒯 ρ₀ = -opCommutator (∑ α₀ : ι₀, v α₀ (i₀, i₀) • F (some α₀))
      (opCommutator (systemHamiltonian F h) ρ₀) := fun ρ₀ ↦ by
    dsimp [𝒯, K₃, K₁, ρE]
    rw [opCommutator_tensorMap_id_left, partialTraceTwo_opCommutator_tensorMap, htr]
  refine ⟨h𝒯, fun α β ↦ ?_⟩
  exact gksMatrix_neg_double_opCommutator_linear_some hF hFsa (fun x ↦ v x (i₀, i₀))
    (fun x ↦ (h x : ℂ)) 𝒯 (fun ρ₀ ↦ by simpa only [systemHamiltonian_def] using h𝒯 ρ₀) α β

/-- System–interaction double-commutator term: its `some α, some β` GKS
submatrix entry equals $(h^\alpha v^{\beta,(i_0,i_0)} + h^\beta v^{\alpha,(i_0,i_0)})$. -/
theorem secondOrder_doubleComm_system_interaction
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (v : ι₀ → ιE × ιE → ℂ) (i₀ : ιE) :
    let K₁ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := TensorProduct.map (systemHamiltonian F h) 1
    let K₃ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := interactionHamiltonian F eE v
    let ρE : H_E →ₗ[ℂ] H_E := matrixUnitOp eE i₀ i₀
    let 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      { toFun ρ₀ := -partialTraceTwo (opCommutator K₁ (opCommutator K₃ (TensorProduct.map ρ₀ ρE)))
        map_add' := negDoubleTrace_map_add K₁ K₃ ρE
        map_smul' := negDoubleTrace_map_smul K₁ K₃ ρE }
    (∀ ρ₀, 𝒯 ρ₀ = -opCommutator (systemHamiltonian F h)
        (opCommutator (∑ β₀ : ι₀, v β₀ (i₀, i₀) • F (some β₀)) ρ₀)) ∧
      ∀ α β : ι₀, gksMatrix F 𝒯 (some α) (some β) =
        (h α : ℂ) * v β (i₀, i₀) + (h β : ℂ) * v α (i₀, i₀) := by
  classical
  intro K₁ K₃ ρE 𝒯
  have htr := partialTraceTwo_interactionHamiltonian_comp_diag F eE v i₀
  have h𝒯 : ∀ ρ₀, 𝒯 ρ₀ = -opCommutator (systemHamiltonian F h)
      (opCommutator (∑ β₀ : ι₀, v β₀ (i₀, i₀) • F (some β₀)) ρ₀) := fun ρ₀ ↦ by
    dsimp [𝒯, K₁, K₃, ρE]
    rw [partialTraceTwo_opCommutator_tensorMap_id, partialTraceTwo_opCommutator_tensorMap, htr]
  refine ⟨h𝒯, fun α β ↦ ?_⟩
  exact gksMatrix_neg_double_opCommutator_linear_some hF hFsa (fun x ↦ (h x : ℂ))
    (fun x ↦ v x (i₀, i₀)) 𝒯 (fun ρ₀ ↦ by simpa only [systemHamiltonian_def] using h𝒯 ρ₀) α β

private lemma sum_prod_mul_ite_col [DecidableEq ιE]
    (i₀ : ιE) (f g : ιE × ιE → ℂ) :
    (∑ p : ιE × ιE, ∑ q : ιE × ιE,
        (f p * g q) * (if p.2 = i₀ ∧ q.2 = i₀ ∧ p.1 = q.1 then (1 : ℂ) else 0)) =
      ∑ j : ιE, f (j, i₀) * g (j, i₀) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i₀]
  · simp only [true_and, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single i₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro hm; exact False.elim (hm (Finset.mem_univ i₀))
    · intro j' _ hj'
      exact Finset.sum_eq_zero fun k _ ↦ by simp [hj'.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ j))
  · intro k _ hk
    exact Finset.sum_eq_zero fun q _ ↦ by simp [hk]
  · intro hm; exact False.elim (hm (Finset.mem_univ i₀))

/-- Interaction–interaction double-commutator term (–): its
`some α, some β` GKS submatrix entry equals
$2(v^{\alpha,(i_0,i_0)} \overline{v^{\beta,(i_0,i_0)}} + D_{\alpha\beta})$. -/
theorem secondOrder_doubleComm_interaction_interaction [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    {v : ι₀ → ιE × ιE → ℂ} (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (i₀ : ιE) :
    let K₃ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := interactionHamiltonian F eE v
    let ρE : H_E →ₗ[ℂ] H_E := matrixUnitOp eE i₀ i₀
    let 𝒯 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
      { toFun ρ₀ := -partialTraceTwo (opCommutator K₃ (opCommutator K₃ (TensorProduct.map ρ₀ ρE)))
        map_add' := negDoubleTrace_map_add K₃ K₃ ρE
        map_smul' := negDoubleTrace_map_smul K₃ K₃ ρE }
    ∀ α β : ι₀, gksMatrix F 𝒯 (some α) (some β) =
      2 * (v α (i₀, i₀) * star (v β (i₀, i₀)) + dissipativeGramMatrix v i₀ α β) := by
  classical
  intro K₃ ρE 𝒯 α β
  have hK₃_sa : IsSelfAdjoint K₃ :=
    (isSelfAdjoint_interactionHamiltonian_iff hF.1 hFsa eE v).mpr hv
  have hK₃_star : K₃ = ∑ β₀ : ι₀, ∑ q : ιE × ιE,
      star (v β₀ q) • TensorProduct.map (F (some β₀)) (star (envBasis eE q)) := by
    calc K₃ = star K₃ := hK₃_sa.star_eq.symm
      _ = star (∑ β₀ : ι₀, ∑ q : ιE × ιE,
          v β₀ q • TensorProduct.map (F (some β₀)) (envBasis eE q)) := by
          rw [show K₃ = interactionHamiltonian F eE v from rfl, interactionHamiltonian_def]
      _ = _ := by
          rw [LinearMap.star_eq_adjoint, map_sum]
          refine Finset.sum_congr rfl fun β₀ _ ↦ ?_
          rw [map_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          rw [← LinearMap.star_eq_adjoint, star_smul, star_tensorMap, (hFsa β₀).star_eq]
  let ℬ (α₀ : ι₀) (p : ιE × ιE) (β₀ : ι₀) (q : ιE × ιE) :
      (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) :=
    negDoubleTraceLM (TensorProduct.map (F (some α₀)) (envBasis eE p))
      (TensorProduct.map (F (some β₀)) (star (envBasis eE q))) ρE
  have hexp : 𝒯 = ∑ α₀ : ι₀, ∑ p : ιE × ιE, ∑ β₀ : ι₀, ∑ q : ιE × ιE,
      (v α₀ p * star (v β₀ q)) • ℬ α₀ p β₀ q := by
    refine LinearMap.ext fun ρ₀ ↦ ?_
    dsimp [𝒯]
    have hK₃_val : K₃ = ∑ α₀ : ι₀, ∑ p : ιE × ιE,
        v α₀ p • TensorProduct.map (F (some α₀)) (envBasis eE p) :=
      interactionHamiltonian_def F eE v
    have h1 : opCommutator K₃ (opCommutator K₃ (TensorProduct.map ρ₀ ρE)) =
        opCommutator (∑ α₀ : ι₀, ∑ p : ιE × ιE,
          v α₀ p • TensorProduct.map (F (some α₀)) (envBasis eE p))
          (opCommutator (∑ β₀ : ι₀, ∑ q : ιE × ιE,
            star (v β₀ q) • TensorProduct.map (F (some β₀)) (star (envBasis eE q)))
            (TensorProduct.map ρ₀ ρE)) := by
      conv_lhs => arg 1; rw [hK₃_val]
      conv_lhs => arg 2; arg 1; rw [hK₃_star]
    rw [h1, opCommutator_sum_left]
    simp_rw [opCommutator_sum_left, opCommutator_smul_left, opCommutator_sum_right,
      opCommutator_smul_right, Finset.smul_sum, smul_smul, map_sum, map_smul,
      ← Finset.sum_neg_distrib]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, ℬ, negDoubleTraceLM,
      LinearMap.coe_mk, AddHom.coe_mk, smul_neg, Complex.star_def]
  have hℬ_entry (α₀ : ι₀) (p : ιE × ιE) (β₀ : ι₀) (q : ιE × ιE) :
      gksMatrix F (ℬ α₀ p β₀ q) (some α) (some β) =
        ((envBasis eE p ∘ₗ ρE ∘ₗ star (envBasis eE q)).trace ℂ H_E) *
            (if α = α₀ ∧ β = β₀ then (1 : ℂ) else 0) +
          ((star (envBasis eE q) ∘ₗ ρE ∘ₗ envBasis eE p).trace ℂ H_E) *
            (if α = β₀ ∧ β = α₀ then (1 : ℂ) else 0) := by
    have hdecomp : ℬ α₀ p β₀ q =
        leftMulLM ((-(envBasis eE p ∘ₗ star (envBasis eE q) ∘ₗ ρE).trace ℂ H_E) •
          (F (some α₀) ∘ₗ F (some β₀))) +
        rightMulLM ((-(ρE ∘ₗ star (envBasis eE q) ∘ₗ envBasis eE p).trace ℂ H_E) •
          (F (some β₀) ∘ₗ F (some α₀))) +
        ((envBasis eE p ∘ₗ ρE ∘ₗ star (envBasis eE q)).trace ℂ H_E) •
          gksFamily F (some α₀) (some β₀) +
        ((star (envBasis eE q) ∘ₗ ρE ∘ₗ envBasis eE p).trace ℂ H_E) •
          gksFamily F (some β₀) (some α₀) := by
      refine LinearMap.ext fun ρ₀ ↦ ?_
      dsimp only [ℬ, negDoubleTraceLM, leftMulLM, rightMulLM, LinearMap.add_apply,
        LinearMap.smul_apply, gksFamily_apply, LinearMap.coe_mk, AddHom.coe_mk]
      simp only [opCommutator_def, (hFsa α₀).star_eq, (hFsa β₀).star_eq]
      rw [LinearMap.comp_sub, LinearMap.sub_comp]
      simp only [← TensorProduct.map_comp, LinearMap.comp_assoc, map_sub,
        partialTraceTwo_tensorMap]
      ext u
      simp only [LinearMap.neg_apply, LinearMap.sub_apply, LinearMap.add_apply,
        LinearMap.smul_apply, LinearMap.comp_apply, map_smul]
      module
    rw [hdecomp, gksMatrix_add, gksMatrix_add, gksMatrix_add, gksMatrix_leftMul_some hF _ α β,
      gksMatrix_rightMul_some hF _ α β, zero_add, zero_add, gksMatrix_smul, gksMatrix_smul,
      gksMatrix_gksFamily hF, gksMatrix_gksFamily hF]
    simp only [Option.some.injEq]
  rw [hexp, gksMatrix_sum]
  simp_rw [gksMatrix_sum, gksMatrix_smul, hℬ_entry, mul_add, Finset.sum_add_distrib]
  have hterm1 : (∑ α₀ : ι₀, ∑ p : ιE × ιE, ∑ β₀ : ι₀, ∑ q : ιE × ιE,
      (v α₀ p * star (v β₀ q)) *
        (((envBasis eE p ∘ₗ ρE ∘ₗ star (envBasis eE q)).trace ℂ H_E) *
          (if α = α₀ ∧ β = β₀ then (1 : ℂ) else 0))) =
      ∑ j : ιE, v α (j, i₀) * star (v β (j, i₀)) := by
    rw [Finset.sum_eq_single α]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single β]
      · simp only [and_self, ↓reduceIte, mul_one, ρE,
          trace_envBasis_comp_rhoE_comp_star]
        exact sum_prod_mul_ite_col i₀ (v α) (star ∘ v β)
      · intro β₀ _ hβ₀
        exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hβ₀.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ β))
    · intro α₀ _ hα₀
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun β₀ _ ↦
        Finset.sum_eq_zero fun q _ ↦ by simp [hα₀.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ α))
  have hterm2 : (∑ α₀ : ι₀, ∑ p : ιE × ιE, ∑ β₀ : ι₀, ∑ q : ιE × ιE,
      (v α₀ p * star (v β₀ q)) *
        (((star (envBasis eE q) ∘ₗ ρE ∘ₗ envBasis eE p).trace ℂ H_E) *
          (if α = β₀ ∧ β = α₀ then (1 : ℂ) else 0))) =
      ∑ j : ιE, v α (j, i₀) * star (v β (j, i₀)) := by
    rw [Finset.sum_eq_single β]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single α]
      · simp only [and_self, ↓reduceIte, mul_one, ρE,
          trace_star_envBasis_comp_rhoE_comp]
        have hcol := sum_prod_mul_ite_col i₀ (fun p : ιE × ιE ↦ v β p.swap)
          (fun q : ιE × ιE ↦ star (v α q.swap))
        simp only [Prod.swap_prod_mk] at hcol
        have hre : (∑ p : ιE × ιE, ∑ q : ιE × ιE, (v β p * star (v α q)) *
            (if p.1 = i₀ ∧ q.1 = i₀ ∧ p.2 = q.2 then (1 : ℂ) else 0)) =
            ∑ j : ιE, v β (i₀, j) * star (v α (i₀, j)) := by
          rw [← hcol]
          refine Fintype.sum_equiv (Equiv.prodComm ιE ιE) _ _ fun p ↦ ?_
          refine Fintype.sum_equiv (Equiv.prodComm ιE ιE) _ _ fun q ↦ ?_
          simp only [Equiv.prodComm_apply, Prod.swap_swap, Prod.fst_swap, Prod.snd_swap]
          by_cases hc : p.1 = i₀ ∧ q.1 = i₀ ∧ p.2 = q.2 <;> simp [hc]
        rw [hre]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hvβ : v β (i₀, j) = star (v β (j, i₀)) := hv β (i₀, j)
        have hvα : star (v α (i₀, j)) = v α (j, i₀) := by rw [hv α (i₀, j), star_star]; rfl
        rw [hvβ, hvα, mul_comm]
      · intro β₀ _ hβ₀
        exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun q _ ↦ by simp [hβ₀.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ α))
    · intro α₀ _ hα₀
      exact Finset.sum_eq_zero fun p _ ↦ Finset.sum_eq_zero fun β₀ _ ↦
        Finset.sum_eq_zero fun q _ ↦ by simp [hα₀.symm]
    · intro hm; exact False.elim (hm (Finset.mem_univ β))
  rw [hterm1, hterm2, ← two_mul, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
    mul_add]
  rfl

/-- Exact $(N^2 - 1) \times (N^2 - 1)$ principal submatrix entries of the second-order GKS
matrix $g_2$:
$g_2^{\alpha\beta} = (h^\alpha + v^{\alpha,(i_0,i_0)})(h^\beta + v^{\beta,(i_0,i_0)}) +
D_{\alpha\beta}$. -/
theorem gksSecondOrder_totalHamiltonian_some [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (i₀ : ιE) (α β : ι₀) :
    gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)
        (some α) (some β) =
      ((h α : ℂ) + v α (i₀, i₀)) * ((h β : ℂ) + v β (i₀, i₀)) +
        dissipativeGramMatrix v i₀ α β := by
  classical
  let K₁ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := TensorProduct.map (systemHamiltonian F h) 1
  let K₂ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := TensorProduct.map 1 (envHamiltonian eE hE)
  let K₃ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E) := interactionHamiltonian F eE v
  let ρE : H_E →ₗ[ℂ] H_E := matrixUnitOp eE i₀ i₀
  have htrE : ρE.trace ℂ H_E = 1 := (isDensityOp_matrixUnitOp_diag eE i₀).2
  have hsplit :
      reducedSecondDerivOp (totalHamiltonian F eE h hE v) K'₀ ρE =
        reducedFirstDerivOp K'₀ ρE +
          (negDoubleTraceLM K₁ K₁ ρE + negDoubleTraceLM K₁ K₂ ρE + negDoubleTraceLM K₁ K₃ ρE +
            negDoubleTraceLM K₂ K₁ ρE + negDoubleTraceLM K₂ K₂ ρE + negDoubleTraceLM K₂ K₃ ρE +
            negDoubleTraceLM K₃ K₁ ρE + negDoubleTraceLM K₃ K₂ ρE + negDoubleTraceLM K₃ K₃ ρE) := by
    have hdc : negDoubleTraceLM (totalHamiltonian F eE h hE v) (totalHamiltonian F eE h hE v) ρE =
        negDoubleTraceLM K₁ K₁ ρE + negDoubleTraceLM K₁ K₂ ρE + negDoubleTraceLM K₁ K₃ ρE +
          negDoubleTraceLM K₂ K₁ ρE + negDoubleTraceLM K₂ K₂ ρE + negDoubleTraceLM K₂ K₃ ρE +
          negDoubleTraceLM K₃ K₁ ρE + negDoubleTraceLM K₃ K₂ ρE + negDoubleTraceLM K₃ K₃ ρE := by
      rw [totalHamiltonian_def]
      simp only [negDoubleTraceLM_add_left, negDoubleTraceLM_add_right]
      abel
    rw [← hdc]
    refine LinearMap.ext fun ρ₀ ↦ ?_
    rw [reducedSecondDerivOp_apply, LinearMap.add_apply, sub_eq_add_neg, reducedFirstDerivOp_apply]
    dsimp only [negDoubleTraceLM]
    rfl
  have hzero (A B : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
      (hAB : ∀ ρ₀, negDoubleTraceLM A B ρE ρ₀ = 0) :
      gksMatrix F (negDoubleTraceLM A B ρE) (some α) (some β) = 0 := by
    have h0 : negDoubleTraceLM A B ρE = 0 := LinearMap.ext hAB
    rw [h0, gksMatrix_zero]
  have hK'0 : gksMatrix F (reducedFirstDerivOp K'₀ ρE) (some α) (some β) = 0 := by
    simpa only [gksFirstOrder_def] using gksFirstOrder_some_eq_zero hF K'₀ ρE α β
  have h11 : gksMatrix F (negDoubleTraceLM K₁ K₁ ρE) (some α) (some β) =
      2 * (h α : ℂ) * (h β : ℂ) :=
    (secondOrder_doubleComm_system hF hFsa h htrE).2 α β
  have h12 : gksMatrix F (negDoubleTraceLM K₁ K₂ ρE) (some α) (some β) = 0 :=
    hzero K₁ K₂ (secondOrder_doubleComm_system_env F h eE hE ρE)
  have h21 : gksMatrix F (negDoubleTraceLM K₂ K₁ ρE) (some α) (some β) = 0 :=
    hzero K₂ K₁ (secondOrder_doubleComm_env_left eE hE K₁ ρE)
  have h22 : gksMatrix F (negDoubleTraceLM K₂ K₂ ρE) (some α) (some β) = 0 :=
    hzero K₂ K₂ (secondOrder_doubleComm_env_left eE hE K₂ ρE)
  have h23 : gksMatrix F (negDoubleTraceLM K₂ K₃ ρE) (some α) (some β) = 0 :=
    hzero K₂ K₃ (secondOrder_doubleComm_env_left eE hE K₃ ρE)
  have h32 : gksMatrix F (negDoubleTraceLM K₃ K₂ ρE) (some α) (some β) = 0 :=
    secondOrder_doubleComm_interaction_env hF eE hE v ρE α β
  have h31 : gksMatrix F (negDoubleTraceLM K₃ K₁ ρE) (some α) (some β) =
      v α (i₀, i₀) * (h β : ℂ) + v β (i₀, i₀) * (h α : ℂ) :=
    (secondOrder_doubleComm_interaction_system hF hFsa eE h v i₀).2 α β
  have h13 : gksMatrix F (negDoubleTraceLM K₁ K₃ ρE) (some α) (some β) =
      (h α : ℂ) * v β (i₀, i₀) + (h β : ℂ) * v α (i₀, i₀) :=
    (secondOrder_doubleComm_system_interaction hF hFsa eE h v i₀).2 α β
  have h33 : gksMatrix F (negDoubleTraceLM K₃ K₃ ρE) (some α) (some β) =
      2 * (v α (i₀, i₀) * star (v β (i₀, i₀)) + dissipativeGramMatrix v i₀ α β) :=
    secondOrder_doubleComm_interaction_interaction hF hFsa eE hv i₀ α β
  have hv_star : star (v β (i₀, i₀)) = v β (i₀, i₀) := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact im_interaction_diag_eq_zero hv β i₀
  have hsum : gksMatrix F (reducedSecondDerivOp (totalHamiltonian F eE h hE v) K'₀ ρE)
      (some α) (some β) =
      0 + (2 * (h α : ℂ) * (h β : ℂ) + 0 +
        ((h α : ℂ) * v β (i₀, i₀) + (h β : ℂ) * v α (i₀, i₀)) + 0 + 0 + 0 +
        (v α (i₀, i₀) * (h β : ℂ) + v β (i₀, i₀) * (h α : ℂ)) + 0 +
        2 * (v α (i₀, i₀) * star (v β (i₀, i₀)) + dissipativeGramMatrix v i₀ α β)) := by
    rw [hsplit]
    simp only [gksMatrix_add, hK'0, h11, h12, h13, h21, h22, h23, h31, h32, h33]
  rw [gksSecondOrder_def, Matrix.smul_apply, smul_eq_mul, hsum, hv_star]
  ring

/-- Matrix equality for the principal $(N^2 - 1) \times (N^2 - 1)$ submatrix of `gksSecondOrder`
(`vecMulVec c (star c) + dissipativeGramMatrix v i₀`). -/
theorem lindbladSubmatrix_gksSecondOrder_totalHamiltonian [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (i₀ : ιE) :
    let c : ι₀ → ℂ := fun α ↦ (h α : ℂ) + v α (i₀, i₀)
    lindbladSubmatrix
        (gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀)) =
      Matrix.vecMulVec c (star c) + dissipativeGramMatrix v i₀ := by
  intro c
  ext α β
  have hv_star : star (v β (i₀, i₀)) = v β (i₀, i₀) := by
    rw [Complex.star_def, Complex.conj_eq_iff_im]
    exact im_interaction_diag_eq_zero hv β i₀
  have hc_star : star (c β) = (h β : ℂ) + v β (i₀, i₀) := by
    dsimp [c]
    rw [map_add, Complex.conj_ofReal, ← Complex.star_def, hv_star]
  rw [lindbladSubmatrix_apply, gksSecondOrder_totalHamiltonian_some hF hFsa eE h hE hv K'₀ i₀,
    Matrix.add_apply, Matrix.vecMulVec_apply, Pi.star_apply, hc_star]

/-- The principal $(N^2 - 1) \times (N^2 - 1)$ submatrix of the second-order GKS matrix $g_2$ is
always positive semidefinite. -/
theorem posSemidef_lindbladSubmatrix_gksSecondOrder
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap))
    (K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (i₀ : ιE) :
    (lindbladSubmatrix (gksSecondOrder F
      (totalHamiltonian F eE h hE v) K'₀ (matrixUnitOp eE i₀ i₀))).PosSemidef := by
  classical
  rw [lindbladSubmatrix_gksSecondOrder_totalHamiltonian hF hFsa eE h hE hv K'₀ i₀]
  exact (Matrix.posSemidef_vecMulVec_self_star _).add (posSemidef_dissipativeGramMatrix v i₀)

/-- For self-adjoint `K₀`, `K'₀`, and `ρE`, `reducedSecondDerivOp K₀ K'₀ ρE` is
Hermiticity-preserving. -/
theorem isHermiticityPreserving_reducedSecondDerivOp
    {K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK₀ : IsSelfAdjoint K₀)
    (hK'₀ : IsSelfAdjoint K'₀) {ρE : H_E →ₗ[ℂ] H_E} (hρE : IsSelfAdjoint ρE) :
    IsHermiticityPreserving (reducedSecondDerivOp K₀ K'₀ ρE) := by
  rw [isHermiticityPreserving_iff_map_star]
  intro X
  have h1 := (isHermiticityPreserving_iff_map_star _).mp
    (isHermiticityPreserving_reducedFirstDerivOp hK'₀ hρE) X
  rw [reducedFirstDerivOp_apply, reducedFirstDerivOp_apply] at h1
  have hcomm_star (Y : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
      star (opCommutator K₀ Y) = -(opCommutator K₀ (star Y)) := by
    rw [opCommutator_def, opCommutator_def, LinearMap.star_eq_adjoint, map_sub,
      LinearMap.adjoint_comp, LinearMap.adjoint_comp, ← LinearMap.star_eq_adjoint,
      ← LinearMap.star_eq_adjoint, hK₀.star_eq]
    abel
  have hneg (Y : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) :
      opCommutator K₀ (-Y) = -(opCommutator K₀ Y) := by
    rw [opCommutator_def, opCommutator_def, LinearMap.comp_neg, LinearMap.neg_comp]
    abel
  have hmap : star (TensorProduct.map X ρE) = TensorProduct.map (star X) ρE := by
    rw [star_tensorMap, hρE.star_eq]
  have h2 : partialTraceTwo (opCommutator K₀ (opCommutator K₀ (TensorProduct.map (star X) ρE))) =
      star (partialTraceTwo (opCommutator K₀ (opCommutator K₀ (TensorProduct.map X ρE)))) := by
    rw [← partialTraceTwo_star, hcomm_star, hcomm_star, hmap, hneg, neg_neg]
  rw [reducedSecondDerivOp_apply, reducedSecondDerivOp_apply, h1, h2, star_sub]

/-- For self-adjoint `K₀`, `K'₀`, and `ρE`, `gksSecondOrder F K₀ K'₀ ρE` is Hermitian. -/
theorem isHermitian_gksSecondOrder {α : Type*} {F : α → H →ₗ[ℂ] H}
    (hF : IsHSOrthonormalBasis F) {K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hK₀ : IsSelfAdjoint K₀) (hK'₀ : IsSelfAdjoint K'₀)
    {ρE : H_E →ₗ[ℂ] H_E} (hρE : IsSelfAdjoint ρE) :
    (gksSecondOrder F K₀ K'₀ ρE).IsHermitian := by
  have hm : (gksMatrix F (reducedSecondDerivOp K₀ K'₀ ρE)).IsHermitian :=
    (isHermiticityPreserving_iff_isHermitian_gksMatrix hF _).mp
      (isHermiticityPreserving_reducedSecondDerivOp hK₀ hK'₀ hρE)
  ext a b
  simpa [gksSecondOrder_def, Complex.star_def] using hm.apply a b

end SecondOrder

end Papers.arxiv_2408_03086

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinz-Jürgen Schmidt, "A generalization of
   the Choi isomorphism with application to open quantum systems", arXiv:2408.03086,
   https://arxiv.org/abs/2408.03086v1, DOI: https://doi.org/10.1515/zna-2026-0002. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_03086.QuadraticPositivity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Mixed Initial Environment States and Semigroup Comparisons

Formalization of the mixed initial environment extension in Subsection 6.3 and
the second-order semigroup comparisons in the Introduction, Subsections 6.2–6.3, and Section 7
of `GCI_8.tex`
(arXiv:2408.03086) under standard Lean axioms.

## Main declarations

- **Spectral convex decomposition and environment linearity**:
  `exists_isDensityOp_eq_convex_sum_pure`, `openSystemEvolutionOp_sum_env`,
  `gksMatrix_openSystemEvolutionOp_sum_env`, `gksFirstOrder_sum_env`, `gksSecondOrder_sum_env`.
- **Mixed-environment quadratic positivity**: `quadratic_gks_mixed_env_asymptotic_posSemidef`,
  `quadratic_gks_mixed_env_posSemidef_of_dissipative`,
  `quadratic_gks_mixed_env_posDef_of_dissipative`.
- **Semigroup comparisons and second-order obstruction**: `HasSuperOpDerivAt.comp_const_left`,
  `semigroup_secondDeriv_eq_sq`, `semigroup_nonvanishing_gksSecondOrder_witness`,
  `non_semigroup_of_dissipativeGramMatrix_ne_zero`, `non_semigroup_openSystem_n2_m2_witness`.

## Source correspondence

Cites `GCI_8.tex`: Introduction (`quadratic_gks_mixed_env_*`,
`semigroup_secondDeriv_eq_sq`), Subsection 6.2, Subsection 6.3,
(`quadratic_gks_mixed_env_asymptotic_posSemidef`,
`quadratic_gks_mixed_env_posSemidef_of_dissipative`,
`quadratic_gks_mixed_env_posDef_of_dissipative`), and Section 7.

## Formalization notes

- The Introduction and Subsection 6.3 state that in a dynamical semigroup
  approximation the reduced second time derivative vanishes and that a nonzero $g_2 t^2$ term
  corresponds to violating the semigroup property. `semigroup_secondDeriv_eq_sq` and
  `semigroup_nonvanishing_gksSecondOrder_witness` prove instead that smooth semigroups satisfy
  $\mathcal{V}''(0) = \mathcal{L}^2$ and an $N = 2$ unitary semigroup already has $g_2 \neq 0$,
  while `non_semigroup_of_dissipativeGramMatrix_ne_zero` and
  `non_semigroup_openSystem_n2_m2_witness` identify $D \neq 0$ as the genuine second-order
  semigroup obstruction.
-/

public section

noncomputable section

open scoped Asymptotics ComplexConjugate ComplexOrder InnerProductSpace Matrix Topology
  TensorProduct

namespace Papers.arxiv_2408_03086

/-! ### 1. Spectral convex decomposition of mixed environment density operators -/

section MixedEnvSpectral

private lemma trace_matrixUnitOp_self {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] [Fintype ι] (e : OrthonormalBasis ι ℂ H)
    (j : ι) : (matrixUnitOp e j j).trace ℂ H = 1 := by
  rw [← hsInner_one_left, ← hsInner_conj_symm, hsInner_matrixUnitOp_left]
  simp [inner_self_eq_norm_sq_to_K, e.orthonormal.1 j]

/-- Spectral convex decomposition of any finite-dimensional density operator: for every
`ρE : H_E →ₗ[ℂ] H_E` satisfying `IsDensityOp ρE`, there exist an orthonormal basis `eE` of `H_E`
and nonnegative weights `p` summing to `1` with
$\rho_E = \sum_j p_j |e_j\rangle\langle e_j|$. -/
theorem exists_isDensityOp_eq_convex_sum_pure {H_E : Type*} [NormedAddCommGroup H_E]
    [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] {ρE : H_E →ₗ[ℂ] H_E}
    (hρE : IsDensityOp ρE) :
    ∃ (eE : OrthonormalBasis (Fin (Module.finrank ℂ H_E)) ℂ H_E)
      (p : Fin (Module.finrank ℂ H_E) → ℝ),
      (∀ j, 0 ≤ p j) ∧ (∑ j, p j = 1) ∧ ρE = ∑ j, (p j : ℂ) • matrixUnitOp eE j j := by
  classical
  let d := Module.finrank ℂ H_E; let b := stdOrthonormalBasis ℂ H_E
  let M : Matrix (Fin d) (Fin d) ℂ := opToMatrix b ρE
  have hM : M.PosSemidef := (posSemidef_opToMatrix_iff b ρE).mpr hρE.1
  let hH := hM.isHermitian; let V := (hH.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℂ)
  let U_op : H_E →ₗ[ℂ] H_E := (opToMatrix b).symm V
  have hU_left : star U_op ∘ₗ U_op = 1 := by
    change star ((opToMatrix b).symm V) * (opToMatrix b).symm V = 1
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2, map_one]
  have hU_right : U_op ∘ₗ star U_op = 1 := by
    change (opToMatrix b).symm V * star ((opToMatrix b).symm V) = 1
    rw [← map_star, ← map_mul, Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2, map_one]
  let U_iso : H_E ≃ₗᵢ[ℂ] H_E :=
    { toFun x := U_op x, invFun x := (star U_op) x
      map_add' := U_op.map_add, map_smul' := U_op.map_smul
      left_inv x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hU_left x
      right_inv x := by simpa [LinearMap.comp_apply] using LinearMap.congr_fun hU_right x
      norm_map' x := by
        have hx : (star U_op) (U_op x) = x := by
          simpa [LinearMap.comp_apply] using LinearMap.congr_fun hU_left x
        have h_in : ⟪U_op x, U_op x⟫_ℂ = ⟪x, x⟫_ℂ := by
          rw [← LinearMap.adjoint_inner_right, ← LinearMap.star_eq_adjoint, hx]
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← RCLike.ofReal_inj (K := ℂ)]
        simpa [inner_self_eq_norm_sq_to_K] using h_in }
  let eE : OrthonormalBasis (Fin d) ℂ H_E := b.map U_iso
  have hconj_unit (j : Fin d) :
      U_op ∘ₗ matrixUnitOp b j j ∘ₗ star U_op = matrixUnitOp eE j j := by
    refine LinearMap.ext fun v ↦ ?_
    simp only [LinearMap.comp_apply, matrixUnitOp_apply, map_smul,
      show eE j = U_op (b j) from by rw [OrthonormalBasis.map_apply]; rfl]
    rw [LinearMap.star_eq_adjoint, LinearMap.adjoint_inner_right]
  let lam : Fin d → ℝ := hH.eigenvalues; let D := Matrix.diagonal fun j ↦ (lam j : ℂ)
  have hspec : M = V * D * star V := by
    have hs := hH.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hs; exact hs
  have hD_op : (opToMatrix b).symm D = ∑ j : Fin d, (lam j : ℂ) • matrixUnitOp b j j := by
    rw [StarAlgEquiv.symm_apply_eq, map_sum]; simp_rw [map_smul, opToMatrix_matrixUnitOp]
    ext i k; simp only [D, Matrix.diagonal_apply, Matrix.sum_apply, Matrix.smul_apply,
      Matrix.single_apply, smul_eq_mul]
    by_cases hik : i = k
    · subst hik; simp only [↓reduceIte]
      rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
    · simp only [hik, ↓reduceIte]
      exact (Finset.sum_eq_zero fun j _ ↦ by by_cases hij : j = i <;> simp [hij, hik]).symm
  have hρE_eq : ρE = ∑ j : Fin d, (lam j : ℂ) • matrixUnitOp eE j j := by
    calc ρE = (opToMatrix b).symm M := (StarAlgEquiv.symm_apply_apply (opToMatrix b) ρE).symm
      _ = U_op ∘ₗ (opToMatrix b).symm D ∘ₗ star U_op := by
          change _ = U_op * (opToMatrix b).symm D * star U_op
          dsimp only [U_op]; rw [hspec, ← map_star, ← map_mul, ← map_mul]
      _ = U_op ∘ₗ (∑ j : Fin d, (lam j : ℂ) • matrixUnitOp b j j) ∘ₗ star U_op := by rw [hD_op]
      _ = ∑ j : Fin d, (lam j : ℂ) • matrixUnitOp eE j j := by
          refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.sum_apply,
            LinearMap.smul_apply, map_sum, map_smul]
          exact Finset.sum_congr rfl fun j _ ↦
            congrArg ((lam j : ℂ) • ·) (LinearMap.congr_fun (hconj_unit j) v)
  have hsum_c : (∑ j : Fin d, (lam j : ℂ)) = 1 := by
    have htr := congrArg (fun T : H_E →ₗ[ℂ] H_E ↦ T.trace ℂ H_E) hρE_eq
    rw [hρE.2, map_sum] at htr
    simp_rw [map_smul, trace_matrixUnitOp_self eE, smul_eq_mul, mul_one] at htr; exact htr.symm
  exact ⟨eE, lam, fun j ↦ hM.eigenvalues_nonneg j,
    by simpa [Complex.re_sum] using congrArg Complex.re hsum_c, hρE_eq⟩

end MixedEnvSpectral

/-! ### 2. Linearity in $\rho_E(0)$ and mixed-environment quadratic positivity -/

section MixedEnvQuadraticPositivity

private lemma tensorMap_smul_right {H H_E : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup H_E] [Module ℂ H_E] (A : H →ₗ[ℂ] H) (c : ℂ) (B : H_E →ₗ[ℂ] H_E) :
    TensorProduct.map A (c • B) = c • TensorProduct.map A B :=
  TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_smul]

private lemma tensorMap_sum_right {H H_E ι : Type*} [AddCommGroup H] [Module ℂ H]
    [AddCommGroup H_E] [Module ℂ H_E] [Fintype ι] (A : H →ₗ[ℂ] H) (B : ι → H_E →ₗ[ℂ] H_E) :
    TensorProduct.map A (∑ j : ι, B j) = ∑ j : ι, TensorProduct.map A (B j) :=
  TensorProduct.ext' fun _ _ ↦ by simp [TensorProduct.tmul_sum]

private lemma gksMatrix_smul_env {H α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] (F : α → H →ₗ[ℂ] H) (c : ℂ) (ℰ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksMatrix F (c • ℰ) = c • gksMatrix F ℰ := by ext a b; simp [gksMatrix_apply]

private lemma gksMatrix_sum_env {H α ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] [Fintype ι] (F : α → H →ₗ[ℂ] H)
    (ℰ : ι → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)) :
    gksMatrix F (∑ j : ι, ℰ j) = ∑ j : ι, gksMatrix F (ℰ j) := by
  classical
  ext a b; simp only [gksMatrix_apply, Matrix.sum_apply]
  let s : Finset ι := Finset.univ
  change superHSInner (gksFamily F a b) (∑ j ∈ s, ℰ j) =
    ∑ j ∈ s, superHSInner (gksFamily F a b) (ℰ j)
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [← zero_smul ℂ (0 : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)), superHSInner_smul_right, zero_mul]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, superHSInner_add_right, ih, Finset.sum_insert hj]

private lemma opCommutator_sum_right' {M ι : Type*} [AddCommGroup M] [Module ℂ M] [Fintype ι]
    (A : M →ₗ[ℂ] M) (B : ι → M →ₗ[ℂ] M) :
    opCommutator A (∑ j : ι, B j) = ∑ j : ι, opCommutator A (B j) := by
  ext v; simp [opCommutator_def, Finset.sum_sub_distrib]

private lemma opCommutator_smul_right' {M : Type*} [AddCommGroup M] [Module ℂ M]
    (c : ℂ) (A B : M →ₗ[ℂ] M) : opCommutator A (c • B) = c • opCommutator A B := by
  ext v; simp [opCommutator_def, smul_sub]

/-- Linearity of `openSystemEvolutionOp` in the initial environment operator $\rho_E(0)$. -/
theorem openSystemEvolutionOp_sum_env {H H_E ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι]
    (U : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) (c : ι → ℂ) (ρE : ι → H_E →ₗ[ℂ] H_E) :
    openSystemEvolutionOp U (∑ j, c j • ρE j) = ∑ j, c j • openSystemEvolutionOp U (ρE j) := by
  refine LinearMap.ext fun ρ₀ ↦ ?_
  rw [openSystemEvolutionOp_apply, tensorMap_sum_right]; simp_rw [tensorMap_smul_right]
  have hcomp : U ∘ₗ (∑ j : ι, c j • TensorProduct.map ρ₀ (ρE j)) ∘ₗ star U =
      ∑ j : ι, c j • (U ∘ₗ TensorProduct.map ρ₀ (ρE j) ∘ₗ star U) := by
    refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, map_sum, map_smul]
  rw [hcomp, map_sum]; refine LinearMap.ext fun v ↦ ?_
  simp only [map_smul, LinearMap.sum_apply, LinearMap.smul_apply, openSystemEvolutionOp_apply]

/-- Linearity of the evolved GKS matrix in the initial environment operator $\rho_E(0)$. -/
theorem gksMatrix_openSystemEvolutionOp_sum_env {H H_E α ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι]
    (F : α → H →ₗ[ℂ] H) (U : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (c : ι → ℂ) (ρE : ι → H_E →ₗ[ℂ] H_E) :
    gksMatrix F (openSystemEvolutionOp U (∑ j, c j • ρE j)) =
      ∑ j, c j • gksMatrix F (openSystemEvolutionOp U (ρE j)) := by
  rw [openSystemEvolutionOp_sum_env, gksMatrix_sum_env]
  exact Finset.sum_congr rfl fun j _ ↦ gksMatrix_smul_env F (c j) (openSystemEvolutionOp U (ρE j))

/-- Linearity of `gksFirstOrder` in the initial environment operator $\rho_E(0)$. -/
theorem gksFirstOrder_sum_env {H H_E α ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι]
    (F : α → H →ₗ[ℂ] H) (K₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (c : ι → ℂ) (ρE : ι → H_E →ₗ[ℂ] H_E) :
    gksFirstOrder F K₀ (∑ j, c j • ρE j) = ∑ j, c j • gksFirstOrder F K₀ (ρE j) := by
  have hlin : reducedFirstDerivOp K₀ (∑ j, c j • ρE j) =
      ∑ j, c j • reducedFirstDerivOp K₀ (ρE j) := by
    refine LinearMap.ext fun ρ₀ ↦ ?_; rw [reducedFirstDerivOp_apply, tensorMap_sum_right]
    simp_rw [tensorMap_smul_right, opCommutator_sum_right', opCommutator_smul_right', map_sum,
      map_smul, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.neg_apply, reducedFirstDerivOp_apply, smul_neg]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm Complex.I (c j)]
  rw [gksFirstOrder_def, hlin, gksMatrix_sum_env]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [gksMatrix_smul_env, gksFirstOrder_def]

/-- Linearity of `gksSecondOrder` in the initial environment operator $\rho_E(0)$. -/
theorem gksSecondOrder_sum_env {H H_E α ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι]
    (F : α → H →ₗ[ℂ] H) (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E))
    (c : ι → ℂ) (ρE : ι → H_E →ₗ[ℂ] H_E) :
    gksSecondOrder F K₀ K'₀ (∑ j, c j • ρE j) = ∑ j, c j • gksSecondOrder F K₀ K'₀ (ρE j) := by
  have hlin : reducedSecondDerivOp K₀ K'₀ (∑ j, c j • ρE j) =
      ∑ j, c j • reducedSecondDerivOp K₀ K'₀ (ρE j) := by
    refine LinearMap.ext fun ρ₀ ↦ ?_; rw [reducedSecondDerivOp_apply, tensorMap_sum_right]
    simp_rw [tensorMap_smul_right, opCommutator_sum_right', opCommutator_smul_right', map_sum,
      map_smul, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      LinearMap.sub_apply, LinearMap.neg_apply, reducedSecondDerivOp_apply, smul_sub, smul_neg]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_comm (c j) Complex.I]
  rw [gksSecondOrder_def, hlin, gksMatrix_sum_env]
  simp_rw [gksMatrix_smul_env, gksSecondOrder_def, Finset.smul_sum, smul_smul, mul_comm (2⁻¹ : ℂ)]

private lemma sum_filter_pos_smul {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (p : ι → ℝ) (hp_nn : ∀ j, 0 ≤ p j) (f : ι → E) :
    (∑ j ∈ Finset.univ.filter (fun j ↦ 0 < p j), p j • f j) = ∑ j : ι, p j • f j := by
  refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hjS ↦ ?_
  simp [le_antisymm (not_lt.mp fun h ↦ hjS (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩))
    (hp_nn j)]

private lemma sum_quadratic_gks_pure {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    [Fintype ιE] (F : Option ι₀ → H →ₗ[ℂ] H) (eE : OrthonormalBasis ιE ℂ H_E)
    (K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)) {p : ιE → ℝ} (hp_sum : ∑ j, p j = 1)
    {ρE : H_E →ₗ[ℂ] H_E} (hρE : ρE = ∑ j, (p j : ℂ) • matrixUnitOp eE j j) (t : ℝ) :
    (∑ j : ιE, (p j : ℝ) • (gksZeroOrder F + (t : ℂ) • gksFirstOrder F K₀ (matrixUnitOp eE j j) +
      ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ (matrixUnitOp eE j j))) =
    gksZeroOrder F + (t : ℂ) • gksFirstOrder F K₀ ρE +
      ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ ρE := by
  have hsum_c : (∑ j : ιE, (p j : ℂ)) = 1 := by exact_mod_cast hp_sum
  simp_rw [← Complex.coe_smul, smul_add, Finset.sum_add_distrib, ← Finset.sum_smul]
  have hg1 : (∑ j : ιE, (p j : ℂ) • ((t : ℂ) • gksFirstOrder F K₀ (matrixUnitOp eE j j))) =
      (t : ℂ) • gksFirstOrder F K₀ ρE := by
    simp_rw [fun j ↦ smul_comm (p j : ℂ) (t : ℂ) (gksFirstOrder F K₀ (matrixUnitOp eE j j)),
      ← Finset.smul_sum, ← gksFirstOrder_sum_env, ← hρE]
  have hg2 : (∑ j : ιE, (p j : ℂ) •
        (((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ (matrixUnitOp eE j j))) =
      ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ ρE := by
    simp_rw [fun j ↦ smul_comm (p j : ℂ) ((t ^ 2 : ℝ) : ℂ)
      (gksSecondOrder F K₀ K'₀ (matrixUnitOp eE j j)), ← Finset.smul_sum,
      ← gksSecondOrder_sum_env, ← hρE]
  rw [hsum_c, one_smul, hg1, hg2]

/-- Asymptotic $O(|t|^3)$ positive semidefiniteness of the truncated quadratic GKS matrix
$Q(t) = g_0 + t g_1 + t^2 g_2$ for an arbitrary mixed initial environment density operator
$\rho_E(0)$ (, end of ). -/
theorem quadratic_gks_mixed_env_asymptotic_posSemidef {H H_E ι₀ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [DecidableEq ι₀]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) {K₀ K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)}
    (hK₀ : IsSelfAdjoint K₀) (hK'₀ : IsSelfAdjoint K'₀) {ρE : H_E →ₗ[ℂ] H_E}
    (hρE : IsDensityOp ρE) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in 𝓝 (0 : ℝ),
      (gksZeroOrder F + (t : ℂ) • gksFirstOrder F K₀ ρE +
        ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ ρE +
        ((C * |t| ^ 3 : ℝ) : ℂ) • (1 : Matrix (Option ι₀) (Option ι₀) ℂ)).PosSemidef := by
  classical
  have : Finite (Option ι₀) := hF.1.1.linearIndependent.finite
  have : Finite ι₀ := Finite.of_injective some (Option.some_injective ι₀)
  let : Fintype ι₀ := Fintype.ofFinite ι₀
  have : Nontrivial H_E := by
    by_contra h; rw [not_nontrivial_iff_subsingleton] at h
    have htr := hρE.2; rw [Subsingleton.elim ρE 0, map_zero] at htr; exact zero_ne_one htr
  obtain ⟨eE, p, hp_nn, hp_sum, hρE_eq⟩ := exists_isDensityOp_eq_convex_sum_pure hρE
  obtain ⟨h, hE, v, _, hv, htotal_sa, hg1_eq, hg2_eq⟩ :=
    exists_totalHamiltonian_eq_of_isSelfAdjoint hF hFsa eE hK₀
  let Kt := totalHamiltonian F eE h hE v
  choose C_j hC_nn h_pure_ev using fun j : Fin (Module.finrank ℂ H_E) ↦
    quadratic_gks_asymptotic_posSemidef hF hFsa eE h hE hv htotal_sa hK'₀ j
  let C : ℝ := ∑ j, p j * C_j j
  refine ⟨C, Finset.sum_nonneg fun j _ ↦ mul_nonneg (hp_nn j) (hC_nn j), ?_⟩
  filter_upwards [Filter.eventually_all.mpr h_pure_ev] with t ht
  have hsum_psd := Matrix.posSemidef_sum Finset.univ fun j _ ↦ (ht j).smul (hp_nn j)
  have hmain := sum_quadratic_gks_pure F eE Kt K'₀ hp_sum hρE_eq t
  rw [← hg1_eq ρE, ← hg2_eq K'₀ ρE] at hmain
  have hC_sum : (∑ j, (p j : ℝ) • (((C_j j * |t| ^ 3 : ℝ) : ℂ) •
        (1 : Matrix (Option ι₀) (Option ι₀) ℂ))) =
      ((C * |t| ^ 3 : ℝ) : ℂ) • (1 : Matrix (Option ι₀) (Option ι₀) ℂ) := by
    simp_rw [← Complex.coe_smul, smul_smul, ← Finset.sum_smul]
    congr 1; dsimp only [C]; push_cast; rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [Finset.sum_congr rfl fun j _ ↦ smul_add (p j : ℝ) _ _, Finset.sum_add_distrib,
    hmain, hC_sum] at hsum_psd; exact hsum_psd

/-- When every populated pure component $j$ ($p_j > 0$) of a mixed environment state
$\rho_E = \sum_j p_j |j\rangle\langle j|$ has strictly positive definite dissipative Gram matrix
`dissipativeGramMatrix v j`, the quadratic GKS matrix $Q(t) = g_0 + t g_1 + t^2 g_2$ is positive
semidefinite on a neighborhood of $t = 0$. -/
theorem quadratic_gks_mixed_env_posSemidef_of_dissipative {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀]
    [Fintype ιE] [DecidableEq ιE] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ)
    (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ} (hv : ∀ α p, v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) {p : ιE → ℝ}
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) {ρE : H_E →ₗ[ℂ] H_E}
    (hρE : ρE = ∑ j, (p j : ℂ) • matrixUnitOp eE j j)
    (hD : ∀ j, 0 < p j → (dissipativeGramMatrix v j).PosDef) :
    ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (gksZeroOrder F +
      (t : ℂ) • gksFirstOrder F (totalHamiltonian F eE h hE v) ρE +
      ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ ρE).PosSemidef := by
  classical
  let K₀ := totalHamiltonian F eE h hE v; let S := Finset.univ.filter fun j ↦ 0 < p j
  let Q : ιE → ℝ → Matrix (Option ι₀) (Option ι₀) ℂ := fun j t ↦ gksZeroOrder F +
    (t : ℂ) • gksFirstOrder F K₀ (matrixUnitOp eE j j) +
    ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ (matrixUnitOp eE j j)
  have h_pure (j : S) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (Q j.1 t).PosSemidef :=
    quadratic_gks_posSemidef_of_dissipative hF hFsa eE h hE hv hKsa hK'sa j.1
      (hD j.1 (Finset.mem_filter.mp j.2).2)
  filter_upwards [Filter.eventually_all.mpr h_pure] with t ht
  rw [← sum_quadratic_gks_pure F eE K₀ K'₀ hp_sum hρE t,
    ← sum_filter_pos_smul p hp_nn (fun j ↦ Q j t)]
  exact Matrix.posSemidef_sum S fun j hj ↦ (ht ⟨j, hj⟩).smul (hp_nn j)

/-- When every populated pure component $j$ ($p_j > 0$) of a mixed environment state
$\rho_E = \sum_j p_j |j\rangle\langle j|$ has strictly positive definite dissipative Gram matrix
`dissipativeGramMatrix v j`, the quadratic GKS matrix $Q(t) = g_0 + t g_1 + t^2 g_2$ is strictly
positive definite for all sufficiently small nonzero $t \neq 0$. -/
theorem quadratic_gks_mixed_env_posDef_of_dissipative {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E] [Fintype ι₀]
    [Fintype ιE] [DecidableEq ιE] {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E) (h : ι₀ → ℝ)
    (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ} (hv : ∀ α p, v α p = star (v α p.swap))
    (hKsa : IsSelfAdjoint (totalHamiltonian F eE h hE v))
    {K'₀ : (H ⊗[ℂ] H_E) →ₗ[ℂ] (H ⊗[ℂ] H_E)} (hK'sa : IsSelfAdjoint K'₀) {p : ιE → ℝ}
    (hp_nn : ∀ j, 0 ≤ p j) (hp_sum : ∑ j, p j = 1) {ρE : H_E →ₗ[ℂ] H_E}
    (hρE : ρE = ∑ j, (p j : ℂ) • matrixUnitOp eE j j)
    (hD : ∀ j, 0 < p j → (dissipativeGramMatrix v j).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℝ), |t| < δ → t ≠ 0 → (gksZeroOrder F +
      (t : ℂ) • gksFirstOrder F (totalHamiltonian F eE h hE v) ρE +
      ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F (totalHamiltonian F eE h hE v) K'₀ ρE).PosDef := by
  classical
  let K₀ := totalHamiltonian F eE h hE v; let S := Finset.univ.filter fun j ↦ 0 < p j
  let Q : ιE → ℝ → Matrix (Option ι₀) (Option ι₀) ℂ := fun j t ↦ gksZeroOrder F +
    (t : ℂ) • gksFirstOrder F K₀ (matrixUnitOp eE j j) +
    ((t ^ 2 : ℝ) : ℂ) • gksSecondOrder F K₀ K'₀ (matrixUnitOp eE j j)
  have hS_ne : S.Nonempty := by
    by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
    have hp0 : ∀ j, p j = 0 := fun j ↦ le_antisymm (not_lt.mp fun hpos ↦ by
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hpos⟩
      rw [hno] at hjS; exact Finset.notMem_empty j hjS) (hp_nn j)
    simp [hp0] at hp_sum
  choose δ_j hδ_pos hδ_pd using fun j : S ↦
    quadratic_gks_posDef_of_dissipative hF hFsa eE h hE hv hKsa hK'sa j.1
      (hD j.1 (Finset.mem_filter.mp j.2).2)
  let δ : ℝ := S.attach.inf' (Finset.attach_nonempty_iff.mpr hS_ne) δ_j
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' (Finset.attach_nonempty_iff.mpr hS_ne) δ_j
  refine ⟨δ, by change 0 < S.attach.inf' _ δ_j; rw [hj₀]; exact hδ_pos j₀, fun t ht ht0 ↦ ?_⟩
  rw [← sum_quadratic_gks_pure F eE K₀ K'₀ hp_sum hρE t,
    ← sum_filter_pos_smul p hp_nn (fun j ↦ Q j t)]
  have hterm_pd (j : ιE) (hj : j ∈ S) : ((p j : ℝ) • Q j t).PosDef :=
    (hδ_pd ⟨j, hj⟩ t (lt_of_lt_of_le ht (Finset.inf'_le δ_j (Finset.mem_attach S ⟨j, hj⟩)))
      ht0).smul (Finset.mem_filter.mp hj).2
  obtain ⟨k₀, hk₀⟩ := hS_ne
  rw [← Finset.add_sum_erase S (fun j ↦ (p j : ℝ) • Q j t) hk₀]
  exact (hterm_pd k₀ hk₀).add_posSemidef
    (Matrix.posSemidef_sum _ fun j hj ↦ (hterm_pd j (Finset.mem_of_mem_erase hj)).posSemidef)

end MixedEnvQuadraticPositivity

/-! ### 3. Semigroup comparison and second-order non-Markovian obstruction -/

section SemigroupComparison

/-- Left composition with a constant linear superoperator commutes with `HasSuperOpDerivAt`. -/
theorem HasSuperOpDerivAt.comp_const_left {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [FiniteDimensional ℂ H] (ℒ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H))
    {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {𝒱' : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} {t : ℝ}
    (h : HasSuperOpDerivAt 𝒱 𝒱' t) : HasSuperOpDerivAt (fun s ↦ ℒ ∘ₗ 𝒱 s) (ℒ ∘ₗ 𝒱') t := by
  rw [hasSuperOpDerivAt_iff] at h ⊢; intro X Y
  simpa only [LinearMap.comp_apply, ← hsInner_superAdjoint_left] using h (superAdjoint ℒ X) Y

/-- Second time derivative of a differentiable semigroup at $t = 0$: if $\mathcal{V}(0) =
\mathrm{id}$ and $\mathcal{V}'(0) = \mathcal{L} \mathcal{V}(0)$, then $\mathcal{V}'(0) =
\mathcal{L}$ and $\left.\frac{d}{dt}\right|_{t=0}(\mathcal{L} \mathcal{V}(t)) = \mathcal{L}^2$.
-/
theorem semigroup_secondDeriv_eq_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [FiniteDimensional ℂ H] {𝒱 : ℝ → (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)}
    {ℒ : (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H)} (h0 : 𝒱 0 = LinearMap.id)
    (hderiv : HasSuperOpDerivAt 𝒱 (ℒ ∘ₗ 𝒱 0) 0) :
    HasSuperOpDerivAt 𝒱 ℒ 0 ∧ HasSuperOpDerivAt (fun s ↦ ℒ ∘ₗ 𝒱 s) (ℒ ∘ₗ ℒ) 0 :=
  let h1 : HasSuperOpDerivAt 𝒱 ℒ 0 := by simpa only [h0, LinearMap.comp_id] using hderiv
  ⟨h1, h1.comp_const_left ℒ⟩

private lemma sqrt2_complex_sq : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private def expHalfOp {M : Type*} [AddCommGroup M] [Module ℂ M] (A : M →ₗ[ℂ] M) (t : ℝ) :
    M →ₗ[ℂ] M :=
  (Real.cos (t / Real.sqrt 2) : ℂ) • (1 : M →ₗ[ℂ] M) -
    (Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin (t / Real.sqrt 2) : ℂ)) • A

private lemma expHalfOp_zero {M : Type*} [AddCommGroup M] [Module ℂ M] (A : M →ₗ[ℂ] M) :
    expHalfOp A 0 = 1 := by simp [expHalfOp]

private lemma star_expHalfOp {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [FiniteDimensional ℂ M] {A : M →ₗ[ℂ] M} (hA : IsSelfAdjoint A) (t : ℝ) :
    star (expHalfOp A t) = expHalfOp A (-t) := by
  simp only [expHalfOp, star_sub, star_smul, star_one, hA.star_eq, neg_div, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_neg, Complex.star_def, map_mul, Complex.conj_I,
    Complex.conj_ofReal]
  refine LinearMap.ext fun v ↦ ?_; simp only [LinearMap.sub_apply, LinearMap.smul_apply]; module

private lemma expHalfOp_comp {M : Type*} [AddCommGroup M] [Module ℂ M] {A : M →ₗ[ℂ] M}
    (hA2 : A ∘ₗ A = (2⁻¹ : ℂ) • (1 : M →ₗ[ℂ] M)) (s t : ℝ) :
    expHalfOp A s ∘ₗ expHalfOp A t = expHalfOp A (s + t) := by
  let c : ℝ → ℂ := fun u ↦ (Real.cos (u / Real.sqrt 2) : ℂ)
  let k : ℝ → ℂ := fun u ↦ Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin (u / Real.sqrt 2) : ℂ)
  have hI2s : (Complex.I * (Real.sqrt 2 : ℂ)) * (Complex.I * (Real.sqrt 2 : ℂ)) * 2⁻¹ = -1 := by
    calc _ = (Complex.I * Complex.I) * ((Real.sqrt 2 : ℂ) * Real.sqrt 2) * 2⁻¹ := by ring
      _ = -1 := by rw [Complex.I_mul_I, sqrt2_complex_sq]; norm_num
  have hc_add : c s * c t + k s * k t * (2⁻¹ : ℂ) = c (s + t) := by
    simp only [c, k, add_div, Real.cos_add, Complex.ofReal_sub, Complex.ofReal_mul]
    calc _ = c s * c t + ((Complex.I * Real.sqrt 2) * (Complex.I * Real.sqrt 2) * 2⁻¹) *
          ((Real.sin (s / Real.sqrt 2) : ℂ) * Real.sin (t / Real.sqrt 2)) := by ring
      _ = _ := by rw [hI2s]; ring
  have hk_add : k s * c t + c s * k t = k (s + t) := by
    simp only [c, k, add_div, Real.sin_add, Complex.ofReal_add, Complex.ofReal_mul]; ring
  refine LinearMap.ext fun v ↦ ?_
  have hAA : A (A v) = (2⁻¹ : ℂ) • v := by
    simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_eq_id,
      LinearMap.id_apply] using LinearMap.congr_fun hA2 v
  change (c s • (1 : M →ₗ[ℂ] M) - k s • A) (c t • v - k t • A v) = c (s + t) • v - k (s + t) • A v
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_eq_id, LinearMap.id_apply,
    map_sub, map_smul, hAA, smul_smul]; rw [← hc_add, ← hk_add]; module

private lemma isUnitaryOp_expHalfOp {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [FiniteDimensional ℂ M] {A : M →ₗ[ℂ] M} (hA : IsSelfAdjoint A)
    (hA2 : A ∘ₗ A = (2⁻¹ : ℂ) • (1 : M →ₗ[ℂ] M)) (t : ℝ) : IsUnitaryOp (expHalfOp A t) := by
  rw [isUnitaryOp_iff, star_expHalfOp hA, expHalfOp_comp hA2, expHalfOp_comp hA2, neg_add_cancel,
    add_neg_cancel, expHalfOp_zero]; exact ⟨rfl, rfl⟩

private lemma hasOpDerivAt_expHalfOp {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    [FiniteDimensional ℂ M] {A : M →ₗ[ℂ] M} (hA2 : A ∘ₗ A = (2⁻¹ : ℂ) • (1 : M →ₗ[ℂ] M))
    (t : ℝ) : HasOpDerivAt (expHalfOp A) (-(Complex.I • (A ∘ₗ expHalfOp A t))) t := by
  have hs2_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / Real.sqrt 2) (Real.sqrt 2)⁻¹ t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id t).mul_const (Real.sqrt 2)⁻¹
  have hd_cos : HasDerivAt (fun s : ℝ ↦ (Real.cos (s / Real.sqrt 2) : ℂ))
      (((-Real.sin (t / Real.sqrt 2) * (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_cos _).comp t hdiv)
  have hd_sin : HasDerivAt (fun s : ℝ ↦ (Real.sin (s / Real.sqrt 2) : ℂ))
      (((Real.cos (t / Real.sqrt 2) * (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ((Real.hasDerivAt_sin _).comp t hdiv)
  have hderiv := (HasOpDerivAt.smul_const hd_cos (1 : M →ₗ[ℂ] M)).sub
    (HasOpDerivAt.smul_const (hd_sin.const_mul (Complex.I * (Real.sqrt 2 : ℂ))) A)
  change HasOpDerivAt (expHalfOp A) _ t at hderiv
  have hc1 : -((Real.sin (t / Real.sqrt 2) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) =
      Complex.I * (Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin (t / Real.sqrt 2) : ℂ) * 2⁻¹) := by
    have hs := mul_inv_cancel₀ hs2_ne
    calc _ = (Complex.I * Complex.I) * ((Real.sqrt 2 : ℂ) * Real.sqrt 2 * 2⁻¹) *
          (Real.sin (t / Real.sqrt 2) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹ := by
          rw [Complex.I_mul_I, sqrt2_complex_sq]; ring
      _ = Complex.I * (Complex.I * (Real.sqrt 2 : ℂ) * (Real.sin (t / Real.sqrt 2) : ℂ) * 2⁻¹) *
            ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) := by ring
      _ = _ := by rw [hs, mul_one]
  have hc2 : Complex.I * (Real.sqrt 2 : ℂ) *
      ((Real.cos (t / Real.sqrt 2) : ℂ) * (Real.sqrt 2 : ℂ)⁻¹) =
      Complex.I * (Real.cos (t / Real.sqrt 2) : ℂ) := by
    rw [mul_assoc, mul_left_comm _ (Real.cos (t / Real.sqrt 2) : ℂ), mul_inv_cancel₀ hs2_ne,
      mul_one]
  have hrhs : (((-Real.sin (t / Real.sqrt 2) * (Real.sqrt 2)⁻¹ : ℝ)) : ℂ) • (1 : M →ₗ[ℂ] M) -
      (Complex.I * (Real.sqrt 2 : ℂ) *
        (((Real.cos (t / Real.sqrt 2) * (Real.sqrt 2)⁻¹ : ℝ)) : ℂ)) • A =
      -(Complex.I • (A ∘ₗ expHalfOp A t)) := by
    refine LinearMap.ext fun v ↦ ?_
    have hAA : A (A v) = (2⁻¹ : ℂ) • v := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_eq_id,
        LinearMap.id_apply] using LinearMap.congr_fun hA2 v
    simp only [expHalfOp, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
      LinearMap.comp_apply, Module.End.one_eq_id, LinearMap.id_apply, map_sub, map_smul, hAA,
      smul_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_inv]
    rw [neg_mul, hc1, hc2]; module
  exact hrhs ▸ hderiv

private lemma pauliOpONB_one_comp_self :
    pauliOpONB 1 ∘ₗ pauliOpONB 1 =
      (2⁻¹ : ℂ) • (1 : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)) := by
  rw [pauliOpONB_def, ← opToMatrix_basisFun_symm (pauliONBMat 1)]
  change (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ)).symm (pauliONBMat 1) *
    (opToMatrix (EuclideanSpace.basisFun (Fin 2) ℂ)).symm (pauliONBMat 1) = (2⁻¹ : ℂ) • 1
  have hs2 : ((Real.sqrt 2)⁻¹ : ℂ) * ((Real.sqrt 2)⁻¹ : ℂ) = 2⁻¹ := by
    rw [← mul_inv, sqrt2_complex_sq]
  have hsq : pauliONBMat 1 * pauliONBMat 1 = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [pauliONBMat_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hs2,
      TauCeti.pauli_mul_self]; simp [dotProduct, Fin.sum_univ_three]
  rw [← map_mul, hsq, map_smul, map_one]

/-- Concrete $N = 2$ unitary semigroup witness with nonvanishing second-order GKS matrix:
on `EuclideanSpace ℂ (Fin 2)`, the unitary conjugation semigroup
$\mathcal{V}(t)(\rho) = U_S(t)\rho U_S(t)^*$ generated by
$\mathcal{L}(\rho) = -\mathrm{i}[F_1, \rho]$ satisfies $\mathcal{V}(0) = \mathrm{id}$,
$\mathcal{V}(s)\mathcal{V}(t) = \mathcal{V}(s + t)$, CPTP, and $\mathcal{V}'(t) =
\mathcal{L}\mathcal{V}(t)$, while $\frac{1}{2} G(\mathcal{L}^2) \neq 0$. -/
theorem semigroup_nonvanishing_gksSecondOrder_witness :
    let H2 := EuclideanSpace ℂ (Fin 2)
    let F1 := pauliOpONB 1
    let ℒ : (H2 →ₗ[ℂ] H2) →ₗ[ℂ] (H2 →ₗ[ℂ] H2) :=
      { toFun ρ := -(Complex.I • opCommutator F1 ρ)
        map_add' ρ₁ ρ₂ := by refine LinearMap.ext fun v ↦ ?_; simp [opCommutator_def]; module
        map_smul' c ρ := by refine LinearMap.ext fun v ↦ ?_; simp [opCommutator_def]; module }
    ∃ (U_S : ℝ → H2 →ₗ[ℂ] H2),
      let 𝒱 : ℝ → (H2 →ₗ[ℂ] H2) →ₗ[ℂ] (H2 →ₗ[ℂ] H2) :=
        fun t ↦ krausSumOp (fun _ : Fin 1 ↦ U_S t)
      U_S 0 = 1 ∧ (∀ t : ℝ, IsUnitaryOp (U_S t)) ∧
      (∀ t : ℝ, HasOpDerivAt U_S (-(Complex.I • (F1 ∘ₗ U_S t))) t) ∧
      𝒱 0 = LinearMap.id ∧ (∀ s t : ℝ, 𝒱 s ∘ₗ 𝒱 t = 𝒱 (s + t)) ∧
      (∀ t : ℝ, IsCompletelyPositive (𝒱 t) ∧ IsTracePreservingOp (𝒱 t)) ∧
      (∀ t : ℝ, HasSuperOpDerivAt 𝒱 (ℒ ∘ₗ 𝒱 t) t) ∧
      ((2⁻¹ : ℂ) • gksMatrix pauliAdaptedONB (ℒ ∘ₗ ℒ)) none none = -1 ∧
      ((2⁻¹ : ℂ) • gksMatrix pauliAdaptedONB (ℒ ∘ₗ ℒ)) (some 0) (some 0) = 1 ∧
      (2⁻¹ : ℂ) • gksMatrix pauliAdaptedONB (ℒ ∘ₗ ℒ) ≠ 0 := by
  intro H2 F1 ℒ
  let U_S : ℝ → H2 →ₗ[ℂ] H2 := expHalfOp F1
  have hF1sa : IsSelfAdjoint F1 := isSelfAdjoint_pauliOpONB 1
  have hF1sq : F1 ∘ₗ F1 = (2⁻¹ : ℂ) • (1 : H2 →ₗ[ℂ] H2) := pauliOpONB_one_comp_self
  have hg : gksMatrix pauliAdaptedONB (ℒ ∘ₗ ℒ) = Matrix.of fun a b : Option (Fin 3) ↦
      if a = none ∧ b = none then (-2 : ℂ) else if a = some 0 ∧ b = some 0 then 2 else 0 := by
    rw [gksMatrix_eq_iff isAdaptedHSOrthonormalBasis_pauliAdaptedONB.1]; intro ρ
    have hF0 : pauliAdaptedONB none = ((Real.sqrt 2 : ℂ)⁻¹) • (1 : H2 →ₗ[ℂ] H2) := by
      simpa [finrank_euclideanSpace] using isAdaptedHSOrthonormalBasis_pauliAdaptedONB.2
    have hF0_sq : pauliAdaptedONB none ∘ₗ ρ ∘ₗ star (pauliAdaptedONB none) = (2⁻¹ : ℂ) • ρ := by
      rw [pauliAdaptedONB_none, (isSelfAdjoint_pauliOpONB 0).star_eq, ← pauliAdaptedONB_none, hF0]
      have hs2 : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = 2⁻¹ := by
        rw [← mul_inv, sqrt2_complex_sq]
      refine LinearMap.ext fun v ↦ ?_; simp [LinearMap.comp_apply, smul_smul, hs2]
    have hFFv (v : H2) : F1 (F1 v) = (2⁻¹ : ℂ) • v := by
      simpa only [LinearMap.comp_apply, LinearMap.smul_apply, Module.End.one_eq_id,
        LinearMap.id_apply] using LinearMap.congr_fun hF1sq v
    have hL2 : (ℒ ∘ₗ ℒ) ρ = (-2 : ℂ) • (pauliAdaptedONB none ∘ₗ ρ ∘ₗ star (pauliAdaptedONB none)) +
        (2 : ℂ) • (pauliAdaptedONB (some 0) ∘ₗ ρ ∘ₗ star (pauliAdaptedONB (some 0))) := by
      have hF1_eq : pauliAdaptedONB (some 0) = F1 := pauliAdaptedONB_some 0
      rw [hF0_sq, hF1_eq, hF1sa.star_eq]
      refine LinearMap.ext fun v ↦ ?_
      simp only [ℒ, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply,
        LinearMap.smul_apply, LinearMap.add_apply, opCommutator_def, LinearMap.sub_apply,
        map_neg, map_smul, map_sub, hFFv, smul_sub, smul_neg, smul_smul, Complex.I_mul_I]
      module
    rw [hL2]; simp only [Fintype.sum_option, Fin.sum_univ_three, Matrix.of_apply, Fin.isValue,
      Option.some.injEq, reduceCtorEq, and_self, and_false, false_and, ↓reduceIte,
      show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, zero_smul, add_zero,
      zero_add]
  refine ⟨U_S, expHalfOp_zero F1, fun t ↦ isUnitaryOp_expHalfOp hF1sa hF1sq t,
    fun t ↦ hasOpDerivAt_expHalfOp hF1sq t, ?_, ?_, ?_, ?_, by simp [hg], by simp [hg], ?_⟩
  · refine LinearMap.ext fun ρ ↦ LinearMap.ext fun v ↦ ?_
    simp [krausSumOp_apply, U_S, expHalfOp_zero]
  · intro s t; refine LinearMap.ext fun ρ ↦ ?_
    simp only [LinearMap.comp_apply, krausSumOp_apply, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    have hcomp : U_S s ∘ₗ (U_S t ∘ₗ ρ ∘ₗ star (U_S t)) ∘ₗ star (U_S s) =
        (U_S s ∘ₗ U_S t) ∘ₗ ρ ∘ₗ star (U_S s ∘ₗ U_S t) := by
      change U_S s * (U_S t * ρ * star (U_S t)) * star (U_S s) =
        (U_S s * U_S t) * ρ * star (U_S s * U_S t); simp only [star_mul, mul_assoc]
    rw [hcomp, expHalfOp_comp hF1sq s t]
  · intro t; refine ⟨isCompletelyPositive_krausSumOp _, ?_⟩
    rw [isTracePreservingOp_krausSumOp_iff]
    simpa only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] using
      ((isUnitaryOp_iff _).mp (isUnitaryOp_expHalfOp hF1sa hF1sq t)).1
  · intro t; rw [hasSuperOpDerivAt_iff_forall_hasOpDerivAt]; intro ρ₀
    have hU := hasOpDerivAt_expHalfOp hF1sq t
    have hleft : HasOpDerivAt (fun s ↦ U_S s ∘ₗ ρ₀) (-(Complex.I • (F1 ∘ₗ U_S t)) ∘ₗ ρ₀) t := by
      simpa using hU.comp (HasOpDerivAt.const ρ₀ t)
    have hstar_val : star (-(Complex.I • (F1 ∘ₗ U_S t))) = Complex.I • (star (U_S t) ∘ₗ F1) := by
      change star (-(Complex.I • (F1 * U_S t))) = Complex.I • (star (U_S t) * F1)
      rw [star_neg, star_smul, star_mul, hF1sa.star_eq, Complex.star_def, Complex.conj_I,
        neg_smul, neg_neg]
    have heq : (-(Complex.I • (F1 ∘ₗ U_S t)) ∘ₗ ρ₀) ∘ₗ star (U_S t) +
        (U_S t ∘ₗ ρ₀) ∘ₗ (Complex.I • (star (U_S t) ∘ₗ F1)) =
        (ℒ ∘ₗ krausSumOp (fun _ : Fin 1 ↦ U_S t)) ρ₀ := by
      refine LinearMap.ext fun v ↦ ?_
      simp only [ℒ, krausSumOp_apply, Finset.univ_unique, Fin.default_eq_zero,
        Finset.sum_singleton, LinearMap.coe_mk, AddHom.coe_mk, opCommutator_def,
        LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply,
        LinearMap.smul_apply, map_smul]; module
    have hfn : (fun s ↦ krausSumOp (fun _ : Fin 1 ↦ U_S s) ρ₀) =
        fun s ↦ (U_S s ∘ₗ ρ₀) ∘ₗ star (U_S s) := funext fun s ↦ by
      simp [krausSumOp_apply, LinearMap.comp_assoc]
    exact hfn ▸ heq ▸ hleft.comp (hstar_val ▸ hU.starOp)
  · intro h0
    have hnone := congrArg (fun M : Matrix (Option (Fin 3)) (Option (Fin 3)) ℂ ↦ M none none) h0
    simp [hg] at hnone

/-- Second-order semigroup obstruction: for a time-independent bipartite
Hamiltonian $K_0 = \mathrm{totalHamiltonian}\,F\,e_E\,h\,h_E\,v$ ($K'_0 = 0$) and pure
environment state $\rho_E = |i_0\rangle\langle i_0|$ with generator
$\mathcal{L} := \mathcal{V}'_0$, the principal `(some α, some β)` GKS submatrix of
$\mathcal{L}^2$ equals $2 c_\alpha c_\beta$ whereas that of $\mathcal{V}''_0$ equals
$2(c_\alpha c_\beta + D_{\alpha\beta})$. Whenever `dissipativeGramMatrix v i₀ ≠ 0`,
$\mathcal{V}''_0 \neq \mathcal{L}^2$ and $g_2 \neq \frac{1}{2} G(\mathcal{L}^2)$. -/
theorem non_semigroup_of_dissipativeGramMatrix_ne_zero {H H_E ι₀ ιE : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    [NormedAddCommGroup H_E] [InnerProductSpace ℂ H_E] [FiniteDimensional ℂ H_E]
    [Fintype ι₀] [Fintype ιE] [DecidableEq ιE]
    {F : Option ι₀ → H →ₗ[ℂ] H} (hF : IsAdaptedHSOrthonormalBasis F)
    (hFsa : ∀ α : ι₀, IsSelfAdjoint (F (some α))) (eE : OrthonormalBasis ιE ℂ H_E)
    (h : ι₀ → ℝ) (hE : ιE × ιE → ℂ) {v : ι₀ → ιE × ιE → ℂ}
    (hv : ∀ (α : ι₀) (p : ιE × ιE), v α p = star (v α p.swap)) (i₀ : ιE) :
    let K₀ := totalHamiltonian F eE h hE v
    let ρE := matrixUnitOp eE i₀ i₀
    let ℒ := reducedFirstDerivOp K₀ ρE
    let c : ι₀ → ℂ := fun α ↦ (h α : ℂ) + v α (i₀, i₀)
    (∀ α β : ι₀, gksMatrix F (ℒ ∘ₗ ℒ) (some α) (some β) = 2 * c α * c β) ∧
      (∀ α β : ι₀, gksMatrix F (reducedSecondDerivOp K₀ 0 ρE) (some α) (some β) =
        2 * (c α * c β + dissipativeGramMatrix v i₀ α β)) ∧
      (dissipativeGramMatrix v i₀ ≠ 0 →
        reducedSecondDerivOp K₀ 0 ρE ≠ ℒ ∘ₗ ℒ ∧
          gksSecondOrder F K₀ 0 ρE ≠ (2⁻¹ : ℂ) • gksMatrix F (ℒ ∘ₗ ℒ)) := by
  classical
  intro K₀ ρE ℒ c
  let cReal : ι₀ → ℝ := fun α ↦ h α + (v α (i₀, i₀)).re
  have hcReal (α : ι₀) : (cReal α : ℂ) = (h α : ℂ) + v α (i₀, i₀) :=
    Complex.ext (by simp [cReal]) (by simp [cReal, im_interaction_diag_eq_zero hv α i₀])
  have hL_eq (ρ₀ : H →ₗ[ℂ] H) :
      ℒ ρ₀ = -(Complex.I • opCommutator (systemHamiltonian F cReal) ρ₀) := by
    dsimp only [ℒ, K₀, ρE]; rw [reducedFirstDerivOp_totalHamiltonian]; congr 2
    rw [systemHamiltonian_def]; refine LinearMap.ext fun w ↦ ?_
    simp only [opCommutator_def, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_sum, map_smul, hcReal, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun α _ ↦ smul_sub _ _ _
  obtain ⟨hT_eq, hT_gks⟩ := secondOrder_doubleComm_system hF hFsa cReal
    (isDensityOp_matrixUnitOp_diag eE i₀).2
  have hLL_eq :
      { toFun := fun ρ₀ ↦ -partialTraceTwo (opCommutator
          (TensorProduct.map (systemHamiltonian F cReal) 1)
          (opCommutator (TensorProduct.map (systemHamiltonian F cReal) 1)
            (TensorProduct.map ρ₀ ρE)))
        map_add' := negDoubleTrace_map_add _ _ ρE
        map_smul' := negDoubleTrace_map_smul _ _ ρE :
        (H →ₗ[ℂ] H) →ₗ[ℂ] (H →ₗ[ℂ] H) } = ℒ ∘ₗ ℒ := by
    refine LinearMap.ext fun ρ₀ ↦ ?_; rw [hT_eq ρ₀, LinearMap.comp_apply, hL_eq ρ₀, hL_eq]
    refine LinearMap.ext fun w ↦ ?_
    simp only [opCommutator_def, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.comp_apply, map_neg, map_smul, map_sub, smul_sub, smul_neg, smul_smul,
      Complex.I_mul_I]; module
  have h1 (α β : ι₀) : gksMatrix F (ℒ ∘ₗ ℒ) (some α) (some β) = 2 * c α * c β := by
    rw [← hLL_eq, hT_gks α β, hcReal α, hcReal β]
  have h2 (α β : ι₀) : gksMatrix F (reducedSecondDerivOp K₀ 0 ρE) (some α) (some β) =
      2 * (c α * c β + dissipativeGramMatrix v i₀ α β) := by
    have hg2 := gksSecondOrder_totalHamiltonian_some hF hFsa eE h hE hv 0 i₀ α β
    rw [gksSecondOrder_def, Matrix.smul_apply, smul_eq_mul] at hg2
    calc _ = 2 * ((2⁻¹ : ℂ) * gksMatrix F (reducedSecondDerivOp K₀ 0 ρE) (some α) (some β)) := by
          ring
      _ = _ := by rw [hg2]
  refine ⟨h1, h2, fun hD ↦ ?_⟩
  have hne_g2 : gksSecondOrder F K₀ 0 ρE ≠ (2⁻¹ : ℂ) • gksMatrix F (ℒ ∘ₗ ℒ) := by
    intro heq; apply hD; ext α β
    have hentry := congrArg (fun M : Matrix (Option ι₀) (Option ι₀) ℂ ↦ M (some α) (some β)) heq
    rw [gksSecondOrder_totalHamiltonian_some hF hFsa eE h hE hv 0 i₀ α β, Matrix.smul_apply,
      smul_eq_mul, h1 α β] at hentry
    exact add_eq_left.mp (by rw [hentry]; ring)
  exact ⟨fun heq ↦ hne_g2 (by rw [gksSecondOrder_def, heq]), hne_g2⟩

/-- Explicit $N = 2, M = 2$ non-semigroup open-system witness: with
$K_0 = F_1 \otimes (E_{01} + E_{10})$ and pure initial environment state
$\rho_E = |0\rangle\langle 0|$, the Schrödinger evolution $U(t)$ is unitary and smooth,
$g_1 = 0$ and $\mathcal{L} = 0$ (hence $\mathcal{L}^2 = 0$), while $D_{00} = 1 \neq 0$ and
$(g_2)_{11} = 1 \neq 0$, so $\mathcal{V}''_0 \neq \mathcal{L}^2$. -/
theorem non_semigroup_openSystem_n2_m2_witness :
    let H2 := EuclideanSpace ℂ (Fin 2)
    let eE := EuclideanSpace.basisFun (Fin 2) ℂ
    let F := pauliAdaptedONB
    let h : Fin 3 → ℝ := 0
    let hE : Fin 2 × Fin 2 → ℂ := 0
    let v : Fin 3 → Fin 2 × Fin 2 → ℂ := fun α p ↦
      if α = 0 ∧ (p = (0, 1) ∨ p = (1, 0)) then 1 else 0
    let K₀ := totalHamiltonian F eE h hE v
    let ρE₀ := matrixUnitOp eE 0 0
    let ℒ := reducedFirstDerivOp K₀ ρE₀
    ∃ (U : ℝ → (H2 ⊗[ℂ] H2) →ₗ[ℂ] (H2 ⊗[ℂ] H2)),
      U 0 = 1 ∧ (∀ t : ℝ, IsUnitaryOp (U t)) ∧
      (∀ t : ℝ, HasOpDerivAt U (-(Complex.I • (K₀ ∘ₗ U t))) t) ∧
      gksFirstOrder F K₀ ρE₀ = 0 ∧ dissipativeGramMatrix v 0 0 0 = 1 ∧
      gksSecondOrder F K₀ 0 ρE₀ (some 0) (some 0) = 1 ∧ ℒ = 0 ∧
      reducedSecondDerivOp K₀ 0 ρE₀ ≠ ℒ ∘ₗ ℒ := by
  intro H2 eE F h hE v K₀ ρE₀ ℒ
  have hF : IsAdaptedHSOrthonormalBasis F := isAdaptedHSOrthonormalBasis_pauliAdaptedONB
  have hFsa : ∀ α : Fin 3, IsSelfAdjoint (F (some α)) := fun α ↦ by
    dsimp only [F]; rw [pauliAdaptedONB_some]; exact isSelfAdjoint_pauliOpONB α.succ
  have hv : ∀ (α : Fin 3) (p : Fin 2 × Fin 2), v α p = star (v α p.swap) := by
    intro α ⟨i, j⟩; fin_cases α <;> fin_cases i <;> fin_cases j <;> simp [v]
  have hHEsa : IsSelfAdjoint (envHamiltonian eE hE) := by
    rw [show envHamiltonian eE hE = 0 by simp [envHamiltonian_def, hE]]; exact IsSelfAdjoint.zero _
  have hK₀_sa : IsSelfAdjoint K₀ := isSelfAdjoint_totalHamiltonian hF.1 hFsa eE h hHEsa hv
  have hK₀_eq :
      K₀ = TensorProduct.map (pauliOpONB 1) (matrixUnitOp eE 0 1 + matrixUnitOp eE 1 0) := by
    have hS : systemHamiltonian F h = 0 := by simp [systemHamiltonian_def, h]
    have hHE : envHamiltonian eE hE = 0 := by simp [envHamiltonian_def, hE]
    have hInt : interactionHamiltonian F eE v =
        TensorProduct.map (pauliOpONB 1) (matrixUnitOp eE 0 1 + matrixUnitOp eE 1 0) := by
      rw [interactionHamiltonian_def, Finset.sum_eq_single (0 : Fin 3)]
      · rw [Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two, Fin.isValue, v, envBasis_def, F, pauliAdaptedONB_some,
          show (0 : Fin 3).succ = 1 from rfl]
        simp [TensorProduct.map_add_right]
      · intro α _ hα0; exact Finset.sum_eq_zero fun p _ ↦ by simp [v, hα0]
      · intro hm; exact False.elim (hm (Finset.mem_univ 0))
    rw [show K₀ = totalHamiltonian F eE h hE v from rfl, totalHamiltonian_def, hS, hHE]
    simp only [TensorProduct.map_zero_left, TensorProduct.map_zero_right, zero_add, hInt]
  have hK₀_sq : K₀ ∘ₗ K₀ = (2⁻¹ : ℂ) • (1 : (H2 ⊗[ℂ] H2) →ₗ[ℂ] (H2 ⊗[ℂ] H2)) := by
    rw [hK₀_eq, ← TensorProduct.map_comp, pauliOpONB_one_comp_self]
    have hE_sq : (matrixUnitOp eE 0 1 + matrixUnitOp eE 1 0) ∘ₗ
        (matrixUnitOp eE 0 1 + matrixUnitOp eE 1 0) = (1 : H2 →ₗ[ℂ] H2) := by
      rw [LinearMap.add_comp, LinearMap.comp_add, LinearMap.comp_add]
      simp only [matrixUnitOp_comp_matrixUnitOp_ite, Fin.isValue,
        show (1 : Fin 2) ≠ 0 by decide, show (0 : Fin 2) ≠ 1 by decide, ↓reduceIte,
        zero_add, add_zero]
      simpa only [Fin.sum_univ_two, Fin.isValue] using sum_matrixUnitOp_diag eE
    rw [hE_sq]; refine TensorProduct.ext' fun x y ↦ ?_; simp [TensorProduct.smul_tmul]
  have hg1 : gksFirstOrder F K₀ ρE₀ = 0 := by
    rw [gksFirstOrder_totalHamiltonian_eq hF hFsa eE h hE v 0]
    ext a b; rcases a with _ | α <;> rcases b with _ | β <;> simp [h, v]
  have hD00 : dissipativeGramMatrix v 0 0 0 = 1 := by
    rw [dissipativeGramMatrix_apply, Finset.sum_erase_eq_sub (Finset.mem_univ (0 : Fin 2)),
      Fin.sum_univ_two]; simp [v]
  have hg2_00 : gksSecondOrder F K₀ 0 ρE₀ (some 0) (some 0) = 1 := by
    rw [gksSecondOrder_totalHamiltonian_some hF hFsa eE h hE hv 0 0 0 0, hD00]; simp [h, v]
  have hL0 : ℒ = 0 := by
    refine LinearMap.ext fun ρ₀ ↦ ?_
    dsimp only [ℒ, K₀, ρE₀]; rw [reducedFirstDerivOp_totalHamiltonian]; simp [h, v]
  have hD_ne : dissipativeGramMatrix v 0 ≠ 0 := fun h0 ↦
    one_ne_zero (hD00 ▸ congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 0) h0)
  obtain ⟨_, _, hne⟩ := non_semigroup_of_dissipativeGramMatrix_ne_zero hF hFsa eE h hE hv 0
  exact ⟨expHalfOp K₀, expHalfOp_zero K₀, fun t ↦ isUnitaryOp_expHalfOp hK₀_sa hK₀_sq t,
    fun t ↦ hasOpDerivAt_expHalfOp hK₀_sq t, hg1, hD00, hg2_00, hL0, (hne hD_ne).1⟩

end SemigroupComparison

end Papers.arxiv_2408_03086

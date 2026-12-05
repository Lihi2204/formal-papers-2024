module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcin Łoś, Tomasz Służalec, Paweł Maczuga,
   Askold Vilkha, Carlos Uriarte, Maciej Paszyński, "Collocation-based Robust Variational
   Physics-Informed Neural Networks (CRVPINN)", arXiv:2401.02300 (v1),
   https://arxiv.org/abs/2401.02300. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02300.Grid
public import Papers.arxiv_2401_02300.DiscreteCalculus
public import Papers.arxiv_2401_02300.StokesFormulation
public import Papers.arxiv_2401_02300.StokesBlocks
public import Papers.arxiv_2401_02300.StokesKernelStability
public import Papers.arxiv_2401_02300.StokesInfSup
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic

/-!
# Robust Loss and Two-Sided Error Estimate for the Discrete Stokes Problem

This module formalizes Section 3.6.3 (`main.tex:1486–1543`, eqs. (80)–(83)) of
*Collocation-based Robust Variational Physics-Informed Neural Networks (CRVPINN)*
(`arXiv:2401.02300v1`) under standard Lean axioms:

1. **7-component discrete Stokes residual** (`stokesResidual7`, eqs. (80) & (82)):
   `RES_{6a}`–`RES_{6g}` and its inner-product pairing with test functions in `StokesTilde N`.
2. **Stokes Riesz residual representative and robust loss** (`stokesResRepU`,
   `stokesRobustLoss`, eq. (81)): `LOSS(u) = ‖r(u)‖_{graph}^2 = RES_U(u)^T G_U⁻¹ RES_U(u)` on
   the zero-mean pressure subspace `U = stokesUSubmodule N`.
3. **Two-sided Stokes robustness error bound** (`stokes_robustness_estimate`, eq. (83)):
   `1 · √LOSS(u) ≤ ‖u - u_exact‖_U ≤ (1 / α_U) √LOSS(u)` combining `μ = 1`
   (`stokesBilin_bounded`) and `α_U = stokesInfSupU N hN > 0`
   (`exists_u_mul_le_stokesBilin_of_mem_U`).
-/

namespace Papers.arxiv_2401_02300

open scoped BigOperators Matrix

public section

private lemma l2Inner_neg_right' (N : ℕ) (u v : Dh N) :
    l2Inner N u (-v) = -l2Inner N u v := by
  simp [l2Inner_def, Finset.mul_sum]

private lemma stokesBilin_sub_left' (N : ℕ) (u₁ u₂ v : StokesTilde N) :
    stokesBilin N (u₁ - u₂) v = stokesBilin N u₁ v - stokesBilin N u₂ v := by
  have h1 := stokesBilin_eq_dotProduct N u₁ v
  have h2 := stokesBilin_eq_dotProduct N u₂ v
  have h12 := stokesBilin_eq_dotProduct N (u₁ - u₂) v
  rw [← h1, ← h2, ← h12, map_sub, Matrix.mulVec_sub, dotProduct_sub]

private lemma stokesBilin_sum_right' {ι : Type*} (N : ℕ) (u : StokesTilde N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesBilin N u (∑ j ∈ s, g j) = ∑ j ∈ s, stokesBilin N u (g j) := by
  rw [stokesBilin_def, map_sum, stokesRawL2Inner_sum_right]
  simp only [stokesBilin_def]

private lemma stokesBilin_smul_right' (N : ℕ) (c : ℝ) (u v : StokesTilde N) :
    stokesBilin N u (c • v) = c * stokesBilin N u v := by
  rw [stokesBilin_def, map_smul, stokesRawL2Inner_smul_right, stokesBilin_def]

private lemma stokesGraphInner_self_nonneg' (N : ℕ) (v : StokesTilde N) :
    0 ≤ stokesGraphInner N v v := by
  rw [← inner_graphToEuclidean N v v]
  exact real_inner_self_nonneg

private lemma abs_stokesGraphInner_le' (N : ℕ) (u v : StokesTilde N) :
    |stokesGraphInner N u v| ≤ stokesGraphNorm N u * stokesGraphNorm N v := by
  rw [stokesGraphNorm_def, stokesGraphNorm_def, ← inner_graphToEuclidean N u v,
    ← inner_graphToEuclidean N u u, ← inner_graphToEuclidean N v v,
    ← Real.norm_eq_abs, real_inner_self_eq_norm_sq (graphToEuclidean N u),
    real_inner_self_eq_norm_sq (graphToEuclidean N v),
    Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  exact abs_real_inner_le_norm _ _

private lemma stokesGraphNorm_pos_of_ne_zero'' (N : ℕ) (hN : 1 ≤ N) {v : StokesTilde N}
    (hv : v ≠ 0) : 0 < stokesGraphNorm N v := by
  rw [stokesGraphNorm_def]
  refine Real.sqrt_pos.mpr ?_
  have hpos := (stokesGraphGram_posDef N hN).dotProduct_mulVec_pos (x := stokesCoords N v) (by
    intro hx
    apply hv
    exact (stokesTildeBasis N).equivFun.injective (by
      rw [map_zero, ← stokesCoords_def]
      exact hx))
  rw [star_trivial, stokesGraphInner_eq_dotProduct] at hpos
  exact hpos

/-- Discrete 7-component Stokes residual `(RES_{6a}, ..., RES_{6g})` (`main.tex:1503–1512`,
eq. (80)). -/
noncomputable def stokesResidual7 (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) : StokesRaw N where
  s11 := nablaXNeg N u.u1.toDh - u.s11
  s12 := nablaYNeg N u.u1.toDh - u.s12
  s21 := nablaXNeg N u.u2.toDh - u.s21
  s22 := nablaYNeg N u.u2.toDh - u.s22
  u1 := -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p - f₁
  u2 := -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p - f₂
  p := nablaXNeg N u.u1.toDh + nablaYNeg N u.u2.toDh

theorem stokesResidual7_def (N : ℕ) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResidual7 N f₁ f₂ u =
      { s11 := nablaXNeg N u.u1.toDh - u.s11
        s12 := nablaYNeg N u.u1.toDh - u.s12
        s21 := nablaXNeg N u.u2.toDh - u.s21
        s22 := nablaYNeg N u.u2.toDh - u.s22
        u1 := -(nablaXPos N u.s11 + nablaYPos N u.s12) + nablaXPos N u.p - f₁
        u2 := -(nablaXPos N u.s21 + nablaYPos N u.s22) + nablaYPos N u.p - f₂
        p := nablaXNeg N u.u1.toDh + nablaYNeg N u.u2.toDh } := by
  rfl

/-- Weak residual pairing of `stokesResidual7` against a test function `v = (τ, v, q)` with
sign-flipped `τ` gives `(A u, v)_h - (f, v)_h`. -/
theorem stokesRawL2Inner_stokesResidual7_eq (N : ℕ) (f₁ f₂ : Dh N) (u v : StokesTilde N) :
    stokesRawL2Inner N (stokesResidual7 N f₁ f₂ u)
        { s11 := -v.s11, s12 := -v.s12, s21 := -v.s21, s22 := -v.s22
          u1 := v.u1.toDh, u2 := v.u2.toDh, p := v.p } =
      stokesBilin N u v - (l2Inner N f₁ v.u1.toDh + l2Inner N f₂ v.u2.toDh) := by
  rw [stokesResidual7_def, stokesRawL2Inner_def, stokesBilin_eq_expanded]
  simp only [l2Inner_neg_right', l2Inner_sub_left]
  ring

/-- Stokes weak right-hand side functional `(f₁, v₁)_h + (f₂, v₂)_h` (`main.tex:1083`). -/
noncomputable def stokesRhs (N : ℕ) (f₁ f₂ : Dh N) (v : StokesTilde N) : ℝ :=
  l2Inner N f₁ v.u1.toDh + l2Inner N f₂ v.u2.toDh

theorem stokesRhs_def (N : ℕ) (f₁ f₂ : Dh N) (v : StokesTilde N) :
    stokesRhs N f₁ f₂ v = l2Inner N f₁ v.u1.toDh + l2Inner N f₂ v.u2.toDh := by
  rfl

private lemma stokesRhs_eq_raw (N : ℕ) (f₁ f₂ : Dh N) (v : StokesTilde N) :
    stokesRhs N f₁ f₂ v =
      stokesRawL2Inner N ⟨0, 0, 0, 0, f₁, f₂, 0⟩ v.toRaw := by
  rw [stokesRhs_def, stokesRawL2Inner_def]
  simp [StokesTilde.toRaw_def]

private lemma stokesRhs_sum_right {ι : Type*} (N : ℕ) (f₁ f₂ : Dh N) (s : Finset ι)
    (g : ι → StokesTilde N) :
    stokesRhs N f₁ f₂ (∑ j ∈ s, g j) = ∑ j ∈ s, stokesRhs N f₁ f₂ (g j) := by
  simp only [stokesRhs_eq_raw, map_sum, stokesRawL2Inner_sum_right]

private lemma stokesRhs_smul_right (N : ℕ) (f₁ f₂ : Dh N) (c : ℝ) (v : StokesTilde N) :
    stokesRhs N f₁ f₂ (c • v) = c * stokesRhs N f₁ f₂ v := by
  simp only [stokesRhs_eq_raw, map_smul, stokesRawL2Inner_smul_right]

/-- Discrete Stokes residual vector `RES_U(u)` tested against the reduced basis of
`U = stokesUSubmodule N` (`main.tex:1524–1532`). -/
noncomputable def stokesResVecU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    StokesUIdx N hN → ℝ :=
  fun i ↦ stokesBilin N u (stokesUBasis N hN i).1 - stokesRhs N f₁ f₂ (stokesUBasis N hN i).1

theorem stokesResVecU_apply (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N)
    (i : StokesUIdx N hN) :
    stokesResVecU N hN f₁ f₂ u i =
      stokesBilin N u (stokesUBasis N hN i).1 - stokesRhs N f₁ f₂ (stokesUBasis N hN i).1 := by
  rfl

/-- Basis coordinates of the Stokes Riesz residual representative in `U`:
`r_U(u) = G_U⁻¹ RES_U(u)`. -/
noncomputable def stokesResRepCoordsU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    StokesUIdx N hN → ℝ :=
  (stokesGraphGramU N hN)⁻¹ *ᵥ stokesResVecU N hN f₁ f₂ u

theorem stokesResRepCoordsU_def (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesResRepCoordsU N hN f₁ f₂ u = (stokesGraphGramU N hN)⁻¹ *ᵥ stokesResVecU N hN f₁ f₂ u := by
  rfl

/-- Riesz residual representative `r(u) ∈ U` with respect to the discrete graph inner product
`(·, ·)_{graph}`. -/
noncomputable def stokesResRepU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesUSubmodule N :=
  (stokesUBasis N hN).repr.symm
    (Finsupp.equivFunOnFinite.symm (stokesResRepCoordsU N hN f₁ f₂ u))

theorem stokesUBasis_equivFun_stokesResRepU (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    (u : StokesTilde N) :
    (stokesUBasis N hN).equivFun (stokesResRepU N hN f₁ f₂ u) =
      stokesResRepCoordsU N hN f₁ f₂ u := by
  ext i
  simp [stokesResRepU, Module.Basis.equivFun_apply]

/-- `G_U r_U(u) = RES_U(u)`. -/
theorem stokesGraphGramU_mulVec_resRepCoords (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    (u : StokesTilde N) :
    stokesGraphGramU N hN *ᵥ stokesResRepCoordsU N hN f₁ f₂ u = stokesResVecU N hN f₁ f₂ u := by
  rw [stokesResRepCoordsU_def, Matrix.mulVec_mulVec]
  have hunit : IsUnit (stokesGraphGramU N hN) := stokesGraphGramU_posDef N hN |>.isUnit
  have hdet : IsUnit (stokesGraphGramU N hN).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Riesz representation identity `(r(u), v)_{graph} = (A u, v)_h - (f, v)_h` for all `v ∈ U`. -/
theorem stokesGraphInner_stokesResRepU_eq (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N)
    (v : stokesUSubmodule N) :
    stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v.1 =
      stokesBilin N u v.1 - stokesRhs N f₁ f₂ v.1 := by
  rw [← stokesGraphGramU_dotProduct N hN (stokesResRepU N hN f₁ f₂ u) v,
    stokesUBasis_equivFun_stokesResRepU, stokesGraphGramU_mulVec_resRepCoords]
  have hv_sum : (∑ i : StokesUIdx N hN,
      (stokesUBasis N hN).equivFun v i • (stokesUBasis N hN i).1) = v.1 := by
    have h := congrArg Subtype.val ((stokesUBasis N hN).sum_equivFun v)
    simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using h
  rw [← hv_sum, stokesBilin_sum_right', stokesRhs_sum_right]
  simp only [dotProduct, stokesResVecU_apply, stokesBilin_smul_right', stokesRhs_smul_right,
    Finset.sum_sub_distrib, mul_sub]

/-- CRVPINN robust loss `LOSS(u) = ‖r(u)‖_{graph}^2` for the discrete Stokes problem
(`main.tex:1515–1522`, eq. (81)). -/
noncomputable def stokesRobustLoss (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) : ℝ :=
  stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 (stokesResRepU N hN f₁ f₂ u).1

theorem stokesRobustLoss_def (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    stokesRobustLoss N hN f₁ f₂ u =
      stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 (stokesResRepU N hN f₁ f₂ u).1 := by
  rfl

theorem stokesRobustLoss_nonneg (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N) (u : StokesTilde N) :
    0 ≤ stokesRobustLoss N hN f₁ f₂ u := by
  rw [stokesRobustLoss_def]
  exact stokesGraphInner_self_nonneg' N _

/-- Gram-matrix formula `LOSS(u) = RES_U(u)^T G_U⁻¹ RES_U(u)` (`main.tex:1516–1521`, eq. (81)). -/
theorem stokesRobustLoss_eq_dotProduct_inv_gram (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    (u : StokesTilde N) :
    stokesRobustLoss N hN f₁ f₂ u =
      dotProduct (stokesResVecU N hN f₁ f₂ u)
        ((stokesGraphGramU N hN)⁻¹ *ᵥ stokesResVecU N hN f₁ f₂ u) := by
  rw [stokesRobustLoss_def, ← stokesGraphGramU_dotProduct N hN (stokesResRepU N hN f₁ f₂ u)
    (stokesResRepU N hN f₁ f₂ u), stokesUBasis_equivFun_stokesResRepU,
    stokesGraphGramU_mulVec_resRepCoords, dotProduct_comm, stokesResRepCoordsU_def]

/-- Two-sided Stokes robustness error bound (`main.tex:1538–1542`, eq. (83)): for any
`u, uExact ∈ U` with `(A uExact, v)_h = (f, v)_h` for all `v ∈ U`,
`1 · √LOSS(u) ≤ ‖u - uExact‖_U ≤ (1 / α_U) √LOSS(u)`. -/
theorem stokes_robustness_estimate (N : ℕ) (hN : 2 ≤ N) (f₁ f₂ : Dh N)
    {u uExact : StokesTilde N} (hu : u ∈ stokesUSubmodule N) (huExact : uExact ∈ stokesUSubmodule N)
    (hsol : ∀ v ∈ stokesUSubmodule N, stokesBilin N uExact v = stokesRhs N f₁ f₂ v) :
    Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) ≤ stokesL2Norm N (u - uExact) ∧
      stokesL2Norm N (u - uExact) ≤
        (1 / stokesInfSupU N hN) * Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) := by
  have herr_U : u - uExact ∈ stokesUSubmodule N := (stokesUSubmodule N).sub_mem hu huExact
  have hres_id : ∀ v : stokesUSubmodule N,
      stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v.1 =
        stokesBilin N (u - uExact) v.1 := by
    intro v
    rw [stokesGraphInner_stokesResRepU_eq, ← hsol v.1 v.2, stokesBilin_sub_left']
  have hloss_sq : Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) ^ 2 =
      stokesRobustLoss N hN f₁ f₂ u :=
    Real.sq_sqrt (stokesRobustLoss_nonneg N hN f₁ f₂ u)
  have hr_gn : stokesGraphNorm N (stokesResRepU N hN f₁ f₂ u).1 =
      Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) := by
    rw [stokesGraphNorm_def, stokesRobustLoss_def]
  constructor
  · by_cases hr0 : Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) = 0
    · rw [hr0, stokesL2Norm_def]
      exact Real.sqrt_nonneg _
    · have hr_pos : 0 < Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) :=
        lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      have hstep : stokesRobustLoss N hN f₁ f₂ u =
          stokesBilin N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1 := by
        rw [stokesRobustLoss_def]
        exact hres_id (stokesResRepU N hN f₁ f₂ u)
      have hsq : Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) ^ 2 ≤
          stokesL2Norm N (u - uExact) * Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) := by
        conv_lhs => rw [hloss_sq, hstep]
        calc
          stokesBilin N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1
              ≤ |stokesBilin N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1| := le_abs_self _
          _ ≤ 1 * stokesL2Norm N (u - uExact) *
                stokesGraphNorm N (stokesResRepU N hN f₁ f₂ u).1 :=
              stokesBilin_bounded N (u - uExact) (stokesResRepU N hN f₁ f₂ u).1
          _ = stokesL2Norm N (u - uExact) * Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) := by
              rw [one_mul, hr_gn]
      nlinarith
  · obtain ⟨v, hv_U, hv_ne, hinf⟩ := exists_u_mul_le_stokesBilin_of_mem_U N hN herr_U
    have hv_gn_pos : 0 < stokesGraphNorm N v :=
      stokesGraphNorm_pos_of_ne_zero'' N (by omega) hv_ne
    have hα_pos : 0 < stokesInfSupU N hN := stokesInfSupU_pos N hN
    have hbilin_le : stokesBilin N (u - uExact) v ≤
        Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) * stokesGraphNorm N v := by
      have h1 := hres_id ⟨v, hv_U⟩
      dsimp only at h1
      rw [← h1]
      calc
        stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v
            ≤ |stokesGraphInner N (stokesResRepU N hN f₁ f₂ u).1 v| := le_abs_self _
        _ ≤ stokesGraphNorm N (stokesResRepU N hN f₁ f₂ u).1 * stokesGraphNorm N v :=
            abs_stokesGraphInner_le' N _ v
        _ = Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) * stokesGraphNorm N v := by
            rw [hr_gn]
    have hmul_le : stokesInfSupU N hN * stokesL2Norm N (u - uExact) ≤
        Real.sqrt (stokesRobustLoss N hN f₁ f₂ u) := by
      nlinarith
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hα_pos]
    linarith

end

end Papers.arxiv_2401_02300

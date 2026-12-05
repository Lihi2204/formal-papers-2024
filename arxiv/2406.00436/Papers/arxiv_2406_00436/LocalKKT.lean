module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v1), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00436.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Local KKT Analysis and Central Path Existence (`arxiv-2406.00436`)

This module formalizes the local KKT theory of Section 2 and the local central-path existence
result of Section 3 of Yaguang Yang's paper on arc-search interior-point algorithms for nonlinear
constrained optimization, proved under standard Lean axioms.

## Main results

- `hasStrictFDerivAt_kktMapVec`: for a `C²` nonlinear program, `kktJacobianCLM P v` is the
  strict Fréchet derivative of `kktMapVec P` at `stateToVec v`.
- `kktJacobian_isUnit_of_A1_A5`, `kktJacobian_inv_exists_of_A1_A5` (Proposition 2.1):
  under the KKT condition `(A1)`, `C²` smoothness `(A2)` (strictly generalizing `C³` + Lipschitz),
  LICQ `(A3)`, positive-definite Lagrangian Hessian `(A4)`, and strict complementarity `(A5)`,
  the KKT Jacobian matrix `k'(v)` is nonsingular and `kktJacobianCLM P v` is the genuine strict
  Fréchet derivative of `kktMapVec P` at `stateToVec v`.
- `isIsolatedLocalMinOn_of_A1_A5`, `eventually_unique_kktMap_zero_of_isUnit` (Remark 2.1):
  isolated local minimizer and local uniqueness of KKT zeros.
- `exists_local_centralPath_of_isUnit` (Proposition 3.1, local central path):
  local existence, strict positivity, uniqueness, and first-order derivative
  `v̇(1) = k'(v₀)⁻¹ k(v₀)` of the homotopy curve `k(v(t)) = t k(v₀)` near `t = 1`.
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Gradient RealInnerProductSpace Topology
open Matrix Optimization Filter Set

/-! ### 1. Strict Fréchet Differentiability of `kktMapVec` -/

private noncomputable def projXCLM (n m p : ℕ) :
    (BlockIdx n m p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ u (Sum.inl (Sum.inl i)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma projXCLM_apply {n m p : ℕ} (u : BlockIdx n m p → ℝ) :
    projXCLM n m p u = (vecToState u).x := by
  ext i
  rw [vecToState_x]
  rfl

private lemma contDiffAt_coord_grad {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (i : Fin n) :
    ContDiffAt ℝ 1 (fun x' ↦ (∇ φ x').ofLp i) x := by
  let toDualInv :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
  have hf1 : ContDiffAt ℝ 1 (fderiv ℝ φ) x := hφ.fderiv_right (m := 1) (by norm_num)
  have hgrad : (fun x' ↦ (∇ φ x').ofLp i) =
      fun x' ↦ ((EuclideanSpace.proj (𝕜 := ℝ) i).comp toDualInv) (fderiv ℝ φ x') := by
    ext x'; rfl
  rw [hgrad]
  exact ((EuclideanSpace.proj (𝕜 := ℝ) i).comp toDualInv).contDiff.contDiffAt.comp x hf1

/-- For a `C²` nonlinear program, `kktMapVec P` is `C¹` at `stateToVec v`. -/
theorem contDiffAt_kktMapVec {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x) :
    ContDiffAt ℝ 1 (kktMapVec P) (stateToVec v) := by
  rw [contDiffAt_pi]
  intro idx
  let u₀ := stateToVec v
  have hpx : ContDiffAt ℝ 1 (projXCLM n m p) u₀ := (projXCLM n m p).contDiff.contDiffAt
  have hpx0 : projXCLM n m p u₀ = v.x := by
    simp [projXCLM_apply, u₀]
  rcases idx with (i | j) | (i | (i | i))
  · have hfun : (fun u ↦ kktMapVec P u (Sum.inl (Sum.inl i))) =
        fun u ↦ (∇ P.obj (projXCLM n m p u)).ofLp i -
          (∑ j : Fin m, (∇ (P.eqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inl (Sum.inr j))) -
          (∑ j : Fin p, (∇ (P.ineqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inr (Sum.inl j))) := by
      ext u; simp [kktMapVec_def, lagGradX_apply, projXCLM_apply]
    rw [hfun]
    have h1 : ContDiffAt ℝ 1 (fun u ↦ (∇ P.obj (projXCLM n m p u)).ofLp i) u₀ :=
      (hpx0.symm ▸ contDiffAt_coord_grad hf i).comp u₀ hpx
    have h2 : ContDiffAt ℝ 1
        (fun u ↦ ∑ j : Fin m,
          (∇ (P.eqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inl (Sum.inr j))) u₀ := by
      refine ContDiffAt.sum fun j _ ↦ ?_
      have ha : ContDiffAt ℝ 1 (fun u ↦ (∇ (P.eqCon j) (projXCLM n m p u)).ofLp i) u₀ :=
        (hpx0.symm ▸ contDiffAt_coord_grad (hEq j) i).comp u₀ hpx
      have hb : ContDiffAt ℝ 1 (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inl (Sum.inr j))) u₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
          (Sum.inl (Sum.inr j))).contDiff.contDiffAt
      exact ha.mul hb
    have h3 : ContDiffAt ℝ 1
        (fun u ↦ ∑ j : Fin p,
          (∇ (P.ineqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inr (Sum.inl j))) u₀ := by
      refine ContDiffAt.sum fun j _ ↦ ?_
      have ha : ContDiffAt ℝ 1 (fun u ↦ (∇ (P.ineqCon j) (projXCLM n m p u)).ofLp i) u₀ :=
        (hpx0.symm ▸ contDiffAt_coord_grad (hIneq j) i).comp u₀ hpx
      have hb : ContDiffAt ℝ 1 (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inl j))) u₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
          (Sum.inr (Sum.inl j))).contDiff.contDiffAt
      exact ha.mul hb
    exact (h1.sub h2).sub h3
  · have hfun : (fun u ↦ kktMapVec P u (Sum.inl (Sum.inr j))) =
        fun u ↦ P.eqCon j (projXCLM n m p u) := by
      ext u; simp [kktMapVec_def, projXCLM_apply]
    rw [hfun]
    exact (hpx0.symm ▸ (hEq j).of_le one_le_two).comp u₀ hpx
  · have hfun : (fun u ↦ kktMapVec P u (Sum.inr (Sum.inl i))) =
        fun u ↦ P.ineqCon i (projXCLM n m p u) - u (Sum.inr (Sum.inr (Sum.inl i))) := by
      ext u; simp [kktMapVec_def, projXCLM_apply]
    rw [hfun]
    have h1 := (hpx0.symm ▸ (hIneq i).of_le one_le_two).comp u₀ hpx
    have h2 : ContDiffAt ℝ 1
        (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inr (Sum.inl i)))) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
        (Sum.inr (Sum.inr (Sum.inl i)))).contDiff.contDiffAt
    exact h1.sub h2
  · have hfun : (fun u ↦ kktMapVec P u (Sum.inr (Sum.inr (Sum.inl i)))) =
        fun u ↦ u (Sum.inr (Sum.inl i)) - u (Sum.inr (Sum.inr (Sum.inr i))) := by
      ext u; simp [kktMapVec_def]
    rw [hfun]
    have h1 : ContDiffAt ℝ 1 (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inl i))) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
        (Sum.inr (Sum.inl i))).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1
        (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inr (Sum.inr i)))) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
        (Sum.inr (Sum.inr (Sum.inr i)))).contDiff.contDiffAt
    exact h1.sub h2
  · have hfun : (fun u ↦ kktMapVec P u (Sum.inr (Sum.inr (Sum.inr i)))) =
        fun u ↦ u (Sum.inr (Sum.inr (Sum.inr i))) * u (Sum.inr (Sum.inr (Sum.inl i))) := by
      ext u; simp [kktMapVec_def]
    rw [hfun]
    have h1 : ContDiffAt ℝ 1
        (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inr (Sum.inr i)))) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
        (Sum.inr (Sum.inr (Sum.inr i)))).contDiff.contDiffAt
    have h2 : ContDiffAt ℝ 1
        (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inr (Sum.inl i)))) u₀ :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
        (Sum.inr (Sum.inr (Sum.inl i)))).contDiff.contDiffAt
    exact h1.mul h2

/-- Strict Fréchet derivative of `kktMapVec P` at `stateToVec v` for a `C²` nonlinear program. -/
theorem hasStrictFDerivAt_kktMapVec {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x) :
    HasStrictFDerivAt (kktMapVec P) (kktJacobianCLM P v) (stateToVec v) :=
  (contDiffAt_kktMapVec P v hf hEq hIneq).hasStrictFDerivAt
    (hasFDerivAt_kktMapVec P v hf hEq hIneq) one_ne_zero

/-! ### 2. Nonsingularity of the KKT Jacobian (Proposition 2.1) -/

private lemma matrix_isUnit_of_mulVec_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (hinj : ∀ u : ι → ℝ, M *ᵥ u = 0 → u = 0) : IsUnit M := by
  have hlin_inj : Function.Injective (Matrix.toLin' M) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact hinj u hu
  have hbij : Function.Bijective (Matrix.toLin' M) :=
    ⟨hlin_inj, LinearMap.injective_iff_surjective.mp hlin_inj⟩
  let e : (ι → ℝ) ≃ₗ[ℝ] (ι → ℝ) := LinearEquiv.ofBijective (Matrix.toLin' M) hbij
  have he : (e : (ι → ℝ) →ₗ[ℝ] (ι → ℝ)) = Matrix.toLin' M := rfl
  let N : Matrix ι ι ℝ := LinearMap.toMatrix' (e.symm : (ι → ℝ) →ₗ[ℝ] (ι → ℝ))
  have hMN : M * N = 1 := by
    apply (Matrix.toLin' : Matrix ι ι ℝ ≃ₗ[ℝ] _).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, ← he]
    simp [N]
  have hNM : N * M = 1 := by
    apply (Matrix.toLin' : Matrix ι ι ℝ ≃ₗ[ℝ] _).injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, ← he]
    simp [N]
  exact ⟨⟨M, N, hMN, hNM⟩, rfl⟩

/-- **Proposition 2.1**: under the KKT condition `(A1)`, `C²` smoothness `(A2)`
(strictly generalizing the paper's `C³` + Lipschitz assumption), LICQ `(A3)`, positive definiteness
of the Lagrangian Hessian `(A4)`, and strict complementarity `(A5)`, the KKT Jacobian matrix
`k'(v)` is nonsingular (`IsUnit`) and `kktJacobianCLM P v` is the genuine strict Fréchet
derivative of `kktMapVec P` at `stateToVec v`. -/
theorem kktJacobian_isUnit_of_A1_A5 {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (hA1 : kktMap P v = 0 ∧ IsNonneg v)
    (hA3 : P.HasLICQ v.x)
    (hA4 : ∀ η : Fin n → ℝ, η ≠ 0 → 0 < η ⬝ᵥ (P.lagrangianHessianMatrix v.x v.y v.w *ᵥ η))
    (hA5 : ∀ i : Fin p, 0 < v.z i + v.s i ∧ v.z i * v.s i = 0) :
    IsUnit (kktJacobian P v) ∧
      HasStrictFDerivAt (kktMapVec P) (kktJacobianCLM P v) (stateToVec v) := by
  refine ⟨?_, hasStrictFDerivAt_kktMapVec P v hf hEq hIneq⟩
  obtain ⟨_hkkt, _hwz, hs_eq⟩ := (kktMap_eq_zero_iff_isKKTPoint P v).mp hA1
  refine matrix_isUnit_of_mulVec_eq_zero (kktJacobian P v) fun u hu ↦ ?_
  let d : State n m p := vecToState u
  have hd_vec : stateToVec d = u := stateToVec_vecToState u
  have hmul : kktJacobian P v *ᵥ stateToVec d = 0 := by rwa [hd_vec]
  -- Row 4: d.w = d.z
  have hdwz : d.w = d.z := by
    ext i
    have hi := congr_fun hmul (Sum.inr (Sum.inr (Sum.inl i)))
    rw [kktJacobian_mulVec_s, Pi.zero_apply] at hi
    linarith
  -- Row 5 + strict complementarity (A5): d.s i * d.z i = 0 and d.w i = 0 off the active set
  have hrow5 : ∀ i : Fin p, v.z i * d.s i + v.s i * d.z i = 0 := fun i ↦ by
    have hi := congr_fun hmul (Sum.inr (Sum.inr (Sum.inr i)))
    rwa [kktJacobian_mulVec_z, Pi.zero_apply] at hi
  have hdsdz : ∀ i : Fin p, d.s i * d.z i = 0 := by
    intro i
    rcases mul_eq_zero.mp (hA5 i).2 with hzi | hsi
    · have hs_pos : 0 < v.s i := by linarith [(hA5 i).1]
      have h5 := hrow5 i
      rw [hzi, zero_mul, zero_add] at h5
      have hdz : d.z i = 0 := (mul_eq_zero.mp h5).resolve_left (ne_of_gt hs_pos)
      simp [hdz]
    · have hz_pos : 0 < v.z i := by linarith [(hA5 i).1]
      have h5 := hrow5 i
      rw [hsi, zero_mul, add_zero] at h5
      have hds : d.s i = 0 := (mul_eq_zero.mp h5).resolve_left (ne_of_gt hz_pos)
      simp [hds]
  have hdw_inactive : ∀ i : Fin p, i ∉ P.activeSet v.x → d.w i = 0 := by
    intro i hi
    have hsi_ne : v.s i ≠ 0 := by
      rw [hs_eq i]
      simpa [NonlinearProgram.mem_activeSet_iff] using hi
    have hzi : v.z i = 0 := (mul_eq_zero.mp (hA5 i).2).resolve_right hsi_ne
    have h5 := hrow5 i
    rw [hzi, zero_mul, zero_add] at h5
    have hdz : d.z i = 0 := (mul_eq_zero.mp h5).resolve_left hsi_ne
    rw [hdwz, hdz]
  -- Row 2: (∇h)ᵀ d.x = 0
  have hrow2 : (eqJac P v.x)ᵀ *ᵥ d.x.ofLp = 0 := by
    ext j
    have hj := congr_fun hmul (Sum.inl (Sum.inr j))
    rwa [kktJacobian_mulVec_y, Pi.zero_apply] at hj
  -- Row 3: (∇g)ᵀ d.x = d.s
  have hrow3 : (ineqJac P v.x)ᵀ *ᵥ d.x.ofLp = d.s := by
    ext i
    have hi := congr_fun hmul (Sum.inr (Sum.inl i))
    rw [kktJacobian_mulVec_w, Pi.zero_apply] at hi
    linarith
  -- Row 1: H d.x = ∇h d.y + ∇g d.w
  have hrow1 : P.lagrangianHessianMatrix v.x v.y v.w *ᵥ d.x.ofLp =
      eqJac P v.x *ᵥ d.y + ineqJac P v.x *ᵥ d.w := by
    ext i
    have hi := congr_fun hmul (Sum.inl (Sum.inl i))
    rw [kktJacobian_mulVec_x, Pi.zero_apply] at hi
    simp only [Pi.add_apply]
    linarith
  -- Quadratic form vanishes: d.xᵀ H d.x = 0, so d.x = 0 by (A4)
  have hquad : d.x.ofLp ⬝ᵥ (P.lagrangianHessianMatrix v.x v.y v.w *ᵥ d.x.ofLp) = 0 := by
    rw [hrow1, dotProduct_add]
    have ht1 : d.x.ofLp ⬝ᵥ (eqJac P v.x *ᵥ d.y) = ((eqJac P v.x)ᵀ *ᵥ d.x.ofLp) ⬝ᵥ d.y := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
    have ht2 : d.x.ofLp ⬝ᵥ (ineqJac P v.x *ᵥ d.w) = ((ineqJac P v.x)ᵀ *ᵥ d.x.ofLp) ⬝ᵥ d.w := by
      rw [dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [ht1, ht2, hrow2, zero_dotProduct, zero_add, hrow3, hdwz]
    exact Finset.sum_eq_zero fun i _ ↦ hdsdz i
  have hdx : d.x.ofLp = 0 := by
    by_contra hne
    exact ne_of_gt (hA4 d.x.ofLp hne) hquad
  have hds : d.s = 0 := by
    rw [← hrow3, hdx, Matrix.mulVec_zero]
  -- Row 1 reduces to ∑ d.y_j • ∇h_j + ∑ d.w_i • ∇g_i = 0; apply LICQ (A3)
  have hsum_grad : (∑ j : Fin m, d.y j • ∇ (P.eqCon j) v.x) +
      (∑ i : Fin p, d.w i • ∇ (P.ineqCon i) v.x) = 0 := by
    ext k
    have hk := congr_fun hrow1 k
    rw [hdx, Matrix.mulVec_zero, Pi.zero_apply, Pi.add_apply] at hk
    simp only [Matrix.mulVec, dotProduct, eqJac_apply, ineqJac_apply] at hk
    simp only [PiLp.add_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.zero_apply]
    have hs1 : ∑ j : Fin m, d.y j * (∇ (P.eqCon j) v.x).ofLp k =
        ∑ j : Fin m, (∇ (P.eqCon j) v.x).ofLp k * d.y j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    have hs2 : ∑ i : Fin p, d.w i * (∇ (P.ineqCon i) v.x).ofLp k =
        ∑ i : Fin p, (∇ (P.ineqCon i) v.x).ofLp k * d.w i :=
      Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    linarith
  have hsum_fderiv : (∑ j : Fin m, d.y j • fderiv ℝ (P.eqCon j) v.x) +
      (∑ i : Fin p, d.w i • fderiv ℝ (P.ineqCon i) v.x) = 0 := by
    have hmap := congr_arg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hsum_grad
    simp only [map_add, map_sum, map_smul, map_zero] at hmap
    convert hmap using 2
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [gradient]
    · exact Finset.sum_congr rfl fun i _ ↦ by simp [gradient]
  obtain ⟨hdy, hdw⟩ :=
    (P.hasLICQ_iff_forall_sum_eq_zero v.x).mp hA3 d.y d.w hdw_inactive hsum_fderiv
  have hdz : d.z = 0 := by rw [← hdwz, hdw]
  rw [← hd_vec]
  ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩)
  · simp [congr_fun hdx i]
  · simp [congr_fun hdy j]
  · simp [congr_fun hdw i]
  · simp [congr_fun hds i]
  · simp [congr_fun hdz i]

/-- Corollary of Proposition 2.1: under `(A1)`, `C²` smoothness `(A2)` (strictly generalizing the
paper's `C³` + Lipschitz assumption), `(A3)`, `(A4)`, and `(A5)`, the matrix inverse `(k'(v))⁻¹`
satisfies both two-sided inverse identities and `kktJacobianCLM P v` is the genuine strict Fréchet
derivative of `kktMapVec P` at `stateToVec v`. -/
theorem kktJacobian_inv_exists_of_A1_A5 {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (hA1 : kktMap P v = 0 ∧ IsNonneg v)
    (hA3 : P.HasLICQ v.x)
    (hA4 : ∀ η : Fin n → ℝ, η ≠ 0 → 0 < η ⬝ᵥ (P.lagrangianHessianMatrix v.x v.y v.w *ᵥ η))
    (hA5 : ∀ i : Fin p, 0 < v.z i + v.s i ∧ v.z i * v.s i = 0) :
    (kktJacobian P v * (kktJacobian P v)⁻¹ = 1 ∧
      (kktJacobian P v)⁻¹ * kktJacobian P v = 1) ∧
      HasStrictFDerivAt (kktMapVec P) (kktJacobianCLM P v) (stateToVec v) := by
  obtain ⟨hunit, hstrict⟩ := kktJacobian_isUnit_of_A1_A5 P v hf hEq hIneq hA1 hA3 hA4 hA5
  have hdet : IsUnit (kktJacobian P v).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  exact ⟨⟨Matrix.mul_nonsing_inv _ hdet, Matrix.nonsing_inv_mul _ hdet⟩, hstrict⟩

/-! ### 3. Continuous Linear Equivalence for a Nonsingular KKT Jacobian -/

private noncomputable def kktJacobianCLE {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hunit : IsUnit (kktJacobian P v)) :
    (BlockIdx n m p → ℝ) ≃L[ℝ] (BlockIdx n m p → ℝ) :=
  let hdet : IsUnit (kktJacobian P v).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  let eLin : (BlockIdx n m p → ℝ) ≃ₗ[ℝ] (BlockIdx n m p → ℝ) :=
    { toLinearMap := Matrix.toLin' (kktJacobian P v)
      invFun := fun y ↦ (kktJacobian P v)⁻¹ *ᵥ y
      left_inv := fun u ↦ by
        change (kktJacobian P v)⁻¹ *ᵥ (kktJacobian P v *ᵥ u) = u
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
      right_inv := fun y ↦ by
        change kktJacobian P v *ᵥ ((kktJacobian P v)⁻¹ *ᵥ y) = y
        rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec] }
  eLin.toContinuousLinearEquiv

private lemma kktJacobianCLE_toCLM {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hunit : IsUnit (kktJacobian P v)) :
    (kktJacobianCLE P v hunit : (BlockIdx n m p → ℝ) →L[ℝ] (BlockIdx n m p → ℝ)) =
      kktJacobianCLM P v := by
  ext u idx
  rw [kktJacobianCLM_apply]
  rfl

private lemma kktJacobianCLE_symm_apply {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hunit : IsUnit (kktJacobian P v)) (y : BlockIdx n m p → ℝ) :
    (kktJacobianCLE P v hunit).symm y = (kktJacobian P v)⁻¹ *ᵥ y := rfl

/-! ### 4. Isolated Local Optimizers and Local Uniqueness (Remark 2.1) -/

/-- **Remark 2.1 (isolated local minimizer)**: under `C²` smoothness and assumptions `(A1)`,
`(A3)`, `(A4)`, `(A5)`, the primal point `v.x` is an isolated local minimizer of `P.obj` on
`P.feasibleSet`. -/
theorem isIsolatedLocalMinOn_of_A1_A5 {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (hA1 : kktMap P v = 0 ∧ IsNonneg v)
    (hA3 : P.HasLICQ v.x)
    (hA4 : ∀ η : Fin n → ℝ, η ≠ 0 → 0 < η ⬝ᵥ (P.lagrangianHessianMatrix v.x v.y v.w *ᵥ η))
    (hA5 : ∀ i : Fin p, 0 < v.z i + v.s i ∧ v.z i * v.s i = 0) :
    IsIsolatedLocalMinOn P.obj P.feasibleSet v.x := by
  obtain ⟨hkkt, hwz, hs_eq⟩ := (kktMap_eq_zero_iff_isKKTPoint P v).mp hA1
  have hstrict : P.HasStrictComplementarity v.x v.w := by
    rw [NonlinearProgram.hasStrictComplementarity_iff_ineqCon]
    intro i hi
    have hsi : v.s i = 0 := by rw [hs_eq i, hi]
    have hzpos : 0 < v.z i := by linarith [(hA5 i).1]
    rwa [hwz]
  exact P.isIsolatedLocalMinOn_of_ssosc_matrix hf hEq hIneq hA3 hkkt hstrict
    (fun η _ hne ↦ hA4 η hne)

/-- **Remark 2.1 (local uniqueness of KKT zeros)**: at a `C²` KKT zero with nonsingular Jacobian
`k'(v)`, `stateToVec v` is the unique zero of `kktMapVec P` in an open neighborhood. -/
theorem eventually_unique_kktMap_zero_of_isUnit {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x)
    (hk : kktMap P v = 0)
    (hunit : IsUnit (kktJacobian P v)) :
    ∃ U ∈ 𝓝 (stateToVec v), ∀ u ∈ U, kktMapVec P u = 0 → u = stateToVec v := by
  let e := kktJacobianCLE P v hunit
  have hstrict : HasStrictFDerivAt (kktMapVec P) (e : _ →L[ℝ] _) (stateToVec v) := by
    rw [kktJacobianCLE_toCLM]
    exact hasStrictFDerivAt_kktMapVec P v hf hEq hIneq
  let φ := hstrict.toOpenPartialHomeomorph (kktMapVec P)
  refine ⟨φ.source, φ.open_source.mem_nhds hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩
  intro u hu hku
  apply φ.injOn hu hstrict.mem_toOpenPartialHomeomorph_source
  change kktMapVec P u = kktMapVec P (stateToVec v)
  rw [hku, kktMapVec_stateToVec, hk]

/-! ### 5. Local Central Path Existence and Derivative (Proposition 3.1) -/

private lemma isOpen_strictlyPositive (n m p : ℕ) :
    IsOpen {u : BlockIdx n m p → ℝ | IsStrictlyPositive (vecToState u)} := by
  have hw : IsOpen {u : BlockIdx n m p → ℝ | ∀ i : Fin p, 0 < u (Sum.inr (Sum.inl i))} := by
    rw [show {u : BlockIdx n m p → ℝ | ∀ i : Fin p, 0 < u (Sum.inr (Sum.inl i))} =
        ⋂ i : Fin p, {u | 0 < u (Sum.inr (Sum.inl i))} by ext u; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply _)
  have hs : IsOpen
      {u : BlockIdx n m p → ℝ | ∀ i : Fin p, 0 < u (Sum.inr (Sum.inr (Sum.inl i)))} := by
    rw [show {u : BlockIdx n m p → ℝ | ∀ i : Fin p, 0 < u (Sum.inr (Sum.inr (Sum.inl i)))} =
        ⋂ i : Fin p, {u | 0 < u (Sum.inr (Sum.inr (Sum.inl i)))} by ext u; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply _)
  have hz : IsOpen
      {u : BlockIdx n m p → ℝ | ∀ i : Fin p, 0 < u (Sum.inr (Sum.inr (Sum.inr i)))} := by
    rw [show {u : BlockIdx n m p → ℝ | ∀ i : Fin p, 0 < u (Sum.inr (Sum.inr (Sum.inr i)))} =
        ⋂ i : Fin p, {u | 0 < u (Sum.inr (Sum.inr (Sum.inr i)))} by ext u; simp]
    exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (continuous_apply _)
  convert (hw.inter (hs.inter hz)) using 1
  ext u
  simp [isStrictlyPositive_iff]

/-- **Proposition 3.1** (`\label{yiy22}`, local central path): at a strictly positive point `v₀`
where the program is `C²` and the KKT Jacobian `k'(v₀)` is nonsingular, the homotopy system
`k(v(t)) = t • k(v₀)` admits a unique local strictly positive continuous curve `γ(t)` through
`γ(1) = v₀`, with first-order derivative `v̇(1) = k'(v₀)⁻¹ k(v₀)`. -/
theorem exists_local_centralPath_of_isUnit {n m p : ℕ} (P : NLP n m p) (v₀ : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v₀.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v₀.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v₀.x)
    (hv₀ : IsStrictlyPositive v₀)
    (hunit : IsUnit (kktJacobian P v₀)) :
    ∃ (δ : ℝ) (γ : ℝ → State n m p) (U : Set (BlockIdx n m p → ℝ)),
      0 < δ ∧
      Continuous (fun t ↦ stateToVec (γ t)) ∧
      IsOpen U ∧
      stateToVec v₀ ∈ U ∧
      γ 1 = v₀ ∧
      (∀ t ∈ Set.Ioo (1 - δ) (1 + δ),
        kktMap P (γ t) = t • kktMap P v₀ ∧
        IsStrictlyPositive (γ t) ∧
        stateToVec (γ t) ∈ U) ∧
      (∀ t ∈ Set.Ioo (1 - δ) (1 + δ), ∀ v : State n m p,
        stateToVec v ∈ U → kktMap P v = t • kktMap P v₀ → v = γ t) ∧
      HasDerivAt (fun t ↦ stateToVec (γ t)) ((kktJacobian P v₀)⁻¹ *ᵥ kktMap P v₀) 1 := by
  let e := kktJacobianCLE P v₀ hunit
  have hstrict : HasStrictFDerivAt (kktMapVec P) (e : _ →L[ℝ] _) (stateToVec v₀) := by
    rw [kktJacobianCLE_toCLM]
    exact hasStrictFDerivAt_kktMapVec P v₀ hf hEq hIneq
  let φ := hstrict.toOpenPartialHomeomorph (kktMapVec P)
  have hv₀_src : stateToVec v₀ ∈ φ.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hk₀_tgt : kktMap P v₀ ∈ φ.target := by
    have h := φ.map_source hv₀_src
    simpa [φ, kktMapVec_stateToVec] using h
  let W : Set (BlockIdx n m p → ℝ) := {u | IsStrictlyPositive (vecToState u)}
  have hW_open : IsOpen W := isOpen_strictlyPositive n m p
  have hv₀_W : stateToVec v₀ ∈ W := by simpa [W] using hv₀
  -- Open neighborhood of k(v₀) inside φ.target whose φ.symm-image stays in W
  let T : Set (BlockIdx n m p → ℝ) := φ.target ∩ φ.symm ⁻¹' W
  have hT_open : IsOpen T := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hW_open
  have hk₀_T : kktMap P v₀ ∈ T := by
    refine ⟨hk₀_tgt, ?_⟩
    have hinv : φ.symm (kktMap P v₀) = stateToVec v₀ := by
      have h := φ.left_inv hv₀_src
      simpa [φ, kktMapVec_stateToVec] using h
    simpa [Set.mem_preimage, hinv] using hv₀_W
  -- Pull back T along t ↦ t • k(v₀)
  let ψ : ℝ → BlockIdx n m p → ℝ := fun t ↦ t • kktMap P v₀
  have hψ_cont : Continuous ψ := continuous_id.smul continuous_const
  have h1_mem : (1 : ℝ) ∈ ψ ⁻¹' T := by
    simpa [ψ, one_smul] using hk₀_T
  have hpre_open : IsOpen (ψ ⁻¹' T) := hT_open.preimage hψ_cont
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hpre_open 1 h1_mem
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hIcc_sub : Set.Icc (1 - δ) (1 + δ) ⊆ ψ ⁻¹' T := by
    intro t ht
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [δ] at ht
    constructor <;> linarith [ht.1, ht.2]
  -- Define globally continuous clamped curve γ(t) = vecToState (φ.symm (clamp t • k(v₀)))
  let clamp : ℝ → ℝ := fun t ↦ max (1 - δ) (min (1 + δ) t)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc (1 - δ) (1 + δ) := fun t ↦
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc (1 - δ) (1 + δ), clamp t = t := fun t ht ↦ by
    dsimp only [clamp]
    rw [min_eq_right ht.2, max_eq_right ht.1]
  let γ : ℝ → State n m p := fun t ↦ vecToState (φ.symm (ψ (clamp t)))
  have hγ_vec : (fun t ↦ stateToVec (γ t)) = fun t ↦ φ.symm (ψ (clamp t)) := by
    ext t idx
    simp [γ]
  have hγ_cont : Continuous (fun t ↦ stateToVec (γ t)) := by
    rw [hγ_vec]
    exact φ.continuousOn_symm.comp_continuous (hψ_cont.comp hclamp_cont)
      fun t ↦ (hIcc_sub (hclamp_mem t)).1
  have hγ_one : γ 1 = v₀ := by
    have h1_Icc : (1 : ℝ) ∈ Set.Icc (1 - δ) (1 + δ) := ⟨by linarith, by linarith⟩
    have hc1 : clamp 1 = 1 := hclamp_eq 1 h1_Icc
    have hinv : φ.symm (kktMap P v₀) = stateToVec v₀ := by
      have h := φ.left_inv hv₀_src
      simpa [φ, kktMapVec_stateToVec] using h
    simp only [γ, hc1, ψ, one_smul, hinv, vecToState_stateToVec]
  refine ⟨δ, γ, φ.source, hδ_pos, hγ_cont, φ.open_source, hv₀_src, hγ_one, ?_, ?_, ?_⟩
  · intro t ht
    have ht_Icc : t ∈ Set.Icc (1 - δ) (1 + δ) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hct : clamp t = t := hclamp_eq t ht_Icc
    have hT_t : ψ t ∈ T := hIcc_sub ht_Icc
    have hvec : stateToVec (γ t) = φ.symm (ψ t) := by
      simp [γ, hct]
    refine ⟨?_, ?_, ?_⟩
    · rw [← kktMapVec_stateToVec, hvec]
      exact φ.right_inv hT_t.1
    · simpa [γ, hct, W, Set.mem_preimage] using hT_t.2
    · rw [hvec]
      exact φ.map_target hT_t.1
  · intro t ht v hvU hkv
    have ht_Icc : t ∈ Set.Icc (1 - δ) (1 + δ) := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hct : clamp t = t := hclamp_eq t ht_Icc
    have hT_t : ψ t ∈ T := hIcc_sub ht_Icc
    have hγU : stateToVec (γ t) ∈ φ.source := by
      rw [show stateToVec (γ t) = φ.symm (ψ t) by simp [γ, hct]]
      exact φ.map_target hT_t.1
    have hγk : kktMap P (γ t) = t • kktMap P v₀ := by
      rw [← kktMapVec_stateToVec, show stateToVec (γ t) = φ.symm (ψ t) by simp [γ, hct]]
      exact φ.right_inv hT_t.1
    have heq_vec : stateToVec v = stateToVec (γ t) := by
      apply φ.injOn hvU hγU
      change kktMapVec P (stateToVec v) = kktMapVec P (stateToVec (γ t))
      rw [kktMapVec_stateToVec, kktMapVec_stateToVec, hkv, hγk]
    rw [← vecToState_stateToVec v, heq_vec, vecToState_stateToVec]
  · -- Derivative at t = 1: (stateToVec ∘ γ)'(1) = k'(v₀)⁻¹ k(v₀)
    have hinv_fderiv :
        HasFDerivAt φ.symm (e.symm : (BlockIdx n m p → ℝ) →L[ℝ] (BlockIdx n m p → ℝ))
          (ψ 1) := by
      have h := hstrict.to_localInverse
      rw [hstrict.localInverse_def] at h
      simpa [φ, ψ, one_smul, kktMapVec_stateToVec] using h.hasFDerivAt
    have hψ_deriv : HasDerivAt ψ (kktMap P v₀) (1 : ℝ) := by
      simpa [ψ] using (hasDerivAt_id (1 : ℝ)).smul_const (kktMap P v₀)
    have hcomp : HasDerivAt (fun t ↦ φ.symm (ψ t)) (e.symm (kktMap P v₀)) (1 : ℝ) := by
      simpa [Function.comp_def] using hinv_fderiv.comp_hasDerivAt (1 : ℝ) hψ_deriv
    have hev : (fun t ↦ stateToVec (γ t)) =ᶠ[𝓝 (1 : ℝ)] fun t ↦ φ.symm (ψ t) := by
      filter_upwards [Ioo_mem_nhds (by linarith : 1 - δ < 1) (by linarith : 1 < 1 + δ)] with t ht
      rw [show stateToVec (γ t) = φ.symm (ψ (clamp t)) by simp [γ]]
      rw [hclamp_eq t ⟨le_of_lt ht.1, le_of_lt ht.2⟩]
    have hderiv := hcomp.congr_of_eventuallyEq hev
    simpa [e, kktJacobianCLE_symm_apply] using hderiv

end Papers.arxiv_2406_00436

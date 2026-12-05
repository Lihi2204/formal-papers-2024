module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Zaid Ahsan, Harry Dankowicz, Christian Kuehn, "Adjoint-Based Projections for Uncertainty
Quantification near Stochastically Perturbed Limit Cycles and Tori", arXiv:2404.13429 (v1),
https://arxiv.org/abs/2404.13429. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv-2404.13429/README.md. -/

public import Papers.arxiv_2404_13429.QuasiperiodicDefs
public import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Adjoint Boundary-Value Problem and Local Decomposition Along Quasiperiodic Tori

This module formalizes Section 3.1.1 of Ahsan, Dankowicz, and Kuehn (`arXiv:2404.13429v1`) under
standard Lean axioms:

- **Lemma 3.1 (`\label{lem:nullspacequa}`)**: pointwise biorthogonality of `w_t(φ)`, `w_{φ_i}(φ)`
  with `∂_t γ(φ, 0)`, `∂_{φ_j} γ(φ, 0)` and uniqueness in the left nullspace of `Γ_0`.
- **Corollary 3.2**: intertwining of `Γ_t` with `Q(·, t)` and tangential characterization of the
  right nullspace of `Γ_0`.
- **Lemma 3.3 (`\label{lem:adjbvpquasi}`)**: existence and uniqueness of solutions to the
  quasiperiodic adjoint boundary-value problem under `UnitAddTorus.IsNonResonantModZ o.ρ`.
  (Explicit decoupled Hopf torus witnesses and the homogeneous-resonance counterexample live in
  `QuasiperiodicHopfTori.lean`.)
- **Corollary 3.4**: outer-product decomposition, kernel, and orthogonal-hyperplane range of
  `Q(φ, t)`.
- **Lemma 3.5 (`\label{lem:localqua}`)**: local `C¹` phase-time-transversal decomposition near
  `γ(φ₀, t₀)` via the implicit function theorem.
- **Corollary 3.6 (`\label{cor:transdynquasi}`)**: time derivative of `Q(ψ, τ)` and exact
  first-order differential projection onto transversal displacements.

## Source correspondence

- `arXiv:2404.13429v1`, Section 3.1.1 (lines 707–877 of `AhsanDankowiczKuehn.tex`):
  `\label{lem:nullspacequa}`, `\label{eq:normalize1}`, `\label{eq:normalize2}`, Corollary 3.2,
  `\label{lem:adjbvpquasi}`, `\label{eq:covardifftorus}`, Corollary 3.4, `\label{lem:localqua}`,
  `\label{eq_F_torus}`, `\label{cor:transdynquasi}`, `\label{eq:dx_tr in Qtorus}`,
  `\label{eq:Qdotx_trtorus}`.

## Formalization notes

- **Section 3.1, line 674 & Lemma 3.3 (`\label{lem:adjbvpquasi}`, `arXiv:2404.13429v1`)**: Lemma 3.3
  holds under the full non-resonance condition `UnitAddTorus.IsNonResonantModZ o.ρ`; see
  `QuasiperiodicHopfTori.lean` and `README.md#formalization-notes` for the `m = 2`
  homogeneous-resonance counterexample
  (`rᵀ ρ ≠ 1` vs `kᵀ ρ ∈ ℤ`).
-/

public section

open Filter Set MeasureTheory intervalIntegral ContinuousLinearMap
open scoped Matrix Matrix.Norms.Operator RealInnerProductSpace Topology ContDiff

namespace Papers.arxiv_2404_13429

section Helpers

private noncomputable def toEuclideanCLE'' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ]
      (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toContinuousLinearEquiv

private noncomputable def transposeCLE'' (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ ≃L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toContinuousLinearEquiv

private noncomputable def matrixPiCLE'' (a b : ℕ) :
    Matrix (Fin a) (Fin b) ℝ ≃L[ℝ] (Fin a → Fin b → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun M i j ↦ M i j
      invFun := Matrix.of
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private theorem hasDerivAt_matrix_mul {a b c : ℕ} {M : ℝ → Matrix (Fin a) (Fin b) ℝ}
    {M' : Matrix (Fin a) (Fin b) ℝ} {N : ℝ → Matrix (Fin b) (Fin c) ℝ}
    {N' : Matrix (Fin b) (Fin c) ℝ} {t : ℝ} (hM : HasDerivAt M M' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N t + M t * N') t := by
  have hm_ij : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t := fun i j ↦ by
    have h1 := (matrixPiCLE'' a b).hasFDerivAt.comp_hasDerivAt t hM
    exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp h1) i)) j
  have hn_jk : ∀ j k, HasDerivAt (fun s ↦ N s j k) (N' j k) t := fun j k ↦ by
    have h1 := (matrixPiCLE'' b c).hasFDerivAt.comp_hasDerivAt t hN
    exact (hasDerivAt_pi.mp ((hasDerivAt_pi.mp h1) j)) k
  have hpi : HasDerivAt (fun s (i : Fin a) (k : Fin c) ↦ (M s * N s) i k)
      (fun i k ↦ (M' * N t + M t * N') i k) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun k ↦ by
      simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact (HasDerivAt.sum fun j (_ : j ∈ Finset.univ) ↦
        (hm_ij i j).mul (hn_jk j k)).congr_of_eventuallyEq (.of_forall fun s ↦ by simp)
  exact ((matrixPiCLE'' a c).symm.hasFDerivAt.comp_hasDerivAt t hpi).congr_deriv rfl

private theorem fderiv_uncurry_apply {m : ℕ} {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {F : (Fin m → ℝ) → ℝ → B} {ψ dψ : Fin m → ℝ} {τ dτ : ℝ}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (ψ, τ)) :
    fderiv ℝ (Function.uncurry F) (ψ, τ) (dψ, dτ) =
      dτ • deriv (F ψ) τ +
        ∑ i : Fin m, dψ i • fderiv ℝ (fun φ ↦ F φ τ) ψ (Pi.single i (1 : ℝ)) := by
  have ht : HasDerivAt (F ψ) (fderiv ℝ (Function.uncurry F) (ψ, τ) (0, 1)) τ :=
    hF.hasFDerivAt.comp_hasDerivAt τ (HasDerivAt.prodMk (hasDerivAt_const τ ψ) (hasDerivAt_id τ))
  have hp : ∀ i : Fin m, fderiv ℝ (fun φ ↦ F φ τ) ψ (Pi.single i (1 : ℝ)) =
      fderiv ℝ (Function.uncurry F) (ψ, τ) (Pi.single i (1 : ℝ), 0) := fun i ↦ by
    have hm : HasFDerivAt (fun φ : Fin m → ℝ ↦ (φ, τ))
        (ContinuousLinearMap.inl ℝ (Fin m → ℝ) ℝ) ψ :=
      (hasFDerivAt_id ψ).prodMk (hasFDerivAt_const τ ψ)
    have hcomp : HasFDerivAt (Function.uncurry F ∘ fun φ ↦ (φ, τ))
        ((fderiv ℝ (Function.uncurry F) (ψ, τ)).comp (inl ℝ (Fin m → ℝ) ℝ)) ψ :=
      hF.hasFDerivAt.comp ψ hm
    change fderiv ℝ (Function.uncurry F ∘ fun φ ↦ (φ, τ)) ψ _ = _
    rw [hcomp.fderiv, comp_apply, inl_apply]
  have hdec : (dψ, dτ) = dτ • ((0 : Fin m → ℝ), (1 : ℝ)) +
      ∑ i : Fin m, dψ i • (Pi.single i (1 : ℝ), (0 : ℝ)) := by
    refine Prod.ext ?_ ?_
    · ext j; dsimp; rw [Prod.fst_sum]; simp [Finset.sum_apply, Pi.single_apply]
    · dsimp; rw [Prod.snd_sum]; simp
  rw [ht.deriv, hdec, map_add, map_smul, map_sum]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, hp i]

private theorem transpose_vecMulVec {n : ℕ} (u v : Fin n → ℝ) :
    (Matrix.vecMulVec u v)ᵀ = Matrix.vecMulVec v u := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

end Helpers

namespace NormallyHyperbolicTorus

variable {n m : ℕ} (o : NormallyHyperbolicTorus n m)

/-! ### Part 1: Lemma 3.1 and Corollary 3.2 — Nullspaces of `Γ_0` and Biorthogonality -/

private theorem zero_mem_transversalSections :
    (0 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) ∈ o.transversalSections :=
  (o.mem_transversalSections_iff 0).mpr
    ⟨0, continuous_const, fun _ _ ↦ rfl, funext fun _ ↦ (map_zero _).symm⟩

private theorem continuous_and_per_of_mem_transversalSections
    {u : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} (hu : u ∈ o.transversalSections) :
    Continuous u ∧ IsZPeriodic u := by
  obtain ⟨δ, hδ_cont, hδ_per, rfl⟩ := (o.mem_transversalSections_iff u).mp hu
  refine ⟨((toEuclideanCLE'' n).continuous.comp o.contDiff_projZero.continuous).clm_apply hδ_cont,
    fun k φ ↦ ?_⟩
  dsimp
  rw [o.isZPeriodic_projZero k φ, hδ_per k φ]

/-- Monodromy-projection intertwining `X(φ - ρ, 1) * Q(φ - ρ, 0) = Q(φ, 0) * X(φ - ρ, 1)`. -/
theorem fundMat_sub_mul_projZero (φ : Fin m → ℝ) :
    o.fundMat (φ - o.ρ) 1 * o.projZero (φ - o.ρ) = o.projZero φ * o.fundMat (φ - o.ρ) 1 := by
  have hq : o.fundMat (φ - o.ρ) 1 * o.projZero (φ - o.ρ) * o.fundMatInv (φ - o.ρ) 1 =
      o.projZero φ := by
    simpa [o.proj_def, sub_add_cancel] using o.proj_add_one (φ - o.ρ) 0
  calc
    o.fundMat (φ - o.ρ) 1 * o.projZero (φ - o.ρ)
        = (o.fundMat (φ - o.ρ) 1 * o.projZero (φ - o.ρ) * o.fundMatInv (φ - o.ρ) 1) *
            o.fundMat (φ - o.ρ) 1 := by
          rw [Matrix.mul_assoc (o.fundMat (φ - o.ρ) 1 * o.projZero (φ - o.ρ)),
            o.inv_mul_fundMat, Matrix.mul_one]
    _ = o.projZero φ * o.fundMat (φ - o.ρ) 1 := by rw [hq]

/-- Intertwining `Γ_0[Q(·, 0) δ] = Q(·, 0) Γ_0[δ]`. -/
theorem gammaZeroOp_projZero (δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    o.gammaZeroOp (fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero ψ) (δ ψ)) φ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) (o.gammaZeroOp δ φ) := by
  rw [o.gammaZeroOp_def, o.gammaZeroOp_def, map_sub, ← mul_apply_eq_comp, ← map_mul,
    o.fundMat_sub_mul_projZero, map_mul, mul_apply_eq_comp]

private theorem toEuclideanCLM_projZero_tangentVec (idx : Fin (m + 1)) (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) (o.tangentVec φ 0 idx) = 0 := by
  let v := fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero ψ) (o.tangentVec ψ 0 idx)
  have hv_mem : v ∈ o.transversalSections := by
    refine (o.mem_transversalSections_iff v).mpr ⟨fun ψ ↦ o.tangentVec ψ 0 idx, ?_, ?_, rfl⟩
    · refine Fin.cases ?_ ?_ idx
      · simp_rw [o.tangentVec_zero]
        exact o.contDiff_derivTime_uncurry.continuous.comp (continuous_id.prodMk continuous_const)
      · intro i; simp_rw [o.tangentVec_succ]
        exact (o.contDiff_derivPhase_uncurry i).continuous.comp
          (continuous_id.prodMk continuous_const)
    · refine Fin.cases ?_ ?_ idx
      · intro k ψ; simpa only [o.tangentVec_zero] using o.isZPeriodic_derivTime 0 k ψ
      · intro i k ψ; simpa only [o.tangentVec_succ] using o.isZPeriodic_derivPhase i 0 k ψ
  have hgv : o.gammaZeroOp v = o.gammaZeroOp 0 := by
    ext ψ; rw [o.gammaZeroOp_projZero]
    have h0 : o.gammaZeroOp (fun φ ↦ o.tangentVec φ 0 idx) ψ = 0 := by
      refine Fin.cases ?_ ?_ idx
      · simpa only [o.tangentVec_zero] using o.gammaZeroOp_derivTime ψ
      · intro i; simpa only [o.tangentVec_succ] using o.gammaZeroOp_derivPhase i ψ
    simp [h0, o.gammaZeroOp_def]
  exact congrFun
    (o.gammaZeroOp_bijOn_transversalSections.injOn hv_mem o.zero_mem_transversalSections hgv) φ

/-- `Q(φ, 0)` annihilates `∂_t γ(φ, 0)`. -/
theorem toEuclideanCLM_projZero_derivTime (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) (o.derivTime φ 0) = 0 := by
  simpa using o.toEuclideanCLM_projZero_tangentVec 0 φ

/-- `Q(φ, 0)` annihilates `∂_{φ_i} γ(φ, 0)`. -/
theorem toEuclideanCLM_projZero_derivPhase (i : Fin m) (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) (o.derivPhase i φ 0) = 0 := by
  simpa using o.toEuclideanCLM_projZero_tangentVec i.succ φ

/-- Matrix annihilation `Q(φ, 0) * ∇(φ, 0) = 0`. -/
@[simp] theorem projZero_mul_nablaMat (φ : Fin m → ℝ) : o.projZero φ * o.nablaMat φ 0 = 0 := by
  ext r idx
  have hlp := congrArg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp r)
    (o.toEuclideanCLM_projZero_tangentVec idx φ)
  simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hlp

/-- Unified initial biorthogonality `Ω(φ)ᵀ * ∇(φ, 0) = I_{m+1}`. -/
@[simp] theorem omegaMat_transpose_mul_nablaMat_zero (φ : Fin m → ℝ) :
    (o.omegaMat φ)ᵀ * o.nablaMat φ 0 = 1 := by
  apply o.eq_of_nablaMat_mul φ 0
  have h0 := o.projZero_mul_nablaMat φ
  rw [o.projZero_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, sub_eq_zero] at h0
  rw [Matrix.mul_one]; exact h0.symm

/-- Pointwise inner product of `o.covecZero φ idx` and `o.tangentVec φ 0 j` equals `δ_{idx, j}`. -/
theorem inner_covecZero_tangentVec_zero (φ : Fin m → ℝ) (idx j : Fin (m + 1)) :
    ⟪o.covecZero φ idx, o.tangentVec φ 0 j⟫ = if idx = j then 1 else 0 := by
  have hent := congrArg (fun M ↦ M idx j) (o.omegaMat_transpose_mul_nablaMat_zero φ)
  have hinner : ⟪o.covecZero φ idx, o.tangentVec φ 0 j⟫ =
      ((o.omegaMat φ)ᵀ * o.nablaMat φ 0) idx j := by
    rw [PiLp.inner_apply, Matrix.mul_apply]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [mul_comm]
  rw [hinner, hent, Matrix.one_apply]

/-- Normalization `⟪w_t(φ), ∂_t γ(φ, 0)⟫ = 1` (`\label{eq:normalize1}`). -/
@[simp] theorem inner_wTime_derivTime (φ : Fin m → ℝ) : ⟪o.wTime φ, o.derivTime φ 0⟫ = 1 := by
  simpa using o.inner_covecZero_tangentVec_zero φ 0 0

/-- Orthogonality `⟪w_t(φ), ∂_{φ_i} γ(φ, 0)⟫ = 0` (`\label{eq:normalize1}`). -/
@[simp] theorem inner_wTime_derivPhase (i : Fin m) (φ : Fin m → ℝ) :
    ⟪o.wTime φ, o.derivPhase i φ 0⟫ = 0 := by
  simpa [(Fin.succ_ne_zero i).symm] using o.inner_covecZero_tangentVec_zero φ 0 i.succ

/-- Orthogonality `⟪w_{φ_i}(φ), ∂_t γ(φ, 0)⟫ = 0` (`\label{eq:normalize1}`). -/
@[simp] theorem inner_wPhase_derivTime (i : Fin m) (φ : Fin m → ℝ) :
    ⟪o.wPhase i φ, o.derivTime φ 0⟫ = 0 := by
  simpa [Fin.succ_ne_zero] using o.inner_covecZero_tangentVec_zero φ i.succ 0

/-- Biorthogonality `⟪w_{φ_i}(φ), ∂_{φ_j} γ(φ, 0)⟫ = δ_{ij}` (`\label{eq:normalize2}`). -/
@[simp] theorem inner_wPhase_derivPhase (i j : Fin m) (φ : Fin m → ℝ) :
    ⟪o.wPhase i φ, o.derivPhase j φ 0⟫ = if i = j then 1 else 0 := by
  simpa [Fin.succ_inj] using o.inner_covecZero_tangentVec_zero φ i.succ j.succ

/-- Covector shift identity `Ω(φ)ᵀ * X^{-1}(φ, 1) = Ω(φ + ρ)ᵀ` from Lemma 3.1. -/
theorem omegaMat_transpose_mul_fundMatInv_one (φ : Fin m → ℝ) :
    (o.omegaMat φ)ᵀ * o.fundMatInv φ 1 = (o.omegaMat (φ + o.ρ))ᵀ := by
  apply o.eq_of_nablaMat_mul (φ + o.ρ) 0
  have h1 : o.fundMat φ 1 * o.nablaMat φ 0 = o.nablaMat (φ + o.ρ) 0 := by
    rw [o.fundMat_mul_nablaMat_zero, show (1 : ℝ) = 0 + 1 by ring, o.nablaMat_add_one]
  have hq : o.fundMat φ 1 * o.projZero φ * o.fundMatInv φ 1 = o.projZero (φ + o.ρ) := by
    simpa [o.proj_def] using o.proj_add_one φ 0
  rw [o.projZero_def φ, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc (o.fundMat φ 1), h1,
    Matrix.sub_mul, o.fundMat_mul_inv, Matrix.mul_assoc, o.projZero_def (φ + o.ρ)] at hq
  exact sub_right_injective hq

/-- Forward covector shift identity `Ω(φ + ρ)ᵀ * X(φ, 1) = Ω(φ)ᵀ`. -/
theorem omegaMat_transpose_add_mul_fundMat_one (φ : Fin m → ℝ) :
    (o.omegaMat (φ + o.ρ))ᵀ * o.fundMat φ 1 = (o.omegaMat φ)ᵀ := by
  rw [← o.omegaMat_transpose_mul_fundMatInv_one φ, Matrix.mul_assoc, o.inv_mul_fundMat,
    Matrix.mul_one]

/-- Covector shift `(X^{-1}(φ, 1))ᵀ w_t(φ) = w_t(φ + ρ)`. -/
theorem toEuclideanCLM_fundMatInv_one_transpose_wTime (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ 1)ᵀ (o.wTime φ) = o.wTime (φ + o.ρ) := by
  ext r; simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    using congrArg (fun M ↦ M 0 r) (o.omegaMat_transpose_mul_fundMatInv_one φ)

/-- Covector shift `(X(φ, 1))ᵀ w_t(φ + ρ) = w_t(φ)`. -/
theorem toEuclideanCLM_fundMat_one_transpose_wTime (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ 1)ᵀ (o.wTime (φ + o.ρ)) = o.wTime φ := by
  rw [← o.toEuclideanCLM_fundMatInv_one_transpose_wTime φ, ← mul_apply_eq_comp, ← map_mul,
    ← Matrix.transpose_mul, o.inv_mul_fundMat, Matrix.transpose_one, map_one, one_apply_eq_self]

/-- Covector shift `(X^{-1}(φ, 1))ᵀ w_{φ_i}(φ) = w_{φ_i}(φ + ρ)`. -/
theorem toEuclideanCLM_fundMatInv_one_transpose_wPhase (i : Fin m) (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ 1)ᵀ (o.wPhase i φ) = o.wPhase i (φ + o.ρ) := by
  ext r; simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm]
    using congrArg (fun M ↦ M i.succ r) (o.omegaMat_transpose_mul_fundMatInv_one φ)

/-- Covector shift `(X(φ, 1))ᵀ w_{φ_i}(φ + ρ) = w_{φ_i}(φ)`. -/
theorem toEuclideanCLM_fundMat_one_transpose_wPhase (i : Fin m) (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ 1)ᵀ (o.wPhase i (φ + o.ρ)) = o.wPhase i φ := by
  rw [← o.toEuclideanCLM_fundMatInv_one_transpose_wPhase i φ, ← mul_apply_eq_comp, ← map_mul,
    ← Matrix.transpose_mul, o.inv_mul_fundMat, Matrix.transpose_one, map_one, one_apply_eq_self]

/-- Membership of a continuous `ℤ^m`-periodic covector field `w` in the left nullspace of `Γ_0`:
`∫_{(0,1]^m} ⟪w(φ), Γ_0[δ](φ)⟫ dφ = 0` for all continuous `ℤ^m`-periodic `δ`. -/
def InLeftNullspaceGammaZero (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous w ∧ IsZPeriodic w ∧
    ∀ δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n),
      Continuous δ → IsZPeriodic δ → torusIntegral (fun φ ↦ ⟪w φ, o.gammaZeroOp δ φ⟫) = 0

/-- Explicit definition of `NormallyHyperbolicTorus.InLeftNullspaceGammaZero`. -/
theorem inLeftNullspaceGammaZero_def (w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) :
    o.InLeftNullspaceGammaZero w ↔
      Continuous w ∧ IsZPeriodic w ∧
        ∀ δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n),
          Continuous δ → IsZPeriodic δ → torusIntegral (fun φ ↦ ⟪w φ, o.gammaZeroOp δ φ⟫) = 0 := by
  rfl

/-- Shift-adjoint integral identity (`(731)–(733)` of `arXiv:2404.13429v1`) for `Γ_0`. -/
theorem torusIntegral_inner_gammaZeroOp {w δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hw_cont : Continuous w) (hw_per : IsZPeriodic w)
    (hδ_cont : Continuous δ) (hδ_per : IsZPeriodic δ) :
    torusIntegral (fun φ ↦ ⟪w φ, o.gammaZeroOp δ φ⟫) =
      torusIntegral (fun φ ↦
        ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ 1)ᵀ (w (φ + o.ρ)) - w φ, δ φ⟫) := by
  have hX_cont : Continuous (fun φ ↦ o.fundMat φ 1) :=
    o.contDiff_fundMat_uncurry.continuous.comp (continuous_id.prodMk continuous_const)
  let g₁ := fun φ ↦ ⟪w (φ + o.ρ), Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ 1) (δ φ)⟫
  let g₂ := fun φ ↦ ⟪w φ, δ φ⟫
  have hg₁_cont : Continuous g₁ :=
    continuous_inner.comp ((hw_cont.comp (continuous_id.add continuous_const)).prodMk
      (((toEuclideanCLE'' n).continuous.comp hX_cont).clm_apply hδ_cont))
  have hg₁_sub_cont : Continuous (fun φ ↦ g₁ (φ - o.ρ)) :=
    hg₁_cont.comp (continuous_id.sub continuous_const)
  have hg₂_cont : Continuous g₂ := continuous_inner.comp (hw_cont.prodMk hδ_cont)
  have hg₁_per : IsZPeriodic g₁ := fun k φ ↦ by
    dsimp [g₁]
    have hsh : φ + (fun i ↦ (k i : ℝ)) + o.ρ = φ + o.ρ + fun i ↦ (k i : ℝ) := by ext i; simp; ring
    have hXp : o.fundMat (φ + fun i ↦ (k i : ℝ)) 1 = o.fundMat φ 1 := o.isZPeriodic_fundMat 1 k φ
    rw [hsh, hw_per k (φ + o.ρ), hXp, hδ_per k φ]
  have hlhs : (fun φ ↦ ⟪w φ, o.gammaZeroOp δ φ⟫) = fun φ ↦ g₁ (φ - o.ρ) - g₂ φ :=
    funext fun φ ↦ by simp [o.gammaZeroOp_def, g₁, g₂, inner_sub_right]
  rw [hlhs, torusIntegral_sub hg₁_sub_cont hg₂_cont,
    torusIntegral_sub_right hg₁_cont hg₁_per o.ρ, ← torusIntegral_sub hg₁_cont hg₂_cont]
  congr 1; ext φ; simp [g₁, g₂, inner_sub_left, inner_toEuclideanCLM_transpose]

/-- Characterization of `InLeftNullspaceGammaZero` by `(X(φ, 1))ᵀ w(φ + ρ) = w(φ)`. -/
theorem inLeftNullspaceGammaZero_iff_shift {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hw_cont : Continuous w) (hw_per : IsZPeriodic w) :
    o.InLeftNullspaceGammaZero w ↔
      ∀ φ, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ 1)ᵀ (w (φ + o.ρ)) = w φ := by
  have hX_cont : Continuous (fun φ ↦ (o.fundMat φ 1)ᵀ) :=
    (transposeCLE'' n).continuous.comp
      (o.contDiff_fundMat_uncurry.continuous.comp (continuous_id.prodMk continuous_const))
  let r := fun φ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ 1)ᵀ (w (φ + o.ρ)) - w φ
  have hr_cont : Continuous r :=
    (((toEuclideanCLE'' n).continuous.comp hX_cont).clm_apply
      (hw_cont.comp (continuous_id.add continuous_const))).sub hw_cont
  have hr_per : IsZPeriodic r := fun k φ ↦ by
    dsimp [r]
    have hsh : φ + (fun i ↦ (k i : ℝ)) + o.ρ = φ + o.ρ + fun i ↦ (k i : ℝ) := by ext i; simp; ring
    have hXp : o.fundMat (φ + fun i ↦ (k i : ℝ)) 1 = o.fundMat φ 1 := o.isZPeriodic_fundMat 1 k φ
    rw [hXp, hsh, hw_per k (φ + o.ρ), hw_per k φ]
  refine ⟨fun ⟨_, _, hnull⟩ φ ↦ sub_eq_zero.mp
    (eq_zero_of_forall_torusIntegral_inner_eq_zero hr_cont hr_per (fun δ hδ_c hδ_p ↦ by
      rw [← o.torusIntegral_inner_gammaZeroOp hw_cont hw_per hδ_c hδ_p]
      exact hnull δ hδ_c hδ_p) φ), fun hsh ↦ ⟨hw_cont, hw_per, fun δ hδ_c hδ_p ↦ ?_⟩⟩
  rw [o.torusIntegral_inner_gammaZeroOp hw_cont hw_per hδ_c hδ_p]; simp [hsh]

/-- `o.wTime` belongs to the left nullspace of `Γ_0` (Lemma 3.1). -/
theorem inLeftNullspaceGammaZero_wTime : o.InLeftNullspaceGammaZero o.wTime :=
  (o.inLeftNullspaceGammaZero_iff_shift o.hwTime_smooth.continuous o.hwTime_per).mpr
    o.toEuclideanCLM_fundMat_one_transpose_wTime

/-- Each `o.wPhase i` belongs to the left nullspace of `Γ_0` (Lemma 3.1). -/
theorem inLeftNullspaceGammaZero_wPhase (i : Fin m) : o.InLeftNullspaceGammaZero (o.wPhase i) :=
  (o.inLeftNullspaceGammaZero_iff_shift (o.hwPhase_smooth i).continuous (o.hwPhase_per i)).mpr
    (o.toEuclideanCLM_fundMat_one_transpose_wPhase i)

/-- Every element `w` of `o.InLeftNullspaceGammaZero` satisfies `(Q(φ, 0))ᵀ w(φ) = 0`. -/
theorem toEuclideanCLM_projZero_transpose_eq_zero_of_leftNullspace
    {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)} (hw : o.InLeftNullspaceGammaZero w)
    (φ : Fin m → ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ)ᵀ (w φ) = 0 := by
  obtain ⟨hw_cont, hw_per, hnull⟩ := hw
  let z := fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero ψ)ᵀ (w ψ)
  have hz_cont : Continuous z :=
    ((toEuclideanCLE'' n).continuous.comp
      ((transposeCLE'' n).continuous.comp o.contDiff_projZero.continuous)).clm_apply hw_cont
  have hz_per : IsZPeriodic z := fun k ψ ↦ by
    dsimp [z]; rw [o.isZPeriodic_projZero k ψ, hw_per k ψ]
  refine eq_zero_of_forall_torusIntegral_inner_eq_zero hz_cont hz_per (fun δ hδ_c hδ_p ↦ ?_) φ
  let v := fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero ψ) (δ ψ)
  obtain ⟨u, hu_mem, huv⟩ := o.gammaZeroOp_bijOn_transversalSections.surjOn
    ((o.mem_transversalSections_iff v).mpr ⟨δ, hδ_c, hδ_p, rfl⟩)
  obtain ⟨hu_cont, hu_per⟩ := o.continuous_and_per_of_mem_transversalSections hu_mem
  have heq : (fun ψ ↦ ⟪z ψ, δ ψ⟫) = fun ψ ↦ ⟪w ψ, o.gammaZeroOp u ψ⟫ := funext fun ψ ↦ by
    dsimp [z]; rw [inner_toEuclideanCLM_transpose]; change ⟪w ψ, v ψ⟫ = _; rw [← huv]
  rw [heq]; exact hnull u hu_cont hu_per

/-- Explicit coordinate expansion of any `w ∈ o.InLeftNullspaceGammaZero` in the basis
`(w_t(φ), w_{φ_1}(φ), …, w_{φ_m}(φ))`. -/
theorem eq_sum_covecZero_of_leftNullspace {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hw : o.InLeftNullspaceGammaZero w) (φ : Fin m → ℝ) :
    w φ = ⟪w φ, o.derivTime φ 0⟫ • o.wTime φ +
      ∑ i : Fin m, ⟪w φ, o.derivPhase i φ 0⟫ • o.wPhase i φ := by
  have h0 := o.toEuclideanCLM_projZero_transpose_eq_zero_of_leftNullspace hw φ
  rw [o.projZero_eq_sub_sum, Matrix.transpose_sub, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_sum, map_sub, map_sub, map_one, map_sum] at h0
  simp only [sub_apply, one_apply_eq_self, sum_apply, transpose_vecMulVec,
    toEuclideanCLM_vecMulVec] at h0
  have h1 := sub_eq_iff_eq_add.mp (sub_eq_zero.mp h0)
  nth_rw 1 [h1]
  rw [add_comm, real_inner_comm]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm]

/-- Uniqueness of `o.wTime` in the left nullspace of `Γ_0` under `\label{eq:normalize1}`. -/
theorem eq_wTime_of_leftNullspace {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hw : o.InLeftNullspaceGammaZero w) (ht : ∀ φ, ⟪w φ, o.derivTime φ 0⟫ = 1)
    (hp : ∀ (i : Fin m) (φ : Fin m → ℝ), ⟪w φ, o.derivPhase i φ 0⟫ = 0) :
    w = o.wTime := by
  ext φ r; have hexp := o.eq_sum_covecZero_of_leftNullspace hw φ
  rw [ht φ, one_smul] at hexp
  have hzero : (∑ i : Fin m, ⟪w φ, o.derivPhase i φ 0⟫ • o.wPhase i φ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hp i φ, zero_smul]
  rw [hzero, add_zero] at hexp
  rw [hexp]

/-- Uniqueness of `o.wPhase i` in the left nullspace of `Γ_0` under `\label{eq:normalize1}`–`2`. -/
theorem eq_wPhase_of_leftNullspace (i : Fin m) {w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hw : o.InLeftNullspaceGammaZero w) (ht : ∀ φ, ⟪w φ, o.derivTime φ 0⟫ = 0)
    (hp : ∀ (j : Fin m) (φ : Fin m → ℝ), ⟪w φ, o.derivPhase j φ 0⟫ = if i = j then 1 else 0) :
    w = o.wPhase i := by
  ext φ r; have hexp := o.eq_sum_covecZero_of_leftNullspace hw φ
  rw [ht φ, zero_smul, zero_add] at hexp
  have hsum : (∑ j : Fin m, ⟪w φ, o.derivPhase j φ 0⟫ • o.wPhase j φ) = o.wPhase i φ := by
    rw [Finset.sum_eq_single i]
    · simp only [hp i φ, ↓reduceIte, one_smul]
    · intro j _ hji; rw [hp j φ, ite_eq_right_iff.mpr fun (h : i = j) ↦ absurd h.symm hji,
        zero_smul]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hsum] at hexp
  rw [hexp]

/-- Bundled existence and uniqueness for `o.wTime` (Lemma 3.1, `\label{lem:nullspacequa}`). -/
theorem existsUnique_wTime_leftNullspace :
    ∃! w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n),
      o.InLeftNullspaceGammaZero w ∧ (∀ φ, ⟪w φ, o.derivTime φ 0⟫ = 1) ∧
        ∀ (i : Fin m) (φ : Fin m → ℝ), ⟪w φ, o.derivPhase i φ 0⟫ = 0 :=
  ⟨o.wTime, ⟨o.inLeftNullspaceGammaZero_wTime, o.inner_wTime_derivTime, o.inner_wTime_derivPhase⟩,
    fun _ ⟨hw, ht, hp⟩ ↦ o.eq_wTime_of_leftNullspace hw ht hp⟩

/-- Bundled existence and uniqueness for `o.wPhase i` (Lemma 3.1, `\label{lem:nullspacequa}`). -/
theorem existsUnique_wPhase_leftNullspace (i : Fin m) :
    ∃! w : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n),
      o.InLeftNullspaceGammaZero w ∧ (∀ φ, ⟪w φ, o.derivTime φ 0⟫ = 0) ∧
        ∀ (j : Fin m) (φ : Fin m → ℝ), ⟪w φ, o.derivPhase j φ 0⟫ = if i = j then 1 else 0 :=
  ⟨o.wPhase i, ⟨o.inLeftNullspaceGammaZero_wPhase i, o.inner_wPhase_derivTime i,
    o.inner_wPhase_derivPhase i⟩, fun _ ⟨hw, ht, hp⟩ ↦ o.eq_wPhase_of_leftNullspace i hw ht hp⟩

/-- Corollary 3.2 intertwining: `Γ_t[Q(·, t) δ] = Q(·, t) Γ_t[δ]`. -/
theorem gammaTimeOp_proj (t : ℝ) (δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)) (φ : Fin m → ℝ) :
    o.gammaTimeOp t (fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ t) (δ ψ)) φ =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) (o.gammaTimeOp t δ φ) := by
  have h1 : (fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv ψ t)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ t) (δ ψ))) =
      fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero ψ)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv ψ t) (δ ψ)) := funext fun ψ ↦ by
    rw [← mul_apply_eq_comp, ← map_mul, o.fundMatInv_mul_proj, map_mul, mul_apply_eq_comp]
  rw [o.gammaTimeOp_def, h1, o.gammaZeroOp_projZero, ← mul_apply_eq_comp, ← map_mul,
    o.fundMat_mul_projZero, map_mul, mul_apply_eq_comp, ← o.gammaTimeOp_def]

/-- Pointwise projection formula
`Q(φ, 0) v = v - ⟪w_t(φ), v⟫ ∂_t γ(φ, 0) - ∑ i, ⟪w_{φ_i}(φ), v⟫ ∂_{φ_i} γ(φ, 0)`. -/
theorem toEuclideanCLM_projZero_apply (φ : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) v =
      v - ⟪o.wTime φ, v⟫ • o.derivTime φ 0 -
        ∑ i : Fin m, ⟪o.wPhase i φ, v⟫ • o.derivPhase i φ 0 := by
  rw [o.projZero_eq_sub_sum, map_sub, map_sub, map_one, map_sum]
  simp only [sub_apply, one_apply_eq_self, sum_apply, toEuclideanCLM_vecMulVec]

private theorem eq_sum_tangentVec_of_projZero_eq_zero (φ : Fin m → ℝ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) v = 0) :
    v = ∑ idx : Fin (m + 1), ⟪o.covecZero φ idx, v⟫ • o.tangentVec φ 0 idx := by
  rw [o.toEuclideanCLM_projZero_apply] at hv
  have h1 := sub_eq_iff_eq_add.mp (sub_eq_zero.mp hv)
  have hsum : (∑ i : Fin m, ⟪o.wPhase i φ, v⟫ • o.derivPhase i φ 0) =
      ∑ i : Fin m, ⟪o.covecZero φ i.succ, v⟫ • o.tangentVec φ 0 i.succ :=
    Finset.sum_congr rfl fun i _ ↦ by rw [o.covecZero_succ, o.tangentVec_succ]
  rw [Fin.sum_univ_succ, o.covecZero_zero, o.tangentVec_zero, ← hsum, add_comm, ← h1]

/-- `Q(φ, 0) v = 0` iff `v ∈ span {∂_t γ(φ, 0), ∂_{φ_1} γ(φ, 0), …, ∂_{φ_m} γ(φ, 0)}`. -/
theorem toEuclideanCLM_projZero_eq_zero_iff (φ : Fin m → ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero φ) v = 0 ↔
      v ∈ Submodule.span ℝ (Set.range (o.tangentVec φ 0)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun hv ↦ ⟨fun idx ↦ ⟪o.covecZero φ idx, v⟫,
    (o.eq_sum_tangentVec_of_projZero_eq_zero φ hv).symm⟩, ?_⟩
  rintro ⟨c, rfl⟩; rw [map_sum]
  exact Finset.sum_eq_zero fun idx _ ↦ by
    rw [map_smul, o.toEuclideanCLM_projZero_tangentVec, smul_zero]

/-- Corollary 3.2 (forward inclusion, lines 745–758): every continuous `ℤ^m`-periodic right
nullvector `δ` of `Γ_0` is tangential to `γ` at `(φ, 0)` for every `φ`. -/
theorem mem_span_tangentVec_of_gammaZeroOp_eq_zero
    {δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hδ_cont : Continuous δ) (hδ_per : IsZPeriodic δ)
    (h0 : ∀ φ, o.gammaZeroOp δ φ = 0) (φ : Fin m → ℝ) :
    δ φ ∈ Submodule.span ℝ (Set.range (o.tangentVec φ 0)) := by
  rw [← o.toEuclideanCLM_projZero_eq_zero_iff]
  let v := fun ψ ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.projZero ψ) (δ ψ)
  have hv_mem := (o.mem_transversalSections_iff v).mpr ⟨δ, hδ_cont, hδ_per, rfl⟩
  have hgv : o.gammaZeroOp v = o.gammaZeroOp 0 := by
    ext ψ; rw [o.gammaZeroOp_projZero, h0 ψ, map_zero, o.gammaZeroOp_def]; simp
  exact congrFun
    (o.gammaZeroOp_bijOn_transversalSections.injOn hv_mem o.zero_mem_transversalSections hgv) φ

/-- Exact characterization of the continuous `ℤ^m`-periodic right nullspace of `Γ_0`. -/
theorem gammaZeroOp_eq_zero_iff_span_and_shift
    {δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hδ_cont : Continuous δ) (hδ_per : IsZPeriodic δ) :
    (∀ φ, o.gammaZeroOp δ φ = 0) ↔
      (∀ φ, δ φ ∈ Submodule.span ℝ (Set.range (o.tangentVec φ 0))) ∧
        ∀ (idx : Fin (m + 1)) (φ : Fin m → ℝ),
          ⟪o.covecZero (φ - o.ρ) idx, δ (φ - o.ρ)⟫ = ⟪o.covecZero φ idx, δ φ⟫ := by
  constructor
  · intro h0
    refine ⟨o.mem_span_tangentVec_of_gammaZeroOp_eq_zero hδ_cont hδ_per h0, fun idx φ ↦ ?_⟩
    have hinv : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat (φ - o.ρ) 1)ᵀ (o.covecZero φ idx) =
        o.covecZero (φ - o.ρ) idx := by
      refine Fin.cases ?_ ?_ idx
      · simpa [sub_add_cancel] using o.toEuclideanCLM_fundMat_one_transpose_wTime (φ - o.ρ)
      · intro i; simpa [sub_add_cancel] using
          o.toEuclideanCLM_fundMat_one_transpose_wPhase i (φ - o.ρ)
    have hpair := congrArg (fun u ↦ ⟪o.covecZero φ idx, u⟫) (h0 φ)
    rwa [o.gammaZeroOp_def, inner_sub_right, ← inner_toEuclideanCLM_transpose, hinv,
      inner_zero_right, sub_eq_zero] at hpair
  · rintro ⟨hspan, hshift⟩ φ
    have hexp := fun ψ ↦ o.eq_sum_tangentVec_of_projZero_eq_zero ψ
      ((o.toEuclideanCLM_projZero_eq_zero_iff ψ (δ ψ)).mpr (hspan ψ))
    have hprop : ∀ idx : Fin (m + 1),
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat (φ - o.ρ) 1) (o.tangentVec (φ - o.ρ) 0 idx) =
          o.tangentVec φ 0 idx := fun idx ↦ by
      refine Fin.cases ?_ ?_ idx
      · rw [o.tangentVec_zero, o.toEuclideanCLM_fundMat_derivTime, show (1 : ℝ) = 0 + 1 by ring,
          o.derivTime_add_one, sub_add_cancel, o.tangentVec_zero]
      · intro i; rw [o.tangentVec_succ, o.toEuclideanCLM_fundMat_derivPhase,
          show (1 : ℝ) = 0 + 1 by ring, o.derivPhase_add_one, sub_add_cancel, o.tangentVec_succ]
    rw [o.gammaZeroOp_def, sub_eq_zero, hexp (φ - o.ρ), hexp φ, map_sum]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    rw [map_smul, hprop idx, hshift idx φ]

/-- Corollary 3.2 under non-resonance `UnitAddTorus.IsNonResonantModZ o.ρ`: a continuous
`ℤ^m`-periodic section `δ` lies in the right nullspace of `Γ_0` iff `δ` belongs to the
`(m + 1)`-dimensional global span of `(∂_t γ(·, 0), ∂_{φ_1} γ(·, 0), …, ∂_{φ_m} γ(·, 0))`. -/
theorem gammaZeroOp_eq_zero_iff_of_isNonResonantModZ
    (hρ : UnitAddTorus.IsNonResonantModZ o.ρ)
    {δ : (Fin m → ℝ) → EuclideanSpace ℝ (Fin n)}
    (hδ_cont : Continuous δ) (hδ_per : IsZPeriodic δ) :
    (∀ φ, o.gammaZeroOp δ φ = 0) ↔
      δ ∈ Submodule.span ℝ (Set.range (fun idx φ ↦ o.tangentVec φ 0 idx)) := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · intro h0
    obtain ⟨hspan, hshift⟩ := (o.gammaZeroOp_eq_zero_iff_span_and_shift hδ_cont hδ_per).mp h0
    have hc_const : ∀ (idx : Fin (m + 1)) (φ : Fin m → ℝ),
        ⟪o.covecZero φ idx, δ φ⟫ = ⟪o.covecZero 0 idx, δ 0⟫ := fun idx φ ↦ by
      have hc_c : Continuous (fun ψ ↦ ⟪o.covecZero ψ idx, δ ψ⟫) := by
        refine Fin.cases ?_ ?_ idx
        · simp_rw [o.covecZero_zero]
          exact continuous_inner.comp (o.hwTime_smooth.continuous.prodMk hδ_cont)
        · intro i; simp_rw [o.covecZero_succ]
          exact continuous_inner.comp ((o.hwPhase_smooth i).continuous.prodMk hδ_cont)
      have hc_p : IsZPeriodic (fun ψ ↦ ⟪o.covecZero ψ idx, δ ψ⟫) := by
        refine Fin.cases ?_ ?_ idx
        · intro k ψ; dsimp; rw [o.covecZero_zero, o.covecZero_zero, o.hwTime_per k ψ, hδ_per k ψ]
        · intro i k ψ; dsimp
          rw [o.covecZero_succ, o.covecZero_succ, o.hwPhase_per i k ψ, hδ_per k ψ]
      have horb : ∀ k : ℕ, ⟪o.covecZero ((k : ℝ) • o.ρ) idx, δ ((k : ℝ) • o.ρ)⟫ =
          ⟪o.covecZero 0 idx, δ 0⟫ := fun k ↦ by
        induction k with
        | zero => simp
        | succ k ih =>
          have hs := (hshift idx (((k + 1 : ℕ) : ℝ) • o.ρ)).symm
          rw [show (((k + 1 : ℕ) : ℝ) • o.ρ) - o.ρ = (k : ℝ) • o.ρ by ext j; simp [add_smul]] at hs
          exact hs.trans ih
      exact eq_apply_zero_of_nat_smul_eq_of_isNonResonantModZ hc_c hc_p hρ horb φ
    refine ⟨fun idx ↦ ⟪o.covecZero 0 idx, δ 0⟫, ?_⟩
    ext φ r
    have hexp := o.eq_sum_tangentVec_of_projZero_eq_zero φ
      ((o.toEuclideanCLM_projZero_eq_zero_iff φ (δ φ)).mpr (hspan φ))
    simp_rw [hc_const _ φ] at hexp; rw [hexp]; simp [Finset.sum_apply]
  · rintro ⟨c, rfl⟩ φ
    rw [o.gammaZeroOp_def]
    simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, ← Finset.sum_sub_distrib,
      ← smul_sub]
    refine Finset.sum_eq_zero fun idx _ ↦ ?_
    have hker : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat (φ - o.ρ) 1)
        (o.tangentVec (φ - o.ρ) 0 idx) - o.tangentVec φ 0 idx = 0 :=
      Fin.cases (by simpa [o.gammaZeroOp_def] using o.gammaZeroOp_derivTime φ)
        (fun i ↦ by simpa [o.gammaZeroOp_def] using o.gammaZeroOp_derivPhase i φ) idx
    rw [hker, smul_zero]

/-! ### Part 2: Lemma 3.3 and Corollary 3.4 — Quasiperiodic Adjoint BVP and `Q(φ, t)` -/

/-- Time derivative `∂_t λ_t(φ, t) = -T Df(γ(φ, t))ᵀ λ_t(φ, t)`. -/
theorem hasDerivAt_adjointTime (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.adjointTime φ)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (o.adjointTime φ t))) t := by
  rw [funext (o.adjointTime_def φ)]
  refine (hasDerivAt_toEuclideanCLM_apply (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv φ t))
    (hasDerivAt_const t (o.wTime φ))).congr_deriv ?_
  dsimp only
  rw [map_zero, add_zero, Matrix.transpose_neg, Matrix.transpose_mul, map_neg, map_mul,
    neg_apply, mul_apply_eq_comp, ← o.adjointTime_def]

/-- Time derivative `∂_t λ_{φ_i}(φ, t) = -T Df(γ(φ, t))ᵀ λ_{φ_i}(φ, t)`. -/
theorem hasDerivAt_adjointPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.adjointPhase i φ)
      (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (o.adjointPhase i φ t))) t := by
  rw [funext (o.adjointPhase_def i φ)]
  refine (hasDerivAt_toEuclideanCLM_apply (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv φ t))
    (hasDerivAt_const t (o.wPhase i φ))).congr_deriv ?_
  dsimp only
  rw [map_zero, add_zero, Matrix.transpose_neg, Matrix.transpose_mul, map_neg, map_mul,
    neg_apply, mul_apply_eq_comp, ← o.adjointPhase_def]

/-- Matrix adjoint ODE `∂_t Λ(φ, t) = -(T Df(γ(φ, t)))ᵀ * Λ(φ, t)`. -/
theorem hasDerivAt_lambdaMat (φ : Fin m → ℝ) (t : ℝ) :
    HasDerivAt (o.lambdaMat φ) (-(o.varCoeff φ t)ᵀ * o.lambdaMat φ t) t := by
  rw [funext (o.lambdaMat_def φ)]
  refine (hasDerivAt_matrix_mul (hasDerivAt_transpose_mat (o.hasDerivAt_fundMatInv φ t))
    (hasDerivAt_const t (o.omegaMat φ))).congr_deriv ?_
  dsimp only
  rw [Matrix.mul_zero, add_zero, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.neg_mul,
    Matrix.mul_assoc, ← o.lambdaMat_def, ← Matrix.neg_mul]

/-- `ℤ^m`-periodicity of `o.adjointTime · t`. -/
theorem isZPeriodic_adjointTime (t : ℝ) : IsZPeriodic (fun φ ↦ o.adjointTime φ t) := fun k φ ↦ by
  simp only [o.adjointTime_def, o.isZPeriodic_fundMatInv t k φ, o.hwTime_per k φ]

/-- `ℤ^m`-periodicity of `o.adjointPhase i · t`. -/
theorem isZPeriodic_adjointPhase (i : Fin m) (t : ℝ) :
    IsZPeriodic (fun φ ↦ o.adjointPhase i φ t) := fun k φ ↦ by
  simp only [o.adjointPhase_def, o.isZPeriodic_fundMatInv t k φ, o.hwPhase_per i k φ]

/-- `ℤ^m`-periodicity of `o.lambdaMat · t`. -/
theorem isZPeriodic_lambdaMat (t : ℝ) : IsZPeriodic (fun φ ↦ o.lambdaMat φ t) := fun k φ ↦ by
  simp only [o.lambdaMat_def, o.isZPeriodic_fundMatInv t k φ, o.isZPeriodic_omegaMat k φ]

/-- Quasiperiodicity `λ_t(φ, t + 1) = λ_t(φ + ρ, t)`. -/
theorem adjointTime_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.adjointTime φ (t + 1) = o.adjointTime (φ + o.ρ) t := by
  rw [o.adjointTime_def, o.fundMatInv_add_one, Matrix.transpose_mul, map_mul, mul_apply_eq_comp,
    o.toEuclideanCLM_fundMatInv_one_transpose_wTime, ← o.adjointTime_def]

/-- Quasiperiodicity `λ_{φ_i}(φ, t + 1) = λ_{φ_i}(φ + ρ, t)`. -/
theorem adjointPhase_add_one (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    o.adjointPhase i φ (t + 1) = o.adjointPhase i (φ + o.ρ) t := by
  rw [o.adjointPhase_def, o.fundMatInv_add_one, Matrix.transpose_mul, map_mul, mul_apply_eq_comp,
    o.toEuclideanCLM_fundMatInv_one_transpose_wPhase, ← o.adjointPhase_def]

/-- Quasiperiodicity `Λ(φ, t + 1) = Λ(φ + ρ, t)`. -/
theorem lambdaMat_add_one (φ : Fin m → ℝ) (t : ℝ) :
    o.lambdaMat φ (t + 1) = o.lambdaMat (φ + o.ρ) t := by
  have hsh : (o.fundMatInv φ 1)ᵀ * o.omegaMat φ = o.omegaMat (φ + o.ρ) := by
    have h := congrArg Matrix.transpose (o.omegaMat_transpose_mul_fundMatInv_one φ)
    simpa [Matrix.transpose_mul] using h
  rw [o.lambdaMat_def, o.fundMatInv_add_one, Matrix.transpose_mul, Matrix.mul_assoc, hsh,
    ← o.lambdaMat_def]

/-- Multi-period quasiperiodicity `Λ(φ, k + t) = Λ(φ + k • ρ, t)` (`k : ℕ`). -/
theorem lambdaMat_natCast_add (φ : Fin m → ℝ) (k : ℕ) (t : ℝ) :
    o.lambdaMat φ ((k : ℝ) + t) = o.lambdaMat (φ + (k : ℝ) • o.ρ) t := by
  induction k generalizing φ with
  | zero => simp
  | succ k ih =>
    have h1 : ((k + 1 : ℕ) : ℝ) + t = ((k : ℝ) + t) + 1 := by push_cast; ring
    have h2 : φ + ((k + 1 : ℕ) : ℝ) • o.ρ = (φ + o.ρ) + (k : ℝ) • o.ρ := by
      ext j; simp [add_smul]; ring
    rw [h1, o.lambdaMat_add_one, ih (φ + o.ρ), h2]

/-- Time-`t` biorthogonality `Λ(φ, t)ᵀ * ∇(φ, t) = I_{m+1}` (Corollary 3.4). -/
@[simp] theorem lambdaMat_transpose_mul_nablaMat (φ : Fin m → ℝ) (t : ℝ) :
    (o.lambdaMat φ t)ᵀ * o.nablaMat φ t = 1 := by
  rw [o.lambdaMat_def, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    o.fundMatInv_mul_nablaMat, o.omegaMat_transpose_mul_nablaMat_zero]

/-- Conservation `⟪λ_t(φ, t), ∂_t γ(φ, t)⟫ = 1`. -/
@[simp] theorem inner_adjointTime_derivTime (φ : Fin m → ℝ) (t : ℝ) :
    ⟪o.adjointTime φ t, o.derivTime φ t⟫ = 1 := by
  rw [o.adjointTime_def, inner_toEuclideanCLM_transpose, o.toEuclideanCLM_fundMatInv_derivTime,
    o.inner_wTime_derivTime]

/-- Conservation `⟪λ_t(φ, t), ∂_{φ_i} γ(φ, t)⟫ = 0`. -/
@[simp] theorem inner_adjointTime_derivPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    ⟪o.adjointTime φ t, o.derivPhase i φ t⟫ = 0 := by
  rw [o.adjointTime_def, inner_toEuclideanCLM_transpose, o.toEuclideanCLM_fundMatInv_derivPhase,
    o.inner_wTime_derivPhase]

/-- Conservation `⟪λ_{φ_i}(φ, t), ∂_t γ(φ, t)⟫ = 0`. -/
@[simp] theorem inner_adjointPhase_derivTime (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    ⟪o.adjointPhase i φ t, o.derivTime φ t⟫ = 0 := by
  rw [o.adjointPhase_def, inner_toEuclideanCLM_transpose, o.toEuclideanCLM_fundMatInv_derivTime,
    o.inner_wPhase_derivTime]

/-- Conservation `⟪λ_{φ_i}(φ, t), ∂_{φ_j} γ(φ, t)⟫ = δ_{ij}`. -/
@[simp] theorem inner_adjointPhase_derivPhase (i j : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    ⟪o.adjointPhase i φ t, o.derivPhase j φ t⟫ = if i = j then 1 else 0 := by
  rw [o.adjointPhase_def, inner_toEuclideanCLM_transpose, o.toEuclideanCLM_fundMatInv_derivPhase,
    o.inner_wPhase_derivPhase]

/-- Solution predicate for the homogeneous quasiperiodic adjoint boundary-value problem
`\label{eq:covardifftorus}` (lines 767–769 of `arXiv:2404.13429v1`). -/
def IsAdjointBVPSolution (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous (Function.uncurry μ) ∧ (∀ t, IsZPeriodic (fun φ ↦ μ φ t)) ∧
    (∀ φ t, HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) ∧
    ∀ φ, μ (φ + o.ρ) 0 = μ φ 1

/-- Explicit definition of `NormallyHyperbolicTorus.IsAdjointBVPSolution`. -/
theorem isAdjointBVPSolution_def (μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)) :
    o.IsAdjointBVPSolution μ ↔
      Continuous (Function.uncurry μ) ∧ (∀ t, IsZPeriodic (fun φ ↦ μ φ t)) ∧
        (∀ φ t,
          HasDerivAt (μ φ) (-(Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff φ t)ᵀ (μ φ t))) t) ∧
        ∀ φ, μ (φ + o.ρ) 0 = μ φ 1 := by rfl

/-- `o.adjointTime` solves `\label{eq:covardifftorus}`. -/
theorem isAdjointBVPSolution_adjointTime : o.IsAdjointBVPSolution o.adjointTime :=
  ⟨o.contDiff_adjointTime_uncurry.continuous, o.isZPeriodic_adjointTime, o.hasDerivAt_adjointTime,
    fun φ ↦ by simpa using (o.adjointTime_add_one φ 0).symm⟩

/-- `o.adjointPhase i` solves `\label{eq:covardifftorus}`. -/
theorem isAdjointBVPSolution_adjointPhase (i : Fin m) :
    o.IsAdjointBVPSolution (o.adjointPhase i) :=
  ⟨(o.contDiff_adjointPhase_uncurry i).continuous, o.isZPeriodic_adjointPhase i,
    o.hasDerivAt_adjointPhase i, fun φ ↦ by simpa using (o.adjointPhase_add_one i φ 0).symm⟩

private theorem eq_adjoint_of_bvp (hρ : UnitAddTorus.IsNonResonantModZ o.ρ)
    {μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n)} (hμ : o.IsAdjointBVPSolution μ) :
    (∀ φ t, μ φ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)ᵀ (μ φ 0)) ∧
      o.InLeftNullspaceGammaZero (fun φ ↦ μ φ 0) ∧
      ∀ (idx : Fin (m + 1)) (φ : Fin m → ℝ) (t : ℝ),
        ⟪μ φ t, o.tangentVec φ t idx⟫ = ⟪μ 0 0, o.tangentVec 0 0 idx⟫ := by
  obtain ⟨hμ_cont, hμ_per, hμ_ode, hμ_bc⟩ := hμ
  let V := fun φ ↦ μ φ 0
  have hV_cont : Continuous V := hμ_cont.comp (continuous_id.prodMk continuous_const)
  have hconst_V : ∀ φ t, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ t)ᵀ (μ φ t) = V φ :=
    fun φ t ↦ by
      have hd : ∀ s, HasDerivAt
          (fun u ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMat φ u)ᵀ (μ φ u)) 0 s := fun s ↦
        (hasDerivAt_toEuclideanCLM_apply (hasDerivAt_transpose_mat (o.hasDerivAt_fundMat φ s))
          (hμ_ode φ s)).congr_deriv
          (by rw [Matrix.transpose_mul, map_mul, mul_apply_eq_comp, map_neg, add_neg_cancel])
      simpa [V] using is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
        (fun s ↦ (hd s).deriv) t 0
  have hrep : ∀ φ t, μ φ t = Matrix.toEuclideanCLM (𝕜 := ℝ) (o.fundMatInv φ t)ᵀ (V φ) :=
    fun φ t ↦ by
      rw [← hconst_V φ t, ← mul_apply_eq_comp, ← map_mul, ← Matrix.transpose_mul, o.fundMat_mul_inv,
        Matrix.transpose_one, map_one, one_apply_eq_self]
  have hV_null : o.InLeftNullspaceGammaZero V :=
    (o.inLeftNullspaceGammaZero_iff_shift hV_cont (hμ_per 0)).mpr fun φ ↦ by
      dsimp [V]; rw [hμ_bc φ]; exact hconst_V φ 1
  have hv_t : ∀ (idx : Fin (m + 1)) φ t,
      ⟪μ φ t, o.tangentVec φ t idx⟫ = ⟪V φ, o.tangentVec φ 0 idx⟫ := fun idx φ t ↦ by
    rw [hrep φ t, inner_toEuclideanCLM_transpose]
    refine Fin.cases ?_ ?_ idx
    · rw [o.tangentVec_zero, o.tangentVec_zero, o.toEuclideanCLM_fundMatInv_derivTime]
    · intro j; rw [o.tangentVec_succ, o.tangentVec_succ, o.toEuclideanCLM_fundMatInv_derivPhase]
  refine ⟨hrep, hV_null, fun idx φ t ↦ (hv_t idx φ t).trans ?_⟩
  have hv_cont : Continuous (fun ψ ↦ ⟪V ψ, o.tangentVec ψ 0 idx⟫) := by
    refine Fin.cases ?_ ?_ idx
    · simp_rw [o.tangentVec_zero]; exact continuous_inner.comp (hV_cont.prodMk
        (o.contDiff_derivTime_uncurry.continuous.comp (continuous_id.prodMk continuous_const)))
    · intro j; simp_rw [o.tangentVec_succ]; exact continuous_inner.comp (hV_cont.prodMk
        ((o.contDiff_derivPhase_uncurry j).continuous.comp (continuous_id.prodMk continuous_const)))
  let v := fun ψ ↦ ⟪V ψ, o.tangentVec ψ 0 idx⟫
  have hv_per : IsZPeriodic v := fun k ψ ↦ by
    have hVk : V (ψ + fun i ↦ (k i : ℝ)) = V ψ := hμ_per 0 k ψ
    dsimp [v]; rw [hVk]
    refine Fin.cases ?_ ?_ idx
    · have hdt : o.derivTime (ψ + fun i ↦ (k i : ℝ)) 0 = o.derivTime ψ 0 :=
        o.isZPeriodic_derivTime 0 k ψ
      rw [o.tangentVec_zero, o.tangentVec_zero, hdt]
    · intro j
      have hdp : o.derivPhase j (ψ + fun i ↦ (k i : ℝ)) 0 = o.derivPhase j ψ 0 :=
        o.isZPeriodic_derivPhase j 0 k ψ
      rw [o.tangentVec_succ, o.tangentVec_succ, hdp]
  have hstep : ∀ ψ, v (ψ + o.ρ) = v ψ := fun ψ ↦ by
    dsimp [v, V]; rw [hμ_bc ψ]
    have ht1 : o.tangentVec (ψ + o.ρ) 0 idx = o.tangentVec ψ 1 idx := by
      refine Fin.cases ?_ ?_ idx
      · simpa using (o.derivTime_add_one ψ 0).symm
      · intro j; simpa using (o.derivPhase_add_one j ψ 0).symm
    rw [ht1, hv_t idx ψ 1]
  have horb : ∀ k : ℕ, v ((k : ℝ) • o.ρ) = v 0 := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show ((k + 1 : ℕ) : ℝ) • o.ρ = (k : ℝ) • o.ρ + o.ρ by ext i; simp; ring, hstep, ih]
  exact eq_apply_zero_of_nat_smul_eq_of_isNonResonantModZ hv_cont hv_per hρ horb φ

/-- **Lemma 3.3 (`\label{lem:adjbvpquasi}`, time-adjoint case)**: under
`UnitAddTorus.IsNonResonantModZ o.ρ`, `o.adjointTime` is the unique solution of the quasiperiodic
adjoint BVP `\label{eq:covardifftorus}` with normalizations `(772)` and `(776)`. -/
theorem existsUnique_adjointTime_bvp (hρ : UnitAddTorus.IsNonResonantModZ o.ρ) :
    ∃! μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n),
      o.IsAdjointBVPSolution μ ∧
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.derivTime φ t⟫) = 1 ∧
        ∀ j : Fin m, torusIntegral (fun φ ↦ ⟪μ φ 1, o.derivPhase j φ 1⟫) = 0 := by
  refine ⟨o.adjointTime, ⟨o.isAdjointBVPSolution_adjointTime, by simp, fun _ ↦ by simp⟩, ?_⟩
  rintro μ ⟨hμ, hint_t, hint_p⟩
  obtain ⟨hrep, hV_null, hv_eq⟩ := o.eq_adjoint_of_bvp hρ hμ
  have hvt : ∀ φ t, ⟪μ φ t, o.derivTime φ t⟫ = ⟪μ 0 0, o.derivTime 0 0⟫ := by simpa using hv_eq 0
  have hvp : ∀ (j : Fin m) φ t, ⟪μ φ t, o.derivPhase j φ t⟫ = ⟪μ 0 0, o.derivPhase j 0 0⟫ :=
    fun j ↦ by simpa using hv_eq j.succ
  have hc_t : ⟪μ 0 0, o.derivTime 0 0⟫ = 1 := by simpa [hvt] using hint_t
  have hc_p : ∀ j : Fin m, ⟪μ 0 0, o.derivPhase j 0 0⟫ = 0 := fun j ↦ by
    simpa [hvp j] using hint_p j
  have hV_eq := o.eq_wTime_of_leftNullspace hV_null (fun φ ↦ (hvt φ 0).trans hc_t)
    (fun j φ ↦ (hvp j φ 0).trans (hc_p j))
  ext φ t r; rw [hrep φ t, congrFun hV_eq φ, ← o.adjointTime_def]

/-- **Lemma 3.3 (`\label{lem:adjbvpquasi}`, phase-adjoint case)**: under
`UnitAddTorus.IsNonResonantModZ o.ρ`, `o.adjointPhase i` is the unique solution of the
quasiperiodic adjoint BVP `\label{eq:covardifftorus}` with normalizations `(780)` and `(784)`. -/
theorem existsUnique_adjointPhase_bvp (hρ : UnitAddTorus.IsNonResonantModZ o.ρ) (i : Fin m) :
    ∃! μ : (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n),
      o.IsAdjointBVPSolution μ ∧
        torusIntegral (fun φ ↦ ∫ t in (0 : ℝ)..1, ⟪μ φ t, o.derivTime φ t⟫) = 0 ∧
        ∀ j : Fin m,
          torusIntegral (fun φ ↦ ⟪μ φ 1, o.derivPhase j φ 1⟫) = if i = j then 1 else 0 := by
  refine ⟨o.adjointPhase i, ⟨o.isAdjointBVPSolution_adjointPhase i, by simp, fun _ ↦ by simp⟩, ?_⟩
  rintro μ ⟨hμ, hint_t, hint_p⟩
  obtain ⟨hrep, hV_null, hv_eq⟩ := o.eq_adjoint_of_bvp hρ hμ
  have hvt : ∀ φ t, ⟪μ φ t, o.derivTime φ t⟫ = ⟪μ 0 0, o.derivTime 0 0⟫ := by simpa using hv_eq 0
  have hvp : ∀ (j : Fin m) φ t, ⟪μ φ t, o.derivPhase j φ t⟫ = ⟪μ 0 0, o.derivPhase j 0 0⟫ :=
    fun j ↦ by simpa using hv_eq j.succ
  have hc_t : ⟪μ 0 0, o.derivTime 0 0⟫ = 0 := by simpa [hvt] using hint_t
  have hc_p : ∀ j : Fin m, ⟪μ 0 0, o.derivPhase j 0 0⟫ = if i = j then 1 else 0 := fun j ↦ by
    simpa [hvp j] using hint_p j
  have hV_eq := o.eq_wPhase_of_leftNullspace i hV_null (fun φ ↦ (hvt φ 0).trans hc_t)
    (fun j φ ↦ (hvp j φ 0).trans (hc_p j))
  ext φ t r; rw [hrep φ t, congrFun hV_eq φ, ← o.adjointPhase_def]

/-- **Corollary 3.4** matrix identity: `Q(φ, t) = I_n - ∇(φ, t) * Λ(φ, t)ᵀ`. -/
theorem proj_eq_one_sub_nablaMat_mul_lambdaMat_transpose (φ : Fin m → ℝ) (t : ℝ) :
    o.proj φ t = 1 - o.nablaMat φ t * (o.lambdaMat φ t)ᵀ := by
  rw [o.proj_def, o.projZero_def, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc (o.fundMat φ t), o.fundMat_mul_nablaMat_zero, Matrix.sub_mul,
    o.fundMat_mul_inv, Matrix.mul_assoc, o.lambdaMat_def, Matrix.transpose_mul,
    Matrix.transpose_transpose]

/-- **Corollary 3.4 (`(806)`)** outer-product sum representation:
`Q(φ, t) = I_n - ∂_t γ(φ, t) λ_t(φ, t)ᵀ - ∑ i, ∂_{φ_i} γ(φ, t) λ_{φ_i}(φ, t)ᵀ`. -/
theorem proj_eq_sub_sum (φ : Fin m → ℝ) (t : ℝ) :
    o.proj φ t =
      1 - Matrix.vecMulVec (o.derivTime φ t).ofLp (o.adjointTime φ t).ofLp -
        ∑ i : Fin m, Matrix.vecMulVec (o.derivPhase i φ t).ofLp (o.adjointPhase i φ t).ofLp := by
  ext r s
  rw [o.proj_eq_one_sub_nablaMat_mul_lambdaMat_transpose, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_succ]
  simp [Matrix.sum_apply, Matrix.vecMulVec_apply, o.lambdaMat_col_zero, o.lambdaMat_col_succ,
    sub_sub]

/-- Pointwise action of `Q(φ, t)` on `EuclideanSpace ℝ (Fin n)`. -/
theorem toEuclideanCLM_proj_apply (φ : Fin m → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) v =
      v - ⟪o.adjointTime φ t, v⟫ • o.derivTime φ t -
        ∑ i : Fin m, ⟪o.adjointPhase i φ t, v⟫ • o.derivPhase i φ t := by
  rw [o.proj_eq_sub_sum, map_sub, map_sub, map_one, map_sum]
  simp only [sub_apply, one_apply_eq_self, sum_apply, toEuclideanCLM_vecMulVec]

/-- `Q(φ, t)` annihilates `∂_t γ(φ, t)`. -/
theorem toEuclideanCLM_proj_derivTime (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) (o.derivTime φ t) = 0 := by
  rw [o.proj_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    o.toEuclideanCLM_fundMatInv_derivTime, o.toEuclideanCLM_projZero_derivTime, map_zero]

/-- `Q(φ, t)` annihilates `∂_{φ_i} γ(φ, t)`. -/
theorem toEuclideanCLM_proj_derivPhase (i : Fin m) (φ : Fin m → ℝ) (t : ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) (o.derivPhase i φ t) = 0 := by
  rw [o.proj_def, map_mul, map_mul, mul_apply_eq_comp, mul_apply_eq_comp,
    o.toEuclideanCLM_fundMatInv_derivPhase, o.toEuclideanCLM_projZero_derivPhase, map_zero]

/-- Matrix annihilation `Q(φ, t) * ∇(φ, t) = 0`. -/
@[simp] theorem proj_mul_nablaMat (φ : Fin m → ℝ) (t : ℝ) :
    o.proj φ t * o.nablaMat φ t = 0 := by
  rw [o.proj_eq_one_sub_nablaMat_mul_lambdaMat_transpose, Matrix.sub_mul, Matrix.one_mul,
    Matrix.mul_assoc, o.lambdaMat_transpose_mul_nablaMat, Matrix.mul_one, sub_self]

/-- Matrix co-annihilation `Λ(φ, t)ᵀ * Q(φ, t) = 0`. -/
@[simp] theorem lambdaMat_transpose_mul_proj (φ : Fin m → ℝ) (t : ℝ) :
    (o.lambdaMat φ t)ᵀ * o.proj φ t = 0 := by
  rw [o.proj_eq_one_sub_nablaMat_mul_lambdaMat_transpose, Matrix.mul_sub, Matrix.mul_one,
    ← Matrix.mul_assoc, o.lambdaMat_transpose_mul_nablaMat, Matrix.one_mul, sub_self]

/-- Fixed-point characterization: `Q(φ, t) v = v` iff `v` is orthogonal to `λ_t(φ, t)` and every
`λ_{φ_i}(φ, t)`. -/
theorem toEuclideanCLM_proj_eq_self_iff (φ : Fin m → ℝ) (t : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) v = v ↔
      ⟪o.adjointTime φ t, v⟫ = 0 ∧ ∀ i : Fin m, ⟪o.adjointPhase i φ t, v⟫ = 0 := by
  constructor
  · intro hv
    have h0 := congrArg (fun u ↦ (o.lambdaMat φ t)ᵀ *ᵥ u.ofLp) hv
    simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec_mulVec,
      o.lambdaMat_transpose_mul_proj, Matrix.zero_mulVec] at h0
    refine ⟨?_, fun i ↦ ?_⟩
    · rw [PiLp.inner_apply]; simpa [Matrix.mulVec, dotProduct, o.lambdaMat_col_zero, mul_comm] using
        congrFun h0.symm 0
    · rw [PiLp.inner_apply]; simpa [Matrix.mulVec, dotProduct, o.lambdaMat_col_succ, mul_comm] using
        congrFun h0.symm i.succ
  · rintro ⟨ht, hp⟩; rw [o.toEuclideanCLM_proj_apply, ht, zero_smul, sub_zero]; simp [hp]

/-- **Corollary 3.4 (kernel)**:
`ker Q(φ, t) = span {∂_t γ(φ, t), ∂_{φ_1} γ(φ, t), …, ∂_{φ_m} γ(φ, t)}`. -/
theorem ker_proj_eq_span (φ : Fin m → ℝ) (t : ℝ) :
    LinearMap.ker (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t)).toLinearMap =
      Submodule.span ℝ (Set.range (o.tangentVec φ t)) := by
  ext v; rw [LinearMap.mem_ker, Submodule.mem_span_range_iff_exists_fun]
  change Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) v = 0 ↔ _
  constructor
  · intro hv; rw [o.toEuclideanCLM_proj_apply] at hv
    refine ⟨Fin.cases ⟪o.adjointTime φ t, v⟫ fun i ↦ ⟪o.adjointPhase i φ t, v⟫, ?_⟩
    rw [Fin.sum_univ_succ, o.tangentVec_zero]; simp only [Fin.cases_zero, Fin.cases_succ,
      o.tangentVec_succ]
    rw [add_comm, ← sub_eq_iff_eq_add.mp (sub_eq_zero.mp hv)]
  · rintro ⟨c, rfl⟩; rw [map_sum]; refine Finset.sum_eq_zero fun idx _ ↦ ?_
    rw [map_smul]; refine Fin.cases ?_ ?_ idx
    · rw [o.tangentVec_zero, o.toEuclideanCLM_proj_derivTime, smul_zero]
    · intro i; rw [o.tangentVec_succ, o.toEuclideanCLM_proj_derivPhase, smul_zero]

/-- **Corollary 3.4 (range)**: `range Q(φ, t)` is the orthogonal complement of
`span ({λ_t(φ, t)} ∪ {λ_{φ_i}(φ, t) | i})`. -/
theorem range_proj_eq_ortho (φ : Fin m → ℝ) (t : ℝ) :
    LinearMap.range (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t)).toLinearMap =
      (Submodule.span ℝ
        ({o.adjointTime φ t} ∪ Set.range (fun i : Fin m ↦ o.adjointPhase i φ t)))ᗮ := by
  ext v; rw [LinearMap.mem_range, Submodule.mem_orthogonal]
  constructor
  · rintro ⟨u, rfl⟩ w hw
    have hfix : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t)
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) u) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) u := by
      rw [← mul_apply_eq_comp, ← map_mul, o.proj_mul_self]
    obtain ⟨ht, hp⟩ := (o.toEuclideanCLM_proj_eq_self_iff φ t _).mp hfix
    refine Submodule.span_induction (p := fun w _ ↦
        ⟪w, Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj φ t) u⟫ = 0) ?_
      (inner_zero_left _) (fun _ _ _ _ hx hy ↦ by rw [inner_add_left, hx, hy, add_zero])
      (fun c _ _ hx ↦ by rw [inner_smul_left, RCLike.conj_to_real, hx, mul_zero]) hw
    rintro z (rfl | ⟨i, rfl⟩)
    · exact ht
    · exact hp i
  · intro horth
    exact ⟨v, (o.toEuclideanCLM_proj_eq_self_iff φ t v).mpr
      ⟨horth _ (Submodule.subset_span (Or.inl rfl)),
        fun i ↦ horth _ (Submodule.subset_span (Or.inr ⟨i, rfl⟩))⟩⟩

/-! ### Part 3: Lemma 3.5 and Corollary 3.6 — Local Decomposition and Differential Projection -/

/-- Total Fréchet derivative of `Function.uncurry o.γ` at `(ψ, τ)`. -/
theorem fderiv_γ_uncurry_apply (ψ dψ : Fin m → ℝ) (τ dτ : ℝ) :
    fderiv ℝ (Function.uncurry o.γ) (ψ, τ) (dψ, dτ) =
      dτ • o.derivTime ψ τ + ∑ i : Fin m, dψ i • o.derivPhase i ψ τ := by
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  rw [fderiv_uncurry_apply (o.hγ_smooth.differentiable h20 (ψ, τ)), o.derivTime_def]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [o.derivPhase_def]

/-- **Lemma 3.5 (`\label{lem:localqua}`)**: local `C¹` phase-time-transversal decomposition near
`γ(φ₀, t₀)` via the implicit function theorem applied to `\label{eq_F_torus}`. -/
theorem exists_local_decomposition (φ₀ : Fin m → ℝ) (t₀ : ℝ) :
    ∃ (U : Set (EuclideanSpace ℝ (Fin n))) (V : Set ((Fin m → ℝ) × ℝ))
      (ψ : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ)) (τ : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen U ∧ o.γ φ₀ t₀ ∈ U ∧ IsOpen V ∧ (φ₀, t₀) ∈ V ∧
        ContDiffOn ℝ 1 ψ U ∧ ContDiffOn ℝ 1 τ U ∧ ψ (o.γ φ₀ t₀) = φ₀ ∧ τ (o.γ φ₀ t₀) = t₀ ∧
        ∀ x ∈ U, (ψ x, τ x) ∈ V ∧
          ⟪o.adjointTime (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫ = 0 ∧
          (∀ i : Fin m, ⟪o.adjointPhase i (ψ x) (τ x), x - o.γ (ψ x) (τ x)⟫ = 0) ∧
          Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (ψ x) (τ x)) (x - o.γ (ψ x) (τ x)) =
            x - o.γ (ψ x) (τ x) ∧
          ∀ q ∈ V,
            (⟪o.adjointTime q.1 q.2, x - o.γ q.1 q.2⟫ = 0 ∧
              ∀ i : Fin m, ⟪o.adjointPhase i q.1 q.2, x - o.γ q.1 q.2⟫ = 0) ↔
              q = (ψ x, τ x) := by
  let adj : Fin (m + 1) → (Fin m → ℝ) → ℝ → EuclideanSpace ℝ (Fin n) :=
    Fin.cases o.adjointTime o.adjointPhase
  have hadj_cd : ∀ idx, ContDiff ℝ 1 (Function.uncurry (adj idx)) :=
    Fin.cases o.contDiff_adjointTime_uncurry o.contDiff_adjointPhase_uncurry
  let H : EuclideanSpace ℝ (Fin n) × ((Fin m → ℝ) × ℝ) → (Fin (m + 1) → ℝ) := fun z idx ↦
    ⟪adj idx z.2.1 z.2.2, z.1 - o.γ z.2.1 z.2.2⟫
  have h12 : (1 : WithTop ℕ∞) ≤ 2 := by decide
  have hH : ContDiff ℝ 1 H := contDiff_pi.mpr fun idx ↦
    ContDiff.inner ℝ ((hadj_cd idx).comp contDiff_snd)
      (contDiff_fst.sub ((o.hγ_smooth.of_le h12).comp contDiff_snd))
  have hHu : H (o.γ φ₀ t₀, (φ₀, t₀)) = 0 := by ext idx; simp [H]
  let L₂ : ((Fin m → ℝ) × ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    fderiv ℝ H (o.γ φ₀ t₀, (φ₀, t₀)) ∘L inr ℝ (EuclideanSpace ℝ (Fin n)) ((Fin m → ℝ) × ℝ)
  have hL₂ : ∀ d : (Fin m → ℝ) × ℝ, L₂ d = Fin.cases (-d.2) (-d.1) := fun ⟨dψ, dτ⟩ ↦ by
    let c : ℝ → EuclideanSpace ℝ (Fin n) × ((Fin m → ℝ) × ℝ) :=
      fun s ↦ (o.γ φ₀ t₀, (φ₀ + s • dψ, t₀ + s * dτ))
    have hc_p : HasDerivAt (fun s ↦ (φ₀ + s • dψ, t₀ + s * dτ)) (dψ, dτ) 0 :=
      HasDerivAt.prodMk
        (((hasDerivAt_const (0 : ℝ) φ₀).add
          ((hasDerivAt_id (0 : ℝ)).smul_const dψ)).congr_deriv (by simp))
        (((hasDerivAt_const (0 : ℝ) t₀).add
          ((hasDerivAt_id (0 : ℝ)).mul_const dτ)).congr_deriv (by simp))
    have hc : HasDerivAt c (0, (dψ, dτ)) 0 :=
      HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) (o.γ φ₀ t₀)) hc_p
    have hHc : HasDerivAt (fun s ↦ H (c s)) (L₂ (dψ, dτ)) 0 := by
      have hd0 : HasFDerivAt H (fderiv ℝ H (o.γ φ₀ t₀, (φ₀, t₀))) (c 0) := by
        simpa [c] using (hH.differentiable one_ne_zero (o.γ φ₀ t₀, (φ₀, t₀))).hasFDerivAt
      exact (hd0.comp_hasDerivAt 0 hc).congr_deriv rfl
    have hγc : HasDerivAt (fun s ↦ o.γ (φ₀ + s • dψ) (t₀ + s * dτ))
        (dτ • o.derivTime φ₀ t₀ + ∑ j : Fin m, dψ j • o.derivPhase j φ₀ t₀) 0 := by
      have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
      have hdγ : HasFDerivAt (Function.uncurry o.γ) (fderiv ℝ (Function.uncurry o.γ) (φ₀, t₀))
          (φ₀ + (0 : ℝ) • dψ, t₀ + (0 : ℝ) * dτ) := by
        simpa using (o.hγ_smooth.differentiable h20 (φ₀, t₀)).hasFDerivAt
      exact (hdγ.comp_hasDerivAt 0 hc_p).congr_deriv (o.fderiv_γ_uncurry_apply φ₀ dψ t₀ dτ)
    have hsubc : HasDerivAt (fun s ↦ o.γ φ₀ t₀ - o.γ (φ₀ + s • dψ) (t₀ + s * dτ))
        (-(dτ • o.derivTime φ₀ t₀ + ∑ j : Fin m, dψ j • o.derivPhase j φ₀ t₀)) 0 :=
      ((hasDerivAt_const (0 : ℝ) (o.γ φ₀ t₀)).sub hγc).congr_deriv (zero_sub _)
    ext idx
    have hadj : HasDerivAt (fun s ↦ adj idx (φ₀ + s • dψ) (t₀ + s * dτ))
        (fderiv ℝ (Function.uncurry (adj idx)) (φ₀, t₀) (dψ, dτ)) 0 := by
      have hd : HasFDerivAt (Function.uncurry (adj idx))
          (fderiv ℝ (Function.uncurry (adj idx)) (φ₀, t₀))
          (φ₀ + (0 : ℝ) • dψ, t₀ + (0 : ℝ) * dτ) := by
        simpa using ((hadj_cd idx).differentiable one_ne_zero (φ₀, t₀)).hasFDerivAt
      exact hd.comp_hasDerivAt 0 hc_p
    have hin : HasDerivAt
        (fun s ↦ ⟪adj idx (φ₀ + s • dψ) (t₀ + s * dτ),
          o.γ φ₀ t₀ - o.γ (φ₀ + s • dψ) (t₀ + s * dτ)⟫)
        (Fin.cases (-dτ) (-dψ) idx) 0 :=
      (HasDerivAt.inner ℝ hadj hsubc).congr_deriv (by
        refine Fin.cases ?_ ?_ idx <;>
          simp [adj, zero_smul, zero_mul, sub_self, inner_neg_right, inner_add_right,
            inner_smul_right, inner_sum])
    exact ((hasDerivAt_pi.mp hHc) idx).unique hin
  have hi : L₂.IsInvertible := by
    refine ⟨LinearEquiv.toContinuousLinearEquiv
      { toFun := fun d ↦ Fin.cases (-d.2) (-d.1)
        invFun := fun y ↦ (fun i ↦ -y i.succ, -y 0)
        map_add' := fun a b ↦ by
          ext idx; refine Fin.cases ?_ ?_ idx
          · simp; ring
          · intro i; simp; ring
        map_smul' := fun r a ↦ by ext idx; refine Fin.cases ?_ ?_ idx <;> simp
        left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
        right_inv := fun y ↦ by ext idx; refine Fin.cases ?_ ?_ idx <;> simp },
      ContinuousLinearMap.ext fun d ↦ (hL₂ d).symm⟩
  have hH_on : ContDiffOn ℝ 1 H Set.univ := hH.contDiffOn
  obtain ⟨U₀, hU₀_open, hγ_U₀, hcoord_smooth⟩ := hH_on.exists_isOpen_contDiffOn_implicitFunction
    isOpen_univ (Set.mem_univ (o.γ φ₀ t₀, (φ₀, t₀))) one_ne_zero hi
  let cdf := hH_on.contDiffAt (isOpen_univ.mem_nhds (Set.mem_univ (o.γ φ₀ t₀, (φ₀, t₀))))
  let coord : EuclideanSpace ℝ (Fin n) → (Fin m → ℝ) × ℝ := cdf.implicitFunction one_ne_zero hi
  have hcoord_smooth' : ContDiffOn ℝ 1 coord U₀ := hcoord_smooth
  have hcoord_self : coord (o.γ φ₀ t₀) = (φ₀, t₀) := cdf.implicitFunction_apply_self one_ne_zero hi
  have hev_eq : ∀ᶠ x in 𝓝 (o.γ φ₀ t₀), H (x, coord x) = 0 :=
    (cdf.eventually_apply_implicitFunction one_ne_zero hi).mono fun _ hx ↦ hx.trans hHu
  have hev_iff : ∀ᶠ v in 𝓝 (o.γ φ₀ t₀, (φ₀, t₀)), H v = 0 ↔ coord v.1 = v.2 :=
    (cdf.eventually_apply_eq_iff_implicitFunction one_ne_zero hi).mono fun _ hv ↦ hHu ▸ hv
  rw [nhds_prod_eq, Filter.Eventually, Filter.mem_prod_iff] at hev_iff
  obtain ⟨S₁, hS₁_nhds, S₂, hS₂_nhds, hS_sub⟩ := hev_iff
  obtain ⟨U₁, hU₁_sub, hU₁_open, hγ_U₁⟩ := mem_nhds_iff.mp hS₁_nhds
  obtain ⟨V, hV_sub, hV_open, hp_V⟩ := mem_nhds_iff.mp hS₂_nhds
  obtain ⟨U₂, hU₂_sub, hU₂_open, hγ_U₂⟩ := mem_nhds_iff.mp hev_eq
  let U' : Set (EuclideanSpace ℝ (Fin n)) := U₀ ∩ (U₁ ∩ U₂)
  let U : Set (EuclideanSpace ℝ (Fin n)) := U' ∩ coord ⁻¹' V
  have hU : IsOpen U :=
    (hcoord_smooth'.mono Set.inter_subset_left).continuousOn.isOpen_inter_preimage
      (hU₀_open.inter (hU₁_open.inter hU₂_open)) hV_open
  have hγU : o.γ φ₀ t₀ ∈ U :=
    ⟨⟨hγ_U₀, hγ_U₁, hγ_U₂⟩, by rw [Set.mem_preimage, hcoord_self]; exact hp_V⟩
  have hcoord_diff : ContDiffOn ℝ 1 coord U :=
    hcoord_smooth'.mono (Set.inter_subset_left.trans Set.inter_subset_left)
  have hH_iff : ∀ x (q : (Fin m → ℝ) × ℝ), H (x, q) = 0 ↔
      ⟪o.adjointTime q.1 q.2, x - o.γ q.1 q.2⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i q.1 q.2, x - o.γ q.1 q.2⟫ = 0 := fun x q ↦ by
    simp only [funext_iff, Fin.forall_fin_succ, H, adj, Fin.cases_zero, Fin.cases_succ,
      Pi.zero_apply]
  refine ⟨U, V, fun x ↦ (coord x).1, fun x ↦ (coord x).2, hU, hγU, hV_open, hp_V,
    contDiff_fst.comp_contDiffOn hcoord_diff, contDiff_snd.comp_contDiffOn hcoord_diff,
    congrArg Prod.fst hcoord_self, congrArg Prod.snd hcoord_self, fun x hx ↦ ?_⟩
  rcases hx with ⟨⟨_, hxU₁, hxU₂⟩, hxV⟩
  obtain ⟨ht, hp⟩ := (hH_iff x (coord x)).mp (hU₂_sub hxU₂)
  refine ⟨hxV, ht, hp, (o.toEuclideanCLM_proj_eq_self_iff (coord x).1 (coord x).2 _).mpr ⟨ht, hp⟩,
    fun q hqV ↦ (hH_iff x q).symm.trans ((hS_sub ⟨hU₁_sub hxU₁, hV_sub hqV⟩).trans eq_comm)⟩

/-- Commutator time-derivative `∂_t Q(ψ, τ) = A(ψ, τ) Q(ψ, τ) - Q(ψ, τ) A(ψ, τ)` for `o.proj`. -/
theorem hasDerivAt_proj_time_commutator (ψ : Fin m → ℝ) (τ : ℝ) :
    HasDerivAt (o.proj ψ) (o.varCoeff ψ τ * o.proj ψ τ - o.proj ψ τ * o.varCoeff ψ τ) τ := by
  have hd : HasDerivAt (fun s ↦ o.fundMat ψ s * o.projZero ψ * o.fundMatInv ψ s)
      (o.varCoeff ψ τ * o.proj ψ τ - o.proj ψ τ * o.varCoeff ψ τ) τ :=
    (((o.hasDerivAt_fundMat ψ τ).mul_const (o.projZero ψ)).mul
      (o.hasDerivAt_fundMatInv ψ τ)).congr_deriv
      (by simp only [o.proj_def ψ τ, mul_neg, sub_eq_add_neg, mul_assoc])
  rwa [← funext (o.proj_def ψ)] at hd

/-- **Corollary 3.6 (`(867)–(868)`)** time derivative of `Q(ψ, τ)` in terms of `∇(ψ, τ) Λ(ψ, τ)ᵀ`.
-/
theorem hasDerivAt_proj_time (ψ : Fin m → ℝ) (τ : ℝ) :
    HasDerivAt (o.proj ψ)
      (-o.varCoeff ψ τ * (o.nablaMat ψ τ * (o.lambdaMat ψ τ)ᵀ) +
        (o.nablaMat ψ τ * (o.lambdaMat ψ τ)ᵀ) * o.varCoeff ψ τ) τ := by
  refine (o.hasDerivAt_proj_time_commutator ψ τ).congr_deriv ?_
  rw [o.proj_eq_one_sub_nablaMat_mul_lambdaMat_transpose, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.neg_mul]
  abel

/-- **Corollary 3.6 (`\label{eq:Qdotx_trtorus}`, `(873)`)**: for transversal `x_tr`,
`∂_t Q(ψ, τ) x_tr = T (I_n - Q(ψ, τ)) Df(γ(ψ, τ)) x_tr`. -/
theorem deriv_proj_time_apply_transversal (ψ : Fin m → ℝ) (τ : ℝ)
    {x_tr : EuclideanSpace ℝ (Fin n)}
    (hfix : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ) x_tr = x_tr) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (deriv (o.proj ψ) τ) x_tr =
      Matrix.toEuclideanCLM (𝕜 := ℝ) ((1 - o.proj ψ τ) * o.varCoeff ψ τ) x_tr := by
  have hd : deriv (o.proj ψ) τ = o.varCoeff ψ τ * o.proj ψ τ - o.proj ψ τ * o.varCoeff ψ τ :=
    (o.hasDerivAt_proj_time_commutator ψ τ).deriv
  rw [hd, map_sub, map_mul, map_mul, sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hfix,
    Matrix.sub_mul, Matrix.one_mul, map_sub, map_mul, sub_apply, mul_apply_eq_comp]

/-- Phase partial derivative `∂_{φ_i} Q(ψ, τ)` of the projection matrix `o.proj`. -/
noncomputable def derivProjPhase (i : Fin m) (ψ : Fin m → ℝ) (τ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fderiv ℝ (fun φ ↦ o.proj φ τ) ψ (Pi.single i (1 : ℝ))

/-- Explicit definition of `NormallyHyperbolicTorus.derivProjPhase`. -/
theorem derivProjPhase_def (i : Fin m) (ψ : Fin m → ℝ) (τ : ℝ) :
    o.derivProjPhase i ψ τ = fderiv ℝ (fun φ ↦ o.proj φ τ) ψ (Pi.single i (1 : ℝ)) := by rfl

/-- Total Fréchet derivative of `Function.uncurry o.proj` at `(ψ, τ)`. -/
theorem fderiv_proj_uncurry_apply (ψ dψ : Fin m → ℝ) (τ dτ : ℝ) :
    fderiv ℝ (Function.uncurry o.proj) (ψ, τ) (dψ, dτ) =
      dτ • deriv (o.proj ψ) τ + ∑ i : Fin m, dψ i • o.derivProjPhase i ψ τ :=
  fderiv_uncurry_apply (o.contDiff_proj_uncurry.differentiable one_ne_zero (ψ, τ))

/-- **Corollary 3.6 (`\label{eq:dx_tr in Qtorus}`, `(849)–(850)`, algebraic form)**: any variations
`(dx, dψ, dτ, dx_tr)` satisfying `\label{eq:dx_tr1torus}` `(858)` and `\label{eq:dx_tr2torus}`
`(863)` at a transversal displacement `Q(ψ, τ) x_tr = x_tr` obey the projected variational identity
`\label{eq:dx_tr in Qtorus}`. -/
theorem transversal_differential_eq (ψ dψ : Fin m → ℝ) (τ dτ : ℝ)
    {x_tr dx dx_tr : EuclideanSpace ℝ (Fin n)}
    (hfix : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ) x_tr = x_tr)
    (hdx1 : dx_tr = dx - dτ • o.derivTime ψ τ - ∑ i : Fin m, dψ i • o.derivPhase i ψ τ)
    (hdx2 : dx_tr =
      dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (deriv (o.proj ψ) τ) x_tr +
        (∑ i : Fin m, dψ i • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.derivProjPhase i ψ τ) x_tr) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ) dx_tr) :
    dx_tr - dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψ τ) x_tr -
        ∑ i : Fin m, dψ i • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.derivProjPhase i ψ τ) x_tr =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ)
        (dx - dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff ψ τ) x_tr) := by
  have hQ_dxtr : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ) dx_tr =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ τ) dx := by
    rw [hdx1, map_sub, map_sub, map_smul, o.toEuclideanCLM_proj_derivTime, smul_zero, sub_zero,
      map_sum]
    simp [map_smul, o.toEuclideanCLM_proj_derivPhase]
  rw [o.deriv_proj_time_apply_transversal ψ τ hfix, hQ_dxtr, Matrix.sub_mul, Matrix.one_mul,
    map_sub (Matrix.toEuclideanCLM (𝕜 := ℝ)), sub_apply, map_mul, mul_apply_eq_comp,
    smul_sub] at hdx2
  nth_rw 1 [hdx2]
  simp only [map_sub, map_smul]
  abel

/-- **Corollary 3.6 (`\label{cor:transdynquasi}`, curve form)**: along any differentiable state
curve `x(s)` with phase-time curves `(ψ_s(s), τ_s(s))` satisfying
`x_tr(s) = x(s) - γ(ψ_s(s), τ_s(s))` orthogonal to `λ_t` and `λ_{φ_i}` near `s₀`, `dx_tr`
satisfies `\label{eq:dx_tr1torus}` and `\label{eq:dx_tr in Qtorus}`. -/
theorem hasDerivAt_transversal_along_curve {x : ℝ → EuclideanSpace ℝ (Fin n)}
    {ψ_s : ℝ → (Fin m → ℝ)} {τ_s : ℝ → ℝ} {dx : EuclideanSpace ℝ (Fin n)}
    {dψ : Fin m → ℝ} {dτ s₀ : ℝ}
    (hx : HasDerivAt x dx s₀) (hψ : HasDerivAt ψ_s dψ s₀) (hτ : HasDerivAt τ_s dτ s₀)
    (horth : ∀ᶠ s in 𝓝 s₀,
      ⟪o.adjointTime (ψ_s s) (τ_s s), x s - o.γ (ψ_s s) (τ_s s)⟫ = 0 ∧
        ∀ i : Fin m, ⟪o.adjointPhase i (ψ_s s) (τ_s s), x s - o.γ (ψ_s s) (τ_s s)⟫ = 0) :
    HasDerivAt (fun s ↦ x s - o.γ (ψ_s s) (τ_s s))
        (dx - dτ • o.derivTime (ψ_s s₀) (τ_s s₀) -
          ∑ i : Fin m, dψ i • o.derivPhase i (ψ_s s₀) (τ_s s₀)) s₀ ∧
      (dx - dτ • o.derivTime (ψ_s s₀) (τ_s s₀) -
          ∑ i : Fin m, dψ i • o.derivPhase i (ψ_s s₀) (τ_s s₀)) -
          dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (ψ_s s₀) (τ_s s₀))
            (x s₀ - o.γ (ψ_s s₀) (τ_s s₀)) -
          ∑ i : Fin m, dψ i • Matrix.toEuclideanCLM (𝕜 := ℝ)
            (o.derivProjPhase i (ψ_s s₀) (τ_s s₀)) (x s₀ - o.γ (ψ_s s₀) (τ_s s₀)) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (ψ_s s₀) (τ_s s₀))
          (dx - dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.varCoeff (ψ_s s₀) (τ_s s₀))
            (x s₀ - o.γ (ψ_s s₀) (τ_s s₀))) := by
  set ψ₀ := ψ_s s₀
  set τ₀ := τ_s s₀
  set x_tr₀ := x s₀ - o.γ ψ₀ τ₀
  set dx_tr := dx - dτ • o.derivTime ψ₀ τ₀ - ∑ i : Fin m, dψ i • o.derivPhase i ψ₀ τ₀
  have h20 : (2 : WithTop ℕ∞) ≠ 0 := by decide
  have hp : HasDerivAt (fun s ↦ (ψ_s s, τ_s s)) (dψ, dτ) s₀ := HasDerivAt.prodMk hψ hτ
  have hγs : HasDerivAt (fun s ↦ o.γ (ψ_s s) (τ_s s))
      (dτ • o.derivTime ψ₀ τ₀ + ∑ i : Fin m, dψ i • o.derivPhase i ψ₀ τ₀) s₀ := by
    change HasDerivAt (Function.uncurry o.γ ∘ fun s ↦ (ψ_s s, τ_s s)) _ s₀
    exact ((o.hγ_smooth.differentiable h20 (ψ₀, τ₀)).hasFDerivAt.comp_hasDerivAt s₀ hp).congr_deriv
      (o.fderiv_γ_uncurry_apply ψ₀ dψ τ₀ dτ)
  have hx_tr : HasDerivAt (fun s ↦ x s - o.γ (ψ_s s) (τ_s s)) dx_tr s₀ :=
    (hx.sub hγs).congr_deriv (by dsimp [dx_tr]; abel)
  refine ⟨hx_tr, ?_⟩
  have hfix_ev : (fun s ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj (ψ_s s) (τ_s s))
      (x s - o.γ (ψ_s s) (τ_s s))) =ᶠ[𝓝 s₀] fun s ↦ x s - o.γ (ψ_s s) (τ_s s) :=
    horth.mono fun s hs ↦ (o.toEuclideanCLM_proj_eq_self_iff (ψ_s s) (τ_s s) _).mpr hs
  have hfix₀ : Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ₀ τ₀) x_tr₀ = x_tr₀ := hfix_ev.self_of_nhds
  have hQs : HasDerivAt (fun s ↦ o.proj (ψ_s s) (τ_s s))
      (dτ • deriv (o.proj ψ₀) τ₀ + ∑ i : Fin m, dψ i • o.derivProjPhase i ψ₀ τ₀) s₀ := by
    change HasDerivAt (Function.uncurry o.proj ∘ fun s ↦ (ψ_s s, τ_s s)) _ s₀
    exact ((o.contDiff_proj_uncurry.differentiable one_ne_zero
      (ψ₀, τ₀)).hasFDerivAt.comp_hasDerivAt s₀ hp).congr_deriv
      (o.fderiv_proj_uncurry_apply ψ₀ dψ τ₀ dτ)
  have hlhs := hasDerivAt_toEuclideanCLM_apply hQs hx_tr
  have hdx2_raw := hx_tr.unique (hlhs.congr_of_eventuallyEq hfix_ev.symm)
  have hdx2 : dx_tr =
      dτ • Matrix.toEuclideanCLM (𝕜 := ℝ) (deriv (o.proj ψ₀) τ₀) x_tr₀ +
        (∑ i : Fin m, dψ i • Matrix.toEuclideanCLM (𝕜 := ℝ) (o.derivProjPhase i ψ₀ τ₀) x_tr₀) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (o.proj ψ₀ τ₀) dx_tr := by
    simpa only [map_add, map_smul, map_sum, add_apply, smul_apply, sum_apply, add_assoc] using
      hdx2_raw
  exact o.transversal_differential_eq ψ₀ dψ τ₀ dτ hfix₀ rfl hdx2

end NormallyHyperbolicTorus

end Papers.arxiv_2404_13429

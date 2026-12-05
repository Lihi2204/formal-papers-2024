module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adan Moran-MacDonald, Manfredi Maggiore,
   Xingbo Wang, "From gymnastics to virtual nonholonomic constraints: energy injection,
   dissipation, and regulation for the acrobot", arXiv:2410.08653 (v1),
   https://arxiv.org/abs/2410.08653, DOI: https://doi.org/10.1109/TCST.2023.3294065. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2410_08653.Defs
public import Papers.arxiv_2410_08653.SimplyActuatedLemma
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Simply Actuated Hamiltonian Systems

This module formalizes the canonical symplectomorphism to simply actuated Hamiltonian form
(`thm:simply-actuated`) from Section 3.1 of Moran-MacDonald, Maggiore, and Wang
(`arXiv:2410.08653v1`), building on `SimplyActuatedLemma`.

## Main declarations

* `simplyActuatedInputMatrix`, `canonicalPhaseSymplecticForm`, `canonicalTransformLinearEquiv`,
  `simplyActuatedSystem`: canonical phase-space transformation infrastructure.
* `simply_actuated_canonical_transform`: Theorem 1 (`thm:simply-actuated`).

## Source correspondence

* `main.tex`:
  - `\label{eqn:kronprod}`, `\label{eqn:poisson-bracket}`: `kroneckerGradQuadratic`,
    `canonicalPhaseSymplecticForm`.
  - `\label{eqn:hamiltonian-eom-general}`: `IsMechHamiltonianCurve`,
    `isMechHamiltonianCurve_iff_fullDynamics`.
  - `\label{lemma:B-orthogonal}`: `exists_feedback_leftSemiOrthogonal`.
  - `\label{thm:simply-actuated}`,
    `\label{eq:Hamiltonian_system:simply_actuated}`: `simply_actuated_canonical_transform`.

## Formalization notes

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2410_08653

open Filter
open scoped ContDiff Kronecker Manifold Matrix Matrix.Norms.Elementwise Topology

/-! ### 5. Simply Actuated Canonical Transformation (Theorem 1) -/

section SimplyActuatedTransform

/-- Target decoupled input matrix `[0_{(n-k) × k}; I_k] ∈ ℝ^{n × k}` of a simply actuated
Hamiltonian system. -/
def simplyActuatedInputMatrix {n k : ℕ} (hk : k ≤ n) : Matrix (Fin n) (Fin k) ℝ :=
  (stackRows (0 : Matrix (Fin (n - k)) (Fin k) ℝ) 1).submatrix
    (Fin.cast (Nat.sub_add_cancel hk).symm) id

/-- Definitional expansion of `simplyActuatedInputMatrix`. -/
theorem simplyActuatedInputMatrix_def {n k : ℕ} (hk : k ≤ n) :
    simplyActuatedInputMatrix hk =
      (stackRows (0 : Matrix (Fin (n - k)) (Fin k) ℝ) 1).submatrix
        (Fin.cast (Nat.sub_add_cancel hk).symm) id := by
  rfl

@[simp]
theorem simplyActuatedInputMatrix_apply {n k : ℕ} (hk : k ≤ n) (i : Fin n) (j : Fin k) :
    simplyActuatedInputMatrix hk i j =
      stackRows (0 : Matrix (Fin (n - k)) (Fin k) ℝ) 1
        (Fin.cast (Nat.sub_add_cancel hk).symm i) j := by
  rfl

theorem boldMatrix_mul_input {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (hB_orth : Bᵀ * B = 1) (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ)
    (hB_perp_ann : B_perp * B = 0) :
    boldMatrix hk B B_perp * B = simplyActuatedInputMatrix hk := by
  ext i j
  have hmul : (stackRows B_perp Bᵀ * B) (Fin.cast (Nat.sub_add_cancel hk).symm i) j =
      stackRows (0 : Matrix (Fin (n - k)) (Fin k) ℝ) 1
        (Fin.cast (Nat.sub_add_cancel hk).symm i) j := by
    rw [stackRows_mul, hB_perp_ann, hB_orth]
  simpa [boldMatrix_apply, simplyActuatedInputMatrix_apply, Matrix.mul_apply] using hmul

theorem isUnit_boldMatrix {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℝ)
    (hB_orth : Bᵀ * B = 1) (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ)
    (hB_perp_ann : B_perp * B = 0) (hB_perp_rank : B_perp.rank = n - k) :
    IsUnit (boldMatrix hk B B_perp) := by
  let boldB := boldMatrix hk B B_perp
  suffices hT : IsUnit boldBᵀ by
    rw [Matrix.isUnit_iff_isUnit_det] at hT ⊢
    rwa [Matrix.det_transpose] at hT
  rw [← Matrix.mulVec_injective_iff_isUnit]
  have hzero : ∀ v : Fin n → ℝ, boldBᵀ *ᵥ v = 0 → v = 0 := by
    intro v hv
    let v' : Fin ((n - k) + k) → ℝ := fun i ↦ v (Fin.cast (Nat.sub_add_cancel hk) i)
    let v₁ : Fin (n - k) → ℝ := fun i ↦ v' (Fin.castAdd k i)
    let v₂ : Fin k → ℝ := fun i ↦ v' (Fin.natAdd (n - k) i)
    have hsplit : boldBᵀ *ᵥ v = B_perpᵀ *ᵥ v₁ + B *ᵥ v₂ := by
      have hre : boldBᵀ *ᵥ v = (stackRows B_perp Bᵀ)ᵀ *ᵥ v' := by
        ext j
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, boldB, boldMatrix_apply]
        exact (finCongr (Nat.sub_add_cancel hk).symm).sum_comp
          (fun a ↦ stackRows B_perp Bᵀ a j * v' a)
      rw [hre, transpose_stackRows_mulVec, Matrix.transpose_transpose]
    rw [hsplit] at hv
    have hv₂ : v₂ = 0 := by
      have hBmul := congrArg (Bᵀ *ᵥ ·) hv
      simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_zero, hB_orth,
        Matrix.one_mulVec] at hBmul
      have hBT : Bᵀ * B_perpᵀ = 0 := by
        rw [← Matrix.transpose_mul, hB_perp_ann, Matrix.transpose_zero]
      rw [hBT, Matrix.zero_mulVec, zero_add] at hBmul
      exact hBmul
    rw [hv₂, Matrix.mulVec_zero, add_zero] at hv
    have hker : LinearMap.ker B_perpᵀ.mulVecLin = ⊥ := by
      have hfin : Module.finrank ℝ (LinearMap.range B_perpᵀ.mulVecLin) = n - k := by
        rw [← Matrix.toLin'_apply', ← Matrix.toLin_eq_toLin',
          ← Matrix.rank_eq_finrank_range_toLin, Matrix.rank_transpose, hB_perp_rank]
      have hdim := LinearMap.finrank_range_add_finrank_ker B_perpᵀ.mulVecLin
      rw [hfin, Module.finrank_fin_fun] at hdim
      exact Submodule.finrank_eq_zero.mp (by omega)
    have hv₁ : v₁ = 0 := by
      have hmem : v₁ ∈ LinearMap.ker B_perpᵀ.mulVecLin := hv
      rwa [hker, Submodule.mem_bot] at hmem
    ext i
    let s := finSumFinEquiv.symm (Fin.cast (Nat.sub_add_cancel hk).symm i)
    have hs : Fin.cast (Nat.sub_add_cancel hk) (finSumFinEquiv s) = i := by simp [s]
    rw [← hs]
    cases s with
    | inl a => simpa [v₁, v', finSumFinEquiv_apply_left] using congrFun hv₁ a
    | inr b => simpa [v₂, v', finSumFinEquiv_apply_right] using congrFun hv₂ b
  intro x y hxy
  exact sub_eq_zero.mp (hzero (x - y) (by rw [Matrix.mulVec_sub, hxy, sub_self]))

/-- Canonical symplectic form on `ℝ^n × ℝ^n`: `ω ((q₁, p₁), (q₂, p₂)) = p₁ ⬝ᵥ q₂ - p₂ ⬝ᵥ q₁`. -/
noncomputable def canonicalPhaseSymplecticForm (n : ℕ) :
    TauCeti.SymplecticForm ((Fin n → ℝ) × (Fin n → ℝ)) :=
  let B : LinearMap.BilinForm ℝ ((Fin n → ℝ) × (Fin n → ℝ)) :=
    { toFun := fun u ↦
        { toFun := fun w ↦ dotProduct u.2 w.1 - dotProduct w.2 u.1
          map_add' := fun w₁ w₂ ↦ by
            simp only [Prod.fst_add, Prod.snd_add, dotProduct_add, add_dotProduct]
            ring
          map_smul' := fun c w ↦ by
            simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_dotProduct,
              smul_eq_mul, RingHom.id_apply]
            ring }
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add,
          Prod.snd_add, add_dotProduct, dotProduct_add]
        ring
      map_smul' := fun c u ↦ LinearMap.ext fun w ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst,
          Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  have hAlt : B.IsAlt := fun u ↦ by
    change dotProduct u.2 u.1 - dotProduct u.2 u.1 = 0
    exact sub_self _
  { toBilinForm := B
    isAlt := hAlt
    nondegenerate := hAlt.isRefl.nondegenerate_iff_separatingLeft.mpr fun u hu ↦ by
      have h := hu (u.2, -u.1)
      change dotProduct u.2 u.2 - dotProduct (-u.1) u.1 = 0 at h
      rw [neg_dotProduct, sub_neg_eq_add] at h
      have h2 : 0 ≤ dotProduct u.2 u.2 := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h1 : 0 ≤ dotProduct u.1 u.1 := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
      have h2_zero : dotProduct u.2 u.2 = 0 := by linarith
      have h1_zero : dotProduct u.1 u.1 = 0 := by linarith
      have hu1 : u.1 = 0 := by
        ext i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun j _ ↦ mul_self_nonneg (u.1 j)).mp h1_zero i (Finset.mem_univ i))
      have hu2 : u.2 = 0 := by
        ext i
        exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
          fun j _ ↦ mul_self_nonneg (u.2 j)).mp h2_zero i (Finset.mem_univ i))
      exact Prod.ext hu1 hu2 }

/-- Definitional expansion of `canonicalPhaseSymplecticForm`. -/
theorem canonicalPhaseSymplecticForm_def (n : ℕ) (u w : (Fin n → ℝ) × (Fin n → ℝ)) :
    canonicalPhaseSymplecticForm n u w = dotProduct u.2 w.1 - dotProduct w.2 u.1 := by
  rfl

@[simp]
theorem canonicalPhaseSymplecticForm_apply (n : ℕ) (u w : (Fin n → ℝ) × (Fin n → ℝ)) :
    canonicalPhaseSymplecticForm n u w = dotProduct u.2 w.1 - dotProduct w.2 u.1 := by
  rfl

/-- Linear canonical coordinate transformation `(q, p) ↦ ((Mᵀ)⁻¹ *ᵥ q, M *ᵥ p)` induced by an
invertible matrix `M ∈ ℝ^{n × n}`. -/
noncomputable def canonicalTransformLinearEquiv {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M) :
    ((Fin n → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] ((Fin n → ℝ) × (Fin n → ℝ)) where
  toFun z := ((Mᵀ)⁻¹ *ᵥ z.1, M *ᵥ z.2)
  invFun z := (Mᵀ *ᵥ z.1, M⁻¹ *ᵥ z.2)
  map_add' _ _ := by
    simp only [Prod.fst_add, Prod.snd_add, Matrix.mulVec_add, Prod.mk_add_mk]
  map_smul' _ _ := by
    simp only [Prod.smul_fst, Prod.smul_snd, Matrix.mulVec_smul, RingHom.id_apply, Prod.smul_mk]
  left_inv z := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    have hdetT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hdet
    ext i <;> simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT,
      Matrix.nonsing_inv_mul _ hdet]
  right_inv z := by
    have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
    have hdetT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hdet
    ext i <;> simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT,
      Matrix.mul_nonsing_inv _ hdet]

/-- Definitional expansion of `canonicalTransformLinearEquiv`. -/
theorem canonicalTransformLinearEquiv_def {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M) :
    ⇑(canonicalTransformLinearEquiv M hM) = fun z ↦ ((Mᵀ)⁻¹ *ᵥ z.1, M *ᵥ z.2) := by
  rfl

@[simp]
theorem canonicalTransformLinearEquiv_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    canonicalTransformLinearEquiv M hM z = ((Mᵀ)⁻¹ *ᵥ z.1, M *ᵥ z.2) := by
  rfl

@[simp]
theorem canonicalTransformLinearEquiv_symm_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M) (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (canonicalTransformLinearEquiv M hM).symm z = (Mᵀ *ᵥ z.1, M⁻¹ *ᵥ z.2) := by
  rfl

theorem isSymplectomorphism_canonicalTransform {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M) :
    (canonicalPhaseSymplecticForm n).IsSymplectomorphism
      (canonicalPhaseSymplecticForm n) (canonicalTransformLinearEquiv M hM) := by
  rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
  intro v w
  have hdetT : IsUnit Mᵀ.det := by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det M).mp hM
  simp only [canonicalPhaseSymplecticForm_apply, canonicalTransformLinearEquiv_apply]
  have h1 : dotProduct (M *ᵥ v.2) ((Mᵀ)⁻¹ *ᵥ w.1) = dotProduct v.2 w.1 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  have h2 : dotProduct (M *ᵥ w.2) ((Mᵀ)⁻¹ *ᵥ v.1) = dotProduct w.2 v.1 := by
    rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
  rw [h1, h2]

theorem isSymplectomorphism_poissonBracket_comp {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (symp : TauCeti.SymplecticForm V)
    {e : V ≃ₗ[ℝ] V} (he : symp.IsSymplectomorphism symp e) (F G : V → ℝ) (x : V) :
    symp.poissonBracket (F ∘ e) (G ∘ e) x = symp.poissonBracket F G (e x) := by
  let eL : V ≃L[ℝ] V := e.toContinuousLinearEquiv
  have hfderiv : ∀ (H : V → ℝ) (v : V), fderiv ℝ (H ∘ e) x v = fderiv ℝ H (e x) (e v) := by
    intro H v
    by_cases hH : DifferentiableAt ℝ H (e x)
    · rw [(hH.hasFDerivAt.comp x eL.toContinuousLinearMap.hasFDerivAt).fderiv]
      rfl
    · have hHc : ¬ DifferentiableAt ℝ (H ∘ e) x := fun hd ↦ hH <| by
        have hcomp : H = (H ∘ e) ∘ eL.symm := by ext y; simp [eL]
        have hx_eq : eL.symm (e x) = x := e.symm_apply_apply x
        rw [hcomp]
        exact (hx_eq.symm ▸ hd).comp (e x) eL.symm.toContinuousLinearMap.differentiableAt
      rw [fderiv_zero_of_not_differentiableAt hH, fderiv_zero_of_not_differentiableAt hHc]
      simp
  have hX : ∀ H : V → ℝ, symp.hamiltonianVectorField (H ∘ e) x =
      e.symm (symp.hamiltonianVectorField H (e x)) := by
    intro H
    symm
    rw [symp.eq_hamiltonianVectorField_iff]
    intro v
    calc
      symp (e.symm (symp.hamiltonianVectorField H (e x))) v
          = symp (e (e.symm (symp.hamiltonianVectorField H (e x)))) (e v) := (he.apply _ v).symm
      _ = symp (symp.hamiltonianVectorField H (e x)) (e v) := by rw [e.apply_symm_apply]
      _ = fderiv ℝ H (e x) (e v) := symp.apply_hamiltonianVectorField H (e x) (e v)
      _ = fderiv ℝ (H ∘ e) x v := (hfderiv H v).symm
  rw [symp.poissonBracket_def, symp.poissonBracket_def, hX F, hX G]
  exact he.symm.apply _ _

private lemma hamiltonianVectorField_canonical_fst {n : ℕ} (k : Fin n)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (canonicalPhaseSymplecticForm n).hamiltonianVectorField (fun w ↦ w.1 k) z =
      (0, Pi.single k 1) := by
  symm
  rw [(canonicalPhaseSymplecticForm n).eq_hamiltonianVectorField_iff]
  intro v
  have hL : HasFDerivAt (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ w.1 k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
        (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
      (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt
  rw [hL.fderiv]
  simp [dotProduct, Pi.single_apply]

private lemma hamiltonianVectorField_canonical_snd {n : ℕ} (k : Fin n)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (canonicalPhaseSymplecticForm n).hamiltonianVectorField (fun w ↦ w.2 k) z =
      (-Pi.single k 1, 0) := by
  symm
  rw [(canonicalPhaseSymplecticForm n).eq_hamiltonianVectorField_iff]
  intro v
  have hL : HasFDerivAt (fun w : (Fin n → ℝ) × (Fin n → ℝ) ↦ w.2 k)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))) z :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
      (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin n → ℝ))).hasFDerivAt
  rw [hL.fderiv]
  simp [dotProduct, Pi.single_apply]

theorem poissonBracket_canonical_fst_fst {n : ℕ} (i j : Fin n)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (canonicalPhaseSymplecticForm n).poissonBracket
      (fun w ↦ w.1 i) (fun w ↦ w.1 j) z = 0 := by
  rw [(canonicalPhaseSymplecticForm n).poissonBracket_def,
    hamiltonianVectorField_canonical_fst i, hamiltonianVectorField_canonical_fst j]
  simp

theorem poissonBracket_canonical_snd_snd {n : ℕ} (i j : Fin n)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (canonicalPhaseSymplecticForm n).poissonBracket
      (fun w ↦ w.2 i) (fun w ↦ w.2 j) z = 0 := by
  rw [(canonicalPhaseSymplecticForm n).poissonBracket_def,
    hamiltonianVectorField_canonical_snd i, hamiltonianVectorField_canonical_snd j]
  simp

theorem poissonBracket_canonical_snd_fst {n : ℕ} (i j : Fin n)
    (z : (Fin n → ℝ) × (Fin n → ℝ)) :
    (canonicalPhaseSymplecticForm n).poissonBracket
      (fun w ↦ w.2 i) (fun w ↦ w.1 j) z = if i = j then 1 else 0 := by
  rw [(canonicalPhaseSymplecticForm n).poissonBracket_def,
    hamiltonianVectorField_canonical_snd i, hamiltonianVectorField_canonical_fst j]
  simp [dotProduct, Pi.single_apply, eq_comm]

/-- Transformed inverse inertia matrix `M⁻¹(q̃) = (𝐁ᵀ)⁻¹ D⁻¹(𝐁ᵀ q̃) 𝐁⁻¹`. -/
noncomputable def simplyActuatedInvInertia {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ)
    (qTilde : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (Mᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ qTilde)))⁻¹ * M⁻¹

/-- Definitional expansion of `simplyActuatedInvInertia`. -/
theorem simplyActuatedInvInertia_def {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ) :
    simplyActuatedInvInertia S M = fun qTilde ↦
      (Mᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ qTilde)))⁻¹ * M⁻¹ := by
  rfl

@[simp]
theorem simplyActuatedInvInertia_apply {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ)
    (qTilde : Fin n → ℝ) :
    simplyActuatedInvInertia S M qTilde =
      (Mᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ qTilde)))⁻¹ * M⁻¹ := by
  rfl

/-- Transformed potential `V(q̃) = P(𝐁ᵀ q̃)`. -/
noncomputable def simplyActuatedPotential {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ)
    (qTilde : Fin n → ℝ) : ℝ :=
  S.P ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ qTilde))

/-- Definitional expansion of `simplyActuatedPotential`. -/
theorem simplyActuatedPotential_def {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ) :
    simplyActuatedPotential S M = fun qTilde ↦
      S.P ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ qTilde)) := by
  rfl

@[simp]
theorem simplyActuatedPotential_apply {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ)
    (qTilde : Fin n → ℝ) :
    simplyActuatedPotential S M qTilde = S.P ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ qTilde)) := by
  rfl

/-- Transformed simply actuated mechanical system on `ℝ^n` in coordinates `(q̃, p̃)`. -/
noncomputable def simplyActuatedSystem {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) :
    MechanicalLagrangian n k (fun _ : Fin n ↦ false) :=
  let boldB := boldMatrix S.hk S.B B_perp
  let hUnit : IsUnit boldB := isUnit_boldMatrix S.hk S.B hB_orth B_perp hB_perp_ann hB_perp_rank
  let Lq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin boldBᵀ)
  { D := fun qTilde ↦
      boldB * S.D ((configSpaceRealEquiv n).symm (boldBᵀ *ᵥ configSpaceRealEquiv n qTilde)) *
        boldBᵀ
    P := fun qTilde ↦ simplyActuatedPotential S boldB (configSpaceRealEquiv n qTilde)
    B := simplyActuatedInputMatrix S.hk
    hk := S.hk
    hD_smooth := by
      have hD0 : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ S.D ((configSpaceRealEquiv n).symm (Lq x))) :=
        S.hD_smooth.comp Lq.contDiff
      refine contDiff_matrix_iff_entries.mpr fun i j ↦ ?_
      have he : (fun x : Fin n → ℝ ↦
          (boldB * S.D ((configSpaceRealEquiv n).symm (boldBᵀ *ᵥ x)) * boldBᵀ) i j) =
          fun x ↦ ∑ r : Fin n, ∑ c : Fin n,
            boldB i r * S.D ((configSpaceRealEquiv n).symm (Lq x)) r c * boldB j c := by
        funext x
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul,
          Lq, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply]
        rw [Finset.sum_comm]
      change ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦
        (boldB * S.D ((configSpaceRealEquiv n).symm (boldBᵀ *ᵥ x)) * boldBᵀ) i j)
      rw [he]
      refine ContDiff.sum fun r _ ↦ ContDiff.sum fun c _ ↦ ?_
      exact (contDiff_const.mul ((contDiff_matrix_iff_entries.mp hD0) r c)).mul contDiff_const
    hD_posDef := fun qTilde ↦ by
      have hinj : Function.Injective boldB.vecMul := Matrix.vecMul_injective_iff_isUnit.mpr hUnit
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (S.hD_posDef _).mul_mul_conjTranspose_same hinj
    hP_smooth := by
      change ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ S.P ((configSpaceRealEquiv n).symm (Lq x)))
      exact S.hP_smooth.comp Lq.contDiff
    hB_rank := by
      have hmul : simplyActuatedInputMatrix S.hk = boldB * S.B :=
        (boldMatrix_mul_input S.hk S.B hB_orth B_perp hB_perp_ann).symm
      rw [hmul]
      have hle1 : (boldB * S.B).rank ≤ S.B.rank := Matrix.rank_mul_le_right _ _
      have hle2 : S.B.rank ≤ (boldB * S.B).rank := by
        have hdet : IsUnit boldB.det := (Matrix.isUnit_iff_isUnit_det boldB).mp hUnit
        have hback : boldB⁻¹ * (boldB * S.B) = S.B := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        calc
          S.B.rank = (boldB⁻¹ * (boldB * S.B)).rank := by rw [hback]
          _ ≤ (boldB * S.B).rank := Matrix.rank_mul_le_right _ _
      exact (le_antisymm hle1 hle2).trans S.hB_rank }

@[simp]
theorem simplyActuatedSystem_D {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) (qTilde : ConfigSpace (fun _ : Fin n ↦ false)) :
    (simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank).D qTilde =
      let boldB := boldMatrix S.hk S.B B_perp
      boldB * S.D ((configSpaceRealEquiv n).symm (boldBᵀ *ᵥ configSpaceRealEquiv n qTilde)) *
        boldBᵀ := by
  rfl

@[simp]
theorem simplyActuatedSystem_P {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) (qTilde : ConfigSpace (fun _ : Fin n ↦ false)) :
    (simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank).P qTilde =
      simplyActuatedPotential S (boldMatrix S.hk S.B B_perp) (configSpaceRealEquiv n qTilde) := by
  rfl

@[simp]
theorem simplyActuatedSystem_B {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) :
    (simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank).B =
      simplyActuatedInputMatrix S.hk := by
  rfl

theorem simplyActuatedSystem_D_inv {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) (qTilde : Fin n → ℝ) :
    ((simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank).D
      ((configSpaceRealEquiv n).symm qTilde))⁻¹ =
      simplyActuatedInvInertia S (boldMatrix S.hk S.B B_perp) qTilde := by
  simp only [simplyActuatedSystem_D, simplyActuatedInvInertia_apply,
    ContinuousLinearEquiv.apply_symm_apply, Matrix.mul_inv_rev, Matrix.mul_assoc]

theorem mechHamiltonian_simplyActuatedSystem {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) (q p : Fin n → ℝ) :
    let boldB := boldMatrix S.hk S.B B_perp
    let hUnit := isUnit_boldMatrix S.hk S.B hB_orth B_perp hB_perp_ann hB_perp_rank
    let zTilde := canonicalTransformLinearEquiv boldB hUnit (q, p)
    mechHamiltonian (simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank)
      ((configSpaceRealEquiv n).symm zTilde.1) zTilde.2 =
      mechHamiltonian S ((configSpaceRealEquiv n).symm q) p := by
  intro boldB hUnit zTilde
  have hdetT : IsUnit boldBᵀ.det := by
    simpa [Matrix.det_transpose] using (Matrix.isUnit_iff_isUnit_det boldB).mp hUnit
  have hq : boldBᵀ *ᵥ zTilde.1 = q := by
    simp [zTilde, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT]
  rw [mechHamiltonian_apply, mechHamiltonian_apply,
    simplyActuatedSystem_D_inv S hB_orth B_perp hB_perp_ann hB_perp_rank,
    simplyActuatedInvInertia_apply, hq]
  simp only [simplyActuatedSystem_P, simplyActuatedPotential_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  rw [hq]
  congr 2
  calc
    dotProduct zTilde.2
        (((boldBᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm q))⁻¹ * boldB⁻¹) *ᵥ zTilde.2)
        = dotProduct (boldB *ᵥ p)
            ((boldBᵀ)⁻¹ *ᵥ ((S.D ((configSpaceRealEquiv n).symm q))⁻¹ *ᵥ p)) := by
          have hdet : IsUnit boldB.det := (Matrix.isUnit_iff_isUnit_det boldB).mp hUnit
          simp [zTilde, Matrix.mul_assoc, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet]
    _ = dotProduct p (boldBᵀ *ᵥ
          ((boldBᵀ)⁻¹ *ᵥ ((S.D ((configSpaceRealEquiv n).symm q))⁻¹ *ᵥ p))) := by
          rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec]
    _ = dotProduct p ((S.D ((configSpaceRealEquiv n).symm q))⁻¹ *ᵥ p) := by
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]

private lemma isMechHamiltonianCurve_canonicalTransform_mp {n k : ℕ}
    (S S' : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsUnit M)
    (hD : ∀ q', (S'.D ((configSpaceRealEquiv n).symm q'))⁻¹ =
      (Mᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm (Mᵀ *ᵥ q')))⁻¹ * M⁻¹)
    (hH : ∀ q p, mechHamiltonianLift S' ((Mᵀ)⁻¹ *ᵥ q, M *ᵥ p) = mechHamiltonianLift S (q, p))
    (hB : S'.B = M * S.B)
    (q : ℝ → ConfigSpace (fun _ : Fin n ↦ false)) (p : ℝ → Fin n → ℝ)
    (τ : ℝ → Fin k → ℝ) :
    IsMechHamiltonianCurve S q p τ →
      IsMechHamiltonianCurve S'
        (fun t ↦ (configSpaceRealEquiv n).symm ((Mᵀ)⁻¹ *ᵥ configSpaceRealEquiv n (q t)))
        (fun t ↦ M *ᵥ p t) τ := by
  intro h
  rw [isMechHamiltonianCurve_iff] at h ⊢
  intro t₀
  obtain ⟨qLift, hcov, hq, hp⟩ := h t₀
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hdetT : IsUnit Mᵀ.det := by simpa [Matrix.det_transpose] using hdet
  let Lq : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin (Mᵀ)⁻¹)
  let LqInv : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin Mᵀ)
  let Lp : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.mulVecLin M)
  have hev_lift : qLift =ᶠ[𝓝 t₀] fun t ↦ configSpaceRealEquiv n (q t) := by
    filter_upwards [hcov] with t ht
    simpa [configCover_real_eq_symm] using congrArg (configSpaceRealEquiv n) ht
  have hlift_t₀ : qLift t₀ = configSpaceRealEquiv n (q t₀) := hev_lift.self_of_nhds
  have hq_real : HasDerivAt (fun t ↦ configSpaceRealEquiv n (q t))
      ((S.D (q t₀))⁻¹ *ᵥ p t₀) t₀ := by
    have hq' := hq.congr_of_eventuallyEq hev_lift.symm
    rw [vecGrad_mechHamiltonianLift_snd, hlift_t₀] at hq'
    exact hq'
  let qTilde : ℝ → Fin n → ℝ := fun t ↦ (Mᵀ)⁻¹ *ᵥ configSpaceRealEquiv n (q t)
  let pTilde : ℝ → Fin n → ℝ := fun t ↦ M *ᵥ p t
  have hqT : HasDerivAt qTilde
      (vecGrad (fun p' ↦ mechHamiltonianLift S' (qTilde t₀, p')) (pTilde t₀)) t₀ := by
    have h1 := Lq.hasFDerivAt.comp_hasDerivAt t₀ hq_real
    refine h1.congr_deriv ?_
    rw [vecGrad_mechHamiltonianLift_snd, configCover_real_eq_symm, hD (qTilde t₀)]
    have hq_rec : Mᵀ *ᵥ qTilde t₀ = configSpaceRealEquiv n (q t₀) := by
      simp [qTilde, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT]
    rw [hq_rec]
    change (Mᵀ)⁻¹ *ᵥ ((S.D (q t₀))⁻¹ *ᵥ p t₀) =
      ((Mᵀ)⁻¹ * (S.D (q t₀))⁻¹ * M⁻¹) *ᵥ (M *ᵥ p t₀)
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.mul_one]
  have hpT : HasDerivAt pTilde
      (-vecGrad (fun q' ↦ mechHamiltonianLift S' (q', pTilde t₀)) (qTilde t₀) + S'.B *ᵥ τ t₀)
      t₀ := by
    have h1 := Lp.hasFDerivAt.comp_hasDerivAt t₀ hp
    refine h1.congr_deriv ?_
    have hH_comp : (fun q' ↦ mechHamiltonianLift S' (q', pTilde t₀)) =
        (fun x ↦ mechHamiltonianLift S (x, p t₀)) ∘ LqInv := by
      funext q'
      have hq' : (Mᵀ)⁻¹ *ᵥ (Mᵀ *ᵥ q') = q' := by
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.one_mulVec]
      change mechHamiltonianLift S' (q', M *ᵥ p t₀) = mechHamiltonianLift S (Mᵀ *ᵥ q', p t₀)
      rw [← hH (Mᵀ *ᵥ q') (p t₀), hq']
    have hdiff : DifferentiableAt ℝ (fun x ↦ mechHamiltonianLift S (x, p t₀))
        (LqInv (qTilde t₀)) := by
      have h1 : DifferentiableAt ℝ (mechHamiltonianLift S) (LqInv (qTilde t₀), p t₀) :=
        ((contDiff_mechHamiltonianLift S).differentiable (by simp)).differentiableAt
      exact h1.comp (LqInv (qTilde t₀)) (differentiableAt_id.prodMk (differentiableAt_const _))
    have hfd : fderiv ℝ (fun q' ↦ mechHamiltonianLift S' (q', pTilde t₀)) (qTilde t₀) =
        (fderiv ℝ (fun x ↦ mechHamiltonianLift S (x, p t₀)) (LqInv (qTilde t₀))).comp LqInv := by
      rw [hH_comp]
      exact (hdiff.hasFDerivAt.comp (qTilde t₀) LqInv.hasFDerivAt).fderiv
    have hLqInv : LqInv (qTilde t₀) = qLift t₀ := by
      rw [hlift_t₀]
      change Mᵀ *ᵥ ((Mᵀ)⁻¹ *ᵥ configSpaceRealEquiv n (q t₀)) = configSpaceRealEquiv n (q t₀)
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec]
    have hgrad : M *ᵥ vecGrad (fun x ↦ mechHamiltonianLift S (x, p t₀)) (qLift t₀) =
        vecGrad (fun q' ↦ mechHamiltonianLift S' (q', pTilde t₀)) (qTilde t₀) := by
      ext i
      rw [vecGrad_apply, hfd, ContinuousLinearMap.comp_apply, hLqInv,
        fderiv_apply_eq_dotProduct_vecGrad]
      change (M *ᵥ vecGrad (fun x ↦ mechHamiltonianLift S (x, p t₀)) (qLift t₀)) i =
        dotProduct (vecGrad (fun x ↦ mechHamiltonianLift S (x, p t₀)) (qLift t₀))
          (Mᵀ *ᵥ Pi.single i 1)
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    change M *ᵥ (-vecGrad (fun x ↦ mechHamiltonianLift S (x, p t₀)) (qLift t₀) + S.B *ᵥ τ t₀) = _
    rw [Matrix.mulVec_add, Matrix.mulVec_neg, hgrad, Matrix.mulVec_mulVec, ← hB]
  exact ⟨qTilde, Filter.Eventually.of_forall fun _ ↦ rfl, hqT, hpT⟩

/-- **Theorem 1 (`thm:simply-actuated`)**: For a mechanical system on `ℝ^n` with left
semi-orthogonal input matrix `B` (`Bᵀ B = I_k`) and full-rank left annihilator `B^\perp`,
setting `𝐁 = [B^\perp; Bᵀ]` and `(q̃, p̃) = ((𝐁ᵀ)⁻¹ q, 𝐁 p)` yields:
1. `(q, p) ↦ (q̃, p̃)` is a canonical symplectomorphism preserving all Poisson brackets
   (`[q̃ᵢ, q̃ⱼ] = 0`, `[p̃ᵢ, p̃ⱼ] = 0`, `[p̃ᵢ, q̃ⱼ] = δᵢʲ`);
2. trajectories of the original mechanical system correspond equivalently to trajectories of the
   simply actuated Hamiltonian system (`eq:Hamiltonian_system:simply_actuated`) with
   `M⁻¹(q̃) = (𝐁ᵀ)⁻¹ D⁻¹(𝐁ᵀ q̃) 𝐁⁻¹`, `V(q̃) = P(𝐁ᵀ q̃)`, and input matrix `[0; I_k]`. -/
theorem simply_actuated_canonical_transform {n k : ℕ}
    (S : MechanicalLagrangian n k (fun _ : Fin n ↦ false)) (hB_orth : S.Bᵀ * S.B = 1)
    (B_perp : Matrix (Fin (n - k)) (Fin n) ℝ) (hB_perp_ann : B_perp * S.B = 0)
    (hB_perp_rank : B_perp.rank = n - k) :
    let boldB := boldMatrix S.hk S.B B_perp
    let hUnit := isUnit_boldMatrix S.hk S.B hB_orth B_perp hB_perp_ann hB_perp_rank
    let Φ := canonicalTransformLinearEquiv boldB hUnit
    let symp := canonicalPhaseSymplecticForm n
    (symp.IsSymplectomorphism symp Φ) ∧
    (∀ i j z, symp.poissonBracket (fun w ↦ (Φ w).1 i) (fun w ↦ (Φ w).1 j) z = 0) ∧
    (∀ i j z, symp.poissonBracket (fun w ↦ (Φ w).2 i) (fun w ↦ (Φ w).2 j) z = 0) ∧
    (∀ i j z, symp.poissonBracket (fun w ↦ (Φ w).2 i) (fun w ↦ (Φ w).1 j) z =
      if i = j then 1 else 0) ∧
    (∀ (q : ℝ → ConfigSpace (fun _ : Fin n ↦ false)) (p : ℝ → Fin n → ℝ)
      (τ : ℝ → Fin k → ℝ),
      let qTilde : ℝ → Fin n → ℝ := fun t ↦ (Φ (configSpaceRealEquiv n (q t), p t)).1
      let pTilde : ℝ → Fin n → ℝ := fun t ↦ (Φ (configSpaceRealEquiv n (q t), p t)).2
      (IsMechHamiltonianCurve S q p τ ↔
        IsMechHamiltonianCurve
          (simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank)
          (fun t ↦ (configSpaceRealEquiv n).symm (qTilde t)) pTilde τ) ∧
      (IsMechHamiltonianCurve S q p τ → ∀ t₀ : ℝ,
        HasDerivAt qTilde (simplyActuatedInvInertia S boldB (qTilde t₀) *ᵥ pTilde t₀) t₀ ∧
        HasDerivAt pTilde
          (-(1 / 2 : ℝ) • (fun i ↦
            ((((1 : Matrix (Fin n) (Fin n) ℝ) ⊗ₖ Matrix.replicateRow (Fin 1) (pTilde t₀)) *
              matGrad (simplyActuatedInvInertia S boldB) (qTilde t₀)) *ᵥ
                pTilde t₀) (i, 0)) -
            vecGrad (simplyActuatedPotential S boldB) (qTilde t₀) +
            simplyActuatedInputMatrix S.hk *ᵥ τ t₀) t₀)) := by
  intro boldB hUnit Φ symp
  have hSymp : symp.IsSymplectomorphism symp Φ := isSymplectomorphism_canonicalTransform boldB hUnit
  have hdet : IsUnit boldB.det := (Matrix.isUnit_iff_isUnit_det boldB).mp hUnit
  have hdetT : IsUnit boldBᵀ.det := by simpa [Matrix.det_transpose] using hdet
  refine ⟨hSymp, ?_, ?_, ?_, ?_⟩
  · intro i j z
    exact (isSymplectomorphism_poissonBracket_comp symp hSymp
      (fun w ↦ w.1 i) (fun w ↦ w.1 j) z).trans (poissonBracket_canonical_fst_fst i j (Φ z))
  · intro i j z
    exact (isSymplectomorphism_poissonBracket_comp symp hSymp
      (fun w ↦ w.2 i) (fun w ↦ w.2 j) z).trans (poissonBracket_canonical_snd_snd i j (Φ z))
  · intro i j z
    exact (isSymplectomorphism_poissonBracket_comp symp hSymp
      (fun w ↦ w.2 i) (fun w ↦ w.1 j) z).trans (poissonBracket_canonical_snd_fst i j (Φ z))
  · intro q p τ qTilde pTilde
    set S' := simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank
    have hD_fwd : ∀ q', (S'.D ((configSpaceRealEquiv n).symm q'))⁻¹ =
        (boldBᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm (boldBᵀ *ᵥ q')))⁻¹ * boldB⁻¹ :=
      fun q' ↦ simplyActuatedSystem_D_inv S hB_orth B_perp hB_perp_ann hB_perp_rank q'
    have hH_fwd : ∀ x y, mechHamiltonianLift S' ((boldBᵀ)⁻¹ *ᵥ x, boldB *ᵥ y) =
        mechHamiltonianLift S (x, y) := fun x y ↦ by
      simpa only [mechHamiltonianLift_apply, configCover_real_eq_symm,
        canonicalTransformLinearEquiv_apply] using
        mechHamiltonian_simplyActuatedSystem S hB_orth B_perp hB_perp_ann hB_perp_rank x y
    have hB_fwd : S'.B = boldB * S.B :=
      (boldMatrix_mul_input S.hk S.B hB_orth B_perp hB_perp_ann).symm
    have hiff : IsMechHamiltonianCurve S q p τ ↔
        IsMechHamiltonianCurve S' (fun t ↦ (configSpaceRealEquiv n).symm (qTilde t)) pTilde τ := by
      constructor
      · exact isMechHamiltonianCurve_canonicalTransform_mp S S' boldB hUnit hD_fwd hH_fwd hB_fwd
          q p τ
      · intro hS'
        cases hUnit.nonempty_invertible
        have hUnitInv : IsUnit boldB⁻¹ := isUnit_of_invertible boldB⁻¹
        have hInvT : ((boldB⁻¹)ᵀ)⁻¹ = boldBᵀ := by
          have : Invertible boldBᵀ :=
            (Matrix.isUnit_iff_isUnit_det boldBᵀ).mpr hdetT |>.nonempty_invertible.some
          rw [Matrix.transpose_nonsing_inv, Matrix.inv_inv_of_invertible]
        have hD_bwd : ∀ x, (S.D ((configSpaceRealEquiv n).symm x))⁻¹ =
            ((boldB⁻¹)ᵀ)⁻¹ * (S'.D ((configSpaceRealEquiv n).symm ((boldB⁻¹)ᵀ *ᵥ x)))⁻¹ *
              (boldB⁻¹)⁻¹ := fun x ↦ by
          rw [hInvT, Matrix.inv_inv_of_invertible, Matrix.transpose_nonsing_inv,
            hD_fwd ((boldBᵀ)⁻¹ *ᵥ x), Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT,
            Matrix.one_mulVec]
          calc
            (S.D ((configSpaceRealEquiv n).symm x))⁻¹
                = (boldBᵀ * (boldBᵀ)⁻¹) * (S.D ((configSpaceRealEquiv n).symm x))⁻¹ *
                    (boldB⁻¹ * boldB) := by
                  rw [Matrix.mul_nonsing_inv _ hdetT, Matrix.nonsing_inv_mul _ hdet,
                    Matrix.one_mul, Matrix.mul_one]
            _ = boldBᵀ * ((boldBᵀ)⁻¹ * (S.D ((configSpaceRealEquiv n).symm x))⁻¹ * boldB⁻¹) *
                  boldB := by simp only [Matrix.mul_assoc]
        have hH_bwd : ∀ x y, mechHamiltonianLift S (((boldB⁻¹)ᵀ)⁻¹ *ᵥ x, boldB⁻¹ *ᵥ y) =
            mechHamiltonianLift S' (x, y) := fun x y ↦ by
          rw [hInvT, ← hH_fwd (boldBᵀ *ᵥ x) (boldB⁻¹ *ᵥ y), Matrix.mulVec_mulVec,
            Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetT, Matrix.mul_nonsing_inv _ hdet,
            Matrix.one_mulVec, Matrix.one_mulVec]
        have hB_bwd : S.B = boldB⁻¹ * S'.B := by
          rw [hB_fwd, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]
        have hback := isMechHamiltonianCurve_canonicalTransform_mp S' S boldB⁻¹ hUnitInv
          hD_bwd hH_bwd hB_bwd (fun t ↦ (configSpaceRealEquiv n).symm (qTilde t)) pTilde τ hS'
        have hq_id : (fun t ↦ (configSpaceRealEquiv n).symm
            (((boldB⁻¹)ᵀ)⁻¹ *ᵥ
              configSpaceRealEquiv n ((configSpaceRealEquiv n).symm (qTilde t)))) = q := by
          funext t
          rw [ContinuousLinearEquiv.apply_symm_apply, hInvT]
          change (configSpaceRealEquiv n).symm
            (boldBᵀ *ᵥ ((boldBᵀ)⁻¹ *ᵥ configSpaceRealEquiv n (q t))) = q t
          rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdetT, Matrix.one_mulVec,
            ContinuousLinearEquiv.symm_apply_apply]
        have hp_id : (fun t ↦ boldB⁻¹ *ᵥ pTilde t) = p := by
          funext t
          change boldB⁻¹ *ᵥ (boldB *ᵥ p t) = p t
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
        rwa [hq_id, hp_id] at hback
    refine ⟨hiff, fun hS t₀ ↦ ?_⟩
    obtain ⟨qLift, hcov, hqT, hpT⟩ :=
      (isMechHamiltonianCurve_iff_fullDynamics S' _ _ _).mp (hiff.mp hS) t₀
    have hev_lift : qLift =ᶠ[𝓝 t₀] qTilde := by
      filter_upwards [hcov] with t ht
      exact (configSpaceRealEquiv n).symm.injective ht
    have hS'_D_inv : (fun q' ↦ (S'.D (configCover (fun _ ↦ false) q'))⁻¹) =
        simplyActuatedInvInertia S boldB := funext fun q' ↦
      simplyActuatedSystem_D_inv S hB_orth B_perp hB_perp_ann hB_perp_rank q'
    have hS'_P : S'.P ∘ configCover (fun _ ↦ false) = simplyActuatedPotential S boldB := by
      funext q'; simp [S', boldB, configCover_real_eq_symm]
    refine ⟨?_, ?_⟩
    · have hq1 := hqT.congr_of_eventuallyEq hev_lift.symm
      rwa [simplyActuatedSystem_D_inv S hB_orth B_perp hB_perp_ann hB_perp_rank] at hq1
    · rw [hev_lift.self_of_nhds, hS'_D_inv, hS'_P, simplyActuatedSystem_B] at hpT
      exact hpT

end SimplyActuatedTransform

end Papers.arxiv_2410_08653

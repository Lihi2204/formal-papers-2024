module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01290.PetrovGalerkin
public import TauCeti.Topology.Grassmannian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Grassmannian Descent, Test-Basis Non-Invariance, and TrOOP Symmetries

This module formalizes the manifold symmetries, Grassmannian descent of Non-intrusive
Trajectory-based Optimization of Reduced-Order Models (NiTROM), failure of test-basis `GL_r`
invariance in `Ψ`, and bi-Grassmannian descent of Trajectory-based Optimization for Oblique
Projections (TrOOP) from Sections 2.2 and 2.4 of `manuscript.tex`
(`arXiv:2401.01290v1`, Padovan, Vollmer, and Bodony) under standard Lean axioms.

## Main declarations

- **Grassmannian descent and `Ψ`-non-invariance**:
  `nitromOutput_mul_right`, `nitromCost_mul_right`, `coe_frameSpan_transpose_eq_range_mulVecLin`,
  `frameSpan_transpose_eq_iff_exists_isUnit_mul`, `isUnit_transpose_mul_of_frameSpan_eq`,
  `petrovGalerkinDecoder_eq_of_frameSpan_eq`, `petrovGalerkinProj_eq_of_frameSpan_eq`,
  `nitromOutput_eq_of_frameSpan_eq`, `nitromCost_eq_of_frameSpan_eq`,
  `exists_psi_gl_noninvariance`, `petrovGalerkinDecoder_eq_of_frameSpan_eq_all`,
  `grassmannDecoder`, `grassmannDecoder_frameSpan`, `grassmannNitromOutput`,
  `grassmannNitromCost`, `grassmannNitromCost_frameSpan`, `NiTROMManifold`.
- **TrOOP bi-Grassmannian symmetries and manifold**:
  `isReducedPGTrajectory_mul_left_mul_right`, `nitromOutput_mul_left_mul_right`,
  `nitromCost_mul_left_mul_right`, `troop_biGrassmannian_descent`,
  `petrovGalerkinProj_eq_of_frameSpan_eq_all`, `biGrassmannProj`, `biGrassmannProj_frameSpan`,
  `TrOOPManifold`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{subsec:non_intrusive_models}`, `\eqref{eq:rom_ni}`, `\eqref{eq:opt_problem}`
    (lines 199–235): `nitromOutput_mul_right`, `nitromCost_mul_right`, Grassmannian descent on
    `TauCeti.finiteGrassmannian`, `exists_psi_gl_noninvariance`, `grassmannDecoder`,
    `grassmannNitromOutput`, `grassmannNitromCost`, `NiTROMManifold`.
  - `\label{subsec:connection}`, `\eqref{eq:opt_problem_troop}` (lines 338–351):
    `isReducedPGTrajectory_mul_left_mul_right`, `nitromOutput_mul_left_mul_right`,
    `nitromCost_mul_left_mul_right`, `troop_biGrassmannian_descent`, `biGrassmannProj`,
    `TrOOPManifold`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_01290

section SymmetriesAndCounterexample

private lemma hasDerivAt_mulVec {α β : Type*} [Fintype α] (A : Matrix β α ℝ)
    {g : ℝ → α → ℝ} {v : α → ℝ} {t : ℝ} (hg : HasDerivAt g v t) :
    HasDerivAt (fun s ↦ A *ᵥ g s) (A *ᵥ v) t := by
  rw [hasDerivAt_pi] at hg ⊢
  exact fun i ↦ by
    simpa only [Matrix.mulVec, dotProduct] using
      HasDerivAt.fun_sum fun j _ ↦ (hg j).const_mul (A i j)

/-- Right `GL_r` basis-change invariance of `nitromOutput` in `Φ`. -/
theorem nitromOutput_mul_right {n r p : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} {R : Matrix r r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R)
    (h : (n → ℝ) → (p → ℝ)) (zHat : ℝ → r → ℝ) :
    nitromOutput (Φ * R) Ψ h zHat = nitromOutput Φ Ψ h zHat := by
  ext t i; rw [nitromOutput_apply, nitromOutput_apply, petrovGalerkinDecoder_mul_right hM hR]

/-- Right `GL_r` basis-change invariance of `nitromCost` in `Φ`. -/
theorem nitromCost_mul_right {n r p : Type*} [Fintype n] [Fintype r] [Fintype p] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} {R : Matrix r r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R)
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) :
    nitromCost (Φ * R) Ψ h y zHat times = nitromCost Φ Ψ h y zHat times := by
  rw [nitromCost_def, nitromCost_def, nitromOutput_mul_right hM hR]

/-- `TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩` coincides with `LinearMap.range Φ.mulVecLin`. -/
theorem coe_frameSpan_transpose_eq_range_mulVecLin {n r : ℕ} (Φ : Matrix (Fin n) (Fin r) ℝ)
    (hΦ : LinearIndependent ℝ Φᵀ) :
    (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩ : Submodule ℝ (Fin n → ℝ)) =
      LinearMap.range Φ.mulVecLin := by
  rw [TauCeti.finiteGrassmannian.coe_frameSpan]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, by rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one]; rfl⟩
  · rintro _ ⟨c, rfl⟩
    have hsum : Φ.mulVecLin c = ∑ j : Fin r, c j • Φᵀ j := by
      ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (c j) (Submodule.subset_span ⟨j, rfl⟩)

/-- Two full-column-rank matrices `Φ₁, Φ₂ : Matrix (Fin n) (Fin r) ℝ` span the same point in
`TauCeti.finiteGrassmannian ℝ r n` if and only if `Φ₂ = Φ₁ * R` for some invertible `R`. -/
theorem frameSpan_transpose_eq_iff_exists_isUnit_mul {n r : ℕ}
    {Φ₁ Φ₂ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ) :
    TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ =
      TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ ↔
      ∃ R : Matrix (Fin r) (Fin r) ℝ, IsUnit R ∧ Φ₂ = Φ₁ * R := by
  rw [TauCeti.finiteGrassmannian.frameSpan_eq_frameSpan_iff, MulAction.mem_orbit_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨A, hA⟩
    have hval := congrArg Subtype.val hA
    rw [TauCeti.finiteFullRankFrame.coe_smul] at hval
    have hRunit : IsUnit (A : Matrix (Fin r) (Fin r) ℝ)ᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp A.isUnit
    refine ⟨(A : Matrix (Fin r) (Fin r) ℝ)ᵀ, hRunit, Matrix.ext fun i j ↦ ?_⟩
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.transpose_apply,
      Matrix.mul_apply, mul_comm] using (congr_fun (congr_fun hval j) i).symm
  · rintro ⟨R, hR, rfl⟩
    have hRT : IsUnit Rᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hR
    refine ⟨hRT.unit, Subtype.ext ?_⟩
    rw [TauCeti.finiteFullRankFrame.coe_smul]
    ext j i; simp [Matrix.mul_apply, mul_comm]

/-- Grassmannian descent of oblique pair invertibility on `TauCeti.finiteGrassmannian ℝ r n`. -/
theorem isUnit_transpose_mul_of_frameSpan_eq {n r : ℕ}
    {V : TauCeti.finiteGrassmannian ℝ r n} {Φ₁ Φ₂ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hV₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ = V)
    (hV₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ = V) (hM₁ : IsUnit (Ψᵀ * Φ₁)) :
    IsUnit (Ψᵀ * Φ₂) := by
  obtain ⟨R, hR, rfl⟩ :=
    (frameSpan_transpose_eq_iff_exists_isUnit_mul hΦ₁ hΦ₂).mp (hV₁.trans hV₂.symm)
  exact isUnit_transpose_mul_mul_right hM₁ hR

/-- Grassmannian descent of `petrovGalerkinDecoder` on `TauCeti.finiteGrassmannian ℝ r n`. -/
theorem petrovGalerkinDecoder_eq_of_frameSpan_eq {n r : ℕ}
    {V : TauCeti.finiteGrassmannian ℝ r n} {Φ₁ Φ₂ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hV₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ = V)
    (hV₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ = V) (hM₁ : IsUnit (Ψᵀ * Φ₁)) :
    petrovGalerkinDecoder Φ₁ Ψ = petrovGalerkinDecoder Φ₂ Ψ := by
  obtain ⟨R, hR, rfl⟩ :=
    (frameSpan_transpose_eq_iff_exists_isUnit_mul hΦ₁ hΦ₂).mp (hV₁.trans hV₂.symm)
  exact (petrovGalerkinDecoder_mul_right hM₁ hR).symm

/-- Grassmannian descent of `petrovGalerkinProj` on `TauCeti.finiteGrassmannian ℝ r n`. -/
theorem petrovGalerkinProj_eq_of_frameSpan_eq {n r : ℕ}
    {V : TauCeti.finiteGrassmannian ℝ r n} {Φ₁ Φ₂ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hV₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ = V)
    (hV₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ = V) (hM₁ : IsUnit (Ψᵀ * Φ₁)) :
    petrovGalerkinProj Φ₁ Ψ = petrovGalerkinProj Φ₂ Ψ := by
  rw [petrovGalerkinProj_def, petrovGalerkinProj_def,
    petrovGalerkinDecoder_eq_of_frameSpan_eq hΦ₁ hΦ₂ hV₁ hV₂ hM₁]

/-- Grassmannian descent of `nitromOutput` on `TauCeti.finiteGrassmannian ℝ r n`. -/
theorem nitromOutput_eq_of_frameSpan_eq {n r : ℕ} {p : Type*}
    {V : TauCeti.finiteGrassmannian ℝ r n} {Φ₁ Φ₂ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hV₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ = V)
    (hV₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ = V) (hM₁ : IsUnit (Ψᵀ * Φ₁))
    (h : (Fin n → ℝ) → (p → ℝ)) (zHat : ℝ → Fin r → ℝ) :
    nitromOutput Φ₁ Ψ h zHat = nitromOutput Φ₂ Ψ h zHat := by
  obtain ⟨R, hR, rfl⟩ :=
    (frameSpan_transpose_eq_iff_exists_isUnit_mul hΦ₁ hΦ₂).mp (hV₁.trans hV₂.symm)
  exact (nitromOutput_mul_right hM₁ hR h zHat).symm

/-- Grassmannian descent of `nitromCost` on `TauCeti.finiteGrassmannian ℝ r n`. -/
theorem nitromCost_eq_of_frameSpan_eq {n r : ℕ} {p : Type*} [Fintype p]
    {V : TauCeti.finiteGrassmannian ℝ r n} {Φ₁ Φ₂ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hV₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ = V)
    (hV₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ = V) (hM₁ : IsUnit (Ψᵀ * Φ₁))
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) :
    nitromCost Φ₁ Ψ h y zHat times = nitromCost Φ₂ Ψ h y zHat times := by
  obtain ⟨R, hR, rfl⟩ :=
    (frameSpan_transpose_eq_iff_exists_isUnit_mul hΦ₁ hΦ₂).mp (hV₁.trans hV₂.symm)
  exact (nitromCost_mul_right hM₁ hR h y zHat times).symm

/-- Explicit disproof of `GL_r` invariance in `Ψ` on `Fin 2` (`n = 2, r = 1`): there exist Stiefel
matrices `Φ, Ψ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1)` with `IsUnit (Ψᵀ * Φ)`, an invertible `S`,
smooth reduced dynamics `fr`, linear output `C`, input `u`, initial state `x₀`, and NiTROM
trajectories `zHat`, `zHatS` on `[0, 1]` whose decoded outputs at `t = 1` differ. -/
theorem exists_psi_gl_noninvariance :
    ∃ (Φ Ψ : Matrix (Fin 2) (Fin 1) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ)
      (fr : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ)) (C : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ))
      (u : ℝ → Fin 1 → ℝ) (x₀ : Fin 2 → ℝ) (zHat zHatS : ℝ → Fin 1 → ℝ),
      Φ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      Ψ ∈ Matrix.stiefelMatrixSet (Fin 2) (Fin 1) ∧
      IsUnit (Ψᵀ * Φ) ∧ IsUnit S ∧ ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry fr) ∧
      IsNiTROMTrajectory Ψ fr zHat u x₀ 0 1 ∧
      IsNiTROMTrajectory (Ψ * S) fr zHatS u x₀ 0 1 ∧
      nitromOutput Φ (Ψ * S) (⇑C) zHatS 1 ≠ nitromOutput Φ Ψ (⇑C) zHat 1 := by
  let Φ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  let Ψ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then (3 : ℝ) / 5 else 4 / 5
  let S : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 2
  let fr : (Fin 1 → ℝ) → (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ _ ↦ 1
  let C : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ) :=
    { toFun := fun x _ ↦ x 0 + x 1
      map_add' := fun x y ↦ by ext _; simp [add_add_add_comm]
      map_smul' := fun c x ↦ by ext _; simp [mul_add] }
  let u : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let x₀ : Fin 2 → ℝ := fun i ↦ if i = 0 then 5 else 0
  let zHat : ℝ → Fin 1 → ℝ := fun t _ ↦ 3 + t
  let zHatS : ℝ → Fin 1 → ℝ := fun t _ ↦ 6 + t
  refine ⟨Φ, Ψ, S, fr, C, u, x₀, zHat, zHatS, ?_, ?_, ?_, ?_, contDiff_const, ?_, ?_, ?_⟩
  · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Φ, Matrix.mul_apply]
  · rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff]
    ext i j; fin_cases i; fin_cases j; simp [Ψ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]
    simp [Φ, Ψ, Matrix.mul_apply, Function.swap]
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_one]; simp [S]
  · rw [isNiTROMTrajectory_def]
    refine ⟨by ext i; fin_cases i; simp [zHat, Ψ, x₀, Matrix.mulVec, dotProduct],
      fun t _ ↦ hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id t).const_add 3⟩
  · rw [isNiTROMTrajectory_def]
    refine ⟨?_, fun t _ ↦ hasDerivAt_pi.mpr fun _ ↦ (hasDerivAt_id t).const_add 6⟩
    ext i; fin_cases i
    simp [zHatS, Ψ, S, x₀, Matrix.mulVec, dotProduct, Matrix.mul_apply]; norm_num
  · intro heq
    have h0 := congr_fun heq 0
    simp [nitromOutput_apply, C, petrovGalerkinDecoder_def, Matrix.mulVec, dotProduct,
      Matrix.mul_apply, Φ, Ψ, S, zHat, zHatS, Function.swap] at h0
    norm_num at h0

/-- TrOOP bi-`GL_r` invariance of reduced Petrov–Galerkin trajectories under `zHat ↦ Sᵀ *ᵥ zHat`. -/
theorem isReducedPGTrajectory_mul_left_mul_right {n r m : Type*} [Fintype n] [Fintype r]
    [DecidableEq r] {Φ Ψ : Matrix n r ℝ} {R S : Matrix r r ℝ}
    {f : (n → ℝ) → (m → ℝ) → (n → ℝ)} {zHat : ℝ → r → ℝ} {u : ℝ → m → ℝ} {x₀ : n → ℝ} {t₀ T : ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R) (hS : IsUnit S)
    (hz : IsReducedPGTrajectory Φ Ψ f zHat u x₀ t₀ T) :
    IsReducedPGTrajectory (Φ * R) (Ψ * S) f (fun t ↦ Sᵀ *ᵥ zHat t) u x₀ t₀ T := by
  rcases (isReducedPGTrajectory_def _ _ _ _ _ _ _ _).mp hz with ⟨hz0, hzderiv⟩
  have hMS : IsUnit ((Ψ * S)ᵀ * Φ) := by
    have hST : IsUnit Sᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hS
    rw [Matrix.transpose_mul, Matrix.mul_assoc]; exact hST.mul hM
  have hSTdet : IsUnit Sᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hS
  have hdec : ∀ t : ℝ, petrovGalerkinDecoder (Φ * R) (Ψ * S) *ᵥ (Sᵀ *ᵥ zHat t) =
      petrovGalerkinDecoder Φ Ψ *ᵥ zHat t := fun t ↦ by
    rw [petrovGalerkinDecoder_mul_right hMS hR,
      petrovGalerkinDecoder_mul_psi_right hM hS, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hSTdet, Matrix.mul_one]
  rw [isReducedPGTrajectory_def]
  refine ⟨by rw [hz0, Matrix.mulVec_mulVec, ← Matrix.transpose_mul], fun t ht ↦ ?_⟩
  have h1 := hasDerivAt_mulVec Sᵀ (hzderiv t ht)
  rwa [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, ← hdec t] at h1

/-- TrOOP bi-`GL_r` invariance of `nitromOutput` under `zHat ↦ Sᵀ *ᵥ zHat`. -/
theorem nitromOutput_mul_left_mul_right {n r p : Type*} [Fintype n] [Fintype r] [DecidableEq r]
    {Φ Ψ : Matrix n r ℝ} {R S : Matrix r r ℝ} (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R)
    (hS : IsUnit S) (h : (n → ℝ) → (p → ℝ)) (zHat : ℝ → r → ℝ) :
    nitromOutput (Φ * R) (Ψ * S) h (fun t ↦ Sᵀ *ᵥ zHat t) = nitromOutput Φ Ψ h zHat := by
  have hMS : IsUnit ((Ψ * S)ᵀ * Φ) := by
    have hST : IsUnit Sᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact (Matrix.isUnit_iff_isUnit_det _).mp hS
    rw [Matrix.transpose_mul, Matrix.mul_assoc]; exact hST.mul hM
  have hSTdet : IsUnit Sᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det _).mp hS
  ext t i
  rw [nitromOutput_apply, nitromOutput_apply, petrovGalerkinDecoder_mul_right hMS hR,
    petrovGalerkinDecoder_mul_psi_right hM hS, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hSTdet, Matrix.mul_one]

/-- TrOOP bi-`GL_r` invariance of `nitromCost` under `zHat ↦ Sᵀ *ᵥ zHat`. -/
theorem nitromCost_mul_left_mul_right {n r p : Type*} [Fintype n] [Fintype r] [Fintype p]
    [DecidableEq r] {Φ Ψ : Matrix n r ℝ} {R S : Matrix r r ℝ}
    (hM : IsUnit (Ψᵀ * Φ)) (hR : IsUnit R) (hS : IsUnit S)
    (h : (n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → r → ℝ) {N : ℕ} (times : Fin N → ℝ) :
    nitromCost (Φ * R) (Ψ * S) h y (fun t ↦ Sᵀ *ᵥ zHat t) times =
      nitromCost Φ Ψ h y zHat times := by
  rw [nitromCost_def, nitromCost_def, nitromOutput_mul_left_mul_right hM hR hS h zHat]

/-- TrOOP bi-Grassmannian descent on `TauCeti.finiteGrassmannian ℝ r n ×
TauCeti.finiteGrassmannian ℝ r n`. -/
theorem troop_biGrassmannian_descent {n r : ℕ} {m p : Type*} [Fintype p]
    {V W : TauCeti.finiteGrassmannian ℝ r n} {Φ₁ Φ₂ Ψ₁ Ψ₂ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hΨ₁ : LinearIndependent ℝ Ψ₁ᵀ) (hΨ₂ : LinearIndependent ℝ Ψ₂ᵀ)
    (hV₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ = V)
    (hV₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩ = V)
    (hW₁ : TauCeti.finiteGrassmannian.frameSpan ⟨Ψ₁ᵀ, hΨ₁⟩ = W)
    (hW₂ : TauCeti.finiteGrassmannian.frameSpan ⟨Ψ₂ᵀ, hΨ₂⟩ = W)
    (hM₁ : IsUnit (Ψ₁ᵀ * Φ₁))
    {f : (Fin n → ℝ) → (m → ℝ) → (Fin n → ℝ)} {h : (Fin n → ℝ) → (p → ℝ)}
    {y : ℝ → p → ℝ} {zHat₁ : ℝ → Fin r → ℝ} {u : ℝ → m → ℝ} {x₀ : Fin n → ℝ} {t₀ T : ℝ}
    {N : ℕ} (times : Fin N → ℝ) (hz₁ : IsReducedPGTrajectory Φ₁ Ψ₁ f zHat₁ u x₀ t₀ T) :
    IsUnit (Ψ₂ᵀ * Φ₂) ∧ petrovGalerkinProj Φ₁ Ψ₁ = petrovGalerkinProj Φ₂ Ψ₂ ∧
      ∃ zHat₂ : ℝ → Fin r → ℝ, IsReducedPGTrajectory Φ₂ Ψ₂ f zHat₂ u x₀ t₀ T ∧
        nitromOutput Φ₂ Ψ₂ h zHat₂ = nitromOutput Φ₁ Ψ₁ h zHat₁ ∧
        nitromCost Φ₂ Ψ₂ h y zHat₂ times = nitromCost Φ₁ Ψ₁ h y zHat₁ times := by
  obtain ⟨R, hR, rfl⟩ :=
    (frameSpan_transpose_eq_iff_exists_isUnit_mul hΦ₁ hΦ₂).mp (hV₁.trans hV₂.symm)
  obtain ⟨S, hS, rfl⟩ :=
    (frameSpan_transpose_eq_iff_exists_isUnit_mul hΨ₁ hΨ₂).mp (hW₁.trans hW₂.symm)
  exact ⟨isUnit_transpose_mul_mul_left_mul_right hM₁ hR hS,
    (petrovGalerkinProj_mul_left_mul_right hM₁ hR hS).symm, fun t ↦ Sᵀ *ᵥ zHat₁ t,
    isReducedPGTrajectory_mul_left_mul_right hM₁ hR hS hz₁,
    nitromOutput_mul_left_mul_right hM₁ hR hS h zHat₁,
    nitromCost_mul_left_mul_right hM₁ hR hS h y zHat₁ times⟩

/-- Unconditional Grassmannian descent of `petrovGalerkinDecoder` on
`TauCeti.finiteGrassmannian ℝ r n`: any two full-column-rank matrices `Φ₁, Φ₂` spanning the same
subspace induce the exact same oblique decoder `petrovGalerkinDecoder Φ₁ Ψ =
petrovGalerkinDecoder Φ₂ Ψ` for every `Ψ`, without assuming `IsUnit (Ψᵀ * Φ₁)`. -/
theorem petrovGalerkinDecoder_eq_of_frameSpan_eq_all {n r : ℕ}
    {Φ₁ Φ₂ Ψ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hspan : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ =
      TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩) :
    petrovGalerkinDecoder Φ₁ Ψ = petrovGalerkinDecoder Φ₂ Ψ := by
  by_cases hM₁ : IsUnit (Ψᵀ * Φ₁)
  · exact petrovGalerkinDecoder_eq_of_frameSpan_eq hΦ₁ hΦ₂ rfl hspan.symm hM₁
  · have hM₂ : ¬ IsUnit (Ψᵀ * Φ₂) := fun h₂ ↦
      hM₁ (isUnit_transpose_mul_of_frameSpan_eq hΦ₂ hΦ₁ rfl hspan h₂)
    have hdet₁ : ¬ IsUnit (Ψᵀ * Φ₁).det := mt (Matrix.isUnit_iff_isUnit_det _).mpr hM₁
    have hdet₂ : ¬ IsUnit (Ψᵀ * Φ₂).det := mt (Matrix.isUnit_iff_isUnit_det _).mpr hM₂
    rw [petrovGalerkinDecoder_def, petrovGalerkinDecoder_def,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet₁, Matrix.nonsing_inv_apply_not_isUnit _ hdet₂,
      Matrix.mul_zero, Matrix.mul_zero]

/-- Subspace-level Petrov–Galerkin oblique decoder descending `petrovGalerkinDecoder` directly to
`(V, Ψ) ∈ TauCeti.finiteGrassmannian ℝ r n × Matrix (Fin n) (Fin r) ℝ`. -/
noncomputable def grassmannDecoder {n r : ℕ} (V : TauCeti.finiteGrassmannian ℝ r n)
    (Ψ : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ :=
  petrovGalerkinDecoder (TauCeti.finiteGrassmannian.frameSpan_surjective V).choose.1ᵀ Ψ

/-- Definitional expansion of `grassmannDecoder`. -/
theorem grassmannDecoder_def {n r : ℕ} (V : TauCeti.finiteGrassmannian ℝ r n)
    (Ψ : Matrix (Fin n) (Fin r) ℝ) :
    grassmannDecoder V Ψ = petrovGalerkinDecoder
      (TauCeti.finiteGrassmannian.frameSpan_surjective V).choose.1ᵀ Ψ := by rfl

@[simp, grind =] theorem grassmannDecoder_frameSpan {n r : ℕ}
    (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) (hΦ : LinearIndependent ℝ Φᵀ) :
    grassmannDecoder (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩) Ψ =
      petrovGalerkinDecoder Φ Ψ := by
  have hsurj := TauCeti.finiteGrassmannian.frameSpan_surjective
    (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩)
  exact petrovGalerkinDecoder_eq_of_frameSpan_eq_all hsurj.choose.2 hΦ hsurj.choose_spec

@[simp, grind =] theorem grassmannDecoder_zero_right {n r : ℕ}
    (V : TauCeti.finiteGrassmannian ℝ r n) :
    grassmannDecoder V (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := by
  rw [grassmannDecoder_def, petrovGalerkinDecoder_zero_right]

/-- Manifold-descended NiTROM output trajectory `t ↦ h (grassmannDecoder V Ψ *ᵥ zHat t)` evaluated
directly at a trial subspace `V : TauCeti.finiteGrassmannian ℝ r n`. -/
noncomputable def grassmannNitromOutput {n r : ℕ} {p : Type*}
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (zHat : ℝ → Fin r → ℝ) (t : ℝ) : p → ℝ :=
  h (grassmannDecoder V Ψ *ᵥ zHat t)

/-- Definitional expansion of `grassmannNitromOutput`. -/
theorem grassmannNitromOutput_def {n r : ℕ} {p : Type*}
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (zHat : ℝ → Fin r → ℝ) :
    grassmannNitromOutput V Ψ h zHat = fun t ↦ h (grassmannDecoder V Ψ *ᵥ zHat t) := by rfl

@[simp, grind =] theorem grassmannNitromOutput_apply {n r : ℕ} {p : Type*}
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (zHat : ℝ → Fin r → ℝ) (t : ℝ) :
    grassmannNitromOutput V Ψ h zHat t = h (grassmannDecoder V Ψ *ᵥ zHat t) := by rfl

/-- Evaluating `grassmannNitromOutput` on the subspace spanned by a full-column-rank matrix `Φ`
recovers `nitromOutput Φ Ψ h zHat` unconditionally. -/
theorem grassmannNitromOutput_frameSpan {n r : ℕ} {p : Type*}
    (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) (hΦ : LinearIndependent ℝ Φᵀ)
    (h : (Fin n → ℝ) → (p → ℝ)) (zHat : ℝ → Fin r → ℝ) :
    grassmannNitromOutput (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩) Ψ h zHat =
      nitromOutput Φ Ψ h zHat := by
  ext t i; rw [grassmannNitromOutput_apply, grassmannDecoder_frameSpan, nitromOutput_apply]

/-- Manifold-descended NiTROM sampled squared Euclidean output-error cost parameterized directly on
`V : TauCeti.finiteGrassmannian ℝ r n`. -/
noncomputable def grassmannNitromCost {n r : ℕ} {p : Type*} [Fintype p]
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) : ℝ :=
  ∑ i : Fin N, dotProduct (y (times i) - grassmannNitromOutput V Ψ h zHat (times i))
    (y (times i) - grassmannNitromOutput V Ψ h zHat (times i))

/-- Definitional expansion of `grassmannNitromCost`. -/
theorem grassmannNitromCost_def {n r : ℕ} {p : Type*} [Fintype p]
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) :
    grassmannNitromCost V Ψ h y zHat times = ∑ i : Fin N,
      dotProduct (y (times i) - grassmannNitromOutput V Ψ h zHat (times i))
        (y (times i) - grassmannNitromOutput V Ψ h zHat (times i)) := by rfl

@[simp, grind =] theorem grassmannNitromCost_zero_samples {n r : ℕ} {p : Type*} [Fintype p]
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    (times : Fin 0 → ℝ) : grassmannNitromCost V Ψ h y zHat times = 0 := by
  rw [grassmannNitromCost_def, Finset.univ_eq_empty, Finset.sum_empty]

@[simp, grind =] theorem grassmannNitromCost_frameSpan {n r : ℕ} {p : Type*} [Fintype p]
    (Φ Ψ : Matrix (Fin n) (Fin r) ℝ) (hΦ : LinearIndependent ℝ Φᵀ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) :
    grassmannNitromCost (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩) Ψ h y zHat times =
      nitromCost Φ Ψ h y zHat times := by
  rw [grassmannNitromCost_def, grassmannNitromOutput_frameSpan, nitromCost_def]

/-- Nonnegativity of `grassmannNitromCost`. -/
theorem grassmannNitromCost_nonneg {n r : ℕ} {p : Type*} [Fintype p]
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) : 0 ≤ grassmannNitromCost V Ψ h y zHat times := by
  rw [grassmannNitromCost_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- `grassmannNitromCost` equals the sum of squared Euclidean $\ell_2$ output errors on
`EuclideanSpace ℝ p`. -/
theorem grassmannNitromCost_eq_sum_norm_toLp_sq {n r : ℕ} {p : Type*} [Fintype p]
    (V : TauCeti.finiteGrassmannian ℝ r n) (Ψ : Matrix (Fin n) (Fin r) ℝ)
    (h : (Fin n → ℝ) → (p → ℝ)) (y : ℝ → p → ℝ) (zHat : ℝ → Fin r → ℝ)
    {N : ℕ} (times : Fin N → ℝ) :
    grassmannNitromCost V Ψ h y zHat times = ∑ i : Fin N,
      ‖(WithLp.toLp 2 (y (times i) - grassmannNitromOutput V Ψ h zHat (times i)) :
        EuclideanSpace ℝ p)‖ ^ 2 := by
  rw [grassmannNitromCost_def]
  exact Finset.sum_congr rfl fun _ _ ↦ dotProduct_self_eq_norm_toLp_sq _

/-- The product optimization domain
$\mathcal{M} = \mathcal{G}_{n,r} \times S_{n,r} \times \mathbb{R}^{r \times r} \times
\mathbb{R}^{r \times r \times r} \times \mathbb{R}^{r \times m}$ of quadratic-linear NiTROM. -/
@[expose] def NiTROMManifold (n r m : ℕ) : Type :=
  TauCeti.finiteGrassmannian ℝ r n × Matrix.stiefelMatrixSet (Fin n) (Fin r) ×
    Matrix (Fin r) (Fin r) ℝ × (Fin r → Fin r → Fin r → ℝ) × Matrix (Fin r) (Fin m) ℝ

/-- Definitional expansion of `NiTROMManifold`. -/
theorem niTROMManifold_def (n r m : ℕ) :
    NiTROMManifold n r m =
      (TauCeti.finiteGrassmannian ℝ r n × Matrix.stiefelMatrixSet (Fin n) (Fin r) ×
        Matrix (Fin r) (Fin r) ℝ × (Fin r → Fin r → Fin r → ℝ) × Matrix (Fin r) (Fin m) ℝ) := by
  rfl

/-- Unconditional bi-Grassmannian descent of `petrovGalerkinProj` on
`TauCeti.finiteGrassmannian ℝ r n × TauCeti.finiteGrassmannian ℝ r n`: any two pairs of
full-column-rank matrices `(Φ₁, Ψ₁)` and `(Φ₂, Ψ₂)` spanning the same subspace pair induce
identical oblique projectors `petrovGalerkinProj Φ₁ Ψ₁ = petrovGalerkinProj Φ₂ Ψ₂`, without
assuming `IsUnit (Ψ₁ᵀ * Φ₁)`. -/
theorem petrovGalerkinProj_eq_of_frameSpan_eq_all {n r : ℕ}
    {Φ₁ Φ₂ Ψ₁ Ψ₂ : Matrix (Fin n) (Fin r) ℝ}
    (hΦ₁ : LinearIndependent ℝ Φ₁ᵀ) (hΦ₂ : LinearIndependent ℝ Φ₂ᵀ)
    (hΨ₁ : LinearIndependent ℝ Ψ₁ᵀ) (hΨ₂ : LinearIndependent ℝ Ψ₂ᵀ)
    (hspanΦ : TauCeti.finiteGrassmannian.frameSpan ⟨Φ₁ᵀ, hΦ₁⟩ =
      TauCeti.finiteGrassmannian.frameSpan ⟨Φ₂ᵀ, hΦ₂⟩)
    (hspanΨ : TauCeti.finiteGrassmannian.frameSpan ⟨Ψ₁ᵀ, hΨ₁⟩ =
      TauCeti.finiteGrassmannian.frameSpan ⟨Ψ₂ᵀ, hΨ₂⟩) :
    petrovGalerkinProj Φ₁ Ψ₁ = petrovGalerkinProj Φ₂ Ψ₂ := by
  obtain ⟨R, hR, rfl⟩ := (frameSpan_transpose_eq_iff_exists_isUnit_mul hΦ₁ hΦ₂).mp hspanΦ
  obtain ⟨S, hS, rfl⟩ := (frameSpan_transpose_eq_iff_exists_isUnit_mul hΨ₁ hΨ₂).mp hspanΨ
  by_cases hM₁ : IsUnit (Ψ₁ᵀ * Φ₁)
  · exact (petrovGalerkinProj_mul_left_mul_right hM₁ hR hS).symm
  · have hdet₁ : ¬ IsUnit (Ψ₁ᵀ * Φ₁).det := mt (Matrix.isUnit_iff_isUnit_det _).mpr hM₁
    have hdet₂ : ¬ IsUnit ((Ψ₁ * S)ᵀ * (Φ₁ * R)).det := by
      have heq : ((Ψ₁ * S)ᵀ * (Φ₁ * R)).det = S.det * (Ψ₁ᵀ * Φ₁).det * R.det := by
        rw [Matrix.transpose_mul, Matrix.mul_assoc Sᵀ Ψ₁ᵀ (Φ₁ * R),
          ← Matrix.mul_assoc Ψ₁ᵀ Φ₁ R, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
          mul_assoc]
      rw [heq]
      exact fun hu ↦ hdet₁ (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu))
    rw [petrovGalerkinProj_eq_mul, petrovGalerkinProj_eq_mul,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet₁, Matrix.nonsing_inv_apply_not_isUnit _ hdet₂,
      Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.zero_mul]

/-- Bi-Grassmannian Petrov–Galerkin oblique projection operator descending `petrovGalerkinProj`
directly to `(V, W) ∈ TauCeti.finiteGrassmannian ℝ r n × TauCeti.finiteGrassmannian ℝ r n`. -/
noncomputable def biGrassmannProj {n r : ℕ}
    (V W : TauCeti.finiteGrassmannian ℝ r n) : Matrix (Fin n) (Fin n) ℝ :=
  petrovGalerkinProj
    (TauCeti.finiteGrassmannian.frameSpan_surjective V).choose.1ᵀ
    (TauCeti.finiteGrassmannian.frameSpan_surjective W).choose.1ᵀ

/-- Definitional expansion of `biGrassmannProj`. -/
theorem biGrassmannProj_def {n r : ℕ} (V W : TauCeti.finiteGrassmannian ℝ r n) :
    biGrassmannProj V W = petrovGalerkinProj
      (TauCeti.finiteGrassmannian.frameSpan_surjective V).choose.1ᵀ
      (TauCeti.finiteGrassmannian.frameSpan_surjective W).choose.1ᵀ := by rfl

@[simp, grind =] theorem biGrassmannProj_frameSpan {n r : ℕ}
    (Φ Ψ : Matrix (Fin n) (Fin r) ℝ)
    (hΦ : LinearIndependent ℝ Φᵀ) (hΨ : LinearIndependent ℝ Ψᵀ) :
    biGrassmannProj (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩)
        (TauCeti.finiteGrassmannian.frameSpan ⟨Ψᵀ, hΨ⟩) =
      petrovGalerkinProj Φ Ψ := by
  have hV := TauCeti.finiteGrassmannian.frameSpan_surjective
    (TauCeti.finiteGrassmannian.frameSpan ⟨Φᵀ, hΦ⟩)
  have hW := TauCeti.finiteGrassmannian.frameSpan_surjective
    (TauCeti.finiteGrassmannian.frameSpan ⟨Ψᵀ, hΨ⟩)
  exact petrovGalerkinProj_eq_of_frameSpan_eq_all hV.choose.2 hΦ hW.choose.2 hΨ
    hV.choose_spec hW.choose_spec

/-- The bi-Grassmannian product optimization domain
$\mathcal{M}_{\mathrm{TrOOP}} = \mathcal{G}_{n,r} \times \mathcal{G}_{n,r}$ of Trajectory-based
Optimization for Oblique Projections (TrOOP). -/
@[expose] def TrOOPManifold (n r : ℕ) : Type :=
  TauCeti.finiteGrassmannian ℝ r n × TauCeti.finiteGrassmannian ℝ r n

/-- Definitional expansion of `TrOOPManifold`. -/
theorem trOOPManifold_def (n r : ℕ) :
    TrOOPManifold n r = (TauCeti.finiteGrassmannian ℝ r n × TauCeti.finiteGrassmannian ℝ r n) := by
  rfl

end SymmetriesAndCounterexample

end Papers.arxiv_2401_01290

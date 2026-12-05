module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniele Bielli, Christian Ferko, Liam
   Smith, Gabriele Tartaglino-Mazzucchelli, "T-Duality and $T \overline{T}$-like Deformations of
   Sigma Models", arXiv:2407.11636 (v2), https://arxiv.org/abs/2407.11636. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.MatrixLieFlow
public import Papers.arxiv_2407_11636.CanonicalTransform
public import TauCeti.Geometry.Symplectic.Cotangent.GeneratingFunction.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic
public import TauCeti.Geometry.Symplectic.SymplecticTransport

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Lax Monodromy Conservation and Symplectomorphism Charge Transfer

Formalization of the Section V integrability conclusions of Bielli, Ferko, Smith, and
Tartaglino-Mazzucchelli (`arXiv:2407.11636v2`,
`arxiv_v2.tex:982-984, 1039-1047`), verified under standard Lean
axioms:

1. **Zero-curvature Lax monodromy conservation**: identification of the spatial transport matrix
   with `Matrix.leftInvariantFlow`, commutator evolution `∂_τ T = [T, L_τ(a)]` under periodic
   boundary conditions, and isospectral conservation of all trace powers `tr(T^k)`.
2. **Symplectomorphism Poisson-bracket preservation and involutive-charge transfer**: preservation
   of Hamiltonian vector fields and `TauCeti.SymplecticForm.poissonBracket` under linear and
   nonlinear symplectomorphisms, transfer of infinite families of conserved involutive charges,
   local Poisson-bracket transfer for Type-1 generating functions `TauCeti.cotangentGeneratedMap`,
   and concrete non-degenerate witnesses on `SO(3)` and `Fin 3 → ℝ`.
-/

public section
noncomputable section

open Filter Set Topology
open scoped Matrix

namespace Papers.arxiv_2407_11636

/-! ### 1. Zero-Curvature Lax Monodromy Conservation (`arxiv_v2.tex:982-984`) -/

section Monodromy

private lemma hasDerivAt_linftyOpRing_iff {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℝ) (f' : Matrix n n ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedRing.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        f f' t) ↔ HasDerivAt f f' t :=
  Iff.rfl

private lemma hasDerivWithinAt_linftyOpRing_iff {n : Type*} [Fintype n] [DecidableEq n]
    (f : ℝ → Matrix n n ℝ) (f' : Matrix n n ℝ) (s : Set ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivWithinAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedRing.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        f f' s t) ↔ HasDerivWithinAt f f' s t :=
  Iff.rfl

section MatrixCalc
open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def entryCLM {n : Type*} [Fintype n] [DecidableEq n] (i j : n) :
    Matrix n n ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def transposeCLM {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix n n ℝ →L[ℝ] Matrix n n ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := Matrix.transpose_add
      map_smul' := Matrix.transpose_smul }

private lemma eq_of_hasDerivWithinAt_zero_Icc_op {n : Type*} [Fintype n]
    {a b : ℝ} {f : ℝ → Matrix n n ℝ}
    (hf : ∀ σ ∈ Set.Icc a b, HasDerivWithinAt f 0 (Set.Icc a b) σ)
    {x y : ℝ} (hx : x ∈ Set.Icc a b) (hy : y ∈ Set.Icc a b) :
    f x = f y := by
  by_cases hab : a = b
  · subst hab
    rw [le_antisymm hx.2 hx.1, le_antisymm hy.2 hy.1]
  · have hlt : a < b := lt_of_le_of_ne (hx.1.trans hx.2) hab
    exact (convex_Icc a b).is_const_of_fderivWithin_eq_zero
      (fun σ hσ ↦ (hf σ hσ).differentiableWithinAt)
      (fun σ hσ ↦ by
        rw [(hf σ hσ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Icc hlt σ hσ)]
        simp)
      hx hy

private lemma monodromy_hasDerivAt_op {n : Type*} [Fintype n] [DecidableEq n]
    {a b τ : ℝ} (hab : a ≤ b)
    {Ψ Ltau Lsigma : ℝ → ℝ → Matrix n n ℝ}
    {dLsigma dLtau : ℝ → Matrix n n ℝ}
    (hΨ_init : ∀ t, Ψ t a = 1)
    (hΨ_ode : ∀ t, ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt (Ψ t) (Ψ t σ * Lsigma t σ) (Set.Icc a b) σ)
    (hΨ_cd : ∀ σ ∈ Set.Icc a b, ContDiffAt ℝ 2 (Function.uncurry Ψ) (τ, σ))
    (hLsigma_cont : ContinuousOn (Lsigma τ) (Set.Icc a b))
    (hLsigma_deriv : ∀ σ ∈ Set.Icc a b, HasDerivAt (fun t ↦ Lsigma t σ) (dLsigma σ) τ)
    (hLtau_deriv : ∀ σ ∈ Set.Icc a b, HasDerivWithinAt (Ltau τ) (dLtau σ) (Set.Icc a b) σ)
    (hZC : ∀ σ ∈ Set.Icc a b,
      dLsigma σ - dLtau σ + (Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ) = 0)
    (hper : Ltau τ b = Ltau τ a) :
    HasDerivAt (fun t ↦ Ψ t b) (Ψ τ b * Ltau τ a - Ltau τ a * Ψ τ b) τ := by
  rcases hab.eq_or_lt with rfl | hlt
  · have hconst : (fun t ↦ Ψ t a) = fun _ ↦ (1 : Matrix n n ℝ) := funext hΨ_init
    rw [hconst, hΨ_init τ, one_mul, mul_one, sub_self]
    exact hasDerivAt_const τ (1 : Matrix n n ℝ)
  let f : ℝ × ℝ → Matrix n n ℝ := Function.uncurry Ψ
  let Ψτ : ℝ → Matrix n n ℝ := fun σ ↦ fderiv ℝ f (τ, σ) (1, 0)
  have hΨ_t : ∀ σ ∈ Set.Icc a b, HasDerivAt (fun t ↦ Ψ t σ) (Ψτ σ) τ := by
    intro σ hσ
    exact ((hΨ_cd σ hσ).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ σ))
  have hΨτ_s : ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt Ψτ (Ψτ σ * Lsigma τ σ + Ψ τ σ * dLsigma σ) (Set.Icc a b) σ := by
    intro σ hσ
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) (τ, σ) :=
      ((hΨ_cd σ hσ).fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
    have hfd_s : HasDerivAt (fun s : ℝ ↦ fderiv ℝ f (τ, s))
        (fderiv ℝ (fderiv ℝ f) (τ, σ) (0, 1)) σ :=
      hfd.hasFDerivAt.comp_hasDerivAt σ ((hasDerivAt_const σ τ).prodMk (hasDerivAt_id σ))
    have hmix_s : HasDerivAt Ψτ (fderiv ℝ (fderiv ℝ f) (τ, σ) (0, 1) (1, 0)) σ :=
      (ContinuousLinearMap.apply ℝ (Matrix n n ℝ) ((1, 0) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
        σ hfd_s
    have hfd_t : HasDerivAt (fun t : ℝ ↦ fderiv ℝ f (t, σ))
        (fderiv ℝ (fderiv ℝ f) (τ, σ) (1, 0)) τ :=
      hfd.hasFDerivAt.comp_hasDerivAt τ ((hasDerivAt_id τ).prodMk (hasDerivAt_const τ σ))
    have hmix_t : HasDerivAt (fun t ↦ fderiv ℝ f (t, σ) (0, 1))
        (fderiv ℝ (fderiv ℝ f) (τ, σ) (1, 0) (0, 1)) τ :=
      (ContinuousLinearMap.apply ℝ (Matrix n n ℝ) ((0, 1) : ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt
        τ hfd_t
    have hsymm : fderiv ℝ (fderiv ℝ f) (τ, σ) (0, 1) (1, 0) =
        fderiv ℝ (fderiv ℝ f) (τ, σ) (1, 0) (0, 1) :=
      (hΨ_cd σ hσ).isSymmSndFDerivAt (by simp) _ _
    have hev : (fun t ↦ fderiv ℝ f (t, σ) (0, 1)) =ᶠ[𝓝 τ]
        (fun t ↦ Ψ t σ * Lsigma t σ) := by
      have hcd1 : ∀ᶠ p in 𝓝 (τ, σ), ContDiffAt ℝ 1 f p :=
        ((hΨ_cd σ hσ).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 2)).eventually (by simp)
      filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually hcd1] with t ht
      have hds : HasDerivAt (Ψ t) (fderiv ℝ f (t, σ) (0, 1)) σ :=
        (ht.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt σ
          ((hasDerivAt_const σ t).prodMk (hasDerivAt_id σ))
      exact UniqueDiffWithinAt.eq_deriv (Set.Icc a b) (uniqueDiffOn_Icc hlt σ hσ)
        hds.hasDerivWithinAt (hΨ_ode t σ hσ)
    have hmul_t : HasDerivAt (fun t ↦ Ψ t σ * Lsigma t σ)
        (Ψτ σ * Lsigma τ σ + Ψ τ σ * dLsigma σ) τ :=
      (hΨ_t σ hσ).mul (hLsigma_deriv σ hσ)
    have heq_mix : fderiv ℝ (fderiv ℝ f) (τ, σ) (1, 0) (0, 1) =
        Ψτ σ * Lsigma τ σ + Ψ τ σ * dLsigma σ :=
      (hmix_t.congr_of_eventuallyEq hev.symm).unique hmul_t
    rw [hsymm, heq_mix] at hmix_s
    exact hmix_s.hasDerivWithinAt
  let W : ℝ → Matrix n n ℝ := fun σ ↦ Ψτ σ - (Ψ τ σ * Ltau τ σ - Ltau τ a * Ψ τ σ)
  have hW_deriv : ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt W (W σ * Lsigma τ σ) (Set.Icc a b) σ := by
    intro σ hσ
    have hW' := (hΨτ_s σ hσ).sub
      (((hΨ_ode τ σ hσ).mul (hLtau_deriv σ hσ)).sub
        ((hasDerivWithinAt_const σ (Set.Icc a b) (Ltau τ a)).mul (hΨ_ode τ σ hσ)))
    refine hW'.congr_deriv ?_
    calc Ψτ σ * Lsigma τ σ + Ψ τ σ * dLsigma σ -
          (Ψ τ σ * Lsigma τ σ * Ltau τ σ + Ψ τ σ * dLtau σ -
            (0 * Ψ τ σ + Ltau τ a * (Ψ τ σ * Lsigma τ σ)))
        = W σ * Lsigma τ σ +
            Ψ τ σ * (dLsigma σ - dLtau σ +
              (Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ)) := by
          simp only [W, zero_mul, zero_add, sub_mul, mul_sub, mul_add, mul_assoc]
          abel
      _ = W σ * Lsigma τ σ := by rw [hZC σ hσ, mul_zero, add_zero]
  let gΦ : ℝ → Matrix n n ℝ :=
    Matrix.leftInvariantFlow (fun s ↦ -(Lsigma τ s)ᵀ) a b a 1
  let Φ : ℝ → Matrix n n ℝ := fun σ ↦ (gΦ σ)ᵀ
  have hLnegT_cont : ContinuousOn (fun s ↦ -(Lsigma τ s)ᵀ) (Set.Icc a b) :=
    (transposeCLM.continuous.comp_continuousOn hLsigma_cont).neg
  have hΦ_init : Φ a = 1 := by simp [Φ, gΦ, Matrix.leftInvariantFlow_init]
  have hΦ_deriv : ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt Φ (-(Lsigma τ σ) * Φ σ) (Set.Icc a b) σ := by
    intro σ hσ
    have hg : HasDerivWithinAt gΦ (gΦ σ * -(Lsigma τ σ)ᵀ) (Set.Icc a b) σ :=
      (hasDerivWithinAt_linftyOpRing_iff _ _ _ _).mpr <|
        Matrix.hasDerivWithinAt_leftInvariantFlow ⟨le_rfl, hlt.le⟩ hLnegT_cont 1 hσ
    refine (transposeCLM.hasFDerivAt.comp_hasDerivWithinAt σ hg).congr_deriv ?_
    simp [Φ, transposeCLM, Matrix.transpose_mul, Matrix.transpose_neg]
  have hΨΦ : Ψ τ b * Φ b = 1 := by
    have hP_deriv : ∀ σ ∈ Set.Icc a b,
        HasDerivWithinAt (fun s ↦ Ψ τ s * Φ s) 0 (Set.Icc a b) σ := fun σ hσ ↦
      ((hΨ_ode τ σ hσ).mul (hΦ_deriv σ hσ)).congr_deriv (by simp [mul_assoc])
    rw [eq_of_hasDerivWithinAt_zero_Icc_op hP_deriv ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩,
      hΨ_init τ, hΦ_init, one_mul]
  have hΦΨ : Φ b * Ψ τ b = 1 := mul_eq_one_comm.mp hΨΦ
  have hWa : W a = 0 := by
    have hΨτ_a : Ψτ a = 0 :=
      (hΨ_t a ⟨le_rfl,
        hlt.le⟩).unique (by simpa [hΨ_init] using hasDerivAt_const τ (1 : Matrix n n ℝ))
    simp [W, hΨτ_a, hΨ_init τ]
  have hZb : W b * Φ b = 0 := by
    have hZ_deriv : ∀ σ ∈ Set.Icc a b,
        HasDerivWithinAt (fun s ↦ W s * Φ s) 0 (Set.Icc a b) σ := fun σ hσ ↦
      ((hW_deriv σ hσ).mul (hΦ_deriv σ hσ)).congr_deriv (by simp [mul_assoc])
    rw [eq_of_hasDerivWithinAt_zero_Icc_op hZ_deriv ⟨hlt.le, le_rfl⟩ ⟨le_rfl, hlt.le⟩,
      hWa, zero_mul]
  have hWb : W b = 0 := by
    calc W b = W b * (Φ b * Ψ τ b) := by rw [hΦΨ, mul_one]
      _ = (W b * Φ b) * Ψ τ b := (mul_assoc _ _ _).symm
      _ = 0 := by rw [hZb, zero_mul]
  have hΨτ_b : Ψτ b = Ψ τ b * Ltau τ a - Ltau τ a * Ψ τ b := by
    have h := sub_eq_zero.mp hWb; rwa [hper] at h
  rw [← hΨτ_b]
  exact hΨ_t b ⟨hlt.le, le_rfl⟩

end MatrixCalc

/-- Identification of the spatial Lax transport matrix `Ψ τ` with `Matrix.leftInvariantFlow`. -/
theorem monodromy_eq_leftInvariantFlow {n : Type*} [Fintype n] [DecidableEq n]
    {a b τ : ℝ} (hab : a ≤ b)
    {Ψ Lsigma : ℝ → ℝ → Matrix n n ℝ}
    (hΨ_init : Ψ τ a = 1)
    (hΨ_ode : ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt (Ψ τ) (Ψ τ σ * Lsigma τ σ) (Set.Icc a b) σ)
    (hLsigma_cont : ContinuousOn (Lsigma τ) (Set.Icc a b))
    {σ : ℝ} (hσ : σ ∈ Set.Icc a b) :
    Ψ τ σ = Matrix.leftInvariantFlow (Lsigma τ) a b a 1 σ :=
  Matrix.eq_leftInvariantFlow_of_hasDerivWithinAt ⟨le_rfl, hab⟩ hLsigma_cont hΨ_init hΨ_ode hσ

/-- **Zero-curvature Lax monodromy evolution**: if `Ψ` solves `∂_σ Ψ = Ψ * L_σ` with `Ψ(τ, a) = 1`,
`(L_τ, L_σ)` satisfies zero curvature `∂_τ L_σ - ∂_σ L_τ + [L_τ, L_σ] = 0` on `[a, b]`, and
`L_τ(τ, b) = L_τ(τ, a)`, then the monodromy `T(τ) = Ψ(τ, b)` evolves by commutator
`∂_τ T = T * L_τ(τ, a) - L_τ(τ, a) * T`. -/
theorem monodromy_hasDerivAt {n : Type*} [Fintype n] [DecidableEq n]
    {a b τ : ℝ} (hab : a ≤ b)
    {Ψ Ltau Lsigma : ℝ → ℝ → Matrix n n ℝ}
    {dLsigma dLtau : ℝ → Matrix n n ℝ}
    (hΨ_init : ∀ t, Ψ t a = 1)
    (hΨ_ode : ∀ t, ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt (Ψ t) (Ψ t σ * Lsigma t σ) (Set.Icc a b) σ)
    (hΨ_cd : ∀ σ ∈ Set.Icc a b, ∀ i j : n,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 i j) (τ, σ))
    (hLsigma_cont : ContinuousOn (Lsigma τ) (Set.Icc a b))
    (hLsigma_deriv : ∀ σ ∈ Set.Icc a b, HasDerivAt (fun t ↦ Lsigma t σ) (dLsigma σ) τ)
    (hLtau_deriv : ∀ σ ∈ Set.Icc a b, HasDerivWithinAt (Ltau τ) (dLtau σ) (Set.Icc a b) σ)
    (hZC : ∀ σ ∈ Set.Icc a b,
      dLsigma σ - dLtau σ + (Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ) = 0)
    (hper : Ltau τ b = Ltau τ a) :
    HasDerivAt (fun t ↦ Ψ t b) (Ψ τ b * Ltau τ a - Ltau τ a * Ψ τ b) τ := by
  open scoped Matrix.Norms.Operator in
  let _ : TopologicalSpace (Matrix n n ℝ) := Matrix.linftyOpTopologicalSpace n n ℝ
  have hcd_mat : ∀ σ ∈ Set.Icc a b, ContDiffAt ℝ 2 (Function.uncurry Ψ) (τ, σ) := by
    intro σ hσ
    let toPi : Matrix n n ℝ ≃L[ℝ] (n → n → ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun M i j ↦ M i j
          invFun := fun f ↦ Matrix.of f
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    have hpi : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ toPi (Function.uncurry Ψ p)) (τ, σ) :=
      contDiffAt_pi.mpr fun i ↦ contDiffAt_pi.mpr fun j ↦ hΨ_cd σ hσ i j
    have heq : Function.uncurry Ψ = fun p ↦ toPi.symm (toPi (Function.uncurry Ψ p)) :=
      funext fun p ↦ (toPi.symm_apply_apply _).symm
    rw [heq]
    exact toPi.symm.contDiff.contDiffAt.comp (τ, σ) hpi
  exact (hasDerivAt_linftyOpRing_iff _ _ _).mp <|
    monodromy_hasDerivAt_op hab hΨ_init
      (fun t σ hσ ↦ (hasDerivWithinAt_linftyOpRing_iff _ _ _ _).mpr (hΨ_ode t σ hσ))
      hcd_mat hLsigma_cont
      (fun σ hσ ↦ (hasDerivAt_linftyOpRing_iff _ _ _).mpr (hLsigma_deriv σ hσ))
      (fun σ hσ ↦ (hasDerivWithinAt_linftyOpRing_iff _ _ _ _).mpr (hLtau_deriv σ hσ))
      hZC hper

/-- Any matrix curve obeying commutator evolution `T'(τ) = [T(τ), A]` has all power derivatives
given by `(T^k)'(τ) = [T(τ)^k, A]`. -/
theorem hasDerivAt_pow_of_commutator_deriv {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ} {τ : ℝ}
    (hT : HasDerivAt T (T τ * A - A * T τ) τ) :
    ∀ k : ℕ, HasDerivAt (fun t ↦ T t ^ k) (T τ ^ k * A - A * T τ ^ k) τ
  | 0 => by
    open scoped Matrix.Norms.Operator in
    let _ : TopologicalSpace (Matrix n n ℝ) := Matrix.linftyOpTopologicalSpace n n ℝ
    exact (hasDerivAt_linftyOpRing_iff _ _ _).mp
      (by simpa [pow_zero] using hasDerivAt_const τ (1 : Matrix n n ℝ))
  | k + 1 => by
    have ih := hasDerivAt_pow_of_commutator_deriv hT k
    open scoped Matrix.Norms.Operator in
    let _ : TopologicalSpace (Matrix n n ℝ) := Matrix.linftyOpTopologicalSpace n n ℝ
    have hmul := ((hasDerivAt_linftyOpRing_iff _ _ _).mpr ih).fun_mul
      ((hasDerivAt_linftyOpRing_iff _ _ _).mpr hT)
    have hfun : (fun t ↦ T t ^ k * T t) = fun t ↦ T t ^ (k + 1) := by
      funext t; rw [pow_succ]
    rw [hfun] at hmul
    exact (hasDerivAt_linftyOpRing_iff _ _ _).mp <| hmul.congr_deriv <| by
      simp only [pow_succ, sub_mul, mul_sub, mul_assoc]; abel

/-- **Isospectral conservation (derivative form)**: under commutator evolution `T'(τ) = [T(τ), A]`,
the derivative of every trace power `tr(T(τ)^k)` vanishes at `τ`. -/
theorem trace_pow_hasDerivAt_zero {n : Type*} [Fintype n] [DecidableEq n]
    {T : ℝ → Matrix n n ℝ} {A : Matrix n n ℝ} {τ : ℝ}
    (hT : HasDerivAt T (T τ * A - A * T τ) τ) (k : ℕ) :
    HasDerivAt (fun t ↦ (T t ^ k).trace) 0 τ := by
  have hk := hasDerivAt_pow_of_commutator_deriv hT k
  open scoped Matrix.Norms.Operator in
  let _ : TopologicalSpace (Matrix n n ℝ) := Matrix.linftyOpTopologicalSpace n n ℝ
  have hk' := (hasDerivAt_linftyOpRing_iff _ _ _).mpr hk
  have htr : HasDerivAt (fun t ↦ (T t ^ k).trace) (T τ ^ k * A - A * T τ ^ k).trace τ :=
    HasDerivAt.fun_sum fun i _ ↦ (entryCLM i i).hasFDerivAt.comp_hasDerivAt τ hk'
  refine htr.congr_deriv ?_
  rw [Matrix.trace_sub, Matrix.trace_mul_comm, sub_self]

/-- **Isospectral conservation of Lax monodromy**: under the zero-curvature and periodic boundary
hypotheses at every `τ`, every monodromy trace power `tr(Ψ(τ, b)^k)` has zero derivative and is
constant in `τ`. -/
theorem monodromy_trace_pow_conserved {n : Type*} [Fintype n] [DecidableEq n]
    {a b : ℝ} (hab : a ≤ b)
    {Ψ Ltau Lsigma : ℝ → ℝ → Matrix n n ℝ}
    {dLsigma dLtau : ℝ → ℝ → Matrix n n ℝ}
    (hΨ_init : ∀ t, Ψ t a = 1)
    (hΨ_ode : ∀ t, ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt (Ψ t) (Ψ t σ * Lsigma t σ) (Set.Icc a b) σ)
    (hΨ_cd : ∀ τ, ∀ σ ∈ Set.Icc a b, ∀ i j : n,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 i j) (τ, σ))
    (hLsigma_cont : ∀ τ, ContinuousOn (Lsigma τ) (Set.Icc a b))
    (hLsigma_deriv : ∀ τ, ∀ σ ∈ Set.Icc a b,
      HasDerivAt (fun t ↦ Lsigma t σ) (dLsigma τ σ) τ)
    (hLtau_deriv : ∀ τ, ∀ σ ∈ Set.Icc a b,
      HasDerivWithinAt (Ltau τ) (dLtau τ σ) (Set.Icc a b) σ)
    (hZC : ∀ τ, ∀ σ ∈ Set.Icc a b,
      dLsigma τ σ - dLtau τ σ + (Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ) = 0)
    (hper : ∀ τ, Ltau τ b = Ltau τ a) :
    (∀ k : ℕ, ∀ τ : ℝ, HasDerivAt (fun t ↦ (Ψ t b ^ k).trace) 0 τ) ∧
    (∀ k : ℕ, ∀ τ₁ τ₂ : ℝ, (Ψ τ₁ b ^ k).trace = (Ψ τ₂ b ^ k).trace) := by
  have hderiv : ∀ k : ℕ, ∀ τ : ℝ, HasDerivAt (fun t ↦ (Ψ t b ^ k).trace) 0 τ := fun k τ ↦
    trace_pow_hasDerivAt_zero
      (monodromy_hasDerivAt hab hΨ_init hΨ_ode (hΨ_cd τ) (hLsigma_cont τ) (hLsigma_deriv τ)
        (hLtau_deriv τ) (hZC τ) (hper τ)) k
  refine ⟨hderiv, fun k τ₁ τ₂ ↦ ?_⟩
  exact is_const_of_deriv_eq_zero (fun τ ↦ (hderiv k τ).differentiableAt)
    (fun τ ↦ (hderiv k τ).deriv) τ₁ τ₂

end Monodromy

/-! ### 2. Symplectomorphisms, Poisson Brackets, and Involutive Charges (`arxiv_v2.tex:1039-1047`)
-/

section SymplecticTransfer

/-- Pushforward of Hamiltonian vector fields along any map whose Fréchet derivative at `x` is a
linear symplectomorphism `e`. -/
theorem hamiltonianVectorField_comp_of_isSymplectomorphism_fderiv
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ω₁ : TauCeti.SymplecticForm V) (ω₂ : TauCeti.SymplecticForm W)
    {φ : V → W} {x : V} {e : V ≃L[ℝ] W}
    (hφ : HasFDerivAt φ (e : V →L[ℝ] W) x)
    (he : ω₁.IsSymplectomorphism ω₂ e.toLinearEquiv)
    {F : W → ℝ} (hF : DifferentiableAt ℝ F (φ x)) :
    e (ω₁.hamiltonianVectorField (F ∘ φ) x) = ω₂.hamiltonianVectorField F (φ x) := by
  rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro w
  have hcomp : HasFDerivAt (F ∘ φ) ((fderiv ℝ F (φ x)).comp (e : V →L[ℝ] W)) x :=
    hF.hasFDerivAt.comp x hφ
  calc ω₂ (e (ω₁.hamiltonianVectorField (F ∘ φ) x)) w
      = ω₂ (e (ω₁.hamiltonianVectorField (F ∘ φ) x)) (e (e.symm w)) := by simp
    _ = ω₁ (ω₁.hamiltonianVectorField (F ∘ φ) x) (e.symm w) := he.apply _ _
    _ = fderiv ℝ (F ∘ φ) x (e.symm w) := ω₁.apply_hamiltonianVectorField _ _ _
    _ = fderiv ℝ F (φ x) (e (e.symm w)) := by rw [hcomp.fderiv]; rfl
    _ = fderiv ℝ F (φ x) w := by simp

/-- Preservation of `TauCeti.SymplecticForm.poissonBracket` under any map whose Fréchet derivative
at `x` is a linear symplectomorphism. -/
theorem poissonBracket_comp_of_isSymplectomorphism_fderiv
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ω₁ : TauCeti.SymplecticForm V) (ω₂ : TauCeti.SymplecticForm W)
    {φ : V → W} {x : V} {e : V ≃L[ℝ] W}
    (hφ : HasFDerivAt φ (e : V →L[ℝ] W) x)
    (he : ω₁.IsSymplectomorphism ω₂ e.toLinearEquiv)
    {F G : W → ℝ} (hF : DifferentiableAt ℝ F (φ x)) (hG : DifferentiableAt ℝ G (φ x)) :
    ω₁.poissonBracket (F ∘ φ) (G ∘ φ) x = ω₂.poissonBracket F G (φ x) := by
  rw [TauCeti.SymplecticForm.poissonBracket_def, TauCeti.SymplecticForm.poissonBracket_def,
    ← he.apply]
  simp only [ContinuousLinearEquiv.coe_toLinearEquiv]
  rw [hamiltonianVectorField_comp_of_isSymplectomorphism_fderiv ω₁ ω₂ hφ he hF,
    hamiltonianVectorField_comp_of_isSymplectomorphism_fderiv ω₁ ω₂ hφ he hG]

/-- Preservation of `TauCeti.SymplecticForm.poissonBracket` under a linear symplectomorphism
`e : V ≃L[ℝ] W`. -/
theorem poissonBracket_comp_isSymplectomorphism
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ω₁ : TauCeti.SymplecticForm V) (ω₂ : TauCeti.SymplecticForm W)
    (e : V ≃L[ℝ] W) (he : ω₁.IsSymplectomorphism ω₂ e.toLinearEquiv)
    {F G : W → ℝ} {x : V} (hF : DifferentiableAt ℝ F (e x)) (hG : DifferentiableAt ℝ G (e x)) :
    ω₁.poissonBracket (F ∘ e) (G ∘ e) x = ω₂.poissonBracket F G (e x) :=
  poissonBracket_comp_of_isSymplectomorphism_fderiv ω₁ ω₂ e.hasFDerivAt he hF hG

/-- **Transfer of infinitely many involutive conserved charges**: a symplectomorphism
`e : V ≃L[ℝ] W` transports any infinite family of Poisson-commuting conserved charges `Q n` for
`H₁` to an infinite family `Q̃ n = Q n ∘ e.symm` in involution and conserved for
`H₂ = H₁ ∘ e.symm`. -/
theorem involutiveCharges_transfer_of_isSymplectomorphism
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ω₁ : TauCeti.SymplecticForm V) (ω₂ : TauCeti.SymplecticForm W)
    (e : V ≃L[ℝ] W) (he : ω₁.IsSymplectomorphism ω₂ e.toLinearEquiv)
    (Q : ℕ → V → ℝ) (H₁ : V → ℝ)
    (hQ_diff : ∀ n x, DifferentiableAt ℝ (Q n) x)
    (hH₁_diff : ∀ x, DifferentiableAt ℝ H₁ x)
    (hinv : ∀ n m x, ω₁.poissonBracket (Q n) (Q m) x = 0)
    (hcons : ∀ n x, ω₁.poissonBracket (Q n) H₁ x = 0) :
    (∀ n m y, ω₂.poissonBracket (Q n ∘ e.symm) (Q m ∘ e.symm) y = 0) ∧
    (∀ n y, ω₂.poissonBracket (Q n ∘ e.symm) (H₁ ∘ e.symm) y = 0) := by
  have he' : ω₂.IsSymplectomorphism ω₁ e.symm.toLinearEquiv := he.symm
  refine ⟨fun n m y ↦ ?_, fun n y ↦ ?_⟩
  · rw [poissonBracket_comp_isSymplectomorphism ω₂ ω₁ e.symm he'
      (hQ_diff n (e.symm y)) (hQ_diff m (e.symm y))]
    exact hinv n m (e.symm y)
  · rw [poissonBracket_comp_isSymplectomorphism ω₂ ω₁ e.symm he'
      (hQ_diff n (e.symm y)) (hH₁_diff (e.symm y))]
    exact hcons n (e.symm y)

/-- **Type-1 generating function local symplectomorphism and Poisson-bracket transfer**: for a
`C²` generating function `S : V × W → ℝ` with invertible mixed Hessian at `x₀`, on a neighborhood
of `cotangentGeneratingSource S x₀` the derivative `fderiv ℝ (cotangentGeneratedMap hS hM) y` is
a linear symplectomorphism for `TauCeti.strongDualCotangentSymplecticForm`, and pullback by
`cotangentGeneratedMap hS hM` preserves the cotangent Poisson bracket. -/
theorem cotangentGenerating_symplectomorphism_transfer
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    [CompleteSpace V] [CompleteSpace W]
    {S : V × W → ℝ} {x₀ : V × W}
    (hS : ContDiffAt ℝ 2 S x₀)
    (hM : (TauCeti.cotangentMixedHessian S x₀).IsInvertible) :
    ∀ᶠ y in 𝓝 (TauCeti.cotangentGeneratingSource S x₀),
      ∃ e : (V × StrongDual ℝ V) ≃L[ℝ] (W × StrongDual ℝ W),
        (e : (V × StrongDual ℝ V) →L[ℝ] (W × StrongDual ℝ W)) =
          fderiv ℝ (TauCeti.cotangentGeneratedMap hS hM) y ∧
        TauCeti.strongDualCotangentSymplecticForm.IsSymplectomorphism
          TauCeti.strongDualCotangentSymplecticForm e.toLinearEquiv ∧
        ∀ F G : W × StrongDual ℝ W → ℝ,
          DifferentiableAt ℝ F (TauCeti.cotangentGeneratedMap hS hM y) →
          DifferentiableAt ℝ G (TauCeti.cotangentGeneratedMap hS hM y) →
          TauCeti.strongDualCotangentSymplecticForm.poissonBracket
            (F ∘ TauCeti.cotangentGeneratedMap hS hM)
            (G ∘ TauCeti.cotangentGeneratedMap hS hM) y =
          TauCeti.strongDualCotangentSymplecticForm.poissonBracket F G
            (TauCeti.cotangentGeneratedMap hS hM y) := by
  have hS11 : ContDiffAt ℝ ((1 : WithTop ℕ∞) + 1) S x₀ := by
    have h2 : ((1 : WithTop ℕ∞) + 1) = 2 := by norm_num
    rwa [h2]
  have hcd1 : ContDiffAt ℝ 1 (TauCeti.cotangentGeneratedMap hS hM)
      (TauCeti.cotangentGeneratingSource S x₀) :=
    TauCeti.contDiffAt_cotangentGeneratedMap hS hM (n := 1) hS11
  have hdiff : ∀ᶠ y in 𝓝 (TauCeti.cotangentGeneratingSource S x₀),
      DifferentiableAt ℝ (TauCeti.cotangentGeneratedMap hS hM) y := by
    filter_upwards [hcd1.eventually (by simp)] with y hy
    exact hy.differentiableAt one_ne_zero
  filter_upwards
    [hdiff,
     TauCeti.eventually_strongDualCotangentSymplecticForm_fderiv_cotangentGeneratedMap hS hM,
     TauCeti.eventually_isInvertible_fderiv_cotangentGeneratedMap hS hM]
    with y hy_diff hy_symp hy_inv
  obtain ⟨e, he_coe⟩ := hy_inv
  have hφ : HasFDerivAt (TauCeti.cotangentGeneratedMap hS hM) (e : _ →L[ℝ] _) y := by
    rw [he_coe]; exact hy_diff.hasFDerivAt
  have he_symp : TauCeti.strongDualCotangentSymplecticForm.IsSymplectomorphism
      TauCeti.strongDualCotangentSymplecticForm e.toLinearEquiv := by
    rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
    intro u v
    simpa [← he_coe] using hy_symp u v
  exact ⟨e, he_coe, he_symp, fun F G hF hG ↦
    poissonBracket_comp_of_isSymplectomorphism_fderiv
      TauCeti.strongDualCotangentSymplecticForm
      TauCeti.strongDualCotangentSymplecticForm hφ he_symp hF hG⟩

/-- **Combined Section V T-dual integrability transfer**: combines exact Hamiltonian and spatial
Lax equivalence (`tdualAFSMHamiltonian_eq_afsmHamiltonian`, `tdualSpatialLax_eq_afsmSpatialLax`)
with symplectic transfer of infinitely many involutive conserved charges. -/
theorem sectionV_tdual_integrability_transfer
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
    (trBilin : GroupLieAlgebra I G →L[ℝ] GroupLieAlgebra I G →L[ℝ] ℝ)
    (Efn : ℝ → ℝ) (Lambda dLambdaSigma jSigma vp vm : GroupLieAlgebra I G) (z : ℝ)
    {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (ω₁ : TauCeti.SymplecticForm V) (ω₂ : TauCeti.SymplecticForm W)
    (e : V ≃L[ℝ] W) (he : ω₁.IsSymplectomorphism ω₂ e.toLinearEquiv)
    (Q : ℕ → V → ℝ) (H₁ : V → ℝ)
    (hQ_diff : ∀ n x, DifferentiableAt ℝ (Q n) x)
    (hH₁_diff : ∀ x, DifferentiableAt ℝ H₁ x)
    (hinv : ∀ n m x, ω₁.poissonBracket (Q n) (Q m) x = 0)
    (hcons : ∀ n x, ω₁.poissonBracket (Q n) H₁ x = 0) :
    tdualAFSMHamiltonian trBilin Efn Lambda jSigma dLambdaSigma vp vm =
      afsmHamiltonian trBilin Efn (dLambdaSigma - ⁅Lambda, jSigma⁆) jSigma vp vm ∧
    afsmSpatialLax z (dLambdaSigma - ⁅Lambda, jSigma⁆ - (vp + vm) + jSigma)
      (dLambdaSigma - ⁅Lambda, jSigma⁆ - (vp + vm) - jSigma) vp vm =
      afsmSpatialLax z (dLambdaSigma - ⁅Lambda, jSigma⁆ - vp - vm + jSigma)
        (dLambdaSigma - ⁅Lambda, jSigma⁆ - vp - vm - jSigma) vp vm ∧
    afsmSpatialLax z (dLambdaSigma - ⁅Lambda, jSigma⁆ - (vp + vm) + jSigma)
      (dLambdaSigma - ⁅Lambda, jSigma⁆ - (vp + vm) - jSigma) vp vm =
      (1 - z ^ 2)⁻¹ • (jSigma - z • (dLambdaSigma - ⁅Lambda, jSigma⁆)) ∧
    (∀ n m y, ω₂.poissonBracket (Q n ∘ e.symm) (Q m ∘ e.symm) y = 0) ∧
    (∀ n y, ω₂.poissonBracket (Q n ∘ e.symm) (H₁ ∘ e.symm) y = 0) :=
  ⟨(tdualAFSMHamiltonian_eq_afsmHamiltonian trBilin Efn Lambda dLambdaSigma jSigma vp vm).2,
   (tdualSpatialLax_eq_afsmSpatialLax Lambda dLambdaSigma jSigma vp vm z).1,
   (tdualSpatialLax_eq_afsmSpatialLax Lambda dLambdaSigma jSigma vp vm z).2,
   involutiveCharges_transfer_of_isSymplectomorphism ω₁ ω₂ e he Q H₁ hQ_diff hH₁_diff hinv hcons⟩

end SymplecticTransfer

/-! ### 3. Concrete Non-Degenerate Witnesses (`SO(3)` Monodromy and `Fin 3 → ℝ` Generating Function)
-/

section Witnesses

private lemma hasDerivAt_matrix_exp_smul_op {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (t : ℝ) :
    (open scoped Matrix.Norms.Operator in
      @HasDerivAt ℝ _ (Matrix n n ℝ) Matrix.linftyOpNormedRing.toAddCommGroup
        Matrix.linftyOpNormedSpace.toModule (Matrix.linftyOpTopologicalSpace n n ℝ) _
        (fun s : ℝ ↦ NormedSpace.exp (s • A)) (NormedSpace.exp (t • A) * A) t) :=
  (hasDerivAt_linftyOpRing_iff _ _ _).mpr <| by
    simpa [Matrix.lieEulerStep_apply] using Matrix.hasDerivAt_lieEulerStep (1 : Matrix n n ℝ) A t

/-- **Concrete non-degenerate `SO(3)` Lax monodromy witness**: constructs a time- and
space-dependent `𝔰𝔬(3)`-valued zero-curvature pair `(L_τ, L_σ)` on `[0, 2π]` whose monodromy
`Ψ(τ, 2π) ∈ SO(3)` is non-trivial (`≠ 1`), genuinely evolves in `τ`, matches
`Matrix.leftInvariantFlow`, and has all trace powers conserved in `τ`. -/
theorem soThree_lax_monodromy_witness :
    ∃ (Ψ Ltau Lsigma : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ),
      (∀ τ, Ψ τ 0 = 1) ∧
      (∀ τ σ, σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) →
        Ψ τ σ = Matrix.leftInvariantFlow (Lsigma τ) 0 (2 * Real.pi) 0 1 σ) ∧
      (∀ τ σ, Ψ τ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) ∧
      (∀ τ, HasDerivAt (fun t ↦ Ψ t (2 * Real.pi))
        (Ψ τ (2 * Real.pi) * Ltau τ 0 - Ltau τ 0 * Ψ τ (2 * Real.pi)) τ) ∧
      (∀ k : ℕ, ∀ τ : ℝ, (Ψ τ (2 * Real.pi) ^ k).trace = (Ψ 0 (2 * Real.pi) ^ k).trace) ∧
      Ψ 0 (2 * Real.pi) ≠ 1 ∧ Ψ 0 (2 * Real.pi) ≠ Ψ (Real.pi / 2) (2 * Real.pi) := by
  let e₁ : Fin 3 → ℝ := ![1, 0, 0]
  let e₃ : Fin 3 → ℝ := ![0, 0, 1]
  let J₁ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ e₁
  let J₃ : Matrix (Fin 3) (Fin 3) ℝ := TauCeti.crossProductMatrix ℝ e₃
  let θ : ℝ → ℝ := fun σ ↦ Real.sin σ + σ / 2
  let θ' : ℝ → ℝ := fun σ ↦ Real.cos σ + 1 / 2
  let R : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ ↦ NormedSpace.exp (τ • J₁)
  let Rinv : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ ↦ NormedSpace.exp ((-τ) • J₁)
  let Ψ₀ : ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun σ ↦ NormedSpace.exp (θ σ • J₃)
  let Ψ : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun τ σ ↦ Rinv τ * Ψ₀ σ * R τ
  let Ltau : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ := fun _ _ ↦ J₁
  let Lsigma : ℝ → ℝ → Matrix (Fin 3) (Fin 3) ℝ :=
    fun τ σ ↦ Rinv τ * (θ' σ • J₃) * R τ
  have he₁_dot : dotProduct e₁ e₁ = 1 := by simp [e₁, dotProduct, Fin.sum_univ_three]
  have he₃_dot : dotProduct e₃ e₃ = 1 := by simp [e₃, dotProduct, Fin.sum_univ_three]
  have hR_rot : ∀ τ, R τ = Quaternion.rotMatrix (Quaternion.axisAngle τ e₁) := fun τ ↦
    Quaternion.exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle he₁_dot τ
  have hRinv_rot : ∀ τ, Rinv τ = Quaternion.rotMatrix (Quaternion.axisAngle (-τ) e₁) := fun τ ↦
    Quaternion.exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle he₁_dot (-τ)
  have hR_mul : ∀ τ, R τ * Rinv τ = 1 := fun τ ↦ by
    rw [hR_rot, hRinv_rot, ← Quaternion.rotMatrix_mul,
      Quaternion.axisAngle_mul_axisAngle he₁_dot, add_neg_cancel,
      Quaternion.axisAngle_zero, Quaternion.rotMatrix_one]
  have hRinv_mul : ∀ τ, Rinv τ * R τ = 1 := fun τ ↦ mul_eq_one_comm.mp (hR_mul τ)
  have hΨ_init : ∀ τ, Ψ τ 0 = 1 := fun τ ↦ by simp [Ψ, Ψ₀, θ, hRinv_mul]
  have hθ_deriv : ∀ σ, HasDerivAt θ (θ' σ) σ := fun σ ↦ by
    simpa [θ, θ'] using (Real.hasDerivAt_sin σ).fun_add ((hasDerivAt_id σ).div_const 2)
  have hΨ_ode : ∀ τ, ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (Ψ τ) (Ψ τ σ * Lsigma τ σ) (Set.Icc (0 : ℝ) (2 * Real.pi)) σ := by
    intro τ σ _
    open scoped Matrix.Norms.Operator in
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpTopologicalSpace _ _ _
    have hΨ₀_d : HasDerivAt Ψ₀ (Ψ₀ σ * (θ' σ • J₃)) σ := by
      have h1 := (hasDerivAt_matrix_exp_smul_op J₃ (θ σ)).scomp σ (hθ_deriv σ)
      refine h1.congr_deriv ?_; simp [Ψ₀]
    have h2 := ((hasDerivAt_const σ (Rinv τ)).fun_mul hΨ₀_d).fun_mul (hasDerivAt_const σ (R τ))
    refine (hasDerivWithinAt_linftyOpRing_iff _ _ _ _).mp <| h2.hasDerivWithinAt.congr_deriv ?_
    simp only [Ψ, Lsigma, zero_mul, zero_add, mul_zero, add_zero, mul_assoc]
    rw [← mul_assoc (R τ) (Rinv τ), hR_mul τ, one_mul]
  have hLsigma_cont : ∀ τ, ContinuousOn (Lsigma τ) (Set.Icc (0 : ℝ) (2 * Real.pi)) := fun τ ↦
    (((continuous_const.mul ((Real.continuous_cos.add continuous_const).smul continuous_const)).mul
      continuous_const)).continuousOn
  have hΨ_cd : ∀ τ, ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ i j : Fin 3,
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ Ψ p.1 p.2 i j) (τ, σ) := by
    intro τ σ _ i j
    open scoped Matrix.Norms.Operator in
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpTopologicalSpace _ _ _
    have hcdR : ContDiff ℝ 2 R :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_id.smul contDiff_const)
    have hcdRinv : ContDiff ℝ 2 Rinv :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (contDiff_neg.smul contDiff_const)
    have hcdθ : ContDiff ℝ 2 θ :=
      (Real.contDiff_sin.of_le (by norm_num : (2 : WithTop ℕ∞) ≤ ⊤)).add
        (contDiff_id.div_const 2)
    have hcdΨ₀ : ContDiff ℝ 2 Ψ₀ :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ)).comp (hcdθ.smul contDiff_const)
    have hcd_all : ContDiff ℝ 2 (Function.uncurry Ψ) :=
      ((hcdRinv.comp contDiff_fst).mul (hcdΨ₀.comp contDiff_snd)).mul (hcdR.comp contDiff_fst)
    exact ((entryCLM i j).contDiff.comp hcd_all).contDiffAt
  have hLsigma_deriv : ∀ τ, ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ Lsigma t σ)
        (-(Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ)) τ := by
    intro τ σ _
    open scoped Matrix.Norms.Operator in
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpTopologicalSpace _ _ _
    have hRinv_d : HasDerivAt Rinv (-J₁ * Rinv τ) τ := by
      have h1 := (hasDerivAt_matrix_exp_smul_op J₁ (-τ)).scomp τ (hasDerivAt_neg τ)
      have hcomm : NormedSpace.exp ((-τ) • J₁) * J₁ = J₁ * NormedSpace.exp ((-τ) • J₁) :=
        (((Commute.refl J₁).smul_left (-τ)).exp_left).eq
      refine h1.congr_deriv ?_
      rw [neg_one_smul, neg_mul]
      exact congrArg Neg.neg hcomm
    have h2 := (hRinv_d.fun_mul (hasDerivAt_const τ (θ' σ • J₃))).fun_mul
      (hasDerivAt_matrix_exp_smul_op J₁ τ)
    refine (hasDerivAt_linftyOpRing_iff _ _ _).mp <| h2.congr_deriv ?_
    simp only [Ltau, Lsigma, R, mul_zero, add_zero, neg_mul, mul_assoc]
    abel
  have hLtau_deriv : ∀ τ, ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivWithinAt (Ltau τ) 0 (Set.Icc (0 : ℝ) (2 * Real.pi)) σ := fun _ _ _ ↦ by
    open scoped Matrix.Norms.Operator in
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) := Matrix.linftyOpTopologicalSpace _ _ _
    exact (hasDerivWithinAt_linftyOpRing_iff _ _ _ _).mp (hasDerivWithinAt_const _ _ _)
  have hZC : ∀ τ, ∀ σ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      -(Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ) - 0 +
        (Ltau τ σ * Lsigma τ σ - Lsigma τ σ * Ltau τ σ) = 0 := fun _ _ _ ↦ by abel
  have hcons := monodromy_trace_pow_conserved (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    hΨ_init hΨ_ode hΨ_cd hLsigma_cont hLsigma_deriv hLtau_deriv hZC (fun _ ↦ rfl)
  have hΨ_so3 : ∀ τ σ, Ψ τ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := fun τ σ ↦ by
    have h1 : Rinv τ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      simpa [Rinv, Matrix.lieEulerStep_apply] using
        Matrix.lieEulerStep_mem_specialOrthogonalGroup (Submonoid.one_mem _) (-τ)
          (TauCeti.crossProductMatrix_mem_so e₁)
    have h2 : Ψ₀ σ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      simpa [Ψ₀, Matrix.lieEulerStep_apply] using
        Matrix.lieEulerStep_mem_specialOrthogonalGroup (Submonoid.one_mem _) (θ σ)
          (TauCeti.crossProductMatrix_mem_so e₃)
    have h3 : R τ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      simpa [R, Matrix.lieEulerStep_apply] using
        Matrix.lieEulerStep_mem_specialOrthogonalGroup (Submonoid.one_mem _) τ
          (TauCeti.crossProductMatrix_mem_so e₁)
    exact Submonoid.mul_mem _ (Submonoid.mul_mem _ h1 h2) h3
  have hθ2pi : θ (2 * Real.pi) = Real.pi := by simp [θ, Real.sin_two_mul]
  have hΨ₀2pi : Ψ₀ (2 * Real.pi) = Quaternion.rotMatrix (Quaternion.axisAngle Real.pi e₃) := by
    dsimp only [Ψ₀]; rw [hθ2pi]
    exact Quaternion.exp_smul_crossProductMatrix_eq_rotMatrix_axisAngle he₃_dot Real.pi
  have hΨ0_val : Ψ 0 (2 * Real.pi) = Quaternion.rotMatrix (Quaternion.axisAngle Real.pi e₃) := by
    simp only [Ψ, R, Rinv, neg_zero, zero_smul, NormedSpace.exp_zero, one_mul, mul_one, hΨ₀2pi]
  have hΨ0_ne_one : Ψ 0 (2 * Real.pi) ≠ 1 := by
    intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    rw [hΨ0_val, Quaternion.rotMatrix_zero_zero, Quaternion.axisAngle_re, Quaternion.axisAngle_imI,
      Quaternion.axisAngle_imJ, Quaternion.axisAngle_imK] at h00
    simp [e₃, Real.cos_pi_div_two, Real.sin_pi_div_two] at h00
    norm_num at h00
  have hΨ0_ne_half : Ψ 0 (2 * Real.pi) ≠ Ψ (Real.pi / 2) (2 * Real.pi) := by
    intro h
    have hmul := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ (M *ᵥ e₃) 2) h
    have hL : Ψ 0 (2 * Real.pi) *ᵥ e₃ = e₃ := by
      rw [hΨ0_val, Quaternion.rotMatrix_axisAngle_mulVec_self he₃_dot]
    have hR1 : R (Real.pi / 2) *ᵥ e₃ = ![0, -1, 0] := by
      rw [hR_rot, Quaternion.rotMatrix_axisAngle_mulVec he₁_dot]
      ext i; fin_cases i <;>
        simp [e₁, e₃, dotProduct, crossProduct, Fin.sum_univ_three,
          Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hR2 : Ψ₀ (2 * Real.pi) *ᵥ ![0, -1, 0] = ![0, 1, 0] := by
      rw [hΨ₀2pi, Quaternion.rotMatrix_axisAngle_mulVec he₃_dot]
      ext i; fin_cases i <;>
        simp [e₃, dotProduct, crossProduct, Fin.sum_univ_three, Real.cos_pi, Real.sin_pi]
    have hR3 : Rinv (Real.pi / 2) *ᵥ ![0, 1, 0] = ![0, 0, -1] := by
      rw [hRinv_rot, Quaternion.rotMatrix_axisAngle_mulVec he₁_dot]
      ext i; fin_cases i <;>
        simp [e₁, dotProduct, crossProduct, Fin.sum_univ_three,
          Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hR : Ψ (Real.pi / 2) (2 * Real.pi) *ᵥ e₃ = ![0, 0, -1] := by
      dsimp only [Ψ]
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hR1, hR2, hR3]
    rw [hL, hR] at hmul
    simp [e₃] at hmul
    norm_num at hmul
  exact ⟨Ψ, Ltau, Lsigma, hΨ_init,
    fun τ σ hσ ↦ monodromy_eq_leftInvariantFlow (by positivity) (hΨ_init τ) (hΨ_ode τ)
      (hLsigma_cont τ) hσ,
    hΨ_so3,
    fun τ ↦ monodromy_hasDerivAt (by positivity) hΨ_init hΨ_ode (hΨ_cd τ) (hLsigma_cont τ)
      (hLsigma_deriv τ) (hLtau_deriv τ) (hZC τ) rfl,
    fun k τ ↦ hcons.2 k τ 0, hΨ0_ne_one, hΨ0_ne_half⟩

/-- **Concrete non-degenerate Type-1 generating function and involutive-charge witness on
`Fin 3 → ℝ`**: instantiates `S(q, Q) = -q · Q` (finite-dimensional model of Eq. (31)) with
invertible mixed Hessian, verifying `cotangentGenerating_symplectomorphism_transfer` together with
a pairwise-distinct infinite family of involutive conserved charges transferred by the linear
symplectomorphism `(q, p) ↦ (-p, q)`. -/
theorem finThree_cotangentGenerating_and_charges_witness :
    let V := Fin 3 → ℝ
    let S : V × V → ℝ := fun x ↦ -dotProduct x.1 x.2
    ∃ (hS : ContDiffAt ℝ 2 S (0, 0))
      (hM : (TauCeti.cotangentMixedHessian S (0, 0)).IsInvertible)
      (e : (V × StrongDual ℝ V) ≃L[ℝ] (V × StrongDual ℝ V))
      (Q : ℕ → V × StrongDual ℝ V → ℝ)
      (H₁ : V × StrongDual ℝ V → ℝ),
      TauCeti.strongDualCotangentSymplecticForm.IsSymplectomorphism
        TauCeti.strongDualCotangentSymplecticForm e.toLinearEquiv ∧
      (∀ᶠ y in 𝓝 (TauCeti.cotangentGeneratingSource S (0, 0)),
        ∃ L : (V × StrongDual ℝ V) ≃L[ℝ] (V × StrongDual ℝ V),
          (L : (V × StrongDual ℝ V) →L[ℝ] (V × StrongDual ℝ V)) =
            fderiv ℝ (TauCeti.cotangentGeneratedMap hS hM) y ∧
          TauCeti.strongDualCotangentSymplecticForm.IsSymplectomorphism
            TauCeti.strongDualCotangentSymplecticForm L.toLinearEquiv) ∧
      (∀ n m : ℕ, n ≠ m → Q n ≠ Q m) ∧
      (∀ n m y, TauCeti.strongDualCotangentSymplecticForm.poissonBracket
        (Q n ∘ e.symm) (Q m ∘ e.symm) y = 0) ∧
      (∀ n y, TauCeti.strongDualCotangentSymplecticForm.poissonBracket
        (Q n ∘ e.symm) (H₁ ∘ e.symm) y = 0) := by
  intro V S
  let negDot : V →L[ℝ] StrongDual ℝ V :=
    LinearMap.toContinuousLinearMap
      { toFun := fun b ↦ LinearMap.toContinuousLinearMap
          { toFun := fun a ↦ -dotProduct a b
            map_add' := fun a₁ a₂ ↦ by
              dsimp only [V] at a₁ a₂ b ⊢; simp [dotProduct, Fin.sum_univ_three]; ring
            map_smul' := fun r a ↦ by
              dsimp only [V] at a b ⊢; simp [dotProduct, Fin.sum_univ_three]; ring }
        map_add' := fun b₁ b₂ ↦ by
          ext a; dsimp only [V] at a b₁ b₂ ⊢; simp [dotProduct, Fin.sum_univ_three]; ring
        map_smul' := fun r b ↦ by
          ext a; dsimp only [V] at a b ⊢; simp [dotProduct, Fin.sum_univ_three]; ring }
  let negDotInv : StrongDual ℝ V →L[ℝ] V :=
    LinearMap.toContinuousLinearMap
      { toFun := fun ℓ i ↦ -ℓ (Pi.single i 1)
        map_add' := fun ℓ₁ ℓ₂ ↦ by
          ext i
          change -(ℓ₁ (Pi.single i 1) + ℓ₂ (Pi.single i 1)) =
            -ℓ₁ (Pi.single i 1) + -ℓ₂ (Pi.single i 1)
          ring
        map_smul' := fun r ℓ ↦ by
          ext i
          change -(r * ℓ (Pi.single i 1)) = r * -ℓ (Pi.single i 1)
          ring }
  let negDotEquiv : V ≃L[ℝ] StrongDual ℝ V :=
    ContinuousLinearEquiv.equivOfInverse negDot negDotInv
      (fun b ↦ by ext i; simp [negDot, negDotInv, dotProduct, Pi.single_apply])
      (fun ℓ ↦ by
        ext a
        have ha : a = ∑ i : Fin 3, a i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        conv_rhs => rw [ha]
        simp [negDot, negDotInv, dotProduct, map_sum, map_smul, mul_comm])
  have hB : IsBoundedBilinearMap ℝ (fun p : V × V ↦ negDot p.2 p.1) :=
    { add_left := fun _ _ _ ↦ by simp [map_add]
      smul_left := fun _ _ _ ↦ by simp [map_smul]
      add_right := fun _ _ _ ↦ by simp [map_add]
      smul_right := fun _ _ _ ↦ by simp [map_smul]
      bound := by
        obtain ⟨C, hCpos, hC⟩ := (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := V) (F := ℝ)).bound
        refine ⟨C * (‖negDot‖ + 1), by positivity, fun x y ↦ ?_⟩
        calc ‖negDot y x‖ ≤ C * ‖negDot y‖ * ‖x‖ := hC (negDot y) x
          _ ≤ C * (‖negDot‖ * ‖y‖) * ‖x‖ := by gcongr; exact negDot.le_opNorm y
          _ ≤ C * ((‖negDot‖ + 1) * ‖y‖) * ‖x‖ := by gcongr; linarith
          _ = C * (‖negDot‖ + 1) * ‖x‖ * ‖y‖ := by ring }
  have hS : ContDiffAt ℝ 2 S (0, 0) := hB.contDiff.contDiffAt
  have hM_eq : TauCeti.cotangentMixedHessian S (0, 0) = negDot := by
    ext b a
    rw [TauCeti.cotangentMixedHessian_apply_apply]
    have hfd1 : fderiv ℝ S = fun x : V × V ↦
        (negDot x.2).comp (ContinuousLinearMap.fst ℝ V V) +
        (negDot x.1).comp (ContinuousLinearMap.snd ℝ V V) := by
      funext x
      have hf : HasFDerivAt S (hB.deriv x) x := hB.hasFDerivAt x
      rw [hf.fderiv]
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [IsBoundedBilinearMap.deriv_apply, negDot, dotProduct_comm]
      ring
    rw [hfd1]
    let L₁ : (V × V) →L[ℝ] StrongDual ℝ (V × V) :=
      (ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip
          (ContinuousLinearMap.fst ℝ V V) ∘L negDot ∘L ContinuousLinearMap.snd ℝ V V
    let L₂ : (V × V) →L[ℝ] StrongDual ℝ (V × V) :=
      (ContinuousLinearMap.compL ℝ (V × V) V ℝ).flip
          (ContinuousLinearMap.snd ℝ V V) ∘L negDot ∘L ContinuousLinearMap.fst ℝ V V
    have hlin : HasFDerivAt
        (fun x : V × V ↦
          (negDot x.2).comp (ContinuousLinearMap.fst ℝ V V) +
          (negDot x.1).comp (ContinuousLinearMap.snd ℝ V V))
        (L₁ + L₂) (0, 0) := (L₁ + L₂).hasFDerivAt
    rw [hlin.fderiv]
    simp [L₁, L₂, negDot]
  have hM : (TauCeti.cotangentMixedHessian S (0, 0)).IsInvertible :=
    ⟨negDotEquiv, hM_eq.symm⟩
  let e : (V × StrongDual ℝ V) ≃L[ℝ] (V × StrongDual ℝ V) :=
    ContinuousLinearEquiv.equivOfInverse
      ((negDotEquiv.symm.toContinuousLinearMap.comp (ContinuousLinearMap.snd ℝ V _)).prod
        ((-negDotEquiv.toContinuousLinearMap).comp (ContinuousLinearMap.fst ℝ V _)))
      (((-negDotEquiv.symm.toContinuousLinearMap).comp (ContinuousLinearMap.snd ℝ V _)).prod
        (negDotEquiv.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ V _)))
      (fun ⟨q, p⟩ ↦ by ext <;> simp)
      (fun ⟨q, p⟩ ↦ by ext <;> simp)
  have he : TauCeti.strongDualCotangentSymplecticForm.IsSymplectomorphism
      TauCeti.strongDualCotangentSymplecticForm e.toLinearEquiv := by
    rw [TauCeti.SymplecticForm.isSymplectomorphism_iff]
    intro ⟨q₁, p₁⟩ ⟨q₂, p₂⟩
    simp only [TauCeti.strongDualCotangentSymplecticForm_apply,
      ContinuousLinearEquiv.coe_toLinearEquiv]
    change (-negDotEquiv q₂) (negDotEquiv.symm p₁) -
        (-negDotEquiv q₁) (negDotEquiv.symm p₂) = p₂ q₁ - p₁ q₂
    have hsym : ∀ (q : V) (p : StrongDual ℝ V),
        negDotEquiv q (negDotEquiv.symm p) = p q := fun q p ↦ by
      have h1 : negDotEquiv (negDotEquiv.symm p) q = p q := by simp
      simpa [negDotEquiv, negDot, dotProduct_comm] using h1
    simp [hsym]; ring
  let ev0 : StrongDual ℝ V →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (![1, 0, 0] : V)
  let Q : ℕ → V × StrongDual ℝ V → ℝ := fun n x ↦ (ev0 x.2) ^ (n + 1)
  let H₁ : V × StrongDual ℝ V → ℝ := fun x ↦ (ev0 x.2) ^ 2
  have hQ_diff : ∀ n x, DifferentiableAt ℝ (Q n) x := fun n x ↦
    (ev0.differentiableAt.comp x differentiableAt_snd).pow (n + 1)
  have hQ_ham : ∀ n x,
      TauCeti.strongDualCotangentSymplecticForm.hamiltonianVectorField (Q n) x =
        (((n + 1 : ℝ) * (ev0 x.2) ^ n) • (![1, 0, 0] : V), 0) := by
    intro n x
    symm
    rw [TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
    intro v
    have hpow : HasDerivAt (fun r : ℝ ↦ r ^ (n + 1)) ((n + 1 : ℝ) * (ev0 x.2) ^ n) (ev0 x.2) := by
      simpa using hasDerivAt_pow (n + 1) (ev0 x.2)
    have hfd : HasFDerivAt (Q n)
        (((n + 1 : ℝ) * (ev0 x.2) ^ n) • (ev0.comp (ContinuousLinearMap.snd ℝ V _))) x := by
      have hlin : HasFDerivAt (fun z : V × StrongDual ℝ V ↦ ev0 z.2)
          (ev0.comp (ContinuousLinearMap.snd ℝ V _)) x :=
        ContinuousLinearMap.hasFDerivAt (ev0.comp (ContinuousLinearMap.snd ℝ V _))
      exact hpow.comp_hasFDerivAt x hlin
    rw [hfd.fderiv, TauCeti.strongDualCotangentSymplecticForm_apply]
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_snd', zero_apply, sub_zero, smul_eq_mul]
    rw [map_smul, smul_eq_mul]
    rfl
  have hinv : ∀ n m x,
      TauCeti.strongDualCotangentSymplecticForm.poissonBracket (Q n) (Q m) x = 0 := fun n m x ↦ by
    rw [TauCeti.SymplecticForm.poissonBracket_def, hQ_ham n x, hQ_ham m x,
      TauCeti.strongDualCotangentSymplecticForm_apply]
    simp
  have htrans := involutiveCharges_transfer_of_isSymplectomorphism
    TauCeti.strongDualCotangentSymplecticForm TauCeti.strongDualCotangentSymplecticForm
    e he Q H₁ hQ_diff (hQ_diff 1) hinv (fun n x ↦ hinv n 1 x)
  have hdist : ∀ n m : ℕ, n ≠ m → Q n ≠ Q m := by
    intro n m hnm heq
    let p2 : StrongDual ℝ V := (2 : ℝ) • negDot ![-1, 0, 0]
    have hp2 : ev0 p2 = 2 := by simp [ev0, p2, negDot, dotProduct, Fin.sum_univ_three]
    have hval := congrFun heq (0, p2)
    simp only [Q, hp2] at hval
    exact hnm (Nat.succ.inj ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 2)).injective hval))
  refine ⟨hS, hM, e, Q, H₁, he, ?_, hdist, htrans.1, htrans.2⟩
  filter_upwards [cotangentGenerating_symplectomorphism_transfer hS hM] with y ⟨L, hL, hLsymp, _⟩
  exact ⟨L, hL, hLsymp⟩

end Witnesses

end Papers.arxiv_2407_11636

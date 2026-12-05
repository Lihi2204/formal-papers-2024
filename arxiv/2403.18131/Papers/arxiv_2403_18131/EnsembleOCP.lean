module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke S. Baker, Andre Luiz P. de Lima,
   Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin, "Convergence of Iterative Quadratic
   Programming for Robust Fixed-Endpoint Transfer of Bilinear Systems", arXiv:2403.18131 (v1),
   https://arxiv.org/abs/2403.18131. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.Wronskian

/-!
# Bilinear Ensemble Dynamical Systems and Propagator Flows

This module formalizes the finite-dimensional bilinear control system and the two-parameter
continuous bilinear ensemble dynamical system from Section II-A (`\label{sec:bilinear_system}`)
of Luke S. Baker, Andre Luiz P. de Lima, Anatoly Zlotnik, Jr-Shin Li, and Michael J. Martin,
*"Convergence of Iterative Quadratic Programming for Robust Fixed-Endpoint Transfer of Bilinear
Systems"* (`arXiv:2403.18131v1`), in Lean with standard Lean axioms.

## Main declarations

* **Instantaneous generators**:
  - `Papers.«arxiv-2403.18131».OptimalControl.bilinearGen`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearGen_def`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearGen_apply`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearGen_zero`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearGen_mulVec`,
    `Papers.«arxiv-2403.18131».OptimalControl.transpose_bilinearGen`.
  - `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleGen`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleGen_def`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleGen_apply`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleGen_zero_control`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleGen_of_apply_eq_zero`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleGen_one_one`,
    `Papers.«arxiv-2403.18131».OptimalControl.transpose_bilinearEnsembleGen`.
* **Trajectory predicates and propagator flows**:
  - `Papers.«arxiv-2403.18131».OptimalControl.IsBilinearTrajectory`,
    `Papers.«arxiv-2403.18131».OptimalControl.isBilinearTrajectory_of_hasDerivAt`,
    `Papers.«arxiv-2403.18131».OptimalControl.continuousOn_of_isBilinearTrajectory`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearFlow`,
    `Papers.«arxiv-2403.18131».OptimalControl.hasDerivAt_bilinearFlow`,
    `Papers.«arxiv-2403.18131».OptimalControl.eq_bilinearFlow_of_hasDerivAt`,
    `Papers.«arxiv-2403.18131».OptimalControl.eq_bilinearFlow_of_isBilinearTrajectory`,
    `Papers.«arxiv-2403.18131».OptimalControl.existsUnique_bilinearTrajectory`.
  - `Papers.«arxiv-2403.18131».OptimalControl.IsBilinearEnsembleTrajectory`,
    `Papers.«arxiv-2403.18131».OptimalControl.isBilinearEnsembleTrajectory_of_hasDerivAt`,
    `Papers.«arxiv-2403.18131».OptimalControl.continuousOn_of_isBilinearEnsembleTrajectory`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsembleFlow`,
    `Papers.«arxiv-2403.18131».OptimalControl.hasDerivAt_bilinearEnsembleFlow`,
    `Papers.«arxiv-2403.18131».OptimalControl.eq_bilinearEnsembleFlow_of_hasDerivAt`,
    `OptimalControl.eq_bilinearEnsembleFlow_of_isBilinearEnsembleTrajectory`,
    `Papers.«arxiv-2403.18131».OptimalControl.existsUnique_bilinearEnsembleTrajectory`.
* **Invariance and conservation laws**:
  - `Papers.«arxiv-2403.18131».OptimalControl.isBilinearEnsembleTrajectory_const_of_mulVec_eq_zero`,
    `Papers.«arxiv-2403.18131».OptimalControl.bilinearEnsemble_eq_const_of_mulVec_eq_zero`.
  - `Papers.«arxiv-2403.18131».OptimalControl.norm_toLp_bilinearTrajectory_eq_init`,
    `Papers.«arxiv-2403.18131».OptimalControl.norm_toLp_bilinearEnsemble_eq_init`.

## Source correspondence

Coverage of Section II-A of `main.tex`:
- `\label{sec:bilinear_system}`, `\label{eq:bilinear_ensemble}` (two-parameter bilinear ensemble
  system): `bilinearEnsembleGen`, `IsBilinearEnsembleTrajectory`, `bilinearEnsembleFlow`,
  `existsUnique_bilinearEnsembleTrajectory`, `bilinearEnsemble_eq_const_of_mulVec_eq_zero`,
  `norm_toLp_bilinearEnsemble_eq_init`.
- `\label{eq:bilinear_ODE}` (finite-dimensional bilinear differential equation): `bilinearGen`,
  `IsBilinearTrajectory`, `bilinearFlow`, `existsUnique_bilinearTrajectory`,
  `norm_toLp_bilinearTrajectory_eq_init`.

## Formalization notes

None.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2403_18131

namespace OptimalControl

/-! ### Private Analytic and Matrix Helpers -/

private theorem eq_init_of_hasDerivWithinAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} (hT : 0 < T) {f : ℝ → E}
    (hf : ∀ t ∈ Icc 0 T, HasDerivWithinAt f 0 (Icc 0 T) t) {t : ℝ} (ht : t ∈ Icc 0 T) :
    f t = f 0 := by
  have huniq : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hdiff : DifferentiableOn ℝ f (Icc 0 T) := fun s hs ↦ (hf s hs).differentiableWithinAt
  have hfderiv : ∀ s ∈ Icc 0 T, fderivWithin ℝ f (Icc 0 T) s = 0 := fun s hs ↦
    ((hf s hs).hasFDerivWithinAt.congr_fderiv (by simp)).fderivWithin (huniq s hs)
  exact (convex_Icc 0 T).is_const_of_fderivWithin_eq_zero hdiff hfderiv ht (left_mem_Icc.2 hT.le)

private theorem continuous_mulVecCLM {n : ℕ} {M : ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hM : Continuous M) : Continuous (fun s ↦ (M s).mulVecLin.toContinuousLinearMap) := by
  let Φ : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] ((Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) :=
    { toFun N := N.mulVecLin.toContinuousLinearMap
      map_add' N₁ N₂ := by ext v j; simp
      map_smul' c N := by ext v j; simp }
  exact Φ.continuous_of_finiteDimensional.comp hM

private theorem dotProduct_mulVec_self_eq_zero_of_skewSymmetric {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : Mᵀ = -M) (v : Fin n → ℝ) : (M.mulVec v) ⬝ᵥ v = 0 := by
  have h : (M.mulVec v) ⬝ᵥ v = -((M.mulVec v) ⬝ᵥ v) := by
    calc (M.mulVec v) ⬝ᵥ v
        = v ⬝ᵥ (M.mulVec v) := dotProduct_comm _ _
      _ = (M.vecMul v) ⬝ᵥ v := Matrix.dotProduct_mulVec v M v
      _ = (Mᵀ.mulVec v) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = ((-M).mulVec v) ⬝ᵥ v := by rw [hM]
      _ = -((M.mulVec v) ⬝ᵥ v) := by rw [Matrix.neg_mulVec, neg_dotProduct]
  linarith

private theorem eq_linearPropagator_of_hasDerivWithinAt_mulVec {n : ℕ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hM : Continuous M) {T : ℝ} (hT : 0 < T)
    {x : ℝ → Fin n → ℝ} (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x ((M t).mulVec (x t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = TauCeti.linearPropagator (fun s ↦ (M s).mulVecLin.toContinuousLinearMap) t 0 (x 0) := by
  set L : ℝ → (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) := fun s ↦ (M s).mulVecLin.toContinuousLinearMap
  have hL : Continuous L := continuous_mulVecCLM hM
  set z : ℝ → Fin n → ℝ := fun s ↦ TauCeti.linearPropagator L 0 s (x s)
  have hz : ∀ s ∈ Icc 0 T, HasDerivWithinAt z 0 (Icc 0 T) s := by
    intro s hs
    have hprop := (TauCeti.hasDerivAt_linearPropagator_right hL 0 s).hasDerivWithinAt (s := Icc 0 T)
    have hx' : HasDerivWithinAt x (L s (x s)) (Icc 0 T) s := (hx s hs).congr_deriv (by simp [L])
    exact (hprop.clm_apply hx').congr_deriv
      (neg_add_cancel (TauCeti.linearPropagator L 0 s (L s (x s))))
  have hconst : z t = z 0 := eq_init_of_hasDerivWithinAt_zero hT hz ht
  have hz0 : z 0 = x 0 := by simp [z]
  have hswap := congrArg (fun v ↦ TauCeti.linearPropagator L t 0 v) (hconst.trans hz0)
  have hlhs : TauCeti.linearPropagator L t 0 (z t) = x t := by
    calc TauCeti.linearPropagator L t 0 (TauCeti.linearPropagator L 0 t (x t))
        = (TauCeti.linearPropagator L t 0 * TauCeti.linearPropagator L 0 t) (x t) := rfl
      _ = (1 : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (x t) := by
            rw [TauCeti.linearPropagator_mul_swap hL t 0]
      _ = x t := rfl
  exact hlhs.symm.trans hswap

private theorem norm_toLp_eq_init_of_skewSymmetric {n : ℕ} {T : ℝ}
    {M : ℝ → Matrix (Fin n) (Fin n) ℝ} (hskew : ∀ t ∈ Icc 0 T, (M t)ᵀ = -(M t)) (hT : 0 < T)
    {x : ℝ → Fin n → ℝ} (hx : ∀ t ∈ Icc 0 T, HasDerivWithinAt x ((M t).mulVec (x t)) (Icc 0 T) t)
    {t : ℝ} (ht : t ∈ Icc 0 T) : ‖WithLp.toLp 2 (x t)‖ = ‖WithLp.toLp 2 (x 0)‖ := by
  set φ : ℝ → ℝ := fun s ↦ ∑ j : Fin n, x s j * x s j
  have hφ : ∀ s ∈ Icc 0 T, HasDerivWithinAt φ 0 (Icc 0 T) s := by
    intro s hs
    have hcoord : ∀ j : Fin n, HasDerivWithinAt (fun τ ↦ x τ j * x τ j)
        (2 * (((M s).mulVec (x s)) j * x s j)) (Icc 0 T) s := fun j ↦ by
      have hj : HasDerivWithinAt (fun τ ↦ x τ j) (((M s).mulVec (x s)) j) (Icc 0 T) s :=
        ((hasDerivWithinAt_const s (Icc 0 T)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)).clm_apply
            (hx s hs)).congr_deriv (by simp)
      exact (hj.mul hj).congr_deriv (by ring)
    have hsum : HasDerivWithinAt φ
        (∑ j : Fin n, 2 * (((M s).mulVec (x s)) j * x s j)) (Icc 0 T) s :=
      (HasDerivWithinAt.sum fun j _ ↦ hcoord j).congr
        (fun τ _ ↦ (Finset.sum_apply τ Finset.univ fun j τ ↦ x τ j * x τ j).symm)
        (Finset.sum_apply s Finset.univ fun j τ ↦ x τ j * x τ j).symm
    refine hsum.congr_deriv ?_
    have hdot : ∑ j : Fin n, 2 * (((M s).mulVec (x s)) j * x s j) =
        2 * (((M s).mulVec (x s)) ⬝ᵥ x s) := by
      change ∑ j : Fin n, 2 * (((M s).mulVec (x s)) j * x s j) =
        2 * ∑ j : Fin n, ((M s).mulVec (x s)) j * x s j
      rw [Finset.mul_sum]
    rw [hdot, dotProduct_mulVec_self_eq_zero_of_skewSymmetric (hskew s hs), mul_zero]
  have hconst : φ t = φ 0 := eq_init_of_hasDerivWithinAt_zero hT hφ ht
  have hsq : ∀ s : ℝ, ‖WithLp.toLp 2 (x s)‖ ^ 2 = φ s := fun s ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [WithLp.ofLp_toLp, Real.norm_eq_abs, sq_abs, sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by rw [hsq t, hsq 0, hconst])

/-! ### Finite-Dimensional and Ensemble Bilinear Generators and Trajectories -/

section BilinearDynamics

/-- Instantaneous generator matrix `A + ∑ i, u i • B i` of a finite-dimensional real bilinear
control system driven by control vector `u : Fin m → ℝ`. -/
def bilinearGen {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin m → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + ∑ i, u i • B i

/-- Unfolded matrix formula for `bilinearGen`. -/
theorem bilinearGen_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) :
    bilinearGen A B u = A + ∑ i, u i • B i := by rfl

/-- Entrywise evaluation of `bilinearGen`. -/
@[simp, grind =]
theorem bilinearGen_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) (j k : Fin n) :
    bilinearGen A B u j k = A j k + ∑ i, u i * B i j k := by
  simp [bilinearGen_def, Matrix.sum_apply]

/-- At zero control input, `bilinearGen` reduces to the drift matrix `A`. -/
@[simp, grind =]
theorem bilinearGen_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) : bilinearGen A B 0 = A := by
  simp [bilinearGen_def]

/-- Matrix-vector action of `bilinearGen` on a state `v : Fin n → ℝ`. -/
theorem bilinearGen_mulVec {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) (v : Fin n → ℝ) :
    (bilinearGen A B u).mulVec v = A.mulVec v + ∑ i, u i • (B i).mulVec v := by
  ext j
  simp only [Matrix.mulVec, dotProduct, bilinearGen_apply, Pi.add_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Transpose of `bilinearGen` in terms of `Aᵀ` and `(B i)ᵀ`. -/
theorem transpose_bilinearGen {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (u : Fin m → ℝ) :
    (bilinearGen A B u)ᵀ = bilinearGen Aᵀ (fun i ↦ (B i)ᵀ) u := by
  ext j k
  simp only [Matrix.transpose_apply, bilinearGen_apply]

/-- Two-parameter ensemble generator matrix `α • A + β • ∑ i, U t i • B i` at time `t`, where `α`
scales the homogeneous drift `A` and `β` scales the bilinear control action of `U`. -/
def bilinearEnsembleGen {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α β t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  α • A + β • ∑ i, U t i • B i

/-- Unfolded matrix formula for `bilinearEnsembleGen`. -/
theorem bilinearEnsembleGen_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α β t : ℝ) :
    bilinearEnsembleGen A B U α β t = α • A + β • ∑ i, U t i • B i := by rfl

/-- Entrywise evaluation of `bilinearEnsembleGen`. -/
@[simp, grind =]
theorem bilinearEnsembleGen_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α β t : ℝ) (j k : Fin n) :
    bilinearEnsembleGen A B U α β t j k = α * A j k + β * ∑ i, U t i * B i j k := by
  simp [bilinearEnsembleGen_def, Matrix.sum_apply]

/-- Under the identically zero control function, `bilinearEnsembleGen` reduces to the
scaled drift matrix `α • A`. -/
@[simp, grind =]
theorem bilinearEnsembleGen_zero_control {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (α β t : ℝ) :
    bilinearEnsembleGen A B 0 α β t = α • A := by
  simp [bilinearEnsembleGen_def]

/-- Whenever the control vector vanishes at time `t`, `bilinearEnsembleGen` at `t`
equals `α • A`. -/
theorem bilinearEnsembleGen_of_apply_eq_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} {t : ℝ} (hUt : U t = 0)
    (α β : ℝ) : bilinearEnsembleGen A B U α β t = α • A := by
  simp [bilinearEnsembleGen_def, hUt]

/-- At unit ensemble parameters `α = 1` and `β = 1`, `bilinearEnsembleGen` coincides
with `bilinearGen` evaluated at `U t`. -/
@[simp]
theorem bilinearEnsembleGen_one_one {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (t : ℝ) :
    bilinearEnsembleGen A B U 1 1 t = bilinearGen A B (U t) := by
  simp [bilinearEnsembleGen_def, bilinearGen_def]

/-- Transpose of `bilinearEnsembleGen` in terms of `Aᵀ` and `(B i)ᵀ`. -/
theorem transpose_bilinearEnsembleGen {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α β t : ℝ) :
    (bilinearEnsembleGen A B U α β t)ᵀ = bilinearEnsembleGen Aᵀ (fun i ↦ (B i)ᵀ) U α β t := by
  ext j k
  simp only [Matrix.transpose_apply, bilinearEnsembleGen_apply]

/-- Predicate asserting that `x : ℝ → Fin n → ℝ` solves the finite-dimensional bilinear differential
equation `x' t = (bilinearGen A B (U t)).mulVec (x t)` within `[0, T]` at every `t ∈ [0, T]`. -/
def IsBilinearTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (T : ℝ) (x : ℝ → Fin n → ℝ) : Prop :=
  ∀ t ∈ Icc 0 T, HasDerivWithinAt x ((bilinearGen A B (U t)).mulVec (x t)) (Icc 0 T) t

/-- Unfolded definition of `IsBilinearTrajectory`. -/
theorem isBilinearTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (T : ℝ) (x : ℝ → Fin n → ℝ) :
    IsBilinearTrajectory A B U T x =
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x ((bilinearGen A B (U t)).mulVec (x t)) (Icc 0 T) t := by rfl

@[simp, grind =]
theorem isBilinearTrajectory_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (T : ℝ) (x : ℝ → Fin n → ℝ) :
    IsBilinearTrajectory A B U T x ↔
      ∀ t ∈ Icc 0 T, HasDerivWithinAt x ((bilinearGen A B (U t)).mulVec (x t)) (Icc 0 T) t := by rfl

/-- Every global `HasDerivAt` solution of the finite-dimensional bilinear system restricts to a
trajectory on `[0, T]`. -/
theorem isBilinearTrajectory_of_hasDerivAt {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x ((bilinearGen A B (U t)).mulVec (x t)) t) :
    IsBilinearTrajectory A B U T x :=
  fun t _ ↦ (hx t).hasDerivWithinAt

/-- Every trajectory satisfying `IsBilinearTrajectory` is continuous on `[0, T]`. -/
theorem continuousOn_of_isBilinearTrajectory {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsBilinearTrajectory A B U T x) : ContinuousOn x (Icc 0 T) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

/-- Predicate asserting that `X : ℝ → ℝ → ℝ → Fin n → ℝ` solves the two-parameter bilinear ensemble
differential equation `(d/dt) X(t; α, β) = (bilinearEnsembleGen A B U α β t).mulVec (X t α β)`
within `[0, T]` at every `t ∈ [0, T]`, `α ∈ [α_min, α_max]`, and `β ∈ [β_min, β_max]`. -/
def IsBilinearEnsembleTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α_min α_max β_min β_max T : ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) : Prop :=
  ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ∀ t ∈ Icc 0 T,
    HasDerivWithinAt (fun s ↦ X s α β)
      ((bilinearEnsembleGen A B U α β t).mulVec (X t α β)) (Icc 0 T) t

/-- Unfolded definition of `IsBilinearEnsembleTrajectory`. -/
theorem isBilinearEnsembleTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α_min α_max β_min β_max T : ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X =
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s ↦ X s α β)
          ((bilinearEnsembleGen A B U α β t).mulVec (X t α β)) (Icc 0 T) t := by rfl

@[simp, grind =]
theorem isBilinearEnsembleTrajectory_iff {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (α_min α_max β_min β_max T : ℝ)
    (X : ℝ → ℝ → ℝ → Fin n → ℝ) :
    IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ↔
      ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ∀ t ∈ Icc 0 T,
        HasDerivWithinAt (fun s ↦ X s α β)
          ((bilinearEnsembleGen A B U α β t).mulVec (X t α β)) (Icc 0 T) t := by rfl

/-- Every global `HasDerivAt` solution of the two-parameter bilinear ensemble equation restricts to
an ensemble trajectory on `[0, T]` over `[α_min, α_max] × [β_min, β_max]`. -/
theorem isBilinearEnsembleTrajectory_of_hasDerivAt {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} {α_min α_max β_min β_max T : ℝ}
    {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hX : ∀ α β t, HasDerivAt (fun s ↦ X s α β)
      ((bilinearEnsembleGen A B U α β t).mulVec (X t α β)) t) :
    IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X :=
  fun α _ β _ t _ ↦ (hX α β t).hasDerivWithinAt

/-- Every ensemble trajectory is continuous in time on `[0, T]` at each admissible `(α, β)`. -/
theorem continuousOn_of_isBilinearEnsembleTrajectory {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} {α_min α_max β_min β_max T : ℝ}
    {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hX : IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X)
    {α β : ℝ} (hα : α ∈ Icc α_min α_max) (hβ : β ∈ Icc β_min β_max) :
    ContinuousOn (fun t ↦ X t α β) (Icc 0 T) :=
  fun t ht ↦ (hX α hα β hβ t ht).continuousWithinAt

/-! ### Canonical Propagator Flows and Global Existence and Uniqueness -/

private theorem continuous_bilinearGen {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U) :
    Continuous (fun t ↦ bilinearGen A B (U t)) := by
  refine continuous_matrix fun j k ↦ ?_
  simp only [bilinearGen_apply]
  fun_prop

private theorem continuous_bilinearEnsembleGen {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U) (α β : ℝ) :
    Continuous (fun t ↦ bilinearEnsembleGen A B U α β t) := by
  refine continuous_matrix fun j k ↦ ?_
  simp only [bilinearEnsembleGen_apply]
  fun_prop

/-- Canonical global trajectory of the finite-dimensional bilinear system starting from `x₀` at
`t = 0`, constructed via `TauCeti.linearPropagator` of the continuous linear map induced by
`bilinearGen`. -/
noncomputable def bilinearFlow {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    Fin n → ℝ :=
  TauCeti.linearPropagator (fun s ↦ (bilinearGen A B (U s)).mulVecLin.toContinuousLinearMap) t 0 x₀

/-- Unfolded propagator formula for `bilinearFlow`. -/
theorem bilinearFlow_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (x₀ : Fin n → ℝ) (t : ℝ) :
    bilinearFlow A B U x₀ t = TauCeti.linearPropagator
      (fun s ↦ (bilinearGen A B (U s)).mulVecLin.toContinuousLinearMap) t 0 x₀ := by rfl

/-- At `t = 0`, `bilinearFlow` evaluates to the initial state `x₀`. -/
@[simp, grind =]
theorem bilinearFlow_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (x₀ : Fin n → ℝ) :
    bilinearFlow A B U x₀ 0 = x₀ := by simp [bilinearFlow_def]

/-- For a continuous control `U`, `bilinearFlow` satisfies the global bilinear
differential equation at every time `t : ℝ`. -/
theorem hasDerivAt_bilinearFlow {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    (x₀ : Fin n → ℝ) (t : ℝ) :
    HasDerivAt (bilinearFlow A B U x₀)
      ((bilinearGen A B (U t)).mulVec (bilinearFlow A B U x₀ t)) t := by
  have hM := continuous_mulVecCLM (continuous_bilinearGen A B hU)
  exact (TauCeti.hasDerivAt_linearPropagator_apply hM 0 x₀ t).congr_deriv
    (by simp [bilinearFlow_def])

/-- For a continuous control `U`, `bilinearFlow` satisfies `IsBilinearTrajectory` on `[0, T]`. -/
theorem isBilinearTrajectory_bilinearFlow {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    (T : ℝ) (x₀ : Fin n → ℝ) : IsBilinearTrajectory A B U T (bilinearFlow A B U x₀) :=
  isBilinearTrajectory_of_hasDerivAt (hasDerivAt_bilinearFlow A B hU x₀)

/-- Whole-line uniqueness for global `HasDerivAt` solutions of the finite-dimensional bilinear
differential equation via `TauCeti.eq_linearPropagator_apply`. -/
theorem eq_bilinearFlow_of_hasDerivAt {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : ∀ t, HasDerivAt x ((bilinearGen A B (U t)).mulVec (x t)) t) (hx₀ : x 0 = x₀) (t : ℝ) :
    x t = bilinearFlow A B U x₀ t := by
  have hM := continuous_mulVecCLM (continuous_bilinearGen A B hU)
  rw [← hx₀, bilinearFlow_def]
  exact TauCeti.eq_linearPropagator_apply hM (fun s ↦ (hx s).congr_deriv (by simp)) t 0

/-- Uniqueness on `[0, T]` (`0 < T`) for `IsBilinearTrajectory`: every solution `x`
with `x 0 = x₀` coincides with `bilinearFlow A B U x₀` throughout `[0, T]`. -/
theorem eq_bilinearFlow_of_isBilinearTrajectory {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    {T : ℝ} (hT : 0 < T) {x₀ : Fin n → ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsBilinearTrajectory A B U T x) (hx₀ : x 0 = x₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    x t = bilinearFlow A B U x₀ t := by
  rw [← hx₀, bilinearFlow_def]
  exact eq_linearPropagator_of_hasDerivWithinAt_mulVec (continuous_bilinearGen A B hU) hT hx ht

/-- Existence and uniqueness on `[0, T]` (`0 < T`) for the finite-dimensional bilinear initial value
problem under a continuous control `U`. -/
theorem existsUnique_bilinearTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    {T : ℝ} (hT : 0 < T) (x₀ : Fin n → ℝ) :
    ∃ x : ℝ → Fin n → ℝ, IsBilinearTrajectory A B U T x ∧ x 0 = x₀ ∧
      ∀ y : ℝ → Fin n → ℝ, IsBilinearTrajectory A B U T y → y 0 = x₀ →
        ∀ t ∈ Icc 0 T, y t = x t :=
  ⟨bilinearFlow A B U x₀, isBilinearTrajectory_bilinearFlow A B hU T x₀,
    bilinearFlow_zero A B U x₀,
    fun _ hy hy₀ _ ht ↦ eq_bilinearFlow_of_isBilinearTrajectory hU hT hy hy₀ ht⟩

/-- Canonical global ensemble trajectory starting from uniform initial state `X₀` at `t = 0`,
defined pointwise in `(α, β)` via `TauCeti.linearPropagator` of `bilinearEnsembleGen`. -/
noncomputable def bilinearEnsembleFlow {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (X₀ : Fin n → ℝ) (t α β : ℝ) :
    Fin n → ℝ :=
  TauCeti.linearPropagator
    (fun s ↦ (bilinearEnsembleGen A B U α β s).mulVecLin.toContinuousLinearMap) t 0 X₀

/-- Unfolded propagator formula for `bilinearEnsembleFlow`. -/
theorem bilinearEnsembleFlow_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (X₀ : Fin n → ℝ) (t α β : ℝ) :
    bilinearEnsembleFlow A B U X₀ t α β = TauCeti.linearPropagator
      (fun s ↦ (bilinearEnsembleGen A B U α β s).mulVecLin.toContinuousLinearMap) t 0 X₀ := by rfl

/-- At `t = 0`, `bilinearEnsembleFlow` evaluates to `X₀` for all `(α, β)`. -/
@[simp, grind =]
theorem bilinearEnsembleFlow_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (U : ℝ → Fin m → ℝ) (X₀ : Fin n → ℝ) (α β : ℝ) :
    bilinearEnsembleFlow A B U X₀ 0 α β = X₀ := by simp [bilinearEnsembleFlow_def]

/-- For a continuous control `U`, `bilinearEnsembleFlow` satisfies the global
two-parameter bilinear ensemble differential equation for all `α, β, t : ℝ`. -/
theorem hasDerivAt_bilinearEnsembleFlow {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    (X₀ : Fin n → ℝ) (α β t : ℝ) :
    HasDerivAt (fun s ↦ bilinearEnsembleFlow A B U X₀ s α β)
      ((bilinearEnsembleGen A B U α β t).mulVec (bilinearEnsembleFlow A B U X₀ t α β)) t := by
  have hM := continuous_mulVecCLM (continuous_bilinearEnsembleGen A B hU α β)
  exact (TauCeti.hasDerivAt_linearPropagator_apply hM 0 X₀ t).congr_deriv
    (by simp [bilinearEnsembleFlow_def])

/-- For a continuous control `U`, `bilinearEnsembleFlow` satisfies
`IsBilinearEnsembleTrajectory` over any parameter rectangle and horizon `T`. -/
theorem isBilinearEnsembleTrajectory_bilinearEnsembleFlow {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    (α_min α_max β_min β_max T : ℝ) (X₀ : Fin n → ℝ) :
    IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T (bilinearEnsembleFlow A B U X₀) :=
  isBilinearEnsembleTrajectory_of_hasDerivAt (hasDerivAt_bilinearEnsembleFlow A B hU X₀)

/-- Whole-line uniqueness for global `HasDerivAt` solutions of the two-parameter bilinear ensemble
equation via `TauCeti.eq_linearPropagator_apply`. -/
theorem eq_bilinearEnsembleFlow_of_hasDerivAt {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    {X₀ : Fin n → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ} {α β : ℝ}
    (hX : ∀ t, HasDerivAt (fun s ↦ X s α β)
      ((bilinearEnsembleGen A B U α β t).mulVec (X t α β)) t)
    (hX₀ : X 0 α β = X₀) (t : ℝ) : X t α β = bilinearEnsembleFlow A B U X₀ t α β := by
  have hM := continuous_mulVecCLM (continuous_bilinearEnsembleGen A B hU α β)
  rw [← hX₀, bilinearEnsembleFlow_def]
  exact TauCeti.eq_linearPropagator_apply hM (fun s ↦ (hX s).congr_deriv (by simp)) t 0

/-- Uniqueness on `[0, T]` (`0 < T`) for `IsBilinearEnsembleTrajectory`: any solution
`X` with `X 0 α β = X₀` agrees with `bilinearEnsembleFlow A B U X₀` at `(α, β)` for
all `t ∈ [0, T]`. -/
theorem eq_bilinearEnsembleFlow_of_isBilinearEnsembleTrajectory {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Fin m → Matrix (Fin n) (Fin n) ℝ}
    {U : ℝ → Fin m → ℝ} (hU : Continuous U) {α_min α_max β_min β_max T : ℝ} (hT : 0 < T)
    {X₀ : Fin n → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hX : IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X)
    {α β : ℝ} (hα : α ∈ Icc α_min α_max) (hβ : β ∈ Icc β_min β_max)
    (hX₀ : X 0 α β = X₀) {t : ℝ} (ht : t ∈ Icc 0 T) :
    X t α β = bilinearEnsembleFlow A B U X₀ t α β := by
  rw [← hX₀, bilinearEnsembleFlow_def]
  exact eq_linearPropagator_of_hasDerivWithinAt_mulVec
    (continuous_bilinearEnsembleGen A B hU α β) hT (hX α hα β hβ) ht

/-- Global existence and uniqueness on `[0, T]` (`0 < T`) for the two-parameter bilinear ensemble
initial value problem under a continuous open-loop control `U : ℝ → Fin m → ℝ`. -/
theorem existsUnique_bilinearEnsembleTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ} (hU : Continuous U)
    (α_min α_max β_min β_max : ℝ) {T : ℝ} (hT : 0 < T) (X₀ : Fin n → ℝ) :
    ∃ X : ℝ → ℝ → ℝ → Fin n → ℝ,
      IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X ∧
      (∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X 0 α β = X₀) ∧
      ∀ Y : ℝ → ℝ → ℝ → Fin n → ℝ,
        IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T Y →
        (∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, Y 0 α β = X₀) →
        ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, ∀ t ∈ Icc 0 T, Y t α β = X t α β :=
  ⟨bilinearEnsembleFlow A B U X₀,
    isBilinearEnsembleTrajectory_bilinearEnsembleFlow A B hU α_min α_max β_min β_max T X₀,
    fun α _ β _ ↦ bilinearEnsembleFlow_zero A B U X₀ α β,
    fun _ hY hY₀ α hα β hβ _ ht ↦
      eq_bilinearEnsembleFlow_of_isBilinearEnsembleTrajectory hU hT hY hα hβ (hY₀ α hα β hβ) ht⟩

/-! ### Zero-Input Equilibrium Invariance and Skew-Symmetric Norm Conservation -/

/-- If `X₀` is a zero-input equilibrium (`A.mulVec X₀ = 0`) and `U` vanishes on `[0, T]`, then the
constant ensemble state `fun _ _ _ ↦ X₀` satisfies `IsBilinearEnsembleTrajectory`. -/
theorem isBilinearEnsembleTrajectory_const_of_mulVec_eq_zero {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) {U : ℝ → Fin m → ℝ}
    (α_min α_max β_min β_max : ℝ) {T : ℝ} {X₀ : Fin n → ℝ}
    (hA : A.mulVec X₀ = 0) (hU : ∀ t ∈ Icc 0 T, U t = 0) :
    IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T (fun _ _ _ ↦ X₀) := by
  intro α _ β _ t ht
  rw [bilinearEnsembleGen_of_apply_eq_zero A B (hU t ht) α β, Matrix.smul_mulVec, hA, smul_zero]
  exact hasDerivWithinAt_const t (Icc 0 T) X₀

/-- Zero-input equilibrium invariance: when `0 < T`, `A.mulVec X₀ = 0`, and `U t = 0` on `[0, T]`,
every ensemble trajectory starting at `X 0 α β = X₀` remains identically equal to `X₀` across all
`t ∈ [0, T]` and `(α, β)` in the parameter rectangle. -/
theorem bilinearEnsemble_eq_const_of_mulVec_eq_zero {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ}
    {α_min α_max β_min β_max T : ℝ} {X₀ : Fin n → ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hT : 0 < T) (hA : A.mulVec X₀ = 0) (hU : ∀ t ∈ Icc 0 T, U t = 0)
    (hX : IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X)
    (hX₀ : ∀ α ∈ Icc α_min α_max, ∀ β ∈ Icc β_min β_max, X 0 α β = X₀)
    {α β t : ℝ} (hα : α ∈ Icc α_min α_max) (hβ : β ∈ Icc β_min β_max) (ht : t ∈ Icc 0 T) :
    X t α β = X₀ := by
  have hode : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun τ ↦ X τ α β) ((α • A).mulVec (X s α β)) (Icc 0 T) s := fun s hs ↦ by
    simpa only [bilinearEnsembleGen_of_apply_eq_zero A B (hU s hs) α β] using hX α hα β hβ s hs
  have hconst : ∀ s ∈ Icc 0 T,
      HasDerivWithinAt (fun _ : ℝ ↦ X₀) ((α • A).mulVec X₀) (Icc 0 T) s := fun s _ ↦ by
    rw [Matrix.smul_mulVec, hA, smul_zero]
    exact hasDerivWithinAt_const s (Icc 0 T) X₀
  have h1 := eq_linearPropagator_of_hasDerivWithinAt_mulVec
    (M := fun _ ↦ α • A) continuous_const hT hode ht
  have h2 := eq_linearPropagator_of_hasDerivWithinAt_mulVec
    (M := fun _ ↦ α • A) continuous_const hT hconst ht
  rw [hX₀ α hα β hβ] at h1
  exact h1.trans h2.symm

/-- Euclidean $L^2$ norm conservation for finite-dimensional bilinear trajectories when `A` and
every `B i` are skew-symmetric (`Aᵀ = -A`, `(B i)ᵀ = -B i`). -/
theorem norm_toLp_bilinearTrajectory_eq_init {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ} {T : ℝ} {x : ℝ → Fin n → ℝ}
    (hT : 0 < T) (hA : Aᵀ = -A) (hB : ∀ i, (B i)ᵀ = -(B i))
    (hx : IsBilinearTrajectory A B U T x) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖WithLp.toLp 2 (x t)‖ = ‖WithLp.toLp 2 (x 0)‖ := by
  refine norm_toLp_eq_init_of_skewSymmetric (fun s _ ↦ ?_) hT hx ht
  rw [transpose_bilinearGen, hA]
  ext j k
  simp only [bilinearGen_apply, Matrix.neg_apply, hB, mul_neg, Finset.sum_neg_distrib]
  ring

/-- Euclidean $L^2$ norm conservation for two-parameter bilinear ensemble trajectories when `A` and
every `B i` are skew-symmetric (`Aᵀ = -A`, `(B i)ᵀ = -B i`). -/
theorem norm_toLp_bilinearEnsemble_eq_init {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} {U : ℝ → Fin m → ℝ}
    {α_min α_max β_min β_max T : ℝ} {X : ℝ → ℝ → ℝ → Fin n → ℝ}
    (hT : 0 < T) (hA : Aᵀ = -A) (hB : ∀ i, (B i)ᵀ = -(B i))
    (hX : IsBilinearEnsembleTrajectory A B U α_min α_max β_min β_max T X)
    {α β t : ℝ} (hα : α ∈ Icc α_min α_max) (hβ : β ∈ Icc β_min β_max) (ht : t ∈ Icc 0 T) :
    ‖WithLp.toLp 2 (X t α β)‖ = ‖WithLp.toLp 2 (X 0 α β)‖ := by
  refine norm_toLp_eq_init_of_skewSymmetric (fun s _ ↦ ?_) hT (hX α hα β hβ) ht
  rw [transpose_bilinearEnsembleGen, hA]
  ext j k
  simp only [bilinearEnsembleGen_apply, Matrix.neg_apply, hB, mul_neg, Finset.sum_neg_distrib]
  ring

end BilinearDynamics

end OptimalControl

end Papers.arxiv_2403_18131

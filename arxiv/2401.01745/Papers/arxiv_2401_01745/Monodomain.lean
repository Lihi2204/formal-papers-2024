module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Rosilho de Souza, Marcus J. Grote,
   Simone Pezzuto, Rolf Krause, "Explicit stabilized multirate methods for the monodomain model
   in cardiac electrophysiology", arXiv:2401.01745, https://arxiv.org/abs/2401.01745. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.NumericalAnalysis.FiniteElement.LumpedMassGershgorin.Basic
public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.ExponentialIntegrator.PhiSeries
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev

/-!
# Cardiac Monodomain Model, Conductivity Tensor, and Semi-Discrete FSE Splitting

Formalization of the monodomain model and its three-way fast/slow/exponential splitting from
arXiv:2401.01745 (`src/intro.tex`, `src/monodomain.tex`, `src/num_exp.tex`), proved from standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `src/intro.tex`: `\label{eq:FSEeq}`, `\label{eq:def_fE}`.
* `src/monodomain.tex`: `\label{eq:monodomain}` (`monodomainEnergyForm`,
  `IsWeakMonodomainSolution`, `galerkin_projection_semidiscrete_potential`), Hodgkin–Huxley current
  (`src/monodomain.tex:37`).
* `src/num_exp.tex`: `\label{sec:fastl_LA_fibrosis}` (`src/num_exp.tex:606-653`).

## Formalization Notes

* `src/monodomain.tex:74`: claims `z_{E,∞}(V_m) = -α(V_m) (α(V_m) + β(V_m))⁻¹`, whereas the true
  steady state is `+α(V_m) (α(V_m) + β(V_m))⁻¹`. Refuted in
  `monodomain_gating_steady_state_sign_refuted` and repaired in
  `monodomain_gating_steady_state_identity`.
-/

public section

noncomputable section

open Matrix WithLp

namespace Papers.arxiv_2401_01745

/-! ### Abstract Three-Way FSE Splitting and Hodgkin–Huxley Gating Dynamics -/

section FSESplitting

/-- Autonomous three-way `F + S + E` splitting right-hand side `f_F(y) + f_S(y) + f_E(y)`. -/
def fseRHS {Y : Type*} [Add Y] (fF fS fE : Y → Y) (y : Y) : Y := fF y + fS y + fE y
theorem fseRHS_def {Y : Type*} [Add Y] (fF fS fE : Y → Y) :
    fseRHS fF fS fE = fun y ↦ fF y + fS y + fE y := (rfl)
@[simp, grind =] theorem fseRHS_apply {Y : Type*} [Add Y] (fF fS fE : Y → Y) (y : Y) :
    fseRHS fF fS fE y = fF y + fS y + fE y := (rfl)

/-- Non-autonomous three-way `F + S + E` right-hand side `f_F(t, y) + f_S(t, y) + f_E(t, y)`. -/
def fseTimeRHS {Y : Type*} [Add Y] (fF fS fE : ℝ → Y → Y) (t : ℝ) (y : Y) : Y :=
  fF t y + fS t y + fE t y
theorem fseTimeRHS_def {Y : Type*} [Add Y] (fF fS fE : ℝ → Y → Y) :
    fseTimeRHS fF fS fE = fun t y ↦ fF t y + fS t y + fE t y := (rfl)
@[simp, grind =] theorem fseTimeRHS_apply {Y : Type*} [Add Y] (fF fS fE : ℝ → Y → Y) (t : ℝ)
    (y : Y) : fseTimeRHS fF fS fE t y = fF t y + fS t y + fE t y := (rfl)

/-- Diagonal relaxation term `Λ(y)(y - y_∞(y))` with diagonal operator `Λ(y)`. -/
def diagonalRelaxationForce {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam yInf : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) : ι → ℝ := Matrix.diagonal (lam y) *ᵥ (y - yInf y)
theorem diagonalRelaxationForce_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam yInf : (ι → ℝ) → (ι → ℝ)) :
    diagonalRelaxationForce lam yInf = fun y ↦ Matrix.diagonal (lam y) *ᵥ (y - yInf y) := (rfl)
@[simp, grind =] theorem diagonalRelaxationForce_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (lam yInf : (ι → ℝ) → (ι → ℝ)) (y : ι → ℝ) (i : ι) :
    diagonalRelaxationForce lam yInf y i = lam y i * (y i - yInf y i) := by
  rw [diagonalRelaxationForce_def]; simp [Matrix.mulVec_diagonal]

section Gating
variable {κ : Type*} (α β : ℝ → κ → ℝ)

/-- Componentwise Hodgkin–Huxley gating right-hand side `α(V)(1 - z) - β(V) z`. -/
def gatingForce (V : ℝ) (z : κ → ℝ) : κ → ℝ := fun k ↦ α V k * (1 - z k) - β V k * z k
theorem gatingForce_def (V : ℝ) (z : κ → ℝ) :
    gatingForce α β V z = fun k ↦ α V k * (1 - z k) - β V k * z k := (rfl)
@[simp, grind =] theorem gatingForce_apply (V : ℝ) (z : κ → ℝ) (k : κ) :
    gatingForce α β V z k = α V k * (1 - z k) - β V k * z k := (rfl)

/-- Diagonal entries `-(α(V) + β(V))` of the gating relaxation matrix `Λ_E(V)`. -/
def gatingLambda (V : ℝ) : κ → ℝ := fun k ↦ -(α V k + β V k)
theorem gatingLambda_def (V : ℝ) : gatingLambda α β V = fun k ↦ -(α V k + β V k) := (rfl)
@[simp, grind =] theorem gatingLambda_apply (V : ℝ) (k : κ) :
    gatingLambda α β V k = -(α V k + β V k) := (rfl)

/-- Repaired gating steady-state vector `α(V) / (α(V) + β(V))`. -/
def gatingSteadyState (V : ℝ) : κ → ℝ := fun k ↦ α V k / (α V k + β V k)
theorem gatingSteadyState_def (V : ℝ) :
    gatingSteadyState α β V = fun k ↦ α V k / (α V k + β V k) := (rfl)
@[simp, grind =] theorem gatingSteadyState_apply (V : ℝ) (k : κ) :
    gatingSteadyState α β V k = α V k / (α V k + β V k) := (rfl)

/-- Exact gating steady-state identity: when `α(V)_k + β(V)_k ≠ 0`,
`Λ_E(V)_k (z_k - z_{E,∞}(V)_k)` with `z_{E,∞} = +α / (α + β)` equals
`α(V)_k (1 - z_k) - β(V)_k z_k`. -/
theorem monodomain_gating_steady_state_identity (V : ℝ) (z : κ → ℝ) {k : κ}
    (hsum : α V k + β V k ≠ 0) :
    gatingLambda α β V k * (z k - gatingSteadyState α β V k) = gatingForce α β V z k := by
  simp only [gatingLambda_apply, gatingSteadyState_apply, gatingForce_apply]
  field_simp [hsum]; ring

/-- Under nonnegative rates with positive sum, the steady-state gating value lies in `[0, 1]`. -/
theorem gatingSteadyState_mem_unitInterval (V : ℝ) {k : κ} (hα : 0 ≤ α V k) (hβ : 0 ≤ β V k)
    (hsum : 0 < α V k + β V k) : gatingSteadyState α β V k ∈ Set.Icc (0 : ℝ) 1 := by
  rw [gatingSteadyState_apply, Set.mem_Icc]
  exact ⟨div_nonneg hα hsum.le, (div_le_one hsum).mpr (by linarith)⟩

/-- Disproof of the sign in the negated steady-state formula `z_{E,∞} = -α (α + β)⁻¹`:
whenever `α(V)_i ≠ 0` and `α(V)_i + β(V)_i ≠ 0`, the negated expression differs from
`α(V)_i (α(V)_i + β(V)_i)⁻¹` and fails to reproduce `α(V)_i (1 - z_i) - β(V)_i z_i`. -/
theorem monodomain_gating_steady_state_sign_refuted (V : ℝ) (z : κ → ℝ) (i : κ)
    (hα : α V i ≠ 0) (hsum : α V i + β V i ≠ 0) :
    -(α V i * (α V i + β V i)⁻¹) ≠ α V i * (α V i + β V i)⁻¹ ∧
      gatingLambda α β V i * (z i - -(α V i * (α V i + β V i)⁻¹)) ≠ gatingForce α β V z i := by
  have hinv : α V i * (α V i + β V i)⁻¹ ≠ 0 := mul_ne_zero hα (inv_ne_zero hsum)
  have hneq : -(α V i * (α V i + β V i)⁻¹) ≠ α V i * (α V i + β V i)⁻¹ := fun h ↦ hinv (by linarith)
  refine ⟨hneq, fun h ↦ ?_⟩
  have htrue := monodomain_gating_steady_state_identity α β V z hsum
  have hprod : gatingLambda α β V i *
      (-(α V i * (α V i + β V i)⁻¹) - gatingSteadyState α β V i) = 0 := by
    nlinarith [sub_eq_zero.mpr (h.trans htrue.symm)]
  rcases mul_eq_zero.mp hprod with hlam | hst
  · exact hsum (neg_eq_zero.mp (by simpa [gatingLambda_apply] using hlam))
  · rw [gatingSteadyState_apply, div_eq_mul_inv] at hst; exact hneq (sub_eq_zero.mp hst)

end Gating

/-- Vectorized diagonal form of the gating steady-state identity using `Matrix.diagonal`. -/
theorem gatingForce_eq_diagonal_mulVec {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α β : ℝ → κ → ℝ) (V : ℝ) (z : κ → ℝ) (hsum : ∀ k, α V k + β V k ≠ 0) :
    Matrix.diagonal (gatingLambda α β V) *ᵥ (z - gatingSteadyState α β V) =
      gatingForce α β V z := by
  ext k; rw [Matrix.mulVec_diagonal]; exact monodomain_gating_steady_state_identity α β V z (hsum k)

/-- Identification of `gatingForce` with `diagonalRelaxationForce` for frozen potential `V`. -/
theorem gatingForce_eq_diagonalRelaxationForce {κ : Type*} [Fintype κ] [DecidableEq κ]
    (α β : ℝ → κ → ℝ) (V : ℝ) (z : κ → ℝ) (hsum : ∀ k, α V k + β V k ≠ 0) :
    diagonalRelaxationForce (fun _ ↦ gatingLambda α β V) (fun _ ↦ gatingSteadyState α β V) z =
      gatingForce α β V z := by
  rw [diagonalRelaxationForce_def]; exact gatingForce_eq_diagonal_mulVec α β V z hsum

/-- Concrete positive-rate witness showing that the negated steady-state formula gives `-1 / 2`
and fails the gating identity, while `+α / (α + β) = 1 / 2` succeeds. -/
theorem exists_gating_steady_state_sign_counterexample :
    ∃ (α β : ℝ → Fin 1 → ℝ) (V : ℝ) (z : Fin 1 → ℝ),
      (0 < α V 0 ∧ 0 < β V 0) ∧ -(α V 0 * (α V 0 + β V 0)⁻¹) < 0 ∧
        gatingLambda α β V 0 * (z 0 - -(α V 0 * (α V 0 + β V 0)⁻¹)) ≠ gatingForce α β V z 0 ∧
        gatingLambda α β V 0 * (z 0 - gatingSteadyState α β V 0) = gatingForce α β V z 0 := by
  let α : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let β : ℝ → Fin 1 → ℝ := fun _ _ ↦ 1
  let z : Fin 1 → ℝ := fun _ ↦ 1 / 2
  refine ⟨α, β, 0, z, ⟨by norm_num [α], by norm_num [β]⟩, by norm_num [α, β],
    (monodomain_gating_steady_state_sign_refuted α β 0 z 0
      (by norm_num [α]) (by norm_num [α, β])).2,
    monodomain_gating_steady_state_identity α β 0 z (by norm_num [α, β])⟩

/-- Exponential Euler step identity for a scalar diagonal gating rate using `phiSeries 1`. -/
theorem gatingExpEuler_eq (dt lam z zInf : ℝ) :
    z + dt * (NumericalAnalysis.phiSeries 1 (dt * lam) * (lam * (z - zInf))) =
      z + (Real.exp (dt * lam) - 1) * (z - zInf) := by
  have hmul : (dt * lam) * NumericalAnalysis.phiSeries 1 (dt * lam) = Real.exp (dt * lam) - 1 := by
    simpa [NumericalAnalysis.phiSeries_zero, Real.exp_eq_exp_ℝ] using
      NumericalAnalysis.mul_phiSeries_succ 0 (dt * lam)
  calc z + dt * (NumericalAnalysis.phiSeries 1 (dt * lam) * (lam * (z - zInf)))
      = z + ((dt * lam) * NumericalAnalysis.phiSeries 1 (dt * lam)) * (z - zInf) := by ring
    _ = z + (Real.exp (dt * lam) - 1) * (z - zInf) := by rw [hmul]

end FSESplitting

/-! ### Anisotropic Myocardial Conductivity Tensor and Fibrosis -/

section ConductivityTensor

/-- Harmonic mean conductivity `σ_i σ_e / (σ_i + σ_e)`. -/
def harmonicConductivity (σi σe : ℝ) : ℝ := σi * σe / (σi + σe)
theorem harmonicConductivity_def : harmonicConductivity = fun σi σe ↦ σi * σe / (σi + σe) := (rfl)
@[simp, grind =] theorem harmonicConductivity_apply (σi σe : ℝ) :
    harmonicConductivity σi σe = σi * σe / (σi + σe) := (rfl)

/-- Positivity of `harmonicConductivity` when both conductivities are positive. -/
theorem harmonicConductivity_pos {σi σe : ℝ} (hi : 0 < σi) (he : 0 < σe) :
    0 < harmonicConductivity σi σe := by
  rw [harmonicConductivity_apply]; exact div_pos (mul_pos hi he) (add_pos hi he)

section TensorProps
variable {ι : Type*}

/-- Anisotropic myocardial conductivity tensor
`σ_ℓ (a_ℓ ⊗ a_ℓ) + σ_t (a_t ⊗ a_t) + σ_n (I - a_ℓ ⊗ a_ℓ - a_t ⊗ a_t)`. -/
def monodomainConductivityTensor [DecidableEq ι] (σl σt σn : ℝ) (al at_ : ι → ℝ) :
    Matrix ι ι ℝ :=
  σl • Matrix.vecMulVec al al + σt • Matrix.vecMulVec at_ at_ +
    σn • ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec al al - Matrix.vecMulVec at_ at_)
theorem monodomainConductivityTensor_def [DecidableEq ι] :
    (monodomainConductivityTensor : ℝ → ℝ → ℝ → (ι → ℝ) → (ι → ℝ) → Matrix ι ι ℝ) =
      fun σl σt σn al at_ ↦ σl • Matrix.vecMulVec al al + σt • Matrix.vecMulVec at_ at_ +
        σn • ((1 : Matrix ι ι ℝ) - Matrix.vecMulVec al al - Matrix.vecMulVec at_ at_) := (rfl)
@[simp, grind =] theorem monodomainConductivityTensor_apply [DecidableEq ι]
    (σl σt σn : ℝ) (al at_ : ι → ℝ) (i j : ι) :
    monodomainConductivityTensor σl σt σn al at_ i j = σl * (al i * al j) +
      σt * (at_ i * at_ j) + σn * ((if i = j then 1 else 0) - al i * al j - at_ i * at_ j) := by
  rw [monodomainConductivityTensor_def]; simp [Matrix.vecMulVec_apply, Matrix.one_apply]

/-- The myocardial conductivity tensor is symmetric for any fiber/sheet vectors and scalars. -/
theorem isSymm_monodomainConductivityTensor [DecidableEq ι] (σl σt σn : ℝ) (al at_ : ι → ℝ) :
    (monodomainConductivityTensor σl σt σn al at_).IsSymm := by
  refine IsSymm.ext fun i j ↦ ?_; simp only [monodomainConductivityTensor_apply, eq_comm]; ring

private theorem dotProduct_vecMulVec_mulVec [Fintype ι] (a v : ι → ℝ) :
    v ⬝ᵥ (Matrix.vecMulVec a a *ᵥ v) = (a ⬝ᵥ v) ^ 2 := by
  have hmul : Matrix.vecMulVec a a *ᵥ v = (a ⬝ᵥ v) • a := by
    ext i; simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul, dotProduct_smul, smul_eq_mul, dotProduct_comm v a]; ring

private theorem dotProduct_normalResidual_self [Fintype ι] {al at_ : ι → ℝ} (hal : al ⬝ᵥ al = 1)
    (hat : at_ ⬝ᵥ at_ = 1) (horth : al ⬝ᵥ at_ = 0) (v : ι → ℝ) :
    let w := v - (al ⬝ᵥ v) • al - (at_ ⬝ᵥ v) • at_
    w ⬝ᵥ w = v ⬝ᵥ v - (al ⬝ᵥ v) ^ 2 - (at_ ⬝ᵥ v) ^ 2 := by
  intro w; dsimp [w]
  simp only [dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [hal, hat, horth, dotProduct_comm at_ al, horth, dotProduct_comm v al, dotProduct_comm v at_]
  ring

/-- Exact orthogonal quadratic-form decomposition of the conductivity tensor for orthonormal
fiber and sheet directions `a_ℓ` and `a_t`. -/
theorem dotProduct_mulVec_monodomainConductivityTensor [Fintype ι] [DecidableEq ι] (σl σt σn : ℝ)
    {al at_ : ι → ℝ} (hal : al ⬝ᵥ al = 1) (hat : at_ ⬝ᵥ at_ = 1) (horth : al ⬝ᵥ at_ = 0)
    (v : ι → ℝ) : let w := v - (al ⬝ᵥ v) • al - (at_ ⬝ᵥ v) • at_
    v ⬝ᵥ (monodomainConductivityTensor σl σt σn al at_ *ᵥ v) =
      σl * (al ⬝ᵥ v) ^ 2 + σt * (at_ ⬝ᵥ v) ^ 2 + σn * (w ⬝ᵥ w) := by
  intro w; rw [monodomainConductivityTensor_def]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_mulVec]
  rw [dotProduct_normalResidual_self hal hat horth v]

/-- Euclidean-space norm form of the quadratic decomposition for `monodomainConductivityTensor`. -/
theorem dotProduct_mulVec_monodomainConductivityTensor_norm [Fintype ι] [DecidableEq ι]
    (σl σt σn : ℝ) {al at_ : ι → ℝ} (hal : al ⬝ᵥ al = 1) (hat : at_ ⬝ᵥ at_ = 1)
    (horth : al ⬝ᵥ at_ = 0) (v : ι → ℝ) :
    v ⬝ᵥ (monodomainConductivityTensor σl σt σn al at_ *ᵥ v) =
      σl * (al ⬝ᵥ v) ^ 2 + σt * (at_ ⬝ᵥ v) ^ 2 +
        σn * ‖WithLp.toLp 2 (v - (al ⬝ᵥ v) • al - (at_ ⬝ᵥ v) • at_)‖ ^ 2 := by
  rw [dotProduct_mulVec_monodomainConductivityTensor σl σt σn hal hat horth v]
  congr 2; rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]

/-- Positive semidefiniteness of `monodomainConductivityTensor` for nonnegative conductivities
and orthonormal directions. -/
theorem posSemidef_monodomainConductivityTensor [Fintype ι] [DecidableEq ι] {σl σt σn : ℝ}
    (hl : 0 ≤ σl) (ht : 0 ≤ σt) (hn : 0 ≤ σn) {al at_ : ι → ℝ} (hal : al ⬝ᵥ al = 1)
    (hat : at_ ⬝ᵥ at_ = 1) (horth : al ⬝ᵥ at_ = 0) :
    (monodomainConductivityTensor σl σt σn al at_).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_monodomainConductivityTensor σl σt σn al at_)) fun v ↦ ?_
  rw [star_trivial, dotProduct_mulVec_monodomainConductivityTensor_norm σl σt σn hal hat horth v]
  positivity

/-- Positive definiteness of `monodomainConductivityTensor` for positive conductivities and
orthonormal fiber and sheet directions `a_ℓ, a_t`. -/
theorem posDef_monodomainConductivityTensor [Fintype ι] [DecidableEq ι] {σl σt σn : ℝ}
    (hl : 0 < σl) (ht : 0 < σt) (hn : 0 < σn) {al at_ : ι → ℝ} (hal : al ⬝ᵥ al = 1)
    (hat : at_ ⬝ᵥ at_ = 1) (horth : al ⬝ᵥ at_ = 0) :
    (monodomainConductivityTensor σl σt σn al at_).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos
    (isHermitian_iff_isSymm.mpr (isSymm_monodomainConductivityTensor σl σt σn al at_)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_mulVec_monodomainConductivityTensor σl σt σn hal hat horth v]
  set w := v - (al ⬝ᵥ v) • al - (at_ ⬝ᵥ v) • at_
  have hw_nn : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  by_cases h1 : al ⬝ᵥ v ≠ 0
  · nlinarith [mul_pos hl (sq_pos_of_ne_zero h1), mul_nonneg ht.le (sq_nonneg (at_ ⬝ᵥ v)),
      mul_nonneg hn.le hw_nn]
  · by_cases h2 : at_ ⬝ᵥ v ≠ 0
    · nlinarith [mul_pos ht (sq_pos_of_ne_zero h2), mul_nonneg hl.le (sq_nonneg (al ⬝ᵥ v)),
        mul_nonneg hn.le hw_nn]
    · push Not at h1 h2
      have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by
        have hv_eq : v = w + (al ⬝ᵥ v) • al + (at_ ⬝ᵥ v) • at_ := by dsimp [w]; abel
        rw [hv_eq, hw0, h1, h2]; simp
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hw_ne
      have hw_pos : 0 < w ⬝ᵥ w := lt_of_lt_of_le (mul_self_pos.mpr hi) <|
        Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (w j)) (Finset.mem_univ i)
      nlinarith [mul_pos hn hw_pos, mul_nonneg hl.le (sq_nonneg (al ⬝ᵥ v)),
        mul_nonneg ht.le (sq_nonneg (at_ ⬝ᵥ v))]

end TensorProps

/-- Thresholded transverse conductivity modeling fibrosis (`σ_t = 0` when `u(x) > q`). -/
def fibroticTransverseConductivity (σt q u_x : ℝ) : ℝ := if q < u_x then 0 else σt
theorem fibroticTransverseConductivity_def :
    fibroticTransverseConductivity = fun σt q u_x ↦ if q < u_x then 0 else σt := (rfl)
@[simp, grind =] theorem fibroticTransverseConductivity_apply (σt q u_x : ℝ) :
    fibroticTransverseConductivity σt q u_x = if q < u_x then 0 else σt := (rfl)

section FibroticTensor
variable {X ι : Type*}

/-- Fibrotic conductivity tensor field setting transverse conductivity to `0` where `u(x) > q`. -/
def fibroticConductivityTensor [DecidableEq ι] (σl σt σn q : ℝ) (u : X → ℝ) (al at_ : X → ι → ℝ)
    (x : X) : Matrix ι ι ℝ :=
  monodomainConductivityTensor σl (fibroticTransverseConductivity σt q (u x)) σn (al x) (at_ x)
theorem fibroticConductivityTensor_def [DecidableEq ι] (σl σt σn q : ℝ) (u : X → ℝ)
    (al at_ : X → ι → ℝ) : fibroticConductivityTensor σl σt σn q u al at_ = fun x ↦
      monodomainConductivityTensor σl (fibroticTransverseConductivity σt q (u x))
        σn (al x) (at_ x) := (rfl)
@[simp, grind =] theorem fibroticConductivityTensor_apply [DecidableEq ι] (σl σt σn q : ℝ)
    (u : X → ℝ) (al at_ : X → ι → ℝ) (x : X) :
    fibroticConductivityTensor σl σt σn q u al at_ x = monodomainConductivityTensor σl
      (fibroticTransverseConductivity σt q (u x)) σn (al x) (at_ x) := (rfl)

/-- Symmetry of `fibroticConductivityTensor` at every point. -/
theorem isSymm_fibroticConductivityTensor [DecidableEq ι] (σl σt σn q : ℝ) (u : X → ℝ)
    (al at_ : X → ι → ℝ) (x : X) : (fibroticConductivityTensor σl σt σn q u al at_ x).IsSymm :=
  isSymm_monodomainConductivityTensor _ _ _ _ _

/-- Positive semidefiniteness of `fibroticConductivityTensor` when `σ_ℓ, σ_n > 0`, `σ_t ≥ 0`,
and the fiber/sheet directions are orthonormal. -/
theorem posSemidef_fibroticConductivityTensor [Fintype ι] [DecidableEq ι] {σl σt σn : ℝ}
    (hl : 0 < σl) (ht : 0 ≤ σt) (hn : 0 < σn) (q : ℝ) (u : X → ℝ) {al at_ : X → ι → ℝ} (x : X)
    (hal : al x ⬝ᵥ al x = 1) (hat : at_ x ⬝ᵥ at_ x = 1) (horth : al x ⬝ᵥ at_ x = 0) :
    (fibroticConductivityTensor σl σt σn q u al at_ x).PosSemidef := by
  have hfib : 0 ≤ fibroticTransverseConductivity σt q (u x) := by
    rw [fibroticTransverseConductivity_apply]; split_ifs <;> linarith
  exact posSemidef_monodomainConductivityTensor hl.le hfib hn.le hal hat horth

/-- Positive semidefiniteness in the fibrotic region `u(x) > q` requiring only `σ_ℓ, σ_n > 0`. -/
theorem posSemidef_fibroticConductivityTensor_of_gt [Fintype ι] [DecidableEq ι] {σl σn : ℝ}
    (hl : 0 < σl) (hn : 0 < σn) (σt q : ℝ) (u : X → ℝ) {al at_ : X → ι → ℝ} {x : X}
    (hfib : q < u x) (hal : al x ⬝ᵥ al x = 1) (hat : at_ x ⬝ᵥ at_ x = 1)
    (horth : al x ⬝ᵥ at_ x = 0) :
    (fibroticConductivityTensor σl σt σn q u al at_ x).PosSemidef := by
  rw [fibroticConductivityTensor_apply, fibroticTransverseConductivity_apply]
  simp only [hfib, ↓reduceIte]
  exact posSemidef_monodomainConductivityTensor hl.le le_rfl hn.le hal hat horth

/-- Zero cross-fiber quadratic form `a_t(x)ᵀ D_fib(x) a_t(x) = 0` when `u(x) > q`. -/
theorem dotProduct_fibroticConductivityTensor_transverse_eq_zero [Fintype ι] [DecidableEq ι]
    (σl σt σn q : ℝ) (u : X → ℝ) {al at_ : X → ι → ℝ} {x : X} (hfib : q < u x)
    (hal : al x ⬝ᵥ al x = 1) (hat : at_ x ⬝ᵥ at_ x = 1) (horth : al x ⬝ᵥ at_ x = 0) :
    at_ x ⬝ᵥ (fibroticConductivityTensor σl σt σn q u al at_ x *ᵥ at_ x) = 0 := by
  rw [fibroticConductivityTensor_apply, fibroticTransverseConductivity_apply]
  simp only [hfib, ↓reduceIte,
    dotProduct_mulVec_monodomainConductivityTensor σl 0 σn hal hat horth (at_ x)]
  have hzero : at_ x - (al x ⬝ᵥ at_ x) • al x - (at_ x ⬝ᵥ at_ x) • at_ x = 0 := by
    rw [horth, hat]; simp
  rw [hzero, horth, hat]; simp

end FibroticTensor

end ConductivityTensor

/-! ### Physical Parameters and Hodgkin–Huxley Ionic Current -/

section ParametersAndIonic

/-- Membrane surface-to-volume ratio parameter `χ = 140 mm⁻¹`. -/
def table1Chi : ℝ := 140
theorem table1Chi_def : table1Chi = 140 := (rfl)
/-- Cell membrane electrical capacitance `C_m = 0.01 μF / mm²`. -/
def table1Cm : ℝ := 0.01
theorem table1Cm_def : table1Cm = 0.01 := (rfl)
/-- Intracellular longitudinal conductivity `σ_ℓ^i = 0.17 mS / mm`. -/
def table1SigmaLi : ℝ := 0.17
theorem table1SigmaLi_def : table1SigmaLi = 0.17 := (rfl)
/-- Intracellular transverse conductivity `σ_t^i = 0.019 mS / mm`. -/
def table1SigmaTi : ℝ := 0.019
theorem table1SigmaTi_def : table1SigmaTi = 0.019 := (rfl)
/-- Intracellular normal conductivity `σ_n^i = 0.019 mS / mm`. -/
def table1SigmaNi : ℝ := 0.019
theorem table1SigmaNi_def : table1SigmaNi = 0.019 := (rfl)
/-- Extracellular longitudinal conductivity `σ_ℓ^e = 0.62 mS / mm`. -/
def table1SigmaLe : ℝ := 0.62
theorem table1SigmaLe_def : table1SigmaLe = 0.62 := (rfl)
/-- Extracellular transverse conductivity `σ_t^e = 0.24 mS / mm`. -/
def table1SigmaTe : ℝ := 0.24
theorem table1SigmaTe_def : table1SigmaTe = 0.24 := (rfl)
/-- Extracellular normal conductivity `σ_n^e = 0.24 mS / mm`. -/
def table1SigmaNe : ℝ := 0.24
theorem table1SigmaNe_def : table1SigmaNe = 0.24 := (rfl)
/-- Effective longitudinal monodomain conductivity `σ_ℓ`. -/
def table1SigmaL : ℝ := harmonicConductivity table1SigmaLi table1SigmaLe
theorem table1SigmaL_def : table1SigmaL = harmonicConductivity table1SigmaLi table1SigmaLe := (rfl)
/-- Effective transverse monodomain conductivity `σ_t`. -/
def table1SigmaT : ℝ := harmonicConductivity table1SigmaTi table1SigmaTe
theorem table1SigmaT_def : table1SigmaT = harmonicConductivity table1SigmaTi table1SigmaTe := (rfl)
/-- Effective normal monodomain conductivity `σ_n`. -/
def table1SigmaN : ℝ := harmonicConductivity table1SigmaNi table1SigmaNe
theorem table1SigmaN_def : table1SigmaN = harmonicConductivity table1SigmaNi table1SigmaNe := (rfl)

/-- Strict positivity of `table1Chi`. -/
theorem table1Chi_pos : 0 < table1Chi := by norm_num [table1Chi_def]
/-- Strict positivity of `table1Cm`. -/
theorem table1Cm_pos : 0 < table1Cm := by norm_num [table1Cm_def]

/-- Strict positivity of the effective monodomain conductivities `σ_ℓ, σ_t, σ_n`. -/
theorem table1Sigma_pos : 0 < table1SigmaL ∧ 0 < table1SigmaT ∧ 0 < table1SigmaN := by
  refine ⟨harmonicConductivity_pos ?_ ?_, harmonicConductivity_pos ?_ ?_,
    harmonicConductivity_pos ?_ ?_⟩ <;> norm_num [table1SigmaLi_def, table1SigmaLe_def,
      table1SigmaTi_def, table1SigmaTe_def, table1SigmaNi_def, table1SigmaNe_def]

/-- Positive definiteness of the myocardial conductivity tensor for calibrated conductivities and
any orthonormal fiber/sheet pair in `ℝ³`. -/
theorem posDef_table1ConductivityTensor {al at_ : Fin 3 → ℝ}
    (hal : al ⬝ᵥ al = 1) (hat : at_ ⬝ᵥ at_ = 1) (horth : al ⬝ᵥ at_ = 0) :
    (monodomainConductivityTensor table1SigmaL table1SigmaT table1SigmaN al at_).PosDef :=
  posDef_monodomainConductivityTensor
    table1Sigma_pos.1 table1Sigma_pos.2.1 table1Sigma_pos.2.2 hal hat horth

/-- Archetypal Hodgkin–Huxley transmembrane ionic current density
`g_Na m³ h (V_m - V_Na) + g_K n⁴ (V_m - V_K) + g_leak (V_m - V_leak)` for `z_E = (m, h, n)`. -/
def hhIonicCurrent (gNa gK gLeak VNa VK VLeak Vm : ℝ) (zE : Fin 3 → ℝ) : ℝ :=
  gNa * (zE 0) ^ 3 * zE 1 * (Vm - VNa) + gK * (zE 2) ^ 4 * (Vm - VK) + gLeak * (Vm - VLeak)
theorem hhIonicCurrent_def (gNa gK gLeak VNa VK VLeak : ℝ) :
    hhIonicCurrent gNa gK gLeak VNa VK VLeak = fun Vm zE ↦
      gNa * (zE 0) ^ 3 * zE 1 * (Vm - VNa) + gK * (zE 2) ^ 4 * (Vm - VK) +
        gLeak * (Vm - VLeak) := (rfl)
@[simp, grind =] theorem hhIonicCurrent_apply (gNa gK gLeak VNa VK VLeak Vm : ℝ)
    (zE : Fin 3 → ℝ) : hhIonicCurrent gNa gK gLeak VNa VK VLeak Vm zE =
      gNa * (zE 0) ^ 3 * zE 1 * (Vm - VNa) + gK * (zE 2) ^ 4 * (Vm - VK) +
        gLeak * (Vm - VLeak) := (rfl)

end ParametersAndIonic

/-! ### Semi-Discrete FE Monodomain System and Lumped-Mass Dissipativity -/

section SemidiscreteSystem

/-- Canonical `WithLp 2` product normed vector space for semi-discrete monodomain states
`y = (V_m, z_E, z_S)` over spatial DOFs `ι`, gating indices `κ`, and slow indices `σ`. -/
abbrev MonodomainState (ι κ σ : Type*) :=
  WithLp 2 ((ι → ℝ) × WithLp 2 ((ι → κ → ℝ) × (ι → σ → ℝ)))

section StateAccessors
variable {ι κ σ : Type*}

/-- Construct a `MonodomainState` from potential, gating, and slow vectors. -/
def mkMonodomainState (V : ι → ℝ) (zE : ι → κ → ℝ) (zS : ι → σ → ℝ) : MonodomainState ι κ σ :=
  WithLp.toLp 2 (V, WithLp.toLp 2 (zE, zS))
theorem mkMonodomainState_def :
    (mkMonodomainState : (ι → ℝ) → (ι → κ → ℝ) → (ι → σ → ℝ) → MonodomainState ι κ σ) =
      fun V zE zS ↦ WithLp.toLp 2 (V, WithLp.toLp 2 (zE, zS)) := (rfl)

/-- Transmembrane potential component `V_m` of a `MonodomainState`. -/
def monodomainV (y : MonodomainState ι κ σ) : ι → ℝ := (WithLp.ofLp y).1
theorem monodomainV_def :
    (monodomainV : MonodomainState ι κ σ → ι → ℝ) = fun y ↦ (WithLp.ofLp y).1 := (rfl)

/-- Gating variable component `z_E` of a `MonodomainState`. -/
def monodomainZE (y : MonodomainState ι κ σ) : ι → κ → ℝ := (WithLp.ofLp (WithLp.ofLp y).2).1
theorem monodomainZE_def :
    (monodomainZE : MonodomainState ι κ σ → ι → κ → ℝ) =
      fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).1 := (rfl)

/-- Auxiliary slow ionic component `z_S` of a `MonodomainState`. -/
def monodomainZS (y : MonodomainState ι κ σ) : ι → σ → ℝ := (WithLp.ofLp (WithLp.ofLp y).2).2
theorem monodomainZS_def :
    (monodomainZS : MonodomainState ι κ σ → ι → σ → ℝ) =
      fun y ↦ (WithLp.ofLp (WithLp.ofLp y).2).2 := (rfl)

@[simp, grind =] theorem monodomainV_mk (V : ι → ℝ) (zE : ι → κ → ℝ) (zS : ι → σ → ℝ) :
    monodomainV (mkMonodomainState V zE zS) = V := (rfl)
@[simp, grind =] theorem monodomainZE_mk (V : ι → ℝ) (zE : ι → κ → ℝ) (zS : ι → σ → ℝ) :
    monodomainZE (mkMonodomainState V zE zS) = zE := (rfl)
@[simp, grind =] theorem monodomainZS_mk (V : ι → ℝ) (zE : ι → κ → ℝ) (zS : ι → σ → ℝ) :
    monodomainZS (mkMonodomainState V zE zS) = zS := (rfl)
@[simp, grind =] theorem mkMonodomainState_eta (y : MonodomainState ι κ σ) :
    mkMonodomainState (monodomainV y) (monodomainZE y) (monodomainZS y) = y := (rfl)

/-- Extensionality for `MonodomainState` in terms of its three components. -/
theorem monodomainState_ext {x y : MonodomainState ι κ σ}
    (hV : monodomainV x = monodomainV y) (hE : monodomainZE x = monodomainZE y)
    (hS : monodomainZS x = monodomainZS y) : x = y := by
  apply (WithLp.ofLp_injective 2); ext1; · exact hV
  · apply (WithLp.ofLp_injective 2); ext1; exacts [hE, hS]

@[simp, grind =] theorem monodomainV_zero : monodomainV (0 : MonodomainState ι κ σ) = 0 := (rfl)
@[simp, grind =] theorem monodomainZE_zero :
    monodomainZE (0 : MonodomainState ι κ σ) = 0 := (rfl)
@[simp, grind =] theorem monodomainZS_zero :
    monodomainZS (0 : MonodomainState ι κ σ) = 0 := (rfl)
@[simp, grind =] theorem monodomainV_add (x y : MonodomainState ι κ σ) :
    monodomainV (x + y) = monodomainV x + monodomainV y := (rfl)
@[simp, grind =] theorem monodomainZE_add (x y : MonodomainState ι κ σ) :
    monodomainZE (x + y) = monodomainZE x + monodomainZE y := (rfl)
@[simp, grind =] theorem monodomainZS_add (x y : MonodomainState ι κ σ) :
    monodomainZS (x + y) = monodomainZS x + monodomainZS y := (rfl)
@[simp, grind =] theorem monodomainV_sub (x y : MonodomainState ι κ σ) :
    monodomainV (x - y) = monodomainV x - monodomainV y := (rfl)
@[simp, grind =] theorem monodomainZE_sub (x y : MonodomainState ι κ σ) :
    monodomainZE (x - y) = monodomainZE x - monodomainZE y := (rfl)
@[simp, grind =] theorem monodomainZS_sub (x y : MonodomainState ι κ σ) :
    monodomainZS (x - y) = monodomainZS x - monodomainZS y := (rfl)
@[simp, grind =] theorem monodomainV_smul (c : ℝ) (y : MonodomainState ι κ σ) :
    monodomainV (c • y) = c • monodomainV y := (rfl)
@[simp, grind =] theorem monodomainZE_smul (c : ℝ) (y : MonodomainState ι κ σ) :
    monodomainZE (c • y) = c • monodomainZE y := (rfl)
@[simp, grind =] theorem monodomainZS_smul (c : ℝ) (y : MonodomainState ι κ σ) :
    monodomainZS (c • y) = c • monodomainZS y := (rfl)

end StateAccessors

section SplitOperators
variable {ι κ σ : Type*}

section SplitF
variable [Fintype ι] (χ C_m : ℝ) (m : ι → ℝ) (A : Matrix ι ι ℝ)

/-- Fast diffusive splitting term `f_F(t, y) = ((χ C_m M)⁻¹ A V_m, 0, 0)` via
`Matrix.lumpedInvStiffness`. -/
def monodomainSplitF (_t : ℝ) (y : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState ((χ * C_m)⁻¹ • (Matrix.lumpedInvStiffness m A *ᵥ monodomainV y)) 0 0
theorem monodomainSplitF_def :
    (monodomainSplitF χ C_m m A : ℝ → MonodomainState ι κ σ → MonodomainState ι κ σ) = fun _ y ↦
      mkMonodomainState ((χ * C_m)⁻¹ • (Matrix.lumpedInvStiffness m A *ᵥ monodomainV y)) 0 0 :=
  (rfl)
@[simp, grind =] theorem monodomainSplitF_apply (t : ℝ) (y : MonodomainState ι κ σ) :
    monodomainSplitF χ C_m m A t y = mkMonodomainState
      ((χ * C_m)⁻¹ • (Matrix.lumpedInvStiffness m A *ᵥ monodomainV y)) 0 0 := (rfl)

end SplitF

section SplitS
variable (C_m : ℝ) (iStim : ℝ → ι → ℝ) (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ)
  (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ)

/-- Slow ionic and stimulus splitting term
`f_S(t, y) = (C_m⁻¹ (I_stim(t) - I_ion(t, V_m, z_E, z_S)), 0, g_S(V_m, z_E, z_S))`. -/
def monodomainSplitS (t : ℝ) (y : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState
    (C_m⁻¹ • (iStim t - fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)))
    0 (fun i ↦ gS (monodomainV y i) (monodomainZE y i) (monodomainZS y i))
theorem monodomainSplitS_def : monodomainSplitS C_m iStim iIon gS = fun t y ↦ mkMonodomainState
    (C_m⁻¹ • (iStim t - fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)))
    0 (fun i ↦ gS (monodomainV y i) (monodomainZE y i) (monodomainZS y i)) := (rfl)
@[simp, grind =] theorem monodomainSplitS_apply (t : ℝ) (y : MonodomainState ι κ σ) :
    monodomainSplitS C_m iStim iIon gS t y = mkMonodomainState
      (C_m⁻¹ • (iStim t - fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)))
      0 (fun i ↦ gS (monodomainV y i) (monodomainZE y i) (monodomainZS y i)) := (rfl)

end SplitS

/-- Exponential gating splitting term `f_E(t, y) = (0, g_E(V_m, z_E), 0)`. -/
def monodomainSplitE (α β : ℝ → κ → ℝ) (_t : ℝ) (y : MonodomainState ι κ σ) :
    MonodomainState ι κ σ :=
  mkMonodomainState 0 (fun i ↦ gatingForce α β (monodomainV y i) (monodomainZE y i)) 0
theorem monodomainSplitE_def (α β : ℝ → κ → ℝ) :
    (monodomainSplitE α β : ℝ → MonodomainState ι κ σ → MonodomainState ι κ σ) = fun _ y ↦
      mkMonodomainState 0 (fun i ↦ gatingForce α β (monodomainV y i) (monodomainZE y i)) 0 := (rfl)
@[simp, grind =] theorem monodomainSplitE_apply (α β : ℝ → κ → ℝ) (t : ℝ)
    (y : MonodomainState ι κ σ) : monodomainSplitE α β t y =
      mkMonodomainState 0 (fun i ↦ gatingForce α β (monodomainV y i) (monodomainZE y i)) 0 := (rfl)

section RHS
variable [Fintype ι] (χ C_m : ℝ) (m : ι → ℝ) (A : Matrix ι ι ℝ) (iStim : ℝ → ι → ℝ)
  (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ) (α β : ℝ → κ → ℝ) (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ)

/-- Full semi-discrete finite-element monodomain right-hand side for lumped mass `M = diag(m)`. -/
def semidiscreteMonodomainRHS (t : ℝ) (y : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState ((χ * C_m)⁻¹ • (Matrix.lumpedInvStiffness m A *ᵥ monodomainV y) + C_m⁻¹ •
      (iStim t - fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)))
    (fun i ↦ gatingForce α β (monodomainV y i) (monodomainZE y i))
    (fun i ↦ gS (monodomainV y i) (monodomainZE y i) (monodomainZS y i))
theorem semidiscreteMonodomainRHS_def :
    semidiscreteMonodomainRHS χ C_m m A iStim iIon α β gS = fun t y ↦ mkMonodomainState
      ((χ * C_m)⁻¹ • (Matrix.lumpedInvStiffness m A *ᵥ monodomainV y) + C_m⁻¹ •
        (iStim t - fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)))
      (fun i ↦ gatingForce α β (monodomainV y i) (monodomainZE y i))
      (fun i ↦ gS (monodomainV y i) (monodomainZE y i) (monodomainZS y i)) := (rfl)
@[simp, grind =] theorem semidiscreteMonodomainRHS_apply (t : ℝ) (y : MonodomainState ι κ σ) :
    semidiscreteMonodomainRHS χ C_m m A iStim iIon α β gS t y = mkMonodomainState
      ((χ * C_m)⁻¹ • (Matrix.lumpedInvStiffness m A *ᵥ monodomainV y) + C_m⁻¹ •
        (iStim t - fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)))
      (fun i ↦ gatingForce α β (monodomainV y i) (monodomainZE y i))
      (fun i ↦ gS (monodomainV y i) (monodomainZE y i) (monodomainZS y i)) := (rfl)

/-- Exact three-way decomposition `f_F + f_S + f_E = rhs` for the semi-discrete monodomain ODE. -/
theorem monodomainSplit_sum_eq_rhs (t : ℝ) (y : MonodomainState ι κ σ) :
    fseTimeRHS (monodomainSplitF χ C_m m A) (monodomainSplitS C_m iStim iIon gS)
        (monodomainSplitE α β) t y =
      semidiscreteMonodomainRHS χ C_m m A iStim iIon α β gS t y := by
  apply monodomainState_ext <;> simp

end RHS

/-- Multiplying the potential component of `semidiscreteMonodomainRHS` by `C_m M` recovers the
semi-discrete Galerkin balance `χ⁻¹ A V_m + M I_stim(t) - M I_ion(t, V_m, z_E, z_S)`. -/
theorem semidiscreteMonodomainRHS_mass_mulVec_V [Fintype ι] [DecidableEq ι] {χ C_m : ℝ}
    (hCm : C_m ≠ 0) {m : ι → ℝ} (hm : ∀ i, m i ≠ 0) (A : Matrix ι ι ℝ) (iStim : ℝ → ι → ℝ)
    (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ) (α β : ℝ → κ → ℝ)
    (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ) (t : ℝ) (y : MonodomainState ι κ σ) :
    C_m • (Matrix.diagonal m *ᵥ
        monodomainV (semidiscreteMonodomainRHS χ C_m m A iStim iIon α β gS t y)) =
      χ⁻¹ • (A *ᵥ monodomainV y) + Matrix.diagonal m *ᵥ iStim t -
        Matrix.diagonal m *ᵥ
          (fun i ↦ iIon t (monodomainV y i) (monodomainZE y i) (monodomainZS y i)) := by
  ext i; simp [Matrix.mulVec_diagonal, Matrix.lumpedInvStiffness_mulVec_apply]
  field_simp [hCm, hm i]; ring

section BlockE
variable (α β : ℝ → κ → ℝ)

/-- Block-diagonal relaxation matrix operator `Λ(y)` acting as `diag(0, Λ_E(V_m), 0)`. -/
def monodomainBlockLambda (y w : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState 0 (fun i k ↦ gatingLambda α β (monodomainV y i) k * monodomainZE w i k) 0
theorem monodomainBlockLambda_def :
    (monodomainBlockLambda α β : MonodomainState ι κ σ → MonodomainState ι κ σ →
      MonodomainState ι κ σ) = fun y w ↦
        mkMonodomainState 0 (fun i k ↦ gatingLambda α β (monodomainV y i) k * monodomainZE w i k) 0
  := (rfl)
@[simp, grind =] theorem monodomainBlockLambda_apply (y w : MonodomainState ι κ σ) :
    monodomainBlockLambda α β y w = mkMonodomainState 0
      (fun i k ↦ gatingLambda α β (monodomainV y i) k * monodomainZE w i k) 0 := (rfl)

/-- Block steady-state vector `y_∞(y) = (0, z_{E,∞}(V_m), 0)`. -/
def monodomainYInf (y : MonodomainState ι κ σ) : MonodomainState ι κ σ :=
  mkMonodomainState 0 (fun i ↦ gatingSteadyState α β (monodomainV y i)) 0
theorem monodomainYInf_def :
    (monodomainYInf α β : MonodomainState ι κ σ → MonodomainState ι κ σ) =
      fun y ↦ mkMonodomainState 0 (fun i ↦ gatingSteadyState α β (monodomainV y i)) 0 := (rfl)
@[simp, grind =] theorem monodomainYInf_apply (y : MonodomainState ι κ σ) :
    monodomainYInf α β y =
      mkMonodomainState 0 (fun i ↦ gatingSteadyState α β (monodomainV y i)) 0 := (rfl)

/-- Equivalence `f_E(t, y) = Λ(y)(y - y_∞(y))` for the semi-discrete monodomain gating block. -/
theorem monodomainSplitE_eq_blockLambda (t : ℝ) (y : MonodomainState ι κ σ)
    (hsum : ∀ i k, α (monodomainV y i) k + β (monodomainV y i) k ≠ 0) :
    monodomainSplitE α β t y = monodomainBlockLambda α β y (y - monodomainYInf α β y) := by
  apply monodomainState_ext <;> [simp; ext i k; simp]
  simpa using (monodomain_gating_steady_state_identity α β (monodomainV y i)
    (monodomainZE y i) (hsum i k)).symm

end BlockE

/-- Symmetry of `f_F` w.r.t. `Matrix.lumpedMassInner` for symmetric `A` and nonzero masses. -/
theorem lumpedMassInner_monodomainSplitF_comm [Fintype ι] (χ C_m : ℝ) {m : ι → ℝ}
    (hm : ∀ i, m i ≠ 0) {A : Matrix ι ι ℝ} (hA : A.IsSymm) (t : ℝ) (u v : ι → ℝ)
    (zE : ι → κ → ℝ) (zS : ι → σ → ℝ) :
    Matrix.lumpedMassInner m u
        (monodomainV (monodomainSplitF χ C_m m A t (mkMonodomainState v zE zS))) =
      Matrix.lumpedMassInner m
        (monodomainV (monodomainSplitF χ C_m m A t (mkMonodomainState u zE zS))) v := by
  simp only [monodomainSplitF_apply, monodomainV_mk, Matrix.lumpedMassInner_smul_right,
    Matrix.lumpedMassInner_smul_left, Matrix.lumpedMassInner_lumpedInvStiffness_mulVec hm]
  rw [Matrix.lumpedMassInner_comm, Matrix.lumpedMassInner_lumpedInvStiffness_mulVec hm]
  congr 1; rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, hA.eq, dotProduct_comm]

/-- Lumped-mass dissipativity of `f_F` when `A = -K` with `K.PosSemidef`, `χ, C_m > 0`, and
nonzero lumped masses. -/
theorem lumpedMassInner_monodomainSplitF_nonpos [Fintype ι] {χ C_m : ℝ} (hχ : 0 < χ)
    (hCm : 0 < C_m) {m : ι → ℝ} (hm : ∀ i, m i ≠ 0) {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (t : ℝ) (y : MonodomainState ι κ σ) :
    Matrix.lumpedMassInner m (monodomainV y) (monodomainV (monodomainSplitF χ C_m m (-K) t y)) ≤
      0 := by
  simp only [monodomainSplitF_apply, monodomainV_mk, Matrix.lumpedMassInner_smul_right]
  rw [Matrix.lumpedMassInner_lumpedInvStiffness_mulVec hm, neg_mulVec, dotProduct_neg]
  have hquad : 0 ≤ monodomainV y ⬝ᵥ (K *ᵥ monodomainV y) := by
    simpa [star_trivial] using hK.dotProduct_mulVec_nonneg (monodomainV y)
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (mul_pos hχ hCm).le) (neg_nonpos.mpr hquad)

end SplitOperators

/-- Positive semidefiniteness of a symmetric nonnegative `Matrix.galerkinStiffness a Φ`. -/
theorem posSemidef_galerkinStiffness {ι V : Type*} [Finite ι] [AddCommGroup V] [Module ℝ V]
    {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : ι → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    (hnonneg : ∀ w ∈ Submodule.span ℝ (Set.range Φ), 0 ≤ a w w) :
    (Matrix.galerkinStiffness a Φ).PosSemidef := by
  have := Fintype.ofFinite ι
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (Matrix.isSymm_galerkinStiffness_of_span hsym)) fun c ↦ ?_
  rw [star_trivial, Matrix.dotProduct_mulVec_galerkinStiffness]
  exact hnonneg _ (Submodule.sum_mem _ fun _ _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

/-- Lumped-mass dissipativity of `f_F` directly for `A = -Matrix.galerkinStiffness a Φ`. -/
theorem lumpedMassInner_monodomainSplitF_galerkinStiffness_nonpos {ι κ σ V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] {χ C_m : ℝ} (hχ : 0 < χ) (hCm : 0 < C_m) {m : ι → ℝ}
    (hm : ∀ i, m i ≠ 0) {a : V →ₗ[ℝ] V →ₗ[ℝ] ℝ} {Φ : ι → V}
    (hsym : ∀ u ∈ Submodule.span ℝ (Set.range Φ), ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a u v = a v u)
    (hnonneg : ∀ w ∈ Submodule.span ℝ (Set.range Φ), 0 ≤ a w w) (t : ℝ)
    (y : MonodomainState ι κ σ) : Matrix.lumpedMassInner m (monodomainV y)
      (monodomainV (monodomainSplitF χ C_m m (-Matrix.galerkinStiffness a Φ) t y)) ≤ 0 :=
  lumpedMassInner_monodomainSplitF_nonpos hχ hCm hm (posSemidef_galerkinStiffness hsym hnonneg) t y

end SemidiscreteSystem

/-! ### Continuous Weak Neumann Monodomain PDE (`eq:monodomain`) and Galerkin Bridge -/

section ContinuousWeakForm

open MeasureTheory TopologicalSpace
open scoped InnerProductSpace

section EnergyFormAndGalerkin

variable {ι : Type*} [Fintype ι]
  {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)}

/-- The continuous bilinear energy form `∫_Ω ⟨D ∇u, ∇v⟩ dμ` associated with the monodomain
conductivity tensor `D` on `H¹(Ω) = W^{1,2}(Ω)` via `TauCeti.PDE.energyFormH1L`. -/
def monodomainEnergyForm {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega)) :
    TauCeti.W1p mu Omega 2 →ₗ[ℝ] TauCeti.W1p mu Omega 2 →ₗ[ℝ] ℝ where
  toFun u := (TauCeti.PDE.energyFormH1L hD u).toLinearMap
  map_add' u₁ u₂ := by ext v; simp
  map_smul' c u := by ext v; simp

/-- Definitional unfolding of `monodomainEnergyForm`. -/
theorem monodomainEnergyForm_def {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega)) :
    monodomainEnergyForm hD =
      { toFun := fun u ↦ (TauCeti.PDE.energyFormH1L hD u).toLinearMap
        map_add' := fun _ _ ↦ by ext v; simp
        map_smul' := fun _ _ ↦ by ext v; simp } := (rfl)

/-- Evaluation formula for `monodomainEnergyForm` in terms of `TauCeti.PDE.energyFormH1`. -/
@[simp, grind =]
theorem monodomainEnergyForm_apply {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega))
    (u v : TauCeti.W1p mu Omega 2) :
    monodomainEnergyForm hD u v = TauCeti.PDE.energyFormH1 D 0 0 u v :=
  TauCeti.PDE.energyFormH1L_apply hD u v

/-- Symmetry of `monodomainEnergyForm` when `D` is symmetric almost everywhere on `Ω`. -/
theorem monodomainEnergyForm_comm_of_isSymm_ae {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega))
    (hSymm : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (D x).IsSymm)
    (u v : TauCeti.W1p mu Omega 2) :
    monodomainEnergyForm hD u v = monodomainEnergyForm hD v u := by
  simp only [monodomainEnergyForm_apply]
  exact TauCeti.PDE.energyFormH1_comm_of_isSymm_ae hSymm u v

/-- Nonnegativity of the quadratic form `monodomainEnergyForm hD u u` when `D` is positive
semidefinite almost everywhere on `Ω`. -/
theorem monodomainEnergyForm_self_nonneg_of_posSemidef_ae
    {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega))
    (hPos : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (D x).PosSemidef)
    (u : TauCeti.W1p mu Omega 2) :
    0 ≤ monodomainEnergyForm hD u u := by
  rw [monodomainEnergyForm_apply, TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
  refine integral_nonneg_of_ae ?_
  filter_upwards [hPos] with x hx
  rw [TauCeti.PDE.matrixBilinearForm_apply]
  simpa [star_trivial] using hx.dotProduct_mulVec_nonneg (TauCeti.W1p.gradient u x).ofLp

/-- Positive semidefiniteness of the Galerkin stiffness matrix
`Matrix.galerkinStiffness (monodomainEnergyForm hD) Φ` when `D` is a.e. positive semidefinite. -/
theorem posSemidef_galerkinStiffness_monodomain {J : Type*} [Finite J]
    {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega))
    (hPos : ∀ᵐ x ∂mu.restrict (Omega : Set (EuclideanSpace ℝ ι)), (D x).PosSemidef)
    (Φ : J → TauCeti.W1p mu Omega 2) :
    (Matrix.galerkinStiffness (monodomainEnergyForm hD) Φ).PosSemidef := by
  refine posSemidef_galerkinStiffness (fun u _ v _ ↦ ?_) (fun w _ ↦ ?_)
  · exact monodomainEnergyForm_comm_of_isSymm_ae hD
      (hPos.mono fun x hx ↦ isHermitian_iff_isSymm.mp hx.isHermitian) u v
  · exact monodomainEnergyForm_self_nonneg_of_posSemidef_ae hD hPos w

/-- Positive definiteness of the consistent `L²(Ω)` Gram mass matrix
`Matrix.gramMass TauCeti.W1p.valueL.toLinearMap Φ` for any linearly independent `H¹(Ω)` basis. -/
theorem posDef_gramMass_monodomain {J : Type*} [Finite J] {Φ : J → TauCeti.W1p mu Omega 2}
    (hli : LinearIndependent ℝ Φ) :
    (Matrix.gramMass (TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap
      Φ).PosDef :=
  Matrix.posDef_gramMass hli fun _ _ huv ↦
    Subtype.ext (TauCeti.W1p.ext_value (by simpa [TauCeti.W1p.valueL_apply] using huv))

/-- Continuous weak variational formulation of the cardiac monodomain system with homogeneous
Neumann boundary condition `-D ∇V_m · n = 0` (`eq:monodomain`, `src/monodomain.tex:12-21`). -/
def IsWeakMonodomainSolution {κ σ : Type*}
    (χ C_m : ℝ) (D : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (iStim : ℝ → EuclideanSpace ℝ ι → ℝ) (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ)
    (α β : ℝ → κ → ℝ) (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ) (T : ℝ)
    (V₀ : TauCeti.W1p mu Omega 2) (zE₀ : EuclideanSpace ℝ ι → κ → ℝ)
    (zS₀ : EuclideanSpace ℝ ι → σ → ℝ)
    (V : ℝ → TauCeti.W1p mu Omega 2) (V_dot : ℝ → Lp ℝ 2 (mu.restrict Omega))
    (V_rep : ℝ → EuclideanSpace ℝ ι → ℝ) (zE : ℝ → EuclideanSpace ℝ ι → κ → ℝ)
    (zS : ℝ → EuclideanSpace ℝ ι → σ → ℝ) (rhsLp : ℝ → Lp ℝ 2 (mu.restrict Omega)) : Prop :=
  V 0 = V₀ ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), zE 0 x = zE₀ x) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), zS 0 x = zS₀ x) ∧
    (∀ t ∈ Set.Ioc 0 T, HasDerivAt (fun τ ↦ TauCeti.W1p.valueL (V τ)) (V_dot t) t) ∧
    (∀ t ∈ Set.Ioc 0 T, V_rep t =ᵐ[mu.restrict Omega] TauCeti.W1p.value (V t)) ∧
    (∀ t ∈ Set.Ioc 0 T, (rhsLp t : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
      fun x ↦ iStim t x - iIon t (V_rep t x) (zE t x) (zS t x)) ∧
    (∀ t ∈ Set.Ioc 0 T, ∀ φ : TauCeti.W1p mu Omega 2,
      C_m * ⟪V_dot t, TauCeti.W1p.valueL φ⟫_ℝ =
        -χ⁻¹ * TauCeti.PDE.energyFormH1 D 0 0 (V t) φ + ⟪rhsLp t, TauCeti.W1p.valueL φ⟫_ℝ) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ t ∈ Set.Ioc 0 T,
      HasDerivAt (fun τ ↦ zE τ x) (gatingForce α β (V_rep t x) (zE t x)) t) ∧
    (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ t ∈ Set.Ioc 0 T,
      HasDerivAt (fun τ ↦ zS τ x) (gS (V_rep t x) (zE t x) (zS t x)) t)

/-- Definitional unfolding of `IsWeakMonodomainSolution`. -/
theorem isWeakMonodomainSolution_def {κ σ : Type*}
    (χ C_m : ℝ) (D : EuclideanSpace ℝ ι → Matrix ι ι ℝ)
    (iStim : ℝ → EuclideanSpace ℝ ι → ℝ) (iIon : ℝ → ℝ → (κ → ℝ) → (σ → ℝ) → ℝ)
    (α β : ℝ → κ → ℝ) (gS : ℝ → (κ → ℝ) → (σ → ℝ) → σ → ℝ) (T : ℝ)
    (V₀ : TauCeti.W1p mu Omega 2) (zE₀ : EuclideanSpace ℝ ι → κ → ℝ)
    (zS₀ : EuclideanSpace ℝ ι → σ → ℝ)
    (V : ℝ → TauCeti.W1p mu Omega 2) (V_dot : ℝ → Lp ℝ 2 (mu.restrict Omega))
    (V_rep : ℝ → EuclideanSpace ℝ ι → ℝ) (zE : ℝ → EuclideanSpace ℝ ι → κ → ℝ)
    (zS : ℝ → EuclideanSpace ℝ ι → σ → ℝ) (rhsLp : ℝ → Lp ℝ 2 (mu.restrict Omega)) :
    IsWeakMonodomainSolution χ C_m D iStim iIon α β gS T V₀ zE₀ zS₀ V V_dot V_rep zE zS
        rhsLp =
      (V 0 = V₀ ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), zE 0 x = zE₀ x) ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), zS 0 x = zS₀ x) ∧
        (∀ t ∈ Set.Ioc 0 T, HasDerivAt (fun τ ↦ TauCeti.W1p.valueL (V τ)) (V_dot t) t) ∧
        (∀ t ∈ Set.Ioc 0 T, V_rep t =ᵐ[mu.restrict Omega] TauCeti.W1p.value (V t)) ∧
        (∀ t ∈ Set.Ioc 0 T, (rhsLp t : EuclideanSpace ℝ ι → ℝ) =ᵐ[mu.restrict Omega]
          fun x ↦ iStim t x - iIon t (V_rep t x) (zE t x) (zS t x)) ∧
        (∀ t ∈ Set.Ioc 0 T, ∀ φ : TauCeti.W1p mu Omega 2,
          C_m * ⟪V_dot t, TauCeti.W1p.valueL φ⟫_ℝ =
            -χ⁻¹ * TauCeti.PDE.energyFormH1 D 0 0 (V t) φ + ⟪rhsLp t, TauCeti.W1p.valueL φ⟫_ℝ) ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ zE τ x) (gatingForce α β (V_rep t x) (zE t x)) t) ∧
        (∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ t ∈ Set.Ioc 0 T,
          HasDerivAt (fun τ ↦ zS τ x) (gS (V_rep t x) (zE t x) (zS t x)) t)) := (rfl)

/-- Galerkin spatial discretization of `eq:monodomain_pde`: testing the weak Neumann equation
against basis functions `Φ : J → W1p mu Omega 2` produces the semi-discrete matrix-ODE system
`C_m M V̇_m = χ⁻¹ (-K) V_m + M rhs` (`eq:sd_sys_a`) with `M = gramMass W1p.valueL Φ` and
`K = galerkinStiffness (monodomainEnergyForm hD) Φ`. -/
theorem galerkin_projection_semidiscrete_potential {J : Type*} [Fintype J]
    {χ C_m : ℝ} {D : EuclideanSpace ℝ ι → Matrix ι ι ℝ}
    (hD : MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤ (mu.restrict Omega))
    (Φ : J → TauCeti.W1p mu Omega 2) (V : ℝ → TauCeti.W1p mu Omega 2)
    (vVec vDotVec rhsVec : ℝ → J → ℝ) (rhsLp : ℝ → Lp ℝ 2 (mu.restrict Omega))
    (hV_span : ∀ t, V t = ∑ j, vVec t j • Φ j)
    (hv_deriv : ∀ t j, HasDerivAt (fun τ ↦ vVec τ j) (vDotVec t j) t)
    (hRhs : ∀ t, rhsLp t = ∑ j, rhsVec t j • TauCeti.W1p.valueL (Φ j))
    (hWeak : ∀ (t : ℝ) (V_dot : Lp ℝ 2 (mu.restrict Omega)),
      HasDerivAt (fun τ ↦ TauCeti.W1p.valueL (V τ)) V_dot t →
      ∀ i : J, C_m * ⟪V_dot, TauCeti.W1p.valueL (Φ i)⟫_ℝ =
        -χ⁻¹ * TauCeti.PDE.energyFormH1 D 0 0 (V t) (Φ i) +
          ⟪rhsLp t, TauCeti.W1p.valueL (Φ i)⟫_ℝ) (t : ℝ) :
    let M := Matrix.gramMass
      (TauCeti.W1p.valueL (mu := mu) (Omega := Omega) (p := 2)).toLinearMap Φ
    let K := Matrix.galerkinStiffness (monodomainEnergyForm hD) Φ
    C_m • (M *ᵥ vDotVec t) = χ⁻¹ • ((-K) *ᵥ vVec t) + M *ᵥ rhsVec t := by
  intro M K
  have hval_deriv : HasDerivAt (fun τ ↦ TauCeti.W1p.valueL (V τ))
      (∑ j, vDotVec t j • TauCeti.W1p.valueL (Φ j)) t := by
    have hfun : (fun τ ↦ TauCeti.W1p.valueL (V τ)) =
        fun τ ↦ ∑ j : J, vVec τ j • TauCeti.W1p.valueL (Φ j) := by
      ext τ; simp [hV_span τ, map_sum, map_smul]
    rw [hfun]
    exact HasDerivAt.fun_sum fun j _ ↦ (hv_deriv t j).smul_const (TauCeti.W1p.valueL (Φ j))
  ext i
  have hw := hWeak t _ hval_deriv i
  have hMdot : (M *ᵥ vDotVec t) i =
      ⟪∑ j, vDotVec t j • TauCeti.W1p.valueL (Φ j), TauCeti.W1p.valueL (Φ i)⟫_ℝ := by
    simp only [M, Matrix.mulVec, dotProduct, Matrix.gramMass_apply,
      ContinuousLinearMap.coe_coe, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hMrhs : (M *ᵥ rhsVec t) i = ⟪rhsLp t, TauCeti.W1p.valueL (Φ i)⟫_ℝ := by
    rw [hRhs t]
    simp only [M, Matrix.mulVec, dotProduct, Matrix.gramMass_apply,
      ContinuousLinearMap.coe_coe, sum_inner, real_inner_smul_left]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hKeq : (K *ᵥ vVec t) i = TauCeti.PDE.energyFormH1 D 0 0 (V t) (Φ i) := by
    rw [hV_span t, Matrix.mulVec_galerkinStiffness_apply, monodomainEnergyForm_apply]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.neg_mulVec, Pi.neg_apply]
  rw [hMdot, hMrhs, hKeq, hw]
  ring

end EnergyFormAndGalerkin

end ContinuousWeakForm

/-! ### Non-Vacuity Witnesses -/

section NonVacuityWitness

/-- Concrete `ℝ³` witness for the healthy tensor (`PosDef`) and fibrotic decoupling (`PosSemidef`
and zero transverse quadratic form). -/
theorem exists_fibrotic_conductivity_witness :
    ∃ (al at_ : Fin 3 → ℝ) (u : Fin 2 → ℝ),
      al ⬝ᵥ al = 1 ∧ at_ ⬝ᵥ at_ = 1 ∧ al ⬝ᵥ at_ = 0 ∧
      (monodomainConductivityTensor table1SigmaL table1SigmaT table1SigmaN al at_).PosDef ∧
      (fibroticConductivityTensor table1SigmaL table1SigmaT table1SigmaN (1 / 2)
        u (fun _ ↦ al) (fun _ ↦ at_) 0).PosSemidef ∧
      at_ ⬝ᵥ (fibroticConductivityTensor table1SigmaL table1SigmaT table1SigmaN (1 / 2)
        u (fun _ ↦ al) (fun _ ↦ at_) 0 *ᵥ at_) = 0 := by
  let al : Fin 3 → ℝ := Pi.single 0 1
  let at_ : Fin 3 → ℝ := Pi.single 1 1
  let u : Fin 2 → ℝ := fun i ↦ if i = 0 then 3 / 4 else 1 / 4
  have hal : al ⬝ᵥ al = 1 := by simp [al, dotProduct, Fin.sum_univ_three]
  have hat : at_ ⬝ᵥ at_ = 1 := by simp [at_, dotProduct, Fin.sum_univ_three]
  have horth : al ⬝ᵥ at_ = 0 := by simp [al, at_, dotProduct, Fin.sum_univ_three]
  refine ⟨al, at_, u, hal, hat, horth, posDef_table1ConductivityTensor hal hat horth,
    posSemidef_fibroticConductivityTensor_of_gt table1Sigma_pos.1 table1Sigma_pos.2.2 table1SigmaT
      (1 / 2) u (by norm_num [u]) hal hat horth,
    dotProduct_fibroticConductivityTensor_transverse_eq_zero table1SigmaL table1SigmaT table1SigmaN
      (1 / 2) u (al := fun _ ↦ al) (at_ := fun _ ↦ at_) (x := 0) (by norm_num [u]) hal hat horth⟩

private def twoNodeEnergyForm :
    EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ where
  toFun u :=
    { toFun := fun v ↦ (u 0 - u 1) * (v 0 - v 1)
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  map_add' _ _ := by ext _; simp; ring
  map_smul' _ _ := by ext _; simp; ring

/-- Full non-vacuity witness instantiating the semi-discrete monodomain FSE splitting on `Fin 2`
with positive membrane parameters, `galerkinStiffness`, `gramMass`, `twoNodeLaplacian`, and
strictly negative lumped-mass dissipation. -/
theorem exists_semidiscrete_monodomain_witness :
    ∃ (a : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
      (Φ : Fin 2 → EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → ℝ) (iStim : ℝ → Fin 2 → ℝ)
      (iIon : ℝ → ℝ → (Fin 3 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (α β : ℝ → Fin 3 → ℝ) (gS : ℝ → (Fin 3 → ℝ) → (Fin 1 → ℝ) → Fin 1 → ℝ)
      (y : MonodomainState (Fin 2) (Fin 3) (Fin 1)),
      Matrix.galerkinStiffness a Φ = Matrix.twoNodeLaplacian ∧ Matrix.gramMass LinearMap.id Φ = 1 ∧
      (∀ i, 0 < m i) ∧
      (∀ t, fseTimeRHS (monodomainSplitF table1Chi table1Cm m (-Matrix.galerkinStiffness a Φ))
          (monodomainSplitS table1Cm iStim iIon gS) (monodomainSplitE α β) t y =
        semidiscreteMonodomainRHS table1Chi table1Cm m (-Matrix.galerkinStiffness a Φ)
          iStim iIon α β gS t y) ∧
      (∀ t, monodomainSplitE α β t y = monodomainBlockLambda α β y (y - monodomainYInf α β y)) ∧
      Matrix.lumpedMassInner m (monodomainV y)
        (monodomainV (monodomainSplitF table1Chi table1Cm m
          (-Matrix.galerkinStiffness a Φ) 0 y)) < 0 := by
  let Φ : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦ EuclideanSpace.single i 1
  let m : Fin 2 → ℝ := fun _ ↦ 1
  let α : ℝ → Fin 3 → ℝ := fun _ _ ↦ 2
  let β : ℝ → Fin 3 → ℝ := fun _ _ ↦ 1
  let y : MonodomainState (Fin 2) (Fin 3) (Fin 1) :=
    mkMonodomainState (fun i ↦ if i = 0 then 1 else -1) (fun _ _ ↦ 1 / 2) (fun _ _ ↦ 0)
  have hK : Matrix.galerkinStiffness twoNodeEnergyForm Φ = Matrix.twoNodeLaplacian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.galerkinStiffness_apply, twoNodeEnergyForm, Φ, Matrix.twoNodeLaplacian_apply]
  have hM : Matrix.gramMass LinearMap.id Φ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.gramMass_apply, Φ, EuclideanSpace.inner_single_left]
  refine ⟨twoNodeEnergyForm, Φ, m, fun _ _ ↦ 0,
    fun _ V zE _ ↦ hhIonicCurrent 1.2 0.36 0.003 50 (-77) (-54.4) V zE, α, β, fun _ _ _ _ ↦ 0,
    y, hK, hM, fun _ ↦ zero_lt_one, fun t ↦ monodomainSplit_sum_eq_rhs _ _ _ _ _ _ _ _ _ t y,
    fun t ↦ monodomainSplitE_eq_blockLambda α β t y fun _ _ ↦ by norm_num [α, β], ?_⟩
  rw [hK]
  have hval : Matrix.lumpedMassInner m (monodomainV y)
      (monodomainV (monodomainSplitF table1Chi table1Cm m (-Matrix.twoNodeLaplacian) 0 y)) =
      -(table1Chi * table1Cm)⁻¹ * 4 := by
    simp only [monodomainSplitF_apply, monodomainV_mk, Matrix.lumpedMassInner_smul_right]
    rw [Matrix.lumpedMassInner_lumpedInvStiffness_mulVec (fun _ ↦ one_ne_zero)]
    simp only [y, monodomainV_mk, Matrix.neg_mulVec, dotProduct_neg]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.twoNodeLaplacian_apply]; ring
  rw [hval]; nlinarith [inv_pos.mpr (mul_pos table1Chi_pos table1Cm_pos)]

/-- Continuous weak-form non-vacuity witness on the unit ball `Ω = B(0, 1) ⊂ ℝ³`: instantiates
`monodomainEnergyForm`, positive semidefiniteness of `galerkinStiffness`, positive definiteness of
`gramMass`, and `IsWeakMonodomainSolution` with healthy anisotropic `table1` conductivities and a
time-varying gating trajectory. -/
theorem exists_continuous_monodomain_weak_form_witness :
    let Omega : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)) :=
      ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
    ∃ (D : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
      (hD : MeasureTheory.MemLp
        (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
      (Φ : Fin 1 → TauCeti.W1p MeasureTheory.volume Omega 2)
      (iStim : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (iIon : ℝ → ℝ → (Fin 3 → ℝ) → (Fin 1 → ℝ) → ℝ)
      (V₀ : TauCeti.W1p MeasureTheory.volume Omega 2)
      (zE₀ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (zS₀ : EuclideanSpace ℝ (Fin 3) → Fin 1 → ℝ)
      (V : ℝ → TauCeti.W1p MeasureTheory.volume Omega 2)
      (V_dot : ℝ → MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))))
      (V_rep : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ)
      (zE : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ)
      (zS : ℝ → EuclideanSpace ℝ (Fin 3) → Fin 1 → ℝ)
      (rhsLp : ℝ → MeasureTheory.Lp ℝ 2
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))),
      (∀ x, (D x).PosDef) ∧
        (Matrix.galerkinStiffness (monodomainEnergyForm hD) Φ).PosSemidef ∧
        (Matrix.gramMass
          (TauCeti.W1p.valueL (mu := MeasureTheory.volume) (Omega := Omega) (p := 2)).toLinearMap
          Φ).PosDef ∧
        IsWeakMonodomainSolution (ι := Fin 3) (mu := MeasureTheory.volume) (Omega := Omega)
          (κ := Fin 3) (σ := Fin 1) table1Chi table1Cm D iStim iIon
          (fun _ _ ↦ 1) (fun _ _ ↦ 1) (fun _ _ _ _ ↦ 0) 1
          V₀ zE₀ zS₀ V V_dot V_rep zE zS rhsLp := by
  intro Omega
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume.restrict (Omega : Set _)) :=
    ⟨by simpa [Omega] using
      (MeasureTheory.measure_ball_lt_top :
        MeasureTheory.volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) < ⊤)⟩
  let al : Fin 3 → ℝ := Pi.single 0 1
  let at_ : Fin 3 → ℝ := Pi.single 1 1
  have hal : al ⬝ᵥ al = 1 := by simp [al, dotProduct, Fin.sum_univ_three]
  have hat : at_ ⬝ᵥ at_ = 1 := by simp [at_, dotProduct, Fin.sum_univ_three]
  have horth : al ⬝ᵥ at_ = 0 := by simp [al, at_, dotProduct, Fin.sum_univ_three]
  let D₀ : Matrix (Fin 3) (Fin 3) ℝ :=
    monodomainConductivityTensor table1SigmaL table1SigmaT table1SigmaN al at_
  let D : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ := fun _ ↦ D₀
  have hD : MeasureTheory.MemLp (fun x ↦ TauCeti.PDE.energyIntegrand (D x) 0 0) ⊤
      (MeasureTheory.volume.restrict (Omega : Set _)) := by
    dsimp only [D]; exact MeasureTheory.memLp_top_const _
  let V₀ : TauCeti.W1p MeasureTheory.volume Omega 2 := TauCeti.W1p.const 1
  let Φ : Fin 1 → TauCeti.W1p MeasureTheory.volume Omega 2 := fun _ ↦ V₀
  have hV₀_ne : V₀ ≠ 0 := fun h0 ↦ by
    have hval := congrArg (TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Omega)
      (p := 2)) h0
    rw [TauCeti.W1p.value_const] at hval
    have hzero : (TauCeti.W1p.value (0 : TauCeti.W1p MeasureTheory.volume Omega 2)) = 0 := by
      rw [← TauCeti.W1p.valueL_apply, map_zero]
    rw [hzero] at hval
    have hconst_ne : MeasureTheory.Lp.const (2 : ENNReal)
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ) ≠ 0 := by
      intro hc
      have hae : (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) =ᵐ[MeasureTheory.volume.restrict
          (Omega : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
        have h1 := MeasureTheory.Lp.coeFn_const (2 : ENNReal)
          (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)
        have h2 : (⇑(MeasureTheory.Lp.const (2 : ENNReal)
            (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)) :
            EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[MeasureTheory.volume.restrict
              (Omega : Set (EuclideanSpace ℝ (Fin 3)))] 0 := by
          rw [hc]; exact MeasureTheory.Lp.coeFn_zero _ _ _
        exact h1.symm.trans h2
      have hvol_pos : 0 < MeasureTheory.volume (Omega : Set (EuclideanSpace ℝ (Fin 3))) := by
        simpa [Omega] using Metric.measure_ball_pos MeasureTheory.volume
          (0 : EuclideanSpace ℝ (Fin 3)) zero_lt_one
      have hne_zero : (MeasureTheory.volume.restrict
          (Omega : Set (EuclideanSpace ℝ (Fin 3)))) ≠ 0 := by
        intro hz
        have := congrArg (fun μ ↦ μ Set.univ) hz
        simp [hvol_pos.ne'] at this
      have := MeasureTheory.ae_neBot.mpr hne_zero
      obtain ⟨x, hx⟩ := hae.exists
      exact one_ne_zero hx
    exact hconst_ne hval
  have hli : LinearIndependent ℝ Φ := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    fin_cases i
    simp only [Fin.sum_univ_one, Fin.isValue, Φ] at hc
    exact (smul_eq_zero.mp hc).resolve_right hV₀_ne
  let iIon : ℝ → ℝ → (Fin 3 → ℝ) → (Fin 1 → ℝ) → ℝ :=
    fun _ Vm zE' _ ↦ hhIonicCurrent 1.2 0.36 0.003 50 (-77) (-54.4) Vm zE'
  let iStim : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun _ _ ↦ iIon 0 1 (fun _ ↦ 1 / 2) 0
  refine ⟨D, hD, Φ, iStim, iIon, V₀, (fun _ _ ↦ 1 / 2), (fun _ _ ↦ 0), (fun _ ↦ V₀),
    (fun _ ↦ 0), (fun _ _ ↦ 1), (fun _ _ _ ↦ 1 / 2), (fun _ _ _ ↦ 0), (fun _ ↦ 0),
    ?_, ?_, ?_, ?_⟩
  · exact fun _ ↦ posDef_table1ConductivityTensor hal hat horth
  · exact posSemidef_galerkinStiffness_monodomain hD
      (Filter.Eventually.of_forall fun _ ↦
        (posDef_table1ConductivityTensor hal hat horth).posSemidef) Φ
  · exact posDef_gramMass_monodomain hli
  · refine ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun t _ ↦ hasDerivAt_const t (TauCeti.W1p.valueL V₀)
    · intro t _
      rw [show TauCeti.W1p.value (mu := MeasureTheory.volume) (Omega := Omega) (p := 2) V₀ =
        MeasureTheory.Lp.const (2 : ENNReal)
          (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ) from
          TauCeti.W1p.value_const 1]
      exact (MeasureTheory.Lp.coeFn_const (2 : ENNReal)
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3)))) (1 : ℝ)).symm
    · intro t _
      have h0 := MeasureTheory.Lp.coeFn_zero ℝ (2 : ENNReal)
        (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))
      filter_upwards [h0] with x hx
      rw [hx]; simp [iStim, iIon, sub_self]
    · intro t _ φ
      rw [TauCeti.PDE.energyFormH1_zero_zero_eq_setIntegral]
      have hzero : ∫ x in (Omega : Set (EuclideanSpace ℝ (Fin 3))),
          ((TauCeti.W1p.gradient φ x).ofLp ⬝ᵥ
            (D x *ᵥ (TauCeti.W1p.gradient V₀ x).ofLp)) ∂MeasureTheory.volume = 0 := by
        rw [show TauCeti.W1p.gradient V₀ = 0 from TauCeti.W1p.gradient_const 1]
        refine MeasureTheory.integral_eq_zero_of_ae ?_
        filter_upwards [MeasureTheory.Lp.coeFn_zero (EuclideanSpace ℝ (Fin 3)) (2 : ENNReal)
          (MeasureTheory.volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin 3))))] with x hx
        rw [hx]; simp
      simp [hzero]
    · intro x _ t _
      have hg0 : gatingForce (κ := Fin 3) (fun _ _ ↦ (1 : ℝ)) (fun _ _ ↦ 1) 1 (fun _ ↦ 1 / 2) =
          0 := by
        ext _; simp [gatingForce_apply]; norm_num
      rw [hg0]
      have hmap : ContinuousLinearMap.toSpanSingleton ℝ (0 : Fin 3 → ℝ) = 0 := by ext; simp
      refine HasFDerivAtFilter.of_isLittleOTVS ?_
      simp only [sub_self, hmap, zero_apply]
      exact Asymptotics.IsLittleOTVS.zero _ _
    · intro x _ t _
      have hmap : ContinuousLinearMap.toSpanSingleton ℝ (fun _ : Fin 1 ↦ (0 : ℝ)) = 0 := by
        ext; simp
      refine HasFDerivAtFilter.of_isLittleOTVS ?_
      simp only [sub_self, hmap, zero_apply]
      exact Asymptotics.IsLittleOTVS.zero _ _

end NonVacuityWitness

end Papers.arxiv_2401_01745

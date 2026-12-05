module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Syver Døving Agdestein, Benjamin Sanderse,
   "Discretize first, filter next: learning divergence-consistent closure models for large-eddy
   simulation", arXiv:2403.18088, https://arxiv.org/abs/2403.18088, DOI:
   https://doi.org/10.1016/j.jcp.2024.113577. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun

/-!
# Wray Low-Storage Runge–Kutta Time Discretization and Divergence-Consistent Rollouts

Slope-form explicit Runge–Kutta stage evaluations, splitting-error-free predictor–Poisson–corrector
realizations, exact linear constraint (discrete divergence) preservation across stages, steps, and
multi-step unrolled trajectories, projected versus unprojected closure trajectory agreement, and
complete third-order characterization of Wray's three-stage low-storage Runge–Kutta scheme alongside
classical four-stage Runge–Kutta.

## Main declarations

- `rkStageSlopes`,
  `explicitStages_eq_add_sum_lt_rkStageSlopes`,
  `rkStageSlopes_eq_sum_lt`,
  `explicitStep_eq_add_sum_rkStageSlopes`,
  `eq_rkStageSlopes_of_forall_eq`,
  `existsUnique_rkStageSlopes`:
  stage-slope formulation of explicit Runge–Kutta integrators, equivalence with
  `ButcherTableau.explicitStages` and `ButcherTableau.explicitStep`, and stage-slope uniqueness.
- `rkPredictorCorrectorSlopes`,
  `rkPredictorCorrectorStep`,
  `rkPredictorCorrectorSlopes_eq_rkStageSlopes`,
  `rkPredictorCorrectorStep_eq_explicitStep`,
  `iterate_rkPredictorCorrectorStep_eq`,
  `tentativeVelocity_corrector_eq_explicitStep`:
  tentative-forcing, linear Poisson solve, and pressure-gradient velocity-correction realization
  and its zero-splitting-error equivalence with pressure-projected explicit Runge–Kutta steps.
- `map_rkStageSlopes_comp_eq_zero`,
  `map_explicitStages_comp_eq`,
  `map_explicitStages_comp_eq_zero`,
  `map_explicitStep_comp_eq`,
  `map_explicitStep_comp_eq_zero`,
  `map_explicitStep_comp_eq_zero_iff`,
  `map_explicitRollout_comp_eq`,
  `map_explicitRollout_comp_eq_zero`,
  `map_iterate_explicitStep_comp_eq`,
  `map_iterate_explicitStep_comp_eq_zero`,
  `explicitStep_proj_add_eq`,
  `explicitRollout_proj_add_eq`,
  `explicitRollout_proj_add_eq_of_map_eq_zero`,
  `map_forwardEuler_unprojected_closure_step`,
  `forwardEulerTableau_explicitRollout_one_sub_map`,
  `forwardEuler_rollout_one_closure_sub`:
  stagewise, stepwise, and unrolled rollout invariance of linear divergence defects under
  projected vector fields, equivalence of projected and unprojected closure rollouts on
  projector-fixed or divergence-free closures, unprojected divergence drift, and the one-step
  Forward Euler unrolled residual identity.
- `wray3Tableau`,
  `wray3Tableau_isExplicit`,
  `wray3Tableau_isNodeConsistent`,
  `wray3Tableau_isOrderOne`,
  `wray3Tableau_isOrderTwo`,
  `wray3Tableau_isOrderThree`,
  `wray3Step`,
  `wray3Tableau_explicitStep_eq_wray3Step`,
  `wray3Tableau_explicitStep_eq`,
  `wray3Tableau_explicitStep_mul_one`,
  `wray3Tableau_stabilityFunction`,
  `rk4Tableau`,
  `rk4Tableau_isExplicit`,
  `rk4Tableau_isNodeConsistent`,
  `rk4Tableau_isOrderThree`,
  `rk4Tableau_explicitStep_mul_one`,
  `rk4Tableau_sub_wray3Tableau_mul_one`:
  Wray's three-stage third-order low-storage Runge–Kutta Butcher tableau, closed-form three-stage
  update, cubic linear stability action, and classical four-stage Runge–Kutta Butcher tableau.

## Source correspondence

- `main.tex` (`arXiv:2403.18088v2`):
  - `\label{eq:dns}`: `map_explicitStep_comp_eq`, `map_explicitStep_comp_eq_zero`,
    `map_explicitStep_comp_eq_zero_iff`, `map_explicitRollout_comp_eq`,
    `map_explicitRollout_comp_eq_zero`, `map_iterate_explicitStep_comp_eq`.
  - `\label{sec:RK}` and `\label{eq:RKstep}`: `rkStageSlopes`,
    `explicitStages_eq_add_sum_lt_rkStageSlopes`, `rkStageSlopes_eq_sum_lt`,
    `explicitStep_eq_add_sum_rkStageSlopes`, `eq_rkStageSlopes_of_forall_eq`,
    `existsUnique_rkStageSlopes`, `rkPredictorCorrectorSlopes`, `rkPredictorCorrectorStep`,
    `rkPredictorCorrectorSlopes_eq_rkStageSlopes`, `rkPredictorCorrectorStep_eq_explicitStep`,
    `iterate_rkPredictorCorrectorStep_eq`, `tentativeVelocity_corrector_eq_explicitStep`,
    `wray3Tableau`, `wray3Tableau_isExplicit`, `wray3Tableau_isNodeConsistent`,
    `wray3Tableau_isOrderOne`, `wray3Tableau_isOrderTwo`, `wray3Tableau_isOrderThree`, `wray3Step`,
    `wray3Tableau_explicitStep_eq_wray3Step`, `wray3Tableau_explicitStep_eq`,
    `wray3Tableau_explicitStep_mul_one`, `wray3Tableau_stabilityFunction`.
  - `\label{eq:les}`, `\label{eq:les_divfree}`, and `\label{tab:compatibility}`:
    `explicitStages_proj_add_eq`, `explicitStep_proj_add_eq`, `explicitRollout_proj_add_eq`,
    `explicitRollout_proj_add_eq_of_map_eq_zero`, `map_forwardEuler_unprojected_closure_step`.
  - `\label{eq:Lprior}` and `\label{eq:Lpost}`: `rk4Tableau`, `rk4Tableau_isExplicit`,
    `rk4Tableau_isNodeConsistent`, `rk4Tableau_isOrderThree`, `rk4Tableau_explicitStep_mul_one`,
    `rk4Tableau_sub_wray3Tableau_mul_one`, `forwardEulerTableau_explicitRollout_one_sub_map`,
    `forwardEuler_rollout_one_closure_sub`.
-/

@[expose] public section

namespace Papers.arxiv_2403_18088

/-! ### Slope-Form Explicit Runge–Kutta Stage Recursion and Uniqueness -/

section StageSlopes
variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Stage-derivative vector `k_i = rhs (Y_i)` of an explicit Runge–Kutta tableau `T` for right-hand
side `rhs : E → E`, step size `Δt : ℝ`, and state `u : E`, evaluated along `T.explicitStages`. -/
def rkStageSlopes (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E) : Fin s → E :=
  fun i ↦ rhs (T.explicitStages rhs Δt u i)

lemma rkStageSlopes_def (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E) :
    rkStageSlopes T rhs Δt u = fun i ↦ rhs (T.explicitStages rhs Δt u i) := rfl

@[simp, grind =]
lemma rkStageSlopes_apply (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E) (i : Fin s) :
    rkStageSlopes T rhs Δt u i = rhs (T.explicitStages rhs Δt u i) := rfl

lemma rkStageSlopes_zero [NeZero s] (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E) :
    rkStageSlopes T rhs Δt u 0 = rhs u := by simp

lemma rkStageSlopes_zero_step (T : ButcherTableau s) (rhs : E → E) (u : E) (i : Fin s) :
    rkStageSlopes T rhs 0 u i = rhs u := by simp

/-- Reconstruction of the explicit Runge–Kutta stage state `Y_i` as a strictly lower-triangular
linear combination of the stage slopes `rkStageSlopes`. -/
theorem explicitStages_eq_add_sum_lt_rkStageSlopes (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ)
    (u : E) (i : Fin s) :
    T.explicitStages rhs Δt u i =
      u + Δt • ∑ j : Fin s,
        if j.1 < i.1 then T.matrix i j • rkStageSlopes T rhs Δt u j else 0 := by
  rw [T.explicitStages_apply]; rfl

/-- Strictly lower-triangular slope recursion satisfied by `rkStageSlopes`:
`k_i = rhs (u + Δt • ∑_{j < i} a_{ij} • k_j)`. -/
theorem rkStageSlopes_eq_sum_lt (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E)
    (i : Fin s) :
    rkStageSlopes T rhs Δt u i =
      rhs (u + Δt • ∑ j : Fin s,
        if j.1 < i.1 then T.matrix i j • rkStageSlopes T rhs Δt u j else 0) := by
  rw [rkStageSlopes_apply, T.explicitStages_apply]; rfl

/-- Representation of `ButcherTableau.explicitStep` as `u + Δt • ∑_i b_i • k_i` in terms of the
stage slopes `rkStageSlopes`. -/
theorem explicitStep_eq_add_sum_rkStageSlopes (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ)
    (u : E) :
    T.explicitStep rhs Δt u = u + Δt • ∑ i : Fin s, T.weights i • rkStageSlopes T rhs Δt u i :=
  T.explicitStep_eq_add_smul rhs Δt u

/-- Congruence of `rkStageSlopes` under strict lower-triangular matrix and vector-field equality. -/
theorem rkStageSlopes_congr {T₁ T₂ : ButcherTableau s} {rhs₁ rhs₂ : E → E} (Δt : ℝ) (u : E)
    (hA : ∀ i j : Fin s, j.1 < i.1 → T₁.matrix i j = T₂.matrix i j)
    (hrhs : ∀ y : E, rhs₁ y = rhs₂ y) :
    rkStageSlopes T₁ rhs₁ Δt u = rkStageSlopes T₂ rhs₂ Δt u := by
  ext i
  rw [rkStageSlopes_apply, rkStageSlopes_apply, T₁.explicitStages_congr Δt u hA hrhs, hrhs]

/-- Uniqueness of the explicit Runge–Kutta stage-slope tuple: any `k : Fin s → E` satisfying
`k_i = rhs (u + Δt • ∑_{j < i} a_{ij} • k_j)` for all `i` equals `rkStageSlopes T rhs Δt u`. -/
theorem eq_rkStageSlopes_of_forall_eq (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E)
    {k : Fin s → E}
    (hk : ∀ i : Fin s, k i = rhs (u + Δt • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • k j else 0)) :
    k = rkStageSlopes T rhs Δt u := by
  ext i
  suffices hrec : ∀ n : ℕ, ∀ m : Fin s, m.1 = n → k m = rkStageSlopes T rhs Δt u m from
    hrec i.1 i rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro m hm
    rw [hk m, rkStageSlopes_eq_sum_lt]
    congr 3
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < m.1
    · rw [ite_eq_left hj, ite_eq_left hj, ih j.1 (hm ▸ hj) j rfl]
    · rw [ite_eq_right hj, ite_eq_right hj]

/-- Existence and uniqueness (`∃!`) of the stage-slope vector solving the strictly lower-triangular
explicit Runge–Kutta slope recursion over any real module `E`. -/
theorem existsUnique_rkStageSlopes (T : ButcherTableau s) (rhs : E → E) (Δt : ℝ) (u : E) :
    ∃! k : Fin s → E, ∀ i : Fin s, k i = rhs (u + Δt • ∑ j : Fin s,
      if j.1 < i.1 then T.matrix i j • k j else 0) :=
  ⟨rkStageSlopes T rhs Δt u, rkStageSlopes_eq_sum_lt T rhs Δt u,
    fun _ hk ↦ eq_rkStageSlopes_of_forall_eq T rhs Δt u hk⟩

end StageSlopes

/-! ### Splitting-Error-Free Predictor–Poisson–Corrector Realization -/

section PredictorCorrector
variable {s : ℕ} {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- Stage-slope recursion of an explicit predictor–Poisson–corrector Runge–Kutta step: at stage `i`,
from intermediate state `Y_i = u + Δt • ∑_{j < i} a_{ij} • k_j`, one evaluates the tentative
forcing `k̃_i = F Y_i`, solves the linear Poisson map `p_i = S k̃_i`, and applies the pressure
gradient correction `k_i = k̃_i - G p_i`. -/
def rkPredictorCorrectorSlopes (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (Δt : ℝ) (u : E) : Fin s → E
  | i =>
    let Y := u + Δt • ∑ j : Fin s,
      if _ : j.1 < i.1 then T.matrix i j • rkPredictorCorrectorSlopes T F G S Δt u j else 0
    F Y - G (S (F Y))
termination_by i => i.1

lemma rkPredictorCorrectorSlopes_def (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (Δt : ℝ) (u : E) :
    rkPredictorCorrectorSlopes T F G S Δt u = fun i ↦
      let Y := u + Δt • ∑ j : Fin s,
        if j.1 < i.1 then T.matrix i j • rkPredictorCorrectorSlopes T F G S Δt u j else 0
      F Y - G (S (F Y)) := by
  ext i; conv_lhs => rw [rkPredictorCorrectorSlopes]
  rfl

@[grind =]
lemma rkPredictorCorrectorSlopes_apply (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (Δt : ℝ) (u : E) (i : Fin s) :
    rkPredictorCorrectorSlopes T F G S Δt u i =
      let Y := u + Δt • ∑ j : Fin s,
        if j.1 < i.1 then T.matrix i j • rkPredictorCorrectorSlopes T F G S Δt u j else 0
      F Y - G (S (F Y)) :=
  congrFun (rkPredictorCorrectorSlopes_def T F G S Δt u) i

@[simp, grind =]
lemma rkPredictorCorrectorSlopes_zero [NeZero s] (T : ButcherTableau s) (F : E → E)
    (G : Q →ₗ[ℝ] E) (S : E →ₗ[ℝ] Q) (Δt : ℝ) (u : E) :
    rkPredictorCorrectorSlopes T F G S Δt u 0 = F u - G (S (F u)) := by
  rw [rkPredictorCorrectorSlopes_apply]; simp

/-- One-step update map `u + Δt • ∑_i b_i • k_i` built from `rkPredictorCorrectorSlopes`. -/
def rkPredictorCorrectorStep (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (Δt : ℝ) (u : E) : E :=
  u + Δt • ∑ i : Fin s, T.weights i • rkPredictorCorrectorSlopes T F G S Δt u i

lemma rkPredictorCorrectorStep_def (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (Δt : ℝ) :
    rkPredictorCorrectorStep T F G S Δt =
      fun u ↦ u + Δt • ∑ i : Fin s, T.weights i • rkPredictorCorrectorSlopes T F G S Δt u i := rfl

@[simp, grind =]
lemma rkPredictorCorrectorStep_apply (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (Δt : ℝ) (u : E) :
    rkPredictorCorrectorStep T F G S Δt u =
      u + Δt • ∑ i : Fin s, T.weights i • rkPredictorCorrectorSlopes T F G S Δt u i := rfl

/-- At zero step size `Δt = 0`, `rkPredictorCorrectorStep` returns the initial state `u`. -/
@[grind =]
lemma rkPredictorCorrectorStep_zero_step (T : ButcherTableau s) (F : E → E) (G : Q →ₗ[ℝ] E)
    (S : E →ₗ[ℝ] Q) (u : E) :
    rkPredictorCorrectorStep T F G S 0 u = u := by simp

/-- Zero-splitting-error stage equivalence: whenever `P v = v - G (S v)` for all `v : E`, the
predictor–Poisson–corrector stage slopes coincide identically with `rkStageSlopes` of the
pressure-projected vector field `fun w ↦ P (F w)`. -/
theorem rkPredictorCorrectorSlopes_eq_rkStageSlopes (T : ButcherTableau s) (F : E → E)
    (G : Q →ₗ[ℝ] E) (S : E →ₗ[ℝ] Q) {P : E → E} (hP : ∀ v : E, P v = v - G (S v))
    (Δt : ℝ) (u : E) :
    rkPredictorCorrectorSlopes T F G S Δt u = rkStageSlopes T (fun w ↦ P (F w)) Δt u := by
  refine eq_rkStageSlopes_of_forall_eq T (fun w ↦ P (F w)) Δt u fun i ↦ ?_
  rw [rkPredictorCorrectorSlopes_apply, hP]

/-- Zero-splitting-error step equivalence: whenever `P v = v - G (S v)` for all `v : E`, one step
of `rkPredictorCorrectorStep` equals `T.explicitStep (fun w ↦ P (F w)) Δt u` with zero splitting
defect. -/
theorem rkPredictorCorrectorStep_eq_explicitStep (T : ButcherTableau s) (F : E → E)
    (G : Q →ₗ[ℝ] E) (S : E →ₗ[ℝ] Q) {P : E → E} (hP : ∀ v : E, P v = v - G (S v))
    (Δt : ℝ) (u : E) :
    rkPredictorCorrectorStep T F G S Δt u = T.explicitStep (fun w ↦ P (F w)) Δt u := by
  rw [rkPredictorCorrectorStep_apply, rkPredictorCorrectorSlopes_eq_rkStageSlopes T F G S hP Δt u,
    ← explicitStep_eq_add_sum_rkStageSlopes]

/-- Multi-step rollout equivalence: whenever `∀ v, P v = v - G (S v)`, `n` constant-step iterations
of `rkPredictorCorrectorStep` equal `(T.explicitStep (fun w ↦ P (F w)) Δt)^[n] u₀`. -/
theorem iterate_rkPredictorCorrectorStep_eq (T : ButcherTableau s) (F : E → E)
    (G : Q →ₗ[ℝ] E) (S : E →ₗ[ℝ] Q) {P : E → E} (hP : ∀ v : E, P v = v - G (S v))
    (Δt : ℝ) (u₀ : E) (n : ℕ) :
    (rkPredictorCorrectorStep T F G S Δt)^[n] u₀ =
      (T.explicitStep (fun w ↦ P (F w)) Δt)^[n] u₀ := by
  have hfun : rkPredictorCorrectorStep T F G S Δt = T.explicitStep (fun w ↦ P (F w)) Δt :=
    funext (rkPredictorCorrectorStep_eq_explicitStep T F G S hP Δt)
  rw [hfun]

/-- Tentative-velocity pressure-correction equivalence: when the initial state satisfies `S u = 0`
(for example when `D u = 0` and `S` factors through `D`) and `P v = v - G (S v)`, forming the
unprojected tentative end-of-step velocity `ũ = u + Δt • ∑_i b_i • F (Y_i)` along the projected
stages `Y_i` and correcting `ũ - G (S ũ)` recovers `T.explicitStep (fun w ↦ P (F w)) Δt u`. -/
theorem tentativeVelocity_corrector_eq_explicitStep (T : ButcherTableau s) (F : E → E)
    (G : Q →ₗ[ℝ] E) (S : E →ₗ[ℝ] Q) {P : E → E} (hP : ∀ v : E, P v = v - G (S v))
    (Δt : ℝ) {u : E} (hu : S u = 0) :
    let Y := T.explicitStages (fun w ↦ P (F w)) Δt u
    let uTilde := u + Δt • ∑ i : Fin s, T.weights i • F (Y i)
    uTilde - G (S uTilde) = T.explicitStep (fun w ↦ P (F w)) Δt u := by
  dsimp only
  rw [T.explicitStep_eq_add_smul, map_add, hu, zero_add, map_smul, map_sum, map_smul, map_sum]
  simp_rw [map_smul, hP, smul_sub, Finset.sum_sub_distrib, smul_sub]
  abel

end PredictorCorrector

/-! ### Linear Constraint Preservation and Closure Rollout Identities -/

section ConstraintPreservation
variable {s : ℕ} {E Q : Type*} [AddCommMonoid E] [Module ℝ E] [AddCommMonoid Q] [Module ℝ Q]

/-- Every stage slope of `fun w ↦ P (F w)` lies in `ker D` whenever `∀ v, D (P v) = 0`. -/
theorem map_rkStageSlopes_comp_eq_zero (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) (u : E) (i : Fin s) :
    D (rkStageSlopes T (fun w ↦ P (F w)) Δt u i) = 0 := by
  rw [rkStageSlopes_apply]
  exact hDP _

/-- Exact stagewise defect invariance: for every `T : ButcherTableau s`, forcing `F : E → E`, step
size `Δt : ℝ`, and state `u : E`, if `∀ v, D (P v) = 0`, then every intermediate stage state
`T.explicitStages (fun w ↦ P (F w)) Δt u i` has the same `D`-defect as `u`. -/
theorem map_explicitStages_comp_eq (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) (u : E) (i : Fin s) :
    D (T.explicitStages (fun w ↦ P (F w)) Δt u i) = D u := by
  rw [T.explicitStages_apply, map_add, map_smul, map_sum]
  have hsum : (∑ j : Fin s, D (if j.1 < i.1 then
      T.matrix i j • P (F (T.explicitStages (fun w ↦ P (F w)) Δt u j)) else 0)) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hj : j.1 < i.1
    · rw [ite_eq_left hj, map_smul, hDP, smul_zero]
    · rw [ite_eq_right hj, map_zero]
  rw [hsum, smul_zero, add_zero]

/-- If `D u = 0` and `∀ v, D (P v) = 0`, every intermediate explicit Runge–Kutta stage state is
constraint-free (`D Y_i = 0`). -/
theorem map_explicitStages_comp_eq_zero (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) {u : E} (hu : D u = 0) (i : Fin s) :
    D (T.explicitStages (fun w ↦ P (F w)) Δt u i) = 0 := by
  rw [map_explicitStages_comp_eq T hDP F Δt u i, hu]

/-- Exact one-step defect invariance: if `∀ v, D (P v) = 0`, then
`D (T.explicitStep (fun w ↦ P (F w)) Δt u) = D u` for any `T`, `F`, `Δt`, and `u`. -/
theorem map_explicitStep_comp_eq (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) (u : E) :
    D (T.explicitStep (fun w ↦ P (F w)) Δt u) = D u := by
  rw [T.explicitStep_eq_add_smul, map_add, map_smul, map_sum]
  have hsum : (∑ i : Fin s,
      D (T.weights i • P (F (T.explicitStages (fun w ↦ P (F w)) Δt u i)))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, hDP, smul_zero]
  rw [hsum, smul_zero, add_zero]

/-- One-step constraint preservation: if `D u = 0` and `∀ v, D (P v) = 0`, then
`D (T.explicitStep (fun w ↦ P (F w)) Δt u) = 0`. -/
theorem map_explicitStep_comp_eq_zero (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) {u : E} (hu : D u = 0) :
    D (T.explicitStep (fun w ↦ P (F w)) Δt u) = 0 := by
  rw [map_explicitStep_comp_eq T hDP F Δt u, hu]

/-- Necessary and sufficient initial-condition characterization for constraint-freeness after a
projected Runge–Kutta step: `D u_{n+1} = 0 ↔ D u_n = 0`. -/
theorem map_explicitStep_comp_eq_zero_iff (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) (u : E) :
    D (T.explicitStep (fun w ↦ P (F w)) Δt u) = 0 ↔ D u = 0 := by
  rw [map_explicitStep_comp_eq T hDP F Δt u]

/-- Variable-step unrolled rollout defect invariance: for any step-size sequence `Δts : ℕ → ℝ` and
horizon `n : ℕ`, `D (T.explicitRollout (fun w ↦ P (F w)) Δts u₀ n) = D u₀`. -/
theorem map_explicitRollout_comp_eq (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δts : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    D (T.explicitRollout (fun w ↦ P (F w)) Δts u₀ n) = D u₀ := by
  induction n with
  | zero => simp
  | succ m ih => rw [T.explicitRollout_succ, map_explicitStep_comp_eq T hDP F (Δts m), ih]

/-- Variable-step unrolled rollout constraint preservation: if `D u₀ = 0` and `∀ v, D (P v) = 0`,
then `D (T.explicitRollout (fun w ↦ P (F w)) Δts u₀ n) = 0` for every step `n : ℕ`. -/
theorem map_explicitRollout_comp_eq_zero (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δts : ℕ → ℝ) {u₀ : E} (hu₀ : D u₀ = 0) (n : ℕ) :
    D (T.explicitRollout (fun w ↦ P (F w)) Δts u₀ n) = 0 := by
  rw [map_explicitRollout_comp_eq T hDP F Δts u₀ n, hu₀]

/-- Constant-step iterated rollout defect invariance: for any step size `Δt : ℝ` and `n : ℕ`,
`D ((T.explicitStep (fun w ↦ P (F w)) Δt)^[n] u₀) = D u₀`. -/
theorem map_iterate_explicitStep_comp_eq (T : ButcherTableau s) {D : E →ₗ[ℝ] Q} {P : E →ₗ[ℝ] E}
    (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) (u₀ : E) (n : ℕ) :
    D ((T.explicitStep (fun w ↦ P (F w)) Δt)^[n] u₀) = D u₀ := by
  rw [← T.explicitRollout_const_step, map_explicitRollout_comp_eq T hDP F _ u₀ n]

/-- Constant-step iterated rollout constraint preservation from `D u₀ = 0`. -/
theorem map_iterate_explicitStep_comp_eq_zero (T : ButcherTableau s) {D : E →ₗ[ℝ] Q}
    {P : E →ₗ[ℝ] E} (hDP : ∀ v : E, D (P v) = 0) (F : E → E) (Δt : ℝ) {u₀ : E}
    (hu₀ : D u₀ = 0) (n : ℕ) :
    D ((T.explicitStep (fun w ↦ P (F w)) Δt)^[n] u₀) = 0 := by
  rw [map_iterate_explicitStep_comp_eq T hDP F Δt u₀ n, hu₀]

/-- Stage agreement of the projected closure model `w ↦ P (F w + m w)` and unprojected closure
model `w ↦ P (F w) + m w` whenever `m` is pointwise fixed by the linear map `P`. -/
theorem explicitStages_proj_add_eq (T : ButcherTableau s) (P : E →ₗ[ℝ] E) (F : E → E)
    {m : E → E} (hm : ∀ w : E, P (m w) = m w) (Δt : ℝ) (u : E) :
    T.explicitStages (fun w ↦ P (F w + m w)) Δt u =
      T.explicitStages (fun w ↦ P (F w) + m w) Δt u :=
  T.explicitStages_congr Δt u (fun _ _ _ ↦ rfl) fun w ↦ by rw [map_add, hm w]

/-- Step agreement of the projected closure model `w ↦ P (F w + m w)` and unprojected closure
model `w ↦ P (F w) + m w` whenever `∀ w, P (m w) = m w` (covering both `m = 0` and projector-fixed
closures). -/
theorem explicitStep_proj_add_eq (T : ButcherTableau s) (P : E →ₗ[ℝ] E) (F : E → E)
    {m : E → E} (hm : ∀ w : E, P (m w) = m w) (Δt : ℝ) (u : E) :
    T.explicitStep (fun w ↦ P (F w + m w)) Δt u =
      T.explicitStep (fun w ↦ P (F w) + m w) Δt u :=
  T.explicitStep_congr Δt u (fun _ _ _ ↦ rfl) rfl fun w ↦ by rw [map_add, hm w]

/-- Multi-step rollout agreement of the projected closure model `w ↦ P (F w + m w)` and unprojected
closure model `w ↦ P (F w) + m w` across arbitrary step-size schedules `Δts : ℕ → ℝ` whenever
`∀ w, P (m w) = m w`. -/
theorem explicitRollout_proj_add_eq (T : ButcherTableau s) (P : E →ₗ[ℝ] E) (F : E → E)
    {m : E → E} (hm : ∀ w : E, P (m w) = m w) (Δts : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    T.explicitRollout (fun w ↦ P (F w + m w)) Δts u₀ n =
      T.explicitRollout (fun w ↦ P (F w) + m w) Δts u₀ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [T.explicitRollout_succ, T.explicitRollout_succ, ih, explicitStep_proj_add_eq T P F hm]

end ConstraintPreservation

section DivergenceFreeClosure
variable {s : ℕ} {E Q : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup Q] [Module ℝ Q]

/-- When `P` has the Helmholtz–Chorin form `P v = v - R (D v)` for linear maps `D : E →ₗ[ℝ] Q` and
`R : Q →ₗ[ℝ] E`, any divergence-free closure `∀ w, D (m w) = 0` satisfies `P (m w) = m w` and hence
produces identical unrolled trajectories under `w ↦ P (F w + m w)` and `w ↦ P (F w) + m w`. -/
theorem explicitRollout_proj_add_eq_of_map_eq_zero (T : ButcherTableau s) (D : E →ₗ[ℝ] Q)
    (R : Q →ₗ[ℝ] E) (P : E →ₗ[ℝ] E) (hP : ∀ v : E, P v = v - R (D v)) (F : E → E)
    {m : E → E} (hm : ∀ w : E, D (m w) = 0) (Δts : ℕ → ℝ) (u₀ : E) (n : ℕ) :
    T.explicitRollout (fun w ↦ P (F w + m w)) Δts u₀ n =
      T.explicitRollout (fun w ↦ P (F w) + m w) Δts u₀ n :=
  explicitRollout_proj_add_eq T P F
    (fun w ↦ by rw [hP (m w), hm w, map_zero, sub_zero]) Δts u₀ n

end DivergenceFreeClosure

section ForwardEulerOneStepUnroll
variable {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup E₂] [Module ℝ E₂]

@[simp, grind =]
lemma forwardEulerTableau_explicitStep (rhs : E₁ → E₁) (Δt : ℝ) (u : E₁) :
    forwardEulerTableau.explicitStep rhs Δt u = u + Δt • rhs u := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_one, forwardEulerTableau_weights_apply,
    one_smul, ButcherTableau.explicitStages_zero]

/-- One step (`n = 1`) of `forwardEulerTableau.explicitRollout` advances `u₀` by
`Δts 0 • rhs u₀`. -/
@[grind =]
lemma forwardEulerTableau_explicitRollout_one (rhs : E₁ → E₁) (Δts : ℕ → ℝ) (u₀ : E₁) :
    forwardEulerTableau.explicitRollout rhs Δts u₀ 1 = u₀ + Δts 0 • rhs u₀ := by
  rw [ButcherTableau.explicitRollout_succ, ButcherTableau.explicitRollout_zero,
    forwardEulerTableau_explicitStep]

/-- Exact divergence defect after one Forward Euler step of the unprojected closure formulation
`w ↦ P (F w) + m w`: `D v₁ = D u₀ + Δt • D (m u₀)` whenever `∀ v, D (P v) = 0`, showing that
from `D u₀ = 0` at `Δt ≠ 0`, `D v₁ = 0` requires `D (m u₀) = 0`. -/
theorem map_forwardEuler_unprojected_closure_step {D : E₁ →ₗ[ℝ] E₂} {P : E₁ →ₗ[ℝ] E₁}
    (hDP : ∀ v : E₁, D (P v) = 0) (F m : E₁ → E₁) (Δt : ℝ) (u₀ : E₁) :
    D (forwardEulerTableau.explicitStep (fun w ↦ P (F w) + m w) Δt u₀) =
      D u₀ + Δt • D (m u₀) := by
  rw [forwardEulerTableau_explicitStep, map_add, map_smul, map_add, hDP, zero_add]

/-- One-step Forward Euler unrolled trajectory difference across a linear filter `Φ : E₁ →ₗ[ℝ] E₂`
from matched initial data `v̄₀ = Φ u₀`:
`v̄₁ - Φ u₁ = Δt • (rhs₁ (Φ u₀) - Φ (rhs₂ u₀))`. -/
theorem forwardEulerTableau_explicitRollout_one_sub_map (Φ : E₁ →ₗ[ℝ] E₂) (rhs₁ : E₂ → E₂)
    (rhs₂ : E₁ → E₁) (Δt : ℝ) (u₀ : E₁) :
    forwardEulerTableau.explicitRollout rhs₁ (fun _ ↦ Δt) (Φ u₀) 1 -
        Φ (forwardEulerTableau.explicitRollout rhs₂ (fun _ ↦ Δt) u₀ 1) =
      Δt • (rhs₁ (Φ u₀) - Φ (rhs₂ u₀)) := by
  rw [forwardEulerTableau_explicitRollout_one, forwardEulerTableau_explicitRollout_one,
    map_add, map_smul, smul_sub]
  abel

/-- Specialization of the one-step Forward Euler unrolled difference to a coarse closure model
`rhs₁ v̄ = base v̄ + m v̄` against exact filtered dynamics `Φ (rhs₂ u₀) = base (Φ u₀) + c u₀`:
the one-step trajectory error equals `Δt • (m (Φ u₀) - c u₀)`. -/
theorem forwardEuler_rollout_one_closure_sub (Φ : E₁ →ₗ[ℝ] E₂) (base m : E₂ → E₂)
    (rhs₂ : E₁ → E₁) (c : E₁ → E₂) (Δt : ℝ) (u₀ : E₁)
    (hcomm : Φ (rhs₂ u₀) = base (Φ u₀) + c u₀) :
    forwardEulerTableau.explicitRollout (fun v ↦ base v + m v) (fun _ ↦ Δt) (Φ u₀) 1 -
        Φ (forwardEulerTableau.explicitRollout rhs₂ (fun _ ↦ Δt) u₀ 1) =
      Δt • (m (Φ u₀) - c u₀) := by
  rw [forwardEulerTableau_explicitRollout_one_sub_map, hcomm, add_sub_add_left_eq_sub]

end ForwardEulerOneStepUnroll

/-! ### Wray's Three-Stage Third-Order Low-Storage Runge–Kutta Tableau (`Wray3`) -/

section Wray3Tableau

/-- Wray's three-stage, third-order low-storage explicit Runge–Kutta Butcher tableau (`Wray3`) with
subdiagonal entries `a_{10} = 8 / 15`, `a_{20} = 1 / 4`, `a_{21} = 5 / 12`, quadrature weights
`b = (1 / 4, 0, 3 / 4)`, and stage abscissae `c = (0, 8 / 15, 2 / 3)`. -/
noncomputable def wray3Tableau : ButcherTableau 3 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 8 / 15 | 2, 0 => 1 / 4 | 2, 1 => 5 / 12 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 4 | 1 => 0 | _ => 3 / 4
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 8 / 15 | _ => 2 / 3

lemma wray3Tableau_def : wray3Tableau =
    ⟨Matrix.of fun i j ↦
        match i.1, j.1 with | 1, 0 => 8 / 15 | 2, 0 => 1 / 4 | 2, 1 => 5 / 12 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 4 | 1 => 0 | _ => 3 / 4,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 8 / 15 | _ => 2 / 3⟩ := rfl

@[simp, grind =] lemma wray3Tableau_matrix_of_le {i j : Fin 3} (hij : i ≤ j) :
    wray3Tableau.matrix i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [wray3Tableau]
@[simp, grind =] lemma wray3Tableau_matrix_one_zero : wray3Tableau.matrix 1 0 = 8 / 15 := rfl
@[simp, grind =] lemma wray3Tableau_matrix_two_zero : wray3Tableau.matrix 2 0 = 1 / 4 := rfl
@[simp, grind =] lemma wray3Tableau_matrix_two_one : wray3Tableau.matrix 2 1 = 5 / 12 := rfl
@[simp, grind =] lemma wray3Tableau_weights_zero : wray3Tableau.weights 0 = 1 / 4 := rfl
@[simp, grind =] lemma wray3Tableau_weights_one : wray3Tableau.weights 1 = 0 := rfl
@[simp, grind =] lemma wray3Tableau_weights_two : wray3Tableau.weights 2 = 3 / 4 := rfl
@[simp, grind =] lemma wray3Tableau_nodes_zero : wray3Tableau.nodes 0 = 0 := rfl
@[simp, grind =] lemma wray3Tableau_nodes_one : wray3Tableau.nodes 1 = 8 / 15 := rfl
@[simp, grind =] lemma wray3Tableau_nodes_two : wray3Tableau.nodes 2 = 2 / 3 := rfl

@[simp, grind =]
lemma wray3Tableau_rowSumNorm : wray3Tableau.rowSumNorm = 2 / 3 := by
  rw [ButcherTableau.rowSumNorm_def]
  have hsup : (Finset.univ.sup fun i : Fin 3 ↦ ∑ j : Fin 3, ‖wray3Tableau.matrix i j‖₊) =
      (2 / 3 : NNReal) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · rw [Fin.sum_univ_three]; fin_cases i <;> norm_num [← NNReal.coe_le_coe]
    · refine le_trans ?_
        (Finset.le_sup (f := fun i : Fin 3 ↦ ∑ j : Fin 3, ‖wray3Tableau.matrix i j‖₊)
          (Finset.mem_univ (2 : Fin 3)))
      rw [Fin.sum_univ_three]; norm_num [← NNReal.coe_le_coe]
  rw [hsup]; norm_num

@[simp, grind =]
lemma wray3Tableau_weightNorm : wray3Tableau.weightNorm = 1 := by
  rw [ButcherTableau.weightNorm_def, Fin.sum_univ_three]; norm_num

/-- Wray's three-stage tableau `wray3Tableau` is explicit (`a_{ij} = 0` for `i ≤ j`). -/
theorem wray3Tableau_isExplicit : wray3Tableau.IsExplicit :=
  fun _ _ hij ↦ wray3Tableau_matrix_of_le hij

/-- Wray's three-stage tableau `wray3Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem wray3Tableau_isNodeConsistent : wray3Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_three]; fin_cases i <;> norm_num

/-- Wray's three-stage tableau `wray3Tableau` satisfies the classical order-1 Butcher condition
`∑_i b_i = 1`. -/
theorem wray3Tableau_isOrderOne : wray3Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_three]; norm_num

/-- Wray's three-stage tableau `wray3Tableau` satisfies the classical order-2 Butcher conditions
`∑_i b_i = 1` and `∑_i b_i c_i = 1 / 2`. -/
theorem wray3Tableau_isOrderTwo : wray3Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, Fin.sum_univ_three]
  exact ⟨wray3Tableau_isOrderOne, by norm_num⟩

/-- Wray's three-stage tableau `wray3Tableau` satisfies all classical order-3 Butcher conditions:
order 2 together with `∑_i b_i c_i^2 = 1 / 3` and `∑_{i,j} b_i a_{ij} c_j = 1 / 6`. -/
theorem wray3Tableau_isOrderThree : wray3Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨wray3Tableau_isOrderTwo, ?_, ?_⟩
  · rw [Fin.sum_univ_three]; norm_num
  · simp_rw [Fin.sum_univ_three]; norm_num

/-- Determinant of the Wray3 complex stability pencil: `det(I_3 - z A_ℂ) = 1` for all `z : ℂ`. -/
theorem det_wray3Tableau_stabilityPencil (z : ℂ) : (wray3Tableau.stabilityPencil z).det = 1 := by
  rw [Matrix.det_fin_three]; simp [ButcherTableau.stabilityPencil_apply]

/-- Cubic polynomial linear stability function `R(z) = 1 + z + z^2 / 2 + z^3 / 6` of
`wray3Tableau`. -/
theorem wray3Tableau_stabilityFunction (z : ℂ) :
    wray3Tableau.stabilityFunction z = 1 + z + z ^ 2 / 2 + z ^ 3 / 6 := by
  have hdet : (wray3Tableau.stabilityPencil z).det ≠ 0 := by
    rw [det_wray3Tableau_stabilityPencil]; exact one_ne_zero
  rw [wray3Tableau.stabilityFunction_eq_det_div hdet, det_wray3Tableau_stabilityPencil, div_one,
    Matrix.det_fin_three]
  simp only [Matrix.add_apply, ButcherTableau.stabilityPencil_apply, Fin.isValue]
  norm_num [Matrix.vecMulVec_apply, ButcherTableau.complexWeights_apply]
  ring

end Wray3Tableau

section Wray3Step
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Closed-form three-stage Wray third-order step map on any real module `E`:
`u + Δt • ((1 / 4) • k₁ + (3 / 4) • k₃)` with `k₁ = rhs u`,
`k₂ = rhs (u + ((8 / 15) * Δt) • k₁)`, and
`k₃ = rhs (u + Δt • ((1 / 4) • k₁ + (5 / 12) • k₂))`. -/
noncomputable def wray3Step (rhs : E → E) (Δt : ℝ) (u : E) : E :=
  let k₁ := rhs u
  let k₂ := rhs (u + ((8 / 15 : ℝ) * Δt) • k₁)
  let k₃ := rhs (u + Δt • ((1 / 4 : ℝ) • k₁ + (5 / 12 : ℝ) • k₂))
  u + Δt • ((1 / 4 : ℝ) • k₁ + (3 / 4 : ℝ) • k₃)

lemma wray3Step_def (rhs : E → E) (Δt : ℝ) :
    wray3Step rhs Δt = fun u ↦
      let k₁ := rhs u
      let k₂ := rhs (u + ((8 / 15 : ℝ) * Δt) • k₁)
      let k₃ := rhs (u + Δt • ((1 / 4 : ℝ) • k₁ + (5 / 12 : ℝ) • k₂))
      u + Δt • ((1 / 4 : ℝ) • k₁ + (3 / 4 : ℝ) • k₃) := rfl

@[simp, grind =]
lemma wray3Step_apply (rhs : E → E) (Δt : ℝ) (u : E) :
    wray3Step rhs Δt u =
      let k₁ := rhs u
      let k₂ := rhs (u + ((8 / 15 : ℝ) * Δt) • k₁)
      let k₃ := rhs (u + Δt • ((1 / 4 : ℝ) • k₁ + (5 / 12 : ℝ) • k₂))
      u + Δt • ((1 / 4 : ℝ) • k₁ + (3 / 4 : ℝ) • k₃) := rfl

@[simp, grind =]
lemma wray3Tableau_explicitStages_one (rhs : E → E) (Δt : ℝ) (u : E) :
    wray3Tableau.explicitStages rhs Δt u 1 = u + ((8 / 15 : ℝ) * Δt) • rhs u := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_one_iff, ↓reduceIte,
    Nat.lt_irrefl, OfNat.ofNat_ne_zero, wray3Tableau_matrix_one_zero,
    ButcherTableau.explicitStages_zero, add_zero, smul_smul, mul_comm Δt]

@[simp, grind =]
lemma wray3Tableau_explicitStages_two (rhs : E → E) (Δt : ℝ) (u : E) :
    wray3Tableau.explicitStages rhs Δt u 2 =
      u + Δt • ((1 / 4 : ℝ) • rhs u +
        (5 / 12 : ℝ) • rhs (u + ((8 / 15 : ℝ) * Δt) • rhs u)) := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_three]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.zero_lt_two,
    Nat.one_lt_ofNat, Nat.lt_irrefl, ↓reduceIte, wray3Tableau_matrix_two_zero,
    ButcherTableau.explicitStages_zero, wray3Tableau_matrix_two_one,
    wray3Tableau_explicitStages_one, add_zero]

/-- Identification of `wray3Tableau.explicitStep` with the closed-form three-stage map `wray3Step`
over every real module `E`. -/
theorem wray3Tableau_explicitStep_eq_wray3Step (rhs : E → E) (Δt : ℝ) (u : E) :
    wray3Tableau.explicitStep rhs Δt u = wray3Step rhs Δt u := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_three, wray3Step_apply]
  simp only [Fin.isValue, wray3Tableau_weights_zero, ButcherTableau.explicitStages_zero,
    wray3Tableau_weights_one, zero_smul, add_zero, wray3Tableau_weights_two,
    wray3Tableau_explicitStages_two]

/-- Expanded closed-form three-stage expression for `wray3Tableau.explicitStep` eliminating the
zero-weighted second-stage readout term `b_2 = 0`. -/
theorem wray3Tableau_explicitStep_eq (rhs : E → E) (Δt : ℝ) (u : E) :
    wray3Tableau.explicitStep rhs Δt u =
      let k₁ := rhs u
      let k₂ := rhs (u + ((8 / 15 : ℝ) * Δt) • k₁)
      let k₃ := rhs (u + Δt • ((1 / 4 : ℝ) • k₁ + (5 / 12 : ℝ) • k₂))
      u + Δt • ((1 / 4 : ℝ) • k₁ + (3 / 4 : ℝ) • k₃) :=
  wray3Tableau_explicitStep_eq_wray3Step rhs Δt u

/-- Exact third-order Taylor polynomial reproduction of `wray3Tableau.explicitStep` on the scalar
autonomous linear test equation `f y = μ * y` at unit initial value:
`1 + (μ * Δt) + (μ * Δt)^2 / 2 + (μ * Δt)^3 / 6`. -/
theorem wray3Tableau_explicitStep_mul_one (μ Δt : ℝ) :
    wray3Tableau.explicitStep (fun y : ℝ ↦ μ * y) Δt 1 =
      1 + (μ * Δt) + (μ * Δt) ^ 2 / 2 + (μ * Δt) ^ 3 / 6 := by
  rw [wray3Tableau_explicitStep_eq_wray3Step, wray3Step_apply]
  dsimp only; simp only [smul_eq_mul]; ring

end Wray3Step

/-! ### Classical Four-Stage Fourth-Order Runge–Kutta Tableau (`RK4`) -/

section RK4Tableau

/-- Classical four-stage explicit Runge–Kutta Butcher tableau (`RK4`) with subdiagonal entries
`a_{10} = 1 / 2`, `a_{21} = 1 / 2`, `a_{32} = 1`, quadrature weights
`b = (1 / 6, 1 / 3, 1 / 3, 1 / 6)`, and stage abscissae `c = (0, 1 / 2, 1 / 2, 1)`. -/
noncomputable def rk4Tableau : ButcherTableau 4 where
  matrix := Matrix.of fun i j ↦
    match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0
  weights := fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6
  nodes := fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1

lemma rk4Tableau_def : rk4Tableau =
    ⟨Matrix.of fun i j ↦
        match i.1, j.1 with | 1, 0 => 1 / 2 | 2, 1 => 1 / 2 | 3, 2 => 1 | _, _ => 0,
      fun i ↦ match i.1 with | 0 => 1 / 6 | 1 => 1 / 3 | 2 => 1 / 3 | _ => 1 / 6,
      fun i ↦ match i.1 with | 0 => 0 | 1 => 1 / 2 | 2 => 1 / 2 | _ => 1⟩ := rfl

@[simp, grind =] lemma rk4Tableau_matrix_of_le {i j : Fin 4} (hij : i ≤ j) :
    rk4Tableau.matrix i j = 0 := by fin_cases i <;> fin_cases j <;> simp_all [rk4Tableau]
@[simp, grind =] lemma rk4Tableau_matrix_one_zero : rk4Tableau.matrix 1 0 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_two_zero : rk4Tableau.matrix 2 0 = 0 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_two_one : rk4Tableau.matrix 2 1 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_three_zero : rk4Tableau.matrix 3 0 = 0 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_three_one : rk4Tableau.matrix 3 1 = 0 := rfl
@[simp, grind =] lemma rk4Tableau_matrix_three_two : rk4Tableau.matrix 3 2 = 1 := rfl
@[simp, grind =] lemma rk4Tableau_weights_zero : rk4Tableau.weights 0 = 1 / 6 := rfl
@[simp, grind =] lemma rk4Tableau_weights_one : rk4Tableau.weights 1 = 1 / 3 := rfl
@[simp, grind =] lemma rk4Tableau_weights_two : rk4Tableau.weights 2 = 1 / 3 := rfl
@[simp, grind =] lemma rk4Tableau_weights_three : rk4Tableau.weights 3 = 1 / 6 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_zero : rk4Tableau.nodes 0 = 0 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_one : rk4Tableau.nodes 1 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_two : rk4Tableau.nodes 2 = 1 / 2 := rfl
@[simp, grind =] lemma rk4Tableau_nodes_three : rk4Tableau.nodes 3 = 1 := rfl

/-- The classical 4-stage `rk4Tableau` is explicit (`a_{ij} = 0` for `i ≤ j`). -/
theorem rk4Tableau_isExplicit : rk4Tableau.IsExplicit :=
  fun _ _ hij ↦ rk4Tableau_matrix_of_le hij

/-- The classical 4-stage `rk4Tableau` is node-consistent (`c_i = ∑_j a_{ij}`). -/
theorem rk4Tableau_isNodeConsistent : rk4Tableau.IsNodeConsistent := by
  rw [ButcherTableau.isNodeConsistent_iff]
  intro i; rw [Fin.sum_univ_four]; fin_cases i <;> norm_num

/-- The classical 4-stage `rk4Tableau` satisfies the order-1 Butcher condition. -/
theorem rk4Tableau_isOrderOne : rk4Tableau.IsOrderOne := by
  rw [ButcherTableau.isOrderOne_iff, Fin.sum_univ_four]; norm_num

/-- The classical 4-stage `rk4Tableau` satisfies the order-2 Butcher conditions. -/
theorem rk4Tableau_isOrderTwo : rk4Tableau.IsOrderTwo := by
  rw [ButcherTableau.isOrderTwo_iff, Fin.sum_univ_four]
  exact ⟨rk4Tableau_isOrderOne, by norm_num⟩

/-- The classical 4-stage `rk4Tableau` satisfies all classical order-3 Butcher conditions. -/
theorem rk4Tableau_isOrderThree : rk4Tableau.IsOrderThree := by
  rw [ButcherTableau.isOrderThree_iff]
  refine ⟨rk4Tableau_isOrderTwo, ?_, ?_⟩
  · rw [Fin.sum_univ_four]; norm_num
  · simp_rw [Fin.sum_univ_four]; norm_num

section RK4Step
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

@[simp, grind =]
lemma rk4Tableau_explicitStages_one (rhs : E → E) (Δt : ℝ) (u : E) :
    rk4Tableau.explicitStages rhs Δt u 1 = u + ((1 / 2 : ℝ) * Δt) • rhs u := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, Nat.lt_one_iff, ↓reduceIte,
    Nat.lt_irrefl, OfNat.ofNat_ne_zero, show (3 : Fin 4).1 = 3 from rfl,
    rk4Tableau_matrix_one_zero, ButcherTableau.explicitStages_zero, add_zero, smul_smul,
    mul_comm Δt]

@[simp, grind =]
lemma rk4Tableau_explicitStages_two (rhs : E → E) (Δt : ℝ) (u : E) :
    rk4Tableau.explicitStages rhs Δt u 2 =
      u + ((1 / 2 : ℝ) * Δt) • rhs (u + ((1 / 2 : ℝ) * Δt) • rhs u) := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, Nat.zero_lt_two, Nat.one_lt_ofNat, Nat.lt_irrefl,
    Nat.not_lt.mpr (by decide : 2 ≤ 3), ↓reduceIte, rk4Tableau_matrix_two_zero, zero_smul,
    zero_add, rk4Tableau_matrix_two_one, rk4Tableau_explicitStages_one, add_zero, smul_smul,
    mul_comm Δt]

@[simp, grind =]
lemma rk4Tableau_explicitStages_three (rhs : E → E) (Δt : ℝ) (u : E) :
    rk4Tableau.explicitStages rhs Δt u 3 =
      u + Δt • rhs (u + ((1 / 2 : ℝ) * Δt) • rhs (u + ((1 / 2 : ℝ) * Δt) • rhs u)) := by
  rw [ButcherTableau.explicitStages_apply, Fin.sum_univ_four]
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).1 = 3 from rfl, show 0 < 3 by decide, show 1 < 3 by decide,
    show 2 < 3 by decide, Nat.lt_irrefl, ↓reduceIte, rk4Tableau_matrix_three_zero,
    rk4Tableau_matrix_three_one, rk4Tableau_matrix_three_two, zero_smul, one_smul, zero_add,
    add_zero, rk4Tableau_explicitStages_two]

/-- Closed-form four-stage expression for `rk4Tableau.explicitStep` over any real module `E`. -/
theorem rk4Tableau_explicitStep_eq (rhs : E → E) (Δt : ℝ) (u : E) :
    rk4Tableau.explicitStep rhs Δt u =
      let k₁ := rhs u
      let k₂ := rhs (u + ((1 / 2 : ℝ) * Δt) • k₁)
      let k₃ := rhs (u + ((1 / 2 : ℝ) * Δt) • k₂)
      let k₄ := rhs (u + Δt • k₃)
      u + Δt • ((1 / 6 : ℝ) • k₁ + (1 / 3 : ℝ) • k₂ + (1 / 3 : ℝ) • k₃ + (1 / 6 : ℝ) • k₄) := by
  rw [ButcherTableau.explicitStep_eq_add_smul, Fin.sum_univ_four]
  simp only [Fin.isValue, rk4Tableau_weights_zero, ButcherTableau.explicitStages_zero,
    rk4Tableau_weights_one, rk4Tableau_explicitStages_one, rk4Tableau_weights_two,
    rk4Tableau_explicitStages_two, rk4Tableau_weights_three, rk4Tableau_explicitStages_three]

/-- Exact fourth-order Taylor polynomial reproduction of `rk4Tableau.explicitStep` on the scalar
autonomous linear test equation `f y = μ * y` at unit initial value:
`1 + (μ * Δt) + (μ * Δt)^2 / 2 + (μ * Δt)^3 / 6 + (μ * Δt)^4 / 24`. -/
theorem rk4Tableau_explicitStep_mul_one (μ Δt : ℝ) :
    rk4Tableau.explicitStep (fun y : ℝ ↦ μ * y) Δt 1 =
      1 + (μ * Δt) + (μ * Δt) ^ 2 / 2 + (μ * Δt) ^ 3 / 6 + (μ * Δt) ^ 4 / 24 := by
  rw [rk4Tableau_explicitStep_eq]
  dsimp only; simp only [smul_eq_mul]; ring

/-- Exact fourth-order discrepancy `(μ * Δt)^4 / 24` separating `rk4Tableau` from `wray3Tableau`
along the scalar linear test ODE `f y = μ * y`. -/
theorem rk4Tableau_sub_wray3Tableau_mul_one (μ Δt : ℝ) :
    rk4Tableau.explicitStep (fun y : ℝ ↦ μ * y) Δt 1 -
        wray3Tableau.explicitStep (fun y : ℝ ↦ μ * y) Δt 1 =
      (μ * Δt) ^ 4 / 24 := by
  rw [rk4Tableau_explicitStep_mul_one, wray3Tableau_explicitStep_mul_one]
  ring

end RK4Step

end RK4Tableau

end Papers.arxiv_2403_18088

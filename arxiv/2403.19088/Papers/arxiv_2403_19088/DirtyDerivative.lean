module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matteo Marchi, Jonathan Bunton,
   João Pedro Silvestre, and Paulo Tabuada, "A Framework for Time-Varying Optimization via
   Derivative Estimation", arXiv:2403.19088, https://arxiv.org/abs/2403.19088. Original paper
   copyright (c) 2024 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19088.CompanionLTI

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.ODE.Inhomogeneous

/-!
# Recursive Dirty-Derivative Estimator and Input-to-Output Error Bounds

Formalization of the recursive $k$-th order dirty-derivative estimator, its state-space and
frequency-domain realizations, estimation error dynamics, Theorem 1 (exponential IOS error bounds
and asymptotic convergence guarantees), the sinusoidal counterexample to the printed `lim_{t→∞}`
claim, and Remarks 3–5 from `main.tex` (Section 4, lines 286–436).

## Main declarations

- **State space, ODE realization, and well-posedness**: `DirtyDerivState`,
  `dirtyDerivStateToLp`, `norm_toLp_le_norm_dirtyDerivStateToLp`, `ddEstimate`,
  `ddNextEstimate`, `IsDirtyDerivSol`, `existsUnique_isDirtyDerivSol`.
- **Frequency-domain realization of Eq. (9)**: `ddTransferOutput`,
  `ddTransferError`, `ddCascadeMatrix`, `ddCascadeInputVec`, `ddCascadeOutputVec`,
  `sisoTransferFun_dirtyDeriv_eq`, `sisoTransferFun_ddCascadeMatrix_eq`,
  `ddTransferError_self`, `ddTransferError_succ`.
- **Error state and ODE reduction**: `ddErrorState`, `ddOutputVec_dotProduct_ddErrorState`,
  `hasDerivAt_iteratedDeriv_of_contDiff`, `hasDerivAt_iteratedDeriv_of_differentiableAt`,
  `hasDerivAt_ddErrorState`.
- **Theorem 1 and sinusoidal counterexample**: `dirtyDeriv_error_bound_linear`,
  `dirtyDeriv_error_bound`, `dirtyDeriv_limsup_le`,
  `not_exists_tendsto_dirtyDeriv_sin`, `not_exists_tendsto_dirtyDeriv_sin_of_sol`.
- **Vector estimator, high-gain scaling, and polynomial signals (Remarks 3–5)**:
  `VecDirtyDerivState`, `vecDirtyDerivStateToLp`, `vecDdEstimate`,
  `IsVecDirtyDerivSol`, `existsUnique_isVecDirtyDerivSol`, `vecDdErrorState`,
  `vecDirtyDeriv_error_bound_linear`, `tendsto_dirtyDeriv_asymptotic_bound_zero`,
  `iteratedDeriv_polynomial_eval`, `iteratedDeriv_polynomial_eval_eq_zero`,
  `dirtyDeriv_polynomial_exp_decay`.

## Source correspondence

- `main.tex`, Section 4:
  Eq. (9) & lines 387–409 (`ddTransferOutput`,
  `ddTransferError`, `sisoTransferFun_dirtyDeriv_eq`,
  `sisoTransferFun_ddCascadeMatrix_eq`, `ddTransferError_self`,
  `ddTransferError_succ`, `IsDirtyDerivSol`, `existsUnique_isDirtyDerivSol`);
  Theorem 1 (`ddErrorState`, `ddOutputVec_dotProduct_ddErrorState`,
  `hasDerivAt_ddErrorState`, `dirtyDeriv_error_bound_linear`,
  `dirtyDeriv_error_bound`, `dirtyDeriv_limsup_le`,
  `not_exists_tendsto_dirtyDeriv_sin`); Remarks 3–5 (`VecDirtyDerivState`,
  `vecDirtyDerivStateToLp`, `vecDdEstimate`, `IsVecDirtyDerivSol`,
  `existsUnique_isVecDirtyDerivSol`, `vecDdErrorState`,
  `vecDirtyDeriv_error_bound_linear`, `tendsto_dirtyDeriv_asymptotic_bound_zero`,
  `iteratedDeriv_polynomial_eval`, `iteratedDeriv_polynomial_eval_eq_zero`,
  `dirtyDeriv_polynomial_exp_decay`).

## Formalization Notes

- Theorem 1 (line 370) writes $\lim_{t\to\infty}$ where $\limsup_{t\to\infty}$ and a global
  $L^\infty([0,\infty))$ norm are intended (`not_exists_tendsto_dirtyDeriv_sin`,
  `dirtyDeriv_limsup_le`).
- Lines 391 and 404 write $(s+\sigma^k)$ and $(s+\sigma^i)$ for $(s+\sigma)^k$ and $(s+\sigma)^i$.
- Theorem 1 uses $\beta_{i,\sigma} = C_\sigma(i)(\|x_e(0)\| + 1) > 0$
  (`dirtyDeriv_error_bound`), while `dirtyDeriv_error_bound_linear` gives the linear form.
- Remark 3 uses `(iteratedDeriv r.1 w t) ℓ`, avoiding `deriv` defaults at $t=0$.
-/

@[expose] public section

open Filter MeasureTheory PaperLib Polynomial Set
open scoped Matrix Topology

namespace Papers.arxiv_2403_19088

/-! ### 1. State Space, Recursive Filter ODE, and Well-Posedness -/

section FilterStateSpace

/-- State vector space for the $k$-th order recursive dirty-derivative estimator. -/
abbrev DirtyDerivState (k : ℕ) : Type := (i : Fin k) → Fin (i.1 + 1) → ℝ

/-- Embed `DirtyDerivState k` into `PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℝ (Fin (i.1 + 1)))`.
-/
def dirtyDerivStateToLp (k : ℕ) (x : DirtyDerivState k) :
    PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℝ (Fin (i.1 + 1))) :=
  WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (x i))

/-- Definitional unfolding of `dirtyDerivStateToLp`. -/
theorem dirtyDerivStateToLp_def (k : ℕ) (x : DirtyDerivState k) : dirtyDerivStateToLp k x =
    WithLp.toLp 2 (fun i ↦ WithLp.toLp 2 (x i)) := rfl

/-- Coordinate evaluation of `dirtyDerivStateToLp`. -/
@[simp, grind =] lemma dirtyDerivStateToLp_apply (k : ℕ) (x : DirtyDerivState k) (i : Fin k) :
    dirtyDerivStateToLp k x i = WithLp.toLp 2 (x i) := rfl

/-- `dirtyDerivStateToLp` maps `0` to `0`. -/
@[simp] lemma dirtyDerivStateToLp_zero (k : ℕ) : dirtyDerivStateToLp k 0 = 0 := rfl

/-- Squared `L²` norm of `dirtyDerivStateToLp k x`. -/
theorem norm_dirtyDerivStateToLp_sq (k : ℕ) (x : DirtyDerivState k) :
    ‖dirtyDerivStateToLp k x‖ ^ 2 = ∑ i : Fin k, ‖WithLp.toLp 2 (x i)‖ ^ 2 := by
  simpa only [dirtyDerivStateToLp_apply] using PiLp.norm_sq_eq_of_L2
    (fun i : Fin k ↦ EuclideanSpace ℝ (Fin (i.1 + 1))) (dirtyDerivStateToLp k x)

/-- Stage Euclidean norm bound by `‖dirtyDerivStateToLp k x‖`. -/
theorem norm_toLp_le_norm_dirtyDerivStateToLp (k : ℕ) (x : DirtyDerivState k) (i : Fin k) :
    ‖WithLp.toLp 2 (x i)‖ ≤ ‖dirtyDerivStateToLp k x‖ :=
  PiLp.norm_apply_le (dirtyDerivStateToLp k x) i

/-- The $(i + 1)$-th derivative estimate $\widehat w_{i+1} = (\zeta_i)_0 + \sigma^{i+1} w$. -/
def ddEstimate (k : ℕ) (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ) (i : Fin k) : ℝ :=
  ζ i ⟨0, Nat.succ_pos i.1⟩ + σ ^ (i.1 + 1) * w

/-- Definitional unfolding of `ddEstimate`. -/
theorem ddEstimate_def (k : ℕ) (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ) : ddEstimate k σ ζ w =
    fun i : Fin k ↦ ζ i ⟨0, Nat.succ_pos i.1⟩ + σ ^ (i.1 + 1) * w := rfl

/-- Pointwise evaluation of `ddEstimate`. -/
@[simp, grind =] lemma ddEstimate_apply (k : ℕ) (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ)
    (i : Fin k) : ddEstimate k σ ζ w i = ζ i ⟨0, Nat.succ_pos i.1⟩ + σ ^ (i.1 + 1) * w := rfl

/-- Cascade input $\widehat w_{i+2}$ fed from stage `i + 1` into stage `i` (`0` at top stage). -/
def ddNextEstimate (k : ℕ) (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ) (i : Fin k) : ℝ :=
  if h : i.1 + 1 < k then ddEstimate k σ ζ w ⟨i.1 + 1, h⟩ else 0

/-- Definitional unfolding of `ddNextEstimate`. -/
theorem ddNextEstimate_def (k : ℕ) (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ) :
    ddNextEstimate k σ ζ w =
      fun i : Fin k ↦ if h : i.1 + 1 < k then ddEstimate k σ ζ w ⟨i.1 + 1, h⟩ else 0 := rfl

/-- Pointwise evaluation of `ddNextEstimate`. -/
@[simp, grind =] lemma ddNextEstimate_apply (k : ℕ) (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ)
    (i : Fin k) : ddNextEstimate k σ ζ w i =
      if h : i.1 + 1 < k then ddEstimate k σ ζ w ⟨i.1 + 1, h⟩ else 0 := rfl

/-- Evaluation of `ddNextEstimate` when `i.1 + 1 < k`. -/
theorem ddNextEstimate_of_lt {k : ℕ} (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ) {i : Fin k}
    (h : i.1 + 1 < k) : ddNextEstimate k σ ζ w i = ddEstimate k σ ζ w ⟨i.1 + 1, h⟩ :=
  dite_eq_left h

/-- At the top stage (`¬ i.1 + 1 < k`), `ddNextEstimate` vanishes. -/
theorem ddNextEstimate_of_not_lt {k : ℕ} (σ : ℝ) (ζ : DirtyDerivState k) (w : ℝ) {i : Fin k}
    (h : ¬ i.1 + 1 < k) : ddNextEstimate k σ ζ w i = 0 := dite_eq_right h

/-- Forward solution predicate for the $k$-th order recursive dirty-derivative filter ODE on
`t ≥ 0`. -/
def IsDirtyDerivSol (k : ℕ) (σ : ℝ) (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k) : Prop :=
  ∀ t ≥ 0, ∀ (i : Fin k) (j : Fin (i.1 + 1)), HasDerivAt (fun s ↦ ζ s i j)
    ((ddCompanionMatrix (i.1 + 1) σ *ᵥ ζ t i + w t • ddFilterInputVec (i.1 + 1) σ +
      ddNextEstimate k σ (ζ t) (w t) i • ddInputVec (i.1 + 1)) j) t

/-- Definitional unfolding of `IsDirtyDerivSol`. -/
theorem isDirtyDerivSol_def (k : ℕ) (σ : ℝ) (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k) :
    IsDirtyDerivSol k σ w ζ = (∀ t ≥ 0, ∀ (i : Fin k) (j : Fin (i.1 + 1)),
      HasDerivAt (fun s ↦ ζ s i j) ((ddCompanionMatrix (i.1 + 1) σ *ᵥ ζ t i +
        w t • ddFilterInputVec (i.1 + 1) σ +
        ddNextEstimate k σ (ζ t) (w t) i • ddInputVec (i.1 + 1)) j) t) := rfl

/-- Characterization of `IsDirtyDerivSol`. -/
@[simp, grind =] lemma isDirtyDerivSol_iff {k : ℕ} {σ : ℝ} {w : ℝ → ℝ}
    {ζ : ℝ → DirtyDerivState k} : IsDirtyDerivSol k σ w ζ ↔
      ∀ t ≥ 0, ∀ (i : Fin k) (j : Fin (i.1 + 1)), HasDerivAt (fun s ↦ ζ s i j)
        ((ddCompanionMatrix (i.1 + 1) σ *ᵥ ζ t i +
          w t • ddFilterInputVec (i.1 + 1) σ +
          ddNextEstimate k σ (ζ t) (w t) i • ddInputVec (i.1 + 1)) j) t := Iff.rfl

private noncomputable def ddStateLin (k : ℕ) (σ : ℝ) :
    DirtyDerivState k →L[ℝ] DirtyDerivState k :=
  ({ toFun := fun x i ↦
      ddCompanionMatrix (i.1 + 1) σ *ᵥ x i +
        (if h : i.1 + 1 < k then x ⟨i.1 + 1, h⟩ ⟨0, Nat.succ_pos _⟩ else 0) •
          ddInputVec (i.1 + 1)
     map_add' := fun x y ↦ by
      ext i j; simp only [Pi.add_apply, Matrix.mulVec_add, Pi.smul_apply, smul_eq_mul]
      split_ifs <;> ring
     map_smul' := fun c x ↦ by
      ext i j
      simp only [Pi.add_apply, Pi.smul_apply, Matrix.mulVec_smul, smul_eq_mul, RingHom.id_apply]
      split_ifs <;> ring } : DirtyDerivState k →ₗ[ℝ] DirtyDerivState k).toContinuousLinearMap

private noncomputable def ddForcingVec (k : ℕ) (σ : ℝ) : DirtyDerivState k :=
  fun i ↦
    ddFilterInputVec (i.1 + 1) σ +
      (if _ : i.1 + 1 < k then σ ^ (i.1 + 2) else 0) • ddInputVec (i.1 + 1)

private lemma ddStateLin_add_forcing_eq (k : ℕ) (σ : ℝ) (x : DirtyDerivState k) (w : ℝ)
    (i : Fin k) :
    (ddStateLin k σ x + w • ddForcingVec k σ) i =
      ddCompanionMatrix (i.1 + 1) σ *ᵥ x i +
        w • ddFilterInputVec (i.1 + 1) σ +
        ddNextEstimate k σ x w i • ddInputVec (i.1 + 1) := by
  ext j; change ddStateLin k σ x i j + w * ddForcingVec k σ i j = _
  dsimp only [ddStateLin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ddForcingVec]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ddNextEstimate_apply]
  by_cases h : i.1 + 1 < k
  · simp only [dite_eq_left h, ddEstimate_apply]; ring
  · simp only [dite_eq_right h, zero_mul, add_zero]

/-- Every solution of `IsDirtyDerivSol k σ w ζ` is continuous on `[0, ∞)`. -/
theorem IsDirtyDerivSol.continuousOn {k : ℕ} {σ : ℝ} {w : ℝ → ℝ} {ζ : ℝ → DirtyDerivState k}
    (hζ : IsDirtyDerivSol k σ w ζ) : ContinuousOn ζ (Ici 0) :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j t ht ↦
    (hζ t ht i j).continuousAt.continuousWithinAt

private lemma hasDerivAt_of_isDirtyDerivSol {k : ℕ} {σ : ℝ} {w : ℝ → ℝ}
    {ζ : ℝ → DirtyDerivState k} (hζ : IsDirtyDerivSol k σ w ζ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt ζ (ddStateLin k σ (ζ t) + w t • ddForcingVec k σ) t := by
  refine hasDerivAt_pi.mpr fun i ↦ ?_
  rw [ddStateLin_add_forcing_eq]; exact hasDerivAt_pi.mpr fun j ↦ hζ t ht i j

/-- **Global existence and forward uniqueness** for the recursive dirty-derivative filter on
`[0, ∞)` for any continuous input `w : ℝ → ℝ` and initial state `ζ₀ : DirtyDerivState k`. -/
theorem existsUnique_isDirtyDerivSol (k : ℕ) (σ : ℝ) {w : ℝ → ℝ} (hw : Continuous w)
    (ζ₀ : DirtyDerivState k) :
    ∃ ζ : ℝ → DirtyDerivState k, ζ 0 = ζ₀ ∧ IsDirtyDerivSol k σ w ζ ∧
      ∀ ζ' : ℝ → DirtyDerivState k, ζ' 0 = ζ₀ → IsDirtyDerivSol k σ w ζ' →
        EqOn ζ' ζ (Ici 0) := by
  let f : ℝ → DirtyDerivState k := fun t ↦ w t • ddForcingVec k σ
  obtain ⟨ζ, ⟨hζ₀, hζ⟩, -⟩ :=
    (ddStateLin k σ).existsUnique_hasDerivAt_add (hw.smul continuous_const : Continuous f) ζ₀ 0
  have hζ_sol : IsDirtyDerivSol k σ w ζ := fun t _ i j ↦ by
    have hi := hasDerivAt_pi.mp (hζ t) i
    change HasDerivAt (fun x ↦ ζ x i) ((ddStateLin k σ (ζ t) + w t • ddForcingVec k σ) i) t at hi
    rw [ddStateLin_add_forcing_eq] at hi; exact hasDerivAt_pi.mp hi j
  refine ⟨ζ, hζ₀, hζ_sol, fun ζ' hζ'₀ hζ'_sol t ht ↦ ?_⟩
  let v : ℝ → DirtyDerivState k → DirtyDerivState k :=
    fun s x ↦ ddStateLin k σ x + w s • ddForcingVec k σ
  have hv_lip : ∀ s : ℝ, LipschitzWith ‖ddStateLin k σ‖₊ (v s) := fun s ↦
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      dsimp only [v]; rw [dist_add_right, dist_eq_norm, dist_eq_norm, ← map_sub]
      exact (ddStateLin k σ).le_opNorm (x - y)
  have hdist := dist_le_of_trajectories_ODE hv_lip (hζ'_sol.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivAt_of_isDirtyDerivSol hζ'_sol hs.1).hasDerivWithinAt)
    (hζ_sol.continuousOn.mono Icc_subset_Ici_self)
    (fun s hs ↦ (hasDerivAt_of_isDirtyDerivSol hζ_sol hs.1).hasDerivWithinAt)
    (by rw [hζ'₀, hζ₀, dist_self]) t ⟨ht, le_rfl⟩
  rw [zero_mul] at hdist; exact dist_le_zero.mp hdist

end FilterStateSpace

/-! ### 2. Frequency-Domain Transfer Functions for Eq. (9) -/

section FrequencyDomain

/-- Recursive frequency-domain output $\widehat W_i(s)$ of the $k$-th order dirty-derivative
estimator driven by $W(s)$ (Eq. (9)). -/
noncomputable def ddTransferOutput (k : ℕ) (σ : ℝ) (W : ℂ → ℂ) (i : ℕ) (s : ℂ) : ℂ :=
  if i < k then
    ((σ : ℂ) ^ i * s ^ i / (s + σ) ^ i) * W s +
      ddTransferFun σ i s * ddTransferOutput k σ W (i + 1) s
  else if i = k then ((σ : ℂ) ^ k * s ^ k / (s + σ) ^ k) * W s else 0
termination_by k - i

/-- Definitional unfolding of `ddTransferOutput`. -/
theorem ddTransferOutput_def (k : ℕ) (σ : ℝ) (W : ℂ → ℂ) (i : ℕ) (s : ℂ) :
    ddTransferOutput k σ W i s = if i < k then ((σ : ℂ) ^ i * s ^ i / (s + σ) ^ i) * W s +
      ddTransferFun σ i s * ddTransferOutput k σ W (i + 1) s
      else if i = k then ((σ : ℂ) ^ k * s ^ k / (s + σ) ^ k) * W s else 0 := by
  rw [ddTransferOutput]

/-- Evaluation of `ddTransferOutput` at the top stage `i = k`. -/
@[simp, grind =] theorem ddTransferOutput_self (k : ℕ) (σ : ℝ) (W : ℂ → ℂ) (s : ℂ) :
    ddTransferOutput k σ W k s = ((σ : ℂ) ^ k * s ^ k / (s + σ) ^ k) * W s := by
  rw [ddTransferOutput_def, ite_eq_right (lt_irrefl k), ite_eq_left rfl]

/-- Evaluation of `ddTransferOutput` for stages `i < k`. -/
theorem ddTransferOutput_of_lt {k i : ℕ} (σ : ℝ) (W : ℂ → ℂ) (s : ℂ) (hi : i < k) :
    ddTransferOutput k σ W i s = ((σ : ℂ) ^ i * s ^ i / (s + σ) ^ i) * W s +
      ddTransferFun σ i s * ddTransferOutput k σ W (i + 1) s := by
  rw [ddTransferOutput_def, ite_eq_left hi]

/-- Evaluation of `ddTransferOutput` above `k` (`k < i`), where it vanishes. -/
theorem ddTransferOutput_of_gt {k i : ℕ} (σ : ℝ) (W : ℂ → ℂ) (s : ℂ) (hi : k < i) :
    ddTransferOutput k σ W i s = 0 := by
  rw [ddTransferOutput_def, ite_eq_right (not_lt.mpr hi.le), ite_eq_right hi.ne']

/-- Frequency-domain estimation error $E_i(s) = \widehat W_i(s) - s^i W(s)$. -/
noncomputable def ddTransferError (k : ℕ) (σ : ℝ) (W : ℂ → ℂ) (i : ℕ) (s : ℂ) : ℂ :=
  ddTransferOutput k σ W i s - s ^ i * W s

/-- Definitional unfolding of `ddTransferError`. -/
theorem ddTransferError_def (k : ℕ) (σ : ℝ) (W : ℂ → ℂ) (i : ℕ) (s : ℂ) :
    ddTransferError k σ W i s = ddTransferOutput k σ W i s - s ^ i * W s := rfl

/-- Pointwise evaluation of `ddTransferError`. -/
@[simp, grind =] lemma ddTransferError_apply (k : ℕ) (σ : ℝ) (W : ℂ → ℂ) (i : ℕ) (s : ℂ) :
    ddTransferError k σ W i s = ddTransferOutput k σ W i s - s ^ i * W s := rfl

/-- **Stage transfer-function realization of Eq. (9)**: for `1 ≤ i ≤ k`, `s ≠ 0`, and
`s + σ ≠ 0`, the stage `i` companion filter transfer functions from `W` and stage `i + 1` combine
to `ddTransferOutput k σ W i s`. -/
theorem sisoTransferFun_dirtyDeriv_eq {k i : ℕ} {σ : ℝ} (W : ℂ → ℂ) {s : ℂ}
    (hi₁ : 1 ≤ i) (hik : i ≤ k) (hs : s ≠ 0) (hsσ : s + σ ≠ 0) :
    (Matrix.sisoTransferFun ((ddCompanionMatrix i σ).map Complex.ofReal)
        (Complex.ofReal ∘ ddFilterInputVec i σ)
        (Complex.ofReal ∘ ddOutputVec i) s + (σ : ℂ) ^ i) * W s +
      Matrix.sisoTransferFun ((ddCompanionMatrix i σ).map Complex.ofReal)
        (Complex.ofReal ∘ ddInputVec i)
        (Complex.ofReal ∘ ddOutputVec i) s *
        (if i < k then ddTransferOutput k σ W (i + 1) s else 0) =
      ddTransferOutput k σ W i s := by
  rw [sisoTransferFun_ddCompanionMatrix_filter hi₁ hs hsσ,
    sisoTransferFun_ddCompanionMatrix hi₁ hs hsσ]
  rcases hik.eq_or_lt with rfl | hilt
  · simp only [lt_irrefl, ↓reduceIte, mul_zero, add_zero, ddTransferOutput_self]
  · simp only [hilt, ↓reduceIte, ddTransferOutput_of_lt σ W s hilt]

/-- Coupled global state matrix of the `IsDirtyDerivSol` cascade on `(i : Fin k) × Fin (i.1 + 1)`.
-/
noncomputable def ddCascadeMatrix (k : ℕ) (σ : ℝ) :
    Matrix (Σ i : Fin k, Fin (i.1 + 1)) (Σ i : Fin k, Fin (i.1 + 1)) ℝ :=
  Matrix.of fun p q ↦
    if h : q.1 = p.1 then ddCompanionMatrix (p.1.1 + 1) σ p.2 (h ▸ q.2)
    else if q.1.1 = p.1.1 + 1 ∧ q.2.1 = 0 then ddInputVec (p.1.1 + 1) p.2 else 0

/-- Definitional unfolding of `ddCascadeMatrix`. -/
theorem ddCascadeMatrix_def (k : ℕ) (σ : ℝ) : ddCascadeMatrix k σ =
    Matrix.of fun p q : (Σ i : Fin k, Fin (i.1 + 1)) ↦
      if h : q.1 = p.1 then ddCompanionMatrix (p.1.1 + 1) σ p.2 (h ▸ q.2)
      else if q.1.1 = p.1.1 + 1 ∧ q.2.1 = 0 then ddInputVec (p.1.1 + 1) p.2 else 0 := rfl

/-- Entrywise evaluation of `ddCascadeMatrix`. -/
@[simp, grind =] lemma ddCascadeMatrix_apply (k : ℕ) (σ : ℝ)
    (p q : Σ i : Fin k, Fin (i.1 + 1)) : ddCascadeMatrix k σ p q =
      if h : q.1 = p.1 then ddCompanionMatrix (p.1.1 + 1) σ p.2 (h ▸ q.2)
      else if q.1.1 = p.1.1 + 1 ∧ q.2.1 = 0 then ddInputVec (p.1.1 + 1) p.2 else 0 := rfl

/-- Coupled global input vector of the `IsDirtyDerivSol` cascade. -/
noncomputable def ddCascadeInputVec (k : ℕ) (σ : ℝ) : (Σ i : Fin k, Fin (i.1 + 1)) → ℝ :=
  fun p ↦ (ddFilterInputVec (p.1.1 + 1) σ +
    (if _ : p.1.1 + 1 < k then σ ^ (p.1.1 + 2) else 0) •
      ddInputVec (p.1.1 + 1)) p.2

/-- Definitional unfolding of `ddCascadeInputVec`. -/
theorem ddCascadeInputVec_def (k : ℕ) (σ : ℝ) : ddCascadeInputVec k σ =
    fun p : (Σ i : Fin k, Fin (i.1 + 1)) ↦ (ddFilterInputVec (p.1.1 + 1) σ +
      (if _ : p.1.1 + 1 < k then σ ^ (p.1.1 + 2) else 0) •
        ddInputVec (p.1.1 + 1)) p.2 := rfl

/-- Entrywise evaluation of `ddCascadeInputVec`. -/
@[simp, grind =] lemma ddCascadeInputVec_apply (k : ℕ) (σ : ℝ)
    (p : Σ i : Fin k, Fin (i.1 + 1)) : ddCascadeInputVec k σ p =
      (ddFilterInputVec (p.1.1 + 1) σ +
        (if _ : p.1.1 + 1 < k then σ ^ (p.1.1 + 2) else 0) •
          ddInputVec (p.1.1 + 1)) p.2 := rfl

/-- Coupled global output vector extracting stage `i : Fin k`. -/
def ddCascadeOutputVec (k : ℕ) (i : Fin k) : (Σ j : Fin k, Fin (j.1 + 1)) → ℝ :=
  fun p ↦ if h : p.1 = i then ddOutputVec (i.1 + 1) (h ▸ p.2) else 0

/-- Definitional unfolding of `ddCascadeOutputVec`. -/
theorem ddCascadeOutputVec_def (k : ℕ) (i : Fin k) : ddCascadeOutputVec k i =
    fun p : (Σ j : Fin k, Fin (j.1 + 1)) ↦
      if h : p.1 = i then ddOutputVec (i.1 + 1) (h ▸ p.2) else 0 := rfl

/-- Entrywise evaluation of `ddCascadeOutputVec`. -/
@[simp, grind =] lemma ddCascadeOutputVec_apply (k : ℕ) (i : Fin k)
    (p : Σ j : Fin k, Fin (j.1 + 1)) : ddCascadeOutputVec k i p =
      if h : p.1 = i then ddOutputVec (i.1 + 1) (h ▸ p.2) else 0 := rfl

private lemma det_sub_ddCompanionMatrix_complex_ne_zero (n : ℕ) (σ : ℝ) {s : ℂ}
    (hsσ : s + σ ≠ 0) : IsUnit (s • (1 : Matrix (Fin n) (Fin n) ℂ) -
      (ddCompanionMatrix n σ).map Complex.ofReal).det := by
  let A : Matrix (Fin n) (Fin n) ℂ := (ddCompanionMatrix n σ).map Complex.ofReal
  have hchar : A.charpoly = (Polynomial.X + Polynomial.C (σ : ℂ)) ^ n := by
    have hmap : A = (ddCompanionMatrix n σ).map Complex.ofRealHom := rfl
    rw [hmap, Matrix.charpoly_map, charpoly_ddCompanionMatrix, Polynomial.map_pow,
      Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; rfl
  rw [← Matrix.sisoDenomPoly_eval A s, Matrix.sisoDenomPoly_def, hchar, Polynomial.eval_pow,
    Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact isUnit_iff_ne_zero.mpr (pow_ne_zero n hsσ)

private lemma ddCascadeMatrix_mulVec_stage {k : ℕ} {σ : ℝ} {s : ℂ}
    (v : (Σ i : Fin k, Fin (i.1 + 1)) → ℂ) (i : Fin k) (j : Fin (i.1 + 1)) :
    ((s • (1 : Matrix (Σ l : Fin k, Fin (l.1 + 1)) (Σ l : Fin k, Fin (l.1 + 1)) ℂ) -
        (ddCascadeMatrix k σ).map Complex.ofReal) *ᵥ v) ⟨i, j⟩ =
      ((s • (1 : Matrix (Fin (i.1 + 1)) (Fin (i.1 + 1)) ℂ) -
          (ddCompanionMatrix (i.1 + 1) σ).map Complex.ofReal) *ᵥ
            (fun m ↦ v ⟨i, m⟩)) j -
        (if h : i.1 + 1 < k then v ⟨⟨i.1 + 1, h⟩, ⟨0, Nat.succ_pos _⟩⟩ else 0) *
          Complex.ofReal (ddInputVec (i.1 + 1) j) := by
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct,
    Fintype.sum_sigma]
  have hdiag : (∑ j' : Fin (i.1 + 1),
      ((ddCascadeMatrix k σ).map Complex.ofReal) ⟨i, j⟩ ⟨i, j'⟩ * v ⟨i, j'⟩) =
      ∑ j' : Fin (i.1 + 1),
        ((ddCompanionMatrix (i.1 + 1) σ).map Complex.ofReal) j j' * v ⟨i, j'⟩ :=
    Finset.sum_congr rfl fun j' _ ↦ by simp [Matrix.map_apply, ddCascadeMatrix_apply]
  have hoff : (∑ x : Fin k, ∑ j' : Fin (x.1 + 1),
        ((ddCascadeMatrix k σ).map Complex.ofReal) ⟨i, j⟩ ⟨x, j'⟩ * v ⟨x, j'⟩) =
      (∑ j' : Fin (i.1 + 1),
          ((ddCompanionMatrix (i.1 + 1) σ).map Complex.ofReal) j j' * v ⟨i, j'⟩) +
        (if h : i.1 + 1 < k then v ⟨⟨i.1 + 1, h⟩, ⟨0, Nat.succ_pos _⟩⟩ else 0) *
          Complex.ofReal (ddInputVec (i.1 + 1) j) := by
    by_cases h : i.1 + 1 < k
    · rw [dite_eq_left h]
      let i1 : Fin k := ⟨i.1 + 1, h⟩
      have hne : i ≠ i1 := fun heq ↦ by have := congrArg Fin.val heq; simp only [i1] at this; omega
      have hrest : ∀ x ∈ Finset.univ, x ≠ i ∧ x ≠ i1 → ∑ j' : Fin (x.1 + 1),
          ((ddCascadeMatrix k σ).map Complex.ofReal) ⟨i, j⟩ ⟨x, j'⟩ * v ⟨x, j'⟩ = 0 :=
        fun x _ ⟨hx1, hx2⟩ ↦ Finset.sum_eq_zero fun j' _ ↦ by
          have hnot1 : ¬ (x.1 = i.1 + 1 ∧ j'.1 = 0) := fun hc ↦ hx2 (Fin.ext hc.1)
          rw [Matrix.map_apply, ddCascadeMatrix_apply, dite_eq_right hx1, ite_eq_right hnot1]; simp
      rw [Finset.sum_eq_add i i1 hne hrest (fun hm ↦ absurd (Finset.mem_univ _) hm)
        (fun hm ↦ absurd (Finset.mem_univ _) hm), hdiag]; congr 1
      rw [Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
      · simp [Matrix.map_apply, ddCascadeMatrix_apply, i1, hne.symm, mul_comm]
      · intro j' _ hj'
        have hnot2 : ¬ (i1.1 = i.1 + 1 ∧ j'.1 = 0) := fun hc ↦ hj' (Fin.ext hc.2)
        rw [Matrix.map_apply, ddCascadeMatrix_apply, dite_eq_right hne.symm, ite_eq_right hnot2]
        simp
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rw [dite_eq_right h, zero_mul, add_zero, ← hdiag]
      refine Finset.sum_eq_single i (fun x _ hxi ↦ Finset.sum_eq_zero fun j' _ ↦ ?_)
        (fun hm ↦ absurd (Finset.mem_univ _) hm)
      have hnot : ¬ (x.1 = i.1 + 1 ∧ j'.1 = 0) := fun hc ↦ h (hc.1 ▸ x.2)
      rw [Matrix.map_apply, ddCascadeMatrix_apply, dite_eq_right hxi, ite_eq_right hnot]; simp
  rw [hoff]; ring

private lemma ddCascadeMatrix_stage_solve {k : ℕ} {σ : ℝ} {s : ℂ} (hsσ : s + σ ≠ 0)
    {v rhs : (Σ l : Fin k, Fin (l.1 + 1)) → ℂ}
    (hMv : (s • (1 : Matrix (Σ l : Fin k, Fin (l.1 + 1)) (Σ l : Fin k, Fin (l.1 + 1)) ℂ) -
        (ddCascadeMatrix k σ).map Complex.ofReal) *ᵥ v = rhs) (l : Fin k) :
    (fun j ↦ v ⟨l, j⟩) =
      (s • 1 - (ddCompanionMatrix (l.1 + 1) σ).map Complex.ofReal)⁻¹ *ᵥ
        (fun j ↦ rhs ⟨l, j⟩ +
          (if h : l.1 + 1 < k then v ⟨⟨l.1 + 1, h⟩, ⟨0, Nat.succ_pos _⟩⟩ else 0) *
            Complex.ofReal (ddInputVec (l.1 + 1) j)) := by
  let Ml : Matrix (Fin (l.1 + 1)) (Fin (l.1 + 1)) ℂ :=
    s • 1 - (ddCompanionMatrix (l.1 + 1) σ).map Complex.ofReal
  have hMvl : Ml *ᵥ (fun j ↦ v ⟨l, j⟩) = fun j ↦ rhs ⟨l, j⟩ +
      (if h : l.1 + 1 < k then v ⟨⟨l.1 + 1, h⟩, ⟨0, Nat.succ_pos _⟩⟩ else 0) *
        Complex.ofReal (ddInputVec (l.1 + 1) j) := by
    ext j; have hvj := congrFun hMv ⟨l, j⟩; rw [ddCascadeMatrix_mulVec_stage] at hvj
    exact sub_eq_iff_eq_add.mp hvj
  rw [← hMvl, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul Ml (det_sub_ddCompanionMatrix_complex_ne_zero (l.1 + 1) σ hsσ),
    Matrix.one_mulVec]

private lemma ddTransferOutput_mul_const {k : ℕ} (σ : ℝ) (W : ℂ → ℂ) (s : ℂ) (m j : ℕ)
    (hm : k - j ≤ m) : ddTransferOutput k σ (fun _ ↦ 1) j s * W s = ddTransferOutput k σ W j s := by
  induction m generalizing j with
  | zero =>
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · omega
    · simp
    · simp [ddTransferOutput_of_gt σ _ s hgt]
  | succ m ih =>
    rcases lt_trichotomy j k with hlt | rfl | hgt
    · rw [ddTransferOutput_of_lt σ _ s hlt, ddTransferOutput_of_lt σ _ s hlt, add_mul, mul_one,
        mul_assoc, ih (j + 1) (by omega)]
    · simp
    · simp [ddTransferOutput_of_gt σ _ s hgt]

/-- **Global state-space transfer-function realization**: for `k : ℕ`, `i : Fin k`, `s ≠ 0`, and
`s + σ ≠ 0`, the SISO transfer function of `(ddCascadeMatrix k σ, ddCascadeInputVec k σ,
ddCascadeOutputVec k i)` plus feedthrough `σ ^ (i.1 + 1)` multiplied by `W s` equals
`ddTransferOutput k σ W (i.1 + 1) s`. -/
theorem sisoTransferFun_ddCascadeMatrix_eq {k : ℕ} {σ : ℝ} (W : ℂ → ℂ) (i : Fin k) {s : ℂ}
    (hs : s ≠ 0) (hsσ : s + σ ≠ 0) :
    (Matrix.sisoTransferFun ((ddCascadeMatrix k σ).map Complex.ofReal)
        (Complex.ofReal ∘ ddCascadeInputVec k σ)
        (Complex.ofReal ∘ ddCascadeOutputVec k i) s + (σ : ℂ) ^ (i.1 + 1)) * W s =
      ddTransferOutput k σ W (i.1 + 1) s := by
  let M : Matrix (Σ l : Fin k, Fin (l.1 + 1)) (Σ l : Fin k, Fin (l.1 + 1)) ℂ :=
    s • (1 : Matrix (Σ l : Fin k, Fin (l.1 + 1)) (Σ l : Fin k, Fin (l.1 + 1)) ℂ) -
      (ddCascadeMatrix k σ).map Complex.ofReal
  let b : (Σ l : Fin k, Fin (l.1 + 1)) → ℂ := Complex.ofReal ∘ ddCascadeInputVec k σ
  have hM_inj : Function.Injective M.mulVec := by
    intro x y hxy; let d := x - y
    have hd : M *ᵥ d = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    have hzero : ∀ m : ℕ, ∀ l : Fin k, k - 1 - l.1 ≤ m → ∀ j, d ⟨l, j⟩ = 0 := by
      intro m; induction m with
      | zero =>
        intro l hl j; have hsol := ddCascadeMatrix_stage_solve hsσ hd l
        simp only [Pi.zero_apply, dite_eq_right (by omega : ¬ l.1 + 1 < k), zero_mul, add_zero]
          at hsol
        rw [show (fun _ : Fin (l.1 + 1) ↦ (0 : ℂ)) = 0 from rfl, Matrix.mulVec_zero] at hsol
        exact congrFun hsol j
      | succ m ih =>
        intro l hl j; by_cases hlt : l.1 + 1 < k
        · let l1 : Fin k := ⟨l.1 + 1, hlt⟩
          have hl1 := ih l1 (by dsimp [l1]; omega) ⟨0, Nat.succ_pos _⟩
          have hsol := ddCascadeMatrix_stage_solve hsσ hd l
          simp only [Pi.zero_apply, dite_eq_left hlt, zero_add] at hsol
          have h0 : (fun j' ↦ d ⟨⟨l.1 + 1, hlt⟩, ⟨0, Nat.succ_pos _⟩⟩ *
              Complex.ofReal (ddInputVec (l.1 + 1) j')) = 0 := by
            ext j'; change d ⟨l1, ⟨0, Nat.succ_pos _⟩⟩ * _ = 0; rw [hl1, zero_mul]
          change (fun j' ↦ d ⟨l, j'⟩) = _ *ᵥ (fun j' ↦ d ⟨⟨l.1 + 1, hlt⟩, ⟨0, Nat.succ_pos _⟩⟩ *
            Complex.ofReal (ddInputVec (l.1 + 1) j')) at hsol
          rw [h0, Matrix.mulVec_zero] at hsol; exact congrFun hsol j
        · exact ih l (by omega) j
    exact sub_eq_zero.mp (funext fun ⟨l, j⟩ ↦ hzero (k - 1 - l.1) l le_rfl j)
  let v : (Σ l : Fin k, Fin (l.1 + 1)) → ℂ := M⁻¹ *ᵥ b
  have hMv : M *ᵥ v = b := by
    dsimp only [v]; rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M
      (M.isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp hM_inj)),
      Matrix.one_mulVec]
  have hout : ∀ m : ℕ, ∀ l : Fin k, k - 1 - l.1 ≤ m →
      (Complex.ofReal ∘ ddOutputVec (l.1 + 1)) ⬝ᵥ (fun j ↦ v ⟨l, j⟩) +
          (σ : ℂ) ^ (l.1 + 1) = ddTransferOutput k σ (fun _ ↦ 1) (l.1 + 1) s := by
    intro m; induction m with
    | zero =>
      intro l hl; have hnot : ¬ l.1 + 1 < k := by omega
      have hsol := ddCascadeMatrix_stage_solve hsσ hMv l
      rw [show (fun j ↦ b ⟨l, j⟩ + (if h : l.1 + 1 < k then
            v ⟨⟨l.1 + 1, h⟩, ⟨0, Nat.succ_pos _⟩⟩ else 0) *
              Complex.ofReal (ddInputVec (l.1 + 1) j)) =
          Complex.ofReal ∘ ddFilterInputVec (l.1 + 1) σ from by
            ext j; simp [b, ddCascadeInputVec_apply, hnot]] at hsol
      rw [hsol, ← Matrix.sisoTransferFun_def,
        sisoTransferFun_ddCompanionMatrix_filter (Nat.succ_pos l.1) hs hsσ]
      simp only [Nat.succ_eq_add_one] at *
      rw [(by omega : l.1 + 1 = k), ddTransferOutput_self, mul_one]
    | succ m ih =>
      intro l hl; by_cases hlt : l.1 + 1 < k
      · let l1 : Fin k := ⟨l.1 + 1, hlt⟩
        have hl1 := ih l1 (by dsimp [l1]; omega)
        have hdot : (Complex.ofReal ∘ ddOutputVec (l1.1 + 1)) ⬝ᵥ (fun j ↦ v ⟨l1, j⟩) =
            v ⟨l1, ⟨0, Nat.succ_pos _⟩⟩ := by
          rw [dotProduct, Finset.sum_eq_single ⟨0, Nat.succ_pos _⟩]
          · simp
          · intro j _ hj
            simp [ddOutputVec_apply, show j.1 ≠ 0 from fun hv ↦ hj (Fin.ext hv)]
          · intro hm; exact absurd (Finset.mem_univ _) hm
        rw [hdot] at hl1; have hsol := ddCascadeMatrix_stage_solve hsσ hMv l
        have hrhs : (fun j ↦ b ⟨l, j⟩ + (if h : l.1 + 1 < k then
              v ⟨⟨l.1 + 1, h⟩, ⟨0, Nat.succ_pos _⟩⟩ else 0) *
                Complex.ofReal (ddInputVec (l.1 + 1) j)) =
            (Complex.ofReal ∘ ddFilterInputVec (l.1 + 1) σ) +
              ddTransferOutput k σ (fun _ ↦ 1) (l.1 + 2) s •
                (Complex.ofReal ∘ ddInputVec (l.1 + 1)) := by
          ext j; simp only [b, ddCascadeInputVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Function.comp_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
            dite_eq_left hlt]
          have h1 : v ⟨⟨l.1 + 1, hlt⟩, ⟨0, Nat.succ_pos _⟩⟩ + (σ : ℂ) ^ (l.1 + 2) =
              ddTransferOutput k σ (fun _ ↦ 1) (l.1 + 2) s := hl1
          linear_combination Complex.ofReal (ddInputVec (l.1 + 1) j) * h1
        rw [hrhs] at hsol; rw [hsol, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add,
          dotProduct_smul, smul_eq_mul, ← Matrix.sisoTransferFun_def, ← Matrix.sisoTransferFun_def]
        have hstage := sisoTransferFun_dirtyDeriv_eq (k := k) (i := l.1 + 1) (σ := σ)
          (fun _ ↦ 1) (Nat.succ_pos l.1) hlt.le hs hsσ
        simp only [hlt, ↓reduceIte, mul_one] at hstage; linear_combination hstage
      · exact ih l (by omega)
  have hsiso : Matrix.sisoTransferFun ((ddCascadeMatrix k σ).map Complex.ofReal)
        (Complex.ofReal ∘ ddCascadeInputVec k σ) (Complex.ofReal ∘ ddCascadeOutputVec k i) s =
      (Complex.ofReal ∘ ddOutputVec (i.1 + 1)) ⬝ᵥ (fun j ↦ v ⟨i, j⟩) := by
    rw [Matrix.sisoTransferFun_def]; change (Complex.ofReal ∘ ddCascadeOutputVec k i) ⬝ᵥ v = _
    rw [dotProduct, dotProduct, Fintype.sum_sigma, Finset.sum_eq_single i]
    · exact Finset.sum_congr rfl fun j _ ↦ by simp [ddCascadeOutputVec_apply]
    · intro l _ hl; exact Finset.sum_eq_zero fun j _ ↦ by simp [ddCascadeOutputVec_apply, hl]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hsiso, hout (k - 1 - i.1) i le_rfl]
  exact ddTransferOutput_mul_const σ W s (k - (i.1 + 1)) (i.1 + 1) le_rfl

/-- **Top-stage algebraic error recurrence** (Eq. (12)):
$E_k(s) = -F_k(s) s^{k+1} W(s)$ whenever $s \neq 0$ and $s + \sigma \neq 0$. -/
theorem ddTransferError_self {k : ℕ} {σ : ℝ} (W : ℂ → ℂ) {s : ℂ} (hs : s ≠ 0)
    (hsσ : s + σ ≠ 0) :
    ddTransferError k σ W k s = -ddTransferFun σ k s * s ^ (k + 1) * W s := by
  rw [ddTransferError_apply, ddTransferOutput_self, ddTransferFun_def]
  field_simp [hs, hsσ]; ring

/-- **Recursive algebraic error propagation** (Eq. (14)):
$E_i(s) = F_i(s) E_{i+1}(s)$ for all $i < k$, whenever $s \neq 0$ and $s + \sigma \neq 0$. -/
theorem ddTransferError_succ {k i : ℕ} {σ : ℝ} (W : ℂ → ℂ) {s : ℂ} (hi : i < k)
    (hs : s ≠ 0) (hsσ : s + σ ≠ 0) : ddTransferError k σ W i s =
      ddTransferFun σ i s * ddTransferError k σ W (i + 1) s := by
  rw [ddTransferError_apply, ddTransferError_apply, ddTransferOutput_of_lt σ W s hi,
    ddTransferFun_def]
  field_simp [hs, hsσ]; ring

end FrequencyDomain

/-! ### 3. Error State Dynamics and Reduction to Companion-Form LTI Systems -/

section ErrorStateDynamics

/-- **Markov parameter identity for `ddCompanionMatrix`**: for `m ≤ d + 1`,
`C_{d+1} ⋅ (A_{d+1,σ}^m B_{d+1})` equals `1` if `m = 0`, `-σ^{d+1}` if `m = d + 1`, else `0`. -/
theorem ddOutputVec_dotProduct_ddCompanionMatrix_pow_mulVec_ddInputVec (d : ℕ) {m : ℕ}
    (hm : m ≤ d + 1) (σ : ℝ) : ddOutputVec (d + 1) ⬝ᵥ
      ((ddCompanionMatrix (d + 1) σ ^ m) *ᵥ ddInputVec (d + 1)) =
      if m = 0 then 1 else if m = d + 1 then -(σ ^ (d + 1)) else 0 := by
  let p : ℝ[X] := (Polynomial.X + Polynomial.C σ) ^ (d + 1)
  rw [← Matrix.markovParam_def, ddOutputVec_eq_ddInputVec, ddCompanionMatrix_def,
    Matrix.markovParam_transpose, Matrix.markovParam_def, ddInputVec_eq_single]
  rcases hm.eq_or_lt with rfl | hm_lt
  · rw [ite_eq_right (Nat.succ_ne_zero d), ite_eq_left rfl, pow_succ', ← Matrix.mulVec_mulVec,
      Matrix.companion_pow_mulVec_single_zero d p (Nat.lt_succ_self d),
      show (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = Fin.last d from rfl,
      Matrix.companion_mulVec_single_last, dotProduct,
      Fintype.sum_eq_single 0 fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul],
      Pi.single_eq_same, one_mul, Fin.val_zero]
    simp [Polynomial.coeff_X_add_C_pow]
  · rw [Matrix.companion_pow_mulVec_single_zero d p hm_lt]
    by_cases hm0 : m = 0
    · subst hm0; simp
    · have hne : (⟨m, hm_lt⟩ : Fin (d + 1)) ≠ 0 := fun h ↦ hm0 (congrArg Fin.val h)
      rw [ite_eq_right hm0, ite_eq_right hm_lt.ne, dotProduct,
        Fintype.sum_eq_single 0 fun j hj ↦ by rw [Pi.single_eq_of_ne hj, zero_mul],
        Pi.single_eq_same, one_mul, Pi.single_eq_of_ne hne.symm]

private noncomputable def ddErrorStateOf (k : ℕ) (σ : ℝ) (d : ℕ → ℝ → ℝ)
    (ζ : ℝ → DirtyDerivState k) (t : ℝ) : DirtyDerivState k := fun i ↦ ζ t i -
  ∑ r : Fin (i.1 + 2), d r.1 t •
    ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ ddInputVec (i.1 + 1))

private lemma ddOutputVec_dotProduct_ddErrorStateOf (k : ℕ) (σ : ℝ) (d : ℕ → ℝ → ℝ)
    (ζ : ℝ → DirtyDerivState k) (t : ℝ) (i : Fin k) :
    ddOutputVec (i.1 + 1) ⬝ᵥ ddErrorStateOf k σ d ζ t i =
      ddEstimate k σ (ζ t) (d 0 t) i - d (i.1 + 1) t := by
  dsimp only [ddErrorStateOf]
  rw [dotProduct_sub, ddOutputVec_dotProduct_of_pos (Nat.succ_pos i.1), dotProduct_sum]
  simp_rw [dotProduct_smul, smul_eq_mul,
    ddOutputVec_dotProduct_ddCompanionMatrix_pow_mulVec_ddInputVec i.1 (Nat.sub_le _ _) σ]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  have hmid : (∑ m : Fin i.1, d ((m.succ).castSucc : Fin (i.1 + 2)).1 t *
      (if i.1 + 1 - ((m.succ).castSucc : Fin (i.1 + 2)).1 = 0 then (1 : ℝ)
       else if i.1 + 1 - ((m.succ).castSucc : Fin (i.1 + 2)).1 = i.1 + 1 then -(σ ^ (i.1 + 1))
       else 0)) = 0 := Finset.sum_eq_zero fun m _ ↦ by
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), mul_zero]
  simp only [Fin.val_castSucc, Fin.val_zero, Nat.sub_zero, Fin.val_last, Nat.sub_self,
    ite_eq_right (Nat.succ_ne_zero i.1), ite_true, mul_one, ddEstimate_apply] at hmid ⊢
  rw [hmid, add_zero]; ring

private lemma hasDerivAt_ddErrorStateOf {k : ℕ} {σ : ℝ} {d : ℕ → ℝ → ℝ}
    {ζ : ℝ → DirtyDerivState k} (hζ : IsDirtyDerivSol k σ (d 0) ζ)
    (hd : ∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (d m) (d (m + 1) t) t)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin k) (j : Fin (i.1 + 1)) :
    HasDerivAt (fun s ↦ ddErrorStateOf k σ d ζ s i j)
      ((ddCompanionMatrix (i.1 + 1) σ *ᵥ ddErrorStateOf k σ d ζ t i +
        (if h : i.1 + 1 < k then
          ddEstimate k σ (ζ t) (d 0 t) ⟨i.1 + 1, h⟩ - d (i.1 + 2) t
         else -(d (k + 1) t)) • ddInputVec (i.1 + 1)) j) t := by
  let A := ddCompanionMatrix (i.1 + 1) σ; let b := ddInputVec (i.1 + 1)
  have hsum_deriv :
      HasDerivAt (fun s ↦ ∑ r : Fin (i.1 + 2), d r.1 s * (A ^ (i.1 + 1 - r.1) *ᵥ b) j)
        (∑ r : Fin (i.1 + 2), d (r.1 + 1) t * (A ^ (i.1 + 1 - r.1) *ᵥ b) j) t :=
    HasDerivAt.fun_sum fun r _ ↦ (hd r.1 (by omega) t ht).mul_const ((A ^ (i.1 + 1 - r.1) *ᵥ b) j)
  rw [show (fun s ↦ ddErrorStateOf k σ d ζ s i j) =
      fun s ↦ ζ s i j - ∑ r : Fin (i.1 + 2), d r.1 s * (A ^ (i.1 + 1 - r.1) *ᵥ b) j from by
        ext s; simp [ddErrorStateOf, Finset.sum_apply, A, b, smul_eq_mul]]
  refine ((hζ t ht i j).sub hsum_deriv).congr_deriv ?_
  have hA_sub : (A *ᵥ ddErrorStateOf k σ d ζ t i) j =
      (A *ᵥ ζ t i) j - ∑ r : Fin (i.1 + 2), d r.1 t * (A ^ (i.1 + 2 - r.1) *ᵥ b) j := by
    dsimp only [ddErrorStateOf]
    rw [Matrix.mulVec_sub, Matrix.mulVec_sum, Pi.sub_apply, Finset.sum_apply]
    exact congrArg _ (Finset.sum_congr rfl fun r _ ↦ by
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVec_mulVec, ← pow_succ',
        show i.1 + 1 - r.1 + 1 = i.1 + 2 - r.1 by omega])
  have hsum1 : ∑ r : Fin (i.1 + 2), d r.1 t * (A ^ (i.1 + 2 - r.1) *ᵥ b) j =
      d 0 t * (A ^ (i.1 + 2) *ᵥ b) j +
        ∑ m : Fin (i.1 + 1), d (m.1 + 1) t * (A ^ (i.1 + 1 - m.1) *ᵥ b) j := by
    rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
    exact congrArg _ (Finset.sum_congr rfl fun m _ ↦ by
      rw [show i.1 + 2 - (m.1 + 1) = i.1 + 1 - m.1 by omega])
  have hsum2 : ∑ r : Fin (i.1 + 2), d (r.1 + 1) t * (A ^ (i.1 + 1 - r.1) *ᵥ b) j =
      (∑ m : Fin (i.1 + 1), d (m.1 + 1) t * (A ^ (i.1 + 1 - m.1) *ᵥ b) j) +
        d (i.1 + 2) t * b j := by
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, Matrix.one_mulVec]
  have hfilt : (d 0 t • ddFilterInputVec (i.1 + 1) σ) j =
      -(d 0 t * (A ^ (i.1 + 2) *ᵥ b) j) := by
    rw [Pi.smul_apply, smul_eq_mul, ddFilterInputVec_def, Matrix.neg_mulVec, Pi.neg_apply,
      mul_neg]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change (A *ᵥ ζ t i) j + (d 0 t • ddFilterInputVec (i.1 + 1) σ) j +
      ddNextEstimate k σ (ζ t) (d 0 t) i * b j -
      ∑ r : Fin (i.1 + 2), d (r.1 + 1) t * (A ^ (i.1 + 1 - r.1) *ᵥ b) j =
    (A *ᵥ ddErrorStateOf k σ d ζ t i) j + _ * b j
  rw [hA_sub, hsum1, hsum2, hfilt]
  by_cases h : i.1 + 1 < k
  · simp only [ddNextEstimate_of_lt _ _ _ h, dite_eq_left h]; ring
  · have hik : i.1 + 2 = k + 1 := by omega
    rw [ddNextEstimate_of_not_lt _ _ _ h, dite_eq_right h, hik]; ring

/-- Companion-form estimation error state `ddErrorState k σ w ζ t` at stage `i : Fin k`. -/
noncomputable def ddErrorState (k : ℕ) (σ : ℝ) (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k)
    (t : ℝ) : DirtyDerivState k := fun i ↦ ζ t i - ∑ r : Fin (i.1 + 2),
  iteratedDeriv r.1 w t •
    ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ ddInputVec (i.1 + 1))

/-- Definitional unfolding of `ddErrorState`. -/
theorem ddErrorState_def (k : ℕ) (σ : ℝ) (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k) (t : ℝ) :
    ddErrorState k σ w ζ t = fun i ↦ ζ t i - ∑ r : Fin (i.1 + 2),
      iteratedDeriv r.1 w t • ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ
        ddInputVec (i.1 + 1)) := rfl

/-- Stagewise evaluation of `ddErrorState`. -/
@[simp, grind =] lemma ddErrorState_apply (k : ℕ) (σ : ℝ) (w : ℝ → ℝ)
    (ζ : ℝ → DirtyDerivState k) (t : ℝ) (i : Fin k) : ddErrorState k σ w ζ t i =
      ζ t i - ∑ r : Fin (i.1 + 2), iteratedDeriv r.1 w t •
        ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ
          ddInputVec (i.1 + 1)) := rfl

/-- **Output representation of the error state**: $C_{i+1} x_{e,i}(t) = \widehat w_{i+1}(t) -
w^{(i+1)}(t)$. -/
theorem ddOutputVec_dotProduct_ddErrorState (k : ℕ) (σ : ℝ) (w : ℝ → ℝ)
    (ζ : ℝ → DirtyDerivState k) (t : ℝ) (i : Fin k) :
    ddOutputVec (i.1 + 1) ⬝ᵥ ddErrorState k σ w ζ t i =
      ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t := by
  simpa only [ddErrorState_def, ddErrorStateOf, iteratedDeriv_zero] using
    ddOutputVec_dotProduct_ddErrorStateOf k σ (fun r s ↦ iteratedDeriv r w s) ζ t i

/-- Derive `HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t` from `ContDiff`. -/
theorem hasDerivAt_iteratedDeriv_of_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {w : ℝ → E} (hw : ContDiff ℝ (k + 1 : ℕ) w) :
    ∀ m ≤ k, ∀ t : ℝ, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t := by
  intro m hm t; rw [iteratedDeriv_succ]
  exact ((hw.differentiable_iteratedDeriv m (by exact_mod_cast Nat.lt_succ_of_le hm)) t).hasDerivAt

/-- Derive `HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t` from
differentiability of `iteratedDeriv m w` at `t`. -/
theorem hasDerivAt_iteratedDeriv_of_differentiableAt {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {w : ℝ → E} {m : ℕ} {t : ℝ}
    (hw : DifferentiableAt ℝ (iteratedDeriv m w) t) :
    HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t := by
  rw [iteratedDeriv_succ]; exact hw.hasDerivAt

/-- **Error-state companion ODE**: along `IsDirtyDerivSol k σ w ζ`, each `ddErrorState` stage
solves the companion LTI ODE driven by the next-stage estimation error (or `-w^{(k+1)}`). -/
theorem hasDerivAt_ddErrorState {k : ℕ} {σ : ℝ} {w : ℝ → ℝ} {ζ : ℝ → DirtyDerivState k}
    (hζ : IsDirtyDerivSol k σ w ζ)
    (hw : ∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t)
    {t : ℝ} (ht : 0 ≤ t) (i : Fin k) (j : Fin (i.1 + 1)) :
    HasDerivAt (fun s ↦ ddErrorState k σ w ζ s i j)
      ((ddCompanionMatrix (i.1 + 1) σ *ᵥ ddErrorState k σ w ζ t i +
        (if h : i.1 + 1 < k then
          ddEstimate k σ (ζ t) (w t) ⟨i.1 + 1, h⟩ - iteratedDeriv (i.1 + 2) w t
         else -(iteratedDeriv (k + 1) w t)) • ddInputVec (i.1 + 1)) j) t := by
  have hζ' : IsDirtyDerivSol k σ (fun s ↦ iteratedDeriv 0 w s) ζ := by
    simpa only [iteratedDeriv_zero] using hζ
  simpa only [ddErrorState_def, ddErrorStateOf, iteratedDeriv_zero] using
    hasDerivAt_ddErrorStateOf hζ' hw ht i j

end ErrorStateDynamics

/-! ### 4. Theorem 1 (IOS Error Bounds, Limsup Repair, and Sinusoidal Counterexample) -/

section TheoremOne

private noncomputable def ddStageRate (i : ℕ) : ℝ :=
  (abs_output_le_exp_add_integral_ddCompanion (Nat.succ_pos i)).choose
private noncomputable def ddStageConv (i : ℕ) : ℝ :=
  (abs_output_le_exp_add_integral_ddCompanion (Nat.succ_pos i)).choose_spec.choose
private noncomputable def ddStageInit (i : ℕ) {σ : ℝ} (hσ : 0 < σ) : ℝ :=
  ((abs_output_le_exp_add_integral_ddCompanion
    (Nat.succ_pos i)).choose_spec.choose_spec.2.2 hσ).choose
private noncomputable def ddTopRate (i : ℕ) : ℝ :=
  (exists_ios_bound_ddCompanion (i + 1) (Nat.succ_pos i)).choose
private noncomputable def ddTopAlpha (i : ℕ) : ℝ :=
  (exists_ios_bound_ddCompanion (i + 1) (Nat.succ_pos i)).choose_spec.choose
private noncomputable def ddTopInit (i : ℕ) {σ : ℝ} (hσ : 0 < σ) : ℝ :=
  ((exists_ios_bound_ddCompanion (i + 1) (Nat.succ_pos i)).choose_spec.choose_spec.2.2
    σ hσ).choose
private lemma ddStage_pos (i : ℕ) :
    0 < ddStageRate i ∧ 0 < ddStageConv i ∧ 0 < ddTopRate i ∧ 0 < ddTopAlpha i :=
  ⟨(abs_output_le_exp_add_integral_ddCompanion (Nat.succ_pos i)).choose_spec.choose_spec.1,
   (abs_output_le_exp_add_integral_ddCompanion
     (Nat.succ_pos i)).choose_spec.choose_spec.2.1,
   (exists_ios_bound_ddCompanion (i + 1) (Nat.succ_pos i)).choose_spec.choose_spec.1,
   (exists_ios_bound_ddCompanion (i + 1) (Nat.succ_pos i)).choose_spec.choose_spec.2.1⟩
private noncomputable def ddCascadeGamma (k i : ℕ) : ℝ :=
  if i + 1 < k then min (ddStageRate i) (ddCascadeGamma k (i + 1)) / 2 else ddTopRate i
termination_by k - 1 - i
private noncomputable def ddCascadeAlpha (k i : ℕ) : ℝ :=
  if i + 1 < k then (ddStageConv i / ddStageRate i) * ddCascadeAlpha k (i + 1) else ddTopAlpha i
termination_by k - 1 - i
private noncomputable def ddCascadeCoeff (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (i : ℕ) : ℝ :=
  if i + 1 < k then ddStageInit i hσ +
    ddStageConv i * ddCascadeCoeff k hσ (i + 1) / ((ddStageRate i - ddCascadeGamma k i) * σ)
  else ddTopInit i hσ
termination_by k - 1 - i

private lemma ddCascadeGamma_pos (k i : ℕ) : 0 < ddCascadeGamma k i := by
  rw [ddCascadeGamma]; split_ifs
  · exact div_pos (lt_min (ddStage_pos i).1 (ddCascadeGamma_pos k (i + 1))) two_pos
  · exact (ddStage_pos i).2.2.1
termination_by k - 1 - i

private lemma ddCascadeGamma_lt_stageRate {k i : ℕ} (h : i + 1 < k) :
    ddCascadeGamma k i < ddStageRate i := by
  conv_lhs => rw [ddCascadeGamma]; rw [ite_eq_left h]
  linarith [min_le_left (ddStageRate i) (ddCascadeGamma k (i + 1)), (ddStage_pos i).1]

private lemma ddCascadeGamma_le_succ {k i : ℕ} (h : i + 1 < k) :
    ddCascadeGamma k i ≤ ddCascadeGamma k (i + 1) := by
  conv_lhs => rw [ddCascadeGamma]; rw [ite_eq_left h]
  linarith [min_le_right (ddStageRate i) (ddCascadeGamma k (i + 1)), ddCascadeGamma_pos k (i + 1)]

private lemma ddCascadeAlpha_pos (k i : ℕ) : 0 < ddCascadeAlpha k i := by
  rw [ddCascadeAlpha]; split_ifs
  · exact mul_pos (div_pos (ddStage_pos i).2.1 (ddStage_pos i).1) (ddCascadeAlpha_pos k (i + 1))
  · exact (ddStage_pos i).2.2.2
termination_by k - 1 - i

private lemma ddCascadeCoeff_pos (k : ℕ) {σ : ℝ} (hσ : 0 < σ) (i : ℕ) :
    0 < ddCascadeCoeff k hσ i := by
  rw [ddCascadeCoeff]; split_ifs with h
  · exact add_pos
      ((abs_output_le_exp_add_integral_ddCompanion
        (Nat.succ_pos i)).choose_spec.choose_spec.2.2 hσ).choose_spec.1
      (div_pos (mul_pos (ddStage_pos i).2.1 (ddCascadeCoeff_pos k hσ (i + 1)))
        (mul_pos (sub_pos.mpr (ddCascadeGamma_lt_stageRate h)) hσ))
  · exact ((exists_ios_bound_ddCompanion (i + 1)
      (Nat.succ_pos i)).choose_spec.choose_spec.2.2 σ hσ).choose_spec.1
termination_by k - 1 - i

private lemma integral_exp_neg_sub_le {a s : ℝ} (ha : 0 < a) :
    ∫ r in (0 : ℝ)..s, Real.exp (-a * (s - r)) ≤ 1 / a := by
  let F : ℝ → ℝ := fun r ↦ (1 / a) * Real.exp (-a * (s - r))
  have hF_deriv : ∀ r ∈ uIcc 0 s, HasDerivAt F (Real.exp (-a * (s - r))) r := fun r _ ↦ by
    have hlin : HasDerivAt (fun x : ℝ ↦ -a * (s - x)) a r := by
      simpa using ((hasDerivAt_const r s).sub (hasDerivAt_id r)).const_mul (-a)
    refine (hlin.exp.const_mul (1 / a)).congr_deriv ?_; field_simp [ha.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv ((Real.continuous_exp.comp
    (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 s)]
  dsimp only [F]; rw [sub_self, mul_zero, Real.exp_zero, mul_one]
  linarith [show (0 : ℝ) ≤ (1 / a) * Real.exp (-a * (s - 0)) by positivity]

private lemma eLpNormEssSup_neg_Icc_le {f : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (htop : eLpNormEssSup f (volume.restrict (Icc 0 t)) ≠ ⊤) :
    eLpNormEssSup (fun r ↦ -(f r)) (volume.restrict (Icc 0 s)) ≠ ⊤ ∧
      (eLpNormEssSup (fun r ↦ -(f r)) (volume.restrict (Icc 0 s))).toReal ≤
        (eLpNormEssSup f (volume.restrict (Icc 0 t))).toReal := by
  have hneg : eLpNormEssSup (fun r ↦ -(f r)) (volume.restrict (Icc 0 s)) =
      eLpNormEssSup f (volume.restrict (Icc 0 s)) :=
    le_antisymm (eLpNormEssSup_mono_nnNorm_ae (Eventually.of_forall fun r ↦ by simp))
      (eLpNormEssSup_mono_nnNorm_ae (Eventually.of_forall fun r ↦ by simp))
  have hle : eLpNormEssSup f (volume.restrict (Icc 0 s)) ≤
      eLpNormEssSup f (volume.restrict (Icc 0 t)) := eLpNormEssSup_mono_measure f
    (Measure.absolutelyContinuous_of_le
      (Measure.restrict_mono_set volume (Icc_subset_Icc_right hst)))
  rw [hneg]; exact ⟨ne_top_of_le_ne_top htop hle, ENNReal.toReal_mono htop hle⟩

private lemma tendsto_exp_neg_mul_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t : ℝ ↦ Real.exp (-c * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id)

private lemma ddErrorStateOf_bound {k : ℕ} {σ : ℝ} (hσ : 0 < σ)
    {d : ℕ → ℝ → ℝ} {ζ : ℝ → DirtyDerivState k}
    (hζ : IsDirtyDerivSol k σ (d 0) ζ)
    (hd : ∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (d m) (d (m + 1) t) t) {t : ℝ}
    (htop : eLpNormEssSup (d (k + 1)) (volume.restrict (Icc 0 t)) ≠ ⊤) :
    ∀ m : ℕ, ∀ i : Fin k, k - 1 - i.1 ≤ m → ∀ s ∈ Icc 0 t,
      |ddEstimate k σ (ζ s) (d 0 s) i - d (i.1 + 1) s| ≤
        ddCascadeCoeff k hσ i.1 * ‖dirtyDerivStateToLp k (ddErrorStateOf k σ d ζ 0)‖ *
          Real.exp (-ddCascadeGamma k i.1 * σ * s) +
          (ddCascadeAlpha k i.1 / σ ^ (k - i.1)) *
            (eLpNormEssSup (d (k + 1)) (volume.restrict (Icc 0 t))).toReal := by
  let M : ℝ := (eLpNormEssSup (d (k + 1)) (volume.restrict (Icc 0 t))).toReal
  let E₀ : ℝ := ‖dirtyDerivStateToLp k (ddErrorStateOf k σ d ζ 0)‖
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg; have hE₀_nn : 0 ≤ E₀ := norm_nonneg _
  intro m; induction m with
  | zero =>
    intro i him s hs
    have hnot : ¬ i.1 + 1 < k := by omega
    have hpow : k - i.1 = 1 := by omega
    let x_i : ℝ → Fin (i.1 + 1) → ℝ := fun r ↦ ddErrorStateOf k σ d ζ r i
    have hx_deriv : ∀ r ≥ 0, ∀ j : Fin (i.1 + 1), HasDerivAt (fun τ ↦ x_i τ j)
        ((ddCompanionMatrix (i.1 + 1) σ *ᵥ x_i r +
          (-(d (k + 1) r)) • ddInputVec (i.1 + 1)) j) r := fun r hr j ↦ by
      simpa only [dite_eq_right hnot] using hasDerivAt_ddErrorStateOf hζ hd hr i j
    obtain ⟨htop_s, hM_s⟩ := eLpNormEssSup_neg_Icc_le hs.2 htop
    have hbound := ((exists_ios_bound_ddCompanion (i.1 + 1)
      (Nat.succ_pos i.1)).choose_spec.choose_spec.2.2 σ hσ).choose_spec.2
      x_i (fun r ↦ -(d (k + 1) r)) hx_deriv s hs.1 htop_s
    rw [ddOutputVec_dotProduct_ddErrorStateOf k σ d ζ s i] at hbound
    have hx0 := norm_toLp_le_norm_dirtyDerivStateToLp k (ddErrorStateOf k σ d ζ 0) i
    have htop_init_pos : 0 < ddTopInit i.1 hσ := ((exists_ios_bound_ddCompanion (i.1 + 1)
      (Nat.succ_pos i.1)).choose_spec.choose_spec.2.2 σ hσ).choose_spec.1
    rw [ddCascadeCoeff, ite_eq_right hnot, ddCascadeGamma, ite_eq_right hnot, ddCascadeAlpha,
      ite_eq_right hnot, hpow, pow_one]
    have h1 : ‖WithLp.toLp 2 (x_i 0)‖ * ddTopInit i.1 hσ * Real.exp (-ddTopRate i.1 * σ * s) ≤
        ddTopInit i.1 hσ * E₀ * Real.exp (-ddTopRate i.1 * σ * s) := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hx0 htop_init_pos.le)
        (Real.exp_nonneg (-ddTopRate i.1 * σ * s))
      linarith
    exact hbound.trans (add_le_add h1
      (mul_le_mul_of_nonneg_left hM_s (div_nonneg (ddStage_pos i.1).2.2.2.le hσ.le)))
  | succ m ih =>
    intro i him s hs; by_cases hlt : i.1 + 1 < k
    · let i1 : Fin k := ⟨i.1 + 1, hlt⟩
      have hi1_bound := ih i1 (by simp only [i1]; omega)
      let x_i : ℝ → Fin (i.1 + 1) → ℝ := fun r ↦ ddErrorStateOf k σ d ζ r i
      let u_i : ℝ → ℝ := fun r ↦ ddEstimate k σ (ζ r) (d 0 r) i1 - d (i.1 + 2) r
      have hx_deriv : ∀ r ≥ 0, ∀ j : Fin (i.1 + 1), HasDerivAt (fun τ ↦ x_i τ j)
          ((ddCompanionMatrix (i.1 + 1) σ *ᵥ x_i r +
            u_i r • ddInputVec (i.1 + 1)) j) r := fun r hr j ↦ by
        simpa only [dite_eq_left hlt] using hasDerivAt_ddErrorStateOf hζ hd hr i j
      have hu_cont : ContinuousOn u_i (Ici 0) := fun r hr ↦
        (((hζ r hr i1 ⟨0, Nat.succ_pos i1.1⟩).continuousAt.continuousWithinAt).add
          (continuousWithinAt_const.mul (hd 0 (Nat.zero_le k) r hr).continuousAt.continuousWithinAt)
          ).sub (hd (i.1 + 2) (by omega) r hr).continuousAt.continuousWithinAt
      have hstage := ((abs_output_le_exp_add_integral_ddCompanion
        (Nat.succ_pos i.1)).choose_spec.choose_spec.2.2 hσ).choose_spec.2
        x_i u_i hx_deriv (fun T hT ↦ (hu_cont.mono Icc_subset_Ici_self).intervalIntegrable_of_Icc
          hT.le) s hs.1
      rw [ddOutputVec_dotProduct_ddErrorStateOf k σ d ζ s i] at hstage
      let γ_i := ddCascadeGamma k i.1; let γ_next := ddCascadeGamma k i1.1
      let d_n := ddStageRate i.1; let c_n := ddStageConv i.1
      let C_next := ddCascadeCoeff k hσ i1.1; let α_next := ddCascadeAlpha k i1.1
      have hγi_lt : γ_i < d_n := ddCascadeGamma_lt_stageRate hlt
      have hγi_le_next : γ_i ≤ γ_next := ddCascadeGamma_le_succ hlt
      have hd_pos : 0 < d_n := (ddStage_pos i.1).1; have hc_pos : 0 < c_n := (ddStage_pos i.1).2.1
      have hCnext_pos : 0 < C_next := ddCascadeCoeff_pos k hσ i1.1
      have hαnext_pos : 0 < α_next := ddCascadeAlpha_pos k i1.1
      have hdiff_pos : 0 < (d_n - γ_i) * σ := mul_pos (sub_pos.mpr hγi_lt) hσ
      have hdom_mono : ∫ r in (0 : ℝ)..s, Real.exp (-d_n * σ * (s - r)) * |u_i r| ≤
          (C_next * E₀ * Real.exp (-γ_i * σ * s) *
            ∫ r in (0 : ℝ)..s, Real.exp (-((d_n - γ_i) * σ) * (s - r))) +
            ((α_next / σ ^ (k - i1.1)) * M *
              ∫ r in (0 : ℝ)..s, Real.exp (-(d_n * σ) * (s - r))) := by
        have hintL : IntervalIntegrable (fun r ↦ Real.exp (-d_n * σ * (s - r)) * |u_i r|)
            volume 0 s := ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_const.sub continuous_id))).continuousOn.mul
          ((hu_cont.mono Icc_subset_Ici_self).mono (Icc_subset_Icc_right hs.2)).norm
          ).intervalIntegrable_of_Icc hs.1
        have hint1 : IntervalIntegrable (fun r ↦ C_next * E₀ * Real.exp (-γ_i * σ * s) *
            Real.exp (-((d_n - γ_i) * σ) * (s - r))) volume 0 s := (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          ).intervalIntegrable 0 s
        have hint2 : IntervalIntegrable (fun r ↦ (α_next / σ ^ (k - i1.1)) * M *
            Real.exp (-(d_n * σ) * (s - r))) volume 0 s := (continuous_const.mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id)))
          ).intervalIntegrable 0 s
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hint1 hint2]
        refine intervalIntegral.integral_mono_on hs.1 hintL (hint1.add hint2) fun r hr ↦ ?_
        have hui_le := hi1_bound r ⟨hr.1, hr.2.trans hs.2⟩
        have hexp_mon : Real.exp (-γ_next * σ * r) ≤ Real.exp (-γ_i * σ * r) :=
          Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hσ.le hr.1, hγi_le_next])
        have hexp_eq : Real.exp (-d_n * σ * (s - r)) * Real.exp (-γ_i * σ * r) =
            Real.exp (-γ_i * σ * s) * Real.exp (-((d_n - γ_i) * σ) * (s - r)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        have hterm1 : Real.exp (-d_n * σ * (s - r)) * (C_next * E₀ * Real.exp (-γ_i * σ * r)) =
            C_next * E₀ * Real.exp (-γ_i * σ * s) * Real.exp (-((d_n - γ_i) * σ) * (s - r)) := by
          calc Real.exp (-d_n * σ * (s - r)) * (C_next * E₀ * Real.exp (-γ_i * σ * r))
              = C_next * E₀ * (Real.exp (-d_n * σ * (s - r)) * Real.exp (-γ_i * σ * r)) := by ring
            _ = _ := by rw [hexp_eq]; ring
        calc Real.exp (-d_n * σ * (s - r)) * |u_i r| ≤ Real.exp (-d_n * σ * (s - r)) *
              (C_next * E₀ * Real.exp (-γ_i * σ * r) + (α_next / σ ^ (k - i1.1)) * M) :=
            mul_le_mul_of_nonneg_left (hui_le.trans (by gcongr)) (Real.exp_nonneg _)
          _ = C_next * E₀ * Real.exp (-γ_i * σ * s) * Real.exp (-((d_n - γ_i) * σ) * (s - r)) +
              (α_next / σ ^ (k - i1.1)) * M * Real.exp (-(d_n * σ) * (s - r)) := by
            rw [mul_add, hterm1, show -d_n * σ * (s - r) = -(d_n * σ) * (s - r) by ring]; ring
      have hpow_sub : σ ^ (k - i1.1) * σ = σ ^ (k - i.1) := by
        rw [← pow_succ, show k - i1.1 + 1 = k - i.1 by simp only [i1]; omega]
      have hint_bound : ∫ r in (0 : ℝ)..s, Real.exp (-d_n * σ * (s - r)) * |u_i r| ≤
          (C_next / ((d_n - γ_i) * σ)) * E₀ * Real.exp (-γ_i * σ * s) +
            (α_next / (d_n * σ ^ (k - i.1))) * M := by
        calc ∫ r in (0 : ℝ)..s, Real.exp (-d_n * σ * (s - r)) * |u_i r|
            ≤ C_next * E₀ * Real.exp (-γ_i * σ * s) * (1 / ((d_n - γ_i) * σ)) +
                (α_next / σ ^ (k - i1.1)) * M * (1 / (d_n * σ)) := hdom_mono.trans (add_le_add
              (mul_le_mul_of_nonneg_left (integral_exp_neg_sub_le hdiff_pos) (by positivity))
              (mul_le_mul_of_nonneg_left (integral_exp_neg_sub_le (mul_pos hd_pos hσ))
                (by positivity)))
          _ = _ := by rw [← hpow_sub]; field_simp [hσ.ne', hd_pos.ne', hdiff_pos.ne']
      have hx0 := norm_toLp_le_norm_dirtyDerivStateToLp k (ddErrorStateOf k σ d ζ 0) i
      have hexp_hom : Real.exp (-d_n * σ * s) ≤ Real.exp (-γ_i * σ * s) :=
        Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hσ.le hs.1, hγi_lt])
      have hb_pos : 0 < ddStageInit i.1 hσ := ((abs_output_le_exp_add_integral_ddCompanion
        (Nat.succ_pos i.1)).choose_spec.choose_spec.2.2 hσ).choose_spec.1
      conv_rhs => rw [ddCascadeCoeff, ite_eq_left hlt, ddCascadeAlpha, ite_eq_left hlt]
      calc |ddEstimate k σ (ζ s) (d 0 s) i - d (i.1 + 1) s|
          ≤ ‖WithLp.toLp 2 (x_i 0)‖ * ddStageInit i.1 hσ * Real.exp (-d_n * σ * s) +
              c_n * ∫ r in (0 : ℝ)..s, Real.exp (-d_n * σ * (s - r)) * |u_i r| := hstage
        _ ≤ E₀ * ddStageInit i.1 hσ * Real.exp (-γ_i * σ * s) + c_n *
              ((C_next / ((d_n - γ_i) * σ)) * E₀ * Real.exp (-γ_i * σ * s) +
                (α_next / (d_n * σ ^ (k - i.1))) * M) := by gcongr
        _ = (ddStageInit i.1 hσ + c_n * C_next / ((d_n - γ_i) * σ)) * E₀ *
              Real.exp (-γ_i * σ * s) + (((c_n / d_n) * α_next) / σ ^ (k - i.1)) * M := by ring
    · exact ih i (by omega) s hs

/-- **Linear-in-initial-error IOS bound (Theorem 1, sharp initial-error dependence)**:
for `1 ≤ k`, there exist `γ, α : Fin k → ℝ` positive and independent of `σ, w, ζ, t`, and
for every `σ > 0` positive `C_σ : Fin k → ℝ` independent of `w, ζ, t`, such that
$|\widehat w_{i+1}(t) - w^{(i+1)}(t)| \le C_\sigma(i) \|x_e(0)\|_{L^2} e^{-\gamma_i \sigma t} +
\frac{\alpha_i}{\sigma^{k - i}} \|w^{(k+1)}\|_{L^\infty([0, t])}$. -/
theorem dirtyDeriv_error_bound_linear {k : ℕ} :
    ∃ γ α : Fin k → ℝ, (∀ i, 0 < γ i ∧ 0 < α i) ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ C_σ : Fin k → ℝ, (∀ i, 0 < C_σ i) ∧
        ∀ (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k),
          (∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t) →
          IsDirtyDerivSol k σ w ζ →
          ∀ t ≥ 0,
            eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Icc 0 t)) ≠ ⊤ →
            ∀ i : Fin k,
              |ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t| ≤
                C_σ i * ‖dirtyDerivStateToLp k (ddErrorState k σ w ζ 0)‖ *
                  Real.exp (-γ i * σ * t) +
                  (α i / σ ^ (k - i.1)) *
                    (eLpNormEssSup (iteratedDeriv (k + 1) w)
                      (volume.restrict (Icc 0 t))).toReal := by
  refine ⟨fun i ↦ ddCascadeGamma k i.1, fun i ↦ ddCascadeAlpha k i.1,
    fun i ↦ ⟨ddCascadeGamma_pos k i.1, ddCascadeAlpha_pos k i.1⟩, fun {σ} hσ ↦ ?_⟩
  refine ⟨fun i ↦ ddCascadeCoeff k hσ i.1, fun i ↦ ddCascadeCoeff_pos k hσ i.1,
    fun w ζ hw hζ t ht htop i ↦ ?_⟩
  have hζ' : IsDirtyDerivSol k σ (fun s ↦ iteratedDeriv 0 w s) ζ := by
    simpa only [iteratedDeriv_zero] using hζ
  rw [ddErrorState_def]
  exact ddErrorStateOf_bound hσ hζ' hw htop (k - 1 - i.1) i le_rfl t ⟨ht, le_rfl⟩

/-- **Theorem 1** (`\label{theo:k_dd_diff_operator}`, Eq. (10) `\label{eq:k_dd_guarantee}`):
for `1 ≤ k`, there exist positive `γ, α : Fin k → ℝ` independent of `σ, w, ζ, t` such that for
every `σ > 0`, `w`, and solution `ζ`, there exist positive `β : Fin k → ℝ` with
$|\widehat w_{i+1}(t) - w^{(i+1)}(t)| \le \beta_i e^{-\gamma_i \sigma t} +
\frac{\alpha_i}{\sigma^{k - i}} \|w^{(k+1)}\|_{L^\infty([0, t])}$. -/
theorem dirtyDeriv_error_bound {k : ℕ} :
    ∃ γ α : Fin k → ℝ, (∀ i, 0 < γ i ∧ 0 < α i) ∧
      ∀ {σ : ℝ}, 0 < σ →
        ∀ (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k),
          (∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t) →
          IsDirtyDerivSol k σ w ζ →
          ∃ β : Fin k → ℝ, (∀ i, 0 < β i) ∧
            ∀ t ≥ 0,
              eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Icc 0 t)) ≠ ⊤ →
              ∀ i : Fin k,
                |ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t| ≤
                  β i * Real.exp (-γ i * σ * t) +
                    (α i / σ ^ (k - i.1)) *
                      (eLpNormEssSup (iteratedDeriv (k + 1) w)
                        (volume.restrict (Icc 0 t))).toReal := by
  obtain ⟨γ, α, hpos, hlin⟩ := dirtyDeriv_error_bound_linear
  refine ⟨γ, α, hpos, fun {σ} hσ w ζ hw hζ ↦ ?_⟩
  obtain ⟨C_σ, hCpos, hbound⟩ := hlin hσ
  let β : Fin k → ℝ := fun i ↦ C_σ i * (‖dirtyDerivStateToLp k (ddErrorState k σ w ζ 0)‖ + 1)
  refine ⟨β, fun i ↦ mul_pos (hCpos i) (by positivity), fun t ht htop i ↦ ?_⟩
  have hle : C_σ i * ‖dirtyDerivStateToLp k (ddErrorState k σ w ζ 0)‖ ≤ β i := by
    dsimp only [β]; linarith [hCpos i]
  have hexp_nn : 0 ≤ Real.exp (-γ i * σ * t) := Real.exp_nonneg _
  exact (hbound w ζ hw hζ t ht htop i).trans (by gcongr)

/-- **Sharp asymptotic limsup bound (corrected Theorem 1 limit claim)**: under a global $L^\infty$
bound `eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0)) ≠ ⊤`, for every `σ > 0`
and `i : Fin k` the error trajectory is bounded above on `[0, ∞)` and satisfies
$\limsup_{t \to \infty} |\widehat w_{i+1}(t) - w^{(i+1)}(t)| \le
\frac{\alpha_i}{\sigma^{k - i}} \|w^{(k+1)}\|_{L^\infty([0, \infty))}$. -/
theorem dirtyDeriv_limsup_le {k : ℕ} :
    ∃ α : Fin k → ℝ, (∀ i, 0 < α i) ∧
      ∀ {σ : ℝ}, 0 < σ →
        ∀ (w : ℝ → ℝ) (ζ : ℝ → DirtyDerivState k),
          (∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t) →
          IsDirtyDerivSol k σ w ζ →
          eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0)) ≠ ⊤ →
          ∀ i : Fin k,
            atTop.IsBoundedUnder (· ≤ ·)
              (fun t ↦ |ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t|) ∧
            atTop.IsCoboundedUnder (· ≤ ·)
              (fun t ↦ |ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t|) ∧
            Filter.limsup
              (fun t ↦ |ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t|)
              atTop ≤
              (α i / σ ^ (k - i.1)) *
                (eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0))).toReal := by
  obtain ⟨γ, α, hpos, hlin⟩ := dirtyDeriv_error_bound_linear
  refine ⟨α, fun i ↦ (hpos i).2, fun {σ} hσ w ζ hw hζ htop i ↦ ?_⟩
  obtain ⟨C_σ, hCpos, hbound⟩ := hlin hσ
  let M : ℝ := (eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0))).toReal
  let E₀ : ℝ := ‖dirtyDerivStateToLp k (ddErrorState k σ w ζ 0)‖
  let err : ℝ → ℝ := fun t ↦ |ddEstimate k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t|
  have hle_all : ∀ t ≥ 0, err t ≤ C_σ i * E₀ * Real.exp (-γ i * σ * t) +
      (α i / σ ^ (k - i.1)) * (eLpNormEssSup (iteratedDeriv (k + 1) w)
        (volume.restrict (Ici 0))).toReal := fun t ht ↦ by
    have hmeas : volume.restrict (Icc 0 t) ≤ volume.restrict (Ici 0) :=
      Measure.restrict_mono_set volume Icc_subset_Ici_self
    have hess_le := eLpNormEssSup_mono_measure (iteratedDeriv (k + 1) w)
      (Measure.absolutelyContinuous_of_le hmeas)
    have htop_t := ne_top_of_le_ne_top htop hess_le
    have hM_le := ENNReal.toReal_mono htop hess_le
    have hα_nn : 0 ≤ α i / σ ^ (k - i.1) := div_nonneg (hpos i).2.le (pow_nonneg hσ.le _)
    exact (hbound w ζ hw hζ t ht htop_t i).trans (by dsimp only [E₀]; gcongr)
  have hbdd : atTop.IsBoundedUnder (· ≤ ·) err := by
    refine ⟨C_σ i * E₀ + (α i / σ ^ (k - i.1)) * M, eventually_atTop.mpr ⟨0, fun t ht ↦ ?_⟩⟩
    have hγσt : 0 ≤ γ i * σ * t := mul_nonneg (mul_nonneg (hpos i).1.le hσ.le) ht
    have hexp_le : Real.exp (-γ i * σ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    exact (hle_all t ht).trans (add_le_add ((mul_le_mul_of_nonneg_left hexp_le
      (mul_nonneg (hCpos i).le (norm_nonneg _))).trans_eq (mul_one _)) le_rfl)
  have hcobdd : atTop.IsCoboundedUnder (· ≤ ·) err := ⟨0, fun b hb ↦ by
    obtain ⟨T, hT⟩ := eventually_atTop.mp hb; exact (abs_nonneg _).trans (hT T le_rfl)⟩
  refine ⟨hbdd, hcobdd, (Filter.limsup_le_iff' hcobdd).mpr fun b hb ↦ ?_⟩
  have htend : Tendsto (fun t : ℝ ↦ C_σ i * E₀ * Real.exp (-γ i * σ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_mul] using
      (tendsto_const_nhds (x := C_σ i * E₀)).mul (tendsto_exp_neg_mul_zero (mul_pos (hpos i).1 hσ))
  filter_upwards [eventually_ge_atTop (0 : ℝ), htend (Iio_mem_nhds (sub_pos.mpr hb))]
    with t ht hlt
  rw [Set.mem_preimage, Set.mem_Iio] at hlt; linarith [hle_all t ht]

/-- **Counterexample to the printed `lim_{t → ∞}` claim in Theorem 1**: for `k = 1`, `σ = 1`,
`w = Real.sin`, and `ζ 0 = 0`, the filter solution `ζ` exists and `|ddEstimate - deriv Real.sin|`
oscillates without converging as `t → ∞`. -/
theorem not_exists_tendsto_dirtyDeriv_sin :
    ∃ ζ : ℝ → DirtyDerivState 1, ζ 0 = 0 ∧ IsDirtyDerivSol 1 1 Real.sin ζ ∧
      ¬ ∃ L : ℝ, Tendsto (fun t ↦ |ddEstimate 1 1 (ζ t) (Real.sin t) 0 - deriv Real.sin t|)
        atTop (𝓝 L) := by
  let ζ : ℝ → DirtyDerivState 1 := fun t _ _ ↦
    (1 / 2 : ℝ) * (Real.cos t - Real.sin t - Real.exp (-t))
  have hζ₀ : ζ 0 = 0 := by ext i j; simp [ζ]
  have hA : ddCompanionMatrix 1 1 (0 : Fin 1) (0 : Fin 1) = -1 := by
    rw [ddCompanionMatrix_apply]; simp
  have hfilt : ddFilterInputVec 1 1 (0 : Fin 1) = -1 := by
    rw [ddFilterInputVec_def, Matrix.neg_mulVec, Pi.neg_apply, pow_two,
      ← Matrix.mulVec_mulVec]
    simp [Matrix.mulVec, dotProduct, ddInputVec_apply]
  have hζ_sol : IsDirtyDerivSol 1 1 Real.sin ζ := by
    intro t _ i j
    have hi : i = 0 := Fin.eq_zero i; subst hi
    have hj : j = 0 := Fin.eq_zero j; subst hj
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_neg t).exp
    refine (((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).sub hexp).const_mul (1 / 2)
      |>.congr_deriv ?_
    rw [Pi.add_apply, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      ddNextEstimate_of_not_lt _ _ _ (Nat.lt_irrefl 1), zero_mul, add_zero]
    change _ = (ddCompanionMatrix 1 1 *ᵥ ζ t 0) 0 +
      Real.sin t * ddFilterInputVec 1 1 0
    rw [Matrix.mulVec, dotProduct, Fin.sum_univ_one, hA, hfilt]; dsimp only [ζ]; ring
  refine ⟨ζ, hζ₀, hζ_sol, ?_⟩; rintro ⟨L, hL⟩
  let err : ℝ → ℝ := fun t ↦ |ddEstimate 1 1 (ζ t) (Real.sin t) 0 - deriv Real.sin t|
  have herr_eq : ∀ t : ℝ, err t = (1 / 2 : ℝ) * |Real.sin t - Real.cos t - Real.exp (-t)| :=
    fun t ↦ by
      dsimp only [err, ζ]
      rw [ddEstimate_apply, Fin.val_zero, zero_add, pow_one, one_mul, Real.deriv_sin,
        show (1 / 2 : ℝ) * (Real.cos t - Real.sin t - Real.exp (-t)) + Real.sin t - Real.cos t =
          (1 / 2 : ℝ) * (Real.sin t - Real.cos t - Real.exp (-t)) by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  let a : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.pi + Real.pi / 4
  let b : ℕ → ℝ := fun n ↦ 2 * (n : ℝ) * Real.pi + 3 * Real.pi / 4
  have ha_top : Tendsto a atTop atTop := tendsto_atTop_add_const_right _ _
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const Real.pi_pos)
  have hb_top : Tendsto b atTop atTop := tendsto_atTop_add_const_right _ _
    ((tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)).atTop_mul_const Real.pi_pos)
  have ha_tendsto : Tendsto (fun n ↦ err (a n)) atTop (𝓝 0) := by
    have hval : ∀ n : ℕ, err (a n) = (1 / 2 : ℝ) * Real.exp (-a n) := fun n ↦ by
      rw [herr_eq, show a n = Real.pi / 4 + n * (2 * Real.pi) by dsimp only [a]; ring,
        Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi, Real.sin_pi_div_four,
        Real.cos_pi_div_four, sub_self, zero_sub, abs_neg, abs_of_pos (Real.exp_pos _)]
    simp_rw [hval]
    have hexp : Tendsto (fun n ↦ Real.exp (-a n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha_top)
    simpa only [mul_zero] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hexp
  have hb_tendsto : Tendsto (fun n ↦ err (b n)) atTop (𝓝 (Real.sqrt 2 / 2)) := by
    have hval : ∀ n : ℕ, err (b n) = (1 / 2 : ℝ) * |Real.sqrt 2 - Real.exp (-b n)| := fun n ↦ by
      rw [herr_eq, show b n = 3 * Real.pi / 4 + n * (2 * Real.pi) by dsimp only [b]; ring,
        Real.sin_add_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi,
        show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub, Real.cos_pi_sub,
        Real.sin_pi_div_four, Real.cos_pi_div_four]
      congr 2; ring
    simp_rw [hval]
    have hexp : Tendsto (fun n ↦ Real.exp (-b n)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hb_top)
    have hsub := ((tendsto_const_nhds (x := Real.sqrt 2)).sub hexp).abs
    rw [sub_zero, abs_of_pos (Real.sqrt_pos.mpr two_pos)] at hsub
    simpa only [show (1 / 2 : ℝ) * Real.sqrt 2 = Real.sqrt 2 / 2 by ring] using
      (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hsub
  have hL0 := tendsto_nhds_unique (hL.comp ha_top) ha_tendsto
  have hL1 := tendsto_nhds_unique (hL.comp hb_top) hb_tendsto
  exact (Real.sqrt_pos.mpr two_pos).ne' (by linarith)

/-- **Universal form of the sinusoidal counterexample**: for any solution `ζ` of
`IsDirtyDerivSol 1 1 Real.sin ζ` starting from `ζ 0 = 0`, the error norm has no limit as
`t → ∞`. -/
theorem not_exists_tendsto_dirtyDeriv_sin_of_sol {ζ : ℝ → DirtyDerivState 1}
    (hζ₀ : ζ 0 = 0) (hζ_sol : IsDirtyDerivSol 1 1 Real.sin ζ) :
    ¬ ∃ L : ℝ, Tendsto (fun t ↦ |ddEstimate 1 1 (ζ t) (Real.sin t) 0 - deriv Real.sin t|)
      atTop (𝓝 L) := by
  obtain ⟨ζ', hζ'₀, hζ'_sol, hno⟩ := not_exists_tendsto_dirtyDeriv_sin
  obtain ⟨ζu, _, _, huniq⟩ := existsUnique_isDirtyDerivSol 1 1 Real.continuous_sin 0
  have hev : ∀ᶠ t in atTop, |ddEstimate 1 1 (ζ t) (Real.sin t) 0 - deriv Real.sin t| =
      |ddEstimate 1 1 (ζ' t) (Real.sin t) 0 - deriv Real.sin t| := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [huniq ζ hζ₀ hζ_sol ht, huniq ζ' hζ'₀ hζ'_sol ht]
  intro ⟨L, hL⟩; exact hno ⟨L, hL.congr' hev⟩

end TheoremOne

/-! ### 5. Remarks 3, 4, and 5: Vector Estimator, High-Gain Scaling, and Polynomial Signals -/

section Remarks

/-- State space for estimating derivatives up to order `k` of a `p`-dimensional vector signal. -/
abbrev VecDirtyDerivState (p k : ℕ) : Type := Fin p → DirtyDerivState k

/-- Embed `VecDirtyDerivState p k` into the Hilbert `L²` product over `Fin p`. -/
def vecDirtyDerivStateToLp (p k : ℕ) (x : VecDirtyDerivState p k) :
    PiLp 2 (fun _ : Fin p ↦ PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℝ (Fin (i.1 + 1)))) :=
  WithLp.toLp 2 (fun ℓ ↦ dirtyDerivStateToLp k (x ℓ))

/-- Definitional unfolding of `vecDirtyDerivStateToLp`. -/
theorem vecDirtyDerivStateToLp_def (p k : ℕ) (x : VecDirtyDerivState p k) :
    vecDirtyDerivStateToLp p k x = WithLp.toLp 2 (fun ℓ ↦ dirtyDerivStateToLp k (x ℓ)) := rfl

/-- Coordinate evaluation of `vecDirtyDerivStateToLp`. -/
@[simp, grind =] lemma vecDirtyDerivStateToLp_apply (p k : ℕ) (x : VecDirtyDerivState p k)
    (ℓ : Fin p) : vecDirtyDerivStateToLp p k x ℓ = dirtyDerivStateToLp k (x ℓ) := rfl

/-- Squared `L²` norm of `vecDirtyDerivStateToLp p k x`. -/
theorem norm_vecDirtyDerivStateToLp_sq (p k : ℕ) (x : VecDirtyDerivState p k) :
    ‖vecDirtyDerivStateToLp p k x‖ ^ 2 = ∑ ℓ : Fin p, ‖dirtyDerivStateToLp k (x ℓ)‖ ^ 2 := by
  simpa only [vecDirtyDerivStateToLp_apply] using PiLp.norm_sq_eq_of_L2
    (fun _ : Fin p ↦ PiLp 2 (fun i : Fin k ↦ EuclideanSpace ℝ (Fin (i.1 + 1))))
    (vecDirtyDerivStateToLp p k x)

/-- Componentwise derivative estimate vector in `EuclideanSpace ℝ (Fin p)` at stage `i : Fin k`. -/
def vecDdEstimate (p k : ℕ) (σ : ℝ) (ζ : VecDirtyDerivState p k) (w : EuclideanSpace ℝ (Fin p))
    (i : Fin k) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun ℓ ↦ ddEstimate k σ (ζ ℓ) (w ℓ) i)

/-- Definitional unfolding of `vecDdEstimate`. -/
theorem vecDdEstimate_def (p k : ℕ) (σ : ℝ) (ζ : VecDirtyDerivState p k)
    (w : EuclideanSpace ℝ (Fin p)) (i : Fin k) : vecDdEstimate p k σ ζ w i =
      WithLp.toLp 2 (fun ℓ ↦ ddEstimate k σ (ζ ℓ) (w ℓ) i) := rfl

/-- Coordinate evaluation of `vecDdEstimate`. -/
@[simp, grind =] lemma vecDdEstimate_apply (p k : ℕ) (σ : ℝ) (ζ : VecDirtyDerivState p k)
    (w : EuclideanSpace ℝ (Fin p)) (i : Fin k) (ℓ : Fin p) :
    vecDdEstimate p k σ ζ w i ℓ = ddEstimate k σ (ζ ℓ) (w ℓ) i := rfl

/-- Forward solution predicate for the parallel `p`-channel vector dirty-derivative estimator. -/
def IsVecDirtyDerivSol (p k : ℕ) (σ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin p))
    (ζ : ℝ → VecDirtyDerivState p k) : Prop :=
  ∀ ℓ : Fin p, IsDirtyDerivSol k σ (fun t ↦ w t ℓ) (fun t ↦ ζ t ℓ)

/-- Definitional unfolding of `IsVecDirtyDerivSol`. -/
theorem isVecDirtyDerivSol_def (p k : ℕ) (σ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin p))
    (ζ : ℝ → VecDirtyDerivState p k) : IsVecDirtyDerivSol p k σ w ζ =
      (∀ ℓ : Fin p, IsDirtyDerivSol k σ (fun t ↦ w t ℓ) (fun t ↦ ζ t ℓ)) := rfl

/-- Characterization of `IsVecDirtyDerivSol`. -/
@[simp, grind =] lemma isVecDirtyDerivSol_iff {p k : ℕ} {σ : ℝ}
    {w : ℝ → EuclideanSpace ℝ (Fin p)} {ζ : ℝ → VecDirtyDerivState p k} :
    IsVecDirtyDerivSol p k σ w ζ ↔
      ∀ ℓ : Fin p, IsDirtyDerivSol k σ (fun t ↦ w t ℓ) (fun t ↦ ζ t ℓ) := Iff.rfl

/-- **Existence and forward uniqueness for the vector dirty-derivative estimator** on `[0, ∞)`. -/
theorem existsUnique_isVecDirtyDerivSol (p k : ℕ) (σ : ℝ) {w : ℝ → EuclideanSpace ℝ (Fin p)}
    (hw : Continuous w) (ζ₀ : VecDirtyDerivState p k) : ∃ ζ : ℝ → VecDirtyDerivState p k,
      ζ 0 = ζ₀ ∧ IsVecDirtyDerivSol p k σ w ζ ∧ ∀ ζ' : ℝ → VecDirtyDerivState p k,
        ζ' 0 = ζ₀ → IsVecDirtyDerivSol p k σ w ζ' → EqOn ζ' ζ (Ici 0) := by
  have hcomp : ∀ ℓ : Fin p, ∃ ζℓ : ℝ → DirtyDerivState k, ζℓ 0 = ζ₀ ℓ ∧
      IsDirtyDerivSol k σ (fun t ↦ w t ℓ) ζℓ ∧ ∀ ζ', ζ' 0 = ζ₀ ℓ →
        IsDirtyDerivSol k σ (fun t ↦ w t ℓ) ζ' → EqOn ζ' ζℓ (Ici 0) :=
    fun ℓ ↦ existsUnique_isDirtyDerivSol k σ ((PiLp.continuous_apply 2 _ ℓ).comp hw) (ζ₀ ℓ)
  choose ζcomp hζ₀ hζsol hζuniq using hcomp
  exact ⟨fun t ℓ ↦ ζcomp ℓ t, funext hζ₀, fun ℓ ↦ hζsol ℓ, fun ζ' hζ'₀ hζ'sol t ht ↦
    funext fun ℓ ↦ hζuniq ℓ (fun s ↦ ζ' s ℓ) (congrFun hζ'₀ ℓ) (hζ'sol ℓ) ht⟩

/-- Componentwise error state for the parallel vector dirty-derivative estimator. -/
noncomputable def vecDdErrorState (p k : ℕ) (σ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin p))
    (ζ : ℝ → VecDirtyDerivState p k) (t : ℝ) : VecDirtyDerivState p k :=
  fun ℓ i ↦ ζ t ℓ i - ∑ r : Fin (i.1 + 2), (iteratedDeriv r.1 w t ℓ) •
    ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ ddInputVec (i.1 + 1))

/-- Definitional unfolding of `vecDdErrorState`. -/
theorem vecDdErrorState_def (p k : ℕ) (σ : ℝ) (w : ℝ → EuclideanSpace ℝ (Fin p))
    (ζ : ℝ → VecDirtyDerivState p k) (t : ℝ) : vecDdErrorState p k σ w ζ t =
      fun ℓ i ↦ ζ t ℓ i - ∑ r : Fin (i.1 + 2), (iteratedDeriv r.1 w t ℓ) •
        ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ
          ddInputVec (i.1 + 1)) := rfl

/-- Component-stage evaluation of `vecDdErrorState`. -/
@[simp, grind =] lemma vecDdErrorState_apply (p k : ℕ) (σ : ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin p)) (ζ : ℝ → VecDirtyDerivState p k) (t : ℝ)
    (ℓ : Fin p) (i : Fin k) : vecDdErrorState p k σ w ζ t ℓ i =
      ζ t ℓ i - ∑ r : Fin (i.1 + 2), (iteratedDeriv r.1 w t ℓ) •
        ((ddCompanionMatrix (i.1 + 1) σ ^ (i.1 + 1 - r.1)) *ᵥ
          ddInputVec (i.1 + 1)) := rfl

private lemma eLpNormEssSup_coord_le {p : ℕ} (f : ℝ → EuclideanSpace ℝ (Fin p)) (ℓ : Fin p)
    (μ : Measure ℝ) (htop : eLpNormEssSup f μ ≠ ⊤) : eLpNormEssSup (fun s ↦ f s ℓ) μ ≠ ⊤ ∧
      (eLpNormEssSup (fun s ↦ f s ℓ) μ).toReal ≤ (eLpNormEssSup f μ).toReal := by
  have hle : eLpNormEssSup (fun s ↦ f s ℓ) μ ≤ eLpNormEssSup f μ :=
    eLpNormEssSup_mono_nnNorm_ae (Eventually.of_forall fun s ↦ PiLp.norm_apply_le (f s) ℓ)
  exact ⟨ne_top_of_le_ne_top htop hle, ENNReal.toReal_mono htop hle⟩

/-- **Remark 3 (Vector dirty-derivative error bound)**: for `w : ℝ → EuclideanSpace ℝ (Fin p)` and
`1 ≤ k`, running `p` scalar dirty-derivative estimators in parallel gives positive constants
`γ, α : Fin k → ℝ` independent of `σ, w, ζ, t` and `C_σ : Fin k → ℝ` independent of `w, ζ, t`
with $\|\widehat w_{i+1}(t) - w^{(i+1)}(t)\|_2 \le C_\sigma(i) \|x_e(0)\|_{L^2}
e^{-\gamma_i \sigma t} + \frac{\alpha_i}{\sigma^{k - i}} \|w^{(k+1)}\|_{L^\infty([0, t])}$. -/
theorem vecDirtyDeriv_error_bound_linear (p : ℕ) {k : ℕ} :
    ∃ γ α : Fin k → ℝ, (∀ i, 0 < γ i ∧ 0 < α i) ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ C_σ : Fin k → ℝ, (∀ i, 0 < C_σ i) ∧
        ∀ (w : ℝ → EuclideanSpace ℝ (Fin p)) (ζ : ℝ → VecDirtyDerivState p k),
          (∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t) →
          IsVecDirtyDerivSol p k σ w ζ → ∀ t ≥ 0,
            eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Icc 0 t)) ≠ ⊤ →
            ∀ i : Fin k, ‖vecDdEstimate p k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t‖ ≤
              C_σ i * ‖vecDirtyDerivStateToLp p k (vecDdErrorState p k σ w ζ 0)‖ *
                Real.exp (-γ i * σ * t) + (α i / σ ^ (k - i.1)) *
                  (eLpNormEssSup (iteratedDeriv (k + 1) w)
                    (volume.restrict (Icc 0 t))).toReal := by
  let scale : ℝ := Real.sqrt (max (1 : ℝ) p)
  have hscale_pos : 0 < scale :=
    Real.sqrt_pos.mpr (lt_of_lt_of_le zero_lt_one (le_max_left (1 : ℝ) p))
  refine ⟨fun i ↦ ddCascadeGamma k i.1, fun i ↦ scale * ddCascadeAlpha k i.1,
    fun i ↦ ⟨ddCascadeGamma_pos k i.1, mul_pos hscale_pos (ddCascadeAlpha_pos k i.1)⟩,
    fun {σ} hσ ↦ ⟨fun i ↦ ddCascadeCoeff k hσ i.1, fun i ↦ ddCascadeCoeff_pos k hσ i.1,
      fun w ζ hw hζ t ht htop i ↦ ?_⟩⟩
  let M : ℝ := (eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Icc 0 t))).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  have hcomp : ∀ ℓ : Fin p, |(vecDdEstimate p k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t) ℓ| ≤
      ddCascadeCoeff k hσ i.1 * ‖dirtyDerivStateToLp k (vecDdErrorState p k σ w ζ 0 ℓ)‖ *
        Real.exp (-ddCascadeGamma k i.1 * σ * t) +
        (ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M := fun ℓ ↦ by
    let d_ℓ : ℕ → ℝ → ℝ := fun m s ↦ iteratedDeriv m w s ℓ
    have hζ_ℓ : IsDirtyDerivSol k σ (d_ℓ 0) (fun s ↦ ζ s ℓ) := by
      simpa only [d_ℓ, iteratedDeriv_zero] using hζ ℓ
    have hd_ℓ : ∀ m ≤ k, ∀ s ≥ 0, HasDerivAt (d_ℓ m) (d_ℓ (m + 1) s) s := fun m hm s hs ↦
      (PiLp.proj 2 (fun _ : Fin p ↦ ℝ) ℓ (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt s (hw m hm s hs)
    obtain ⟨htop_ℓ, hM_ℓ⟩ :=
      eLpNormEssSup_coord_le (iteratedDeriv (k + 1) w) ℓ (volume.restrict (Icc 0 t)) htop
    have hb := ddErrorStateOf_bound hσ hζ_ℓ hd_ℓ htop_ℓ (k - 1 - i.1) i le_rfl t ⟨ht, le_rfl⟩
    change |ddEstimate k σ (ζ t ℓ) (d_ℓ 0 t) i - d_ℓ (i.1 + 1) t| ≤ _ at hb
    rw [show (vecDdEstimate p k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t) ℓ =
        ddEstimate k σ (ζ t ℓ) (d_ℓ 0 t) i - d_ℓ (i.1 + 1) t by simp [d_ℓ, iteratedDeriv_zero],
      show ddErrorStateOf k σ d_ℓ (fun s ↦ ζ s ℓ) 0 = vecDdErrorState p k σ w ζ 0 ℓ from rfl]
      at *
    have hα_nn : 0 ≤ ddCascadeAlpha k i.1 / σ ^ (k - i.1) :=
      div_nonneg (ddCascadeAlpha_pos k i.1).le (pow_nonneg hσ.le _)
    exact hb.trans (by gcongr)
  let a : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun ℓ ↦
    ddCascadeCoeff k hσ i.1 * ‖dirtyDerivStateToLp k (vecDdErrorState p k σ w ζ 0 ℓ)‖ *
      Real.exp (-ddCascadeGamma k i.1 * σ * t)
  let b : EuclideanSpace ℝ (Fin p) := WithLp.toLp 2 fun _ ↦
    (ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M
  have hnorm_ab : ‖vecDdEstimate p k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t‖ ≤ ‖a + b‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun ℓ _ ↦ ?_; simp only [Real.norm_eq_abs]
    have hab_nn : 0 ≤ (a + b) ℓ := add_nonneg (mul_nonneg (mul_nonneg
      (ddCascadeCoeff_pos k hσ i.1).le (norm_nonneg _)) (Real.exp_nonneg _))
      (mul_nonneg (div_nonneg (ddCascadeAlpha_pos k i.1).le (pow_nonneg hσ.le _)) hM_nn)
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hab_nn).mpr (hcomp ℓ)
  have ha_norm : ‖a‖ = ddCascadeCoeff k hσ i.1 *
      ‖vecDirtyDerivStateToLp p k (vecDdErrorState p k σ w ζ 0)‖ *
      Real.exp (-ddCascadeGamma k i.1 * σ * t) := by
    refine (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (mul_nonneg (ddCascadeCoeff_pos k hσ i.1).le
      (norm_nonneg _)) (Real.exp_nonneg _))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, mul_pow,
      norm_vecDirtyDerivStateToLp_sq p k (vecDdErrorState p k σ w ζ 0), Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by simp only [a, Real.norm_eq_abs, sq_abs]; ring
  have hb_norm : ‖b‖ ≤ (scale * ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M := by
    refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg hscale_pos.le
      (ddCascadeAlpha_pos k i.1).le) (pow_nonneg hσ.le _)) hM_nn)).mp ?_
    rw [EuclideanSpace.norm_sq_eq]
    have hsum_b : ∑ ℓ : Fin p, ‖b ℓ‖ ^ 2 =
        (p : ℝ) * ((ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M) ^ 2 := by
      have hterm : ∀ ℓ : Fin p, ‖b ℓ‖ ^ 2 = ((ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M) ^ 2 :=
        fun ℓ ↦ by simp only [b, Real.norm_eq_abs, sq_abs]
      simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [hsum_b]
    calc (p : ℝ) * ((ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M) ^ 2
        ≤ max (1 : ℝ) p * ((ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right (1 : ℝ) p) (sq_nonneg _)
      _ = (Real.sqrt (max (1 : ℝ) p)) ^ 2 * ((ddCascadeAlpha k i.1 / σ ^ (k - i.1)) * M) ^ 2 := by
          rw [Real.sq_sqrt (le_trans zero_le_one (le_max_left (1 : ℝ) p))]
      _ = (scale * ddCascadeAlpha k i.1 / σ ^ (k - i.1) * M) ^ 2 := by dsimp only [scale]; ring
  calc ‖vecDdEstimate p k σ (ζ t) (w t) i - iteratedDeriv (i.1 + 1) w t‖ ≤ ‖a + b‖ := hnorm_ab
    _ ≤ ‖a‖ + ‖b‖ := norm_add_le a b
    _ ≤ _ := by rw [ha_norm]; linarith

/-- **Remark 4 (Asymptotic decay as `σ → ∞`)**: for `1 ≤ k`, there exist positive `α : Fin k → ℝ`
such that for any `(k + 1)`-times differentiable signal `w` with finite $L^\infty([0, \infty))$ norm
of $w^{(k+1)}$ and any solutions `ζ σ`, both `(α i / σ ^ (k - i.1)) * M` and
`limsup_{t → ∞} |err_i(t)|` tend to `0` as `σ → ∞`. -/
theorem tendsto_dirtyDeriv_asymptotic_bound_zero {k : ℕ} :
    ∃ α : Fin k → ℝ, (∀ i, 0 < α i) ∧
      ∀ (w : ℝ → ℝ) (ζ : ℝ → ℝ → DirtyDerivState k),
        (∀ σ > 0, IsDirtyDerivSol k σ w (ζ σ)) →
        (∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m w) (iteratedDeriv (m + 1) w t) t) →
        eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0)) ≠ ⊤ →
        ∀ i : Fin k,
          (∀ σ > 0, Filter.limsup (fun t ↦ |ddEstimate k σ (ζ σ t) (w t) i -
              iteratedDeriv (i.1 + 1) w t|) atTop ≤ (α i / σ ^ (k - i.1)) *
                (eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0))).toReal) ∧
          Tendsto (fun σ : ℝ ↦ (α i / σ ^ (k - i.1)) *
            (eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0))).toReal)
            atTop (𝓝 0) ∧
          Tendsto (fun σ : ℝ ↦ Filter.limsup (fun t ↦ |ddEstimate k σ (ζ σ t) (w t) i -
            iteratedDeriv (i.1 + 1) w t|) atTop) atTop (𝓝 0) := by
  obtain ⟨α, hαpos, hlimsup⟩ := dirtyDeriv_limsup_le
  refine ⟨α, hαpos, fun w ζ hζ hw htop i ↦ ?_⟩
  let M : ℝ := (eLpNormEssSup (iteratedDeriv (k + 1) w) (volume.restrict (Ici 0))).toReal
  have hle_σ : ∀ σ > 0, Filter.limsup (fun t ↦ |ddEstimate k σ (ζ σ t) (w t) i -
      iteratedDeriv (i.1 + 1) w t|) atTop ≤ (α i / σ ^ (k - i.1)) * M :=
    fun σ hσ ↦ (hlimsup hσ w (ζ σ) hw (hζ σ hσ) htop i).2.2
  have htend_bound : Tendsto (fun σ : ℝ ↦ (α i / σ ^ (k - i.1)) * M) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by omega : k - i.1 ≠ 0))).mul_const M
  have hnonneg_σ : ∀ᶠ σ : ℝ in atTop, 0 ≤ Filter.limsup (fun t ↦ |ddEstimate k σ (ζ σ t) (w t) i -
      iteratedDeriv (i.1 + 1) w t|) atTop := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ
    exact le_limsup_of_le (hlimsup hσ w (ζ σ) hw (hζ σ hσ) htop i).1 fun b hb ↦ by
      obtain ⟨T, hT⟩ := eventually_atTop.mp hb; exact (abs_nonneg _).trans (hT T le_rfl)
  exact ⟨hle_σ, htend_bound, tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds htend_bound hnonneg_σ
    (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with σ hσ; exact hle_σ σ hσ)⟩

/-- Iterated analytical derivatives of `fun x ↦ p.eval x` agree with `Polynomial.derivative^[m] p`.
-/
theorem iteratedDeriv_polynomial_eval (p : ℝ[X]) (m : ℕ) (t : ℝ) :
    iteratedDeriv m (fun x ↦ p.eval x) t = (Polynomial.derivative^[m] p).eval t := by
  induction m generalizing p with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv (fun x ↦ p.eval x) = fun x ↦ p.derivative.eval x from funext fun _ ↦ p.deriv]
    exact ih p.derivative

/-- For `p.natDegree ≤ k`, `iteratedDeriv (k + 1) (fun t ↦ p.eval t) = 0`. -/
theorem iteratedDeriv_polynomial_eval_eq_zero {p : ℝ[X]} {k : ℕ} (hp : p.natDegree ≤ k) :
    iteratedDeriv (k + 1) (fun t ↦ p.eval t) = 0 := by
  ext t; rw [iteratedDeriv_polynomial_eval,
    Polynomial.iterate_derivative_eq_zero (Nat.lt_succ_of_le hp), Polynomial.eval_zero,
    Pi.zero_apply]

/-- **Remark 5 (Exact exponential convergence on polynomial signals of degree `≤ k`)**: if
`p.natDegree ≤ k`, then for every `σ > 0` and every solution `ζ`, every derivative
estimate converges exponentially to the exact derivative of `p` with zero steady-state error. -/
theorem dirtyDeriv_polynomial_exp_decay {k : ℕ} :
    ∃ γ : Fin k → ℝ, (∀ i, 0 < γ i) ∧
      ∀ {σ : ℝ}, 0 < σ → ∃ C_σ : Fin k → ℝ, (∀ i, 0 < C_σ i) ∧
        ∀ (p : ℝ[X]), p.natDegree ≤ k → ∀ (ζ : ℝ → DirtyDerivState k),
          IsDirtyDerivSol k σ (fun t ↦ p.eval t) ζ → ∀ i : Fin k,
            (∀ t ≥ 0, |ddEstimate k σ (ζ t) (p.eval t) i -
                iteratedDeriv (i.1 + 1) (fun s ↦ p.eval s) t| ≤
              C_σ i * ‖dirtyDerivStateToLp k (ddErrorState k σ (fun s ↦ p.eval s) ζ 0)‖ *
                Real.exp (-γ i * σ * t)) ∧
            Tendsto (fun t ↦ ddEstimate k σ (ζ t) (p.eval t) i -
              iteratedDeriv (i.1 + 1) (fun s ↦ p.eval s) t) atTop (𝓝 0) := by
  obtain ⟨γ, α, hpos, hlin⟩ := dirtyDeriv_error_bound_linear
  refine ⟨γ, fun i ↦ (hpos i).1, fun {σ} hσ ↦ ?_⟩
  obtain ⟨C_σ, hCpos, hbound⟩ := hlin hσ
  refine ⟨C_σ, hCpos, fun p hp ζ hζ i ↦ ?_⟩
  have hw_deriv : ∀ m ≤ k, ∀ t ≥ 0, HasDerivAt (iteratedDeriv m (fun s ↦ p.eval s))
      (iteratedDeriv (m + 1) (fun s ↦ p.eval s) t) t := fun m _ t _ ↦ by
    rw [show iteratedDeriv m (fun s ↦ p.eval s) = fun s ↦ (Polynomial.derivative^[m] p).eval s
        from funext (iteratedDeriv_polynomial_eval p m),
      iteratedDeriv_polynomial_eval, Function.iterate_succ_apply']
    exact (Polynomial.derivative^[m] p).hasDerivAt t
  have hzero_deriv := iteratedDeriv_polynomial_eval_eq_zero hp
  have hle : ∀ t ≥ 0, |ddEstimate k σ (ζ t) (p.eval t) i -
        iteratedDeriv (i.1 + 1) (fun s ↦ p.eval s) t| ≤
      C_σ i * ‖dirtyDerivStateToLp k (ddErrorState k σ (fun s ↦ p.eval s) ζ 0)‖ *
        Real.exp (-γ i * σ * t) := fun t ht ↦ by
    have htop : eLpNormEssSup (iteratedDeriv (k + 1) (fun s ↦ p.eval s))
        (volume.restrict (Icc 0 t)) ≠ ⊤ := by
      rw [hzero_deriv, eLpNormEssSup_zero]; exact ENNReal.zero_ne_top
    simpa only [hzero_deriv, eLpNormEssSup_zero, ENNReal.toReal_zero, mul_zero, add_zero] using
      hbound (fun s ↦ p.eval s) ζ hw_deriv hζ t ht htop i
  refine ⟨hle, tendsto_zero_iff_norm_tendsto_zero.mpr ?_⟩
  have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ i * σ * t)) atTop (𝓝 0) := by
    simpa only [neg_mul] using tendsto_exp_neg_mul_zero (mul_pos (hpos i).1 hσ)
  have hrhs : Tendsto (fun t : ℝ ↦ C_σ i *
      ‖dirtyDerivStateToLp k (ddErrorState k σ (fun s ↦ p.eval s) ζ 0)‖ *
      Real.exp (-γ i * σ * t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C_σ i *
      ‖dirtyDerivStateToLp k (ddErrorState k σ (fun s ↦ p.eval s) ζ 0)‖)).mul hexp
  have hev : ∀ᶠ t in atTop, ‖ddEstimate k σ (ζ t) (p.eval t) i -
      iteratedDeriv (i.1 + 1) (fun s ↦ p.eval s) t‖ ≤ C_σ i *
      ‖dirtyDerivStateToLp k (ddErrorState k σ (fun s ↦ p.eval s) ζ 0)‖ *
      Real.exp (-γ i * σ * t) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simpa only [Real.norm_eq_abs] using hle t ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (Eventually.of_forall fun _ ↦ norm_nonneg _) hev

end Remarks

end Papers.arxiv_2403_19088

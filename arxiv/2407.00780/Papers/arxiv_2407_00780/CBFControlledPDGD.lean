module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Revati Gunjal, Syed Shadab Nayyer, Sushama
   Wagh, Navdeep Singh, "Unified Control Framework: A Novel Perspective on Constrained
   Optimization, Optimization-based Control, and Parameter Estimation", arXiv:2407.00780,
   https://arxiv.org/abs/2407.00780. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2407_00780.ControlledPDGD

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Control Barrier Function Inspired Controlled PDGD (Section 3)

Formalization under standard Lean axioms of the Control Barrier Function (CBF) inspired
Controlled Primal-Dual Gradient Dynamics (PDGD) framework from Section 3 of Gunjal, Nayyer,
Wagh, and Singh (`arXiv:2407.00780`, `2024-06-30`) on `EuclideanSpace ℝ (Fin n)` and
`EuclideanSpace ℝ (Fin m)`:

1. **Quadratic CBF invariant manifold**: `cbfResidual`, `cbfManifold`, primal feasibility
   (`mem_feasibleSet_of_mem_cbfManifold` for `0 < k`), the counterexample witness
   `not_dualOrthant_of_mem_cbfManifold` for dual nonnegativity, and the repaired coordinatewise
   sign-persistence theorem (`pos_of_continuousOn_of_ne_zero_of_pos_init`,
   `mem_dualOrthant_of_continuousOn_of_ne_zero_of_pos_init`).
2. **CBF storage function, control law, and closed-loop dynamics**: `cbfStorage`, `cbfControl`,
   `cbfDualField`, `cbfTargetField`, exact residual and storage derivatives
   (`hasDerivAt_cbfResidual`, `hasDerivAt_cbfStorage`) guarded by `∀ i, lam t i ≠ 0`,
   exponential attractivity (`cbfStorage_le_exp`, `norm_cbfResidual_le_exp`), forward invariance
   (`mem_cbfManifold_of_mem`, `mem_feasibleSet_of_mem_cbfManifold_traj`), and target-dynamics
   reduction (`pdgdPrimalField_eq_sqrt_of_mem_cbfManifold`).
3. **Logarithmic manifold remark**: `logCbfResidual`, `logCbfManifold`, `logCbfTargetField`,
   `logCbfControl`, `logCbfDualField`, `logCbfStorage`, target reduction
   (`pdgdPrimalField_eq_exp_of_mem_logCbfManifold`), multiplier comparison
   (`sqrt_lt_exp_of_mem_feasibleSet`), storage dissipation (`hasDerivAt_logCbfStorage`), and
   exponential attractivity/invariance guarded by `∀ t ∈ Ici t₀, ∀ i, 0 < lam t i`.
4. **Active non-vacuity witnesses**: explicit non-degenerate equilibrium and exponentially
   decaying trajectories verifying joint satisfiability of the quadratic and logarithmic CBF
   closed-loop hypotheses.

## Main declarations

* Quadratic CBF manifold & sign persistence: `cbfResidual`, `cbfManifold`,
  `mem_cbfManifold_iff`, `g_eq_neg_sq_div_of_mem_cbfManifold`,
  `mem_feasibleSet_of_mem_cbfManifold`, `not_dualOrthant_of_mem_cbfManifold`,
  `pos_of_continuousOn_of_ne_zero_of_pos_init`,
  `mem_dualOrthant_of_continuousOn_of_ne_zero_of_pos_init`.
* Storage, control, and closed-loop attractivity: `cbfStorage`, `cbfStorage_eq_half_sum`,
  `cbfStorage_eq_zero_iff`, `cbfControl`, `cbfDualField`, `cbfDualField_apply`,
  `hasDerivAt_cbfResidual`, `hasDerivAt_cbfStorage`, `cbfStorage_le_exp`,
  `norm_cbfResidual_le_exp`, `mem_cbfManifold_of_mem`, `mem_feasibleSet_of_mem_cbfManifold_traj`,
  `cbfTargetField`, `lam_eq_sqrt_of_mem_cbfManifold`,
  `pdgdPrimalField_eq_sqrt_of_mem_cbfManifold`.
* Logarithmic CBF manifold: `logCbfResidual`, `logCbfManifold`, `mem_logCbfManifold_iff`,
  `lam_eq_exp_of_mem_logCbfManifold`, `logCbfTargetField`,
  `pdgdPrimalField_eq_exp_of_mem_logCbfManifold`, `sqrt_lt_exp_of_mem_feasibleSet`,
  `logCbfControl`, `logCbfDualField`, `logCbfStorage`, `hasDerivAt_logCbfResidual`,
  `hasDerivAt_logCbfStorage`, `logCbfStorage_le_exp`, `norm_logCbfResidual_le_exp`,
  `mem_logCbfManifold_of_mem`.
* Non-vacuity witnesses: `cbfManifold_equilibrium_witness`,
  `cbfClosedLoop_exp_decay_witness`, `logCbfClosedLoop_exp_decay_witness`.

## Source correspondence

* `main.tex`, Section 3 (`\label{control in CBF}`,
  lines 585–672):
  - `(\ref{CBF_IM})` (lines 585, 595–600): `cbfResidual`, `cbfManifold`,
    `mem_feasibleSet_of_mem_cbfManifold`.
  - `(\ref{CBF_Control})` and `(\ref{CBF_PDGD_with_control})` (lines 600–614): `cbfStorage`,
    `cbfControl`, `cbfDualField`, `hasDerivAt_cbfResidual`, `hasDerivAt_cbfStorage`,
    `cbfStorage_le_exp`, `mem_cbfManifold_of_mem`, `cbfTargetField`.
  - Remark 5 (line 662): `logCbfResidual`, `logCbfManifold`, `logCbfTargetField`,
    `logCbfControl`, `logCbfDualField`, `logCbfStorage`, `hasDerivAt_logCbfStorage`,
    `logCbfStorage_le_exp`, `mem_logCbfManifold_of_mem`.

## Formalization Notes

* Line 585 claims that the quadratic CBF manifold `\Psi(x, \lambda) = \lambda^2 + k g(x) = 0`
  satisfies both `(\ref{dual constraints})` (`\lambda_i \ge 0`) and `(\ref{constraints condition})`
  (`g_i(x) \le 0`). While `g_i(x) \le 0` holds for `k > 0` (`mem_feasibleSet_of_mem_cbfManifold`),
  `\lambda_i^2 + k g_i(x) = 0` is invariant under `\lambda_i \mapsto -\lambda_i` and admits
  negative multipliers (`not_dualOrthant_of_mem_cbfManifold`). On any connected interval
  `Ici t₀` where `lam` is continuous, nowhere zero, and initially strictly positive, positivity
  and dual-orthant membership persist (`mem_dualOrthant_of_continuousOn_of_ne_zero_of_pos_init`).
-/

@[expose] public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2407_00780

/-! ### Section 3.1–3.2: Quadratic CBF Invariant Manifold and Sign Persistence -/

section QuadraticCBFManifold

/-- Coordinatewise quadratic CBF manifold residual
`\Psi(x, \lambda)_i = \lambda_i^2 + k g_i(x)`. -/
def cbfResidual {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ (lam i) ^ 2 + k * g x i

/-- Definitional unfolding of `cbfResidual`. -/
theorem cbfResidual_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cbfResidual g k x lam = WithLp.toLp 2 fun i ↦ (lam i) ^ 2 + k * g x i := rfl

/-- Coordinate evaluation of `cbfResidual`. -/
@[simp, grind =]
theorem cbfResidual_apply {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    cbfResidual g k x lam i = (lam i) ^ 2 + k * g x i := rfl

/-- Quadratic CBF invariant manifold `{(x, \lambda) | \lambda^2 + k g(x) = 0}`. -/
def cbfManifold {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ) :
    Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | cbfResidual g k p.1 p.2 = 0}

/-- Definitional unfolding of `cbfManifold`. -/
theorem cbfManifold_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) : cbfManifold g k = {p | cbfResidual g k p.1 p.2 = 0} := rfl

/-- Residual-vanishing characterization of `cbfManifold`. -/
theorem mem_cbfManifold_residual_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ cbfManifold g k ↔ cbfResidual g k p.1 p.2 = 0 := Iff.rfl

/-- Coordinatewise membership characterization of `cbfManifold`. -/
@[simp, grind =]
theorem mem_cbfManifold_iff {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ cbfManifold g k ↔ ∀ i, (p.2 i) ^ 2 + k * g p.1 i = 0 := by
  simp [cbfManifold_def, PiLp.ext_iff, cbfResidual_apply]

/-- Coordinatewise constraint identity on `cbfManifold` for nonzero `k`:
`g_i(x) = -\lambda_i^2 / k`. -/
theorem g_eq_neg_sq_div_of_mem_cbfManifold {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hk : k ≠ 0) (hmem : (x, lam) ∈ cbfManifold g k) (i : Fin m) :
    g x i = -((lam i) ^ 2 / k) := by
  have hi := (mem_cbfManifold_iff g k (x, lam)).mp hmem i
  field_simp [hk]
  linarith

/-- On `cbfManifold g k` with `0 < k`, the primal state belongs to `feasibleSet g`. -/
theorem mem_feasibleSet_of_mem_cbfManifold {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (hmem : (x, lam) ∈ cbfManifold g k) :
    x ∈ feasibleSet g := by
  intro i
  rw [g_eq_neg_sq_div_of_mem_cbfManifold hk.ne' hmem i]
  exact neg_nonpos.mpr (div_nonneg (sq_nonneg _) hk.le)

/-- Counterexample witness showing that membership in `cbfManifold g k` (even with `0 < k` and
smooth affine constraints) does not imply `lam ∈ dualOrthant m`: at `n = 1, m = 1, k = 1`,
`g(x) = x - 1`, `x = 0`, and `\lambda = -1`, we have `(x, \lambda) ∈ cbfManifold g k` and
`x ∈ feasibleSet g`, yet `\lambda ∉ dualOrthant 1`. -/
theorem not_dualOrthant_of_mem_cbfManifold :
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ z - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let k : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 1) := 0
    let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    0 < k ∧ ContDiff ℝ 2 g ∧ g x = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) ∧
      (x, lam) ∈ cbfManifold g k ∧ x ∈ feasibleSet g ∧ lam ∉ dualOrthant 1 := by
  intro g k x lam
  have hgx : g x = WithLp.toLp 2 (fun _ ↦ (-1 : ℝ)) := by
    ext i
    simp [g, x]
  have hmem : (x, lam) ∈ cbfManifold g k := by
    rw [mem_cbfManifold_iff]
    intro i
    simp [hgx, k, lam]
  have hnot : lam ∉ dualOrthant 1 := by
    intro h
    have h0 : 0 ≤ lam 0 := h 0
    simp only [lam] at h0
    norm_num at h0
  exact ⟨one_pos, contDiff_id.sub contDiff_const, hgx, hmem,
    mem_feasibleSet_of_mem_cbfManifold one_pos hmem, hnot⟩

/-- Sign persistence for continuous nowhere-vanishing dual trajectories on `Ici t₀`: if
`\lambda_i(t₀) > 0` and `\lambda_i(s) ≠ 0` on `Ici t₀`, then `\lambda_i(t) > 0` on `Ici t₀`. -/
theorem pos_of_continuousOn_of_ne_zero_of_pos_init {m : ℕ}
    {lam : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (hcont : ContinuousOn lam (Ici t₀))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0)
    (hinit : ∀ i, 0 < lam t₀ i) :
    ∀ t ∈ Ici t₀, ∀ i, 0 < lam t i := by
  intro t ht i
  by_contra hle
  have hlt : lam t i < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne t ht i)
  have hcoord : ContinuousOn (fun s ↦ lam s i) (Icc t₀ t) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hzero : (0 : ℝ) ∈ Icc (lam t i) (lam t₀ i) := ⟨hlt.le, (hinit i).le⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hcoord hzero
  exact hne s hs.1 i hs0

/-- Dual-orthant persistence for continuous nowhere-vanishing dual trajectories with strictly
positive initial multipliers on `Ici t₀`. -/
theorem mem_dualOrthant_of_continuousOn_of_ne_zero_of_pos_init {m : ℕ}
    {lam : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (hcont : ContinuousOn lam (Ici t₀))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0)
    (hinit : ∀ i, 0 < lam t₀ i) :
    ∀ t ∈ Ici t₀, lam t ∈ dualOrthant m :=
  fun t ht i ↦ (pos_of_continuousOn_of_ne_zero_of_pos_init hcont hne hinit t ht i).le

/-- Negative-branch sign persistence for continuous nowhere-vanishing dual trajectories on
`Ici t₀`: if `\lambda_i(t₀) < 0` and `\lambda_i(s) ≠ 0` on `Ici t₀`, then `\lambda_i(t) < 0`
on `Ici t₀`. -/
theorem neg_of_continuousOn_of_ne_zero_of_neg_init {m : ℕ}
    {lam : ℝ → EuclideanSpace ℝ (Fin m)} {t₀ : ℝ}
    (hcont : ContinuousOn lam (Ici t₀))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0)
    (hinit : ∀ i, lam t₀ i < 0) :
    ∀ t ∈ Ici t₀, ∀ i, lam t i < 0 := by
  intro t ht i
  by_contra hge
  have hgt : 0 < lam t i := lt_of_le_of_ne (not_lt.mp hge) (hne t ht i).symm
  have hcoord : ContinuousOn (fun s ↦ lam s i) (Icc t₀ t) :=
    (EuclideanSpace.proj i).continuous.comp_continuousOn (hcont.mono Icc_subset_Ici_self)
  have hzero : (0 : ℝ) ∈ Icc (lam t₀ i) (lam t i) := ⟨(hinit i).le, hgt.le⟩
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc ht hcoord hzero
  exact hne s hs.1 i hs0

end QuadraticCBFManifold

/-! ### Section 3.2 (cont.): CBF Storage, Control Law, Closed-Loop Attractivity, and Target -/

section CBFControlAndDynamics

/-- Quadratic CBF manifold storage function `S(x, \lambda) = (1 / 2) ‖\lambda^2 + k g(x)‖^2`. -/
noncomputable def cbfStorage {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖cbfResidual g k x lam‖ ^ 2

/-- Definitional unfolding of `cbfStorage`. -/
theorem cbfStorage_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cbfStorage g k x lam = (1 / 2 : ℝ) * ‖cbfResidual g k x lam‖ ^ 2 := rfl

/-- Coordinate-sum expansion of `cbfStorage`. -/
theorem cbfStorage_eq_half_sum {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cbfStorage g k x lam = (1 / 2 : ℝ) * ∑ i : Fin m, ((lam i) ^ 2 + k * g x i) ^ 2 := by
  rw [cbfStorage_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.inner_apply, cbfResidual_apply]
  ring

/-- Nonnegativity of `cbfStorage`. -/
theorem cbfStorage_nonneg {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    0 ≤ cbfStorage g k x lam := by
  rw [cbfStorage_def]
  positivity

/-- `cbfStorage` vanishes precisely on `cbfManifold`. -/
@[simp, grind =]
theorem cbfStorage_eq_zero_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cbfStorage g k x lam = 0 ↔ (x, lam) ∈ cbfManifold g k := by
  simp [cbfStorage_def, cbfManifold_def]

/-- CBF-inspired dual feedback control law:
`u_i = -g_i(x) - (1 / (2 \lambda_i)) (k (Dg(x) ẋ)_i + (\alpha / 2) (\lambda_i^2 + k g_i(x)))`. -/
noncomputable def cbfControl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    -g x i - (1 / (2 * lam i)) *
      (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) + (α / 2) * ((lam i) ^ 2 + k * g x i))

/-- Definitional unfolding of `cbfControl`. -/
theorem cbfControl_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cbfControl f g k α x lam = WithLp.toLp 2 fun i ↦
      -g x i - (1 / (2 * lam i)) *
        (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
          (α / 2) * ((lam i) ^ 2 + k * g x i)) := rfl

/-- Coordinate evaluation of `cbfControl`. -/
@[simp, grind =]
theorem cbfControl_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    cbfControl f g k α x lam i =
      -g x i - (1 / (2 * lam i)) *
        (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
          (α / 2) * ((lam i) ^ 2 + k * g x i)) := rfl

/-- Closed-loop CBF-controlled dual vector field `g(x) + cbfControl f g k α x lam`. -/
noncomputable def cbfDualField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  g x + cbfControl f g k α x lam

/-- Definitional unfolding of `cbfDualField`. -/
theorem cbfDualField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    cbfDualField f g k α x lam = g x + cbfControl f g k α x lam := rfl

/-- Coordinate form of the closed-loop CBF-controlled dual drift. -/
@[simp, grind =]
theorem cbfDualField_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    cbfDualField f g k α x lam i =
      -(1 / (2 * lam i)) *
        (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
          (α / 2) * ((lam i) ^ 2 + k * g x i)) := by
  rw [cbfDualField_def, PiLp.add_apply, cbfControl_apply]
  ring

/-- Cleared-denominator identity for `cbfDualField` when `\lambda_i ≠ 0`. -/
theorem two_mul_lam_mul_cbfDualField_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)} {i : Fin m}
    (hne : lam i ≠ 0) :
    2 * lam i * cbfDualField f g k α x lam i =
      -(k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
        (α / 2) * ((lam i) ^ 2 + k * g x i)) := by
  rw [cbfDualField_apply]
  field_simp [hne]

private lemma hasDerivAt_coord {m : ℕ} {v : ℝ → EuclideanSpace ℝ (Fin m)}
    {v' : EuclideanSpace ℝ (Fin m)} {t : ℝ} (hv : HasDerivAt v v' t) (i : Fin m) :
    HasDerivAt (fun s ↦ v s i) (v' i) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t hv

private lemma hasDerivAt_toLp {m : ℕ} {f : ℝ → Fin m → ℝ} {f' : Fin m → ℝ} {t : ℝ}
    (hf : ∀ i, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 (f s)) (WithLp.toLp 2 f') t :=
  (EuclideanSpace.equiv (Fin m) ℝ).symm.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.mpr hf)

/-- Exact time derivative of `cbfResidual g k (x s) (lam s)` along closed-loop trajectories
where `\lambda_i(t) ≠ 0` for all `i`. -/
theorem hasDerivAt_cbfResidual {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t)
    (hlam : HasDerivAt lam (cbfDualField f g k α (x t) (lam t)) t)
    (hg : DifferentiableAt ℝ g (x t))
    (hne : ∀ i, lam t i ≠ 0) :
    HasDerivAt (fun s ↦ cbfResidual g k (x s) (lam s))
      (-(α / 2) • cbfResidual g k (x t) (lam t)) t := by
  have hcoord : ∀ i : Fin m, HasDerivAt (fun s ↦ (lam s i) ^ 2 + k * g (x s) i)
      (-(α / 2) * cbfResidual g k (x t) (lam t) i) t := fun i ↦ by
    have hlam_i := hasDerivAt_coord hlam i
    have hg_x : HasDerivAt (fun s ↦ g (x s))
        ((fderiv ℝ g (x t)) (pdgdPrimalField f g (x t) (lam t))) t :=
      hg.hasFDerivAt.comp_hasDerivAt t hx
    have hg_i := hasDerivAt_coord hg_x i
    have hpow : HasDerivAt (fun s ↦ (lam s i) ^ 2)
        (2 * lam t i * cbfDualField f g k α (x t) (lam t) i) t := by
      simp_rw [pow_two]
      exact (hlam_i.mul hlam_i).congr_deriv (by ring)
    refine (hpow.add (hg_i.const_mul k)).congr_deriv ?_
    rw [two_mul_lam_mul_cbfDualField_apply f g k α (hne i), cbfResidual_apply]
    ring
  refine (hasDerivAt_toLp (f := fun s i ↦ (lam s i) ^ 2 + k * g (x s) i) hcoord).congr_deriv ?_
  ext i
  simp [PiLp.smul_apply]

/-- Storage derivative along closed-loop CBF-controlled PDGD trajectories where `\lambda_i(t) ≠ 0`:
`d/dt S(x(t), \lambda(t)) = -\alpha S(x(t), \lambda(t))`. -/
theorem hasDerivAt_cbfStorage {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t)
    (hlam : HasDerivAt lam (cbfDualField f g k α (x t) (lam t)) t)
    (hg : DifferentiableAt ℝ g (x t))
    (hne : ∀ i, lam t i ≠ 0) :
    HasDerivAt (fun s ↦ cbfStorage g k (x s) (lam s))
      (-α * cbfStorage g k (x t) (lam t)) t := by
  have hres := hasDerivAt_cbfResidual hx hlam hg hne
  refine ((hres.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [cbfStorage_def, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Exponential attractivity of `cbfManifold` along closed-loop trajectories on `Ici t₀` where
`\lambda` remains componentwise nonzero. -/
theorem cbfStorage_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (cbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    cbfStorage g k (x t) (lam t) ≤ cbfStorage g k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) := by
  let V : ℝ → ℝ := fun s ↦ cbfStorage g k (x s) (lam s)
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V (-α * V s) s :=
    fun s hs ↦ hasDerivAt_cbfStorage (hx s hs) (hlam s hs) (hg s hs) (hne s hs)
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) (fun _ _ ↦ le_rfl) ht

/-- Norm-level exponential decay of `‖cbfResidual g k (x t) (lam t)‖` along closed-loop
trajectories on `Ici t₀` where `\lambda` remains componentwise nonzero. -/
theorem norm_cbfResidual_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (cbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    ‖cbfResidual g k (x t) (lam t)‖ ≤
      ‖cbfResidual g k (x t₀) (lam t₀)‖ * Real.exp (-(α / 2) * (t - t₀)) := by
  have hS := cbfStorage_le_exp ht hx hlam hg hne
  simp only [cbfStorage_def] at hS
  have hsq : ‖cbfResidual g k (x t) (lam t)‖ ^ 2 ≤
      (‖cbfResidual g k (x t₀) (lam t₀)‖ * Real.exp (-(α / 2) * (t - t₀))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(α / 2) * (t - t₀)) = -α * (t - t₀) by push_cast; ring]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact forward invariance of `cbfManifold g k` along closed-loop trajectories on `Ici t₀` where
`\lambda` remains componentwise nonzero. -/
theorem mem_cbfManifold_of_mem {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hinit : (x t₀, lam t₀) ∈ cbfManifold g k)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (cbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    (x t, lam t) ∈ cbfManifold g k := by
  have hS := cbfStorage_le_exp ht hx hlam hg hne
  rw [(cbfStorage_eq_zero_iff g k (x t₀) (lam t₀)).mpr hinit, zero_mul] at hS
  exact (cbfStorage_eq_zero_iff g k (x t) (lam t)).mp
    (le_antisymm hS (cbfStorage_nonneg g k (x t) (lam t)))

/-- Forward invariance of primal feasibility `feasibleSet g` on `cbfManifold g k` when `0 < k` and
`\lambda` remains componentwise nonzero. -/
theorem mem_feasibleSet_of_mem_cbfManifold_traj {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hk : 0 < k) (ht : t₀ ≤ t) (hinit : (x t₀, lam t₀) ∈ cbfManifold g k)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (cbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    x t ∈ feasibleSet g :=
  mem_feasibleSet_of_mem_cbfManifold hk (mem_cbfManifold_of_mem ht hinit hx hlam hg hne)

/-- Combined dual sign persistence and orthant membership along closed-loop CBF-controlled
trajectories with strictly positive initial multipliers and no zero crossings on `Ici t₀`. -/
theorem pos_and_mem_dualOrthant_cbf_of_pos_init {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (cbfDualField f g k α (x s) (lam s)) s)
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0)
    (hinit : ∀ i, 0 < lam t₀ i) :
    (∀ i, 0 < lam t i) ∧ lam t ∈ dualOrthant m := by
  have hcont : ContinuousOn lam (Ici t₀) :=
    fun s hs ↦ (hlam s hs).continuousAt.continuousWithinAt
  have hpos := pos_of_continuousOn_of_ne_zero_of_pos_init hcont hne hinit t ht
  exact ⟨hpos, fun i ↦ (hpos i).le⟩

/-- Target primal vector field on the positive branch of `cbfManifold`:
`-\nabla f(x) - (Dg(x))† \sqrt{-k g(x)}`. -/
noncomputable def cbfTargetField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -gradient f x -
    (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.sqrt (-k * g x i))

/-- Definitional unfolding of `cbfTargetField`. -/
theorem cbfTargetField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    cbfTargetField f g k x =
      -gradient f x -
        (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.sqrt (-k * g x i)) := rfl

/-- On `cbfManifold g k`, nonnegative multipliers satisfy `\lambda_i = \sqrt{-k g_i(x)}`. -/
theorem lam_eq_sqrt_of_mem_cbfManifold {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ cbfManifold g k) {i : Fin m} (hnonneg : 0 ≤ lam i) :
    lam i = Real.sqrt (-k * g x i) := by
  have hi := (mem_cbfManifold_iff g k (x, lam)).mp hmem i
  have hneg : -k * g x i = (lam i) ^ 2 := by linarith
  rw [hneg, Real.sqrt_sq hnonneg]

/-- On `cbfManifold g k`, nonpositive multipliers satisfy `\lambda_i = -\sqrt{-k g_i(x)}`. -/
theorem lam_eq_neg_sqrt_of_mem_cbfManifold {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ cbfManifold g k) {i : Fin m} (hnonpos : lam i ≤ 0) :
    lam i = -Real.sqrt (-k * g x i) := by
  have hi := (mem_cbfManifold_iff g k (x, lam)).mp hmem i
  have hneg : -k * g x i = (-lam i) ^ 2 := by linarith
  rw [hneg, Real.sqrt_sq (neg_nonneg.mpr hnonpos), neg_neg]

/-- On the nonnegative branch of `cbfManifold g k`, `pdgdPrimalField` coincides with
`cbfTargetField`. -/
theorem pdgdPrimalField_eq_sqrt_of_mem_cbfManifold_of_nonneg {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ cbfManifold g k) (hdual : lam ∈ dualOrthant m) :
    pdgdPrimalField f g x lam =
      -gradient f x -
        (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.sqrt (-k * g x i)) := by
  have hlam : lam = WithLp.toLp 2 fun i ↦ Real.sqrt (-k * g x i) := by
    ext i
    exact lam_eq_sqrt_of_mem_cbfManifold hmem (hdual i)
  rw [pdgdPrimalField_def, hlam]

/-- On the positive branch `0 < \lambda_i` of `cbfManifold g k`, `pdgdPrimalField` reduces to
`-\nabla f(x) - (Dg(x))† \sqrt{-k g(x)}`. -/
theorem pdgdPrimalField_eq_sqrt_of_mem_cbfManifold {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ cbfManifold g k) (hpos : ∀ i, 0 < lam i) :
    pdgdPrimalField f g x lam =
      -gradient f x -
        (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.sqrt (-k * g x i)) :=
  pdgdPrimalField_eq_sqrt_of_mem_cbfManifold_of_nonneg f g k hmem (fun i ↦ (hpos i).le)

/-- Along any positive-multiplier manifold trajectory on `Ici t₀`, `x` evolves under
`cbfTargetField`. -/
theorem hasDerivAt_cbfTargetField_of_mem {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hinit : (x t₀, lam t₀) ∈ cbfManifold g k) (hpos₀ : ∀ i, 0 < lam t₀ i)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (cbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    HasDerivAt x (cbfTargetField f g k (x t)) t := by
  have hmem := mem_cbfManifold_of_mem ht hinit hx hlam hg hne
  have hpos := (pos_and_mem_dualOrthant_cbf_of_pos_init ht hlam hne hpos₀).1
  rw [cbfTargetField_def, ← pdgdPrimalField_eq_sqrt_of_mem_cbfManifold f g k hmem hpos]
  exact hx t ht

end CBFControlAndDynamics

/-! ### Section 3.3 (Remark 5): Logarithmic CBF Invariant Manifold -/

section LogarithmicCBFManifold

/-- Coordinatewise logarithmic CBF manifold residual
`\Psi_{\log}(x, \lambda)_i = \log(\lambda_i) + k g_i(x)`. -/
noncomputable def logCbfResidual {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦ Real.log (lam i) + k * g x i

/-- Definitional unfolding of `logCbfResidual`. -/
theorem logCbfResidual_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    logCbfResidual g k x lam = WithLp.toLp 2 fun i ↦ Real.log (lam i) + k * g x i := rfl

/-- Coordinate evaluation of `logCbfResidual`. -/
@[simp, grind =]
theorem logCbfResidual_apply {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    logCbfResidual g k x lam i = Real.log (lam i) + k * g x i := rfl

/-- Logarithmic CBF invariant manifold
`{(x, \lambda) | (\forall i, 0 < \lambda_i) \land \log(\lambda) + k g(x) = 0}`. -/
def logCbfManifold {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :=
  {p | (∀ i, 0 < p.2 i) ∧ logCbfResidual g k p.1 p.2 = 0}

/-- Definitional unfolding of `logCbfManifold`. -/
theorem logCbfManifold_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) :
    logCbfManifold g k = {p | (∀ i, 0 < p.2 i) ∧ logCbfResidual g k p.1 p.2 = 0} := rfl

/-- Coordinatewise membership characterization of `logCbfManifold`. -/
@[simp, grind =]
theorem mem_logCbfManifold_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    p ∈ logCbfManifold g k ↔
      (∀ i, 0 < p.2 i) ∧ ∀ i, Real.log (p.2 i) + k * g p.1 i = 0 := by
  simp [logCbfManifold_def, PiLp.ext_iff, logCbfResidual_apply]

/-- On `logCbfManifold g k`, each dual coordinate equals `\exp(-k g_i(x))`. -/
theorem lam_eq_exp_of_mem_logCbfManifold {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ logCbfManifold g k) (i : Fin m) :
    lam i = Real.exp (-k * g x i) := by
  obtain ⟨hpos, hres⟩ := (mem_logCbfManifold_iff g k (x, lam)).mp hmem
  have hlog : Real.log (lam i) = -k * g x i := by linarith [hres i]
  rw [← hlog, Real.exp_log (hpos i)]

/-- Exponential characterization of `logCbfManifold`: `(x, \lambda) ∈ logCbfManifold g k` iff
`\lambda_i = \exp(-k g_i(x))` for all `i`. -/
theorem mem_logCbfManifold_iff_eq_exp {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    (x, lam) ∈ logCbfManifold g k ↔ ∀ i, lam i = Real.exp (-k * g x i) := by
  refine ⟨fun hmem i ↦ lam_eq_exp_of_mem_logCbfManifold hmem i, fun hexp ↦ ?_⟩
  rw [mem_logCbfManifold_iff]
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [hexp i]
    exact Real.exp_pos _
  · rw [hexp i, Real.log_exp]
    ring

/-- Target primal vector field on the logarithmic CBF manifold:
`-\nabla f(x) - (Dg(x))† \exp(-k g(x))`. -/
noncomputable def logCbfTargetField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  -gradient f x -
    (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.exp (-k * g x i))

/-- Definitional unfolding of `logCbfTargetField`. -/
theorem logCbfTargetField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    logCbfTargetField f g k x =
      -gradient f x -
        (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.exp (-k * g x i)) := rfl

/-- On `logCbfManifold g k`, `pdgdPrimalField` reduces to
`-\nabla f(x) - (Dg(x))† \exp(-k g(x))`. -/
theorem pdgdPrimalField_eq_exp_of_mem_logCbfManifold {n m : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hmem : (x, lam) ∈ logCbfManifold g k) :
    pdgdPrimalField f g x lam =
      -gradient f x -
        (fderiv ℝ g x).adjoint (WithLp.toLp 2 fun i ↦ Real.exp (-k * g x i)) := by
  have hlam : lam = WithLp.toLp 2 fun i ↦ Real.exp (-k * g x i) := by
    ext i
    exact lam_eq_exp_of_mem_logCbfManifold hmem i
  rw [pdgdPrimalField_def, hlam]

/-- On `feasibleSet g` with `0 < k`, the logarithmic manifold dual multiplier satisfies
`1 ≤ \exp(-k g_i(x))` and therefore never vanishes as constraints approach activity
(`g_i(x) → 0`). -/
theorem one_le_exp_of_mem_feasibleSet {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 < k) (hx : x ∈ feasibleSet g) (i : Fin m) :
    1 ≤ Real.exp (-k * g x i) := by
  rw [Real.one_le_exp_iff]
  nlinarith [hx i]

/-- On `feasibleSet g` with `0 < k`, the quadratic CBF multiplier is strictly smaller than the
logarithmic CBF multiplier: `\sqrt{-k g_i(x)} < \exp(-k g_i(x))`. -/
theorem sqrt_lt_exp_of_mem_feasibleSet {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hk : 0 < k) (hx : x ∈ feasibleSet g) (i : Fin m) :
    Real.sqrt (-k * g x i) < Real.exp (-k * g x i) := by
  set u : ℝ := -k * g x i
  have hu : 0 ≤ u := by nlinarith [hx i]
  have hexp : u + 1 ≤ Real.exp u := Real.add_one_le_exp u
  have hsq : u < (Real.exp u) ^ 2 := by nlinarith
  exact (Real.sqrt_lt' (Real.exp_pos u)).mpr hsq

/-- Logarithmic CBF dual control law:
`u_i = -g_i(x) - \lambda_i (k (Dg(x) ẋ)_i + (\alpha / 2) (\log(\lambda_i) + k g_i(x)))`. -/
noncomputable def logCbfControl {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 fun i ↦
    -g x i - lam i *
      (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
        (α / 2) * (Real.log (lam i) + k * g x i))

/-- Definitional unfolding of `logCbfControl`. -/
theorem logCbfControl_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    logCbfControl f g k α x lam = WithLp.toLp 2 fun i ↦
      -g x i - lam i *
        (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
          (α / 2) * (Real.log (lam i) + k * g x i)) := rfl

/-- Coordinate evaluation of `logCbfControl`. -/
@[simp, grind =]
theorem logCbfControl_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    logCbfControl f g k α x lam i =
      -g x i - lam i *
        (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
          (α / 2) * (Real.log (lam i) + k * g x i)) := rfl

/-- Closed-loop logarithmic CBF dual vector field `g(x) + logCbfControl f g k α x lam`. -/
noncomputable def logCbfDualField {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin m) :=
  g x + logCbfControl f g k α x lam

/-- Definitional unfolding of `logCbfDualField`. -/
theorem logCbfDualField_def {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    logCbfDualField f g k α x lam = g x + logCbfControl f g k α x lam := rfl

/-- Coordinate evaluation of `logCbfDualField`. -/
@[simp, grind =]
theorem logCbfDualField_apply {n m : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k α : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    logCbfDualField f g k α x lam i =
      -lam i *
        (k * ((fderiv ℝ g x) (pdgdPrimalField f g x lam) i) +
          (α / 2) * (Real.log (lam i) + k * g x i)) := by
  rw [logCbfDualField_def, PiLp.add_apply, logCbfControl_apply]
  ring

/-- Logarithmic CBF manifold storage function
`S_{\log}(x, \lambda) = (1 / 2) ‖\log(\lambda) + k g(x)‖^2`. -/
noncomputable def logCbfStorage {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (1 / 2 : ℝ) * ‖logCbfResidual g k x lam‖ ^ 2

/-- Definitional unfolding of `logCbfStorage`. -/
theorem logCbfStorage_def {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    logCbfStorage g k x lam = (1 / 2 : ℝ) * ‖logCbfResidual g k x lam‖ ^ 2 := rfl

/-- Coordinate-sum expansion of `logCbfStorage`. -/
theorem logCbfStorage_eq_half_sum {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    logCbfStorage g k x lam =
      (1 / 2 : ℝ) * ∑ i : Fin m, (Real.log (lam i) + k * g x i) ^ 2 := by
  rw [logCbfStorage_def, ← real_inner_self_eq_norm_sq, PiLp.inner_apply]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.inner_apply, logCbfResidual_apply]
  ring

/-- Nonnegativity of `logCbfStorage`. -/
theorem logCbfStorage_nonneg {n m : ℕ} (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (k : ℝ) (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    0 ≤ logCbfStorage g k x lam := by
  rw [logCbfStorage_def]
  positivity

/-- `logCbfStorage` vanishes iff `logCbfResidual` vanishes. -/
@[simp, grind =]
theorem logCbfStorage_eq_zero_iff {n m : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (k : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (lam : EuclideanSpace ℝ (Fin m)) :
    logCbfStorage g k x lam = 0 ↔ logCbfResidual g k x lam = 0 := by
  simp [logCbfStorage_def]

/-- Under componentwise positivity `∀ i, 0 < \lambda_i`, `logCbfStorage` vanishes precisely on
`logCbfManifold`. -/
theorem logCbfStorage_eq_zero_iff_mem_logCbfManifold {n m : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {lam : EuclideanSpace ℝ (Fin m)}
    (hpos : ∀ i, 0 < lam i) :
    logCbfStorage g k x lam = 0 ↔ (x, lam) ∈ logCbfManifold g k := by
  rw [logCbfStorage_eq_zero_iff, logCbfManifold_def]
  exact ⟨fun h ↦ ⟨hpos, h⟩, fun h ↦ h.2⟩

/-- Exact time derivative of `logCbfResidual g k (x s) (lam s)` along closed-loop trajectories
under componentwise positivity `∀ i, 0 < \lambda_i(t)`. -/
theorem hasDerivAt_logCbfResidual {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t)
    (hlam : HasDerivAt lam (logCbfDualField f g k α (x t) (lam t)) t)
    (hg : DifferentiableAt ℝ g (x t))
    (hpos : ∀ i, 0 < lam t i) :
    HasDerivAt (fun s ↦ logCbfResidual g k (x s) (lam s))
      (-(α / 2) • logCbfResidual g k (x t) (lam t)) t := by
  have hcoord : ∀ i : Fin m, HasDerivAt (fun s ↦ Real.log (lam s i) + k * g (x s) i)
      (-(α / 2) * logCbfResidual g k (x t) (lam t) i) t := fun i ↦ by
    have hlam_i := hasDerivAt_coord hlam i
    have hlog_i : HasDerivAt (fun s ↦ Real.log (lam s i))
        (logCbfDualField f g k α (x t) (lam t) i / lam t i) t :=
      hlam_i.log (hpos i).ne'
    have hg_x : HasDerivAt (fun s ↦ g (x s))
        ((fderiv ℝ g (x t)) (pdgdPrimalField f g (x t) (lam t))) t :=
      hg.hasFDerivAt.comp_hasDerivAt t hx
    have hg_i := hasDerivAt_coord hg_x i
    refine (hlog_i.add (hg_i.const_mul k)).congr_deriv ?_
    rw [logCbfDualField_apply, logCbfResidual_apply]
    have hne_i : lam t i ≠ 0 := (hpos i).ne'
    field_simp [hne_i]
    ring
  refine (hasDerivAt_toLp (f := fun s i ↦ Real.log (lam s i) + k * g (x s) i)
    hcoord).congr_deriv ?_
  ext i
  simp [PiLp.smul_apply]

/-- Storage derivative along closed-loop logarithmic CBF trajectories under `∀ i, 0 < \lambda_i(t)`:
`d/dt S_{\log}(x(t), \lambda(t)) = -\alpha S_{\log}(x(t), \lambda(t))`. -/
theorem hasDerivAt_logCbfStorage {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)}
    (hx : HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t)
    (hlam : HasDerivAt lam (logCbfDualField f g k α (x t) (lam t)) t)
    (hg : DifferentiableAt ℝ g (x t))
    (hpos : ∀ i, 0 < lam t i) :
    HasDerivAt (fun s ↦ logCbfStorage g k (x s) (lam s))
      (-α * logCbfStorage g k (x t) (lam t)) t := by
  have hres := hasDerivAt_logCbfResidual hx hlam hg hpos
  refine ((hres.norm_sq).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  rw [logCbfStorage_def, inner_smul_right, real_inner_self_eq_norm_sq]
  ring

/-- Exponential attractivity of `logCbfManifold` along closed-loop trajectories on `Ici t₀` with
`∀ s ∈ Ici t₀, ∀ i, 0 < \lambda_i(s)`. -/
theorem logCbfStorage_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (logCbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hpos : ∀ s ∈ Ici t₀, ∀ i, 0 < lam s i) :
    logCbfStorage g k (x t) (lam t) ≤
      logCbfStorage g k (x t₀) (lam t₀) * Real.exp (-α * (t - t₀)) := by
  let V : ℝ → ℝ := fun s ↦ logCbfStorage g k (x s) (lam s)
  have hVd : ∀ s ∈ Ici t₀, HasDerivAt V (-α * V s) s :=
    fun s hs ↦ hasDerivAt_logCbfStorage (hx s hs) (hlam s hs) (hg s hs) (hpos s hs)
  exact ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul
    (fun s hs ↦ (hVd s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hVd s hs).hasDerivWithinAt) (fun _ _ ↦ le_rfl) ht

/-- Norm-level exponential decay of `‖logCbfResidual g k (x t) (lam t)‖` along closed-loop
trajectories on `Ici t₀` with `∀ s ∈ Ici t₀, ∀ i, 0 < \lambda_i(s)`. -/
theorem norm_logCbfResidual_le_exp {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (logCbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hpos : ∀ s ∈ Ici t₀, ∀ i, 0 < lam s i) :
    ‖logCbfResidual g k (x t) (lam t)‖ ≤
      ‖logCbfResidual g k (x t₀) (lam t₀)‖ * Real.exp (-(α / 2) * (t - t₀)) := by
  have hS := logCbfStorage_le_exp ht hx hlam hg hpos
  simp only [logCbfStorage_def] at hS
  have hsq : ‖logCbfResidual g k (x t) (lam t)‖ ^ 2 ≤
      (‖logCbfResidual g k (x t₀) (lam t₀)‖ * Real.exp (-(α / 2) * (t - t₀))) ^ 2 := by
    rw [mul_pow, ← Real.exp_nat_mul,
      show ((2 : ℕ) : ℝ) * (-(α / 2) * (t - t₀)) = -α * (t - t₀) by push_cast; ring]
    linarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Exact forward invariance of `logCbfManifold g k` along positive-multiplier closed-loop
trajectories on `Ici t₀`, together with target-field primal evolution. -/
theorem mem_logCbfManifold_of_mem {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hinit : (x t₀, lam t₀) ∈ logCbfManifold g k)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (logCbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hpos : ∀ s ∈ Ici t₀, ∀ i, 0 < lam s i) :
    (x t, lam t) ∈ logCbfManifold g k ∧ HasDerivAt x (logCbfTargetField f g k (x t)) t := by
  have hS := logCbfStorage_le_exp ht hx hlam hg hpos
  rw [(logCbfStorage_eq_zero_iff_mem_logCbfManifold (hpos t₀ le_rfl)).mpr hinit, zero_mul] at hS
  have hzero : logCbfStorage g k (x t) (lam t) = 0 :=
    le_antisymm hS (logCbfStorage_nonneg g k (x t) (lam t))
  have hmem : (x t, lam t) ∈ logCbfManifold g k :=
    (logCbfStorage_eq_zero_iff_mem_logCbfManifold (hpos t ht)).mp hzero
  refine ⟨hmem, ?_⟩
  rw [logCbfTargetField_def, ← pdgdPrimalField_eq_exp_of_mem_logCbfManifold f g k hmem]
  exact hx t ht

/-- Version of `mem_logCbfManifold_of_mem` assuming only that `\lambda` remains nowhere zero on
`Ici t₀`; strict positivity on `Ici t₀` then follows by continuity from `(x t₀, lam t₀)`. -/
theorem mem_logCbfManifold_of_mem_of_ne_zero {n m : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {k α t₀ t : ℝ}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {lam : ℝ → EuclideanSpace ℝ (Fin m)} (ht : t₀ ≤ t)
    (hinit : (x t₀, lam t₀) ∈ logCbfManifold g k)
    (hx : ∀ s ∈ Ici t₀, HasDerivAt x (pdgdPrimalField f g (x s) (lam s)) s)
    (hlam : ∀ s ∈ Ici t₀, HasDerivAt lam (logCbfDualField f g k α (x s) (lam s)) s)
    (hg : ∀ s ∈ Ici t₀, DifferentiableAt ℝ g (x s))
    (hne : ∀ s ∈ Ici t₀, ∀ i, lam s i ≠ 0) :
    (x t, lam t) ∈ logCbfManifold g k ∧ HasDerivAt x (logCbfTargetField f g k (x t)) t := by
  have hcont : ContinuousOn lam (Ici t₀) :=
    fun s hs ↦ (hlam s hs).continuousAt.continuousWithinAt
  have hpos₀ : ∀ i, 0 < lam t₀ i := ((mem_logCbfManifold_iff g k (x t₀, lam t₀)).mp hinit).1
  have hpos := pos_of_continuousOn_of_ne_zero_of_pos_init hcont hne hpos₀
  exact mem_logCbfManifold_of_mem ht hinit hx hlam hg hpos

end LogarithmicCBFManifold

/-! ### Active Non-Vacuity Witnesses -/

section NonVacuityWitnesses

private lemma hasGradientAt_half_norm_sq_cbf (x : EuclideanSpace ℝ (Fin 1)) :
    HasGradientAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (1 / 2 : ℝ)
  convert h using 1
  ext v
  simp [innerSL_apply_apply, InnerProductSpace.toDual_apply_apply]

private lemma strongConvexOn_half_norm_sq_cbf :
    StrongConvexOn Set.univ (1 : ℝ)
      (fun z : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) := by
  rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ
    (fun z _ ↦ hasGradientAt_half_norm_sq_cbf z)]
  intro x _ y _
  simp only [real_inner_self_eq_norm_sq, one_mul, le_rfl]

/-- Equilibrium witness on the positive branch of `cbfManifold g k`: for `f x = (1 / 2) ‖x‖^2`,
`g x = x - 1`, `k = 1 / 2`, `x = -1`, and `\lambda = 1`, we have `(x, \lambda) ∈ cbfManifold g k`,
`x ∈ feasibleSet g`, `\lambda ∈ dualOrthant 1`, and both closed-loop vector fields vanish. -/
theorem cbfManifold_equilibrium_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun z ↦ z - WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let k : ℝ := 1 / 2
    let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let lam : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    0 < k ∧ ContDiff ℝ 2 f ∧ StrongConvexOn Set.univ 1 f ∧ ContDiff ℝ 2 g ∧
      (x, lam) ∈ cbfManifold g k ∧ x ∈ feasibleSet g ∧ (∀ i, 0 < lam i) ∧
      pdgdPrimalField f g x lam = 0 ∧
      ∀ α : ℝ, cbfDualField f g k α x lam = 0 := by
  intro f g k x lam
  have hf_sm : ContDiff ℝ 2 f := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hg_sm : ContDiff ℝ 2 g := contDiff_id.sub contDiff_const
  have hmem : (x, lam) ∈ cbfManifold g k := by
    rw [mem_cbfManifold_iff]
    intro i
    simp only [x, lam, g, k, PiLp.sub_apply]
    norm_num
  have hpos : ∀ i, 0 < lam i := fun i ↦ by simp [lam]
  have hfgrad : gradient f x = x := (hasGradientAt_half_norm_sq_cbf x).gradient
  have hgfderiv : fderiv ℝ g x = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1)) :=
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt.sub_const _).fderiv
  have hprimal : pdgdPrimalField f g x lam = 0 := by
    rw [pdgdPrimalField_def, hfgrad, hgfderiv, ContinuousLinearMap.adjoint_id,
      ContinuousLinearMap.id_apply]
    ext i
    simp [x, lam]
  have hdual : ∀ α : ℝ, cbfDualField f g k α x lam = 0 := fun α ↦ by
    ext i
    rw [cbfDualField_apply, hprimal, map_zero, PiLp.zero_apply, mul_zero, zero_add]
    have hi := (mem_cbfManifold_iff g k (x, lam)).mp hmem i
    dsimp only at hi
    rw [hi, mul_zero, mul_zero]
  exact ⟨by norm_num, hf_sm, strongConvexOn_half_norm_sq_cbf, hg_sm, hmem,
    mem_feasibleSet_of_mem_cbfManifold (by norm_num) hmem, hpos, hprimal, hdual⟩

private lemma hasDerivAt_exp_neg_euc (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ WithLp.toLp 2 fun (_ : Fin 1) ↦ Real.exp (-s))
      (-(WithLp.toLp 2 fun (_ : Fin 1) ↦ Real.exp (-t))) t := by
  have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
    simpa using (hasDerivAt_id t).neg.exp
  refine (hasDerivAt_toLp (f := fun s _ ↦ Real.exp (-s)) fun _ ↦ he).congr_deriv ?_
  ext i
  simp

/-- Explicit off-manifold closed-loop trajectory for the quadratic CBF dynamics:
`f z = (1 / 2) ‖z‖^2`, `g _ = -1`, `k = 1`, `\alpha = 2`, `x(t) = e^{-t}`,
`\lambda(t) = \sqrt{1 + e^{-t}} > 0` solves the closed-loop ODE with initial storage `1 / 2 > 0`
decaying as `(1 / 2) e^{-2 t}`. -/
theorem cbfClosedLoop_exp_decay_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let k : ℝ := 1
    let α : ℝ := 2
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-t))
    let lam : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.sqrt (1 + Real.exp (-t)))
    (∀ t, HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t) ∧
      (∀ t, HasDerivAt lam (cbfDualField f g k α (x t) (lam t)) t) ∧
      (∀ t i, 0 < lam t i) ∧
      cbfStorage g k (x 0) (lam 0) = 1 / 2 ∧
      ∀ t ≥ 0, cbfStorage g k (x t) (lam t) ≤
        cbfStorage g k (x 0) (lam 0) * Real.exp (-α * (t - 0)) := by
  intro f g k α x lam
  have hpos : ∀ t i, 0 < lam t i := fun t i ↦ by
    simp only [lam]
    exact Real.sqrt_pos.mpr (by positivity)
  have hg_fderiv : ∀ z, fderiv ℝ g z = 0 := fun z ↦ fderiv_const_apply _
  have hx : ∀ t, HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t := fun t ↦ by
    refine (hasDerivAt_exp_neg_euc t).congr_deriv ?_
    rw [pdgdPrimalField_def, (hasGradientAt_half_norm_sq_cbf (x t)).gradient, hg_fderiv,
      map_zero, zero_apply, sub_zero]
  have hlam : ∀ t, HasDerivAt lam (cbfDualField f g k α (x t) (lam t)) t := fun t ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_add 1
    have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 + Real.exp (-s)))
        (-Real.exp (-t) / (2 * Real.sqrt (1 + Real.exp (-t)))) t :=
      hinner.sqrt (by positivity)
    refine (hasDerivAt_toLp (f := fun s _ ↦ Real.sqrt (1 + Real.exp (-s)))
      fun _ ↦ hsqrt).congr_deriv ?_
    ext i
    rw [cbfDualField_apply, hg_fderiv]
    simp only [zero_apply, PiLp.zero_apply, mul_zero, zero_add, lam, g, k, α]
    have hsq : (Real.sqrt (1 + Real.exp (-t))) ^ 2 = 1 + Real.exp (-t) :=
      Real.sq_sqrt (by positivity)
    have hne : Real.sqrt (1 + Real.exp (-t)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]
    linarith
  have hS0 : cbfStorage g k (x 0) (lam 0) = 1 / 2 := by
    rw [cbfStorage_eq_half_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lam, g, k,
      neg_zero, Real.exp_zero]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨hx, hlam, hpos, hS0, fun t ht ↦ ?_⟩
  exact cbfStorage_le_exp ht (fun s _ ↦ hx s) (fun s _ ↦ hlam s)
    (fun _ _ ↦ differentiableAt_const _) (fun s _ i ↦ (hpos s i).ne')

/-- Explicit off-manifold closed-loop trajectory for the logarithmic CBF dynamics:
`f z = (1 / 2) ‖z‖^2`, `g _ = -1`, `k = 1`, `\alpha = 2`, `x(t) = e^{-t}`,
`\lambda(t) = \exp(1 + e^{-t}) > 0` solves the closed-loop ODE with initial storage `1 / 2 > 0`
decaying exponentially to `logCbfManifold`. -/
theorem logCbfClosedLoop_exp_decay_witness :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun _ ↦ WithLp.toLp 2 (fun _ ↦ (-1 : ℝ))
    let k : ℝ := 1
    let α : ℝ := 2
    let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (-t))
    let lam : ℝ → EuclideanSpace ℝ (Fin 1) :=
      fun t ↦ WithLp.toLp 2 (fun _ ↦ Real.exp (1 + Real.exp (-t)))
    (∀ t, HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t) ∧
      (∀ t, HasDerivAt lam (logCbfDualField f g k α (x t) (lam t)) t) ∧
      (∀ t i, 0 < lam t i) ∧
      logCbfStorage g k (x 0) (lam 0) = 1 / 2 ∧
      ∀ t ≥ 0, logCbfStorage g k (x t) (lam t) ≤
        logCbfStorage g k (x 0) (lam 0) * Real.exp (-α * (t - 0)) := by
  intro f g k α x lam
  have hpos : ∀ t i, 0 < lam t i := fun t i ↦ by
    simp only [lam]
    exact Real.exp_pos _
  have hg_fderiv : ∀ z, fderiv ℝ g z = 0 := fun z ↦ fderiv_const_apply _
  have hx : ∀ t, HasDerivAt x (pdgdPrimalField f g (x t) (lam t)) t := fun t ↦ by
    refine (hasDerivAt_exp_neg_euc t).congr_deriv ?_
    rw [pdgdPrimalField_def, (hasGradientAt_half_norm_sq_cbf (x t)).gradient, hg_fderiv,
      map_zero, zero_apply, sub_zero]
  have hlam : ∀ t, HasDerivAt lam (logCbfDualField f g k α (x t) (lam t)) t := fun t ↦ by
    have hinner : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using ((hasDerivAt_id t).neg.exp).const_add 1
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (1 + Real.exp (-s)))
        (Real.exp (1 + Real.exp (-t)) * -Real.exp (-t)) t :=
      hinner.exp
    refine (hasDerivAt_toLp (f := fun s _ ↦ Real.exp (1 + Real.exp (-s)))
      fun _ ↦ hexp).congr_deriv ?_
    ext i
    rw [logCbfDualField_apply, hg_fderiv]
    simp only [zero_apply, PiLp.zero_apply, mul_zero, zero_add, lam, g, k, α]
    rw [Real.log_exp]
    ring
  have hS0 : logCbfStorage g k (x 0) (lam 0) = 1 / 2 := by
    rw [logCbfStorage_eq_half_sum]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, lam, g, k,
      neg_zero, Real.exp_zero, Real.log_exp]
    norm_num
  refine ⟨hx, hlam, hpos, hS0, fun t ht ↦ ?_⟩
  exact logCbfStorage_le_exp ht (fun s _ ↦ hx s) (fun s _ ↦ hlam s)
    (fun _ _ ↦ differentiableAt_const _) (fun s _ i ↦ hpos s i)

end NonVacuityWitnesses

end Papers.arxiv_2407_00780

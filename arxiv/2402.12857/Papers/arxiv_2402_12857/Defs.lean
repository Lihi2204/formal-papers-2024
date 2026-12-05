module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Kunik, Adrian Kolb, Siegfried
   Müller, Ferdinand Thein, "Radially symmetric solutions of the ultra-relativistic Euler
   equations in several space dimensions", arXiv:2402.12857 (v1),
   https://arxiv.org/abs/2402.12857. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Ultra-Relativistic Euler Equations: Carriers, State Transformations, and Formulations

This module formalizes the foundational mathematical objects, state-space transformations, and
conservation-law formulations of Kunik, Kolb, Müller, and Thein (`arXiv:2402.12857v1`), under
standard Lean axioms:

## Main declarations

* `minkowskiMetric`, `fourVelocity`, `energyMomentumTensor`: the flat Minkowski metric
  `g_{αβ}`, dimensionless four-velocity `(√(1 + |u|²), u)`, and ideal ultra-relativistic fluid
  energy-momentum tensor `T_{αβ} = -p̃ g_{αβ} + 4 p̃ u_α u_β`.
* `energyDensity`, `energyFlux`, `momentumDensity`, `momentumFlux`, `IsClassicalEulerSolutionOn`:
  the multi-dimensional conservative energy and momentum equations and their component-wise
  equivalence with vanishing spacetime divergence of `T_{αβ}`.
* `eulerStateSpace`, `transformedStateSpace`, `stateTransform`, `invStateTransform`,
  `stateSpaceEquiv`, `auxFlux`: the primitive state space `S_eul = {(p, u) : p > 0}`, transformed
  state space `S̃_eul = {(a, b) : |b| < a}`, state bijection `Θ : S_eul ≃ S̃_eul`, explicit inverse,
  and auxiliary flux function `c(a, b) = (5/3)a - (2/3)√(4a² - 3b²)`.
* `boundedVelocity`, `unboundedVelocity`, `boundedVelocityEquiv`: the order-preserving bijection
  `v = u / √(1 + u²)` between unbounded spatial four-velocity `ℝ` and subluminal three-velocity
  `(-1, 1)`.
* `IsRankineHugoniotShock`, `IsEntropyAdmissibleShock`: Rankine-Hugoniot jump relations and the
  velocity shock entropy criterion `u_- > u_+`.
* `benchmark1Initial`..`benchmark5Initial`: the five radially symmetric benchmark initial-data
  configurations verified to lie in `eulerStateSpace` for all positive radii.

## Source correspondence

* `introduction_eq.tex` `\eqref{div}` (lines 9–37): `minkowskiMetric`, `fourVelocity`,
  `energyMomentumTensor`, `IsTensorDivergenceFreeOn`.
* `introduction_eq.tex` `\eqref{energy_general}`, `\eqref{momentum_general}` (lines 64–77) and
  `num_res.tex` `\eqref{orisys}` (lines 60–76): `energyDensity`, `energyFlux`, `momentumDensity`,
  `momentumFlux`, `IsClassicalEulerSolutionOn`, `isTensorDivergenceFreeOn_iff_euler`.
* `introduction_eq.tex` `\eqref{statetrans}`, `\eqref{inverse_statetrans}`, `\eqref{cdefinition}`
  (lines 176–204): `eulerStateSpace`, `transformedStateSpace`, `stateTransform`,
  `invStatePressure`, `invStateVelocity`, `invStateTransform`, `stateSpaceEquiv`, `auxFlux`.
* `introduction_eq.tex` lines 238–240: `IsRankineHugoniotShock`, `IsEntropyAdmissibleShock`.
* `num_res.tex` lines 44–47, 80, and 154–582: `boundedVelocity`, `unboundedVelocity`,
  `boundedVelocityEquiv`, `benchmark1Initial`..`benchmark5Initial`.
-/

public section

namespace Papers.arxiv_2402_12857

open Set

/-! ### 1. Minkowski metric, four-velocity, and energy-momentum tensor -/

/-- Flat Minkowski metric `g_{αβ}` on `ℝ^{1+d}` with signature `(+1, -1, ..., -1)`, indexed by
`Fin (d + 1)` with `0` as the temporal coordinate and `Fin.succ k` as spatial coordinates. -/
def minkowskiMetric (d : ℕ) (α β : Fin (d + 1)) : ℝ :=
  if α = β then (if α = 0 then 1 else -1) else 0

lemma minkowskiMetric_def (d : ℕ) :
    minkowskiMetric d = fun α β ↦ if α = β then (if α = 0 then 1 else -1) else 0 := by rfl

@[simp]
lemma minkowskiMetric_zero_zero (d : ℕ) : minkowskiMetric d 0 0 = 1 := by
  simp [minkowskiMetric]

@[simp]
lemma minkowskiMetric_zero_succ (d : ℕ) (k : Fin d) : minkowskiMetric d 0 k.succ = 0 := by
  simp [minkowskiMetric, (Fin.succ_ne_zero k).symm]

@[simp]
lemma minkowskiMetric_succ_zero (d : ℕ) (j : Fin d) : minkowskiMetric d j.succ 0 = 0 := by
  simp [minkowskiMetric]

@[simp]
lemma minkowskiMetric_succ_succ (d : ℕ) (j k : Fin d) :
    minkowskiMetric d j.succ k.succ = if j = k then -1 else 0 := by
  simp [minkowskiMetric]

lemma minkowskiMetric_symm (d : ℕ) (α β : Fin (d + 1)) :
    minkowskiMetric d α β = minkowskiMetric d β α := by
  by_cases h : α = β
  · subst h; rfl
  · have h' : β ≠ α := Ne.symm h
    simp [minkowskiMetric, h, h']

/-- Dimensionless four-velocity `(u_0, u_1, ..., u_d) = (√(1 + ‖u‖²), u)` associated to spatial
four-velocity `u ∈ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def fourVelocity {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) : Fin (d + 1) → ℝ :=
  Fin.cons (Real.sqrt (1 + ‖u‖ ^ 2)) (fun k ↦ u k)

lemma fourVelocity_def {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    fourVelocity u = Fin.cons (Real.sqrt (1 + ‖u‖ ^ 2)) (fun k ↦ u k) := by rfl

@[simp]
lemma fourVelocity_zero {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    fourVelocity u 0 = Real.sqrt (1 + ‖u‖ ^ 2) := by rfl

@[simp]
lemma fourVelocity_succ {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    fourVelocity u k.succ = u k := by rfl

/-- The dimensionless four-velocity has unit Lorentz norm `∑_{α,β} g_{αβ} u_α u_β = 1`. -/
theorem minkowski_norm_fourVelocity {d : ℕ} (u : EuclideanSpace ℝ (Fin d)) :
    (∑ α : Fin (d + 1), ∑ β : Fin (d + 1),
      minkowskiMetric d α β * fourVelocity u α * fourVelocity u β) = 1 := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.sum_univ_succ, minkowskiMetric_zero_zero, minkowskiMetric_zero_succ,
    minkowskiMetric_succ_zero, minkowskiMetric_succ_succ, fourVelocity_zero, fourVelocity_succ,
    zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2) = 1 + ‖u‖ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  have hsum : (∑ x : Fin d, ∑ x_1 : Fin d, (if x = x_1 then (-1 : ℝ) else 0) * u x * u x_1) =
      -∑ x : Fin d, u x ^ 2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hji; simp [Ne.symm hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hnorm : ‖u‖ ^ 2 = ∑ i : Fin d, u i ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  linarith

/-- Ideal ultra-relativistic fluid energy-momentum tensor
`T_{αβ} = -p̃ g_{αβ} + 4 p̃ u_α u_β`. -/
noncomputable def energyMomentumTensor {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (α β : Fin (d + 1)) : ℝ :=
  -p * minkowskiMetric d α β + 4 * p * fourVelocity u α * fourVelocity u β

lemma energyMomentumTensor_def {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    energyMomentumTensor p u =
      fun α β ↦ -p * minkowskiMetric d α β + 4 * p * fourVelocity u α * fourVelocity u β := by rfl

@[simp]
lemma energyMomentumTensor_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (α β : Fin (d + 1)) :
    energyMomentumTensor p u α β =
      -p * minkowskiMetric d α β + 4 * p * fourVelocity u α * fourVelocity u β := by rfl

/-- Multi-dimensional ultra-relativistic energy density `3 p̃ + 4 p̃ ‖u‖²`. -/
noncomputable def energyDensity {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  3 * p + 4 * p * ‖u‖ ^ 2

lemma energyDensity_def {d : ℕ} :
    energyDensity (d := d) = fun p u ↦ 3 * p + 4 * p * ‖u‖ ^ 2 := by rfl

@[simp]
lemma energyDensity_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    energyDensity p u = 3 * p + 4 * p * ‖u‖ ^ 2 := by rfl

/-- Multi-dimensional ultra-relativistic energy flux component `4 p̃ u_k √(1 + ‖u‖²)`. -/
noncomputable def energyFlux {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) : ℝ :=
  4 * p * u k * Real.sqrt (1 + ‖u‖ ^ 2)

lemma energyFlux_def {d : ℕ} :
    energyFlux (d := d) = fun p u k ↦ 4 * p * u k * Real.sqrt (1 + ‖u‖ ^ 2) := by rfl

@[simp]
lemma energyFlux_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    energyFlux p u k = 4 * p * u k * Real.sqrt (1 + ‖u‖ ^ 2) := by rfl

/-- Multi-dimensional ultra-relativistic momentum density component `4 p̃ u_j √(1 + ‖u‖²)`. -/
noncomputable def momentumDensity {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) : ℝ :=
  4 * p * u j * Real.sqrt (1 + ‖u‖ ^ 2)

lemma momentumDensity_def {d : ℕ} :
    momentumDensity (d := d) = fun p u j ↦ 4 * p * u j * Real.sqrt (1 + ‖u‖ ^ 2) := by rfl

@[simp]
lemma momentumDensity_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j : Fin d) :
    momentumDensity p u j = 4 * p * u j * Real.sqrt (1 + ‖u‖ ^ 2) := by rfl

/-- Multi-dimensional ultra-relativistic momentum flux component `p̃ δ_{jk} + 4 p̃ u_j u_k`. -/
noncomputable def momentumFlux {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (j k : Fin d) : ℝ :=
  (if j = k then p else 0) + 4 * p * u j * u k

lemma momentumFlux_def {d : ℕ} :
    momentumFlux (d := d) = fun p u j k ↦ (if j = k then p else 0) + 4 * p * u j * u k := by rfl

@[simp]
lemma momentumFlux_apply {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) (j k : Fin d) :
    momentumFlux p u j k = (if j = k then p else 0) + 4 * p * u j * u k := by rfl

/-- The `(0, 0)` component of `T_{αβ}` equals the energy density `3 p̃ + 4 p̃ ‖u‖²`. -/
theorem energyMomentumTensor_zero_zero {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    energyMomentumTensor p u 0 0 = energyDensity p u := by
  simp only [energyMomentumTensor_apply, minkowskiMetric_zero_zero, fourVelocity_zero,
    energyDensity_apply]
  have hsq : Real.sqrt (1 + ‖u‖ ^ 2) * Real.sqrt (1 + ‖u‖ ^ 2) = 1 + ‖u‖ ^ 2 :=
    Real.mul_self_sqrt (by positivity)
  rw [mul_assoc (4 * p), hsq]
  ring

/-- The `(0, k)` component of `T_{αβ}` equals the `k`-th energy flux `4 p̃ u_k √(1 + ‖u‖²)`. -/
theorem energyMomentumTensor_zero_succ {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (k : Fin d) :
    energyMomentumTensor p u 0 k.succ = energyFlux p u k := by
  simp [energyMomentumTensor_apply, energyFlux_apply]
  ring

/-- The `(j, 0)` component of `T_{αβ}` equals the `j`-th momentum density `4 p̃ u_j √(1 + ‖u‖²)`. -/
theorem energyMomentumTensor_succ_zero {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (j : Fin d) :
    energyMomentumTensor p u j.succ 0 = momentumDensity p u j := by
  simp [energyMomentumTensor_apply, momentumDensity_apply]

/-- The `(j, k)` spatial component of `T_{αβ}` equals `p̃ δ_{jk} + 4 p̃ u_j u_k`. -/
theorem energyMomentumTensor_succ_succ {d : ℕ} (p : ℝ) (u : EuclideanSpace ℝ (Fin d))
    (j k : Fin d) :
    energyMomentumTensor p u j.succ k.succ = momentumFlux p u j k := by
  simp only [energyMomentumTensor_apply, minkowskiMetric_succ_succ, fourVelocity_succ,
    momentumFlux_apply]
  split_ifs <;> ring

/-- Coordinate slice `s ↦ x + (s - x_k) e_k` in `EuclideanSpace ℝ (Fin d)` for partial
differentiation with respect to `x_k`. -/
noncomputable def coordLine {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (Function.update x.ofLp k s)

@[simp]
lemma coordLine_apply_same {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    coordLine x k s k = s := by
  change Function.update x.ofLp k s k = s
  exact Function.update_self k s x.ofLp

@[simp]
lemma coordLine_apply_ne {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) {k j : Fin d} (h : j ≠ k)
    (s : ℝ) : coordLine x k s j = x j := by
  change Function.update x.ofLp k s j = x j
  exact Function.update_of_ne h s x.ofLp

@[simp]
lemma coordLine_self {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    coordLine x k (x k) = x := by
  ext j
  by_cases h : j = k
  · subst h; exact coordLine_apply_same x j (x j)
  · exact coordLine_apply_ne x h (x k)

lemma coordLine_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    coordLine x k s = WithLp.toLp 2 (Function.update x.ofLp k s) := by rfl

lemma coordLine_eq_add_smul {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    coordLine x k s = x + (s - x k) • EuclideanSpace.single k 1 := by
  ext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem hasFDerivAt_coordLine {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) (s : ℝ) :
    HasFDerivAt (coordLine x k)
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single k 1)) s := by
  let v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  have hlin :
      HasFDerivAt (fun τ : ℝ ↦ (x - x k • v) + ((ContinuousLinearMap.id ℝ ℝ).smulRight v) τ)
        ((ContinuousLinearMap.id ℝ ℝ).smulRight v) s :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.const_add (x - x k • v)
  refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun τ ↦ ?_)
  dsimp only
  rw [coordLine_eq_add_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply,
    sub_smul]
  abel

/-- Vanishing spacetime four-divergence `∂_t T_{α,0} + ∑_{k=1}^d ∂_{x_k} T_{α,k} = 0` on a
spacetime region `U ⊆ ℝ × EuclideanSpace ℝ (Fin d)`. -/
def IsTensorDivergenceFreeOn {d : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t x, (t, x) ∈ U → ∀ α : Fin (d + 1),
    DifferentiableAt ℝ (fun τ ↦ energyMomentumTensor (p τ x) (u τ x) α 0) t ∧
    (∀ k : Fin d,
      DifferentiableAt ℝ (fun s ↦ energyMomentumTensor (p t (coordLine x k s))
        (u t (coordLine x k s)) α k.succ) (x k)) ∧
    deriv (fun τ ↦ energyMomentumTensor (p τ x) (u τ x) α 0) t +
      ∑ k : Fin d, deriv (fun s ↦ energyMomentumTensor (p t (coordLine x k s))
        (u t (coordLine x k s)) α k.succ) (x k) = 0

@[simp]
lemma isTensorDivergenceFreeOn_iff {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsTensorDivergenceFreeOn U p u ↔
      ∀ t x, (t, x) ∈ U → ∀ α : Fin (d + 1),
        DifferentiableAt ℝ (fun τ ↦ energyMomentumTensor (p τ x) (u τ x) α 0) t ∧
        (∀ k : Fin d,
          DifferentiableAt ℝ (fun s ↦ energyMomentumTensor (p t (coordLine x k s))
            (u t (coordLine x k s)) α k.succ) (x k)) ∧
        deriv (fun τ ↦ energyMomentumTensor (p τ x) (u τ x) α 0) t +
          ∑ k : Fin d, deriv (fun s ↦ energyMomentumTensor (p t (coordLine x k s))
            (u t (coordLine x k s)) α k.succ) (x k) = 0 := Iff.rfl

/-- Classical solution of the multi-dimensional conservative ultra-relativistic Euler energy and
momentum equations on `U ⊆ ℝ × EuclideanSpace ℝ (Fin d)`. -/
def IsClassicalEulerSolutionOn {d : ℕ} (U : Set (ℝ × EuclideanSpace ℝ (Fin d)))
    (p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ t x, (t, x) ∈ U →
    (DifferentiableAt ℝ (fun τ ↦ energyDensity (p τ x) (u τ x)) t ∧
      (∀ k : Fin d,
        DifferentiableAt ℝ (fun s ↦ energyFlux (p t (coordLine x k s))
          (u t (coordLine x k s)) k) (x k)) ∧
      deriv (fun τ ↦ energyDensity (p τ x) (u τ x)) t +
        ∑ k : Fin d, deriv (fun s ↦ energyFlux (p t (coordLine x k s))
          (u t (coordLine x k s)) k) (x k) = 0) ∧
    ∀ j : Fin d,
      DifferentiableAt ℝ (fun τ ↦ momentumDensity (p τ x) (u τ x) j) t ∧
      (∀ k : Fin d,
        DifferentiableAt ℝ (fun s ↦ momentumFlux (p t (coordLine x k s))
          (u t (coordLine x k s)) j k) (x k)) ∧
      deriv (fun τ ↦ momentumDensity (p τ x) (u τ x) j) t +
        ∑ k : Fin d, deriv (fun s ↦ momentumFlux (p t (coordLine x k s))
          (u t (coordLine x k s)) j k) (x k) = 0

@[simp]
lemma isClassicalEulerSolutionOn_iff {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsClassicalEulerSolutionOn U p u ↔
      ∀ t x, (t, x) ∈ U →
        (DifferentiableAt ℝ (fun τ ↦ energyDensity (p τ x) (u τ x)) t ∧
          (∀ k : Fin d,
            DifferentiableAt ℝ (fun s ↦ energyFlux (p t (coordLine x k s))
              (u t (coordLine x k s)) k) (x k)) ∧
          deriv (fun τ ↦ energyDensity (p τ x) (u τ x)) t +
            ∑ k : Fin d, deriv (fun s ↦ energyFlux (p t (coordLine x k s))
              (u t (coordLine x k s)) k) (x k) = 0) ∧
        ∀ j : Fin d,
          DifferentiableAt ℝ (fun τ ↦ momentumDensity (p τ x) (u τ x) j) t ∧
          (∀ k : Fin d,
            DifferentiableAt ℝ (fun s ↦ momentumFlux (p t (coordLine x k s))
              (u t (coordLine x k s)) j k) (x k)) ∧
          deriv (fun τ ↦ momentumDensity (p τ x) (u τ x) j) t +
            ∑ k : Fin d, deriv (fun s ↦ momentumFlux (p t (coordLine x k s))
              (u t (coordLine x k s)) j k) (x k) = 0 := Iff.rfl

/-- Vanishing spacetime divergence of the ultra-relativistic energy-momentum tensor `T_{αβ}` is
equivalent to the multi-dimensional conservation laws of energy (`α = 0`) and momentum
(`α = 1, ..., d`). -/
theorem isTensorDivergenceFreeOn_iff_euler {d : ℕ} {U : Set (ℝ × EuclideanSpace ℝ (Fin d))}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} :
    IsTensorDivergenceFreeOn U p u ↔ IsClassicalEulerSolutionOn U p u := by
  simp only [isTensorDivergenceFreeOn_iff, isClassicalEulerSolutionOn_iff, Fin.forall_fin_succ,
    energyMomentumTensor_zero_zero, energyMomentumTensor_zero_succ,
    energyMomentumTensor_succ_zero, energyMomentumTensor_succ_succ]

/-! ### 2. Primitive and transformed state spaces, bijection `Θ`, and auxiliary flux `c(a, b)` -/

/-- Primitive state space `S_eul = {(p, u) ∈ ℝ² : p > 0}`. -/
def eulerStateSpace : Set (ℝ × ℝ) := {q | 0 < q.1}

lemma eulerStateSpace_def : eulerStateSpace = {q : ℝ × ℝ | 0 < q.1} := by rfl

@[simp]
lemma mem_eulerStateSpace_iff {q : ℝ × ℝ} : q ∈ eulerStateSpace ↔ 0 < q.1 := Iff.rfl

/-- Transformed conserved-variable state space `S̃_eul = {(a, b) ∈ ℝ² : |b| < a}`. -/
def transformedStateSpace : Set (ℝ × ℝ) := {q | |q.2| < q.1}

lemma transformedStateSpace_def : transformedStateSpace = {q : ℝ × ℝ | |q.2| < q.1} := by rfl

@[simp]
lemma mem_transformedStateSpace_iff {q : ℝ × ℝ} :
    q ∈ transformedStateSpace ↔ |q.2| < q.1 := Iff.rfl

/-- Forward state-space transformation `Θ(p, u) = (p(3 + 4u²), 4pu√(1 + u²))`. -/
noncomputable def stateTransform (p u : ℝ) : ℝ × ℝ :=
  (p * (3 + 4 * u ^ 2), 4 * p * u * Real.sqrt (1 + u ^ 2))

lemma stateTransform_def :
    stateTransform = fun p u ↦ (p * (3 + 4 * u ^ 2), 4 * p * u * Real.sqrt (1 + u ^ 2)) := by rfl

@[simp]
lemma stateTransform_fst (p u : ℝ) : (stateTransform p u).1 = p * (3 + 4 * u ^ 2) := by rfl

@[simp]
lemma stateTransform_snd (p u : ℝ) :
    (stateTransform p u).2 = 4 * p * u * Real.sqrt (1 + u ^ 2) := by rfl

/-- Pressure component `p = (√(4a² - 3b²) - a) / 3` of the inverse state transformation. -/
noncomputable def invStatePressure (a b : ℝ) : ℝ :=
  (Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) - a) / 3

lemma invStatePressure_def :
    invStatePressure = fun a b ↦ (Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) - a) / 3 := by rfl

@[simp]
lemma invStatePressure_apply (a b : ℝ) :
    invStatePressure a b = (Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) - a) / 3 := by rfl

/-- Velocity component `u = b / √(4p(p + a))` of the inverse state transformation, where
`p = invStatePressure a b`. -/
noncomputable def invStateVelocity (a b : ℝ) : ℝ :=
  b / Real.sqrt (4 * invStatePressure a b * (invStatePressure a b + a))

lemma invStateVelocity_def :
    invStateVelocity =
      fun a b ↦ b / Real.sqrt (4 * invStatePressure a b * (invStatePressure a b + a)) := by rfl

@[simp]
lemma invStateVelocity_apply (a b : ℝ) :
    invStateVelocity a b =
      b / Real.sqrt (4 * invStatePressure a b * (invStatePressure a b + a)) := by rfl

/-- Inverse state-space transformation `Θ⁻¹(a, b) = (p(a, b), u(a, b))`. -/
noncomputable def invStateTransform (a b : ℝ) : ℝ × ℝ :=
  (invStatePressure a b, invStateVelocity a b)

lemma invStateTransform_def :
    invStateTransform = fun a b ↦ (invStatePressure a b, invStateVelocity a b) := by rfl

@[simp]
lemma invStateTransform_fst (a b : ℝ) : (invStateTransform a b).1 = invStatePressure a b := by rfl

@[simp]
lemma invStateTransform_snd (a b : ℝ) : (invStateTransform a b).2 = invStateVelocity a b := by rfl

/-- Auxiliary flux function `c(a, b) = (5/3)a - (2/3)√(4a² - 3b²)`. -/
noncomputable def auxFlux (a b : ℝ) : ℝ :=
  5 / 3 * a - 2 / 3 * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2)

lemma auxFlux_def :
    auxFlux = fun a b ↦ 5 / 3 * a - 2 / 3 * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) := by rfl

lemma auxFlux_apply (a b : ℝ) :
    auxFlux a b = 5 / 3 * a - 2 / 3 * Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) := by rfl

@[simp]
lemma auxFlux_neg_right (a b : ℝ) : auxFlux a (-b) = auxFlux a b := by
  simp [auxFlux_apply]

/-- Whenever `|b| < a`, we have `a > 0` and `a² < 4a² - 3b²`. -/
theorem sq_lt_four_sq_sub_three_sq {a b : ℝ} (hab : |b| < a) :
    a ^ 2 < 4 * a ^ 2 - 3 * b ^ 2 := by
  have hb2 : b ^ 2 < a ^ 2 := by
    rw [← sq_abs]
    exact pow_lt_pow_left₀ hab (abs_nonneg b) two_ne_zero
  linarith

/-- Whenever `|b| < a`, the discriminant `4a² - 3b²` is strictly positive. -/
theorem four_sq_sub_three_sq_pos {a b : ℝ} (hab : |b| < a) :
    0 < 4 * a ^ 2 - 3 * b ^ 2 := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  exact (pow_pos ha 2).trans (sq_lt_four_sq_sub_three_sq hab)

/-- Whenever `|b| < a`, the recovered pressure `invStatePressure a b` is strictly positive. -/
theorem invStatePressure_pos {a b : ℝ} (hab : |b| < a) :
    0 < invStatePressure a b := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hlt : a < Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) :=
    calc a = Real.sqrt (a ^ 2) := (Real.sqrt_sq ha.le).symm
      _ < Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) :=
        Real.sqrt_lt_sqrt (sq_nonneg a) (sq_lt_four_sq_sub_three_sq hab)
  rw [invStatePressure_apply]
  linarith

/-- Whenever `|b| < a`, the denominator radicand `4p(p + a)` in `invStateVelocity a b` is strictly
positive. -/
theorem four_mul_invStatePressure_pos {a b : ℝ} (hab : |b| < a) :
    0 < 4 * invStatePressure a b * (invStatePressure a b + a) := by
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hp : 0 < invStatePressure a b := invStatePressure_pos hab
  positivity

/-- `Θ` maps `S_eul = {p > 0}` into `S̃_eul = {|b| < a}`. -/
theorem stateTransform_mem_transformedStateSpace {p u : ℝ} (hp : 0 < p) :
    stateTransform p u ∈ transformedStateSpace := by
  rw [mem_transformedStateSpace_iff, stateTransform_fst, stateTransform_snd]
  have hsq : (4 * p * u * Real.sqrt (1 + u ^ 2)) ^ 2 < (p * (3 + 4 * u ^ 2)) ^ 2 := by
    have h1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
    calc (4 * p * u * Real.sqrt (1 + u ^ 2)) ^ 2
        = 16 * p ^ 2 * u ^ 2 * Real.sqrt (1 + u ^ 2) ^ 2 := by ring
      _ = 16 * p ^ 2 * u ^ 2 * (1 + u ^ 2) := by rw [h1]
      _ < p ^ 2 * (9 + 24 * u ^ 2 + 16 * u ^ 4) := by
          have hp2 : 0 < p ^ 2 := pow_pos hp 2
          nlinarith
      _ = (p * (3 + 4 * u ^ 2)) ^ 2 := by ring
  have ha_pos : 0 < p * (3 + 4 * u ^ 2) := by positivity
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq ha_pos.le]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

/-- `Θ⁻¹` maps `S̃_eul = {|b| < a}` into `S_eul = {p > 0}`. -/
theorem invStateTransform_mem_eulerStateSpace {a b : ℝ} (hab : |b| < a) :
    invStateTransform a b ∈ eulerStateSpace :=
  invStatePressure_pos hab

private lemma sqrt_disc_stateTransform {p u : ℝ} (hp : 0 < p) :
    Real.sqrt (4 * (stateTransform p u).1 ^ 2 - 3 * (stateTransform p u).2 ^ 2) =
      p * (6 + 4 * u ^ 2) := by
  have h1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hid : 4 * (stateTransform p u).1 ^ 2 - 3 * (stateTransform p u).2 ^ 2 =
      (p * (6 + 4 * u ^ 2)) ^ 2 := by
    simp only [stateTransform_fst, stateTransform_snd]
    calc 4 * (p * (3 + 4 * u ^ 2)) ^ 2 - 3 * (4 * p * u * Real.sqrt (1 + u ^ 2)) ^ 2
        = 4 * p ^ 2 * (3 + 4 * u ^ 2) ^ 2 - 48 * p ^ 2 * u ^ 2 * Real.sqrt (1 + u ^ 2) ^ 2 := by
            ring
      _ = 4 * p ^ 2 * (3 + 4 * u ^ 2) ^ 2 - 48 * p ^ 2 * u ^ 2 * (1 + u ^ 2) := by rw [h1]
      _ = (p * (6 + 4 * u ^ 2)) ^ 2 := by ring
  rw [hid, Real.sqrt_sq (by positivity)]

/-- Left-inverse law `Θ⁻¹(Θ(p, u)) = (p, u)` for all `p > 0` and `u ∈ ℝ`. -/
theorem invStateTransform_stateTransform {p u : ℝ} (hp : 0 < p) :
    invStateTransform (stateTransform p u).1 (stateTransform p u).2 = (p, u) := by
  have hp_eq : invStatePressure (stateTransform p u).1 (stateTransform p u).2 = p := by
    rw [invStatePressure_apply, sqrt_disc_stateTransform hp, stateTransform_fst]
    ring
  ext
  · exact hp_eq
  · rw [invStateTransform_snd, invStateVelocity_apply, hp_eq,
      stateTransform_fst, stateTransform_snd]
    have hden :
        Real.sqrt (4 * p * (p + p * (3 + 4 * u ^ 2))) = 4 * p * Real.sqrt (1 + u ^ 2) := by
      have hrew : 4 * p * (p + p * (3 + 4 * u ^ 2)) = (4 * p) ^ 2 * (1 + u ^ 2) := by ring
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    rw [hden]
    have hne : 4 * p * Real.sqrt (1 + u ^ 2) ≠ 0 :=
      mul_ne_zero (by positivity) (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hne]

/-- Right-inverse law `Θ(Θ⁻¹(a, b)) = (a, b)` for all `(a, b)` with `|b| < a`. -/
theorem stateTransform_invStateTransform {a b : ℝ} (hab : |b| < a) :
    stateTransform (invStatePressure a b) (invStateVelocity a b) = (a, b) := by
  set p := invStatePressure a b
  have ha : 0 < a := (abs_nonneg b).trans_lt hab
  have hp : 0 < p := invStatePressure_pos hab
  have hdisc_pos : 0 < 4 * a ^ 2 - 3 * b ^ 2 := four_sq_sub_three_sq_pos hab
  have h3pa : (3 * p + a) ^ 2 = 4 * a ^ 2 - 3 * b ^ 2 := by
    have hlin : 3 * p + a = Real.sqrt (4 * a ^ 2 - 3 * b ^ 2) := by
      simp only [p, invStatePressure_apply]; ring
    rw [hlin, Real.sq_sqrt hdisc_pos.le]
  have hquad : p * (3 * p + 2 * a) = a ^ 2 - b ^ 2 := by linarith
  have hden_pos : 0 < 4 * p * (p + a) := by positivity
  have hu2 : invStateVelocity a b ^ 2 = b ^ 2 / (4 * p * (p + a)) := by
    rw [invStateVelocity_apply, div_pow, Real.sq_sqrt hden_pos.le]
  have h1u2 : 1 + invStateVelocity a b ^ 2 = (p + a) / (4 * p) := by
    rw [hu2]
    have hpa_ne : p + a ≠ 0 := by positivity
    have hp_ne : p ≠ 0 := hp.ne'
    field_simp [hp_ne, hpa_ne]
    linarith
  ext
  · rw [stateTransform_fst, hu2]
    have hpa_ne : p + a ≠ 0 := by positivity
    have hp_ne : p ≠ 0 := hp.ne'
    field_simp [hp_ne, hpa_ne]
    linarith
  · rw [stateTransform_snd, h1u2, invStateVelocity_apply]
    have hsqrt1 : Real.sqrt (4 * p * (p + a)) = 2 * Real.sqrt p * Real.sqrt (p + a) := by
      have hrew : 4 * p * (p + a) = (2 ^ 2 * p) * (p + a) := by ring
      rw [hrew, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    have hsqrt2 : Real.sqrt ((p + a) / (4 * p)) = Real.sqrt (p + a) / (2 * Real.sqrt p) := by
      rw [Real.sqrt_div (by positivity),
        show (4 * p : ℝ) = 2 ^ 2 * p by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)]
    rw [hsqrt1, hsqrt2]
    have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp).ne'
    have hspa : Real.sqrt (p + a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsp, hspa]
    rw [Real.sq_sqrt hp.le]
    ring

/-- Bundled state-space bijection `Θ : S_eul ≃ S̃_eul` between primitive variables `(p, u)` with
`p > 0` and transformed variables `(a, b)` with `|b| < a`. -/
noncomputable def stateSpaceEquiv : eulerStateSpace ≃ transformedStateSpace where
  toFun q := ⟨stateTransform q.1.1 q.1.2, stateTransform_mem_transformedStateSpace q.2⟩
  invFun q := ⟨invStateTransform q.1.1 q.1.2, invStateTransform_mem_eulerStateSpace q.2⟩
  left_inv q := Subtype.ext (invStateTransform_stateTransform q.2)
  right_inv q := Subtype.ext (stateTransform_invStateTransform q.2)

@[simp]
lemma stateSpaceEquiv_apply_coe (q : eulerStateSpace) :
    (stateSpaceEquiv q : ℝ × ℝ) = stateTransform q.1.1 q.1.2 := by rfl

@[simp]
lemma stateSpaceEquiv_symm_apply_coe (q : transformedStateSpace) :
    (stateSpaceEquiv.symm q : ℝ × ℝ) = invStateTransform q.1.1 q.1.2 := by rfl

/-- On transformed states `(a, b) = Θ(p, u)` with `p > 0`, the auxiliary flux `c(a, b)` equals
`p(1 + 4u²)`. -/
theorem auxFlux_stateTransform {p u : ℝ} (hp : 0 < p) :
    auxFlux (stateTransform p u).1 (stateTransform p u).2 = p * (1 + 4 * u ^ 2) := by
  rw [auxFlux_apply, sqrt_disc_stateTransform hp, stateTransform_fst]
  ring

/-- The source-term combination `(a - c(a, b)) / 2` equals `invStatePressure a b` identically. -/
theorem half_sub_auxFlux_eq_invStatePressure (a b : ℝ) :
    (a - auxFlux a b) / 2 = invStatePressure a b := by
  rw [auxFlux_apply, invStatePressure_apply]
  ring

/-- On `(a, b) = Θ(p, u)` with `p > 0`, `(a - c(a, b)) / 2 = p`. -/
theorem half_sub_auxFlux_stateTransform {p u : ℝ} (hp : 0 < p) :
    ((stateTransform p u).1 - auxFlux (stateTransform p u).1 (stateTransform p u).2) / 2 = p := by
  rw [auxFlux_stateTransform hp, stateTransform_fst]
  ring

/-- At zero velocity `u = 0`, `Θ(p, 0) = (3p, 0)` and `c(3p, 0) = p` for `p ≥ 0`. -/
theorem stateTransform_zero_right (p : ℝ) : stateTransform p 0 = (3 * p, 0) := by
  ext <;> simp [stateTransform]; ring

theorem auxFlux_three_mul_zero {p : ℝ} (hp : 0 ≤ p) : auxFlux (3 * p) 0 = p := by
  rw [auxFlux_apply]
  have h : 4 * (3 * p) ^ 2 - 3 * (0 : ℝ) ^ 2 = (6 * p) ^ 2 := by ring
  rw [h, Real.sqrt_sq (by positivity)]
  ring

/-! ### 3. Subluminal bounded velocity `v = u / √(1 + u²)` -/

/-- Bounded radial three-velocity `v(u) = u / √(1 + u²) ∈ (-1, 1)`. -/
noncomputable def boundedVelocity (u : ℝ) : ℝ :=
  u / Real.sqrt (1 + u ^ 2)

lemma boundedVelocity_def : boundedVelocity = fun u ↦ u / Real.sqrt (1 + u ^ 2) := by rfl

lemma boundedVelocity_apply (u : ℝ) : boundedVelocity u = u / Real.sqrt (1 + u ^ 2) := by rfl

@[simp]
lemma boundedVelocity_zero : boundedVelocity 0 = 0 := by simp [boundedVelocity]

@[simp]
lemma boundedVelocity_neg (u : ℝ) : boundedVelocity (-u) = -boundedVelocity u := by
  simp [boundedVelocity, neg_div]

/-- Inverse spatial four-velocity `u(v) = v / √(1 - v²)` for `v ∈ (-1, 1)`. -/
noncomputable def unboundedVelocity (v : ℝ) : ℝ :=
  v / Real.sqrt (1 - v ^ 2)

lemma unboundedVelocity_def : unboundedVelocity = fun v ↦ v / Real.sqrt (1 - v ^ 2) := by rfl

lemma unboundedVelocity_apply (v : ℝ) : unboundedVelocity v = v / Real.sqrt (1 - v ^ 2) := by rfl

@[simp]
lemma unboundedVelocity_zero : unboundedVelocity 0 = 0 := by simp [unboundedVelocity]

@[simp]
lemma unboundedVelocity_neg (v : ℝ) : unboundedVelocity (-v) = -unboundedVelocity v := by
  simp [unboundedVelocity, neg_div]

/-- For every `u ∈ ℝ`, `1 - boundedVelocity(u)² = 1 / (1 + u²)` and `|boundedVelocity u| < 1`. -/
theorem one_sub_boundedVelocity_sq (u : ℝ) :
    1 - boundedVelocity u ^ 2 = 1 / (1 + u ^ 2) := by
  rw [boundedVelocity_apply, div_pow, Real.sq_sqrt (by positivity)]
  have hne : 1 + u ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

theorem abs_boundedVelocity_lt_one (u : ℝ) : |boundedVelocity u| < 1 := by
  have hsq : boundedVelocity u ^ 2 < 1 ^ 2 := by
    have h := one_sub_boundedVelocity_sq u
    have hpos : 0 < 1 / (1 + u ^ 2) := by positivity
    linarith
  rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq zero_le_one]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq

theorem boundedVelocity_mem_Ioo (u : ℝ) : boundedVelocity u ∈ Ioo (-1 : ℝ) 1 :=
  abs_lt.mp (abs_boundedVelocity_lt_one u)

theorem one_add_unboundedVelocity_sq {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    1 + unboundedVelocity v ^ 2 = 1 / (1 - v ^ 2) := by
  have hpos : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [unboundedVelocity_apply, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

@[simp]
theorem unboundedVelocity_boundedVelocity (u : ℝ) :
    unboundedVelocity (boundedVelocity u) = u := by
  rw [unboundedVelocity_apply, one_sub_boundedVelocity_sq, boundedVelocity_apply,
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul]
  have hne : Real.sqrt (1 + u ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  exact div_mul_cancel₀ u hne

@[simp]
theorem boundedVelocity_unboundedVelocity {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    boundedVelocity (unboundedVelocity v) = v := by
  have hpos : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [boundedVelocity_apply, one_add_unboundedVelocity_sq hv, unboundedVelocity_apply,
    Real.sqrt_div zero_le_one, Real.sqrt_one, one_div, div_inv_eq_mul]
  have hne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  exact div_mul_cancel₀ v hne

/-- Bundled bijection `ℝ ≃ (-1, 1)` given by `u ↦ u / √(1 + u²)`. -/
noncomputable def boundedVelocityEquiv : ℝ ≃ Ioo (-1 : ℝ) 1 where
  toFun u := ⟨boundedVelocity u, boundedVelocity_mem_Ioo u⟩
  invFun v := unboundedVelocity v.1
  left_inv u := unboundedVelocity_boundedVelocity u
  right_inv v := Subtype.ext (boundedVelocity_unboundedVelocity v.2)

@[simp]
lemma boundedVelocityEquiv_apply_coe (u : ℝ) :
    (boundedVelocityEquiv u : ℝ) = boundedVelocity u := by rfl

@[simp]
lemma boundedVelocityEquiv_symm_apply (v : Ioo (-1 : ℝ) 1) :
    boundedVelocityEquiv.symm v = unboundedVelocity v.1 := by rfl

/-- `boundedVelocity` is strictly increasing on `ℝ`. -/
theorem strictMono_boundedVelocity : StrictMono boundedVelocity := by
  intro u₁ u₂ hlt
  have hs₁ : 0 < Real.sqrt (1 + u₁ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs₂ : 0 < Real.sqrt (1 + u₂ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [boundedVelocity_apply, boundedVelocity_apply, div_lt_div_iff₀ hs₁ hs₂]
  by_cases hu₂ : u₂ ≤ 0
  · have hu₁ : u₁ < 0 := hlt.trans_le hu₂
    have hsq : (-u₂) ^ 2 * (1 + u₁ ^ 2) < (-u₁) ^ 2 * (1 + u₂ ^ 2) := by nlinarith
    have hlhs : (-u₂) * Real.sqrt (1 + u₁ ^ 2) = Real.sqrt ((-u₂) ^ 2 * (1 + u₁ ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hrhs : (-u₁) * Real.sqrt (1 + u₂ ^ 2) = Real.sqrt ((-u₁) ^ 2 * (1 + u₂ ^ 2)) := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith)]
    have hlt' : (-u₂) * Real.sqrt (1 + u₁ ^ 2) < (-u₁) * Real.sqrt (1 + u₂ ^ 2) := by
      rw [hlhs, hrhs]; exact Real.sqrt_lt_sqrt (by positivity) hsq
    linarith
  · push Not at hu₂
    by_cases hu₁ : u₁ ≤ 0
    · nlinarith
    · push Not at hu₁
      have hsq : u₁ ^ 2 * (1 + u₂ ^ 2) < u₂ ^ 2 * (1 + u₁ ^ 2) := by nlinarith
      have hlhs : u₁ * Real.sqrt (1 + u₂ ^ 2) = Real.sqrt (u₁ ^ 2 * (1 + u₂ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg u₁), Real.sqrt_sq hu₁.le]
      have hrhs : u₂ * Real.sqrt (1 + u₁ ^ 2) = Real.sqrt (u₂ ^ 2 * (1 + u₁ ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg u₂), Real.sqrt_sq hu₂.le]
      rw [hlhs, hrhs]
      exact Real.sqrt_lt_sqrt (by positivity) hsq

/-- `unboundedVelocity` is strictly increasing on `(-1, 1)`. -/
theorem strictMonoOn_unboundedVelocity : StrictMonoOn unboundedVelocity (Ioo (-1 : ℝ) 1) := by
  intro v₁ hv₁ v₂ hv₂ hlt
  by_contra hnot
  push Not at hnot
  rcases hnot.eq_or_lt with heq | hgt
  · have := congrArg boundedVelocity heq
    rw [boundedVelocity_unboundedVelocity hv₁, boundedVelocity_unboundedVelocity hv₂] at this
    exact hlt.ne this.symm
  · have := strictMono_boundedVelocity hgt
    rw [boundedVelocity_unboundedVelocity hv₁, boundedVelocity_unboundedVelocity hv₂] at this
    exact hlt.not_gt this

/-- Expressing `(a, b, c)` in terms of pressure `p` and bounded three-velocity `v ∈ (-1, 1)`. -/
theorem stateTransform_unboundedVelocity (p : ℝ) {v : ℝ} (hv : v ∈ Ioo (-1 : ℝ) 1) :
    stateTransform p (unboundedVelocity v) =
      (p * (3 + v ^ 2) / (1 - v ^ 2), 4 * p * v / (1 - v ^ 2)) := by
  have hpos : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  have h1u2 := one_add_unboundedVelocity_sq hv
  ext
  · rw [stateTransform_fst, unboundedVelocity_apply, div_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
    ring
  · rw [stateTransform_snd, h1u2, unboundedVelocity_apply,
      Real.sqrt_div zero_le_one, Real.sqrt_one, one_div]
    have hne : Real.sqrt (1 - v ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    field_simp [hne, hpos.ne']
    rw [Real.sq_sqrt hpos.le]

theorem auxFlux_stateTransform_unboundedVelocity {p v : ℝ} (hp : 0 < p)
    (hv : v ∈ Ioo (-1 : ℝ) 1) :
    auxFlux (stateTransform p (unboundedVelocity v)).1
      (stateTransform p (unboundedVelocity v)).2 =
      p * (1 + 3 * v ^ 2) / (1 - v ^ 2) := by
  have hpos : 0 < 1 - v ^ 2 := by nlinarith [hv.1, hv.2]
  rw [auxFlux_stateTransform hp, unboundedVelocity_apply, div_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne']
  ring

/-! ### 4. Rankine-Hugoniot jump relations, shock entropy condition, and benchmark initial data -/

/-- Rankine-Hugoniot shock jump relations connecting a left state `(p_-, u_-)` to a right state
`(p_+, u_+)` with `p_-, p_+ > 0` across a shock of speed `s`:
`s (a_+ - a_-) = b_+ - b_-` and `s (b_+ - b_-) = c_+ - c_-`. -/
def IsRankineHugoniotShock (pMinus uMinus pPlus uPlus s : ℝ) : Prop :=
  0 < pMinus ∧ 0 < pPlus ∧
    s * ((stateTransform pPlus uPlus).1 - (stateTransform pMinus uMinus).1) =
      (stateTransform pPlus uPlus).2 - (stateTransform pMinus uMinus).2 ∧
    s * ((stateTransform pPlus uPlus).2 - (stateTransform pMinus uMinus).2) =
      auxFlux (stateTransform pPlus uPlus).1 (stateTransform pPlus uPlus).2 -
        auxFlux (stateTransform pMinus uMinus).1 (stateTransform pMinus uMinus).2

@[simp]
lemma isRankineHugoniotShock_iff {pMinus uMinus pPlus uPlus s : ℝ} :
    IsRankineHugoniotShock pMinus uMinus pPlus uPlus s ↔
      0 < pMinus ∧ 0 < pPlus ∧
        s * ((stateTransform pPlus uPlus).1 - (stateTransform pMinus uMinus).1) =
          (stateTransform pPlus uPlus).2 - (stateTransform pMinus uMinus).2 ∧
        s * ((stateTransform pPlus uPlus).2 - (stateTransform pMinus uMinus).2) =
          auxFlux (stateTransform pPlus uPlus).1 (stateTransform pPlus uPlus).2 -
            auxFlux (stateTransform pMinus uMinus).1 (stateTransform pMinus uMinus).2 := Iff.rfl

/-- Entropy-admissible Rankine-Hugoniot shock characterized by the velocity jump condition
`u_- > u_+`. -/
def IsEntropyAdmissibleShock (pMinus uMinus pPlus uPlus s : ℝ) : Prop :=
  IsRankineHugoniotShock pMinus uMinus pPlus uPlus s ∧ uPlus < uMinus

@[simp]
lemma isEntropyAdmissibleShock_iff {pMinus uMinus pPlus uPlus s : ℝ} :
    IsEntropyAdmissibleShock pMinus uMinus pPlus uPlus s ↔
      IsRankineHugoniotShock pMinus uMinus pPlus uPlus s ∧ uPlus < uMinus := Iff.rfl

/-- Benchmark 1 radial initial data `(p_0(x), u_0(x)) = (1, -1)` corresponding to `v_0 = -1/√2`. -/
def benchmark1Initial : ℝ → ℝ × ℝ := Function.const ℝ (1, -1)

/-- Benchmark 2 radial initial data `(p_0(x), u_0(x)) = (1, 1)` corresponding to `v_0 = 1/√2`. -/
def benchmark2Initial : ℝ → ℝ × ℝ := Function.const ℝ (1, 1)

/-- Benchmark 3 radial initial data (expanding spherical bubble): `p_0 = 1` for `x ≤ 1`,
`p_0 = 1/10` for `x > 1`, and `u_0 = 0`. -/
noncomputable def benchmark3Initial (x : ℝ) : ℝ × ℝ :=
  (if x ≤ 1 then 1 else (1 / 10 : ℝ), 0)

/-- Benchmark 4 radial initial data (collapsing spherical bubble): `p_0 = 1/10` for `x ≤ 1`,
`p_0 = 1` for `x > 1`, and `u_0 = 0`. -/
noncomputable def benchmark4Initial (x : ℝ) : ℝ × ℝ :=
  (if x ≤ 1 then (1 / 10 : ℝ) else 1, 0)

/-- Benchmark 5 radial initial data (initially periodic radial velocity): `p_0 = 1` and
`u_0(x) = sin(2πx)` for `x < 1`, `0` for `x ≥ 1`. -/
noncomputable def benchmark5Initial (x : ℝ) : ℝ × ℝ :=
  (1, if x < 1 then Real.sin (2 * Real.pi * x) else 0)

@[simp]
lemma benchmark1Initial_apply (x : ℝ) : benchmark1Initial x = (1, -1) := by rfl

@[simp]
lemma benchmark2Initial_apply (x : ℝ) : benchmark2Initial x = (1, 1) := by rfl

@[simp]
lemma benchmark3Initial_apply (x : ℝ) :
    benchmark3Initial x = (if x ≤ 1 then 1 else (1 / 10 : ℝ), 0) := by rfl

@[simp]
lemma benchmark4Initial_apply (x : ℝ) :
    benchmark4Initial x = (if x ≤ 1 then (1 / 10 : ℝ) else 1, 0) := by rfl

@[simp]
lemma benchmark5Initial_apply (x : ℝ) :
    benchmark5Initial x = (1, if x < 1 then Real.sin (2 * Real.pi * x) else 0) := by rfl

/-- Benchmark 1 initial data lies in the positive-pressure state space `S_eul`. -/
theorem benchmark1Initial_mem_eulerStateSpace (x : ℝ) :
    benchmark1Initial x ∈ eulerStateSpace := by simp

/-- Benchmark 2 initial data lies in the positive-pressure state space `S_eul`. -/
theorem benchmark2Initial_mem_eulerStateSpace (x : ℝ) :
    benchmark2Initial x ∈ eulerStateSpace := by simp

/-- Benchmark 3 initial data lies in the positive-pressure state space `S_eul`. -/
theorem benchmark3Initial_mem_eulerStateSpace (x : ℝ) :
    benchmark3Initial x ∈ eulerStateSpace := by
  simp only [benchmark3Initial_apply, mem_eulerStateSpace_iff]
  split_ifs <;> norm_num

/-- Benchmark 4 initial data lies in the positive-pressure state space `S_eul`. -/
theorem benchmark4Initial_mem_eulerStateSpace (x : ℝ) :
    benchmark4Initial x ∈ eulerStateSpace := by
  simp only [benchmark4Initial_apply, mem_eulerStateSpace_iff]
  split_ifs <;> norm_num

/-- Benchmark 5 initial data lies in the positive-pressure state space `S_eul`. -/
theorem benchmark5Initial_mem_eulerStateSpace (x : ℝ) :
    benchmark5Initial x ∈ eulerStateSpace := by simp

end Papers.arxiv_2402_12857

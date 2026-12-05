module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yehia Lalili, Toufik Bouden, Morad Grimes,
   Abderrazek Lachouri, "A robust image encryption scheme based on new 4-D hyperchaotic system
   and elliptic curve", arXiv:2411.17643, https://arxiv.org/abs/2411.17643. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_17643/README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Real.Sqrt

/-!
# 4-D Hyperchaotic Autonomous System (arXiv:2411.17643, Sections 2.1, 2.3, 4.1)

This module formalizes the 4-D autonomous hyperchaotic differential equation introduced in
Section 2.1 (`main.tex:96–119`, Eqs. (1)–(3)) of Lalili–Bouden–Grimes–Lachouri
(`arXiv:2411.17643`), together with the equilibrium analysis of Section 2.3
(`main.tex:127–135`, Eqs. (5)–(8)) and the initial-condition setup of Section 4.1
(`main.tex:210–222`, Table 1).

## System equations (Eq. (1))

For state vector `u = (x, y, z, w) ∈ ℝ⁴` and positive real parameters `a, b, c, e₁, e₂, k, m > 0`:
```
  ẋ = a (y - x)
  ẏ = -e₁ x z + c y + k w
  ż = -b + e₂ y²
  ẇ = -m y
```

## Main definitions

* `HyperchaoticParams`: parameter record `(a, b, c, e₁, e₂, k, m)` and positivity predicate
  `HyperchaoticParams.IsPositive`.
* `paperHyperchaoticParams`, `paperInitialState`, `paperPerturbedInitialState`: concrete parameter
  and initial-condition values from Eqs. (2)–(3), Section 4.1, and Table 1.
* `hyperchaoticField`: the autonomous vector field `ℝ⁴ → ℝ⁴` of Eq. (1).
* `IsEquilibrium`: equilibrium condition `hyperchaoticField p u = 0` (Eqs. (5)–(8)).
* `hyperchaoticSym`: the exact involutive symmetry `(x, y, z, w) ↦ (-x, -y, z, -w)`.
* `hyperchaoticJacobian` and `hyperchaoticFDeriv`: exact Jacobian matrix and Fréchet derivative.
* `IsSolution`: classical differentiable trajectory of Eq. (1) on a time interval `I ⊆ ℝ`.

## Main results

* `no_equilibrium_of_ne_zero`, `no_equilibrium`, `no_equilibrium_paper`: Section 2.3 proof that
  system (1) possesses no equilibrium points whenever `b ≠ 0` and `m ≠ 0` (in particular for all
  positive parameters and for the paper's parameters in Eq. (2)).
* `isEquilibrium_of_b_eq_zero`, `exists_equilibrium_of_m_eq_zero`: sharpness of `b ≠ 0` and `m ≠ 0`.
* `hyperchaoticField_comp_sym`, `IsSolution.comp_sym`: exact `ℤ/2ℤ` equivariance of Eq. (1).
* `hasFDerivAt_hyperchaoticField`, `contDiff_hyperchaoticField`: smoothness and exact derivative.
* `trace_hyperchaoticJacobian`, `trace_hyperchaoticJacobian_paper`: constant divergence `c - a`
  (`-7.5 < 0` for Eq. (2), proving uniform exponential phase-space volume contraction).
* `exists_local_solution`, `solution_eq_of_eq_at`, `solution_ne_of_ne_initial`: local existence
  (Picard–Lindelöf) and uniqueness (Grönwall) of solutions, and non-constancy of trajectories.
-/

public section

namespace Papers.arxiv_2411_17643

open Set Metric
open scoped NNReal

/-- State space `ℝ⁴` equipped with the standard Euclidean inner product and norm. -/
abbrev State4D : Type := EuclideanSpace ℝ (Fin 4)

/-- Construct a 4-D Euclidean state vector `(x, y, z, w)` in `State4D`. -/
def mkState4D (x y z w : ℝ) : State4D :=
  WithLp.toLp 2 ![x, y, z, w]

@[simp]
theorem mkState4D_apply_zero (x y z w : ℝ) : mkState4D x y z w 0 = x := by rfl

@[simp]
theorem mkState4D_apply_one (x y z w : ℝ) : mkState4D x y z w 1 = y := by rfl

@[simp]
theorem mkState4D_apply_two (x y z w : ℝ) : mkState4D x y z w 2 = z := by rfl

@[simp]
theorem mkState4D_apply_three (x y z w : ℝ) : mkState4D x y z w 3 = w := by rfl

/-- Parameters `(a, b, c, e₁, e₂, k, m)` of the 4-D hyperchaotic system (Eq. (1),
`main.tex:98–106`). -/
@[ext]
structure HyperchaoticParams where
  /-- Linear coupling parameter `a` in `ẋ = a(y - x)`. -/
  a : ℝ
  /-- Constant forcing parameter `b` in `ż = -b + e₂ y²`. -/
  b : ℝ
  /-- Linear feedback parameter `c` in `ẏ = -e₁ x z + c y + k w`. -/
  c : ℝ
  /-- Quadratic coupling parameter `e₁` in `ẏ = -e₁ x z + c y + k w`. -/
  e₁ : ℝ
  /-- Quadratic coupling parameter `e₂` in `ż = -b + e₂ y²`. -/
  e₂ : ℝ
  /-- State-feedback gain `k` in `ẏ = -e₁ x z + c y + k w`. -/
  k : ℝ
  /-- Controller parameter `m` in `ẇ = -m y`. -/
  m : ℝ

/-- Positivity standing condition on the parameters of system (1) (`main.tex:106`:
"The parameters `a, b, c, e₁, e₂, k` and `m` are positive constants"). -/
def HyperchaoticParams.IsPositive (p : HyperchaoticParams) : Prop :=
  0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.e₁ ∧ 0 < p.e₂ ∧ 0 < p.k ∧ 0 < p.m

/-- Characterization of `HyperchaoticParams.IsPositive`. -/
theorem HyperchaoticParams.isPositive_iff (p : HyperchaoticParams) :
    p.IsPositive ↔
      0 < p.a ∧ 0 < p.b ∧ 0 < p.c ∧ 0 < p.e₁ ∧ 0 < p.e₂ ∧ 0 < p.k ∧ 0 < p.m := by
  rfl

/-- Concrete hyperchaotic system parameters from Eq. (2) (`main.tex:109–114`) and Table 1
(`main.tex:221–222`): `a = 10`, `b = 3`, `c = 2.5`, `e₁ = 12`, `e₂ = 0.1`, `k = 2`, `m = 2`. -/
noncomputable def paperHyperchaoticParams : HyperchaoticParams where
  a := 10
  b := 3
  c := 5 / 2
  e₁ := 12
  e₂ := 1 / 10
  k := 2
  m := 2

/-- The concrete parameters of Eq. (2) satisfy the standing positivity hypothesis (non-vacuity
witness for `HyperchaoticParams.IsPositive`). -/
theorem paperHyperchaoticParams_isPositive : paperHyperchaoticParams.IsPositive := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [paperHyperchaoticParams]

/-- Initial state `(x₀, y₀, z₀, w₀) = (1, 1, 1, 1)` from Eq. (3) (`main.tex:116–118`) and
Table 1. -/
def paperInitialState : State4D :=
  mkState4D 1 1 1 1

/-- Perturbed initial state `(1, 1 + 10⁻¹⁵, 1, 1)` from Section 4.1 (`main.tex:211`). -/
noncomputable def paperPerturbedInitialState : State4D :=
  mkState4D 1 (1 + (10 : ℝ) ^ (-15 : ℤ)) 1 1

/-- The Euclidean distance between the initial state of Eq. (3) and the perturbed initial state of
Section 4.1 (`main.tex:211`) is exactly `10⁻¹⁵`. -/
theorem norm_paperPerturbed_sub_paperInitial :
    ‖paperPerturbedInitialState - paperInitialState‖ = (10 : ℝ) ^ (-15 : ℤ) := by
  rw [EuclideanSpace.norm_eq]
  have hsum :
      ∑ i : Fin 4, ‖(paperPerturbedInitialState - paperInitialState) i‖ ^ 2 =
        ((10 : ℝ) ^ (-15 : ℤ)) ^ 2 := by
    simp only [Fin.sum_univ_four, PiLp.sub_apply, paperPerturbedInitialState, paperInitialState,
      mkState4D_apply_zero, mkState4D_apply_one, mkState4D_apply_two, mkState4D_apply_three,
      sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), zero_add, add_zero, add_sub_cancel_left]
    rw [Real.norm_of_nonneg (by positivity)]
  rw [hsum, Real.sqrt_sq (by positivity)]

/-- The nominal and perturbed initial states of Section 4.1 are distinct. -/
theorem paperPerturbedInitialState_ne_paperInitialState :
    paperPerturbedInitialState ≠ paperInitialState := by
  intro h
  have hnorm := norm_paperPerturbed_sub_paperInitial
  rw [h, sub_self, norm_zero] at hnorm
  have hpos : (0 : ℝ) < (10 : ℝ) ^ (-15 : ℤ) := by positivity
  linarith

/-- Vector field `F(x, y, z, w)` of the 4-D hyperchaotic autonomous ODE (Eq. (1),
`main.tex:98–105`):
* `ẋ = a (y - x)`
* `ẏ = -e₁ x z + c y + k w`
* `ż = -b + e₂ y²`
* `ẇ = -m y` -/
def hyperchaoticField (p : HyperchaoticParams) (u : State4D) : State4D :=
  mkState4D
    (p.a * (u 1 - u 0))
    (-p.e₁ * u 0 * u 2 + p.c * u 1 + p.k * u 3)
    (-p.b + p.e₂ * (u 1) ^ 2)
    (-p.m * u 1)

@[simp]
theorem hyperchaoticField_apply_zero (p : HyperchaoticParams) (u : State4D) :
    hyperchaoticField p u 0 = p.a * (u 1 - u 0) := by rfl

@[simp]
theorem hyperchaoticField_apply_one (p : HyperchaoticParams) (u : State4D) :
    hyperchaoticField p u 1 = -p.e₁ * u 0 * u 2 + p.c * u 1 + p.k * u 3 := by rfl

@[simp]
theorem hyperchaoticField_apply_two (p : HyperchaoticParams) (u : State4D) :
    hyperchaoticField p u 2 = -p.b + p.e₂ * (u 1) ^ 2 := by rfl

@[simp]
theorem hyperchaoticField_apply_three (p : HyperchaoticParams) (u : State4D) :
    hyperchaoticField p u 3 = -p.m * u 1 := by rfl

/-- An equilibrium point of system (1) (`main.tex:128–134`, Eqs. (5)–(8)). -/
def IsEquilibrium (p : HyperchaoticParams) (u : State4D) : Prop :=
  hyperchaoticField p u = 0

/-- Coordinate characterization of equilibrium points, matching Eqs. (5)–(8)
(`main.tex:129–134`) verbatim. -/
theorem isEquilibrium_iff (p : HyperchaoticParams) (u : State4D) :
    IsEquilibrium p u ↔
      p.a * (u 1 - u 0) = 0 ∧
      -p.e₁ * u 0 * u 2 + p.c * u 1 + p.k * u 3 = 0 ∧
      -p.b + p.e₂ * (u 1) ^ 2 = 0 ∧
      -p.m * u 1 = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa using congrArg (fun v : State4D ↦ v 0) h
    · simpa using congrArg (fun v : State4D ↦ v 1) h
    · simpa using congrArg (fun v : State4D ↦ v 2) h
    · simpa using congrArg (fun v : State4D ↦ v 3) h
  · rintro ⟨h0, h1, h2, h3⟩
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3

/-- **Section 2.3 Equilibrium Non-Existence** (`main.tex:127–135`, Eqs. (5)–(8)):
whenever `b ≠ 0` and `m ≠ 0`, the 4-D system (1) admits no equilibrium points in `ℝ⁴`.
The proof follows the paper's exact two-step argument: Eq. (8) `-m y = 0` yields `y = 0`,
and substituting into Eq. (7) `-b + e₂ y² = 0` yields `b = 0`, contradicting `b ≠ 0`. -/
theorem no_equilibrium_of_ne_zero (p : HyperchaoticParams) (hb : p.b ≠ 0) (hm : p.m ≠ 0)
    (u : State4D) : ¬ IsEquilibrium p u := by
  intro heq
  rw [isEquilibrium_iff] at heq
  rcases heq with ⟨_, _, h7, h8⟩
  have hy : u 1 = 0 := by
    have hmy : p.m * u 1 = 0 := by linarith
    exact (mul_eq_zero.mp hmy).resolve_left hm
  rw [hy] at h7
  have hb0 : p.b = 0 := by linarith
  exact hb hb0

/-- **Section 2.3 Main Result** (`main.tex:135`): for every positive parameter tuple
`p.IsPositive`, the 4-D hyperchaotic system (1) has no equilibrium points (and thus any
attractor it possesses is a hidden attractor). -/
theorem no_equilibrium (p : HyperchaoticParams) (hp : p.IsPositive) (u : State4D) :
    ¬ IsEquilibrium p u :=
  no_equilibrium_of_ne_zero p (ne_of_gt hp.2.1) (ne_of_gt hp.2.2.2.2.2.2) u

/-- Specialization of Section 2.3 to the paper's concrete parameters (Eq. (2), Table 1). -/
theorem no_equilibrium_paper (u : State4D) : ¬ IsEquilibrium paperHyperchaoticParams u :=
  no_equilibrium paperHyperchaoticParams paperHyperchaoticParams_isPositive u

/-- Sharpness of `b ≠ 0` in Section 2.3: if `b = 0`, the entire `z`-axis `(0, 0, z, 0)`
consists of equilibrium points of system (1). -/
theorem isEquilibrium_of_b_eq_zero (p : HyperchaoticParams) (hb : p.b = 0) (z : ℝ) :
    IsEquilibrium p (mkState4D 0 0 z 0) := by
  rw [isEquilibrium_iff]
  simp [hb]

/-- Sharpness of `m ≠ 0` in Section 2.3: if `m = 0` while `b, e₂ > 0` and `k ≠ 0`, then
system (1) admits equilibrium points with `x = y = √(b / e₂)` and arbitrary `z ∈ ℝ`. -/
theorem exists_equilibrium_of_m_eq_zero (p : HyperchaoticParams) (hm : p.m = 0)
    (hb : 0 < p.b) (he₂ : 0 < p.e₂) (hk : p.k ≠ 0) (z : ℝ) :
    ∃ u : State4D, u 2 = z ∧ IsEquilibrium p u := by
  set y : ℝ := Real.sqrt (p.b / p.e₂)
  set w : ℝ := (p.e₁ * y * z - p.c * y) / p.k
  refine ⟨mkState4D y y z w, rfl, ?_⟩
  rw [isEquilibrium_iff]
  refine ⟨by simp, ?_, ?_, by simp [hm]⟩
  · simp only [mkState4D_apply_zero, mkState4D_apply_one, mkState4D_apply_two,
      mkState4D_apply_three, w]
    field_simp [hk]
    ring
  · simp only [mkState4D_apply_one, y]
    rw [Real.sq_sqrt (div_nonneg (le_of_lt hb) (le_of_lt he₂))]
    field_simp [ne_of_gt he₂]
    ring

/-! ### Involutive `ℤ/2ℤ` symmetry of system (1) -/

/-- The coordinate reflection `(x, y, z, w) ↦ (-x, -y, z, -w)` as a linear isometry
equivalence on `State4D`. -/
def hyperchaoticSym : State4D ≃ₗᵢ[ℝ] State4D where
  toFun u := mkState4D (-u 0) (-u 1) (u 2) (-u 3)
  invFun u := mkState4D (-u 0) (-u 1) (u 2) (-u 3)
  map_add' u v := by
    ext i; fin_cases i <;> simp [mkState4D] <;> ring
  map_smul' r u := by
    ext i; fin_cases i <;> simp [mkState4D]
  left_inv u := by
    ext i; fin_cases i <;> simp [mkState4D]
  right_inv u := by
    ext i; fin_cases i <;> simp [mkState4D]
  norm_map' u := by
    change ‖mkState4D (-u 0) (-u 1) (u 2) (-u 3)‖ = ‖u‖
    simp only [EuclideanSpace.norm_eq, Fin.sum_univ_four, mkState4D_apply_zero,
      mkState4D_apply_one, mkState4D_apply_two, mkState4D_apply_three, norm_neg]

@[simp]
theorem hyperchaoticSym_apply_zero (u : State4D) : hyperchaoticSym u 0 = -u 0 := by rfl

@[simp]
theorem hyperchaoticSym_apply_one (u : State4D) : hyperchaoticSym u 1 = -u 1 := by rfl

@[simp]
theorem hyperchaoticSym_apply_two (u : State4D) : hyperchaoticSym u 2 = u 2 := by rfl

@[simp]
theorem hyperchaoticSym_apply_three (u : State4D) : hyperchaoticSym u 3 = -u 3 := by rfl

/-- System (1) is equivariant under the involution `(x, y, z, w) ↦ (-x, -y, z, -w)`. -/
theorem hyperchaoticField_comp_sym (p : HyperchaoticParams) (u : State4D) :
    hyperchaoticField p (hyperchaoticSym u) = hyperchaoticSym (hyperchaoticField p u) := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, hyperchaoticField_apply_zero,
      hyperchaoticSym_apply_zero, hyperchaoticSym_apply_one]; ring
  · simp only [Fin.mk_one, Fin.isValue, hyperchaoticField_apply_one,
      hyperchaoticSym_apply_zero, hyperchaoticSym_apply_one,
      hyperchaoticSym_apply_two, hyperchaoticSym_apply_three]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, hyperchaoticField_apply_two,
      hyperchaoticSym_apply_one, hyperchaoticSym_apply_two]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, hyperchaoticField_apply_three,
      hyperchaoticSym_apply_one, hyperchaoticSym_apply_three]; ring

/-! ### Jacobian, Fréchet differentiability, smoothness, and constant divergence -/

/-- Exact `4 × 4` Jacobian matrix `DF(x, y, z, w)` of the 4-D hyperchaotic vector field
(Eq. (1)). -/
def hyperchaoticJacobian (p : HyperchaoticParams) (u : State4D) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => -p.a
    | 0, 1 => p.a
    | 1, 0 => -p.e₁ * u 2
    | 1, 1 => p.c
    | 1, 2 => -p.e₁ * u 0
    | 1, 3 => p.k
    | 2, 1 => 2 * p.e₂ * u 1
    | 3, 1 => -p.m
    | _, _ => 0

/-- The Jacobian of Eq. (1) as a continuous linear map `State4D →L[ℝ] State4D`. -/
noncomputable def hyperchaoticFDeriv (p : HyperchaoticParams) (u : State4D) :
    State4D →L[ℝ] State4D :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ mkState4D
        (p.a * (v 1 - v 0))
        (-p.e₁ * u 2 * v 0 + p.c * v 1 - p.e₁ * u 0 * v 2 + p.k * v 3)
        (2 * p.e₂ * u 1 * v 1)
        (-p.m * v 1)
      map_add' := fun v w ↦ by
        ext i; fin_cases i <;> simp [mkState4D] <;> ring
      map_smul' := fun r v ↦ by
        ext i; fin_cases i <;> simp [mkState4D] <;> ring }

/-- Matrix representation of `hyperchaoticFDeriv p u` in the standard orthonormal basis
equals `hyperchaoticJacobian p u`. -/
theorem hyperchaoticFDeriv_apply_eq_mulVec (p : HyperchaoticParams) (u v : State4D)
    (i : Fin 4) :
    hyperchaoticFDeriv p u v i =
      (hyperchaoticJacobian p u).mulVec (fun j ↦ v j) i := by
  fin_cases i <;>
    simp [hyperchaoticFDeriv, hyperchaoticJacobian, Matrix.mulVec, dotProduct,
      Fin.sum_univ_four] <;>
    ring

/-- The divergence (trace of the Jacobian) of system (1) is identically constant and equal
to `c - a`, independent of the state `u ∈ ℝ⁴`. -/
theorem trace_hyperchaoticJacobian (p : HyperchaoticParams) (u : State4D) :
    (hyperchaoticJacobian p u).trace = p.c - p.a := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, hyperchaoticJacobian, Matrix.of_apply]
  ring

/-- For the paper's parameters (Eq. (2), Table 1), the divergence is `-7.5 < 0`, so the
4-D flow is strictly dissipative (contracts phase-space volume exponentially at rate
`exp (-7.5 t)`). -/
theorem trace_hyperchaoticJacobian_paper (u : State4D) :
    (hyperchaoticJacobian paperHyperchaoticParams u).trace = -15 / 2 := by
  rw [trace_hyperchaoticJacobian]
  simp [paperHyperchaoticParams]
  norm_num

private lemma hasFDerivAt_coord (i : Fin 4) (u : State4D) :
    HasFDerivAt (fun x : State4D ↦ x i) (EuclideanSpace.proj (𝕜 := ℝ) i) u :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

private lemma contDiff_coord (i : Fin 4) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : State4D ↦ x i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Exact Fréchet derivative of `hyperchaoticField p` at every state `u ∈ ℝ⁴`. -/
theorem hasFDerivAt_hyperchaoticField (p : HyperchaoticParams) (u : State4D) :
    HasFDerivAt (hyperchaoticField p) (hyperchaoticFDeriv p u) u := by
  have hL : HasFDerivAt (EuclideanSpace.equiv (Fin 4) ℝ).symm
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap
      (fun i ↦ hyperchaoticField p u i) :=
    (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.hasFDerivAt
  have hpi : HasFDerivAt (fun x : State4D ↦ fun i : Fin 4 ↦ hyperchaoticField p x i)
      (ContinuousLinearMap.pi fun i ↦
        (EuclideanSpace.proj (𝕜 := ℝ) i).comp (hyperchaoticFDeriv p u)) u := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · have h0 : HasFDerivAt (fun x : State4D ↦ p.a * (x 1 - x 0))
          (p.a • (EuclideanSpace.proj (𝕜 := ℝ) 1 - EuclideanSpace.proj (𝕜 := ℝ) 0)) u :=
        ((hasFDerivAt_coord 1 u).sub (hasFDerivAt_coord 0 u)).const_mul p.a
      have h0eq :
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).comp (hyperchaoticFDeriv p u) =
            p.a • (EuclideanSpace.proj (𝕜 := ℝ) 1 - EuclideanSpace.proj (𝕜 := ℝ) 0) := by
        ext v; simp [hyperchaoticFDeriv]
      simpa [h0eq] using h0
    · have h1a : HasFDerivAt (fun x : State4D ↦ -p.e₁ * x 0 * x 2)
          ((-p.e₁ * u 0) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
            u 2 • ((-p.e₁) • EuclideanSpace.proj (𝕜 := ℝ) 0)) u :=
        ((hasFDerivAt_coord 0 u).const_mul (-p.e₁)).mul (hasFDerivAt_coord 2 u)
      have h1b : HasFDerivAt (fun x : State4D ↦ p.c * x 1)
          (p.c • EuclideanSpace.proj (𝕜 := ℝ) 1) u := (hasFDerivAt_coord 1 u).const_mul p.c
      have h1c : HasFDerivAt (fun x : State4D ↦ p.k * x 3)
          (p.k • EuclideanSpace.proj (𝕜 := ℝ) 3) u := (hasFDerivAt_coord 3 u).const_mul p.k
      have h1 := (h1a.fun_add h1b).fun_add h1c
      have h1eq :
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).comp (hyperchaoticFDeriv p u) =
            ((-p.e₁ * u 0) • EuclideanSpace.proj (𝕜 := ℝ) 2 +
              u 2 • ((-p.e₁) • EuclideanSpace.proj (𝕜 := ℝ) 0)) +
              p.c • EuclideanSpace.proj (𝕜 := ℝ) 1 +
              p.k • EuclideanSpace.proj (𝕜 := ℝ) 3 := by
        ext v; simp [hyperchaoticFDeriv]; ring
      simpa [h1eq] using h1
    · have h2 : HasFDerivAt (fun x : State4D ↦ -p.b + p.e₂ * (x 1) ^ 2)
          (p.e₂ • (u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
            u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1)) u := by
        have hsq : HasFDerivAt (fun x : State4D ↦ x 1 * x 1)
            (u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 + u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1) u :=
          (hasFDerivAt_coord 1 u).mul (hasFDerivAt_coord 1 u)
        have hmul := hsq.const_mul p.e₂
        simpa [sq] using hmul.const_add (-p.b)
      have h2eq :
          (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).comp (hyperchaoticFDeriv p u) =
            p.e₂ • (u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1 +
              u 1 • EuclideanSpace.proj (𝕜 := ℝ) 1) := by
        ext v; simp [hyperchaoticFDeriv]; ring
      simpa [h2eq] using h2
    · have h3 : HasFDerivAt (fun x : State4D ↦ -p.m * x 1)
          ((-p.m) • EuclideanSpace.proj (𝕜 := ℝ) 1) u :=
        (hasFDerivAt_coord 1 u).const_mul (-p.m)
      have h3eq :
          (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).comp (hyperchaoticFDeriv p u) =
            (-p.m) • EuclideanSpace.proj (𝕜 := ℝ) 1 := by
        ext v; simp [hyperchaoticFDeriv]
      simpa [h3eq] using h3
  have hcomp := hL.comp u hpi
  have hfeq :
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.pi fun i ↦
            (EuclideanSpace.proj (𝕜 := ℝ) i).comp (hyperchaoticFDeriv p u)) =
        hyperchaoticFDeriv p u := by
    ext v i; simp
  have hfun : (EuclideanSpace.equiv (Fin 4) ℝ).symm ∘
      (fun x : State4D ↦ fun i : Fin 4 ↦ hyperchaoticField p x i) = hyperchaoticField p := by
    ext x i; simp
  rwa [hfeq, hfun] at hcomp

/-- The 4-D hyperchaotic vector field is smooth (`C^∞`). -/
@[fun_prop]
theorem contDiff_hyperchaoticField (p : HyperchaoticParams) :
    ContDiff ℝ (⊤ : ℕ∞) (hyperchaoticField p) := by
  have hpi : ContDiff ℝ (⊤ : ℕ∞) (fun x : State4D ↦ fun i : Fin 4 ↦ hyperchaoticField p x i) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_const.mul ((contDiff_coord 1).sub (contDiff_coord 0))
    · exact (((contDiff_const.mul (contDiff_coord 0)).mul (contDiff_coord 2)).add
        (contDiff_const.mul (contDiff_coord 1))).add (contDiff_const.mul (contDiff_coord 3))
    · exact contDiff_const.add (contDiff_const.mul ((contDiff_coord 1).pow 2))
    · exact contDiff_const.mul (contDiff_coord 1)
  exact (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearMap.contDiff.comp hpi

/-- Continuity of the 4-D hyperchaotic vector field. -/
@[fun_prop]
theorem continuous_hyperchaoticField (p : HyperchaoticParams) :
    Continuous (hyperchaoticField p) :=
  (contDiff_hyperchaoticField p).continuous

/-! ### Solutions, local existence (Picard–Lindelöf), uniqueness (Grönwall), and non-constancy -/

/-- A differentiable trajectory `γ : ℝ → State4D` solving the autonomous ODE (1)
`γ'(t) = hyperchaoticField p (γ t)` on a time set `I ⊆ ℝ`. -/
def IsSolution (p : HyperchaoticParams) (I : Set ℝ) (γ : ℝ → State4D) : Prop :=
  ∀ t ∈ I, HasDerivAt γ (hyperchaoticField p (γ t)) t

/-- Symmetry invariance of trajectories: if `γ` solves Eq. (1) on `I`, then
`hyperchaoticSym ∘ γ` also solves Eq. (1) on `I`. -/
theorem IsSolution.comp_sym {p : HyperchaoticParams} {I : Set ℝ} {γ : ℝ → State4D}
    (hγ : IsSolution p I γ) : IsSolution p I (fun t ↦ hyperchaoticSym (γ t)) := by
  intro t ht
  rw [hyperchaoticField_comp_sym]
  exact hyperchaoticSym.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (hγ t ht)

/-- Because system (1) has no equilibrium points when `p.IsPositive` (Section 2.3), no
trajectory of Eq. (1) can be constant on any nonempty open set `U ⊆ ℝ`. -/
theorem not_const_of_isSolution {p : HyperchaoticParams} (hp : p.IsPositive)
    {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) {γ : ℝ → State4D}
    (hγ : IsSolution p U γ) {c : State4D} (hconst : ∀ t ∈ U, γ t = c) : False := by
  have hev : γ =ᶠ[nhds t₀] fun _ ↦ c := Filter.eventually_of_mem (hU.mem_nhds ht₀) hconst
  have hzero : HasDerivAt γ 0 t₀ := (hasDerivAt_const t₀ c).congr_of_eventuallyEq hev
  have hfield : hyperchaoticField p (γ t₀) = 0 := (hγ t₀ ht₀).unique hzero
  exact no_equilibrium p hp (γ t₀) hfield

/-- **Local existence of trajectories** for system (1): for every parameter tuple `p`,
initial state `u₀ ∈ ℝ⁴`, and initial time `t₀ ∈ ℝ`, there exists `ε > 0` and a smooth
solution `γ` on `(t₀ - ε, t₀ + ε)` with `γ t₀ = u₀`. -/
theorem exists_local_solution (p : HyperchaoticParams) (u₀ : State4D) (t₀ : ℝ) :
    ∃ γ : ℝ → State4D, γ t₀ = u₀ ∧ ∃ ε > (0 : ℝ), IsSolution p (Ioo (t₀ - ε) (t₀ + ε)) γ := by
  have hcd : ContDiffAt ℝ 1 (hyperchaoticField p) u₀ :=
    ((contDiff_hyperchaoticField p).of_le (by simp)).contDiffAt
  exact hcd.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t₀

/-- Concrete local existence from the paper's initial state `(1, 1, 1, 1)` (Eq. (3)) under
the parameters of Eq. (2) (joint non-vacuity witness for `IsSolution` and `IsPositive`). -/
theorem exists_local_solution_paper :
    ∃ γ : ℝ → State4D, γ 0 = paperInitialState ∧
      ∃ ε > (0 : ℝ), IsSolution paperHyperchaoticParams (Ioo (-ε) ε) γ := by
  simpa using exists_local_solution paperHyperchaoticParams paperInitialState 0

/-- Explicit Lipschitz constant on any closed ball `closedBall u₀ R` for the polynomial
vector field of Eq. (1). -/
theorem exists_lipschitzOnWith_closedBall (p : HyperchaoticParams) (u₀ : State4D) (R : ℝ) :
    ∃ K : ℝ≥0, LipschitzOnWith K (hyperchaoticField p) (closedBall u₀ R) := by
  have hcont : Continuous (fun u ↦ ‖hyperchaoticFDeriv p u‖) := by
    have hfd : Continuous (fun u ↦ ‖fderiv ℝ (hyperchaoticField p) u‖) :=
      ((contDiff_hyperchaoticField p).continuous_fderiv (by simp)).norm
    convert hfd using 1
    ext u
    rw [(hasFDerivAt_hyperchaoticField p u).fderiv]
  obtain ⟨C, hC⟩ := (isCompact_closedBall u₀ R).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨Real.toNNReal (max C 0), ?_⟩
  refine Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun u _ ↦ (hasFDerivAt_hyperchaoticField p u).hasFDerivWithinAt) (fun u hu ↦ ?_)
    (convex_closedBall u₀ R)
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (le_max_right C 0)]
  have hle := hC u hu
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hle
  exact hle.trans (le_max_left C 0)

/-- **Trajectory uniqueness on bounded intervals** (Grönwall): any two solutions of Eq. (1)
on `(a, b)` that stay inside a common closed ball `closedBall u₀ R` and agree at `t₀ ∈ (a, b)`
coincide everywhere on `(a, b)`. -/
theorem solution_eq_of_eq_at {p : HyperchaoticParams} {a b t₀ : ℝ} (ht₀ : t₀ ∈ Ioo a b)
    {u₀ : State4D} {R : ℝ} {γ₁ γ₂ : ℝ → State4D}
    (hγ₁ : IsSolution p (Ioo a b) γ₁) (hγ₁_mem : ∀ t ∈ Ioo a b, γ₁ t ∈ closedBall u₀ R)
    (hγ₂ : IsSolution p (Ioo a b) γ₂) (hγ₂_mem : ∀ t ∈ Ioo a b, γ₂ t ∈ closedBall u₀ R)
    (heq : γ₁ t₀ = γ₂ t₀) :
    EqOn γ₁ γ₂ (Ioo a b) := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith_closedBall p u₀ R
  exact ODE_solution_unique_of_mem_Ioo
    (v := fun _ ↦ hyperchaoticField p) (s := fun _ ↦ closedBall u₀ R) (K := K)
    (fun _ _ ↦ hK) ht₀
    (fun t ht ↦ ⟨hγ₁ t ht, hγ₁_mem t ht⟩)
    (fun t ht ↦ ⟨hγ₂ t ht, hγ₂_mem t ht⟩)
    heq

/-- Trajectories starting from distinct initial states (such as `paperInitialState` and
`paperPerturbedInitialState` in Section 4.1) cannot collide at any time `t ∈ (a, b)` along
any common bounded existence interval. -/
theorem solution_ne_of_ne_initial {p : HyperchaoticParams} {a b t₀ t : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (ht : t ∈ Ioo a b) {u₀ : State4D} {R : ℝ} {γ₁ γ₂ : ℝ → State4D}
    (hγ₁ : IsSolution p (Ioo a b) γ₁) (hγ₁_mem : ∀ s ∈ Ioo a b, γ₁ s ∈ closedBall u₀ R)
    (hγ₂ : IsSolution p (Ioo a b) γ₂) (hγ₂_mem : ∀ s ∈ Ioo a b, γ₂ s ∈ closedBall u₀ R)
    (hne : γ₁ t₀ ≠ γ₂ t₀) :
    γ₁ t ≠ γ₂ t := by
  intro hcoll
  exact hne (solution_eq_of_eq_at ht hγ₁ hγ₁_mem hγ₂ hγ₂_mem hcoll ht₀)

end Papers.arxiv_2411_17643

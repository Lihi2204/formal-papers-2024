module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra Jeyakumar, Michael Kraus, Matthew J.
   Hole, David Pfefferlé, "Structure-preserving particle methods for the Landau collision
   operator using the metriplectic framework", arXiv:2404.18432 (v1),
   https://arxiv.org/abs/2404.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.Dynamics.Hamiltonian.NoncanonicalPoisson.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Real.Sqrt

/-!
# Metriplectic Formulation and the Continuous Landau Collision Operator

Formalization of Section 2 of S. Jeyakumar, M. Kraus, M. J. Hole,
and D. Pfefferlé, *Structure-preserving particle methods for the Landau collision operator
using the metriplectic framework*, `arXiv:2404.18432v1`.

## Main declarations

- **Abstract metriplectic bracket system** (Section 2, Subsections 2.1–2.2):
  `Papers.arxiv_2404_18432.MetriplecticBracketSystem`,
  `Papers.arxiv_2404_18432.IsPoissonCasimir`,
  `Papers.arxiv_2404_18432.IsMetricCasimir`,
  `Papers.arxiv_2404_18432.metriplecticEvolution`,
  `Papers.arxiv_2404_18432.metriplecticEvolution_eq_sub`,
  `Papers.arxiv_2404_18432.metriplecticEvolution_hamiltonian_eq_zero`,
  `Papers.arxiv_2404_18432.metriplecticEvolution_entropy_nonpos`,
  `Papers.arxiv_2404_18432.metriplecticEvolution_casimir_eq_zero`,
  `Papers.arxiv_2404_18432.IsEnergyCasimirEquilibrium`.
- **Landau collision tensor & operator** (Subsections 2.3–2.4):
  `Papers.arxiv_2404_18432.landauTensor`,
  `Papers.arxiv_2404_18432.landauTensor_zero`,
  `Papers.arxiv_2404_18432.landauTensor_neg`,
  `Papers.arxiv_2404_18432.landauTensor_transpose`,
  `Papers.arxiv_2404_18432.landauTensor_mulVec_self`,
  `Papers.arxiv_2404_18432.dotProduct_landauTensor_mulVec_nonneg`,
  `Papers.arxiv_2404_18432.landauTensor_posSemidef`,
  `Papers.arxiv_2404_18432.landauTensor_smul_cube_idempotent`,
  `Papers.arxiv_2404_18432.continuousEntropy`,
  `Papers.arxiv_2404_18432.continuousMass`,
  `Papers.arxiv_2404_18432.continuousMomentum`,
  `Papers.arxiv_2404_18432.continuousEnergy`,
  `Papers.arxiv_2404_18432.continuousLandauBracket`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_symm`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_self_nonneg`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_mass_eq_zero`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_momentum_eq_zero`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_energy_eq_zero`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_grad_mass_eq_zero`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_grad_momentum_eq_zero`,
  `Papers.arxiv_2404_18432.continuousLandauBracket_grad_energy_eq_zero`,
  `Papers.arxiv_2404_18432.maxwellianDistribution`,
  `Papers.arxiv_2404_18432.continuousEnergyCasimir_iff_maxwellian`,
  `Papers.arxiv_2404_18432.SmoothObservable`,
  `Papers.arxiv_2404_18432.constMetriplecticBracketSystem`,
  `Papers.arxiv_2404_18432.landauTwoParticleBracketSystem`,
  `Papers.arxiv_2404_18432.landauJointMetriplecticWitness`.

## Source correspondence

- `body.tex`:
  - Subsection 2.1 (Eq. 1, lines 24–45):
    `MetriplecticBracketSystem`, `metriplecticEvolution`, `metriplecticEvolution_eq_sub`,
    `constMetriplecticBracketSystem`.
  - Subsection 2.2 (Eq. 4, lines 46–61):
    `metriplecticEvolution_hamiltonian_eq_zero`, `metriplecticEvolution_entropy_nonpos`,
    `IsEnergyCasimirEquilibrium`.
  - Subsection 2.3 (Eq. 9, lines 62–85): `landauTensor`, `landauTensor_smul_cube_idempotent`.
  - Subsection 2.4 (Eqs. 12–17, lines 86–137):
    `continuousEntropy`, `continuousMass`, `continuousMomentum`, `continuousEnergy`,
    `continuousLandauBracket`, `continuousLandauBracket_symm`,
    `continuousLandauBracket_self_nonneg`, `continuousLandauBracket_mass_eq_zero`,
    `continuousLandauBracket_momentum_eq_zero`, `continuousLandauBracket_energy_eq_zero`,
    `continuousLandauBracket_grad_mass_eq_zero`, `continuousLandauBracket_grad_momentum_eq_zero`,
    `continuousLandauBracket_grad_energy_eq_zero`, `maxwellianDistribution`,
    `continuousEnergyCasimir_iff_maxwellian`.
-/

public section

namespace Papers.arxiv_2404_18432

open scoped Matrix ContDiff

/-! ### Abstract Metriplectic Bracket Formulation -/

section AbstractMetriplectic

/-- An abstract metriplectic bracket system on a partially ordered commutative observable
algebra `P` over a commutative ring `R`, consisting of an antisymmetric bilinear Poisson bracket
`{·, ·}` satisfying the Jacobi identity and Leibniz' rule, and a symmetric positive semi-definite
bilinear metric bracket `(·, ·)` satisfying Leibniz' rule. -/
structure MetriplecticBracketSystem (R P : Type*) [CommRing R]
    [CommRing P] [PartialOrder P] [Algebra R P] where
  /-- The conservative Poisson bracket `{A, B}`. -/
  poisson : P →ₗ[R] P →ₗ[R] P
  /-- The dissipative metric bracket `(A, B)`. -/
  metric : P →ₗ[R] P →ₗ[R] P
  /-- Antisymmetry `{A, B} = -{B, A}` of the Poisson bracket. -/
  poisson_antisymm : ∀ A B : P, poisson A B = -poisson B A
  /-- Jacobi identity `{A, {B, C}} + {B, {C, A}} + {C, {A, B}} = 0` of the Poisson bracket. -/
  poisson_jacobi : ∀ A B C : P,
    poisson A (poisson B C) + poisson B (poisson C A) + poisson C (poisson A B) = 0
  /-- Leibniz' rule `{A * B, C} = A * {B, C} + B * {A, C}` for the Poisson bracket. -/
  poisson_leibniz : ∀ A B C : P,
    poisson (A * B) C = A * poisson B C + B * poisson A C
  /-- Symmetry `(A, B) = (B, A)` of the metric bracket. -/
  metric_symm : ∀ A B : P, metric A B = metric B A
  /-- Positive semi-definiteness `0 ≤ (A, A)` of the metric bracket. -/
  metric_self_nonneg : ∀ A : P, 0 ≤ metric A A
  /-- Leibniz' rule `(A * B, C) = A * (B, C) + B * (A, C)` for the metric bracket. -/
  metric_leibniz : ∀ A B C : P,
    metric (A * B) C = A * metric B C + B * metric A C

variable {R P : Type*} [CommRing R] [CommRing P] [PartialOrder P] [Algebra R P]

/-- Right-hand Leibniz' rule `{A, B * C} = B * {A, C} + C * {A, B}` for the Poisson bracket. -/
theorem MetriplecticBracketSystem.poisson_leibniz_right (sys : MetriplecticBracketSystem R P)
    (A B C : P) : sys.poisson A (B * C) = B * sys.poisson A C + C * sys.poisson A B := by
  rw [sys.poisson_antisymm A (B * C), sys.poisson_leibniz B C A, neg_add,
    ← mul_neg, ← mul_neg, ← sys.poisson_antisymm A C, ← sys.poisson_antisymm A B]

/-- Right-hand Leibniz' rule `(A, B * C) = B * (A, C) + C * (A, B)` for the metric bracket. -/
theorem MetriplecticBracketSystem.metric_leibniz_right (sys : MetriplecticBracketSystem R P)
    (A B C : P) : sys.metric A (B * C) = B * sys.metric A C + C * sys.metric A B := by
  rw [sys.metric_symm A (B * C), sys.metric_leibniz B C A,
    sys.metric_symm C A, sys.metric_symm B A]

/-- An observable `C` is a Casimir invariant of the Poisson bracket if `{C, A} = 0` for all `A`. -/
@[expose] def IsPoissonCasimir (sys : MetriplecticBracketSystem R P) (C : P) : Prop :=
  ∀ A : P, sys.poisson C A = 0

theorem isPoissonCasimir_def (sys : MetriplecticBracketSystem R P) (C : P) :
    IsPoissonCasimir sys C = ∀ A : P, sys.poisson C A = 0 := rfl

@[simp, grind =]
theorem isPoissonCasimir_iff {sys : MetriplecticBracketSystem R P} {C : P} :
    IsPoissonCasimir sys C ↔ ∀ A : P, sys.poisson C A = 0 := Iff.rfl

theorem IsPoissonCasimir.poisson_right {sys : MetriplecticBracketSystem R P} {C : P}
    (hC : IsPoissonCasimir sys C) (A : P) : sys.poisson A C = 0 := by
  rw [sys.poisson_antisymm, hC A, neg_zero]

/-- An observable `I` is a Casimir invariant of the metric bracket if `(I, A) = 0` for all `A`. -/
@[expose] def IsMetricCasimir (sys : MetriplecticBracketSystem R P) (I : P) : Prop :=
  ∀ A : P, sys.metric I A = 0

theorem isMetricCasimir_def (sys : MetriplecticBracketSystem R P) (I : P) :
    IsMetricCasimir sys I = ∀ A : P, sys.metric I A = 0 := rfl

@[simp, grind =]
theorem isMetricCasimir_iff {sys : MetriplecticBracketSystem R P} {I : P} :
    IsMetricCasimir sys I ↔ ∀ A : P, sys.metric I A = 0 := Iff.rfl

theorem IsMetricCasimir.metric_right {sys : MetriplecticBracketSystem R P} {I : P}
    (hI : IsMetricCasimir sys I) (A : P) : sys.metric A I = 0 := by
  rw [sys.metric_symm, hI A]

/-- The free energy functional `F = H - S`. -/
@[expose] def freeEnergy (H S : P) : P := H - S

omit [PartialOrder P] [Algebra R P] in
theorem freeEnergy_def (H S : P) : freeEnergy H S = H - S := rfl

/-- Metriplectic time evolution `\dot{A} = {A, F} + (A, F)` with `F = H - S` (Eq. 1). -/
@[expose] def metriplecticEvolution (sys : MetriplecticBracketSystem R P) (H S A : P) : P :=
  sys.poisson A (freeEnergy H S) + sys.metric A (freeEnergy H S)

theorem metriplecticEvolution_def (sys : MetriplecticBracketSystem R P) (H S A : P) :
    metriplecticEvolution sys H S A =
      sys.poisson A (freeEnergy H S) + sys.metric A (freeEnergy H S) := rfl

/-- When `S` is a Casimir invariant of the Poisson bracket and `H` is a Casimir invariant of the
metric bracket, the metriplectic evolution reduces to `\dot{A} = {A, H} - (A, S)`. -/
theorem metriplecticEvolution_eq_sub (sys : MetriplecticBracketSystem R P) {H S : P}
    (hS : IsPoissonCasimir sys S) (hH : IsMetricCasimir sys H) (A : P) :
    metriplecticEvolution sys H S A = sys.poisson A H - sys.metric A S := by
  rw [metriplecticEvolution_def, freeEnergy_def, map_sub, map_sub,
    hS.poisson_right A, sub_zero, hH.metric_right A, zero_sub, ← sub_eq_add_neg]

/-- First Law of Thermodynamics: the Hamiltonian `H` is conserved (`\dot{H} = 0`) whenever `S` is
a Poisson Casimir and `H` is a metric Casimir. -/
theorem metriplecticEvolution_hamiltonian_eq_zero (sys : MetriplecticBracketSystem R P)
    [Module.IsTorsionFree R P] [IsCancelMulZero R] [NeZero (2 : R)] {H S : P}
    (hS : IsPoissonCasimir sys S) (hH : IsMetricCasimir sys H) :
    metriplecticEvolution sys H S H = 0 := by
  rw [metriplecticEvolution_eq_sub sys hS hH H]
  have hHH : sys.poisson H H = 0 := by
    have h1 := sys.poisson_antisymm H H
    have h2 : (2 : R) • sys.poisson H H = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr h1
    exact (smul_eq_zero.mp h2).resolve_left (NeZero.ne (2 : R))
  rw [hHH, hH S, sub_zero]

/-- Second Law of Thermodynamics (H-theorem): the entropy `S` satisfies `\dot{S} = -(S, S)`
and dissipates monotonically (`\dot{S} ≤ 0`). -/
theorem metriplecticEvolution_entropy_eq_neg (sys : MetriplecticBracketSystem R P) {H S : P}
    (hS : IsPoissonCasimir sys S) (hH : IsMetricCasimir sys H) :
    metriplecticEvolution sys H S S = -sys.metric S S := by
  rw [metriplecticEvolution_eq_sub sys hS hH S, hS H, zero_sub]

/-- Entropy dissipation inequality `\dot{S} ≤ 0`. -/
theorem metriplecticEvolution_entropy_nonpos (sys : MetriplecticBracketSystem R P)
    [IsOrderedAddMonoid P] {H S : P}
    (hS : IsPoissonCasimir sys S) (hH : IsMetricCasimir sys H) :
    metriplecticEvolution sys H S S ≤ 0 := by
  rw [metriplecticEvolution_entropy_eq_neg sys hS hH]
  exact neg_nonpos.mpr (sys.metric_self_nonneg S)

/-- Any metric Casimir `C` that Poisson-commutes with `H` is conserved (`\dot{C} = 0`). -/
theorem metriplecticEvolution_casimir_eq_zero (sys : MetriplecticBracketSystem R P) {H S C : P}
    (hS : IsPoissonCasimir sys S) (hH : IsMetricCasimir sys H)
    (hC_metric : IsMetricCasimir sys C) (hCH : sys.poisson C H = 0) :
    metriplecticEvolution sys H S C = 0 := by
  rw [metriplecticEvolution_eq_sub sys hS hH C, hCH, hC_metric S, sub_zero]

end AbstractMetriplectic

section EnergyCasimirDef

variable {R : Type*} [CommRing R]

/-- Energy-Casimir equilibrium condition
`\delta F[u_{eq}] + \sum_i \lambda_i \delta C_i[u_{eq}] = 0` (Eq. 4). -/
@[expose] def IsEnergyCasimirEquilibrium {ι V : Type*} [Fintype ι] [AddCommGroup V]
    [Module R V] (dF : V) (dC : ι → V) (lam : ι → R) : Prop :=
  dF + ∑ i : ι, lam i • dC i = 0

theorem isEnergyCasimirEquilibrium_def {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module R V]
    (dF : V) (dC : ι → V) (lam : ι → R) :
    IsEnergyCasimirEquilibrium dF dC lam = (dF + ∑ i : ι, lam i • dC i = 0) := rfl

end EnergyCasimirDef

/-! ### The Landau Collision Tensor and Continuous Bracket -/

section ContinuousLandau

/-- The Landau collision tensor
`U_{ij}(w) = |w|^{-3} (\delta_{ij} - w_i w_j / |w|^2)` on `\mathbb{R}^d`
(totalized to `0` at `w = 0`). -/
@[expose] noncomputable def landauTensor {d : ℕ} (w : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  let n2 := dotProduct w w
  let n := Real.sqrt n2
  Matrix.of fun i j ↦ (1 / n ^ 3) * ((if i = j then (1 : ℝ) else 0) - w i * w j / n2)

theorem landauTensor_apply {d : ℕ} (w : Fin d → ℝ) (i j : Fin d) :
    landauTensor w i j =
      (1 / (Real.sqrt (dotProduct w w)) ^ 3) *
        ((if i = j then (1 : ℝ) else 0) - w i * w j / dotProduct w w) := rfl

@[simp]
theorem landauTensor_zero (d : ℕ) : landauTensor (0 : Fin d → ℝ) = 0 := by
  ext i j
  simp [landauTensor_apply]

private lemma dotProduct_neg_self {d : ℕ} (w : Fin d → ℝ) :
    dotProduct (-w) (-w) = dotProduct w w := by
  simp [dotProduct]

@[simp]
theorem landauTensor_neg {d : ℕ} (w : Fin d → ℝ) :
    landauTensor (-w) = landauTensor w := by
  ext i j
  simp [landauTensor_apply]

theorem landauTensor_transpose {d : ℕ} (w : Fin d → ℝ) :
    (landauTensor w).transpose = landauTensor w := by
  ext i j
  simp only [Matrix.transpose_apply, landauTensor_apply, eq_comm]
  ring

theorem landauTensor_isHermitian {d : ℕ} (w : Fin d → ℝ) :
    (landauTensor w).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact landauTensor_transpose w

private lemma dotProduct_self_eq_zero_iff {d : ℕ} (w : Fin d → ℝ) :
    dotProduct w w = 0 ↔ w = 0 := by
  constructor
  · intro h
    ext i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset (Fin d)), 0 ≤ w j * w j :=
      fun j _ ↦ mul_self_nonneg (w j)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    exact mul_self_eq_zero.mp hi
  · rintro rfl; simp

/-- The relative velocity `w` lies in the kernel of `U(w)`: `U(w) w = 0` for all `w`. -/
@[simp]
theorem landauTensor_mulVec_self {d : ℕ} (w : Fin d → ℝ) :
    (landauTensor w).mulVec w = 0 := by
  by_cases hw : w = 0
  · subst hw; simp
  · have hn2 : dotProduct w w ≠ 0 := mt (dotProduct_self_eq_zero_iff w).mp hw
    ext i
    simp only [Matrix.mulVec, landauTensor_apply, Pi.zero_apply]
    change ∑ j : Fin d,
        (1 / Real.sqrt (dotProduct w w) ^ 3) *
          ((if i = j then (1 : ℝ) else 0) - w i * w j / dotProduct w w) * w j = 0
    have hsum : (∑ j : Fin d,
        (1 / Real.sqrt (dotProduct w w) ^ 3) *
          ((if i = j then (1 : ℝ) else 0) - w i * w j / dotProduct w w) * w j) =
        (1 / Real.sqrt (dotProduct w w) ^ 3) *
          ((∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * w j) -
            (w i / dotProduct w w) * ∑ j : Fin d, w j * w j) := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    have hkron : (∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * w j) = w i := by simp
    have hnorm : (∑ j : Fin d, w j * w j) = dotProduct w w := rfl
    rw [hkron, hnorm, div_mul_cancel₀ _ hn2, sub_self, mul_zero]

/-- On `w ≠ 0`, `|w|^3 U(w)` is idempotent (an orthogonal projection onto `w^\perp`). -/
theorem landauTensor_smul_cube_idempotent {d : ℕ} {w : Fin d → ℝ} (hw : w ≠ 0) :
    let P := (Real.sqrt (dotProduct w w) ^ 3) • landauTensor w
    P * P = P := by
  have hn2_pos : 0 < dotProduct w w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i))
      (Ne.symm (mt (dotProduct_self_eq_zero_iff w).mp hw))
  have hn_pos : 0 < Real.sqrt (dotProduct w w) := Real.sqrt_pos.mpr hn2_pos
  have hn3_ne : Real.sqrt (dotProduct w w) ^ 3 ≠ 0 := pow_ne_zero 3 hn_pos.ne'
  have hn2_ne : dotProduct w w ≠ 0 := hn2_pos.ne'
  dsimp only
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, landauTensor_apply]
  have hentry : ∀ a b : Fin d,
      Real.sqrt (dotProduct w w) ^ 3 *
        ((1 / Real.sqrt (dotProduct w w) ^ 3) *
          ((if a = b then (1 : ℝ) else 0) - w a * w b / dotProduct w w)) =
        (if a = b then (1 : ℝ) else 0) - w a * w b / dotProduct w w := by
    intro a b
    field_simp [hn3_ne]
  simp_rw [hentry]
  have hsum : (∑ k : Fin d,
      ((if i = k then (1 : ℝ) else 0) - w i * w k / dotProduct w w) *
        ((if k = j then (1 : ℝ) else 0) - w k * w j / dotProduct w w)) =
      (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) -
      (w j / dotProduct w w) * (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * w k) -
      (w i / dotProduct w w) * (∑ k : Fin d, w k * (if k = j then (1 : ℝ) else 0)) +
      (w i * w j / (dotProduct w w) ^ 2) * (∑ k : Fin d, w k * w k) := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum]
  have hk1 : (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0)) =
      if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hk2 : (∑ k : Fin d, (if i = k then (1 : ℝ) else 0) * w k) = w i := by simp
  have hk3 : (∑ k : Fin d, w k * (if k = j then (1 : ℝ) else 0)) = w j := by simp
  have hk4 : (∑ k : Fin d, w k * w k) = dotProduct w w := rfl
  rw [hk1, hk2, hk3, hk4]
  field_simp [hn2_ne]
  ring

/-- Quadratic form identity for `U(w)`:
`\xi^T U(w) \xi = |w|^{-3} (|\xi|^2 - (\xi \cdot w)^2 / |w|^2)` for `w ≠ 0`. -/
theorem dotProduct_landauTensor_mulVec_eq {d : ℕ} {w : Fin d → ℝ} (_hw : w ≠ 0) (ξ : Fin d → ℝ) :
    dotProduct ξ ((landauTensor w).mulVec ξ) =
      (1 / Real.sqrt (dotProduct w w) ^ 3) *
        (dotProduct ξ ξ - (dotProduct ξ w) ^ 2 / dotProduct w w) := by
  have h1 : (∑ i : Fin d, ξ i * ∑ j : Fin d,
      (1 / Real.sqrt (dotProduct w w) ^ 3) *
        ((if i = j then (1 : ℝ) else 0) - w i * w j / dotProduct w w) * ξ j) =
      (1 / Real.sqrt (dotProduct w w) ^ 3) *
        ((∑ i : Fin d, ξ i * ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * ξ j) -
          (∑ i : Fin d, ξ i * w i) * (∑ j : Fin d, w j * ξ j) / dotProduct w w) := by
    have hR : (1 / Real.sqrt (dotProduct w w) ^ 3) *
        ((∑ i : Fin d, ξ i * ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * ξ j) -
          (∑ i : Fin d, ξ i * w i) * (∑ j : Fin d, w j * ξ j) / dotProduct w w) =
        ∑ i : Fin d, ∑ j : Fin d,
          ξ i * ((1 / Real.sqrt (dotProduct w w) ^ 3) *
            ((if i = j then (1 : ℝ) else 0) - w i * w j / dotProduct w w) * ξ j) := by
      rw [mul_sub, Finset.mul_sum, Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
      simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hR]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
  have hdiag : (∑ i : Fin d, ξ i * ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * ξ j) =
      ∑ i : Fin d, ξ i * ξ i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hcomm : (∑ j : Fin d, w j * ξ j) = ∑ i : Fin d, ξ i * w i := by
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  calc
    dotProduct ξ ((landauTensor w).mulVec ξ)
      = ∑ i : Fin d, ξ i * ∑ j : Fin d,
          (1 / Real.sqrt (dotProduct w w) ^ 3) *
            ((if i = j then (1 : ℝ) else 0) - w i * w j / dotProduct w w) * ξ j := by
          simp [dotProduct, Matrix.mulVec, landauTensor_apply]
    _ = (1 / Real.sqrt (dotProduct w w) ^ 3) *
          ((∑ i : Fin d, ξ i * ∑ j : Fin d, (if i = j then (1 : ℝ) else 0) * ξ j) -
            (∑ i : Fin d, ξ i * w i) * (∑ j : Fin d, w j * ξ j) / dotProduct w w) := h1
    _ = (1 / Real.sqrt (dotProduct w w) ^ 3) *
          (dotProduct ξ ξ - (dotProduct ξ w) ^ 2 / dotProduct w w) := by
          rw [hdiag, hcomm]
          simp [dotProduct, sq]

/-- The Landau tensor `U(w)` is positive semi-definite on `\mathbb{R}^d` for every `w`. -/
theorem dotProduct_landauTensor_mulVec_nonneg {d : ℕ} (w ξ : Fin d → ℝ) :
    0 ≤ dotProduct ξ ((landauTensor w).mulVec ξ) := by
  by_cases hw : w = 0
  · subst hw; simp
  · rw [dotProduct_landauTensor_mulVec_eq hw]
    have hn2_pos : 0 < dotProduct w w :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i))
        (Ne.symm (mt (dotProduct_self_eq_zero_iff w).mp hw))
    have hcs : (dotProduct ξ w) ^ 2 ≤ dotProduct ξ ξ * dotProduct w w := by
      simpa only [dotProduct, sq] using
        (Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) ξ w)
    have hdiv : (dotProduct ξ w) ^ 2 / dotProduct w w ≤ dotProduct ξ ξ :=
      (div_le_iff₀ hn2_pos).mpr hcs
    exact mul_nonneg (one_div_nonneg.mpr (pow_nonneg (Real.sqrt_nonneg _) 3)) (sub_nonneg.mpr hdiv)

/-- `landauTensor w` is a positive semi-definite real matrix (`Matrix.PosSemidef`). -/
theorem landauTensor_posSemidef {d : ℕ} (w : Fin d → ℝ) :
    (landauTensor w).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨landauTensor_isHermitian w, fun ξ ↦ ?_⟩
  rw [star_trivial]
  exact dotProduct_landauTensor_mulVec_nonneg w ξ

/-- The Boltzmann entropy functional `S[f] = -\int f(v) \log f(v) \, dv` (Eq. 14). -/
@[expose] noncomputable def continuousEntropy {d : ℕ} (f : (Fin d → ℝ) → ℝ) : ℝ :=
  -∫ v : Fin d → ℝ, f v * Real.log (f v)

theorem continuousEntropy_def {d : ℕ} (f : (Fin d → ℝ) → ℝ) :
    continuousEntropy f = -∫ v : Fin d → ℝ, f v * Real.log (f v) := rfl

/-- The continuous Landau metric bracket
`(A, B) = \frac{1}{2} \iint (\nabla A_f(v) - \nabla A_f(v'))^T f(v) U(v - v') f(v')
(\nabla B_f(v) - \nabla B_f(v')) \, dv \, dv'` (Eq. 15). -/
@[expose] noncomputable def continuousLandauBracket {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (dA dB : (Fin d → ℝ) → (Fin d → ℝ)) : ℝ :=
  (1 / 2 : ℝ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
    f p.1 * f p.2 *
      dotProduct (dA p.1 - dA p.2) ((landauTensor (p.1 - p.2)).mulVec (dB p.1 - dB p.2))

theorem continuousLandauBracket_def {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (dA dB : (Fin d → ℝ) → (Fin d → ℝ)) :
    continuousLandauBracket f dA dB =
      (1 / 2 : ℝ) * ∫ p : (Fin d → ℝ) × (Fin d → ℝ),
        f p.1 * f p.2 *
          dotProduct (dA p.1 - dA p.2) ((landauTensor (p.1 - p.2)).mulVec (dB p.1 - dB p.2)) := rfl

/-- Symmetry `(A, B) = (B, A)` of the continuous Landau metric bracket. -/
theorem continuousLandauBracket_symm {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (dA dB : (Fin d → ℝ) → (Fin d → ℝ)) :
    continuousLandauBracket f dA dB = continuousLandauBracket f dB dA := by
  simp only [continuousLandauBracket_def]
  congr 2
  ext p
  have hsymm : dotProduct (dA p.1 - dA p.2) ((landauTensor (p.1 - p.2)).mulVec (dB p.1 - dB p.2)) =
      dotProduct (dB p.1 - dB p.2) ((landauTensor (p.1 - p.2)).mulVec (dA p.1 - dA p.2)) := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      landauTensor_transpose, dotProduct_comm]
  rw [hsymm]

/-- Positive semi-definiteness `(A, A) ≥ 0` of the continuous Landau metric bracket for `f ≥ 0`. -/
theorem continuousLandauBracket_self_nonneg {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    (hf : ∀ v, 0 ≤ f v) (dA : (Fin d → ℝ) → (Fin d → ℝ)) :
    0 ≤ continuousLandauBracket f dA dA := by
  rw [continuousLandauBracket_def]
  refine mul_nonneg (by norm_num) (MeasureTheory.integral_nonneg fun p ↦ ?_)
  exact mul_nonneg (mul_nonneg (hf p.1) (hf p.2))
    (dotProduct_landauTensor_mulVec_nonneg (p.1 - p.2) (dA p.1 - dA p.2))

/-- Continuous total mass `\mathcal{M}[f] = m \int f(v)\,dv` (Eq. 17). -/
@[expose] noncomputable def continuousMass {d : ℕ} (m : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  m * ∫ v : Fin d → ℝ, f v

/-- Continuous total momentum `\mathcal{P}_k[f] = m \int v_k f(v)\,dv` (Eq. 17). -/
@[expose] noncomputable def continuousMomentum {d : ℕ} (m : ℝ) (f : (Fin d → ℝ) → ℝ)
    (k : Fin d) : ℝ :=
  m * ∫ v : Fin d → ℝ, v k * f v

/-- Continuous total kinetic energy `\mathcal{E}[f] = m \int |v|^2 f(v)\,dv` (Eq. 17). -/
@[expose] noncomputable def continuousEnergy {d : ℕ} (m : ℝ) (f : (Fin d → ℝ) → ℝ) : ℝ :=
  m * ∫ v : Fin d → ℝ, dotProduct v v * f v

/-- Mass `M[f] = m \int f \, dv` (`\delta M / \delta f = m`, gradient `0`) is a Casimir of the
continuous Landau metric bracket. -/
theorem continuousLandauBracket_mass_eq_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (dA : (Fin d → ℝ) → (Fin d → ℝ)) :
    continuousLandauBracket f dA (fun _ ↦ 0) = 0 := by
  simp [continuousLandauBracket_def]

/-- Velocity gradient of the functional derivative `\delta \mathcal{M}/\delta f(v) = m` vanishes,
so `(A, \mathcal{M}) = 0`. -/
theorem continuousLandauBracket_grad_mass_eq_zero {d : ℕ} (m : ℝ) (f : (Fin d → ℝ) → ℝ)
    (dA : (Fin d → ℝ) → (Fin d → ℝ)) :
    continuousLandauBracket f dA (PaperLib.Dynamics.grad (fun _ : Fin d → ℝ ↦ m)) = 0 := by
  have hg : PaperLib.Dynamics.grad (fun _ : Fin d → ℝ ↦ m) = fun _ ↦ 0 := by
    ext v i; exact congrFun (PaperLib.Dynamics.grad_const m v) i
  rw [hg]
  exact continuousLandauBracket_mass_eq_zero f dA

/-- Momentum `P_k[f] = m \int v_k f \, dv` (`\nabla (\delta P_k / \delta f) = m e_k`) is a
Casimir of the continuous Landau metric bracket. -/
theorem continuousLandauBracket_momentum_eq_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (dA : (Fin d → ℝ) → (Fin d → ℝ)) (c : Fin d → ℝ) :
    continuousLandauBracket f dA (fun _ ↦ c) = 0 := by
  simp [continuousLandauBracket_def]

/-- Velocity gradient of `\delta \mathcal{P}_k/\delta f(v) = m v_k` is constant `m e_k`,
so `(A, \mathcal{P}_k) = 0`. -/
theorem continuousLandauBracket_grad_momentum_eq_zero {d : ℕ} (m : ℝ) (k : Fin d)
    (f : (Fin d → ℝ) → ℝ) (dA : (Fin d → ℝ) → (Fin d → ℝ)) :
    continuousLandauBracket f dA
      (PaperLib.Dynamics.grad (fun v : Fin d → ℝ ↦ m * v k)) = 0 := by
  have hg : PaperLib.Dynamics.grad (fun v : Fin d → ℝ ↦ m * v k) =
      fun _ ↦ m • Pi.single k (1 : ℝ) := by
    ext v i
    have hsm := congrFun (PaperLib.Dynamics.grad_const_smul m (fun u : Fin d → ℝ ↦ u k) v) i
    have hco := congrFun (PaperLib.Dynamics.grad_coord k v) i
    rw [hsm, Pi.smul_apply, smul_eq_mul, hco]; rfl
  exact (congrArg (continuousLandauBracket f dA) hg).trans
    (continuousLandauBracket_momentum_eq_zero f dA _)

/-- Kinetic energy `E[f] = m \int |v|^2 f \, dv` (`\nabla (\delta E / \delta f) = 2 m v`) is a
Casimir of the continuous Landau metric bracket because `U(v - v')(v - v') = 0`. -/
theorem continuousLandauBracket_energy_eq_zero {d : ℕ} (f : (Fin d → ℝ) → ℝ)
    (dA : (Fin d → ℝ) → (Fin d → ℝ)) (c : ℝ) :
    continuousLandauBracket f dA (fun v ↦ c • v) = 0 := by
  simp only [continuousLandauBracket_def]
  have hzero : (fun p : (Fin d → ℝ) × (Fin d → ℝ) ↦
      f p.1 * f p.2 *
        dotProduct (dA p.1 - dA p.2)
          ((landauTensor (p.1 - p.2)).mulVec (c • p.1 - c • p.2))) = fun _ ↦ 0 := by
    ext p
    have hsmul : c • p.1 - c • p.2 = c • (p.1 - p.2) := (smul_sub c p.1 p.2).symm
    rw [hsmul, Matrix.mulVec_smul, landauTensor_mulVec_self, smul_zero, dotProduct_zero, mul_zero]
  rw [hzero, MeasureTheory.integral_zero, mul_zero]

/-- Velocity gradient of `\delta \mathcal{E}/\delta f(v) = m |v|^2` equals `2 m v`,
so `(A, \mathcal{E}) = 0`. -/
theorem continuousLandauBracket_grad_energy_eq_zero {d : ℕ} (m : ℝ)
    (f : (Fin d → ℝ) → ℝ) (dA : (Fin d → ℝ) → (Fin d → ℝ)) :
    continuousLandauBracket f dA
      (PaperLib.Dynamics.grad (fun v : Fin d → ℝ ↦ m * dotProduct v v)) = 0 := by
  have hg : PaperLib.Dynamics.grad (fun v : Fin d → ℝ ↦ m * dotProduct v v) =
      fun v ↦ (2 * m) • v := by
    ext v i
    have hcoord : ∀ j : Fin d, DifferentiableAt ℝ (fun u : Fin d → ℝ ↦ u j) v :=
      fun j ↦ differentiableAt_apply j v
    have hdiff : ∀ j : Fin d, DifferentiableAt ℝ (fun u : Fin d → ℝ ↦ u j * u j) v :=
      fun j ↦ (hcoord j).mul (hcoord j)
    have hdot : (fun u : Fin d → ℝ ↦ dotProduct u u) = fun u ↦ ∑ j : Fin d, u j * u j := rfl
    have hpartial : PaperLib.Dynamics.partialDeriv i (fun u : Fin d → ℝ ↦ dotProduct u u) v =
        2 * v i := by
      rw [hdot, PaperLib.Dynamics.partialDeriv_finset_sum Finset.univ i fun j _ ↦ hdiff j]
      have hterm : ∀ j : Fin d,
          PaperLib.Dynamics.partialDeriv i (fun u : Fin d → ℝ ↦ u j * u j) v =
            if i = j then 2 * v j else 0 := fun j ↦ by
        rw [PaperLib.Dynamics.partialDeriv_mul i (hcoord j) (hcoord j)]
        by_cases hij : i = j
        · subst hij
          rw [PaperLib.Dynamics.partialDeriv_coord_self, ite_eq_left rfl]
          ring
        · rw [PaperLib.Dynamics.partialDeriv_coord_of_ne hij, ite_eq_right hij]
          ring
      simp_rw [hterm]
      simp
    simp only [PaperLib.Dynamics.grad_apply, PaperLib.Dynamics.partialDeriv_const_mul,
      Pi.smul_apply, smul_eq_mul]
    rw [hpartial]
    ring
  rw [hg]
  exact continuousLandauBracket_energy_eq_zero f dA (2 * m)

/-- Maxwellian equilibrium distribution
`f_{eq}(v) = \exp(-(\lambda_M m + 2 \lambda_P \cdot m v + \lambda_E m |v|^2))`. -/
@[expose] noncomputable def maxwellianDistribution {d : ℕ} (m lamM : ℝ) (lamP : Fin d → ℝ)
    (lamE : ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.exp (-(lamM * m + 2 * dotProduct lamP (m • v) + lamE * m * dotProduct v v))

theorem maxwellianDistribution_apply {d : ℕ} (m lamM : ℝ) (lamP : Fin d → ℝ) (lamE : ℝ)
    (v : Fin d → ℝ) :
    maxwellianDistribution m lamM lamP lamE v =
      Real.exp (-(lamM * m + 2 * dotProduct lamP (m • v) + lamE * m * dotProduct v v)) := rfl

/-- Continuous energy-Casimir equilibrium characterization: for particle mass `m ≠ 0` and a
positive distribution `f_{eq}(v) > 0`, the variational stationarity condition
`-(1 + \log f_{eq}(v)) + \lambda_{\mathcal{M}} m + \lambda_{\mathcal{P}} \cdot (m v) +
\lambda_{\mathcal{E}} m |v|^2 = 0` holds if and only if `f_{eq}` is a Maxwellian distribution
with `\lambda_M = m^{-1} - \lambda_{\mathcal{M}}`, `\lambda_P = -\frac{1}{2}\lambda_{\mathcal{P}}`,
and `\lambda_E = -\lambda_{\mathcal{E}}`. -/
theorem continuousEnergyCasimir_iff_maxwellian {d : ℕ} {m : ℝ} (hm : m ≠ 0)
    {f : (Fin d → ℝ) → ℝ} (hf : ∀ v, 0 < f v)
    (lamM' : ℝ) (lamP' : Fin d → ℝ) (lamE' : ℝ) :
    (∀ v : Fin d → ℝ,
      -(1 + Real.log (f v)) + lamM' * m + dotProduct lamP' (m • v) +
        lamE' * m * dotProduct v v = 0) ↔
      f = maxwellianDistribution m (m⁻¹ - lamM') ((-(1 / 2 : ℝ)) • lamP') (-lamE') := by
  constructor
  · intro h
    ext v
    have hv := h v
    have hlog : Real.log (f v) =
        -((m⁻¹ - lamM') * m + 2 * dotProduct (((-(1 / 2 : ℝ)) • lamP')) (m • v) +
          (-lamE') * m * dotProduct v v) := by
      have h1 : Real.log (f v) =
          -1 + lamM' * m + dotProduct lamP' (m • v) + lamE' * m * dotProduct v v := by
        linarith
      rw [h1, smul_dotProduct, smul_eq_mul]
      have hinv : m⁻¹ * m = 1 := inv_mul_cancel₀ hm
      linear_combination hinv
    rw [maxwellianDistribution_apply, ← hlog, Real.exp_log (hf v)]
  · rintro rfl v
    rw [maxwellianDistribution_apply, Real.log_exp, smul_dotProduct, smul_eq_mul]
    have hinv : m⁻¹ * m = 1 := inv_mul_cancel₀ hm
    linear_combination hinv

/-! ### Smooth Observable Algebra and Non-Degenerate Metriplectic Witnesses -/

/-- Smooth (`C^∞`) observable algebra `C^∞(ℝ^n, ℝ)` equipped with pointwise ring, algebra,
and partial-order operations. -/
structure SmoothObservable (n : ℕ) where
  /-- Underlying smooth scalar function on `ℝ^n`. -/
  toFun : (Fin n → ℝ) → ℝ
  /-- Smoothness (`C^∞`) regularity. -/
  contDiff : ContDiff ℝ ∞ toFun

instance {n : ℕ} : FunLike (SmoothObservable n) (Fin n → ℝ) ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

@[ext]
theorem SmoothObservable.ext {n : ℕ} {f g : SmoothObservable n} (h : ∀ x, f x = g x) :
    f = g :=
  DFunLike.ext f g h

instance {n : ℕ} : Zero (SmoothObservable n) := ⟨⟨0, contDiff_const⟩⟩
instance {n : ℕ} : One (SmoothObservable n) := ⟨⟨1, contDiff_const⟩⟩
instance {n : ℕ} : Add (SmoothObservable n) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x + g x, ContDiff.add f.contDiff g.contDiff⟩⟩
instance {n : ℕ} : Sub (SmoothObservable n) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x - g x, ContDiff.sub f.contDiff g.contDiff⟩⟩
instance {n : ℕ} : Neg (SmoothObservable n) :=
  ⟨fun f ↦ ⟨fun x ↦ -f x, ContDiff.neg f.contDiff⟩⟩
instance {n : ℕ} : Mul (SmoothObservable n) :=
  ⟨fun f g ↦ ⟨fun x ↦ f x * g x, ContDiff.mul f.contDiff g.contDiff⟩⟩
instance {n : ℕ} : SMul ℝ (SmoothObservable n) :=
  ⟨fun r f ↦ ⟨fun x ↦ r * f x, ContDiff.mul contDiff_const f.contDiff⟩⟩

@[simp] theorem SmoothObservable.coe_zero {n : ℕ} :
    ((0 : SmoothObservable n) : (Fin n → ℝ) → ℝ) = 0 := rfl
@[simp] theorem SmoothObservable.coe_one {n : ℕ} :
    ((1 : SmoothObservable n) : (Fin n → ℝ) → ℝ) = 1 := rfl
@[simp] theorem SmoothObservable.coe_add {n : ℕ} (f g : SmoothObservable n) :
    ((f + g : SmoothObservable n) : (Fin n → ℝ) → ℝ) = fun x ↦ f x + g x := rfl
@[simp] theorem SmoothObservable.coe_sub {n : ℕ} (f g : SmoothObservable n) :
    ((f - g : SmoothObservable n) : (Fin n → ℝ) → ℝ) = fun x ↦ f x - g x := rfl
@[simp] theorem SmoothObservable.coe_neg {n : ℕ} (f : SmoothObservable n) :
    ((-f : SmoothObservable n) : (Fin n → ℝ) → ℝ) = fun x ↦ -f x := rfl
@[simp] theorem SmoothObservable.coe_mul {n : ℕ} (f g : SmoothObservable n) :
    ((f * g : SmoothObservable n) : (Fin n → ℝ) → ℝ) = fun x ↦ f x * g x := rfl
@[simp] theorem SmoothObservable.coe_smul {n : ℕ} (r : ℝ) (f : SmoothObservable n) :
    ((r • f : SmoothObservable n) : (Fin n → ℝ) → ℝ) = fun x ↦ r * f x := rfl

instance {n : ℕ} : CommRing (SmoothObservable n) where
  add_assoc a b c := by ext x; simp [add_assoc]
  zero_add a := by ext x; simp
  add_zero a := by ext x; simp
  nsmul := nsmulRec
  add_comm a b := by ext x; simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext x; simp
  mul_assoc a b c := by ext x; simp [mul_assoc]
  one_mul a := by ext x; simp
  mul_one a := by ext x; simp
  left_distrib a b c := by ext x; simp [mul_add]
  right_distrib a b c := by ext x; simp [add_mul]
  zero_mul a := by ext x; simp
  mul_zero a := by ext x; simp
  npow := npowRec
  mul_comm a b := by ext x; simp [mul_comm]

instance {n : ℕ} : Algebra ℝ (SmoothObservable n) where
  algebraMap :=
    { toFun r := ⟨fun _ ↦ r, contDiff_const⟩
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl }
  commutes' _ _ := by ext x; simp [mul_comm]
  smul_def' _ _ := rfl

instance {n : ℕ} : PartialOrder (SmoothObservable n) :=
  PartialOrder.lift (fun f : SmoothObservable n ↦ (f : (Fin n → ℝ) → ℝ)) DFunLike.coe_injective

instance {n : ℕ} : IsOrderedAddMonoid (SmoothObservable n) where
  add_le_add_left _ _ h c x := add_le_add_left (h x) (c x)

private lemma contDiff_partialDeriv_infty {n : ℕ} {f : (Fin n → ℝ) → ℝ}
    (hf : ContDiff ℝ ∞ f) (i : Fin n) :
    ContDiff ℝ ∞ (PaperLib.Dynamics.partialDeriv i f) := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  let ev : ((Fin n → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ :=
    ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))
  exact ev.contDiff.comp hf'

/-- Smoothness of the constant-matrix noncanonical bracket on `SmoothObservable n`. -/
theorem contDiff_constBracket_infty {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (f g : SmoothObservable n) :
    ContDiff ℝ ∞ (PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ A) f g) := by
  have heq : PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ A) f g =
      fun x ↦ ∑ i : Fin n, ∑ j : Fin n,
        A i j * (PaperLib.Dynamics.partialDeriv i f x * PaperLib.Dynamics.partialDeriv j g x) := by
    ext x
    simp only [PaperLib.Dynamics.noncanonicalBracket_apply, dotProduct, Matrix.mulVec,
      PaperLib.Dynamics.grad_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    contDiff_const.mul ((contDiff_partialDeriv_infty f.contDiff i).mul
      (contDiff_partialDeriv_infty g.contDiff j))

/-- Canonical `MetriplecticBracketSystem` on `SmoothObservable n` induced by a constant
skew-symmetric matrix `J` (`Jᵀ = -J`) and a constant symmetric positive semi-definite matrix
`M` (`Mᵀ = M`, `M.PosSemidef`). -/
@[expose] noncomputable def constMetriplecticBracketSystem {n : ℕ}
    (J M : Matrix (Fin n) (Fin n) ℝ) (hJ : J.transpose = -J)
    (hM_symm : M.transpose = M) (hM_psd : M.PosSemidef) :
    MetriplecticBracketSystem ℝ (SmoothObservable n) where
  poisson :=
    LinearMap.mk₂ ℝ
      (fun f g : SmoothObservable n ↦
        ⟨PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f g,
          contDiff_constBracket_infty J f g⟩)
      (fun f₁ f₂ g ↦ by
        ext x
        have h₁ : DifferentiableAt ℝ (f₁ : (Fin n → ℝ) → ℝ) x :=
          (f₁.contDiff.differentiable (by simp)).differentiableAt
        have h₂ : DifferentiableAt ℝ (f₂ : (Fin n → ℝ) → ℝ) x :=
          (f₂.contDiff.differentiable (by simp)).differentiableAt
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) (fun y ↦ f₁ y + f₂ y) g x =
          PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f₁ g x +
            PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f₂ g x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_add h₁ h₂, add_dotProduct])
      (fun r f g ↦ by
        ext x
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) (fun y ↦ r * f y) g x =
          r * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f g x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_const_smul, smul_dotProduct, smul_eq_mul])
      (fun f g₁ g₂ ↦ by
        ext x
        have h₁ : DifferentiableAt ℝ (g₁ : (Fin n → ℝ) → ℝ) x :=
          (g₁.contDiff.differentiable (by simp)).differentiableAt
        have h₂ : DifferentiableAt ℝ (g₂ : (Fin n → ℝ) → ℝ) x :=
          (g₂.contDiff.differentiable (by simp)).differentiableAt
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f (fun y ↦ g₁ y + g₂ y) x =
          PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f g₁ x +
            PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f g₂ x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_add h₁ h₂, Matrix.mulVec_add, dotProduct_add])
      (fun r f g ↦ by
        ext x
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f (fun y ↦ r * g y) x =
          r * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f g x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_const_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])
  metric :=
    LinearMap.mk₂ ℝ
      (fun f g : SmoothObservable n ↦
        ⟨PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f g,
          contDiff_constBracket_infty M f g⟩)
      (fun f₁ f₂ g ↦ by
        ext x
        have h₁ : DifferentiableAt ℝ (f₁ : (Fin n → ℝ) → ℝ) x :=
          (f₁.contDiff.differentiable (by simp)).differentiableAt
        have h₂ : DifferentiableAt ℝ (f₂ : (Fin n → ℝ) → ℝ) x :=
          (f₂.contDiff.differentiable (by simp)).differentiableAt
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) (fun y ↦ f₁ y + f₂ y) g x =
          PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f₁ g x +
            PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f₂ g x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_add h₁ h₂, add_dotProduct])
      (fun r f g ↦ by
        ext x
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) (fun y ↦ r * f y) g x =
          r * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f g x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_const_smul, smul_dotProduct, smul_eq_mul])
      (fun f g₁ g₂ ↦ by
        ext x
        have h₁ : DifferentiableAt ℝ (g₁ : (Fin n → ℝ) → ℝ) x :=
          (g₁.contDiff.differentiable (by simp)).differentiableAt
        have h₂ : DifferentiableAt ℝ (g₂ : (Fin n → ℝ) → ℝ) x :=
          (g₂.contDiff.differentiable (by simp)).differentiableAt
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f (fun y ↦ g₁ y + g₂ y) x =
          PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f g₁ x +
            PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f g₂ x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_add h₁ h₂, Matrix.mulVec_add, dotProduct_add])
      (fun r f g ↦ by
        ext x
        change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f (fun y ↦ r * g y) x =
          r * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f g x
        simp only [PaperLib.Dynamics.noncanonicalBracket_apply]
        rw [PaperLib.Dynamics.grad_const_smul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul])
  poisson_antisymm f g := by
    ext x
    exact PaperLib.Dynamics.IsSkewSymmetricOperatorField.noncanonicalBracket_swap
      (J := fun _ ↦ J) (fun _ ↦ hJ) f g x
  poisson_jacobi f g h := by
    ext x
    have hf2 : ContDiff ℝ 2 (f : (Fin n → ℝ) → ℝ) := f.contDiff.of_le (by simp)
    have hg2 : ContDiff ℝ 2 (g : (Fin n → ℝ) → ℝ) := g.contDiff.of_le (by simp)
    have hh2 : ContDiff ℝ 2 (h : (Fin n → ℝ) → ℝ) := h.contDiff.of_le (by simp)
    exact PaperLib.Dynamics.satisfiesJacobiIdentity_const_of_transpose_eq_neg hJ
      f g h hf2 hg2 hh2 x
  poisson_leibniz f g h := by
    ext x
    have hf : DifferentiableAt ℝ (f : (Fin n → ℝ) → ℝ) x :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    have hg : DifferentiableAt ℝ (g : (Fin n → ℝ) → ℝ) x :=
      (g.contDiff.differentiable (by simp)).differentiableAt
    have hL := PaperLib.Dynamics.noncanonicalBracket_mul_left (fun _ ↦ J) (g := h) hf hg
    change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) (fun y ↦ f y * g y) h x =
      f x * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) g h x +
        g x * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f h x
    rw [hL, mul_comm (g x) _, mul_comm (f x) _]
    ring
  metric_symm f g := by
    ext x
    change dotProduct (PaperLib.Dynamics.grad f x) (M.mulVec (PaperLib.Dynamics.grad g x)) =
      dotProduct (PaperLib.Dynamics.grad g x) (M.mulVec (PaperLib.Dynamics.grad f x))
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_symm, dotProduct_comm]
  metric_self_nonneg f x := by
    change 0 ≤ dotProduct (PaperLib.Dynamics.grad f x) (M.mulVec (PaperLib.Dynamics.grad f x))
    simpa [star_trivial] using hM_psd.dotProduct_mulVec_nonneg (PaperLib.Dynamics.grad f x)
  metric_leibniz f g h := by
    ext x
    have hf : DifferentiableAt ℝ (f : (Fin n → ℝ) → ℝ) x :=
      (f.contDiff.differentiable (by simp)).differentiableAt
    have hg : DifferentiableAt ℝ (g : (Fin n → ℝ) → ℝ) x :=
      (g.contDiff.differentiable (by simp)).differentiableAt
    have hL := PaperLib.Dynamics.noncanonicalBracket_mul_left (fun _ ↦ M) (g := h) hf hg
    change PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) (fun y ↦ f y * g y) h x =
      f x * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) g h x +
        g x * PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f h x
    rw [hL, mul_comm (g x) _, mul_comm (f x) _]
    ring

@[simp]
theorem constMetriplecticBracketSystem_poisson_apply {n : ℕ}
    (J M : Matrix (Fin n) (Fin n) ℝ) (hJ : J.transpose = -J)
    (hM_symm : M.transpose = M) (hM_psd : M.PosSemidef)
    (f g : SmoothObservable n) (x : Fin n → ℝ) :
    (constMetriplecticBracketSystem J M hJ hM_symm hM_psd).poisson f g x =
      PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ J) f g x := rfl

@[simp]
theorem constMetriplecticBracketSystem_metric_apply {n : ℕ}
    (J M : Matrix (Fin n) (Fin n) ℝ) (hJ : J.transpose = -J)
    (hM_symm : M.transpose = M) (hM_psd : M.PosSemidef)
    (f g : SmoothObservable n) (x : Fin n → ℝ) :
    (constMetriplecticBracketSystem J M hJ hM_symm hM_psd).metric f g x =
      PaperLib.Dynamics.noncanonicalBracket (fun _ ↦ M) f g x := rfl

/-- Non-degenerate 2-particle metriplectic system on `SmoothObservable 2` built from `U(e_0)` with
`e_0 = (1, 0) \in \mathbb{R}^2`, witnessing a genuine `MetriplecticBracketSystem` (including
Jacobi identity and Leibniz' rule for both brackets) with zero Poisson bracket and nonzero
positive semi-definite metric bracket. -/
noncomputable def landauTwoParticleBracketSystem :
    MetriplecticBracketSystem ℝ (SmoothObservable 2) :=
  constMetriplecticBracketSystem 0 (landauTensor (![1, 0] : Fin 2 → ℝ))
    (by ext i j; simp)
    (landauTensor_transpose ![1, 0])
    (landauTensor_posSemidef ![1, 0])

/-- Smooth coordinate observable `x ↦ x i` on `ℝ^n`. -/
@[expose] def SmoothObservable.coord {n : ℕ} (i : Fin n) : SmoothObservable n :=
  ⟨fun x ↦ x i, (ContinuousLinearMap.proj (R := ℝ) (ι := Fin n) (φ := fun _ ↦ ℝ) i).contDiff⟩

@[simp]
theorem SmoothObservable.coord_apply {n : ℕ} (i : Fin n) (x : Fin n → ℝ) :
    SmoothObservable.coord i x = x i := rfl

private def skewMatrix3D : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then -1 else if i = 1 ∧ j = 0 then 1 else 0

private lemma skewMatrix3D_transpose : skewMatrix3D.transpose = -skewMatrix3D := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [skewMatrix3D]

/-- Non-degenerate 3-component metriplectic system on `SmoothObservable 3` with BOTH a nonzero
antisymmetric Poisson bracket satisfying the Jacobi identity and Leibniz' rule, and a nonzero
symmetric positive semi-definite metric bracket built from `U(e₀)` satisfying Leibniz' rule,
together with explicit coordinate observables `H = x₀`, `S = x₂` witnessing joint satisfaction
of the First and Second Laws with strict entropy dissipation `\dot{S} = -1 < 0`. -/
noncomputable def landauJointMetriplecticWitness :
    MetriplecticBracketSystem ℝ (SmoothObservable 3) :=
  constMetriplecticBracketSystem skewMatrix3D (landauTensor (![1, 0, 0] : Fin 3 → ℝ))
    skewMatrix3D_transpose
    (landauTensor_transpose ![1, 0, 0])
    (landauTensor_posSemidef ![1, 0, 0])

/-- Non-vacuity and non-degeneracy of `landauJointMetriplecticWitness`: with `H = x₀` and
`S = x₂`, both brackets are nonzero, `S` is a Poisson Casimir, `H` is a metric Casimir,
`\dot{H} = 0`, and entropy strictly dissipates (`(\dot{S})(x) = -1 < 0` everywhere). -/
theorem landauJointMetriplecticWitness_props :
    let sys := landauJointMetriplecticWitness
    let H : SmoothObservable 3 := SmoothObservable.coord 0
    let S : SmoothObservable 3 := SmoothObservable.coord 2
    sys.poisson (SmoothObservable.coord 0) (SmoothObservable.coord 1) ≠ 0 ∧
      IsPoissonCasimir sys S ∧
      IsMetricCasimir sys H ∧
      metriplecticEvolution sys H S H = 0 ∧
      metriplecticEvolution sys H S S ≤ 0 ∧
      ∀ x : Fin 3 → ℝ, metriplecticEvolution sys H S S x = -1 := by
  dsimp only
  have hgrad : ∀ k : Fin 3, ∀ x : Fin 3 → ℝ,
      PaperLib.Dynamics.grad (SmoothObservable.coord k) x = Pi.single k (1 : ℝ) := fun k x ↦ by
    change PaperLib.Dynamics.grad (fun y : Fin 3 → ℝ ↦ y k) x = Pi.single k (1 : ℝ)
    exact PaperLib.Dynamics.grad_coord k x
  have hPne : landauJointMetriplecticWitness.poisson
      (SmoothObservable.coord 0) (SmoothObservable.coord 1) ≠ 0 := by
    intro h
    have hx := DFunLike.congr_fun h 0
    rw [landauJointMetriplecticWitness, constMetriplecticBracketSystem_poisson_apply] at hx
    simp only [PaperLib.Dynamics.noncanonicalBracket_apply, hgrad, SmoothObservable.coe_zero,
      Pi.zero_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, Pi.single_apply,
      skewMatrix3D, Matrix.of_apply] at hx
    norm_num at hx
  have hS : IsPoissonCasimir landauJointMetriplecticWitness (SmoothObservable.coord 2) := by
    intro A
    ext x
    rw [landauJointMetriplecticWitness, constMetriplecticBracketSystem_poisson_apply]
    simp only [PaperLib.Dynamics.noncanonicalBracket_apply, hgrad, SmoothObservable.coe_zero,
      Pi.zero_apply, dotProduct, Matrix.mulVec, Fin.sum_univ_three, Fin.isValue, Pi.single_apply,
      skewMatrix3D, Matrix.of_apply]
    norm_num
  have hH : IsMetricCasimir landauJointMetriplecticWitness (SmoothObservable.coord 0) := by
    intro A
    ext x
    have hker : (landauTensor (![1, 0, 0] : Fin 3 → ℝ)).mulVec ![1, 0, 0] = 0 :=
      landauTensor_mulVec_self ![1, 0, 0]
    have hpi0 : (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ) = ![1, 0, 0] := by
      ext i; fin_cases i <;> simp
    have hdot : dotProduct (Pi.single 0 (1 : ℝ) : Fin 3 → ℝ)
        ((landauTensor (![1, 0, 0] : Fin 3 → ℝ)).mulVec (PaperLib.Dynamics.grad A x)) = 0 := by
      rw [hpi0, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, landauTensor_transpose,
        dotProduct_comm, hker, dotProduct_zero]
    rw [landauJointMetriplecticWitness, constMetriplecticBracketSystem_metric_apply]
    simp only [PaperLib.Dynamics.noncanonicalBracket_apply, hgrad, hdot, SmoothObservable.coe_zero,
      Pi.zero_apply]
  have hdotH := metriplecticEvolution_hamiltonian_eq_zero landauJointMetriplecticWitness hS hH
  have hdotS := metriplecticEvolution_entropy_nonpos landauJointMetriplecticWitness hS hH
  have hdotS_eq : ∀ x : Fin 3 → ℝ,
      metriplecticEvolution landauJointMetriplecticWitness
        (SmoothObservable.coord 0) (SmoothObservable.coord 2) (SmoothObservable.coord 2) x =
        -1 := by
    intro x
    rw [metriplecticEvolution_entropy_eq_neg landauJointMetriplecticWitness hS hH]
    have hne : (![1, 0, 0] : Fin 3 → ℝ) ≠ 0 := by
      intro h; have h0 := congrFun h 0; norm_num at h0
    have hqd := dotProduct_landauTensor_mulVec_eq hne (![0, 0, 1] : Fin 3 → ℝ)
    have h100 : dotProduct (![1, 0, 0] : Fin 3 → ℝ) ![1, 0, 0] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have h001 : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![0, 0, 1] = 1 := by
      simp [dotProduct, Fin.sum_univ_three]
    have horth : dotProduct (![0, 0, 1] : Fin 3 → ℝ) ![1, 0, 0] = 0 := by
      simp [dotProduct, Fin.sum_univ_three]
    rw [h100, h001, horth, Real.sqrt_one] at hqd
    have hqd1 : dotProduct (![0, 0, 1] : Fin 3 → ℝ)
        ((landauTensor (![1, 0, 0] : Fin 3 → ℝ)).mulVec ![0, 0, 1]) = 1 := by
      rw [hqd]; norm_num
    have hpi2 : (Pi.single 2 (1 : ℝ) : Fin 3 → ℝ) = ![0, 0, 1] := by
      ext i; fin_cases i <;> simp
    change -((landauJointMetriplecticWitness.metric
      (SmoothObservable.coord 2) (SmoothObservable.coord 2)) x) = -1
    rw [landauJointMetriplecticWitness, constMetriplecticBracketSystem_metric_apply,
      PaperLib.Dynamics.noncanonicalBracket_apply, hgrad, hpi2, hqd1]
  exact ⟨hPne, hS, hH, hdotH, hdotS, hdotS_eq⟩

end ContinuousLandau

attribute [nolint defsWithUnderscore]
  MetriplecticBracketSystem.poisson
  MetriplecticBracketSystem.metric
  IsPoissonCasimir
  IsMetricCasimir
  freeEnergy
  metriplecticEvolution
  IsEnergyCasimirEquilibrium
  landauTensor
  continuousEntropy
  continuousLandauBracket
  continuousMass
  continuousMomentum
  continuousEnergy
  maxwellianDistribution
  SmoothObservable.toFun
  instFunLikeSmoothObservableForallFinReal
  instZeroSmoothObservable
  instOneSmoothObservable
  instAddSmoothObservable
  instSubSmoothObservable
  instNegSmoothObservable
  instMulSmoothObservable
  instSMulRealSmoothObservable
  instCommRingSmoothObservable
  instAlgebraRealSmoothObservable
  instPartialOrderSmoothObservable
  constMetriplecticBracketSystem
  landauTwoParticleBracketSystem
  SmoothObservable.coord
  landauJointMetriplecticWitness

end Papers.arxiv_2404_18432

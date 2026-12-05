module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zainab Alalawi, Paolo Bova, Theodor
   Cimpeanu, Alessandro Di Stefano, Manh Hong Duong, Elias Fernandez Domingos, The Anh Han,
   Marcus Krellner, Bianca Ogbo, Simon T. Powers, Filippo Zimmaro, "Trust AI Regulation?
   Discerning users are vital to build trust and effective AI regulation", arXiv:2403.09510
   (v1), https://arxiv.org/abs/2403.09510. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09510.Games
public import Papers.arxiv_2403_09510.StochasticDynamics
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Baseline Replicator Dynamics and Linear Stability Analysis

This module formalizes the equilibrium and linear stability analysis of the baseline
three-population replicator dynamics in `[0, 1]³` from Alalawi et al. (`arXiv:2403.09510v1`,
Section 3.1):

1. **State-space predicates**: unit cube membership `inUnitCube`, vertex points `isVertex`, and
   diagonal Hurwitz linear stability `isHurwitzDiag3`.
2. **Baseline replicator vector field**: `baselineField` and its derivation from
   `multiReplicatorVel` and `baselinePayoff` (`baselineField_eq_multiReplicator`).
3. **Complete classification of equilibria in `[0, 1]³`**: vertex equilibria, uniqueness of
   vertex equilibria for `ε > 0` (`u ≠ cP`), the sharp `u = cP` edge `{1} × [0, 1] × {1}`
   (together with a counterexample to the paper's overbroad `{0, 1} × [0, 1] × {0, 1}` remark),
   and the non-vertex equilibrium `baselineInteriorEquil` for `ε < 0` and `0 < cP < u` (plus the
   `u = cP` and `u < cP` cases).
4. **Fréchet derivative and Jacobian**: `baselineJacobian` proved to be the Fréchet derivative
   `hasFDerivAt_baselineField`.
5. **Linear stability classification**: diagonal Jacobian and characteristic polynomial at vertices,
   `(1, 0, 0)` as the unique Hurwitz vertex for `ε > 0`, `(0, 0, 0)` as the unique Hurwitz vertex
   for `ε < 0`, and instability of `baselineInteriorEquil` via a strictly positive eigenvalue.

All results are proved under standard Lean axioms.
-/

namespace Papers.arxiv_2403_09510

public section

/-! ## Shared State-Space Predicates -/

/-- Membership in the three-dimensional unit cube `[0, 1]³`. -/
def inUnitCube (p : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 1

/-- Definitional equation for `inUnitCube`. -/
theorem inUnitCube_def (p : Fin 3 → ℝ) :
    inUnitCube p = ∀ i : Fin 3, p i ∈ Set.Icc (0 : ℝ) 1 := by
  unfold inUnitCube
  rfl

/-- Coordinatewise characterization of `inUnitCube`. -/
@[simp]
theorem inUnitCube_iff (p : Fin 3 → ℝ) :
    inUnitCube p ↔ ∀ i : Fin 3, 0 ≤ p i ∧ p i ≤ 1 := by
  rw [inUnitCube_def]
  simp [Set.mem_Icc]

/-- Vertex predicate `{0, 1}³` on the three-dimensional unit cube. -/
def isVertex (p : Fin 3 → ℝ) : Prop :=
  ∀ i : Fin 3, p i = 0 ∨ p i = 1

/-- Definitional equation for `isVertex`. -/
theorem isVertex_def (p : Fin 3 → ℝ) :
    isVertex p = ∀ i : Fin 3, p i = 0 ∨ p i = 1 := by
  unfold isVertex
  rfl

/-- Coordinatewise characterization of `isVertex`. -/
@[simp]
theorem isVertex_iff (p : Fin 3 → ℝ) :
    isVertex p ↔ ∀ i : Fin 3, p i = 0 ∨ p i = 1 := by
  rw [isVertex_def]

/-- Every vertex of `{0, 1}³` lies in `[0, 1]³`. -/
theorem isVertex_imp_inUnitCube {p : Fin 3 → ℝ} (hp : isVertex p) : inUnitCube p := by
  rw [inUnitCube_iff]
  rw [isVertex_iff] at hp
  intro i
  rcases hp i with hi | hi <;> simp [hi]

/-- Asymptotic linear stability predicate for a diagonal `3 × 3` Jacobian matrix: `M` is diagonal
and all three diagonal eigenvalues are strictly negative. -/
def isHurwitzDiag3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M.IsDiag ∧ ∀ i : Fin 3, M i i < 0

/-- Definitional equation for `isHurwitzDiag3`. -/
theorem isHurwitzDiag3_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    isHurwitzDiag3 M = (M.IsDiag ∧ ∀ i : Fin 3, M i i < 0) := by
  unfold isHurwitzDiag3
  rfl

/-- Characterization of `isHurwitzDiag3`. -/
theorem isHurwitzDiag3_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    isHurwitzDiag3 M ↔ M.IsDiag ∧ ∀ i : Fin 3, M i i < 0 := by
  rw [isHurwitzDiag3_def]

/-! ## Baseline Replicator Vector Field -/

/-- The right-hand side vector field `F(x, y, z)` of the baseline three-population replicator
dynamics. -/
def baselineField (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * (1 - p 0) * (bU * (p 1 + ε * (1 - p 1))),
    p 1 * (1 - p 1) * (-cP + u * p 0 * p 2),
    p 2 * (1 - p 2) * (-cR - p 0 * (1 - p 1) * v)]

/-- Definitional equation for `baselineField`. -/
theorem baselineField_def (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineField bU ε cP u cR v p =
      ![p 0 * (1 - p 0) * (bU * (p 1 + ε * (1 - p 1))),
        p 1 * (1 - p 1) * (-cP + u * p 0 * p 2),
        p 2 * (1 - p 2) * (-cR - p 0 * (1 - p 1) * v)] := by
  unfold baselineField
  rfl

/-- User coordinate of `baselineField`. -/
@[simp]
theorem baselineField_zero (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineField bU ε cP u cR v p 0 = p 0 * (1 - p 0) * (bU * (p 1 + ε * (1 - p 1))) := by
  rw [baselineField_def]
  rfl

/-- Creator coordinate of `baselineField`. -/
@[simp]
theorem baselineField_one (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineField bU ε cP u cR v p 1 = p 1 * (1 - p 1) * (-cP + u * p 0 * p 2) := by
  rw [baselineField_def]
  rfl

/-- Regulator coordinate of `baselineField`. -/
@[simp]
theorem baselineField_two (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineField bU ε cP u cR v p 2 = p 2 * (1 - p 2) * (-cR - p 0 * (1 - p 1) * v) := by
  rw [baselineField_def]
  rfl

/-- The baseline replicator vector field coincides componentwise with the two-strategy reduction of
`multiReplicatorVel` for the multilinear expected payoffs of `baselinePayoff`. -/
theorem baselineField_eq_multiReplicator (bU ε bP cP bR cR v u : ℝ) (p : Fin 3 → ℝ)
    (i : Fin 3) :
    baselineField bU ε cP u cR v p i =
      multiReplicatorVel
        (fun k a w ↦
          GameTheory.multilinearPayoff (baselinePayoff bU ε bP cP bR cR v u) k
            (Function.update w k (Pi.single a 1)))
        (twoStrategyProfile p) i 0 := by
  rw [twoStrategy_replicator_eq]
  fin_cases i
  · dsimp
    have h0 :
        Function.update (twoStrategyProfile p) 0 (Pi.single (0 : Fin 2) 1) =
          pureUserProfile 0 (p 1) (p 2) := by
      ext k a
      fin_cases k <;> simp
    have h1 :
        Function.update (twoStrategyProfile p) 0 (Pi.single (1 : Fin 2) 1) =
          pureUserProfile 1 (p 1) (p 2) := by
      ext k a
      fin_cases k <;> simp
    rw [baselineField_zero, h0, h1, baseline_user_fitness_diff]
  · dsimp
    have h0 :
        Function.update (twoStrategyProfile p) 1 (Pi.single (0 : Fin 2) 1) =
          pureCreatorProfile (p 0) 0 (p 2) := by
      ext k a
      fin_cases k <;> simp
    have h1 :
        Function.update (twoStrategyProfile p) 1 (Pi.single (1 : Fin 2) 1) =
          pureCreatorProfile (p 0) 1 (p 2) := by
      ext k a
      fin_cases k <;> simp
    rw [baselineField_one, h0, h1, baseline_creator_fitness_diff]
  · dsimp
    have h0 :
        Function.update (twoStrategyProfile p) 2 (Pi.single (0 : Fin 2) 1) =
          pureRegulatorProfile (p 0) (p 1) 0 := by
      ext k a
      fin_cases k <;> simp
    have h1 :
        Function.update (twoStrategyProfile p) 2 (Pi.single (1 : Fin 2) 1) =
          pureRegulatorProfile (p 0) (p 1) 1 := by
      ext k a
      fin_cases k <;> simp
    rw [baselineField_two, h0, h1, baseline_regulator_fitness_diff]

/-! ## Complete Classification of Stationary Solutions in `[0, 1]³` -/

private lemma mul_one_sub_eq_zero_iff {x : ℝ} : x * (1 - x) = 0 ↔ x = 0 ∨ x = 1 := by
  rw [mul_eq_zero, sub_eq_zero, eq_comm (a := (1 : ℝ))]

private lemma user_factor_pos_of_pos_eps {ε y : ℝ} (hε : 0 < ε) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    0 < y + ε * (1 - y) := by
  by_cases hy : y = 0
  · subst hy
    simpa using hε
  · have hy_pos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy)
    have hrem : 0 ≤ ε * (1 - y) := mul_nonneg hε.le (sub_nonneg.mpr hy1)
    linarith

private lemma regulator_factor_neg {cR v x y : ℝ} (hcR : 0 < cR) (hv : 0 ≤ v)
    (hx0 : 0 ≤ x) (hy1 : y ≤ 1) :
    -cR - x * (1 - y) * v < 0 := by
  have hnonneg : 0 ≤ x * (1 - y) * v :=
    mul_nonneg (mul_nonneg hx0 (sub_nonneg.mpr hy1)) hv
  linarith

private lemma baseline_z_binary {bU ε cP u cR v : ℝ} {p : Fin 3 → ℝ}
    (hcR : 0 < cR) (hv : 0 ≤ v) (hp : inUnitCube p)
    (heq : baselineField bU ε cP u cR v p = 0) : p 2 = 0 ∨ p 2 = 1 := by
  rw [inUnitCube_iff] at hp
  have h2 : baselineField bU ε cP u cR v p 2 = 0 := congrFun heq 2
  rw [baselineField_two] at h2
  have hreg : -cR - p 0 * (1 - p 1) * v ≠ 0 :=
    (regulator_factor_neg hcR hv (hp 0).1 (hp 1).2).ne
  exact mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h2).resolve_right hreg)

private lemma vertex_of_creat_ne_neg_eps {bU ε cP u cR v : ℝ} {p : Fin 3 → ℝ}
    (hbU : 0 < bU) (hε : ε < 0) (heq : baselineField bU ε cP u cR v p = 0)
    (hz : p 2 = 0 ∨ p 2 = 1) (hcreat : -cP + u * p 0 * p 2 ≠ 0) : isVertex p := by
  have h0 : baselineField bU ε cP u cR v p 0 = 0 := congrFun heq 0
  have h1 : baselineField bU ε cP u cR v p 1 = 0 := congrFun heq 1
  rw [baselineField_zero] at h0
  rw [baselineField_one] at h1
  have hy : p 1 = 0 ∨ p 1 = 1 :=
    mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right hcreat)
  have huser : bU * (p 1 + ε * (1 - p 1)) ≠ 0 := by
    rcases hy with hy0 | hy1
    · simp [hy0, hbU.ne', hε.ne]
    · simp [hy1, hbU.ne']
  have hx : p 0 = 0 ∨ p 0 = 1 :=
    mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right huser)
  rw [isVertex_iff]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- Every vertex of `{0, 1}³` is a stationary solution of the baseline replicator dynamics. -/
theorem baselineField_eq_zero_of_isVertex (bU ε cP u cR v : ℝ) {p : Fin 3 → ℝ}
    (hp : isVertex p) :
    baselineField bU ε cP u cR v p = 0 := by
  rw [isVertex_iff] at hp
  ext i
  fin_cases i
  · rcases hp 0 with h0 | h0 <;> simp [h0]
  · rcases hp 1 with h1 | h1 <;> simp [h1]
  · rcases hp 2 with h2 | h2 <;> simp [h2]

/-- When `ε > 0`, `bU > 0`, `cP > 0`, `cR > 0`, `v ≥ 0`, and `u ≠ cP`, every stationary solution
of `baselineField` in `[0, 1]³` is a vertex of `{0, 1}³`. -/
theorem baseline_eq_isVertex_of_pos_eps (bU ε cP u cR v : ℝ) (hbU : 0 < bU) (hε : 0 < ε)
    (hcP : 0 < cP) (hcR : 0 < cR) (hv : 0 ≤ v) (hucP : u ≠ cP) {p : Fin 3 → ℝ}
    (hp : inUnitCube p) (heq : baselineField bU ε cP u cR v p = 0) :
    isVertex p := by
  have hz : p 2 = 0 ∨ p 2 = 1 := baseline_z_binary hcR hv hp heq
  rw [inUnitCube_iff] at hp
  have h0 : baselineField bU ε cP u cR v p 0 = 0 := congrFun heq 0
  have h1 : baselineField bU ε cP u cR v p 1 = 0 := congrFun heq 1
  rw [baselineField_zero] at h0
  rw [baselineField_one] at h1
  have huser : bU * (p 1 + ε * (1 - p 1)) ≠ 0 :=
    (mul_pos hbU (user_factor_pos_of_pos_eps hε (hp 1).1 (hp 1).2)).ne'
  have hx : p 0 = 0 ∨ p 0 = 1 :=
    mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right huser)
  have hcreat : -cP + u * p 0 * p 2 ≠ 0 := by
    rcases hx with hx' | hx' <;> rcases hz with hz' | hz'
    · simp [hx', hz', hcP.ne']
    · simp [hx', hz', hcP.ne']
    · simp [hx', hz', hcP.ne']
    · rw [hx', hz', mul_one, mul_one]
      exact fun h ↦ hucP (by linarith)
  have hy : p 1 = 0 ∨ p 1 = 1 :=
    mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right hcreat)
  rw [isVertex_iff]
  intro i
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

/-- When `u = cP`, every point on the edge `{1} × ℝ × {1}` (in particular `{1} × [0, 1] × {1}`)
is a stationary solution of `baselineField`. -/
theorem baselineField_edge_one_one_eq_zero (bU ε cP cR v y : ℝ) :
    baselineField bU ε cP cP cR v ![1, y, 1] = 0 := by
  ext i
  fin_cases i <;> simp

/-- Sharp classification of stationary solutions in `[0, 1]³` in the degenerate case `u = cP`
when `ε > 0`, `bU > 0`, `cP > 0`, `cR > 0`, and `v ≥ 0`: a point in `[0, 1]³` is stationary if and
only if it is a vertex or lies on the edge `{1} × [0, 1] × {1}`. -/
theorem baseline_equilibria_pos_eps_eq_cp_iff (bU ε cP cR v : ℝ) (hbU : 0 < bU) (hε : 0 < ε)
    (hcP : 0 < cP) (hcR : 0 < cR) (hv : 0 ≤ v) {p : Fin 3 → ℝ} (hp : inUnitCube p) :
    baselineField bU ε cP cP cR v p = 0 ↔ isVertex p ∨ (p 0 = 1 ∧ p 2 = 1) := by
  constructor
  · intro heq
    have hz : p 2 = 0 ∨ p 2 = 1 := baseline_z_binary hcR hv hp heq
    rw [inUnitCube_iff] at hp
    have h0 : baselineField bU ε cP cP cR v p 0 = 0 := congrFun heq 0
    have h1 : baselineField bU ε cP cP cR v p 1 = 0 := congrFun heq 1
    rw [baselineField_zero] at h0
    rw [baselineField_one] at h1
    have huser : bU * (p 1 + ε * (1 - p 1)) ≠ 0 :=
      (mul_pos hbU (user_factor_pos_of_pos_eps hε (hp 1).1 (hp 1).2)).ne'
    have hx : p 0 = 0 ∨ p 0 = 1 :=
      mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h0).resolve_right huser)
    by_cases h11 : p 0 = 1 ∧ p 2 = 1
    · exact Or.inr h11
    · have hcreat : -cP + cP * p 0 * p 2 ≠ 0 := by
        rcases hx with hx0 | hx1 <;> rcases hz with hz0 | hz1
        · simp [hx0, hz0, hcP.ne']
        · simp [hx0, hz1, hcP.ne']
        · simp [hx1, hz0, hcP.ne']
        · exact absurd ⟨hx1, hz1⟩ h11
      have hy : p 1 = 0 ∨ p 1 = 1 :=
        mul_one_sub_eq_zero_iff.mp ((mul_eq_zero.mp h1).resolve_right hcreat)
      left
      rw [isVertex_iff]
      intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
  · rintro (hvtx | ⟨hx1, hz1⟩)
    · exact baselineField_eq_zero_of_isVertex bU ε cP cP cR v hvtx
    · ext i
      fin_cases i <;> simp [hx1, hz1]

/-- Discrepancy witness for Section 3.1 (`u = cP`): whenever `cP ≠ 0` and `0 < y < 1`, the points
`(0, y, 0)`, `(0, y, 1)`, and `(1, y, 0)` lie in `{0, 1} × [0, 1] × {0, 1}` yet are not
stationary solutions of `baselineField` when `u = cP`. -/
theorem baseline_eq_pos_eps_eq_cp_discrepancy (bU ε cP cR v y : ℝ) (hcP : cP ≠ 0)
    (hy0 : 0 < y) (hy1 : y < 1) :
    baselineField bU ε cP cP cR v ![0, y, 0] ≠ 0 ∧
      baselineField bU ε cP cP cR v ![0, y, 1] ≠ 0 ∧
      baselineField bU ε cP cP cR v ![1, y, 0] ≠ 0 := by
  have hy_ne : y * (1 - y) * (-cP) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hy0.ne' (sub_pos.mpr hy1).ne') (neg_ne_zero.mpr hcP)
  refine ⟨?_, ?_, ?_⟩ <;> intro h
  · have h1 := congrFun h 1
    simp only [baselineField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, add_zero, Pi.zero_apply] at h1
    exact hy_ne h1
  · have h1 := congrFun h 1
    simp only [baselineField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_zero, zero_mul, add_zero, Pi.zero_apply] at h1
    exact hy_ne h1
  · have h1 := congrFun h 1
    simp only [baselineField_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, mul_one, mul_zero, add_zero, Pi.zero_apply] at h1
    exact hy_ne h1

/-- The non-vertex stationary solution `(cP / u, ε / (ε - 1), 1)` of the baseline replicator
dynamics when `ε < 0` and `0 < cP < u`. -/
noncomputable def baselineInteriorEquil (cP u ε : ℝ) : Fin 3 → ℝ :=
  ![cP / u, ε / (ε - 1), 1]

/-- Definitional equation for `baselineInteriorEquil`. -/
theorem baselineInteriorEquil_def (cP u ε : ℝ) :
    baselineInteriorEquil cP u ε = ![cP / u, ε / (ε - 1), 1] := by
  unfold baselineInteriorEquil
  rfl

/-- User coordinate of `baselineInteriorEquil`. -/
@[simp]
theorem baselineInteriorEquil_zero (cP u ε : ℝ) :
    baselineInteriorEquil cP u ε 0 = cP / u := by
  rw [baselineInteriorEquil_def]
  rfl

/-- Creator coordinate of `baselineInteriorEquil`. -/
@[simp]
theorem baselineInteriorEquil_one (cP u ε : ℝ) :
    baselineInteriorEquil cP u ε 1 = ε / (ε - 1) := by
  rw [baselineInteriorEquil_def]
  rfl

/-- Regulator coordinate of `baselineInteriorEquil`. -/
@[simp]
theorem baselineInteriorEquil_two (cP u ε : ℝ) :
    baselineInteriorEquil cP u ε 2 = 1 := by
  rw [baselineInteriorEquil_def]
  rfl

/-- The non-vertex equilibrium `baselineInteriorEquil cP u ε` makes `baselineField` vanish whenever
`ε ≠ 1` and `u ≠ 0`. -/
theorem baselineField_interiorEquil_eq_zero (bU ε cP u cR v : ℝ) (hε : ε ≠ 1) (hu : u ≠ 0) :
    baselineField bU ε cP u cR v (baselineInteriorEquil cP u ε) = 0 := by
  have hε1 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε
  ext i
  fin_cases i
  · dsimp
    rw [baselineField_zero, baselineInteriorEquil_zero, baselineInteriorEquil_one]
    have hfac : ε / (ε - 1) + ε * (1 - ε / (ε - 1)) = 0 := by
      field_simp
      ring
    rw [hfac, mul_zero, mul_zero]
  · dsimp
    rw [baselineField_one, baselineInteriorEquil_zero, baselineInteriorEquil_one,
      baselineInteriorEquil_two]
    have hfac : -cP + u * (cP / u) * 1 = 0 := by
      field_simp
      ring
    rw [hfac, mul_zero]
  · simp

/-- When `ε < 0`, `0 ≤ cP`, `cP ≤ u`, and `0 < u`, the point `baselineInteriorEquil cP u ε` lies
in `[0, 1]³`. -/
theorem baselineInteriorEquil_inUnitCube {cP u ε : ℝ} (hε : ε < 0) (hcP : 0 ≤ cP)
    (hcPu : cP ≤ u) (hu : 0 < u) :
    inUnitCube (baselineInteriorEquil cP u ε) := by
  rw [inUnitCube_iff]
  intro i
  fin_cases i
  · dsimp
    rw [baselineInteriorEquil_zero]
    exact ⟨div_nonneg hcP hu.le, (div_le_one hu).mpr hcPu⟩
  · dsimp
    rw [baselineInteriorEquil_one]
    have hneg : ε - 1 < 0 := by linarith
    refine ⟨div_nonneg_of_nonpos hε.le hneg.le, ?_⟩
    rw [div_le_one_of_neg hneg]
    linarith
  · simp

/-- Complete classification of stationary solutions in `[0, 1]³` when `ε < 0`, `0 < bU`,
`0 < cP`, `cP < u`, `0 < cR`, and `0 ≤ v`: a point in `[0, 1]³` is stationary if and only if it is
a vertex or equals `baselineInteriorEquil cP u ε`. -/
theorem baseline_equilibria_neg_eps_iff (bU ε cP u cR v : ℝ) (hbU : 0 < bU) (hε : ε < 0)
    (hcP : 0 < cP) (hcPu : cP < u) (hcR : 0 < cR) (hv : 0 ≤ v) {p : Fin 3 → ℝ}
    (hp : inUnitCube p) :
    baselineField bU ε cP u cR v p = 0 ↔
      isVertex p ∨ p = baselineInteriorEquil cP u ε := by
  have hu : 0 < u := lt_trans hcP hcPu
  have hε_ne1 : ε ≠ 1 := ne_of_lt (lt_trans hε zero_lt_one)
  constructor
  · intro heq
    have hz : p 2 = 0 ∨ p 2 = 1 := baseline_z_binary hcR hv hp heq
    rcases hz with hz0 | hz1
    · exact Or.inl (vertex_of_creat_ne_neg_eps hbU hε heq (Or.inl hz0)
        (by simp [hz0, hcP.ne']))
    · by_cases hx : p 0 = 0 ∨ p 0 = 1
      · have hcreat : -cP + u * p 0 * p 2 ≠ 0 := by
          rcases hx with hx0 | hx1
          · simp [hx0, hcP.ne']
          · simp [hx1, hz1]
            linarith
        exact Or.inl (vertex_of_creat_ne_neg_eps hbU hε heq (Or.inr hz1) hcreat)
      · have h0 : baselineField bU ε cP u cR v p 0 = 0 := congrFun heq 0
        have h1 : baselineField bU ε cP u cR v p 1 = 0 := congrFun heq 1
        rw [baselineField_zero] at h0
        rw [baselineField_one] at h1
        have hx01 : p 0 * (1 - p 0) ≠ 0 := fun hmul ↦
          hx (mul_one_sub_eq_zero_iff.mp hmul)
        have hufac : p 1 + ε * (1 - p 1) = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hx01)).resolve_left hbU.ne'
        have hε1 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε_ne1
        have hy_eq : p 1 = ε / (ε - 1) := by
          have hlin : p 1 * (ε - 1) = ε := by linarith
          exact eq_div_of_mul_eq hε1 hlin
        have hy01 : p 1 * (1 - p 1) ≠ 0 := by
          rw [hy_eq]
          have hprod : (ε / (ε - 1)) * (1 - ε / (ε - 1)) = -(ε / (ε - 1) ^ 2) := by
            field_simp
            ring
          rw [hprod]
          exact neg_ne_zero.mpr (div_ne_zero hε.ne (pow_ne_zero 2 hε1))
        have hcfac : -cP + u * p 0 * p 2 = 0 := (mul_eq_zero.mp h1).resolve_left hy01
        have hx_eq : p 0 = cP / u := by
          rw [hz1, mul_one] at hcfac
          have hlin : p 0 * u = cP := by linarith
          exact eq_div_of_mul_eq hu.ne' hlin
        right
        ext i
        fin_cases i
        · simp [hx_eq]
        · simp [hy_eq]
        · simp [hz1]
  · rintro (hvtx | rfl)
    · exact baselineField_eq_zero_of_isVertex bU ε cP u cR v hvtx
    · exact baselineField_interiorEquil_eq_zero bU ε cP u cR v hε_ne1 hu.ne'

/-- In the degenerate boundary case `u = cP` when `ε < 0`, a point in `[0, 1]³` is stationary
if and only if it is a vertex or lies on the edge `{1} × [0, 1] × {1}`. -/
theorem baseline_equilibria_neg_eps_eq_cp_iff (bU ε cP cR v : ℝ) (hbU : 0 < bU) (hε : ε < 0)
    (hcP : 0 < cP) (hcR : 0 < cR) (hv : 0 ≤ v) {p : Fin 3 → ℝ} (hp : inUnitCube p) :
    baselineField bU ε cP cP cR v p = 0 ↔ isVertex p ∨ (p 0 = 1 ∧ p 2 = 1) := by
  constructor
  · intro heq
    have hz : p 2 = 0 ∨ p 2 = 1 := baseline_z_binary hcR hv hp heq
    rcases hz with hz0 | hz1
    · exact Or.inl (vertex_of_creat_ne_neg_eps hbU hε heq (Or.inl hz0)
        (by simp [hz0, hcP.ne']))
    · by_cases hx1 : p 0 = 1
      · exact Or.inr ⟨hx1, hz1⟩
      · rw [inUnitCube_iff] at hp
        have hp0_lt : p 0 < 1 := lt_of_le_of_ne (hp 0).2 hx1
        have hcreat : -cP + cP * p 0 * p 2 < 0 := by
          rw [hz1, mul_one]
          nlinarith
        exact Or.inl (vertex_of_creat_ne_neg_eps hbU hε heq (Or.inr hz1) hcreat.ne)
  · rintro (hvtx | ⟨hx1, hz1⟩)
    · exact baselineField_eq_zero_of_isVertex bU ε cP cP cR v hvtx
    · ext i
      fin_cases i <;> simp [hx1, hz1]

/-- Discrepancy witness for Section 3.1 (`ε < 0`, `u = cP`): any point `(1, y, 1)` with
`0 < y < 1` and `y ≠ ε / (ε - 1)` is a non-vertex stationary solution in `[0, 1]³` distinct from
`baselineInteriorEquil cP cP ε`. -/
theorem baseline_eq_neg_eps_eq_cp_discrepancy (bU ε cP cR v y : ℝ) (hy0 : 0 < y)
    (hy1 : y < 1) (hy_ne : y ≠ ε / (ε - 1)) :
    inUnitCube ![1, y, 1] ∧
      baselineField bU ε cP cP cR v ![1, y, 1] = 0 ∧
      ¬ isVertex ![1, y, 1] ∧
      ![1, y, 1] ≠ baselineInteriorEquil cP cP ε := by
  refine ⟨?_, baselineField_edge_one_one_eq_zero bU ε cP cR v y, ?_, ?_⟩
  · rw [inUnitCube_iff]
    intro i
    fin_cases i <;> simp [hy0.le, hy1.le]
  · intro hvtx
    rw [isVertex_iff] at hvtx
    have h1 := hvtx 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    rcases h1 with rfl | rfl <;> linarith
  · intro heq
    have h1 := congrFun heq 1
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero, baselineInteriorEquil_one] at h1
    exact hy_ne h1

/-- When `ε < 0`, `0 < bU`, `0 < cP`, `u < cP`, `0 < cR`, and `0 ≤ v`, the vertices of `{0, 1}³`
are the only stationary solutions of `baselineField` in `[0, 1]³`. -/
theorem baseline_equilibria_neg_eps_lt_cp_iff (bU ε cP u cR v : ℝ) (hbU : 0 < bU) (hε : ε < 0)
    (hcP : 0 < cP) (hu : u < cP) (hcR : 0 < cR) (hv : 0 ≤ v) {p : Fin 3 → ℝ}
    (hp : inUnitCube p) :
    baselineField bU ε cP u cR v p = 0 ↔ isVertex p := by
  constructor
  · intro heq
    have hz : p 2 = 0 ∨ p 2 = 1 := baseline_z_binary hcR hv hp heq
    rw [inUnitCube_iff] at hp
    have hxz0 : 0 ≤ p 0 * p 2 := mul_nonneg (hp 0).1 (hp 2).1
    have hxz1 : p 0 * p 2 ≤ 1 := by
      nlinarith [(hp 0).1, (hp 0).2, (hp 2).1, (hp 2).2]
    have hcreat : -cP + u * p 0 * p 2 < 0 := by
      have hu_prod : u * (p 0 * p 2) < cP := by
        by_cases hu0 : 0 ≤ u
        · calc
            u * (p 0 * p 2) ≤ u * 1 := mul_le_mul_of_nonneg_left hxz1 hu0
            _ = u := mul_one u
            _ < cP := hu
        · have hu_le : u * (p 0 * p 2) ≤ 0 :=
            mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hu0) hxz0
          linarith
      linarith [show u * p 0 * p 2 = u * (p 0 * p 2) by ring]
    exact vertex_of_creat_ne_neg_eps hbU hε heq hz hcreat.ne
  · exact baselineField_eq_zero_of_isVertex bU ε cP u cR v

/-! ## Fréchet Derivative and Explicit Jacobian Matrix -/

/-- Explicit Jacobian matrix `DF(x, y, z)` of the baseline replicator vector field
`baselineField`. -/
def baselineJacobian (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![bU * (1 - 2 * p 0) * (p 1 + ε * (1 - p 1)), bU * p 0 * (1 - p 0) * (1 - ε), 0],
    ![u * p 1 * (1 - p 1) * p 2, (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
      u * p 1 * (1 - p 1) * p 0],
    ![-p 2 * (1 - p 2) * (1 - p 1) * v, p 0 * v * p 2 * (1 - p 2),
      (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * v)]]

/-- Definitional equation for `baselineJacobian`. -/
theorem baselineJacobian_def (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineJacobian bU ε cP u cR v p =
      ![![bU * (1 - 2 * p 0) * (p 1 + ε * (1 - p 1)), bU * p 0 * (1 - p 0) * (1 - ε), 0],
        ![u * p 1 * (1 - p 1) * p 2, (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
          u * p 1 * (1 - p 1) * p 0],
        ![-p 2 * (1 - p 2) * (1 - p 1) * v, p 0 * v * p 2 * (1 - p 2),
          (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * v)]] := by
  unfold baselineJacobian
  rfl

/-- Row `0` of `baselineJacobian`. -/
@[simp]
theorem baselineJacobian_row0 (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineJacobian bU ε cP u cR v p 0 =
      ![bU * (1 - 2 * p 0) * (p 1 + ε * (1 - p 1)), bU * p 0 * (1 - p 0) * (1 - ε), 0] := by
  rw [baselineJacobian_def]
  rfl

/-- Row `1` of `baselineJacobian`. -/
@[simp]
theorem baselineJacobian_row1 (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineJacobian bU ε cP u cR v p 1 =
      ![u * p 1 * (1 - p 1) * p 2, (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
        u * p 1 * (1 - p 1) * p 0] := by
  rw [baselineJacobian_def]
  rfl

/-- Row `2` of `baselineJacobian`. -/
@[simp]
theorem baselineJacobian_row2 (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    baselineJacobian bU ε cP u cR v p 2 =
      ![-p 2 * (1 - p 2) * (1 - p 1) * v, p 0 * v * p 2 * (1 - p 2),
        (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * v)] := by
  rw [baselineJacobian_def]
  rfl

/-- `baselineJacobian` represents the Fréchet derivative of `baselineField` at every point
`p : Fin 3 → ℝ`. -/
theorem hasFDerivAt_baselineField (bU ε cP u cR v : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (baselineField bU ε cP u cR v)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (baselineJacobian bU ε cP u cR v p))) p := by
  refine hasFDerivAt_pi'' fun i ↦ ?_
  have hx : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0).hasFDerivAt
  have hy : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1).hasFDerivAt
  have hz : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2).hasFDerivAt
  fin_cases i
  · dsimp
    have hcoord :
        (fun q : Fin 3 → ℝ ↦ baselineField bU ε cP u cR v q 0) =
          fun q ↦ q 0 * (1 - q 0) * (bU * (q 1 + ε * (1 - q 1))) := by
      ext q
      exact baselineField_zero bU ε cP u cR v q
    rw [hcoord]
    have h1mx := (hasFDerivAt_const (1 : ℝ) p).sub hx
    have h1my := (hasFDerivAt_const (1 : ℝ) p).sub hy
    have hfac := ((hy.add (h1my.const_mul ε)).const_mul bU)
    convert ((hx.mul h1mx).mul hfac) using 1
    ext h
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · dsimp
    have hcoord :
        (fun q : Fin 3 → ℝ ↦ baselineField bU ε cP u cR v q 1) =
          fun q ↦ q 1 * (1 - q 1) * (-cP + u * q 0 * q 2) := by
      ext q
      exact baselineField_one bU ε cP u cR v q
    rw [hcoord]
    have h1my := (hasFDerivAt_const (1 : ℝ) p).sub hy
    have hfac := (hasFDerivAt_const (-cP) p).add ((hx.const_mul u).mul hz)
    convert ((hy.mul h1my).mul hfac) using 1
    ext h
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · dsimp
    have hcoord :
        (fun q : Fin 3 → ℝ ↦ baselineField bU ε cP u cR v q 2) =
          fun q ↦ q 2 * (1 - q 2) * (-cR - q 0 * (1 - q 1) * v) := by
      ext q
      exact baselineField_two bU ε cP u cR v q
    rw [hcoord]
    have h1mz := (hasFDerivAt_const (1 : ℝ) p).sub hz
    have h1my := (hasFDerivAt_const (1 : ℝ) p).sub hy
    have hfac := (hasFDerivAt_const (-cR) p).sub ((hx.mul h1my).mul_const v)
    convert ((hz.mul h1mz).mul hfac) using 1
    ext h
    simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-! ## Vertex Jacobian Diagonal Form and Linear Stability Classification -/

/-- At every vertex `p ∈ {0, 1}³`, the Jacobian matrix `baselineJacobian bU ε cP u cR v p` is
diagonal. -/
theorem baselineJacobian_vertex_isDiag (bU ε cP u cR v : ℝ) {p : Fin 3 → ℝ} (hp : isVertex p) :
    (baselineJacobian bU ε cP u cR v p).IsDiag := by
  rw [isVertex_iff] at hp
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · dsimp; rcases hp 0 with h0 | h0 <;> simp [h0]
  · dsimp; simp
  · dsimp; rcases hp 1 with h1 | h1 <;> simp [h1]
  · exact absurd rfl hij
  · dsimp; rcases hp 1 with h1 | h1 <;> simp [h1]
  · dsimp; rcases hp 2 with h2 | h2 <;> simp [h2]
  · dsimp; rcases hp 2 with h2 | h2 <;> simp [h2]
  · exact absurd rfl hij

/-- Explicit Jacobian at the origin `(0, 0, 0)`. -/
theorem baselineJacobian_zero_zero_zero (bU ε cP u cR v : ℝ) :
    baselineJacobian bU ε cP u cR v ![0, 0, 0] = Matrix.diagonal ![ε * bU, -cP, -cR] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, baselineJacobian_row0, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, sub_zero, mul_one, zero_add, Matrix.diagonal_apply_eq]
    exact mul_comm bU ε
  all_goals simp

/-- Explicit Jacobian at `(1, 0, 0)`: its diagonal entries are `-ε * bU`, `-cP`, and `-cR - v`. -/
theorem baselineJacobian_one_zero_zero (bU ε cP u cR v : ℝ) :
    baselineJacobian bU ε cP u cR v ![1, 0, 0] =
      Matrix.diagonal ![-ε * bU, -cP, -cR - v] := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, baselineJacobian_row0, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.diagonal_apply_eq]
    ring
  all_goals simp

/-- Discrepancy witness for Section 3.1 at `(1, 0, 0)`: the `(2, 2)` entry of
`DF(1, 0, 0)` is `-cR - v`, which differs from `-cR` whenever `v ≠ 0`. -/
theorem baselineJacobian_one_zero_zero_discrepancy (bU ε cP u cR v : ℝ) (hv : v ≠ 0) :
    baselineJacobian bU ε cP u cR v ![1, 0, 0] ≠ Matrix.diagonal ![-ε * bU, -cP, -cR] := by
  intro h
  rw [baselineJacobian_one_zero_zero, Matrix.diagonal_eq_diagonal_iff] at h
  have h2 := h 2
  simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
  exact hv (by linarith)

/-- At every vertex `p ∈ {0, 1}³`, the characteristic polynomial of `baselineJacobian` splits as
the product of the three linear factors corresponding to its diagonal entries. -/
theorem baselineJacobian_vertex_charpoly (bU ε cP u cR v : ℝ) {p : Fin 3 → ℝ} (hp : isVertex p) :
    (baselineJacobian bU ε cP u cR v p).charpoly =
      (Polynomial.X - Polynomial.C (baselineJacobian bU ε cP u cR v p 0 0)) *
        (Polynomial.X - Polynomial.C (baselineJacobian bU ε cP u cR v p 1 1)) *
        (Polynomial.X - Polynomial.C (baselineJacobian bU ε cP u cR v p 2 2)) := by
  have hdiag := baselineJacobian_vertex_isDiag bU ε cP u cR v hp
  nth_rw 1 [← hdiag.diagonal_diag]
  rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]
  simp only [Matrix.diag_apply]

private lemma one_sub_two_mul_neg_iff {x : ℝ} (hx : x = 0 ∨ x = 1) : 1 - 2 * x < 0 ↔ x = 1 := by
  rcases hx with rfl | rfl <;> norm_num

private lemma one_sub_two_mul_pos_iff {x : ℝ} (hx : x = 0 ∨ x = 1) : 0 < 1 - 2 * x ↔ x = 0 := by
  rcases hx with rfl | rfl <;> norm_num

/-- When `ε > 0`, `bU > 0`, `cP > 0`, `cR > 0`, and `v ≥ 0`, `(1, 0, 0)` is the unique linearly
stable (diagonal Hurwitz) vertex equilibrium. -/
theorem baseline_vertex_isHurwitzDiag3_pos_eps (bU ε cP u cR v : ℝ) (hbU : 0 < bU) (hε : 0 < ε)
    (hcP : 0 < cP) (hcR : 0 < cR) (hv : 0 ≤ v) {p : Fin 3 → ℝ} (hp : isVertex p) :
    isHurwitzDiag3 (baselineJacobian bU ε cP u cR v p) ↔ p = ![1, 0, 0] := by
  have hvtx := hp
  rw [isVertex_iff] at hp
  have hp_cube : inUnitCube p := isVertex_imp_inUnitCube hvtx
  rw [inUnitCube_iff] at hp_cube
  rw [isHurwitzDiag3_iff]
  constructor
  · rintro ⟨_, hneg⟩
    have h2 : baselineJacobian bU ε cP u cR v p 2 2 < 0 := hneg 2
    have h1 : baselineJacobian bU ε cP u cR v p 1 1 < 0 := hneg 1
    have h0 : baselineJacobian bU ε cP u cR v p 0 0 < 0 := hneg 0
    simp only [baselineJacobian_row2, baselineJacobian_row1, baselineJacobian_row0,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h2 h1 h0
    have hreg : -cR - p 0 * (1 - p 1) * v < 0 :=
      regulator_factor_neg hcR hv (hp_cube 0).1 (hp_cube 1).2
    have h2_pos : 0 < 1 - 2 * p 2 := by
      by_contra hle
      push Not at hle
      have : 0 ≤ (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * v) :=
        mul_nonneg_of_nonpos_of_nonpos hle hreg.le
      linarith
    have pz : p 2 = 0 := (one_sub_two_mul_pos_iff (hp 2)).mp h2_pos
    rw [pz, mul_zero, add_zero] at h1
    have h1_pos : 0 < 1 - 2 * p 1 := by
      by_contra hle
      push Not at hle
      have : 0 ≤ (1 - 2 * p 1) * -cP := mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
      linarith
    have py : p 1 = 0 := (one_sub_two_mul_pos_iff (hp 1)).mp h1_pos
    rw [py, sub_zero, mul_one, zero_add] at h0
    have h0_neg : 1 - 2 * p 0 < 0 := by
      by_contra hge
      push Not at hge
      have : 0 ≤ bU * (1 - 2 * p 0) * ε := mul_nonneg (mul_nonneg hbU.le hge) hε.le
      linarith
    have px : p 0 = 1 := (one_sub_two_mul_neg_iff (hp 0)).mp h0_neg
    ext i
    fin_cases i
    · exact px
    · exact py
    · exact pz
  · rintro rfl
    refine ⟨baselineJacobian_vertex_isDiag bU ε cP u cR v hvtx, ?_⟩
    rw [baselineJacobian_one_zero_zero]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      nlinarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linarith

/-- When `ε < 0`, `bU > 0`, `cP > 0`, `cR > 0`, and `v ≥ 0`, `(0, 0, 0)` is the unique linearly
stable (diagonal Hurwitz) vertex equilibrium. -/
theorem baseline_vertex_isHurwitzDiag3_neg_eps (bU ε cP u cR v : ℝ) (hbU : 0 < bU) (hε : ε < 0)
    (hcP : 0 < cP) (hcR : 0 < cR) (hv : 0 ≤ v) {p : Fin 3 → ℝ} (hp : isVertex p) :
    isHurwitzDiag3 (baselineJacobian bU ε cP u cR v p) ↔ p = ![0, 0, 0] := by
  have hvtx := hp
  rw [isVertex_iff] at hp
  have hp_cube : inUnitCube p := isVertex_imp_inUnitCube hvtx
  rw [inUnitCube_iff] at hp_cube
  rw [isHurwitzDiag3_iff]
  constructor
  · rintro ⟨_, hneg⟩
    have h2 : baselineJacobian bU ε cP u cR v p 2 2 < 0 := hneg 2
    have h1 : baselineJacobian bU ε cP u cR v p 1 1 < 0 := hneg 1
    have h0 : baselineJacobian bU ε cP u cR v p 0 0 < 0 := hneg 0
    simp only [baselineJacobian_row2, baselineJacobian_row1, baselineJacobian_row0,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      Matrix.cons_val_one, Matrix.cons_val_zero] at h2 h1 h0
    have hreg : -cR - p 0 * (1 - p 1) * v < 0 :=
      regulator_factor_neg hcR hv (hp_cube 0).1 (hp_cube 1).2
    have h2_pos : 0 < 1 - 2 * p 2 := by
      by_contra hle
      push Not at hle
      have : 0 ≤ (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * v) :=
        mul_nonneg_of_nonpos_of_nonpos hle hreg.le
      linarith
    have pz : p 2 = 0 := (one_sub_two_mul_pos_iff (hp 2)).mp h2_pos
    rw [pz, mul_zero, add_zero] at h1
    have h1_pos : 0 < 1 - 2 * p 1 := by
      by_contra hle
      push Not at hle
      have : 0 ≤ (1 - 2 * p 1) * -cP := mul_nonneg_of_nonpos_of_nonpos hle (by linarith)
      linarith
    have py : p 1 = 0 := (one_sub_two_mul_pos_iff (hp 1)).mp h1_pos
    rw [py, sub_zero, mul_one, zero_add] at h0
    have h0_pos : 0 < 1 - 2 * p 0 := by
      by_contra hle
      push Not at hle
      have : 0 ≤ bU * (1 - 2 * p 0) * ε :=
        mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hbU.le hle) hε.le
      linarith
    have px : p 0 = 0 := (one_sub_two_mul_pos_iff (hp 0)).mp h0_pos
    ext i
    fin_cases i
    · exact px
    · exact py
    · exact pz
  · rintro rfl
    refine ⟨baselineJacobian_vertex_isDiag bU ε cP u cR v hvtx, ?_⟩
    rw [baselineJacobian_zero_zero_zero]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
      nlinarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      linarith
    · simp only [Fin.reduceFinMk, Fin.isValue, Matrix.diagonal_apply_eq, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons]
      linarith

/-! ## Non-Vertex Equilibrium Jacobian and Instability -/

/-- Explicit Jacobian matrix at the non-vertex equilibrium `baselineInteriorEquil cP u ε`. -/
theorem baselineJacobian_interiorEquil (bU ε cP u cR v : ℝ) (hε : ε ≠ 1) (hu : u ≠ 0) :
    baselineJacobian bU ε cP u cR v (baselineInteriorEquil cP u ε) =
      ![![0, bU * (cP / u) * (1 - cP / u) * (1 - ε), 0],
        ![-u * (ε / (ε - 1) ^ 2), 0, -u * (ε / (ε - 1) ^ 2) * (cP / u)],
        ![0, 0, cR + (cP / u) * (1 / (1 - ε)) * v]] := by
  have hε1 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε
  have h1ε : 1 - ε ≠ 0 := sub_ne_zero.mpr hε.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      baselineJacobian_row0, baselineJacobian_row1, baselineJacobian_row2,
      baselineInteriorEquil_zero, baselineInteriorEquil_one, baselineInteriorEquil_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] <;>
    field_simp <;>
    ring

/-- `cR + (cP / u) * (1 / (1 - ε)) * v` is a root of the characteristic polynomial of the
Jacobian at `baselineInteriorEquil cP u ε`. -/
theorem baselineInteriorEquil_charpoly_isRoot (bU ε cP u cR v : ℝ) (hε : ε ≠ 1) (hu : u ≠ 0) :
    (baselineJacobian bU ε cP u cR v (baselineInteriorEquil cP u ε)).charpoly.IsRoot
      (cR + (cP / u) * (1 / (1 - ε)) * v) := by
  have hJ := baselineJacobian_interiorEquil bU ε cP u cR v hε hu
  let lam := cR + (cP / u) * (1 / (1 - ε)) * v
  have h20 : baselineJacobian bU ε cP u cR v (baselineInteriorEquil cP u ε) 2 0 = 0 := by
    rw [hJ]
    simp [Matrix.cons_val_two, Matrix.tail_cons]
  have h21 : baselineJacobian bU ε cP u cR v (baselineInteriorEquil cP u ε) 2 1 = 0 := by
    rw [hJ]
    simp [Matrix.cons_val_two, Matrix.tail_cons]
  have h22 : baselineJacobian bU ε cP u cR v (baselineInteriorEquil cP u ε) 2 2 = lam := by
    rw [hJ]
    simp [lam, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, Matrix.det_fin_three]
  simp [Matrix.sub_apply, Matrix.scalar_apply, h20, h21, h22, lam]

/-- The linear polynomial `X - C (cR + (cP / u) * (1 / (1 - ε)) * v)` divides the characteristic
polynomial of the Jacobian at `baselineInteriorEquil cP u ε`. -/
theorem baselineInteriorEquil_charpoly_dvd (bU ε cP u cR v : ℝ) (hε : ε ≠ 1) (hu : u ≠ 0) :
    (Polynomial.X - Polynomial.C (cR + (cP / u) * (1 / (1 - ε)) * v)) ∣
      (baselineJacobian bU ε cP u cR v (baselineInteriorEquil cP u ε)).charpoly :=
  Polynomial.dvd_iff_isRoot.mpr (baselineInteriorEquil_charpoly_isRoot bU ε cP u cR v hε hu)

/-- The real eigenvalue `cR + (cP / u) * (1 / (1 - ε)) * v` of the Jacobian at
`baselineInteriorEquil cP u ε` is strictly positive whenever `cR > 0`, `cP ≥ 0`, `u > 0`,
`ε < 0`, and `v ≥ 0`, proving linear instability of the non-vertex equilibrium. -/
theorem baselineInteriorEquil_unstable_eigenvalue_pos {cR cP u ε v : ℝ} (hcR : 0 < cR)
    (hcP : 0 ≤ cP) (hu : 0 < u) (hε : ε < 0) (hv : 0 ≤ v) :
    0 < cR + (cP / u) * (1 / (1 - ε)) * v := by
  have h1 : 0 ≤ cP / u := div_nonneg hcP hu.le
  have h2 : 0 ≤ 1 / (1 - ε) := one_div_nonneg.mpr (by linarith)
  have h3 : 0 ≤ (cP / u) * (1 / (1 - ε)) * v := mul_nonneg (mul_nonneg h1 h2) hv
  linarith

end

end Papers.arxiv_2403_09510

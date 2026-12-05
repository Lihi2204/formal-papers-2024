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
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.IsDiag
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Extended Regulator-Reward and Conditional-Trust Replicator Dynamics

This module formalizes the equilibrium and linear stability analysis for the two extended
infinite-population replicator models from Section 3 of Alalawi et al. (`arXiv:2403.09510v1`):

1. **Extended regulator-reward replicator dynamics** (`extendedField`): connection to
   `rewardPayoff` via `StochasticDynamics.multiReplicatorVel`, vertex equilibria, the interior
   equilibrium `extendedInteriorEquil` together with source discrepancy repairs for Eqs. (12)--(13)
   (missing factor `cR` in `z*` and inverted sign condition `bfo < v`), the Jacobian
   `extendedJacobian` with `HasFDerivAt`, diagonalization and characteristic polynomial at
   vertices, and the complete vertex stability classification for `ε > 0` and `ε < 0`
   (including the refutation of the paper's stability claim for `(1, 1, 0)` when `ε < 0`).
2. **Conditional-trust replicator dynamics** (`conditionalTrustField`): connection to
   `conditionalTrustPayoff`, the line of defecting-regulator equilibria `(x, 0, 0)`, the
   Jacobian `conditionalTrustJacobian` with `HasFDerivAt`, and asymptotic stability of the
   all-cooperative equilibrium `(1, 1, 1)` iff `0 < bU`, `cP < u`, and `cR < bR`.

All definitions and proofs are carried out under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_09510

open Matrix Polynomial

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  fin_cases i <;> simp

private theorem vec3_zero (a b c : ℝ) : ![a, b, c] 0 = a := rfl

private theorem vec3_one (a b c : ℝ) : ![a, b, c] 1 = b := rfl

private theorem vec3_two (a b c : ℝ) : ![a, b, c] 2 = c := rfl

/-! ## Extended Regulator-Reward Replicator Vector Field -/

/-- Replicator vector field for the extended three-population AI governance model in which
cooperating regulators receive capture reward `bfo` when users adopt and creators defect. -/
def extendedField (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * (1 - p 0) * (bU * (p 1 + ε * (1 - p 1))),
    p 1 * (1 - p 1) * (-cP + u * p 0 * p 2),
    p 2 * (1 - p 2) * (-cR + p 0 * (1 - p 1) * (bfo - v))]

/-- Definitional equation for `extendedField`. -/
theorem extendedField_def (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedField bU ε cP u cR v bfo p =
      ![p 0 * (1 - p 0) * (bU * (p 1 + ε * (1 - p 1))),
        p 1 * (1 - p 1) * (-cP + u * p 0 * p 2),
        p 2 * (1 - p 2) * (-cR + p 0 * (1 - p 1) * (bfo - v))] := by
  unfold extendedField
  rfl

/-- User coordinate of `extendedField`. -/
@[simp]
theorem extendedField_zero (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedField bU ε cP u cR v bfo p 0 =
      p 0 * (1 - p 0) * (bU * (p 1 + ε * (1 - p 1))) := by
  rw [extendedField_def]
  rfl

/-- Creator coordinate of `extendedField`. -/
@[simp]
theorem extendedField_one (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedField bU ε cP u cR v bfo p 1 =
      p 1 * (1 - p 1) * (-cP + u * p 0 * p 2) := by
  rw [extendedField_def]
  rfl

/-- Regulator coordinate of `extendedField`. -/
@[simp]
theorem extendedField_two (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedField bU ε cP u cR v bfo p 2 =
      p 2 * (1 - p 2) * (-cR + p 0 * (1 - p 1) * (bfo - v)) := by
  rw [extendedField_def]
  rfl

private theorem update_twoStrategyProfile_zero (p : Fin 3 → ℝ) (a : Fin 2) :
    Function.update (twoStrategyProfile p) 0 (Pi.single a 1) =
      pureUserProfile a (p 1) (p 2) := by
  ext k
  fin_cases k <;> simp

private theorem update_twoStrategyProfile_one (p : Fin 3 → ℝ) (a : Fin 2) :
    Function.update (twoStrategyProfile p) 1 (Pi.single a 1) =
      pureCreatorProfile (p 0) a (p 2) := by
  ext k
  fin_cases k <;> simp

private theorem update_twoStrategyProfile_two (p : Fin 3 → ℝ) (a : Fin 2) :
    Function.update (twoStrategyProfile p) 2 (Pi.single a 1) =
      pureRegulatorProfile (p 0) (p 1) a := by
  ext k
  fin_cases k <;> simp

/-- `extendedField` agrees with the two-strategy multi-population replicator vector field
induced by `rewardPayoff`. -/
theorem extendedField_eq_multiReplicator (bU ε bP cP bR cR v u bfo : ℝ) (p : Fin 3 → ℝ)
    (i : Fin 3) :
    extendedField bU ε cP u cR v bfo p i =
      multiReplicatorVel
        (fun k j w ↦
          GameTheory.multilinearPayoff (rewardPayoff bU ε bP cP bR cR v u bfo) k
            (Function.update w k (Pi.single j 1)))
        (twoStrategyProfile p) i 0 := by
  rw [twoStrategy_replicator_eq]
  rcases fin3_eq i with rfl | rfl | rfl
  · rw [update_twoStrategyProfile_zero, update_twoStrategyProfile_zero,
      reward_user_fitness_diff, extendedField_zero]
  · rw [update_twoStrategyProfile_one, update_twoStrategyProfile_one,
      reward_creator_fitness_diff, extendedField_one]
  · rw [update_twoStrategyProfile_two, update_twoStrategyProfile_two,
      reward_regulator_fitness_diff, extendedField_two]

/-- Every vertex of the unit cube `[0, 1]^3` is an equilibrium of `extendedField`. -/
theorem extendedField_eq_zero_of_isVertex (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    extendedField bU ε cP u cR v bfo p = 0 := by
  ext i
  rcases fin3_eq i with rfl | rfl | rfl
  · rcases hp 0 with h | h <;> simp [h]
  · rcases hp 1 with h | h <;> simp [h]
  · rcases hp 2 with h | h <;> simp [h]

/-! ## Interior Equilibrium of the Extended Model and Source Discrepancies -/

/-- Exact interior equilibrium `(x*, y*, z*)` of the extended regulator-reward replicator
dynamics, correcting the missing `cR` factor in the denominator of `z*`. -/
noncomputable def extendedInteriorEquil (cP u cR v bfo ε : ℝ) : Fin 3 → ℝ :=
  ![cR * (1 - ε) / (bfo - v), ε / (ε - 1), cP * (bfo - v) / (u * cR * (1 - ε))]

/-- Definitional equation for `extendedInteriorEquil`. -/
theorem extendedInteriorEquil_def (cP u cR v bfo ε : ℝ) :
    extendedInteriorEquil cP u cR v bfo ε =
      ![cR * (1 - ε) / (bfo - v), ε / (ε - 1), cP * (bfo - v) / (u * cR * (1 - ε))] := by
  unfold extendedInteriorEquil
  rfl

/-- First coordinate of `extendedInteriorEquil`. -/
@[simp]
theorem extendedInteriorEquil_zero (cP u cR v bfo ε : ℝ) :
    extendedInteriorEquil cP u cR v bfo ε 0 = cR * (1 - ε) / (bfo - v) := by
  rw [extendedInteriorEquil_def]
  rfl

/-- Second coordinate of `extendedInteriorEquil`. -/
@[simp]
theorem extendedInteriorEquil_one (cP u cR v bfo ε : ℝ) :
    extendedInteriorEquil cP u cR v bfo ε 1 = ε / (ε - 1) := by
  rw [extendedInteriorEquil_def]
  rfl

/-- Third coordinate of `extendedInteriorEquil`. -/
@[simp]
theorem extendedInteriorEquil_two (cP u cR v bfo ε : ℝ) :
    extendedInteriorEquil cP u cR v bfo ε 2 = cP * (bfo - v) / (u * cR * (1 - ε)) := by
  rw [extendedInteriorEquil_def]
  rfl

/-- `extendedInteriorEquil` is an equilibrium of `extendedField` whenever its denominators are
nonzero. -/
theorem extendedField_interiorEquil_eq_zero (bU ε cP u cR v bfo : ℝ)
    (hbv : bfo ≠ v) (hε : ε ≠ 1) (hu : u ≠ 0) (hcR : cR ≠ 0) :
    extendedField bU ε cP u cR v bfo (extendedInteriorEquil cP u cR v bfo ε) = 0 := by
  have h1 : bfo - v ≠ 0 := sub_ne_zero.mpr hbv
  have h2 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε
  have h3 : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε)
  ext i
  rcases fin3_eq i with rfl | rfl | rfl
  · simp only [extendedField_zero, extendedInteriorEquil_zero, extendedInteriorEquil_one,
      Pi.zero_apply]
    field_simp
    ring
  · simp only [extendedField_one, extendedInteriorEquil_zero, extendedInteriorEquil_one,
      extendedInteriorEquil_two, Pi.zero_apply]
    field_simp
    ring
  · simp only [extendedField_two, extendedInteriorEquil_zero, extendedInteriorEquil_one,
      Pi.zero_apply]
    field_simp
    ring

/-- Under the natural parameter inequalities (`ε < 0`, `0 < cR`, `0 < cP`,
`cR * (1 - ε) < bfo - v`, and `cP * (bfo - v) < u * cR * (1 - ε)`), every coordinate of
`extendedInteriorEquil` lies strictly in `(0, 1)` (in particular forcing `v < bfo`). -/
theorem extendedInteriorEquil_mem_Ioo {cP u cR v bfo ε : ℝ}
    (hε : ε < 0) (hcR : 0 < cR) (hcP : 0 < cP)
    (hx : cR * (1 - ε) < bfo - v) (hz : cP * (bfo - v) < u * cR * (1 - ε)) :
    ∀ i : Fin 3, extendedInteriorEquil cP u cR v bfo ε i ∈ Set.Ioo 0 1 := by
  have h1mε : 0 < 1 - ε := by linarith
  have hbv : 0 < bfo - v := lt_trans (mul_pos hcR h1mε) hx
  have hden : 0 < u * cR * (1 - ε) := lt_trans (mul_pos hcP hbv) hz
  intro i
  rcases fin3_eq i with rfl | rfl | rfl
  · simp only [extendedInteriorEquil_zero, Set.mem_Ioo]
    exact ⟨div_pos (mul_pos hcR h1mε) hbv, (div_lt_one hbv).mpr hx⟩
  · simp only [extendedInteriorEquil_one, Set.mem_Ioo]
    have hεm1 : ε - 1 < 0 := by linarith
    refine ⟨div_pos_of_neg_of_neg hε hεm1, ?_⟩
    rw [div_lt_one_of_neg hεm1]
    linarith
  · simp only [extendedInteriorEquil_two, Set.mem_Ioo]
    exact ⟨div_pos (mul_pos hcP hbv) hden, (div_lt_one hden).mpr hz⟩

/-- Unamended interior equilibrium formula from Eq. (12) of the source preprint, omitting `cR`
from the denominator of the third coordinate. -/
noncomputable def unamendedExtendedInteriorEquil (cP u cR v bfo ε : ℝ) : Fin 3 → ℝ :=
  ![cR * (1 - ε) / (bfo - v), ε / (ε - 1), cP * (bfo - v) / (u * (1 - ε))]

/-- Definitional equation for `unamendedExtendedInteriorEquil`. -/
theorem unamendedExtendedInteriorEquil_def (cP u cR v bfo ε : ℝ) :
    unamendedExtendedInteriorEquil cP u cR v bfo ε =
      ![cR * (1 - ε) / (bfo - v), ε / (ε - 1), cP * (bfo - v) / (u * (1 - ε))] := by
  unfold unamendedExtendedInteriorEquil
  rfl

/-- First coordinate of `unamendedExtendedInteriorEquil`. -/
@[simp]
theorem unamendedExtendedInteriorEquil_zero (cP u cR v bfo ε : ℝ) :
    unamendedExtendedInteriorEquil cP u cR v bfo ε 0 = cR * (1 - ε) / (bfo - v) := by
  rw [unamendedExtendedInteriorEquil_def]
  rfl

/-- Second coordinate of `unamendedExtendedInteriorEquil`. -/
@[simp]
theorem unamendedExtendedInteriorEquil_one (cP u cR v bfo ε : ℝ) :
    unamendedExtendedInteriorEquil cP u cR v bfo ε 1 = ε / (ε - 1) := by
  rw [unamendedExtendedInteriorEquil_def]
  rfl

/-- Third coordinate of `unamendedExtendedInteriorEquil`. -/
@[simp]
theorem unamendedExtendedInteriorEquil_two (cP u cR v bfo ε : ℝ) :
    unamendedExtendedInteriorEquil cP u cR v bfo ε 2 = cP * (bfo - v) / (u * (1 - ε)) := by
  rw [unamendedExtendedInteriorEquil_def]
  rfl

/-- Source discrepancy for Eq. (12): unless `cR = 1` or `ε = 0`, the unamended formula
`unamendedExtendedInteriorEquil` fails to make the creator component of `extendedField` vanish. -/
theorem unamended_interiorEquil_not_equilibrium (bU ε cP u cR v bfo : ℝ)
    (hε0 : ε ≠ 0) (hε1 : ε ≠ 1) (hbv : bfo ≠ v) (hu : u ≠ 0) (hcP : cP ≠ 0) (hcR : cR ≠ 1) :
    extendedField bU ε cP u cR v bfo
      (unamendedExtendedInteriorEquil cP u cR v bfo ε) 1 ≠ 0 := by
  have h1 : bfo - v ≠ 0 := sub_ne_zero.mpr hbv
  have h2 : ε - 1 ≠ 0 := sub_ne_zero.mpr hε1
  have h3 : 1 - ε ≠ 0 := sub_ne_zero.mpr (Ne.symm hε1)
  have hcR1 : cR - 1 ≠ 0 := sub_ne_zero.mpr hcR
  have hcalc :
      extendedField bU ε cP u cR v bfo
        (unamendedExtendedInteriorEquil cP u cR v bfo ε) 1 =
        -(ε * cP * (cR - 1)) / (ε - 1) ^ 2 := by
    simp only [extendedField_one, unamendedExtendedInteriorEquil_zero,
      unamendedExtendedInteriorEquil_one, unamendedExtendedInteriorEquil_two]
    field_simp
    ring
  rw [hcalc]
  refine div_ne_zero ?_ (pow_ne_zero 2 h2)
  exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hε0 hcP) hcR1)

/-- Concrete parameter witness from the paper's Figure 1(f) simulation showing that
`extendedInteriorEquil` is an interior equilibrium in `(0, 1)^3`, whereas the unamended Eq. (12)
formula gives nonzero creator velocity `-1 / 16`. -/
theorem unamended_interiorEquil_witness_discrepancy :
    let bU : ℝ := 4
    let ε : ℝ := -1
    let cP : ℝ := 1 / 2
    let u : ℝ := 3 / 2
    let cR : ℝ := 1 / 2
    let v : ℝ := 1 / 2
    let bfo : ℝ := 2
    (∀ i : Fin 3, extendedInteriorEquil cP u cR v bfo ε i ∈ Set.Ioo 0 1) ∧
      extendedField bU ε cP u cR v bfo (extendedInteriorEquil cP u cR v bfo ε) = 0 ∧
      extendedField bU ε cP u cR v bfo (unamendedExtendedInteriorEquil cP u cR v bfo ε) 1 =
        -(1 / 16 : ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · exact extendedInteriorEquil_mem_Ioo (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact extendedField_interiorEquil_eq_zero 4 (-1) (1 / 2) (3 / 2) (1 / 2) (1 / 2) 2
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · simp
    norm_num

/-- Source discrepancy for the parenthetical condition `bfo < v` at line 570: whenever `ε < 0`,
`0 < cR`, and `bfo < v`, the first coordinate of `extendedInteriorEquil` is strictly negative. -/
theorem interiorEquil_first_coord_neg_of_bfo_lt_v {cP u cR v bfo ε : ℝ}
    (hε : ε < 0) (hcR : 0 < cR) (hbv : bfo < v) :
    extendedInteriorEquil cP u cR v bfo ε 0 < 0 := by
  simp only [extendedInteriorEquil_zero]
  exact div_neg_of_pos_of_neg (mul_pos hcR (by linarith)) (sub_neg.mpr hbv)

/-! ## Extended Jacobian Matrix and Vertex Linear Stability Classification -/

/-- Jacobian matrix `DF(x, y, z)` of `extendedField` at `p = ![x, y, z]`. -/
def extendedJacobian (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![bU * (1 - 2 * p 0) * (p 1 + ε * (1 - p 1)),
      bU * p 0 * (1 - p 0) * (1 - ε),
      0],
    ![u * p 1 * (1 - p 1) * p 2,
      (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
      u * p 1 * (1 - p 1) * p 0],
    ![-p 2 * (1 - p 2) * (1 - p 1) * (v - bfo),
      p 0 * (v - bfo) * p 2 * (1 - p 2),
      (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * (v - bfo))]
  ]

/-- Definitional equation for `extendedJacobian`. -/
theorem extendedJacobian_def (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p =
      Matrix.of ![
        ![bU * (1 - 2 * p 0) * (p 1 + ε * (1 - p 1)),
          bU * p 0 * (1 - p 0) * (1 - ε),
          0],
        ![u * p 1 * (1 - p 1) * p 2,
          (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
          u * p 1 * (1 - p 1) * p 0],
        ![-p 2 * (1 - p 2) * (1 - p 1) * (v - bfo),
          p 0 * (v - bfo) * p 2 * (1 - p 2),
          (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * (v - bfo))]
      ] := by
  unfold extendedJacobian
  rfl

/-- `(0, 0)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_zero_zero (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 0 0 =
      bU * (1 - 2 * p 0) * (p 1 + ε * (1 - p 1)) := by
  rw [extendedJacobian_def]
  rfl

/-- `(0, 1)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_zero_one (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 0 1 = bU * p 0 * (1 - p 0) * (1 - ε) := by
  rw [extendedJacobian_def]
  rfl

/-- `(0, 2)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_zero_two (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 0 2 = 0 := by
  rw [extendedJacobian_def]
  rfl

/-- `(1, 0)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_one_zero (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 1 0 = u * p 1 * (1 - p 1) * p 2 := by
  rw [extendedJacobian_def]
  rfl

/-- `(1, 1)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_one_one (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 1 1 = (1 - 2 * p 1) * (-cP + u * p 0 * p 2) := by
  rw [extendedJacobian_def]
  rfl

/-- `(1, 2)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_one_two (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 1 2 = u * p 1 * (1 - p 1) * p 0 := by
  rw [extendedJacobian_def]
  rfl

/-- `(2, 0)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_two_zero (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 2 0 = -p 2 * (1 - p 2) * (1 - p 1) * (v - bfo) := by
  rw [extendedJacobian_def]
  rfl

/-- `(2, 1)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_two_one (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 2 1 = p 0 * (v - bfo) * p 2 * (1 - p 2) := by
  rw [extendedJacobian_def]
  rfl

/-- `(2, 2)` entry of `extendedJacobian`. -/
@[simp]
theorem extendedJacobian_two_two (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    extendedJacobian bU ε cP u cR v bfo p 2 2 =
      (1 - 2 * p 2) * (-cR - p 0 * (1 - p 1) * (v - bfo)) := by
  rw [extendedJacobian_def]
  rfl

private theorem hasFDerivAt_one_sub (i : Fin 3) (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ 1 - q i)
      (-ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p := by
  have hi : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p :=
    hasFDerivAt_apply (𝕜 := ℝ) i p
  refine ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) p).fun_sub hi).congr_fderiv ?_
  ext v
  simp

private theorem hasFDerivAt_proj_mul_one_sub (i : Fin 3) (p : Fin 3 → ℝ) :
    HasFDerivAt (fun q : Fin 3 → ℝ ↦ q i * (1 - q i))
      ((1 - 2 * p i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p := by
  have hi : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i) p :=
    hasFDerivAt_apply (𝕜 := ℝ) i p
  refine (hi.mul (hasFDerivAt_one_sub i p)).congr_fderiv ?_
  ext v
  simp
  ring

/-- `extendedField` is Fréchet differentiable everywhere with derivative given by
`extendedJacobian`. -/
theorem hasFDerivAt_extendedField (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (extendedField bU ε cP u cR v bfo)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (extendedJacobian bU ε cP u cR v bfo p)))
      p := by
  rw [hasFDerivAt_pi']
  intro i
  rcases fin3_eq i with rfl | rfl | rfl
  · have hfun :
        (fun q : Fin 3 → ℝ ↦ extendedField bU ε cP u cR v bfo q 0) =
          fun q ↦ q 0 * (1 - q 0) * (bU * (q 1 + ε * (1 - q 1))) := by
      ext q
      exact extendedField_zero bU ε cP u cR v bfo q
    rw [hfun]
    have h0 := hasFDerivAt_proj_mul_one_sub 0 p
    have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) p :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 p
    have hg := (h1.add ((hasFDerivAt_one_sub 1 p).const_mul ε)).const_mul bU
    refine (h0.mul hg).congr_fderiv ?_
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hfun :
        (fun q : Fin 3 → ℝ ↦ extendedField bU ε cP u cR v bfo q 1) =
          fun q ↦ q 1 * (1 - q 1) * (-cP + u * q 0 * q 2) := by
      ext q
      exact extendedField_one bU ε cP u cR v bfo q
    rw [hfun]
    have h1 := hasFDerivAt_proj_mul_one_sub 1 p
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ u * q 0)
        (u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p :=
      (hasFDerivAt_apply (𝕜 := ℝ) 0 p).const_mul u
    have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) p :=
      hasFDerivAt_apply (𝕜 := ℝ) 2 p
    have hg := (hasFDerivAt_const (𝕜 := ℝ) (-cP) p).add (h0.mul h2)
    refine (h1.mul hg).congr_fderiv ?_
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hfun :
        (fun q : Fin 3 → ℝ ↦ extendedField bU ε cP u cR v bfo q 2) =
          fun q ↦ q 2 * (1 - q 2) * (-cR + q 0 * (1 - q 1) * (bfo - v)) := by
      ext q
      exact extendedField_two bU ε cP u cR v bfo q
    rw [hfun]
    have h2 := hasFDerivAt_proj_mul_one_sub 2 p
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 p
    have hg := (hasFDerivAt_const (𝕜 := ℝ) (-cR) p).add
      (((h0.mul (hasFDerivAt_one_sub 1 p)).mul_const (bfo - v)))
    refine (h2.mul hg).congr_fderiv ?_
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- At every vertex `p ∈ {0, 1}^3`, `extendedJacobian` is a diagonal matrix. -/
theorem extendedJacobian_vertex_isDiag (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    (extendedJacobian bU ε cP u cR v bfo p).IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rcases hp 0 with h | h <;> simp [h]
  · simp
  · rcases hp 1 with h | h <;> simp [h]
  · exact absurd rfl hij
  · rcases hp 1 with h | h <;> simp [h]
  · rcases hp 2 with h | h <;> simp [h]
  · rcases hp 2 with h | h <;> simp [h]
  · exact absurd rfl hij

/-- At every vertex `p ∈ {0, 1}^3`, the characteristic polynomial of `extendedJacobian` splits
over its diagonal entries. -/
theorem extendedJacobian_vertex_charpoly (bU ε cP u cR v bfo : ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    (extendedJacobian bU ε cP u cR v bfo p).charpoly =
      ∏ i : Fin 3, (X - C (extendedJacobian bU ε cP u cR v bfo p i i)) := by
  have hdiag := extendedJacobian_vertex_isDiag bU ε cP u cR v bfo p hp
  rw [← hdiag.diagonal_diag, Matrix.charpoly_diagonal]
  rfl

/-- A `3 × 3` real matrix satisfies `isHurwitzExtDiag3` when it is diagonal with all three
diagonal eigenvalues strictly negative. -/
def isHurwitzExtDiag3 (M : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  M.IsDiag ∧ ∀ i : Fin 3, M i i < 0

/-- Definitional equation for `isHurwitzExtDiag3`. -/
theorem isHurwitzExtDiag3_def (M : Matrix (Fin 3) (Fin 3) ℝ) :
    isHurwitzExtDiag3 M = (M.IsDiag ∧ ∀ i : Fin 3, M i i < 0) := by
  unfold isHurwitzExtDiag3
  rfl

/-- Explicit three-eigenvalue characterization of `isHurwitzExtDiag3`. -/
theorem isHurwitzExtDiag3_iff (M : Matrix (Fin 3) (Fin 3) ℝ) :
    isHurwitzExtDiag3 M ↔ M.IsDiag ∧ M 0 0 < 0 ∧ M 1 1 < 0 ∧ M 2 2 < 0 := by
  rw [isHurwitzExtDiag3_def]
  constructor
  · rintro ⟨hdiag, hlt⟩
    exact ⟨hdiag, hlt 0, hlt 1, hlt 2⟩
  · rintro ⟨hdiag, h0, h1, h2⟩
    refine ⟨hdiag, fun i ↦ ?_⟩
    rcases fin3_eq i with rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact h2

/-- A diagonal `3 × 3` matrix is Hurwitz-stable if and only if every root of its characteristic
polynomial is strictly negative. -/
theorem isHurwitzExtDiag3_iff_forall_root_charpoly_lt_zero {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hdiag : M.IsDiag) :
    isHurwitzExtDiag3 M ↔ ∀ μ : ℝ, M.charpoly.IsRoot μ → μ < 0 := by
  have hchar : M.charpoly = ∏ i : Fin 3, (X - C (M i i)) := by
    rw [← hdiag.diagonal_diag, Matrix.charpoly_diagonal]
    rfl
  rw [isHurwitzExtDiag3_def]
  constructor
  · rintro ⟨_, hlt⟩ μ hroot
    rw [IsRoot, hchar, eval_prod] at hroot
    simp only [eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, Finset.mem_univ,
      true_and] at hroot
    rcases hroot with ⟨i, hi⟩
    rw [sub_eq_zero] at hi
    exact hi ▸ hlt i
  · intro hμ
    refine ⟨hdiag, fun i ↦ hμ (M i i) ?_⟩
    rw [IsRoot, hchar, eval_prod]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp

private theorem eq_vec3_of_isVertex {p : Fin 3 → ℝ} (_hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    p = ![p 0, p 1, p 2] := by
  ext i
  rcases fin3_eq i with rfl | rfl | rfl <;> rfl

private theorem isVertex_vec3 {a b c : ℝ} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1)
    (hc : c = 0 ∨ c = 1) (i : Fin 3) : ![a, b, c] i = 0 ∨ ![a, b, c] i = 1 := by
  rcases fin3_eq i with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

private theorem isHurwitzExtDiag3_extended_vec_iff (bU ε cP u cR v bfo x y z : ℝ)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![x, y, z]) ↔
      bU * (1 - 2 * x) * (y + ε * (1 - y)) < 0 ∧
        (1 - 2 * y) * (-cP + u * x * z) < 0 ∧
        (1 - 2 * z) * (-cR - x * (1 - y) * (v - bfo)) < 0 := by
  have hdiag : (extendedJacobian bU ε cP u cR v bfo ![x, y, z]).IsDiag :=
    extendedJacobian_vertex_isDiag bU ε cP u cR v bfo ![x, y, z] (isVertex_vec3 hx hy hz)
  rw [isHurwitzExtDiag3_iff]
  simp only [hdiag, true_and, extendedJacobian_zero_zero, extendedJacobian_one_one,
    extendedJacobian_two_two, vec3_zero, vec3_one, vec3_two]

/-- When `0 < bU`, `0 < ε`, and `0 < cP`, the vertex `![1, 0, 0]` is Hurwitz-stable if and only
if `bfo - v < cR`. -/
theorem extended_vertex_100_stable_iff {bU ε cP u cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : 0 < ε) (hcP : 0 < cP) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 0, 0]) ↔ bfo - v < cR := by
  rw [isHurwitzExtDiag3_extended_vec_iff bU ε cP u cR v bfo 1 0 0
    (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)]
  constructor
  · intro h; linarith [h.2.2]
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_pos hbU hε]
    · linarith
    · linarith

/-- Under `v < bfo`, `0 < bU`, `0 < ε`, and `0 < cP`, the vertex `![1, 0, 0]` is Hurwitz-stable
if and only if `-cR < v - bfo ∧ v - bfo < 0`. -/
theorem extended_vertex_100_stable_of_v_lt_bfo_iff {bU ε cP u cR v bfo : ℝ}
    (hv : v < bfo) (hbU : 0 < bU) (hε : 0 < ε) (hcP : 0 < cP) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 0, 0]) ↔
      -cR < v - bfo ∧ v - bfo < 0 := by
  rw [extended_vertex_100_stable_iff hbU hε hcP]
  constructor
  · intro h; exact ⟨by linarith, sub_neg.mpr hv⟩
  · intro h; linarith [h.1]

/-- When `0 < bU` and `0 < ε`, the vertex `![1, 0, 1]` is Hurwitz-stable if and only if
`u < cP` and `cR < bfo - v`. -/
theorem extended_vertex_101_stable_iff {bU ε cP u cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : 0 < ε) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 0, 1]) ↔
      u < cP ∧ cR < bfo - v := by
  rw [isHurwitzExtDiag3_extended_vec_iff bU ε cP u cR v bfo 1 0 1
    (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)]
  constructor
  · intro h; exact ⟨by linarith [h.2.1], by linarith [h.2.2]⟩
  · intro h
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_pos hbU hε]
    · linarith [h.1]
    · linarith [h.2]

/-- At the vertex `(1, 1, 0)`, the creator eigenvalue of `extendedJacobian` equals `cP`
(independently of `ε` and `u`). -/
theorem extended_vertex_110_unstable (bU ε cP u cR v bfo : ℝ) :
    extendedJacobian bU ε cP u cR v bfo ![1, 1, 0] 1 1 = cP := by
  simp [vec3_two]
  ring

/-- When `0 < cP`, the vertex `(1, 1, 0)` has a strictly positive eigenvalue and is therefore
never Hurwitz-stable. -/
theorem extended_vertex_110_not_hurwitz {bU ε cP u cR v bfo : ℝ} (hcP : 0 < cP) :
    ¬ isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 1, 0]) := by
  intro h
  have h1 : extendedJacobian bU ε cP u cR v bfo ![1, 1, 0] 1 1 < 0 := h.2 1
  rw [extended_vertex_110_unstable] at h1
  linarith

/-- At the vertex `(1, 1, 1)`, the regulator eigenvalue of `extendedJacobian` equals `cR`. -/
theorem extended_vertex_111_unstable (bU ε cP u cR v bfo : ℝ) :
    extendedJacobian bU ε cP u cR v bfo ![1, 1, 1] 2 2 = cR := by
  simp [vec3_two]
  ring

/-- When `0 < cR`, the vertex `(1, 1, 1)` has a strictly positive eigenvalue and is therefore
never Hurwitz-stable. -/
theorem extended_vertex_111_not_hurwitz {bU ε cP u cR v bfo : ℝ} (hcR : 0 < cR) :
    ¬ isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 1, 1]) := by
  intro h
  have h2 : extendedJacobian bU ε cP u cR v bfo ![1, 1, 1] 2 2 < 0 := h.2 2
  rw [extended_vertex_111_unstable] at h2
  linarith

/-- Complete vertex linear-stability classification for `ε > 0` (`0 < bU`, `0 < ε`, `0 < cP`,
`0 < cR`): a vertex `p ∈ {0, 1}^3` is Hurwitz-stable iff either `p = ![1, 0, 0]` with
`bfo - v < cR`, or `p = ![1, 0, 1]` with `u < cP` and `cR < bfo - v`. -/
theorem extended_vertex_stable_pos_eps_iff {bU ε cP u cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : 0 < ε) (hcP : 0 < cP) (hcR : 0 < cR)
    {p : Fin 3 → ℝ} (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo p) ↔
      (p = ![1, 0, 0] ∧ bfo - v < cR) ∨ (p = ![1, 0, 1] ∧ u < cP ∧ cR < bfo - v) := by
  rcases hp 0 with h0 | h0
  · constructor
    · intro h
      have hJ0 : extendedJacobian bU ε cP u cR v bfo p 0 0 < 0 := h.2 0
      simp only [extendedJacobian_zero_zero, h0] at hJ0
      rcases hp 1 with h1 | h1 <;> simp only [h1] at hJ0
      · linarith [mul_pos hbU hε]
      · linarith
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;>
        exact absurd (h0.symm.trans (congrFun h 0)) (by norm_num)
  · rcases hp 1 with h1 | h1
    · rcases hp 2 with h2 | h2
      · have hp0 : p = ![1, 0, 0] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        rw [extended_vertex_100_stable_iff hbU hε hcP]
        constructor
        · intro h; exact Or.inl ⟨rfl, h⟩
        · rintro (⟨_, h⟩ | ⟨h, _⟩)
          · exact h
          · exact absurd (congrFun h 2) (by norm_num)
      · have hp0 : p = ![1, 0, 1] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        rw [extended_vertex_101_stable_iff hbU hε]
        constructor
        · intro h; exact Or.inr ⟨rfl, h⟩
        · rintro (⟨h, _⟩ | ⟨_, h⟩)
          · exact absurd (congrFun h 2) (by norm_num)
          · exact h
    · rcases hp 2 with h2 | h2
      · have hp0 : p = ![1, 1, 0] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        constructor
        · intro h; exact absurd h (extended_vertex_110_not_hurwitz hcP)
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (congrFun h 1) (by norm_num)
      · have hp0 : p = ![1, 1, 1] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        constructor
        · intro h; exact absurd h (extended_vertex_111_not_hurwitz hcR)
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact absurd (congrFun h 1) (by norm_num)

/-- When `bfo < v` (`v > bfo`) and `ε > 0`, `(1, 0, 0)` is the unique Hurwitz-stable vertex
equilibrium of `extendedField`. -/
theorem extended_vertex_stable_bfo_lt_v_pos_eps_iff {bU ε cP u cR v bfo : ℝ}
    (hbv : bfo < v) (hbU : 0 < bU) (hε : 0 < ε) (hcP : 0 < cP) (hcR : 0 < cR)
    {p : Fin 3 → ℝ} (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo p) ↔ p = ![1, 0, 0] := by
  rw [extended_vertex_stable_pos_eps_iff hbU hε hcP hcR hp]
  constructor
  · rintro (⟨hp0, _⟩ | ⟨_, _, hlt⟩)
    · exact hp0
    · linarith
  · intro hp0
    exact Or.inl ⟨hp0, by linarith⟩

/-- Under the non-degeneracy conditions `u ≠ cP` and `bfo - v ≠ cR`, every non-Hurwitz vertex
in the `ε > 0` regime has a strictly positive eigenvalue. -/
theorem extended_vertex_pos_eps_unstable_iff {bU ε cP u cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : 0 < ε) (hcP : 0 < cP) (hcR : 0 < cR)
    (hu : u ≠ cP) (hbv : bfo - v ≠ cR)
    {p : Fin 3 → ℝ} (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    (∃ i : Fin 3, 0 < extendedJacobian bU ε cP u cR v bfo p i i) ↔
      ¬ ((p = ![1, 0, 0] ∧ bfo - v < cR) ∨ (p = ![1, 0, 1] ∧ u < cP ∧ cR < bfo - v)) := by
  rw [← extended_vertex_stable_pos_eps_iff hbU hε hcP hcR hp]
  constructor
  · rintro ⟨i, hi⟩ hst
    exact absurd (lt_trans hi (hst.2 i)) (lt_irrefl 0)
  · intro hnot
    rcases hp 0 with h0 | h0
    · refine ⟨0, ?_⟩
      simp only [extendedJacobian_zero_zero, h0]
      rcases hp 1 with h1 | h1 <;> simp only [h1]
      · simpa using mul_pos hbU hε
      · simpa using hbU
    · rcases hp 1 with h1 | h1
      · rcases hp 2 with h2 | h2
        · have hp0 : p = ![1, 0, 0] := by
            rw [eq_vec3_of_isVertex hp, h0, h1, h2]
          subst hp0
          rw [extended_vertex_100_stable_iff hbU hε hcP, not_lt] at hnot
          refine ⟨2, ?_⟩
          simp only [extendedJacobian_two_two, vec3_zero, vec3_one, vec3_two]
          linarith [lt_of_le_of_ne hnot hbv.symm]
        · have hp0 : p = ![1, 0, 1] := by
            rw [eq_vec3_of_isVertex hp, h0, h1, h2]
          subst hp0
          rw [extended_vertex_101_stable_iff hbU hε, not_and_or, not_lt, not_lt] at hnot
          rcases hnot with hle | hle
          · refine ⟨1, ?_⟩
            simp only [extendedJacobian_one_one, vec3_zero, vec3_one, vec3_two]
            linarith [lt_of_le_of_ne hle hu.symm]
          · refine ⟨2, ?_⟩
            simp only [extendedJacobian_two_two, vec3_zero, vec3_one, vec3_two]
            linarith [lt_of_le_of_ne hle hbv]
      · rcases hp 2 with h2 | h2
        · have hp0 : p = ![1, 1, 0] := by
            rw [eq_vec3_of_isVertex hp, h0, h1, h2]
          subst hp0
          exact ⟨1, by rw [extended_vertex_110_unstable]; exact hcP⟩
        · have hp0 : p = ![1, 1, 1] := by
            rw [eq_vec3_of_isVertex hp, h0, h1, h2]
          subst hp0
          exact ⟨2, by rw [extended_vertex_111_unstable]; exact hcR⟩

/-- In the `ε < 0` regime, every vertex distinct from `![0, 0, 0]` has a strictly positive
eigenvalue. -/
theorem extended_vertex_neg_eps_pos_diag_of_ne_zero {bU ε cP u cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : ε < 0) (hcP : 0 < cP) (hcR : 0 < cR)
    {p : Fin 3 → ℝ} (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) (hne : p ≠ ![0, 0, 0]) :
    ∃ i : Fin 3, 0 < extendedJacobian bU ε cP u cR v bfo p i i := by
  rcases hp 0 with h0 | h0
  · rcases hp 1 with h1 | h1
    · rcases hp 2 with h2 | h2
      · exact absurd (by rw [eq_vec3_of_isVertex hp, h0, h1, h2]) hne
      · refine ⟨2, ?_⟩
        simp only [extendedJacobian_two_two, h0, h2]
        linarith
    · refine ⟨0, ?_⟩
      simp only [extendedJacobian_zero_zero, h0, h1]
      linarith
  · rcases hp 1 with h1 | h1
    · refine ⟨0, ?_⟩
      simp only [extendedJacobian_zero_zero, h0, h1]
      nlinarith [mul_neg_of_pos_of_neg hbU hε]
    · rcases hp 2 with h2 | h2
      · have hp0 : p = ![1, 1, 0] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        exact ⟨1, by rw [extended_vertex_110_unstable]; exact hcP⟩
      · have hp0 : p = ![1, 1, 1] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        exact ⟨2, by rw [extended_vertex_111_unstable]; exact hcR⟩

/-- Complete vertex linear-stability classification for `ε < 0` (`0 < bU`, `ε < 0`, `0 < cP`,
`0 < cR`): `![0, 0, 0]` is the unique Hurwitz-stable vertex equilibrium. In particular,
`![1, 1, 0]` is always unstable when `0 < cP`, correcting line 610 of the source preprint. -/
theorem extended_vertex_stable_neg_eps_iff {bU ε cP u cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : ε < 0) (hcP : 0 < cP) (hcR : 0 < cR)
    {p : Fin 3 → ℝ} (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo p) ↔ p = ![0, 0, 0] := by
  constructor
  · intro h
    by_contra hne
    rcases extended_vertex_neg_eps_pos_diag_of_ne_zero hbU hε hcP hcR hp hne with ⟨i, hi⟩
    exact absurd (lt_trans hi (h.2 i)) (lt_irrefl 0)
  · intro hp0
    subst hp0
    rw [isHurwitzExtDiag3_extended_vec_iff bU ε cP u cR v bfo 0 0 0
      (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)]
    refine ⟨?_, ?_, ?_⟩
    · nlinarith [mul_neg_of_pos_of_neg hbU hε]
    · linarith
    · linarith

/-- Concrete counterexample to line 610 of the source preprint using the Figure 1(f) simulation
parameters (`bU = 4`, `ε = -1`, `cP = 1/2`, `u = 3/2`, `cR = 1/2`, `v = 1/2`, `bfo = 2`):
although `ε < 0`, `cP < u`, and `v < bfo`, the vertex `(1, 1, 0)` has creator eigenvalue
`1 / 2 > 0` and is unstable. -/
theorem line610_110_discrepancy :
    let bU : ℝ := 4
    let ε : ℝ := -1
    let cP : ℝ := 1 / 2
    let u : ℝ := 3 / 2
    let cR : ℝ := 1 / 2
    let v : ℝ := 1 / 2
    let bfo : ℝ := 2
    extendedJacobian bU ε cP u cR v bfo ![1, 1, 0] 1 1 = 1 / 2 ∧
      0 < extendedJacobian bU ε cP u cR v bfo ![1, 1, 0] 1 1 ∧
      ¬ isHurwitzExtDiag3 (extendedJacobian bU ε cP u cR v bfo ![1, 1, 0]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [extended_vertex_110_unstable]
  · rw [extended_vertex_110_unstable]
    norm_num
  · exact extended_vertex_110_not_hurwitz (by norm_num)

/-! ## Conditional-Trust Replicator Dynamics and Stability -/

/-- Replicator vector field for the conditional-trust AI governance model, where users adopt
conditionally on regulator cooperation. -/
def conditionalTrustField (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 * (1 - p 0) * (bU * p 2 * (p 1 + ε * (1 - p 1))),
    p 1 * (1 - p 1) * (-cP + u * p 0 * p 2),
    p 2 * (1 - p 2) * (-cR + bR * p 0 + (bfo - v) * p 0 * (1 - p 1))]

/-- Definitional equation for `conditionalTrustField`. -/
theorem conditionalTrustField_def (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustField bU ε cP u bR cR v bfo p =
      ![p 0 * (1 - p 0) * (bU * p 2 * (p 1 + ε * (1 - p 1))),
        p 1 * (1 - p 1) * (-cP + u * p 0 * p 2),
        p 2 * (1 - p 2) * (-cR + bR * p 0 + (bfo - v) * p 0 * (1 - p 1))] := by
  unfold conditionalTrustField
  rfl

/-- User coordinate of `conditionalTrustField`. -/
@[simp]
theorem conditionalTrustField_zero (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustField bU ε cP u bR cR v bfo p 0 =
      p 0 * (1 - p 0) * (bU * p 2 * (p 1 + ε * (1 - p 1))) := by
  rw [conditionalTrustField_def]
  rfl

/-- Creator coordinate of `conditionalTrustField`. -/
@[simp]
theorem conditionalTrustField_one (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustField bU ε cP u bR cR v bfo p 1 =
      p 1 * (1 - p 1) * (-cP + u * p 0 * p 2) := by
  rw [conditionalTrustField_def]
  rfl

/-- Regulator coordinate of `conditionalTrustField`. -/
@[simp]
theorem conditionalTrustField_two (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustField bU ε cP u bR cR v bfo p 2 =
      p 2 * (1 - p 2) * (-cR + bR * p 0 + (bfo - v) * p 0 * (1 - p 1)) := by
  rw [conditionalTrustField_def]
  rfl

/-- `conditionalTrustField` agrees with the two-strategy multi-population replicator vector field
induced by `conditionalTrustPayoff`. -/
theorem conditionalTrustField_eq_multiReplicator (bU ε bP cP bR cR v u bfo : ℝ) (p : Fin 3 → ℝ)
    (i : Fin 3) :
    conditionalTrustField bU ε cP u bR cR v bfo p i =
      multiReplicatorVel
        (fun k j w ↦
          GameTheory.multilinearPayoff (conditionalTrustPayoff bU ε bP cP bR cR v u bfo) k
            (Function.update w k (Pi.single j 1)))
        (twoStrategyProfile p) i 0 := by
  rw [twoStrategy_replicator_eq]
  rcases fin3_eq i with rfl | rfl | rfl
  · rw [update_twoStrategyProfile_zero, update_twoStrategyProfile_zero,
      conditionalTrust_user_fitness_diff, conditionalTrustField_zero]
  · rw [update_twoStrategyProfile_one, update_twoStrategyProfile_one,
      conditionalTrust_creator_fitness_diff, conditionalTrustField_one]
  · rw [update_twoStrategyProfile_two, update_twoStrategyProfile_two,
      conditionalTrust_regulator_fitness_diff, conditionalTrustField_two]

/-- Every vertex of `[0, 1]^3` is an equilibrium of `conditionalTrustField`. -/
theorem conditionalTrustField_eq_zero_of_isVertex (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    conditionalTrustField bU ε cP u bR cR v bfo p = 0 := by
  ext i
  rcases fin3_eq i with rfl | rfl | rfl
  · rcases hp 0 with h | h <;> simp [h]
  · rcases hp 1 with h | h <;> simp [h]
  · rcases hp 2 with h | h <;> simp [h]

/-- In the conditional-trust model, the entire edge `(x, 0, 0)` where creators and regulators
defect is a line of equilibria. -/
theorem conditionalTrustField_line_equil (bU ε cP u bR cR v bfo x : ℝ) :
    conditionalTrustField bU ε cP u bR cR v bfo ![x, 0, 0] = 0 := by
  ext i
  rcases fin3_eq i with rfl | rfl | rfl <;> simp [vec3_two]

/-- Jacobian matrix `DG(x, y, z)` of `conditionalTrustField` at `p = ![x, y, z]`. -/
def conditionalTrustJacobian (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![
    ![bU * (1 - 2 * p 0) * p 2 * (p 1 + ε * (1 - p 1)),
      bU * p 0 * (1 - p 0) * p 2 * (1 - ε),
      bU * p 0 * (1 - p 0) * (p 1 + ε * (1 - p 1))],
    ![u * p 1 * (1 - p 1) * p 2,
      (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
      u * p 1 * (1 - p 1) * p 0],
    ![p 2 * (1 - p 2) * (bR + (bfo - v) * (1 - p 1)),
      -p 2 * (1 - p 2) * p 0 * (bfo - v),
      (1 - 2 * p 2) * (-cR + bR * p 0 + (bfo - v) * p 0 * (1 - p 1))]
  ]

/-- Definitional equation for `conditionalTrustJacobian`. -/
theorem conditionalTrustJacobian_def (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p =
      Matrix.of ![
        ![bU * (1 - 2 * p 0) * p 2 * (p 1 + ε * (1 - p 1)),
          bU * p 0 * (1 - p 0) * p 2 * (1 - ε),
          bU * p 0 * (1 - p 0) * (p 1 + ε * (1 - p 1))],
        ![u * p 1 * (1 - p 1) * p 2,
          (1 - 2 * p 1) * (-cP + u * p 0 * p 2),
          u * p 1 * (1 - p 1) * p 0],
        ![p 2 * (1 - p 2) * (bR + (bfo - v) * (1 - p 1)),
          -p 2 * (1 - p 2) * p 0 * (bfo - v),
          (1 - 2 * p 2) * (-cR + bR * p 0 + (bfo - v) * p 0 * (1 - p 1))]
      ] := by
  unfold conditionalTrustJacobian
  rfl

/-- `(0, 0)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_zero_zero (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 0 0 =
      bU * (1 - 2 * p 0) * p 2 * (p 1 + ε * (1 - p 1)) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(0, 1)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_zero_one (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 0 1 =
      bU * p 0 * (1 - p 0) * p 2 * (1 - ε) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(0, 2)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_zero_two (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 0 2 =
      bU * p 0 * (1 - p 0) * (p 1 + ε * (1 - p 1)) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(1, 0)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_one_zero (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 1 0 = u * p 1 * (1 - p 1) * p 2 := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(1, 1)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_one_one (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 1 1 =
      (1 - 2 * p 1) * (-cP + u * p 0 * p 2) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(1, 2)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_one_two (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 1 2 = u * p 1 * (1 - p 1) * p 0 := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(2, 0)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_two_zero (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 2 0 =
      p 2 * (1 - p 2) * (bR + (bfo - v) * (1 - p 1)) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(2, 1)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_two_one (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 2 1 =
      -p 2 * (1 - p 2) * p 0 * (bfo - v) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `(2, 2)` entry of `conditionalTrustJacobian`. -/
@[simp]
theorem conditionalTrustJacobian_two_two (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    conditionalTrustJacobian bU ε cP u bR cR v bfo p 2 2 =
      (1 - 2 * p 2) * (-cR + bR * p 0 + (bfo - v) * p 0 * (1 - p 1)) := by
  rw [conditionalTrustJacobian_def]
  rfl

/-- `conditionalTrustField` is Fréchet differentiable everywhere with derivative given by
`conditionalTrustJacobian`. -/
theorem hasFDerivAt_conditionalTrustField (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ) :
    HasFDerivAt (conditionalTrustField bU ε cP u bR cR v bfo)
      (LinearMap.toContinuousLinearMap
        (Matrix.toLin' (conditionalTrustJacobian bU ε cP u bR cR v bfo p)))
      p := by
  rw [hasFDerivAt_pi']
  intro i
  rcases fin3_eq i with rfl | rfl | rfl
  · have hfun :
        (fun q : Fin 3 → ℝ ↦ conditionalTrustField bU ε cP u bR cR v bfo q 0) =
          fun q ↦ q 0 * (1 - q 0) * (bU * q 2 * (q 1 + ε * (1 - q 1))) := by
      ext q
      exact conditionalTrustField_zero bU ε cP u bR cR v bfo q
    rw [hfun]
    have h0 := hasFDerivAt_proj_mul_one_sub 0 p
    have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ bU * q 2)
        (bU • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) p :=
      (hasFDerivAt_apply (𝕜 := ℝ) 2 p).const_mul bU
    have h1 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 1)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) p :=
      hasFDerivAt_apply (𝕜 := ℝ) 1 p
    refine (h0.mul (h2.mul (h1.add ((hasFDerivAt_one_sub 1 p).const_mul ε)))).congr_fderiv ?_
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hfun :
        (fun q : Fin 3 → ℝ ↦ conditionalTrustField bU ε cP u bR cR v bfo q 1) =
          fun q ↦ q 1 * (1 - q 1) * (-cP + u * q 0 * q 2) := by
      ext q
      exact conditionalTrustField_one bU ε cP u bR cR v bfo q
    rw [hfun]
    have h1 := hasFDerivAt_proj_mul_one_sub 1 p
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ u * q 0)
        (u • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p :=
      (hasFDerivAt_apply (𝕜 := ℝ) 0 p).const_mul u
    have h2 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 2)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 2) p :=
      hasFDerivAt_apply (𝕜 := ℝ) 2 p
    have hg := (hasFDerivAt_const (𝕜 := ℝ) (-cP) p).add (h0.mul h2)
    refine (h1.mul hg).congr_fderiv ?_
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring
  · have hfun :
        (fun q : Fin 3 → ℝ ↦ conditionalTrustField bU ε cP u bR cR v bfo q 2) =
          fun q ↦ q 2 * (1 - q 2) * (-cR + bR * q 0 + (bfo - v) * q 0 * (1 - q 1)) := by
      ext q
      exact conditionalTrustField_two bU ε cP u bR cR v bfo q
    rw [hfun]
    have h2 := hasFDerivAt_proj_mul_one_sub 2 p
    have h0 : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p :=
      hasFDerivAt_apply (𝕜 := ℝ) 0 p
    have hbR : HasFDerivAt (fun q : Fin 3 → ℝ ↦ bR * q 0)
        (bR • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p :=
      h0.const_mul bR
    have h01 := (h0.const_mul (bfo - v)).mul (hasFDerivAt_one_sub 1 p)
    have hg := ((hasFDerivAt_const (𝕜 := ℝ) (-cR) p).add hbR).add h01
    refine (h2.mul hg).congr_fderiv ?_
    ext w
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    ring

/-- At every vertex `p ∈ {0, 1}^3`, `conditionalTrustJacobian` is a diagonal matrix. -/
theorem conditionalTrustJacobian_vertex_isDiag (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    (conditionalTrustJacobian bU ε cP u bR cR v bfo p).IsDiag := by
  intro i j hij
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rcases hp 0 with h | h <;> simp [h]
  · rcases hp 0 with h | h <;> simp [h]
  · rcases hp 1 with h | h <;> simp [h]
  · exact absurd rfl hij
  · rcases hp 1 with h | h <;> simp [h]
  · rcases hp 2 with h | h <;> simp [h]
  · rcases hp 2 with h | h <;> simp [h]
  · exact absurd rfl hij

/-- At every vertex `p ∈ {0, 1}^3`, the characteristic polynomial of `conditionalTrustJacobian`
splits over its diagonal entries. -/
theorem conditionalTrustJacobian_vertex_charpoly (bU ε cP u bR cR v bfo : ℝ) (p : Fin 3 → ℝ)
    (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    (conditionalTrustJacobian bU ε cP u bR cR v bfo p).charpoly =
      ∏ i : Fin 3, (X - C (conditionalTrustJacobian bU ε cP u bR cR v bfo p i i)) := by
  have hdiag := conditionalTrustJacobian_vertex_isDiag bU ε cP u bR cR v bfo p hp
  rw [← hdiag.diagonal_diag, Matrix.charpoly_diagonal]
  rfl

/-- Every point on the defecting-regulator equilibrium line `(x, 0, 0)` has zero user eigenvalue
and is therefore non-Hurwitz. -/
theorem conditionalTrust_line_equil_not_hurwitz (bU ε cP u bR cR v bfo x : ℝ) :
    ¬ isHurwitzExtDiag3 (conditionalTrustJacobian bU ε cP u bR cR v bfo ![x, 0, 0]) := by
  intro h
  have h0 : conditionalTrustJacobian bU ε cP u bR cR v bfo ![x, 0, 0] 0 0 < 0 := h.2 0
  simp [vec3_two] at h0

private theorem isHurwitzExtDiag3_conditionalTrust_vec_iff
    (bU ε cP u bR cR v bfo x y z : ℝ)
    (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1) (hz : z = 0 ∨ z = 1) :
    isHurwitzExtDiag3 (conditionalTrustJacobian bU ε cP u bR cR v bfo ![x, y, z]) ↔
      bU * (1 - 2 * x) * z * (y + ε * (1 - y)) < 0 ∧
        (1 - 2 * y) * (-cP + u * x * z) < 0 ∧
        (1 - 2 * z) * (-cR + bR * x + (bfo - v) * x * (1 - y)) < 0 := by
  have hdiag : (conditionalTrustJacobian bU ε cP u bR cR v bfo ![x, y, z]).IsDiag :=
    conditionalTrustJacobian_vertex_isDiag bU ε cP u bR cR v bfo ![x, y, z]
      (isVertex_vec3 hx hy hz)
  rw [isHurwitzExtDiag3_iff]
  simp only [hdiag, true_and, conditionalTrustJacobian_zero_zero,
    conditionalTrustJacobian_one_one, conditionalTrustJacobian_two_two,
    vec3_zero, vec3_one, vec3_two]

/-- In the conditional-trust model, the all-cooperative state `(CT, C, C) = (1, 1, 1)` is
Hurwitz-stable if and only if `0 < bU`, `cP < u`, and `cR < bR`. -/
theorem conditionalTrust_allCoop_stable_iff (bU ε cP u bR cR v bfo : ℝ) :
    isHurwitzExtDiag3 (conditionalTrustJacobian bU ε cP u bR cR v bfo ![1, 1, 1]) ↔
      0 < bU ∧ cP < u ∧ cR < bR := by
  rw [isHurwitzExtDiag3_conditionalTrust_vec_iff bU ε cP u bR cR v bfo 1 1 1
    (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)]
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨by linarith, by linarith, by linarith⟩
  · rintro ⟨hbU, hcu, hcb⟩
    exact ⟨by linarith, by linarith, by linarith⟩

/-- In the `ε < 0` high-risk regime of the conditional-trust model (`0 < bU`, `ε < 0`,
`0 < cR`), `(1, 1, 1)` is the unique potentially Hurwitz-stable vertex equilibrium, and
it is stable if and only if `cP < u` and `cR < bR`. -/
theorem conditionalTrust_vertex_stable_neg_eps_iff {bU ε cP u bR cR v bfo : ℝ}
    (hbU : 0 < bU) (hε : ε < 0) (hcR : 0 < cR)
    {p : Fin 3 → ℝ} (hp : ∀ i : Fin 3, p i = 0 ∨ p i = 1) :
    isHurwitzExtDiag3 (conditionalTrustJacobian bU ε cP u bR cR v bfo p) ↔
      p = ![1, 1, 1] ∧ cP < u ∧ cR < bR := by
  rcases hp 2 with h2 | h2
  · constructor
    · intro h
      have h0 : conditionalTrustJacobian bU ε cP u bR cR v bfo p 0 0 < 0 := h.2 0
      simp only [conditionalTrustJacobian_zero_zero, h2] at h0
      linarith
    · rintro ⟨h, _⟩
      exact absurd (h2.symm.trans (congrFun h 2)) (by norm_num)
  · rcases hp 0 with h0 | h0
    · constructor
      · intro h
        rcases hp 1 with h1 | h1
        · have hJ2 : conditionalTrustJacobian bU ε cP u bR cR v bfo p 2 2 < 0 := h.2 2
          simp only [conditionalTrustJacobian_two_two, h0, h1, h2] at hJ2
          linarith
        · have hJ0 : conditionalTrustJacobian bU ε cP u bR cR v bfo p 0 0 < 0 := h.2 0
          simp only [conditionalTrustJacobian_zero_zero, h0, h1, h2] at hJ0
          linarith
      · rintro ⟨h, _⟩
        exact absurd (h0.symm.trans (congrFun h 0)) (by norm_num)
    · rcases hp 1 with h1 | h1
      · constructor
        · intro h
          have hJ0 : conditionalTrustJacobian bU ε cP u bR cR v bfo p 0 0 < 0 := h.2 0
          simp only [conditionalTrustJacobian_zero_zero, h0, h1, h2] at hJ0
          nlinarith [mul_neg_of_pos_of_neg hbU hε]
        · rintro ⟨h, _⟩
          exact absurd (h1.symm.trans (congrFun h 1)) (by norm_num)
      · have hp0 : p = ![1, 1, 1] := by
          rw [eq_vec3_of_isVertex hp, h0, h1, h2]
        subst hp0
        rw [conditionalTrust_allCoop_stable_iff]
        constructor
        · intro h; exact ⟨rfl, h.2.1, h.2.2⟩
        · rintro ⟨_, hcu, hcb⟩; exact ⟨hbU, hcu, hcb⟩

end Papers.arxiv_2403_09510

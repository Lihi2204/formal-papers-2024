module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ling Long, Yifan Yang, "Hodge numbers of
   hypergeometric data", arXiv:2404.02834v1, https://arxiv.org/abs/2404.02834v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Geometry.Convex.Cone.Pointed
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.PiNat
public import TauCeti.Geometry.Convex.Cone.LatticePoints

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Hypergeometric Gamma Vectors, Toric Polyhedra, and Cone Weights

This module formalizes the foundational combinatorial and polyhedral objects from Sections 1, 4,
and 5 of Ling Long and Yifan Yang, *Hodge numbers of hypergeometric data* (arXiv:2404.02834):

- **Hypergeometric gamma vectors**: `GammaVec` packages disjoint positive integer tuples
  `(p_0, ..., p_{r-1})` and `(q_0, ..., q_{s-1})` with `q_{s-1} = 1` and equal sums
  `natLength` (`L(HD)`), ambient dimension `dim = r + s - 1` (proved `≥ 2`), `level` (`M(HD)`),
  and normalizing shift parameter `shiftParam` (`C`). Six canonical instances (`gammaVec3111`,
  `gammaVec442361`, `gammaVec5221`, `gammaVec5261`, `gammaVec6321`, and the Dwork family
  `gammaVecDwork`) instantiate `GammaVec`.
- **Vertex vectors, linear relation, and determinant**: `vertexVec` (with casts `vertexVecQ`,
  `vertexVecR`) defines `e_0, ..., e_n` in `Fin γ.dim → ℤ`, proves the linear relation
  `vertexVec_linear_relation`, the determinant formula `abs_det_vertexSubmatrix`, and linear
  independence of proper subsets (`linearIndependent_vertexVecR_of_ne_univ`).
- **Polyhedron, pointed cone, and subcones**: `deltaVertices`, `deltaPolyhedron` (`Δ(HD)`),
  `deltaPolyhedron_no_interior_lattice_point`, `coneDelta` (`C(Δ)`), `intEmbed`, `conePoints`
  (`G`), `coneFunctional`, `subconeH` (`H`), `mem_subconeH_iff`, `subconeH_eq_latticePoints`,
  and `subconeH_lt_conePoints`.
- **Depth, weight, and Hodge multiplicities**: `depth`, `weight` (proved equal to the
  polyhedral gauge in `isLeast_weight_toNat_mem_smul_deltaPolyhedron`), `coneWeightCount`
  (`w_Δ(k)` with finiteness `finite_conePoints_weight`), and `hodgeMult` (`H_Δ(k)`).

## Main declarations

- `GammaVec`, `GammaVec.natLength`, `GammaVec.dim`, `GammaVec.level`, `GammaVec.shiftParam`
- `gammaVec3111`, `gammaVec442361`, `gammaVec5221`, `gammaVec5261`, `gammaVec6321`,
  `gammaVecDwork`
- `vertexVec`, `vertexVecQ`, `vertexVecR`, `coeffWeight`, `coeffSign`,
  `vertexVec_linear_relation`, `vertexSubmatrix`, `abs_det_vertexSubmatrix`,
  `linearIndependent_vertexVecR_succAbove`, `linearIndependent_vertexVecR_of_ne_univ`
- `deltaVertices`, `deltaPolyhedron`, `deltaPolyhedron_no_interior_lattice_point`, `coneDelta`,
  `intEmbed`, `conePoints`, `coneFunctional`, `coneFunctional_nonneg_of_mem_conePoints`,
  `vertexVec_coord_nonneg_of_mem_conePoints`, `subconeH`, `mem_subconeH_iff`,
  `subconeH_eq_latticePoints`
- `depth`, `weight`, `isLeast_weight_toNat_mem_smul_deltaPolyhedron`, `finite_conePoints_weight`,
  `coneWeightCount`, `hodgeMult`

## Source correspondence

- `Hodge-arxiv.tex`:
  - `\label{eq:L}`: `GammaVec.natLength`, `GammaVec.natLength_eq_sum_q`.
  - `\label{eq:gamma-v}`: `GammaVec`, `GammaVec.dim`, `GammaVec.level`, `GammaVec.shiftParam`.
  - `\label{eq:ei}`: `vertexVec`, `vertexVecQ`, `vertexVecR`, `deltaVertices`, `deltaPolyhedron`.
  - `\label{eg:1}`: `gammaVec3111`, `shiftParam_gammaVec3111`.
  - `\label{eq:m}`: `depth`, `weight`, `coneDelta`, `conePoints`, `subconeH`, `coneWeightCount`,
    `hodgeMult`, `deltaPolyhedron_no_interior_lattice_point`.
  - `\label{lemma: determinant}`: `vertexSubmatrix`, `abs_det_vertexSubmatrix`.
  - Section 5 examples: `gammaVecDwork`, `gammaVec6321`, `gammaVec5261`.

-/

public section

open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_02834

/-! ### 1. Hypergeometric Gamma Vectors -/

/-- A hypergeometric gamma vector `[p_0, ..., p_{r-1}, -q_0, ..., -q_{s-1}]` representing a
hypergeometric datum defined over `ℚ` with `q_{s-1} = 1`, disjoint positive parameters, and
equal parameter sums. -/
@[ext]
structure GammaVec where
  /-- Number of positive parameters `p_i`. -/
  r : ℕ
  /-- Number of negative parameters `q_j`. -/
  s : ℕ
  /-- Positivity of `r`. -/
  hr : 0 < r
  /-- Positivity of `s`. -/
  hs : 0 < s
  /-- Positive numerator-side parameters `p_0, ..., p_{r-1}`. -/
  p : Fin r → ℕ
  /-- Positive denominator-side parameters `q_0, ..., q_{s-1}`. -/
  q : Fin s → ℕ
  /-- Every `p_i` is positive. -/
  hp_pos : ∀ i, 0 < p i
  /-- Every `q_j` is positive. -/
  hq_pos : ∀ j, 0 < q j
  /-- The last parameter `q_{s-1}` equals `1`. -/
  hq_last : q ⟨s - 1, Nat.sub_lt hs Nat.one_pos⟩ = 1
  /-- Disjointness of `{p_i}` and `{q_j}`. -/
  h_disj : ∀ i j, p i ≠ q j
  /-- Equality of the parameter sums `∑ p_i = ∑ q_j`. -/
  h_sum : (∑ i, p i) = (∑ j, q j)

namespace GammaVec

/-- The natural length `L(HD) = ∑ i, p_i`. -/
def natLength (γ : GammaVec) : ℕ := ∑ i, γ.p i
/-- Definitional unfolding of `GammaVec.natLength`. -/
theorem natLength_def (γ : GammaVec) : γ.natLength = ∑ i, γ.p i := by rfl
/-- The natural length also equals `∑ j, q_j`. -/
theorem natLength_eq_sum_q (γ : GammaVec) : γ.natLength = ∑ j, γ.q j := γ.h_sum
/-- The ambient dimension `n = r + s - 1`. -/
@[expose] def dim (γ : GammaVec) : ℕ := γ.r + γ.s - 1
/-- Definitional unfolding of `GammaVec.dim`. -/
theorem dim_def (γ : GammaVec) : γ.dim = γ.r + γ.s - 1 := rfl

/-- No numerator parameter `p_i` equals `1`. -/
theorem p_ne_one (γ : GammaVec) (i : Fin γ.r) : γ.p i ≠ 1 := by
  have h := γ.h_disj i ⟨γ.s - 1, Nat.sub_lt γ.hs Nat.one_pos⟩; rwa [γ.hq_last] at h
/-- Every numerator parameter `p_i` satisfies `2 ≤ p_i`. -/
theorem two_le_p (γ : GammaVec) (i : Fin γ.r) : 2 ≤ γ.p i := by
  have := γ.hp_pos i; have := γ.p_ne_one i; omega
/-- `2 * γ.r ≤ γ.natLength`. -/
theorem two_mul_r_le_natLength (γ : GammaVec) : 2 * γ.r ≤ γ.natLength := by
  rw [natLength_def]
  calc 2 * γ.r = ∑ _i : Fin γ.r, 2 := by simp [mul_comm]
    _ ≤ ∑ i : Fin γ.r, γ.p i := Finset.sum_le_sum fun i _ => γ.two_le_p i
/-- `2 ≤ γ.natLength`. -/
theorem two_le_natLength (γ : GammaVec) : 2 ≤ γ.natLength := by
  have := γ.hr; have := γ.two_mul_r_le_natLength; omega
/-- `1 < γ.natLength`. -/
theorem one_lt_natLength (γ : GammaVec) : 1 < γ.natLength := γ.two_le_natLength
/-- `0 < γ.natLength`. -/
theorem natLength_pos (γ : GammaVec) : 0 < γ.natLength := by
  have := γ.two_le_natLength; omega

/-- There are at least two denominator parameters (`2 ≤ γ.s`). -/
theorem two_le_s (γ : GammaVec) : 2 ≤ γ.s := by
  by_contra hlt
  have hs1 : γ.s = 1 := by have := γ.hs; omega
  have hq : γ.natLength = 1 := by
    rw [natLength_eq_sum_q, Finset.sum_eq_single ⟨γ.s - 1, Nat.sub_lt γ.hs Nat.one_pos⟩]
    · exact γ.hq_last
    · intro j _ hj; exact (hj (Fin.ext (by have := j.isLt; omega))).elim
    · simp
  linarith [γ.two_le_natLength]

/-- `1 < γ.s`. -/
theorem one_lt_s (γ : GammaVec) : 1 < γ.s := γ.two_le_s
/-- `2 ≤ γ.dim`. -/
theorem two_le_dim (γ : GammaVec) : 2 ≤ γ.dim := by
  rw [dim_def]; have := γ.hr; have := γ.two_le_s; omega
/-- `1 < γ.dim`. -/
theorem one_lt_dim (γ : GammaVec) : 1 < γ.dim := γ.two_le_dim
/-- `0 < γ.dim`. -/
theorem dim_pos (γ : GammaVec) : 0 < γ.dim := by have := γ.two_le_dim; omega
/-- `γ.r < γ.dim`. -/
theorem r_lt_dim (γ : GammaVec) : γ.r < γ.dim := by
  rw [dim_def]; have := γ.two_le_s; omega
/-- `γ.r ≤ γ.dim`. -/
theorem r_le_dim (γ : GammaVec) : γ.r ≤ γ.dim := γ.r_lt_dim.le
/-- `γ.s ≤ γ.dim`. -/
theorem s_le_dim (γ : GammaVec) : γ.s ≤ γ.dim := by rw [dim_def]; have := γ.hr; omega
/-- `(γ.s - 1) + γ.r = γ.dim`. -/
theorem s_sub_one_add_r_eq_dim (γ : GammaVec) : γ.s - 1 + γ.r = γ.dim := by
  rw [dim_def]; have := γ.hs; omega
/-- `(γ.r - 1) + (γ.s - 1) = γ.dim - 1`. -/
theorem r_sub_one_add_s_sub_one_eq_dim_sub_one (γ : GammaVec) :
    γ.r - 1 + (γ.s - 1) = γ.dim - 1 := by rw [dim_def]; have := γ.hr; have := γ.hs; omega

/-- The level `M(HD) = lcm ({p_i} ∪ {q_j})`. -/
def level (γ : GammaVec) : ℕ :=
  Nat.lcm ((Finset.univ : Finset (Fin γ.r)).lcm γ.p)
    ((Finset.univ : Finset (Fin γ.s)).lcm γ.q)
/-- Definitional unfolding of `GammaVec.level`. -/
theorem level_def (γ : GammaVec) :
    γ.level = Nat.lcm ((Finset.univ : Finset (Fin γ.r)).lcm γ.p)
      ((Finset.univ : Finset (Fin γ.s)).lcm γ.q) := by rfl
/-- Every `p_i` divides `γ.level`. -/
theorem p_dvd_level (γ : GammaVec) (i : Fin γ.r) : γ.p i ∣ γ.level :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ i)) (Nat.dvd_lcm_left _ _)
/-- Every `q_j` divides `γ.level`. -/
theorem q_dvd_level (γ : GammaVec) (j : Fin γ.s) : γ.q j ∣ γ.level :=
  dvd_trans (Finset.dvd_lcm (Finset.mem_univ j)) (Nat.dvd_lcm_right _ _)
/-- `0 < γ.level`. -/
theorem level_pos (γ : GammaVec) : 0 < γ.level := by
  rw [level_def]
  exact Nat.pos_of_ne_zero (Nat.lcm_ne_zero
    (Finset.lcm_ne_zero_iff.mpr fun i _ => (γ.hp_pos i).ne')
    (Finset.lcm_ne_zero_iff.mpr fun j _ => (γ.hq_pos j).ne'))
/-- Universal divisibility characterization of `γ.level`. -/
theorem level_dvd_iff (γ : GammaVec) (m : ℕ) :
    γ.level ∣ m ↔ (∀ i, γ.p i ∣ m) ∧ (∀ j, γ.q j ∣ m) := by
  rw [level_def, Nat.lcm_dvd_iff, Finset.lcm_dvd_iff, Finset.lcm_dvd_iff]; simp

/-- The normalizing shift constant `C = (∏ p_i^{p_i}) / (∏ q_j^{q_j})` over `ℚ`. -/
def shiftParam (γ : GammaVec) : ℚ :=
  (∏ i, (γ.p i : ℚ) ^ γ.p i) / (∏ j, (γ.q j : ℚ) ^ γ.q j)
/-- Definitional unfolding of `GammaVec.shiftParam`. -/
theorem shiftParam_def (γ : GammaVec) :
    γ.shiftParam = (∏ i, (γ.p i : ℚ) ^ γ.p i) / (∏ j, (γ.q j : ℚ) ^ γ.q j) := by rfl
/-- `0 < γ.shiftParam`. -/
theorem shiftParam_pos (γ : GammaVec) : 0 < γ.shiftParam :=
  div_pos (Finset.prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (γ.hp_pos i)) _)
    (Finset.prod_pos fun j _ => pow_pos (Nat.cast_pos.mpr (γ.hq_pos j)) _)
/-- `γ.shiftParam ≠ 0`. -/
theorem shiftParam_ne_zero (γ : GammaVec) : γ.shiftParam ≠ 0 := γ.shiftParam_pos.ne'

end GammaVec

/-! #### Canonical Examples of `GammaVec` -/

/-- Gamma vector `[3, -1, -1, -1]`. -/
@[expose] def gammaVec3111 : GammaVec :=
  { r := 1, s := 3, hr := by decide, hs := by decide, p := ![3], q := ![1, 1, 1],
    hp_pos := fun i => by fin_cases i; decide, hq_pos := fun j => by fin_cases j <;> decide,
    hq_last := by decide, h_disj := fun i j => by fin_cases i; fin_cases j <;> decide,
    h_sum := by decide }

/-- Dimension of `gammaVec3111` is `3`. -/
@[simp] theorem dim_gammaVec3111 : gammaVec3111.dim = 3 := rfl
/-- Natural length of `gammaVec3111` is `3`. -/
@[simp] theorem natLength_gammaVec3111 : gammaVec3111.natLength = 3 := by
  rw [GammaVec.natLength_def]; decide
/-- Level of `gammaVec3111` is `3`. -/
@[simp] theorem level_gammaVec3111 : gammaVec3111.level = 3 := by
  rw [GammaVec.level_def]; decide
/-- Shift parameter of `gammaVec3111` is `27`. -/
@[simp] theorem shiftParam_gammaVec3111 : gammaVec3111.shiftParam = 27 := by
  rw [GammaVec.shiftParam_def]
  change ((∏ i : Fin 1, (![3] i : ℚ) ^ ![3] i) / (∏ j : Fin 3, (![1, 1, 1] j : ℚ) ^ ![1, 1, 1] j))
    = 27
  rw [Fin.prod_univ_one, Fin.prod_univ_three]; norm_num

/-- Gamma vector `[4, 4, 2, -3, -6, -1]`. -/
@[expose] def gammaVec442361 : GammaVec :=
  { r := 3, s := 3, hr := by decide, hs := by decide, p := ![4, 4, 2], q := ![3, 6, 1],
    hp_pos := fun i => by fin_cases i <;> decide, hq_pos := fun j => by fin_cases j <;> decide,
    hq_last := by decide, h_disj := fun i j => by fin_cases i <;> fin_cases j <;> decide,
    h_sum := by decide }

/-- Dimension of `gammaVec442361` is `5`. -/
@[simp] theorem dim_gammaVec442361 : gammaVec442361.dim = 5 := rfl
/-- Natural length of `gammaVec442361` is `10`. -/
@[simp] theorem natLength_gammaVec442361 : gammaVec442361.natLength = 10 := by
  rw [GammaVec.natLength_def]; decide

/-- Gamma vector `[5, -2, -2, -1]`. -/
@[expose] def gammaVec5221 : GammaVec :=
  { r := 1, s := 3, hr := by decide, hs := by decide, p := ![5], q := ![2, 2, 1],
    hp_pos := fun i => by fin_cases i; decide, hq_pos := fun j => by fin_cases j <;> decide,
    hq_last := by decide, h_disj := fun i j => by fin_cases i; fin_cases j <;> decide,
    h_sum := by decide }

/-- Dimension of `gammaVec5221` is `3`. -/
@[simp] theorem dim_gammaVec5221 : gammaVec5221.dim = 3 := rfl
/-- Natural length of `gammaVec5221` is `5`. -/
@[simp] theorem natLength_gammaVec5221 : gammaVec5221.natLength = 5 := by
  rw [GammaVec.natLength_def]; decide

/-- Gamma vector `[5, 2, -6, -1]`. -/
@[expose] def gammaVec5261 : GammaVec :=
  { r := 2, s := 2, hr := by decide, hs := by decide, p := ![5, 2], q := ![6, 1],
    hp_pos := fun i => by fin_cases i <;> decide, hq_pos := fun j => by fin_cases j <;> decide,
    hq_last := by decide, h_disj := fun i j => by fin_cases i <;> fin_cases j <;> decide,
    h_sum := by decide }

/-- Dimension of `gammaVec5261` is `3`. -/
@[simp] theorem dim_gammaVec5261 : gammaVec5261.dim = 3 := rfl
/-- Natural length of `gammaVec5261` is `7`. -/
@[simp] theorem natLength_gammaVec5261 : gammaVec5261.natLength = 7 := by
  rw [GammaVec.natLength_def]; decide

/-- Gamma vector `[6, -3, -2, -1]`. -/
@[expose] def gammaVec6321 : GammaVec :=
  { r := 1, s := 3, hr := by decide, hs := by decide, p := ![6], q := ![3, 2, 1],
    hp_pos := fun i => by fin_cases i; decide, hq_pos := fun j => by fin_cases j <;> decide,
    hq_last := by decide, h_disj := fun i j => by fin_cases i; fin_cases j <;> decide,
    h_sum := by decide }

/-- Dimension of `gammaVec6321` is `3`. -/
@[simp] theorem dim_gammaVec6321 : gammaVec6321.dim = 3 := rfl
/-- `r` of `gammaVec6321` is `1`. -/
@[simp] theorem r_gammaVec6321 : gammaVec6321.r = 1 := rfl
/-- `s` of `gammaVec6321` is `3`. -/
@[simp] theorem s_gammaVec6321 : gammaVec6321.s = 3 := rfl
/-- `p` of `gammaVec6321` is `![6]`. -/
@[simp] theorem p_gammaVec6321 : gammaVec6321.p = ![6] := rfl
/-- `q` of `gammaVec6321` is `![3, 2, 1]`. -/
@[simp] theorem q_gammaVec6321 : gammaVec6321.q = ![3, 2, 1] := rfl
/-- Natural length of `gammaVec6321` is `6`. -/
@[simp] theorem natLength_gammaVec6321 : gammaVec6321.natLength = 6 := by
  rw [GammaVec.natLength_def]; decide
/-- Level of `gammaVec6321` is `6`. -/
@[simp] theorem level_gammaVec6321 : gammaVec6321.level = 6 := by
  rw [GammaVec.level_def]; decide

/-- Dwork family gamma vector `[s, -1, ..., -1]` (`r = 1`, `s ≥ 2`, `p 0 = s`, `q _ = 1`). -/
@[expose] def gammaVecDwork (s : ℕ) (hs : 2 ≤ s) : GammaVec :=
  { r := 1, s := s, hr := Nat.one_pos, hs := by omega, p := fun _ => s, q := fun _ => 1,
    hp_pos := fun _ => by omega, hq_pos := fun _ => Nat.one_pos,
    hq_last := rfl, h_disj := fun _ _ => by omega, h_sum := by simp }

/-- `r` of `gammaVecDwork s hs` is `1`. -/
@[simp] theorem r_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) : (gammaVecDwork s hs).r = 1 := rfl
/-- `s` of `gammaVecDwork s hs` is `s`. -/
@[simp] theorem s_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) : (gammaVecDwork s hs).s = s := rfl
/-- `p` of `gammaVecDwork s hs` is `fun _ => s`. -/
@[simp] theorem p_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) :
    (gammaVecDwork s hs).p = fun _ => s := rfl
/-- `q` of `gammaVecDwork s hs` is `fun _ => 1`. -/
@[simp] theorem q_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) :
    (gammaVecDwork s hs).q = fun _ => 1 := rfl
/-- Dimension of `gammaVecDwork s hs` is `s`. -/
@[simp] theorem dim_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) : (gammaVecDwork s hs).dim = s := by
  simp [GammaVec.dim_def, gammaVecDwork]
/-- Natural length of `gammaVecDwork s hs` is `s`. -/
@[simp] theorem natLength_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) :
    (gammaVecDwork s hs).natLength = s := by
  rw [GammaVec.natLength_def]; change (∑ _ : Fin 1, s) = s; simp
/-- Level of `gammaVecDwork s hs` is `s`. -/
@[simp] theorem level_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) : (gammaVecDwork s hs).level = s := by
  refine Nat.dvd_antisymm ?_ ((gammaVecDwork s hs).p_dvd_level ⟨0, Nat.one_pos⟩)
  exact ((gammaVecDwork s hs).level_dvd_iff s).mpr ⟨fun _ => dvd_rfl, fun _ => one_dvd s⟩
/-- Shift parameter of `gammaVecDwork s hs` is `s^s`. -/
@[simp] theorem shiftParam_gammaVecDwork (s : ℕ) (hs : 2 ≤ s) :
    (gammaVecDwork s hs).shiftParam = (s : ℚ) ^ s := by
  rw [GammaVec.shiftParam_def]
  change (∏ _ : Fin 1, (s : ℚ) ^ s) / (∏ _ : Fin s, (1 : ℚ) ^ 1) = (s : ℚ) ^ s; simp

/-! ### 2. Vertex Vectors, Linear Relation, and Determinant -/

/-- The vertex vectors `e_0, ..., e_n ∈ Fin γ.dim → ℤ` of `Δ(HD)`. -/
def vertexVec (γ : GammaVec) (i : Fin (γ.dim + 1)) : Fin γ.dim → ℤ := fun k =>
  if i.1 = 0 then if k.1 = 0 then 1 else 0
  else if i.1 < γ.dim then if k.1 = 0 ∨ k.1 = i.1 then 1 else 0
  else
    if hk0 : k.1 = 0 then 1
    else if hkr : k.1 < γ.r then (γ.p ⟨k.1 - 1, by omega⟩ : ℤ)
    else -(γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℤ)
/-- Definitional unfolding of `vertexVec`. -/
theorem vertexVec_def (γ : GammaVec) (i : Fin (γ.dim + 1)) (k : Fin γ.dim) :
    vertexVec γ i k =
      if i.1 = 0 then if k.1 = 0 then 1 else 0
      else if i.1 < γ.dim then if k.1 = 0 ∨ k.1 = i.1 then 1 else 0
      else
        if hk0 : k.1 = 0 then 1
        else if hkr : k.1 < γ.r then (γ.p ⟨k.1 - 1, by omega⟩ : ℤ)
        else -(γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℤ) := by rfl

/-- Rational cast of `vertexVec γ i`. -/
def vertexVecQ (γ : GammaVec) (i : Fin (γ.dim + 1)) : Fin γ.dim → ℚ :=
  fun k => (vertexVec γ i k : ℚ)
/-- Definitional unfolding of `vertexVecQ`. -/
theorem vertexVecQ_def (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    vertexVecQ γ i = fun k => (vertexVec γ i k : ℚ) := by rfl
/-- Coordinate evaluation of `vertexVecQ`. -/
@[simp] theorem vertexVecQ_apply (γ : GammaVec) (i : Fin (γ.dim + 1)) (k : Fin γ.dim) :
    vertexVecQ γ i k = (vertexVec γ i k : ℚ) := by rfl

/-- Real cast of `vertexVec γ i`. -/
noncomputable def vertexVecR (γ : GammaVec) (i : Fin (γ.dim + 1)) : Fin γ.dim → ℝ :=
  fun k => (vertexVec γ i k : ℝ)
/-- Definitional unfolding of `vertexVecR`. -/
theorem vertexVecR_def (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    vertexVecR γ i = fun k => (vertexVec γ i k : ℝ) := by rfl
/-- Coordinate evaluation of `vertexVecR`. -/
@[simp] theorem vertexVecR_apply (γ : GammaVec) (i : Fin (γ.dim + 1)) (k : Fin γ.dim) :
    vertexVecR γ i k = (vertexVec γ i k : ℝ) := by rfl
/-- Coordinate formula for `vertexVec γ 0`. -/
@[simp] theorem vertexVec_zero_apply (γ : GammaVec) (k : Fin γ.dim) :
    vertexVec γ 0 k = if k.1 = 0 then 1 else 0 := by simp [vertexVec_def]
/-- Coordinate formula for `vertexVec γ i` when `1 ≤ i.1 < γ.dim`. -/
theorem vertexVec_mid_apply (γ : GammaVec) {i : Fin (γ.dim + 1)} (hi0 : 1 ≤ i.1)
    (hi : i.1 < γ.dim) (k : Fin γ.dim) :
    vertexVec γ i k = if k.1 = 0 ∨ k.1 = i.1 then 1 else 0 := by
  rw [vertexVec_def]; simp [show i.1 ≠ 0 by omega, hi]
/-- Coordinate formula for `vertexVec γ (Fin.last γ.dim)`. -/
theorem vertexVec_last_apply (γ : GammaVec) (k : Fin γ.dim) :
    vertexVec γ (Fin.last γ.dim) k =
      if hk0 : k.1 = 0 then 1
      else if hkr : k.1 < γ.r then (γ.p ⟨k.1 - 1, by omega⟩ : ℤ)
      else -(γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ : ℤ) := by
  rw [vertexVec_def]; simp [γ.dim_pos.ne']
/-- Every vertex vector `vertexVec γ i` has `0`-th coordinate equal to `1`. -/
@[simp] theorem vertexVec_coord_zero (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    vertexVec γ i ⟨0, γ.dim_pos⟩ = 1 := by simp [vertexVec_def]

/-- All `γ.dim + 1` vertex vectors `vertexVec γ i` are pairwise distinct. -/
theorem vertexVec_injective (γ : GammaVec) : Function.Injective (vertexVec γ) := by
  intro i j hij; by_contra hne
  have hlt_last : ∀ {a : Fin (γ.dim + 1)}, a.1 < γ.dim →
      vertexVec γ a ≠ vertexVec γ (Fin.last γ.dim) := fun {a} ha hab => by
    have hv := congrArg (fun f => f ⟨γ.r, γ.r_lt_dim⟩) hab
    have hq0 : (0 : ℤ) < γ.q ⟨0, γ.hs⟩ := Int.natCast_pos.mpr (γ.hq_pos ⟨0, γ.hs⟩)
    simp only [vertexVec_def, Fin.val_last, lt_self_iff_false, γ.dim_pos.ne', ↓reduceIte,
      γ.hr.ne', ↓reduceDIte, tsub_self] at hv
    split_ifs at hv <;> omega
  rcases Nat.lt_trichotomy i.1 γ.dim with hi | hi | hi <;>
    rcases Nat.lt_trichotomy j.1 γ.dim with hj | hj | hj
  · by_cases hi0 : i.1 = 0
    · have hj0 : j.1 ≠ 0 := fun h => hne (Fin.ext (hi0.trans h.symm))
      have hv := congrArg (fun f => f ⟨j.1, hj⟩) hij
      simp [vertexVec_def, hi0, hj0, hj] at hv
    · have hv := congrArg (fun f => f ⟨i.1, hi⟩) hij
      have hij' : i.1 ≠ j.1 := fun h => hne (Fin.ext h)
      by_cases hj0 : j.1 = 0 <;> simp [vertexVec_def, hi0, hi, hj0, hj, hij'] at hv
  · exact hlt_last hi ((Fin.ext hj : j = Fin.last γ.dim) ▸ hij)
  · omega
  · exact hlt_last hj ((Fin.ext hi : i = Fin.last γ.dim) ▸ hij.symm)
  · exact hne (Fin.ext (hi.trans hj.symm))
  all_goals omega

/-- Real vertex vectors `vertexVecR γ i` are pairwise distinct. -/
theorem vertexVecR_injective (γ : GammaVec) : Function.Injective (vertexVecR γ) := fun _ _ hij =>
  vertexVec_injective γ (funext fun k =>
    Int.cast_injective (congrArg (fun f : Fin γ.dim → ℝ => f k) hij))

/-- Positive integer weight of the `i`-th vertex in the linear relation. -/
def coeffWeight (γ : GammaVec) (i : Fin (γ.dim + 1)) : ℕ :=
  if hi0 : i.1 = 0 then γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩
  else if hir : i.1 < γ.r then γ.p ⟨i.1 - 1, by omega⟩
  else γ.q ⟨i.1 - γ.r, by have := i.isLt; have := γ.dim_def; omega⟩
/-- Definitional unfolding of `coeffWeight`. -/
theorem coeffWeight_def (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    coeffWeight γ i =
      if hi0 : i.1 = 0 then γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩
      else if hir : i.1 < γ.r then γ.p ⟨i.1 - 1, by omega⟩
      else γ.q ⟨i.1 - γ.r, by have := i.isLt; have := γ.dim_def; omega⟩ := by rfl
/-- Every `coeffWeight γ i` is positive. -/
theorem coeffWeight_pos (γ : GammaVec) (i : Fin (γ.dim + 1)) : 0 < coeffWeight γ i := by
  rw [coeffWeight_def]; split_ifs <;> first | exact γ.hp_pos _ | exact γ.hq_pos _
/-- `coeffWeight γ (Fin.last γ.dim) = 1`. -/
@[simp] theorem coeffWeight_last (γ : GammaVec) : coeffWeight γ (Fin.last γ.dim) = 1 := by
  rw [coeffWeight_def]
  split_ifs with h0 hr
  · exact absurd h0 (by simpa using γ.dim_pos.ne')
  · exact absurd hr (by simpa using γ.r_le_dim)
  · convert γ.hq_last using 2; ext; simp [γ.dim_def]; have := γ.hs; omega

/-- Signed relation coefficient: `+coeffWeight` for `i < γ.r` and `-coeffWeight` for `γ.r ≤ i`. -/
def coeffSign (γ : GammaVec) (i : Fin (γ.dim + 1)) : ℤ :=
  if i.1 < γ.r then (coeffWeight γ i : ℤ) else -(coeffWeight γ i : ℤ)
/-- Definitional unfolding of `coeffSign`. -/
theorem coeffSign_def (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    coeffSign γ i =
      if i.1 < γ.r then (coeffWeight γ i : ℤ) else -(coeffWeight γ i : ℤ) := by rfl
/-- `coeffSign γ (Fin.last γ.dim) = -1`. -/
@[simp] theorem coeffSign_last (γ : GammaVec) : coeffSign γ (Fin.last γ.dim) = -1 := by
  rw [coeffSign_def]; split_ifs with hr
  · exact absurd hr (by simpa using γ.r_le_dim)
  · simp

private theorem sum_filter_lt_r {M : Type*} [AddCommMonoid M] (γ : GammaVec)
    (g : Fin (γ.dim + 1) → M) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (γ.dim + 1) => i.1 < γ.r), g i) =
      g 0 + ∑ i : Fin (γ.r - 1), g ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ := by
  let S := Finset.univ.filter (fun i : Fin (γ.dim + 1) => i.1 < γ.r)
  have h0S : (0 : Fin (γ.dim + 1)) ∈ S := by simp [S, γ.hr]
  rw [← Finset.add_sum_erase S g h0S]; congr 1; symm
  exact Finset.sum_bij (fun i _ => ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩)
    (fun i _ => by simp [S, Fin.ext_iff]; omega)
    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun i hi => by
      simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, S] at hi
      have hi0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
      have hir : i.1 < γ.r := hi.2
      exact ⟨⟨i.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
    (fun _ _ => rfl)

private theorem sum_filter_ge_r {M : Type*} [AddCommMonoid M] (γ : GammaVec)
    (g : Fin (γ.dim + 1) → M) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (γ.dim + 1) => γ.r ≤ i.1), g i) =
      ∑ j : Fin γ.s,
        g ⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩ := by
  symm
  exact Finset.sum_bij
    (fun j _ => ⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩)
    (fun _ _ => by simp)
    (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; simp at this; omega))
    (fun i hi => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      exact ⟨⟨i.1 - γ.r, by have := i.isLt; have := γ.dim_def; have := γ.hs; omega⟩,
        Finset.mem_univ _, Fin.ext (by simp; omega)⟩)
    (fun _ _ => rfl)

/-- Sum of `coeffWeight` over `{i | i < γ.r}` equals `γ.natLength`. -/
theorem sum_coeffWeight_lt_r (γ : GammaVec) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (γ.dim + 1) => i.1 < γ.r),
      coeffWeight γ i) = γ.natLength := by
  rw [sum_filter_lt_r, show coeffWeight γ 0 = γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ by
    simp [coeffWeight_def]]
  have hrest : ∑ i : Fin (γ.r - 1), coeffWeight γ ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ =
      ∑ i : Fin (γ.r - 1), γ.p ⟨i.1, by omega⟩ :=
    Finset.sum_congr rfl fun i _ => by
      have hi := i.isLt; rw [coeffWeight_def]; simp [show i.1 + 1 < γ.r by omega]
  rw [hrest, γ.natLength_def]
  have hsplit := Fintype.sum_equiv (finCongr (Nat.sub_add_cancel γ.hr).symm) γ.p
    (fun i : Fin (γ.r - 1 + 1) => γ.p ⟨i.1, by have := i.isLt; have := γ.hr; omega⟩)
    (fun _ => rfl)
  rw [hsplit, Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; ring

/-- Sum of `coeffWeight` over `{i | γ.r ≤ i}` equals `γ.natLength`. -/
theorem sum_coeffWeight_ge_r (γ : GammaVec) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin (γ.dim + 1) => γ.r ≤ i.1),
      coeffWeight γ i) = γ.natLength := by
  rw [sum_filter_ge_r, γ.natLength_eq_sum_q]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeffWeight_def]; simp [γ.hr.ne', show ¬ (γ.r + j.1 < γ.r) by omega]

/-- The canonical homogeneous linear relation `∑ i, coeffSign γ i • vertexVec γ i = 0`. -/
theorem sum_coeffSign_smul_vertexVec (γ : GammaVec) :
    (∑ i : Fin (γ.dim + 1), coeffSign γ i • vertexVec γ i) = 0 := by
  ext k; rw [Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  by_cases hk0 : k.1 = 0
  · have hve : ∀ i, vertexVec γ i k = 1 := fun i =>
      (Fin.ext hk0 : k = ⟨0, γ.dim_pos⟩) ▸ vertexVec_coord_zero γ i
    simp_rw [hve, mul_one, coeffSign_def, Finset.sum_ite, Finset.sum_neg_distrib]
    have hnot : Finset.univ.filter (fun i : Fin (γ.dim + 1) => ¬ i.1 < γ.r) =
        Finset.univ.filter (fun i : Fin (γ.dim + 1) => γ.r ≤ i.1) := by ext i; simp [not_lt]
    have h1 := congrArg (Nat.cast (R := ℤ)) (sum_coeffWeight_lt_r γ)
    have h2 := congrArg (Nat.cast (R := ℤ)) (sum_coeffWeight_ge_r γ)
    push_cast at h1 h2; rw [hnot, h1, h2, add_neg_cancel]
  · rw [Fin.sum_univ_castSucc, coeffSign_last, neg_one_mul]
    have hrest : (∑ i : Fin γ.dim, coeffSign γ i.castSucc * vertexVec γ i.castSucc k) =
        coeffSign γ k.castSucc * vertexVec γ k.castSucc k := by
      refine Finset.sum_eq_single k (fun i _ hik => ?_) (by simp)
      rw [vertexVec_def]
      by_cases hiz : i.1 = 0
      · simp [hiz, hk0]
      · simp [hiz, i.isLt, hk0, show k.1 ≠ i.1 from fun h => hik (Fin.ext h.symm)]
    rw [hrest, vertexVec_mid_apply γ (Nat.pos_of_ne_zero hk0) k.isLt]
    simp only [Fin.val_castSucc, or_true, ↓reduceIte, mul_one, vertexVec_last_apply]
    by_cases hkr : k.1 < γ.r <;> simp [coeffSign_def, coeffWeight_def, hk0, hkr]

/-- Explicit linear relation among `e_0, ..., e_n`:
`p_{r-1} • e_0 + ∑_{i=1}^{r-1} p_{i-1} • e_i = ∑_{j=0}^{s-1} q_j • e_{r+j}`. -/
theorem vertexVec_linear_relation (γ : GammaVec) :
    (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℤ) • vertexVec γ 0 +
      ∑ i : Fin (γ.r - 1), (γ.p ⟨i.1, by omega⟩ : ℤ) •
        vertexVec γ ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ =
      ∑ j : Fin γ.s, (γ.q j : ℤ) •
        vertexVec γ ⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩ := by
  have hzero := sum_coeffSign_smul_vertexVec γ
  have h1 : ∀ i, coeffSign γ i • vertexVec γ i =
      if i.1 < γ.r then (coeffWeight γ i : ℤ) • vertexVec γ i
      else -((coeffWeight γ i : ℤ) • vertexVec γ i) := fun i => by
    rw [coeffSign_def]; split_ifs <;> simp [neg_smul]
  simp_rw [h1, Finset.sum_ite, Finset.sum_neg_distrib] at hzero
  have hnot : Finset.univ.filter (fun i : Fin (γ.dim + 1) => ¬ i.1 < γ.r) =
      Finset.univ.filter (fun i : Fin (γ.dim + 1) => γ.r ≤ i.1) := by ext i; simp [not_lt]
  rw [hnot, ← sub_eq_add_neg, sub_eq_zero, sum_filter_lt_r, sum_filter_ge_r] at hzero
  rw [show coeffWeight γ 0 = γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ by
    simp [coeffWeight_def]] at hzero
  have hl : ∑ i : Fin (γ.r - 1), (coeffWeight γ ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ : ℤ) •
      vertexVec γ ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ =
      ∑ i : Fin (γ.r - 1), (γ.p ⟨i.1, by omega⟩ : ℤ) •
        vertexVec γ ⟨i.1 + 1, by have := γ.r_le_dim; omega⟩ :=
    Finset.sum_congr rfl fun i _ => by
      have hi := i.isLt; rw [coeffWeight_def]; simp [show i.1 + 1 < γ.r by omega]
  have hr : ∑ j : Fin γ.s, (coeffWeight γ ⟨γ.r + j.1,
      by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩ : ℤ) •
      vertexVec γ ⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩ =
      ∑ j : Fin γ.s, (γ.q j : ℤ) •
        vertexVec γ ⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩ :=
    Finset.sum_congr rfl fun j _ => by
      rw [coeffWeight_def]; simp [γ.hr.ne', show ¬ (γ.r + j.1 < γ.r) by omega]
  rw [hl, hr] at hzero; exact hzero

/-- Real homogeneous linear relation among `vertexVecR γ i`. -/
theorem sum_coeffSign_smul_vertexVecR (γ : GammaVec) :
    (∑ i : Fin (γ.dim + 1), (coeffSign γ i : ℝ) • vertexVecR γ i) = 0 := by
  ext k
  simpa [Finset.sum_apply] using
    congrArg (fun v : Fin γ.dim → ℤ => (v k : ℝ)) (sum_coeffSign_smul_vertexVec γ)

/-- `vertexVecR γ (Fin.last γ.dim)` as a linear combination of `e_0, ..., e_{n-1}`. -/
theorem vertexVecR_last_eq_sum (γ : GammaVec) :
    vertexVecR γ (Fin.last γ.dim) =
      ∑ j : Fin γ.dim, (coeffSign γ j.castSucc : ℝ) • vertexVecR γ j.castSucc := by
  have h := sum_coeffSign_smul_vertexVecR γ
  rw [Fin.sum_univ_castSucc, coeffSign_last] at h
  have hneg : ((-1 : ℤ) : ℝ) • vertexVecR γ (Fin.last γ.dim) =
      -vertexVecR γ (Fin.last γ.dim) := by simp
  rw [hneg, add_eq_zero_iff_eq_neg, neg_neg] at h; exact h.symm

/-- The `γ.dim × γ.dim` matrix whose rows are `{e_j | j ≠ i}`. -/
noncomputable def vertexSubmatrix (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    Matrix (Fin γ.dim) (Fin γ.dim) ℝ := fun a b => vertexVecR γ (i.succAbove a) b
/-- Definitional unfolding of `vertexSubmatrix`. -/
theorem vertexSubmatrix_def (γ : GammaVec) (i : Fin (γ.dim + 1)) (a b : Fin γ.dim) :
    vertexSubmatrix γ i a b = vertexVecR γ (i.succAbove a) b := by rfl

/-- The matrix omitting `e_n` is lower triangular with `1`s on the diagonal, hence `det = 1`. -/
@[simp] theorem det_vertexSubmatrix_last (γ : GammaVec) :
    (vertexSubmatrix γ (Fin.last γ.dim)).det = 1 := by
  have htri : (vertexSubmatrix γ (Fin.last γ.dim)).IsLowerTriangular := fun a b hab => by
    have hab' : a.1 < b.1 := hab
    rw [vertexSubmatrix_def, Fin.succAbove_last, vertexVecR_apply, vertexVec_def]
    by_cases ha0 : a.1 = 0 <;>
      simp [ha0, a.isLt, show b.1 ≠ 0 by omega, show b.1 ≠ a.1 by omega]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun a _ => ?_
  rw [vertexSubmatrix_def, Fin.succAbove_last, vertexVecR_apply, vertexVec_def]
  by_cases ha0 : a.1 = 0 <;> simp [ha0, a.isLt]

/-- Determinant formula `|det (vertexSubmatrix γ i)| = coeffWeight γ i`. -/
theorem abs_det_vertexSubmatrix (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    |(vertexSubmatrix γ i).det| = (coeffWeight γ i : ℝ) := by
  by_cases hilast : i = Fin.last γ.dim
  · subst hilast; simp [det_vertexSubmatrix_last, coeffWeight_last]
  · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hilast
    let lastIdx : Fin γ.dim := ⟨γ.dim - 1, Nat.sub_lt γ.dim_pos Nat.one_pos⟩
    have hsucc_last : k.castSucc.succAbove lastIdx = Fin.last γ.dim := by
      rw [Fin.succAbove_of_le_castSucc]
      · ext; simp [lastIdx]; have := γ.dim_pos; omega
      · simp only [Fin.le_def, Fin.val_castSucc, lastIdx]; have := k.isLt; omega
    let rows : Fin γ.dim → (Fin γ.dim → ℝ) := fun a => vertexVecR γ (k.castSucc.succAbove a)
    have hrows_upd : rows = Function.update rows lastIdx (vertexVecR γ (Fin.last γ.dim)) := by
      ext a b; by_cases ha : a = lastIdx
      · subst ha; simp [rows, hsucc_last]
      · simp [Function.update_of_ne ha]
    change |Matrix.detRowAlternating rows| = _
    conv_lhs => arg 1; rw [hrows_upd, vertexVecR_last_eq_sum γ, AlternatingMap.map_update_sum]
    have hterm : ∀ j : Fin γ.dim, j ≠ k →
        Matrix.detRowAlternating (Function.update rows lastIdx
          ((coeffSign γ j.castSucc : ℝ) • vertexVecR γ j.castSucc)) = 0 := fun j hjk => by
      obtain ⟨a, ha⟩ := (Fin.range_succAbove k.castSucc).ge
        (show j.castSucc ∈ ({k.castSucc} : Set _)ᶜ from fun h =>
          hjk (Fin.castSucc_injective _ h))
      have hal : a ≠ lastIdx := fun h => by
        subst h; rw [hsucc_last] at ha; exact (Fin.castSucc_lt_last j).ne ha.symm
      rw [AlternatingMap.map_update_smul, smul_eq_mul,
        AlternatingMap.map_eq_zero_of_eq _ _ (by simp [rows, ha, hal]) hal, mul_zero]
    rw [Finset.sum_eq_single k (fun j _ hj => hterm j hj) (by simp),
      AlternatingMap.map_update_smul, smul_eq_mul]
    let f : Fin γ.dim → Fin γ.dim := fun a =>
      if h : a = lastIdx then k
      else ⟨(k.castSucc.succAbove a).1, by
        have hne : k.castSucc.succAbove a ≠ Fin.last γ.dim := by
          rw [← hsucc_last]; exact k.castSucc.succAbove_right_injective.ne h
        have hne_val : (k.castSucc.succAbove a).1 ≠ γ.dim := fun hv => hne (Fin.ext hv)
        have hlt := (k.castSucc.succAbove a).isLt; omega⟩
    have hf_cast : ∀ a, (f a).castSucc =
        if a = lastIdx then k.castSucc else k.castSucc.succAbove a := fun a => by
      by_cases ha : a = lastIdx
      · simp [f, ha]
      · ext; simp [f, ha]
    have hf_inj : Function.Injective f := fun a b hab => by
      have hcab := congrArg Fin.castSucc hab; rw [hf_cast a, hf_cast b] at hcab
      by_cases ha : a = lastIdx <;> by_cases hb : b = lastIdx
      · exact ha.trans hb.symm
      · simp only [ha, ↓reduceIte, hb] at hcab; exact absurd hcab.symm (Fin.succAbove_ne _ b)
      · simp only [ha, ↓reduceIte, hb] at hcab; exact absurd hcab (Fin.succAbove_ne _ a)
      · simp only [ha, ↓reduceIte, hb] at hcab; exact k.castSucc.succAbove_right_injective hcab
    let σ : Equiv.Perm (Fin γ.dim) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hupd_perm : Function.update rows lastIdx (vertexVecR γ k.castSucc) =
        (fun a => vertexVecR γ a.castSucc) ∘ σ := by
      ext a b; by_cases ha : a = lastIdx
      · subst ha; simp [σ, hf_cast]
      · simp [rows, σ, hf_cast, ha]
    rw [hupd_perm]
    have hperm :=
      Matrix.detRowAlternating.map_perm (fun a : Fin γ.dim => vertexVecR γ a.castSucc) σ
    change Matrix.detRowAlternating
      ((fun a : Fin γ.dim => vertexVecR γ a.castSucc) ∘ σ) = _ at hperm
    rw [hperm, Units.smul_def, zsmul_eq_mul]
    have hdet1 : Matrix.detRowAlternating (fun a : Fin γ.dim => vertexVecR γ a.castSucc) = 1 := by
      have hsub : (fun a : Fin γ.dim => vertexVecR γ a.castSucc) =
          vertexSubmatrix γ (Fin.last γ.dim) := by ext a b; simp [vertexSubmatrix_def]
      rw [hsub]; exact det_vertexSubmatrix_last γ
    rw [hdet1, mul_one, abs_mul]
    have hsign : |((Equiv.Perm.sign σ : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, mul_one, coeffSign_def]; split_ifs <;> simp

/-- Every `γ.dim`-element subset `{e_j | j ≠ i}` is `ℝ`-linearly independent. -/
theorem linearIndependent_vertexVecR_succAbove (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    LinearIndependent ℝ (fun a : Fin γ.dim => vertexVecR γ (i.succAbove a)) := by
  change LinearIndependent ℝ (vertexSubmatrix γ i)
  refine Matrix.linearIndependent_rows_of_det_ne_zero fun h0 => ?_
  have h := abs_det_vertexSubmatrix γ i
  change (vertexSubmatrix γ i).det = 0 at h0
  rw [h0, abs_zero] at h
  linarith [Nat.cast_pos (α := ℝ).mpr (coeffWeight_pos γ i)]

/-- Every proper subset `T` of `Fin (γ.dim + 1)` has `ℝ`-linearly independent vertex vectors. -/
theorem linearIndependent_vertexVecR_of_ne_univ (γ : GammaVec)
    {T : Finset (Fin (γ.dim + 1))} (hT : T ≠ Finset.univ) :
    LinearIndependent ℝ (fun a : T => vertexVecR γ a.1) := by
  obtain ⟨i, hi⟩ : ∃ i : Fin (γ.dim + 1), i ∉ T := by
    by_contra! h; exact hT (Finset.eq_univ_iff_forall.mpr h)
  let g : T → Fin γ.dim := fun a =>
    Classical.choose ((Fin.range_succAbove i).ge (show a.1 ∈ ({i} : Set _)ᶜ from fun h =>
      hi (h ▸ a.2)))
  have hg : ∀ a : T, i.succAbove (g a) = a.1 := fun a =>
    Classical.choose_spec ((Fin.range_succAbove i).ge (show a.1 ∈ ({i} : Set _)ᶜ from fun h =>
      hi (h ▸ a.2)))
  rw [show (fun a : T => vertexVecR γ a.1) =
    (fun k : Fin γ.dim => vertexVecR γ (i.succAbove k)) ∘ g from
      funext fun a => by simp [hg a]]
  exact (linearIndependent_vertexVecR_succAbove γ i).comp g fun a b hab =>
    Subtype.ext (by rw [← hg a, ← hg b, hab])

/-! ### 3. Polyhedron `Δ(HD)`, Cone `C(Δ)`, Cone Functional, and Subcones `G` and `H` -/

/-- The vertex set `{0, e_0, ..., e_n}` of `Δ(HD)` in `Fin γ.dim → ℝ`. -/
noncomputable def deltaVertices (γ : GammaVec) : Set (Fin γ.dim → ℝ) :=
  insert 0 (Set.range (vertexVecR γ))
/-- Definitional unfolding of `deltaVertices`. -/
theorem deltaVertices_def (γ : GammaVec) :
    deltaVertices γ = insert 0 (Set.range (vertexVecR γ)) := by rfl
/-- The toric polyhedron `Δ(HD) = conv({0, e_0, ..., e_n})`. -/
noncomputable def deltaPolyhedron (γ : GammaVec) : Set (Fin γ.dim → ℝ) :=
  convexHull ℝ (deltaVertices γ)
/-- Definitional unfolding of `deltaPolyhedron`. -/
theorem deltaPolyhedron_def (γ : GammaVec) :
    deltaPolyhedron γ = convexHull ℝ (deltaVertices γ) := by rfl
/-- The origin belongs to `deltaPolyhedron γ`. -/
theorem zero_mem_deltaPolyhedron (γ : GammaVec) : (0 : Fin γ.dim → ℝ) ∈ deltaPolyhedron γ :=
  subset_convexHull ℝ (deltaVertices γ) (Set.mem_insert 0 _)
/-- Each vertex `vertexVecR γ i` belongs to `deltaPolyhedron γ`. -/
theorem vertexVecR_mem_deltaPolyhedron (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    vertexVecR γ i ∈ deltaPolyhedron γ :=
  subset_convexHull ℝ (deltaVertices γ) (Set.mem_insert_of_mem _ (Set.mem_range_self i))

/-- Characterization of `deltaPolyhedron γ` as nonnegative combinations with sum at most `1`. -/
theorem mem_deltaPolyhedron_iff (γ : GammaVec) (x : Fin γ.dim → ℝ) :
    x ∈ deltaPolyhedron γ ↔
      ∃ c : Fin (γ.dim + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ 1 ∧
        (∑ i, c i • vertexVecR γ i) = x := by
  let K : Set (Fin γ.dim → ℝ) :=
    { y | ∃ c : Fin (γ.dim + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i) ≤ 1 ∧
        (∑ i, c i • vertexVecR γ i) = y }
  constructor
  · intro hx; change x ∈ K; refine convexHull_min ?_ ?_ hx
    · rintro y (rfl | ⟨i, rfl⟩)
      · exact ⟨0, fun _ => le_rfl, by simp, by simp⟩
      · exact ⟨Pi.single i 1, fun j => by by_cases h : j = i <;> simp [h], by simp, by simp⟩
    · rintro _ ⟨c₁, hc₁0, hc₁1, rfl⟩ _ ⟨c₂, hc₂0, hc₂1, rfl⟩ a b ha hb hab
      refine ⟨fun i => a * c₁ i + b * c₂ i,
        fun i => add_nonneg (mul_nonneg ha (hc₁0 i)) (mul_nonneg hb (hc₂0 i)), ?_, ?_⟩
      · calc ∑ i, (a * c₁ i + b * c₂ i)
            = a * ∑ i, c₁ i + b * ∑ i, c₂ i := by
                simp only [Finset.sum_add_distrib, Finset.mul_sum]
          _ ≤ a * 1 + b * 1 := by gcongr
          _ = 1 := by linarith
      · simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
  · rintro ⟨c, hc0, hc1, rfl⟩
    let v : Option (Fin (γ.dim + 1)) → (Fin γ.dim → ℝ) := Option.elim' 0 (vertexVecR γ)
    let w : Option (Fin (γ.dim + 1)) → ℝ := Option.elim' (1 - ∑ i, c i) c
    have hw0 : ∀ o ∈ Finset.univ, 0 ≤ w o := by
      rintro (_ | i) _
      · exact sub_nonneg.mpr hc1
      · exact hc0 i
    have hw1 : ∑ o : Option (Fin (γ.dim + 1)), w o = 1 := by rw [Fintype.sum_option]; simp [w]
    have haff : Finset.univ.affineCombination ℝ v w = ∑ i, c i • vertexVecR γ i := by
      rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1, Fintype.sum_option]; simp [v, w]
    have hmem := affineCombination_mem_convexHull hw0 hw1 (v := v)
    rw [haff] at hmem; refine convexHull_mono ?_ hmem
    rintro _ ⟨_ | i, rfl⟩
    · exact Set.mem_insert 0 _
    · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)

/-- The pointed cone `C(Δ)` spanned by `{e_0, ..., e_n}`. -/
noncomputable def coneDelta (γ : GammaVec) : PointedCone ℝ (Fin γ.dim → ℝ) :=
  PointedCone.hull ℝ (Set.range (vertexVecR γ))
/-- Definitional unfolding of `coneDelta`. -/
theorem coneDelta_def (γ : GammaVec) :
    coneDelta γ = PointedCone.hull ℝ (Set.range (vertexVecR γ)) := by rfl

/-- Characterization of `coneDelta γ` as a conical combination of `e_0, ..., e_n`. -/
theorem mem_coneDelta_iff (γ : GammaVec) (x : Fin γ.dim → ℝ) :
    x ∈ coneDelta γ ↔
      ∃ c : Fin (γ.dim + 1) → ℝ, (∀ i, 0 ≤ c i) ∧ (∑ i, c i • vertexVecR γ i) = x := by
  constructor
  · intro hx; rw [coneDelta_def, PointedCone.mem_hull_set] at hx
    obtain ⟨f, hsupp, hf0, rfl⟩ := hx
    refine ⟨fun i => f (vertexVecR γ i), fun i => hf0 _, ?_⟩
    have hsub : f.support ⊆ Finset.univ.image (vertexVecR γ) := fun y hy => by
      obtain ⟨i, hi⟩ := hsupp hy; exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, hi⟩
    rw [← Finset.sum_image (f := fun y => f y • y)
      (fun _ _ _ _ h => vertexVecR_injective γ h)]
    symm
    exact Finset.sum_subset hsub fun y _ hy => by
      dsimp only; rw [Finsupp.notMem_support_iff.mp hy, zero_smul]
  · rintro ⟨c, hc0, rfl⟩
    exact sum_mem fun i _ =>
      (coneDelta γ).smul_mem (hc0 i) (PointedCone.subset_hull (Set.mem_range_self i))

/-- Standard embedding `(Fin n → ℤ) →+ (Fin n → ℝ)`. -/
def intEmbed (n : ℕ) : (Fin n → ℤ) →+ (Fin n → ℝ) := (Int.castAddHom ℝ).compLeft (Fin n)
/-- Coordinate evaluation of `intEmbed`. -/
@[simp] theorem intEmbed_apply {n : ℕ} (v : Fin n → ℤ) (k : Fin n) :
    intEmbed n v k = (v k : ℝ) := by rfl

/-- `Δ(HD)` contains no interior lattice point: every point of `Δ(HD)` satisfies `0 ≤ x_0 ≤ 1`,
so any interior point has `0 < x_0 < 1` and cannot lie in `ℤ^n`. -/
theorem deltaPolyhedron_no_interior_lattice_point (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    intEmbed γ.dim v ∉ interior (deltaPolyhedron γ) := by
  intro hv
  let k0 : Fin γ.dim := ⟨0, γ.dim_pos⟩
  have hbound : ∀ x ∈ deltaPolyhedron γ, 0 ≤ x k0 ∧ x k0 ≤ 1 := fun x hx => by
    rw [mem_deltaPolyhedron_iff] at hx; obtain ⟨c, hc0, hc1, rfl⟩ := hx
    have hx0 : (∑ i, c i • vertexVecR γ i) k0 = ∑ i, c i := by simp [Finset.sum_apply, k0]
    rw [hx0]; exact ⟨Finset.sum_nonneg fun i _ => hc0 i, hc1⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv)
  have hshift : ∀ t : ℝ, |t| < ε →
      Function.update (intEmbed γ.dim v) k0 ((v k0 : ℝ) + t) ∈ deltaPolyhedron γ := fun t ht => by
    refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hε).mpr fun k => ?_))
    by_cases hk : k = k0
    · subst hk; simpa using ht
    · simp [hk, hε]
  have hle1 : (v k0 : ℝ) + ε / 2 ≤ 1 := by
    simpa using (hbound _ (hshift (ε / 2) (by rw [abs_of_pos (half_pos hε)]; linarith))).2
  have hge0 : 0 ≤ (v k0 : ℝ) - ε / 2 := by
    simpa [sub_eq_add_neg] using
      (hbound _ (hshift (-(ε / 2)) (by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith))).1
  have hgt0 : (0 : ℤ) < v k0 := by exact_mod_cast (by linarith : (0 : ℝ) < (v k0 : ℝ))
  have hlt1 : v k0 < (1 : ℤ) := by exact_mod_cast (by linarith : (v k0 : ℝ) < (1 : ℝ))
  omega

/-- The semigroup `G = C(Δ(HD)) ∩ ℤ^n` of lattice points in `coneDelta γ`. -/
noncomputable def conePoints (γ : GammaVec) : AddSubmonoid (Fin γ.dim → ℤ) :=
  (coneDelta γ).latticePoints (intEmbed γ.dim)
/-- Definitional unfolding of `conePoints`. -/
theorem conePoints_def (γ : GammaVec) :
    conePoints γ = (coneDelta γ).latticePoints (intEmbed γ.dim) := by rfl
/-- Membership characterization for `conePoints`. -/
@[simp] theorem mem_conePoints_iff (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    v ∈ conePoints γ ↔ intEmbed γ.dim v ∈ coneDelta γ := by
  rw [conePoints_def, PointedCone.mem_latticePoints]
/-- Every vertex vector `vertexVec γ i` belongs to `conePoints γ`. -/
theorem vertexVec_mem_conePoints (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    vertexVec γ i ∈ conePoints γ := by
  rw [mem_conePoints_iff, coneDelta_def]; exact PointedCone.subset_hull (Set.mem_range_self i)

/-- Supporting linear functional `Λ(v) = v_0 - ∑_{k ≠ 0} v_k` on `Fin γ.dim → ℤ`. -/
def coneFunctional (γ : GammaVec) (v : Fin γ.dim → ℤ) : ℤ :=
  v ⟨0, γ.dim_pos⟩ - ∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k
/-- Definitional unfolding of `coneFunctional`. -/
theorem coneFunctional_def (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    coneFunctional γ v =
      v ⟨0, γ.dim_pos⟩ - ∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k := by rfl
/-- `coneFunctional γ 0 = 0`. -/
@[simp] theorem coneFunctional_zero (γ : GammaVec) : coneFunctional γ 0 = 0 := by
  simp [coneFunctional_def]

/-- `coneFunctional` is additive. -/
@[simp] theorem coneFunctional_add (γ : GammaVec) (u v : Fin γ.dim → ℤ) :
    coneFunctional γ (u + v) = coneFunctional γ u + coneFunctional γ v := by
  simp only [coneFunctional_def, Pi.add_apply]
  have h : (∑ k : Fin γ.dim, if k.1 = 0 then 0 else u k + v k) =
      (∑ k : Fin γ.dim, if k.1 = 0 then 0 else u k) +
      (∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [h]; ring

/-- `coneFunctional` preserves negation. -/
@[simp] theorem coneFunctional_neg (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    coneFunctional γ (-v) = -coneFunctional γ v := by
  simp only [coneFunctional_def, Pi.neg_apply]
  have h : (∑ k : Fin γ.dim, if k.1 = 0 then 0 else -v k) =
      -∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [h]; ring

/-- `coneFunctional` preserves subtraction. -/
@[simp] theorem coneFunctional_sub (γ : GammaVec) (u v : Fin γ.dim → ℤ) :
    coneFunctional γ (u - v) = coneFunctional γ u - coneFunctional γ v := by
  rw [sub_eq_add_neg, coneFunctional_add, coneFunctional_neg, sub_eq_add_neg]

/-- `coneFunctional` commutes with `ℤ`-scalar multiplication. -/
theorem coneFunctional_smul (γ : GammaVec) (a : ℤ) (v : Fin γ.dim → ℤ) :
    coneFunctional γ (a • v) = a * coneFunctional γ v := by
  simp only [coneFunctional_def, Pi.smul_apply, smul_eq_mul]
  have h : (∑ k : Fin γ.dim, if k.1 = 0 then 0 else a * v k) =
      a * ∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
  rw [h]; ring

/-- `coneFunctional` commutes with `ℕ`-scalar multiplication. -/
theorem coneFunctional_nsmul (γ : GammaVec) (a : ℕ) (v : Fin γ.dim → ℤ) :
    coneFunctional γ (a • v) = a * coneFunctional γ v := by
  simpa [zsmul_eq_mul] using coneFunctional_smul γ (a : ℤ) v

private theorem coneFunctional_sum {ι : Type*} (γ : GammaVec) (s : Finset ι)
    (f : ι → Fin γ.dim → ℤ) :
    coneFunctional γ (∑ i ∈ s, f i) = ∑ i ∈ s, coneFunctional γ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, coneFunctional_add, ih]

/-- `coneFunctional γ (vertexVec γ 0) = 1`. -/
@[simp] theorem coneFunctional_vertexVec_zero (γ : GammaVec) :
    coneFunctional γ (vertexVec γ 0) = 1 := by
  rw [coneFunctional_def, vertexVec_coord_zero]
  have hsum : (∑ k : Fin γ.dim, if k.1 = 0 then 0 else vertexVec γ 0 k) = 0 :=
    Finset.sum_eq_zero fun k _ => by by_cases hk : k.1 = 0 <;> simp [hk]
  rw [hsum, sub_zero]

/-- `coneFunctional γ (vertexVec γ i) = 0` for `1 ≤ i < γ.dim`. -/
theorem coneFunctional_vertexVec_mid (γ : GammaVec) {i : Fin (γ.dim + 1)} (hi0 : 1 ≤ i.1)
    (hi : i.1 < γ.dim) : coneFunctional γ (vertexVec γ i) = 0 := by
  rw [coneFunctional_def, vertexVec_coord_zero]
  have hsum : (∑ k : Fin γ.dim, if k.1 = 0 then 0 else vertexVec γ i k) = 1 := by
    rw [Finset.sum_eq_single ⟨i.1, hi⟩]
    · simp only [show i.1 ≠ 0 by omega, ↓reduceIte]; rw [vertexVec_mid_apply γ hi0 hi]; simp
    · intro k _ hki; split_ifs with hk
      · rfl
      · rw [vertexVec_mid_apply γ hi0 hi]
        simp [hk, show k.1 ≠ i.1 from fun h => hki (Fin.ext h)]
    · simp
  rw [hsum, sub_self]

/-- `coneFunctional γ (vertexVec γ (Fin.last γ.dim)) = p_{r-1}`. -/
@[simp] theorem coneFunctional_vertexVec_last (γ : GammaVec) :
    coneFunctional γ (vertexVec γ (Fin.last γ.dim)) =
      (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℤ) := by
  have hrel := congrArg (coneFunctional γ) (sum_coeffSign_smul_vertexVec γ)
  rw [coneFunctional_zero, coneFunctional_sum, Fin.sum_univ_castSucc] at hrel
  have hcast : (∑ i : Fin γ.dim, coneFunctional γ (coeffSign γ i.castSucc • vertexVec γ i.castSucc))
      = (γ.p ⟨γ.r - 1, Nat.sub_lt γ.hr Nat.one_pos⟩ : ℤ) := by
    rw [Finset.sum_eq_single ⟨0, γ.dim_pos⟩]
    · rw [coneFunctional_smul, show (⟨0, γ.dim_pos⟩ : Fin γ.dim).castSucc = 0 from Fin.ext rfl,
        coneFunctional_vertexVec_zero, mul_one, coeffSign_def, coeffWeight_def]
      simp [γ.hr]
    · intro i _ hi0
      have hi_pos : 1 ≤ i.castSucc.1 := Nat.pos_of_ne_zero (fun h => hi0 (Fin.ext h))
      rw [coneFunctional_smul, coneFunctional_vertexVec_mid γ hi_pos i.isLt, mul_zero]
    · simp
  rw [hcast, coneFunctional_smul, coeffSign_last] at hrel; linarith

/-- `coneFunctional` is nonnegative on every vertex vector `vertexVec γ i`. -/
theorem coneFunctional_vertexVec_nonneg (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    0 ≤ coneFunctional γ (vertexVec γ i) := by
  by_cases hi0 : i.1 = 0
  · rw [show i = 0 from Fin.ext hi0, coneFunctional_vertexVec_zero]; decide
  · by_cases hi : i.1 < γ.dim
    · rw [coneFunctional_vertexVec_mid γ (Nat.pos_of_ne_zero hi0) hi]
    · have hlast : i = Fin.last γ.dim := Fin.ext (by simp; have := i.isLt; omega)
      rw [hlast, coneFunctional_vertexVec_last]; exact Int.natCast_nonneg _

/-- Every element `v ∈ conePoints γ` satisfies `0 ≤ coneFunctional γ v`. -/
theorem coneFunctional_nonneg_of_mem_conePoints (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) : 0 ≤ coneFunctional γ v := by
  rw [mem_conePoints_iff, mem_coneDelta_iff] at hv; obtain ⟨c, hc0, hcsum⟩ := hv
  have hk_coord : ∀ k : Fin γ.dim, (v k : ℝ) = ∑ i, c i * (vertexVec γ i k : ℝ) := fun k => by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrArg (fun f : Fin γ.dim → ℝ => f k) hcsum).symm
  have hreal : (coneFunctional γ v : ℝ) =
      ∑ i, c i * (coneFunctional γ (vertexVec γ i) : ℝ) := by
    simp only [coneFunctional_def, Int.cast_sub, Int.cast_sum]
    rw [hk_coord ⟨0, γ.dim_pos⟩]
    have hsum : (∑ k : Fin γ.dim, ((if k.1 = 0 then (0 : ℤ) else v k : ℤ) : ℝ)) =
        ∑ i, c i * ∑ k : Fin γ.dim,
          ((if k.1 = 0 then (0 : ℤ) else vertexVec γ i k : ℤ) : ℝ) := by
      trans ∑ k : Fin γ.dim, ∑ i,
          c i * ((if k.1 = 0 then (0 : ℤ) else vertexVec γ i k : ℤ) : ℝ)
      · refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs
        · simp
        · exact hk_coord k
      · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
    rw [hsum, ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hnonneg : (0 : ℝ) ≤ (coneFunctional γ v : ℝ) := by
    rw [hreal]
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hc0 i) (by exact_mod_cast coneFunctional_vertexVec_nonneg γ i)
  exact_mod_cast hnonneg

/-- Every element `v ∈ conePoints γ` has nonnegative coordinates `v k` for `k.1 < γ.r`
(in particular for `1 ≤ k.1 < γ.r`). -/
theorem vertexVec_coord_nonneg_of_mem_conePoints (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) {k : Fin γ.dim} (hkr : k.1 < γ.r) : 0 ≤ v k := by
  rw [mem_conePoints_iff, mem_coneDelta_iff] at hv; obtain ⟨c, hc0, hcsum⟩ := hv
  have hk : (v k : ℝ) = ∑ i, c i * (vertexVec γ i k : ℝ) := by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
      (congrArg (fun f : Fin γ.dim → ℝ => f k) hcsum).symm
  have hnonneg : (0 : ℝ) ≤ (v k : ℝ) := by
    rw [hk]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (hc0 i) ?_
    have hv_nonneg : 0 ≤ vertexVec γ i k := by
      rw [vertexVec_def]; split_ifs <;> first | decide | exact Int.natCast_nonneg _
    exact_mod_cast hv_nonneg
  exact_mod_cast hnonneg

/-- The free simplicial subcone `H = ℕ{e_0, ..., e_{n-1}}`. -/
def subconeH (γ : GammaVec) : AddSubmonoid (Fin γ.dim → ℤ) :=
  AddSubmonoid.closure (Set.range fun i : Fin γ.dim => vertexVec γ i.castSucc)
/-- Definitional unfolding of `subconeH`. -/
theorem subconeH_def (γ : GammaVec) :
    subconeH γ =
      AddSubmonoid.closure (Set.range fun i : Fin γ.dim => vertexVec γ i.castSucc) := by rfl

private theorem vertexVec_castSucc_nonneg (γ : GammaVec) (i k : Fin γ.dim) :
    0 ≤ vertexVec γ i.castSucc k := by
  rw [vertexVec_def]; simp only [Fin.val_castSucc, i.isLt, ↓reduceIte]; split_ifs <;> decide

/-- Coordinate characterization of `H`: `v ∈ subconeH γ` iff `v_k ≥ 0` for `k.1 ≠ 0` and
`∑_{k.1 ≠ 0} v_k ≤ v_0`. -/
theorem mem_subconeH_iff (γ : GammaVec) (v : Fin γ.dim → ℤ) :
    v ∈ subconeH γ ↔
      (∀ k : Fin γ.dim, k.1 ≠ 0 → 0 ≤ v k) ∧
        (∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k) ≤ v ⟨0, γ.dim_pos⟩ := by
  let S : AddSubmonoid (Fin γ.dim → ℤ) :=
    { carrier := { v | (∀ k : Fin γ.dim, k.1 ≠ 0 → 0 ≤ v k) ∧ 0 ≤ coneFunctional γ v }
      zero_mem' := by simp
      add_mem' := fun {a b} ha hb => ⟨fun k hk => add_nonneg (ha.1 k hk) (hb.1 k hk), by
        rw [coneFunctional_add]; exact add_nonneg ha.2 hb.2⟩ }
  constructor
  · intro hv
    have hle : subconeH γ ≤ S := by
      rw [subconeH_def]
      refine AddSubmonoid.closure_le.mpr fun x hx => ?_
      rcases hx with ⟨i, rfl⟩
      exact ⟨fun k _ => vertexVec_castSucc_nonneg γ i k, coneFunctional_vertexVec_nonneg γ _⟩
    have hmem : (∀ k : Fin γ.dim, k.1 ≠ 0 → 0 ≤ v k) ∧ 0 ≤ coneFunctional γ v := hle hv
    rw [coneFunctional_def] at hmem; exact ⟨hmem.1, by linarith [hmem.2]⟩
  · rintro ⟨hv_nonneg, hv_sum⟩
    let k0 : Fin γ.dim := ⟨0, γ.dim_pos⟩
    let a : Fin γ.dim → ℕ := fun i =>
      if i = k0 then (v k0 - ∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k).toNat
      else (v i).toNat
    have hv_eq : v = ∑ i : Fin γ.dim, a i • vertexVec γ i.castSucc := by
      ext k; rw [Finset.sum_apply]; simp only [Pi.smul_apply, nsmul_eq_mul]
      by_cases hk : k = k0
      · subst hk; dsimp only [k0]; simp_rw [vertexVec_coord_zero, mul_one]
        have ha0 : (a k0 : ℤ) = v k0 - ∑ k : Fin γ.dim, if k.1 = 0 then 0 else v k := by
          simp only [a, ↓reduceIte]; exact Int.toNat_of_nonneg (sub_nonneg.mpr hv_sum)
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0), ha0]
        have hrest : (∑ i ∈ Finset.univ.erase k0, (a i : ℤ)) =
            ∑ i : Fin γ.dim, if i.1 = 0 then 0 else v i := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
          simp only [show k0.1 = 0 from rfl, ↓reduceIte, zero_add]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hne : i ≠ k0 := (Finset.mem_erase.mp hi).1
          have hne0 : i.1 ≠ 0 := fun h => hne (Fin.ext h)
          simp only [a, hne, ↓reduceIte, hne0]; exact Int.toNat_of_nonneg (hv_nonneg i hne0)
        rw [hrest]; ring
      · have hk0 : k.1 ≠ 0 := fun h => hk (Fin.ext h)
        rw [Finset.sum_eq_single k]
        · rw [vertexVec_mid_apply γ (Nat.pos_of_ne_zero hk0) k.isLt]
          simp only [Fin.val_castSucc, or_true, ↓reduceIte, mul_one, a, hk]
          exact (Int.toNat_of_nonneg (hv_nonneg k hk0)).symm
        · intro i _ hik; by_cases hi0 : i = k0
          · subst hi0
            rw [show k0.castSucc = 0 from Fin.ext rfl, vertexVec_zero_apply]; simp [hk0]
          · have hi0' : i.1 ≠ 0 := fun h => hi0 (Fin.ext h)
            rw [vertexVec_mid_apply γ (Nat.pos_of_ne_zero hi0') i.isLt]
            simp [hk0, show k.1 ≠ i.1 from fun h => hik (Fin.ext h.symm)]
        · simp
    rw [hv_eq, subconeH_def]
    exact sum_mem fun i _ => nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self i)) _

/-- `subconeH γ` equals the lattice points of the pointed cone spanned by `e_0, ..., e_{n-1}`. -/
theorem subconeH_eq_latticePoints (γ : GammaVec) :
    subconeH γ =
      (PointedCone.hull ℝ (Set.range fun i : Fin γ.dim => vertexVecR γ i.castSucc)).latticePoints
        (intEmbed γ.dim) := by
  ext v; constructor
  · intro hv
    have hle : subconeH γ ≤
        (PointedCone.hull ℝ (Set.range fun i : Fin γ.dim => vertexVecR γ i.castSucc)).latticePoints
          (intEmbed γ.dim) := by
      rw [subconeH_def]
      refine AddSubmonoid.closure_le.mpr fun x hx => ?_
      rcases hx with ⟨i, rfl⟩
      change _ ∈ (PointedCone.hull ℝ _).latticePoints (intEmbed γ.dim)
      rw [PointedCone.mem_latticePoints]; exact PointedCone.subset_hull ⟨i, rfl⟩
    exact hle hv
  · intro hv
    have hvG : v ∈ conePoints γ := by
      rw [conePoints_def, coneDelta_def]
      refine PointedCone.latticePoints_mono ?_ _ hv
      refine Submodule.span_mono fun x hx => ?_
      rcases hx with ⟨i, rfl⟩; exact Set.mem_range_self i.castSucc
    have hcf := coneFunctional_nonneg_of_mem_conePoints γ hvG
    rw [coneFunctional_def] at hcf
    rw [PointedCone.mem_latticePoints, PointedCone.mem_hull_set] at hv
    obtain ⟨c, hc_supp, hc0, hcsum⟩ := hv; rw [mem_subconeH_iff]
    refine ⟨fun k _ => ?_, by linarith⟩
    have hk_coord : (v k : ℝ) = c.sum (fun y r => r * y k) := by
      simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
        (congrArg (fun f : Fin γ.dim → ℝ => f k) hcsum).symm
    have hnonneg : (0 : ℝ) ≤ (v k : ℝ) := by
      rw [hk_coord]
      refine Finset.sum_nonneg fun y hy => mul_nonneg (hc0 y) ?_
      obtain ⟨i, hi⟩ := hc_supp hy; subst hi; dsimp only; rw [vertexVecR_apply]
      exact_mod_cast vertexVec_castSucc_nonneg γ i k
    exact_mod_cast hnonneg

/-- `subconeH γ ≤ conePoints γ`. -/
theorem subconeH_le_conePoints (γ : GammaVec) : subconeH γ ≤ conePoints γ := by
  rw [subconeH_eq_latticePoints, conePoints_def, coneDelta_def]
  refine PointedCone.latticePoints_mono ?_ _
  refine Submodule.span_mono fun x hx => ?_
  rcases hx with ⟨i, rfl⟩; exact Set.mem_range_self i.castSucc

/-- `e_n` does not belong to `subconeH γ`. -/
theorem vertexVec_last_notMem_subconeH (γ : GammaVec) :
    vertexVec γ (Fin.last γ.dim) ∉ subconeH γ := by
  intro hv; rw [mem_subconeH_iff] at hv
  have hneg := hv.1 ⟨γ.r, γ.r_lt_dim⟩ γ.hr.ne'
  rw [vertexVec_last_apply] at hneg
  simp only [γ.hr.ne', ↓reduceDIte, lt_self_iff_false, tsub_self] at hneg
  have hq0 : 0 < γ.q ⟨0, γ.hs⟩ := γ.hq_pos ⟨0, γ.hs⟩; omega

/-- Strict inclusion `subconeH γ < conePoints γ`. -/
theorem subconeH_lt_conePoints (γ : GammaVec) : subconeH γ < conePoints γ :=
  lt_of_le_of_ne (subconeH_le_conePoints γ) fun h =>
    vertexVec_last_notMem_subconeH γ (h ▸ vertexVec_mem_conePoints γ (Fin.last γ.dim))

/-! ### 4. Depth, Weight, `w_Δ`, and `H_Δ` -/

/-- The depth of a vector `v ∈ Fin n → ℤ`: `dep(v) = ∑ k, min (v k) 0`. -/
def depth {n : ℕ} (v : Fin n → ℤ) : ℤ := ∑ k, min (v k) 0
/-- Definitional unfolding of `depth`. -/
theorem depth_def {n : ℕ} (v : Fin n → ℤ) : depth v = ∑ k, min (v k) 0 := by rfl
/-- Depth is always nonpositive. -/
theorem depth_nonpos {n : ℕ} (v : Fin n → ℤ) : depth v ≤ 0 :=
  Finset.sum_nonpos fun _ _ => min_le_right _ _

/-- Depth vanishes iff all coordinates are nonnegative. -/
theorem depth_eq_zero_iff {n : ℕ} (v : Fin n → ℤ) : depth v = 0 ↔ ∀ k, 0 ≤ v k := by
  rw [depth_def]
  constructor
  · intro h k
    have hsum : ∑ j, -min (v j) 0 = 0 := by rw [Finset.sum_neg_distrib, h, neg_zero]
    have hk : min (v k) 0 = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        neg_nonneg.mpr (min_le_right (v j) 0)).mp hsum k (Finset.mem_univ k)
      linarith
    exact le_of_not_gt fun hlt => by rw [min_eq_left hlt.le] at hk; exact hlt.ne hk
  · intro hv; exact Finset.sum_eq_zero fun k _ => min_eq_right (hv k)

/-- Every element of `subconeH γ` has depth `0`. -/
theorem depth_eq_zero_of_mem_subconeH (γ : GammaVec) {v : Fin γ.dim → ℤ} (hv : v ∈ subconeH γ) :
    depth v = 0 := by
  rw [depth_eq_zero_iff]; rw [mem_subconeH_iff] at hv
  intro k; by_cases hk : k.1 = 0
  · rw [show k = ⟨0, γ.dim_pos⟩ from Fin.ext hk]
    refine (Finset.sum_nonneg fun j _ => ?_).trans hv.2
    split_ifs with hj
    · exact le_rfl
    · exact hv.1 j hj
  · exact hv.1 k hk

/-- An element `v ∈ conePoints γ` belongs to `subconeH γ` iff its depth is `0`. -/
theorem mem_subconeH_iff_depth_eq_zero (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) : v ∈ subconeH γ ↔ depth v = 0 := by
  refine ⟨depth_eq_zero_of_mem_subconeH γ, fun hd => ?_⟩
  rw [mem_subconeH_iff]
  have hnonneg : ∀ k, 0 ≤ v k := (depth_eq_zero_iff v).mp hd
  have hcf : 0 ≤ coneFunctional γ v := coneFunctional_nonneg_of_mem_conePoints γ hv
  rw [coneFunctional_def] at hcf; exact ⟨fun k _ => hnonneg k, by linarith⟩

/-- Depth of `e_n` is `-(L(HD) - 1)`. -/
theorem depth_vertexVec_last (γ : GammaVec) :
    depth (vertexVec γ (Fin.last γ.dim)) = -((γ.natLength : ℤ) - 1) := by
  rw [depth_def]
  have hpart : ∀ k : Fin γ.dim, min (vertexVec γ (Fin.last γ.dim) k) 0 =
      if k.1 < γ.r then 0 else vertexVec γ (Fin.last γ.dim) k := fun k => by
    rw [vertexVec_last_apply]
    by_cases hk0 : k.1 = 0
    · simp [hk0, γ.hr]
    · by_cases hkr : k.1 < γ.r
      · simp [hk0, hkr]
      · simp only [hk0, hkr, ↓reduceDIte, ↓reduceIte]
        have hq : 0 < γ.q ⟨k.1 - γ.r, by have := k.isLt; have := γ.dim_def; omega⟩ := γ.hq_pos _
        exact min_eq_left (by omega)
  simp_rw [hpart]
  have hbij :
      (∑ k : Fin γ.dim, if k.1 < γ.r then (0 : ℤ) else vertexVec γ (Fin.last γ.dim) k) =
        -∑ j : Fin (γ.s - 1), (γ.q ⟨j.1, by omega⟩ : ℤ) := by
    rw [← neg_inj, neg_neg, ← Finset.sum_neg_distrib]
    have hfilt : (∑ k : Fin γ.dim,
        -(if k.1 < γ.r then (0 : ℤ) else vertexVec γ (Fin.last γ.dim) k)) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin γ.dim => γ.r ≤ k.1),
          -vertexVec γ (Fin.last γ.dim) k := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkr : k.1 < γ.r
      · simp [hkr, show ¬ (γ.r ≤ k.1) by omega]
      · simp [hkr, show γ.r ≤ k.1 by omega]
    rw [hfilt]
    exact Finset.sum_bij
      (fun k hk => ⟨k.1 - γ.r, by
        have hge : γ.r ≤ k.1 := (Finset.mem_filter.mp hk).2
        have := k.isLt; have := γ.dim_def; have := γ.hs; omega⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun a ha b hb hab => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
        exact Fin.ext (by have := congrArg Fin.val hab; simp at this; omega))
      (fun j _ => ⟨⟨γ.r + j.1, by rw [γ.dim_def]; have := j.isLt; have := γ.hs; omega⟩,
        by simp, Fin.ext (by simp)⟩)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rw [vertexVec_last_apply]
        simp [show k.1 ≠ 0 by have := γ.hr; omega, not_lt.mpr hk])
  rw [hbij]
  have hq := congrArg (Nat.cast (R := ℤ)) γ.natLength_eq_sum_q; push_cast at hq
  have hsplit := Fintype.sum_equiv (finCongr (Nat.sub_add_cancel γ.hs).symm)
    (fun j => (γ.q j : ℤ))
    (fun j : Fin (γ.s - 1 + 1) => (γ.q ⟨j.1, by have := j.isLt; have := γ.hs; omega⟩ : ℤ))
    (fun _ => rfl)
  rw [hsplit, Fin.sum_univ_castSucc] at hq; simp only [Fin.val_castSucc] at hq
  have hlast : (γ.q ⟨(Fin.last (γ.s - 1)).1, by have := γ.hs; omega⟩ : ℤ) = 1 := by
    simpa using congrArg (Nat.cast (R := ℤ)) γ.hq_last
  rw [hlast] at hq; linarith

/-- Weight of a lattice vector `v ∈ Fin n → ℤ`, given by its `0`-th coordinate. -/
def weight {n : ℕ} (v : Fin n → ℤ) : ℤ := if h : 0 < n then v ⟨0, h⟩ else 0
/-- Definitional unfolding of `weight`. -/
theorem weight_def {n : ℕ} (v : Fin n → ℤ) :
    weight v = if h : 0 < n then v ⟨0, h⟩ else 0 := by rfl
/-- Weight formula when `0 < n`. -/
@[simp] theorem weight_of_pos {n : ℕ} (hn : 0 < n) (v : Fin n → ℤ) :
    weight v = v ⟨0, hn⟩ := by rw [weight_def]; simp [hn]
/-- `weight 0 = 0`. -/
@[simp] theorem weight_zero (n : ℕ) : weight (0 : Fin n → ℤ) = 0 := by
  rw [weight_def]; split_ifs <;> rfl
/-- `weight` is additive. -/
@[simp] theorem weight_add {n : ℕ} (u v : Fin n → ℤ) : weight (u + v) = weight u + weight v := by
  rw [weight_def, weight_def, weight_def]; split_ifs <;> simp
/-- `weight` commutes with `ℕ`-scalar multiplication. -/
theorem weight_nsmul {n : ℕ} (a : ℕ) (v : Fin n → ℤ) :
    weight (a • v) = a * weight v := by
  rw [weight_def, weight_def]; split_ifs <;> simp
/-- Every vertex vector `vertexVec γ i` has weight `1`. -/
@[simp] theorem weight_vertexVec (γ : GammaVec) (i : Fin (γ.dim + 1)) :
    weight (vertexVec γ i) = 1 := by rw [weight_of_pos γ.dim_pos, vertexVec_coord_zero]

/-- Every element of `conePoints γ` has nonnegative weight. -/
theorem weight_nonneg_of_mem_conePoints (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) : 0 ≤ weight v := by
  rw [mem_conePoints_iff, mem_coneDelta_iff] at hv; obtain ⟨c, hc0, hcsum⟩ := hv
  have h0 : (weight v : ℝ) = ∑ i, c i := by
    rw [weight_of_pos γ.dim_pos]
    simpa [Finset.sum_apply] using
      (congrArg (fun f : Fin γ.dim → ℝ => f ⟨0, γ.dim_pos⟩) hcsum).symm
  exact_mod_cast (h0.symm ▸ Finset.sum_nonneg fun i _ => hc0 i)

/-- An element of `conePoints γ` has weight `0` iff it is `0`. -/
theorem eq_zero_of_mem_conePoints_of_weight_eq_zero (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) (hw : weight v = 0) : v = 0 := by
  rw [mem_conePoints_iff, mem_coneDelta_iff] at hv; obtain ⟨c, hc0, hcsum⟩ := hv
  have h0 : ∑ i, c i = 0 := by
    have h := congrArg (fun f : Fin γ.dim → ℝ => f ⟨0, γ.dim_pos⟩) hcsum
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexVecR_apply,
      vertexVec_coord_zero, Int.cast_one, mul_one, intEmbed_apply] at h
    rw [weight_of_pos γ.dim_pos] at hw; rw [h, hw]; simp
  have hci : ∀ i, c i = 0 := fun i =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hc0 j).mp h0 i (Finset.mem_univ i)
  ext k
  have hk := congrArg (fun f : Fin γ.dim → ℝ => f k) hcsum
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hci, zero_mul, Finset.sum_const_zero,
    intEmbed_apply] at hk
  exact Int.cast_injective (hk.symm.trans (by simp))

/-- Polyhedral gauge equivalence: for `v ∈ conePoints γ`, `(weight v).toNat` is the least
nonnegative integer `k` with `intEmbed γ.dim v ∈ (k : ℝ) • deltaPolyhedron γ`. -/
theorem isLeast_weight_toNat_mem_smul_deltaPolyhedron (γ : GammaVec) {v : Fin γ.dim → ℤ}
    (hv : v ∈ conePoints γ) :
    IsLeast { k : ℕ | intEmbed γ.dim v ∈ (k : ℝ) • deltaPolyhedron γ } (weight v).toNat := by
  have hw0 : 0 ≤ weight v := weight_nonneg_of_mem_conePoints γ hv
  have hwk : ((weight v).toNat : ℤ) = weight v := Int.toNat_of_nonneg hw0
  refine ⟨?_, ?_⟩
  · change intEmbed γ.dim v ∈ ((weight v).toNat : ℝ) • deltaPolyhedron γ
    by_cases hwz : weight v = 0
    · rw [hwz, eq_zero_of_mem_conePoints_of_weight_eq_zero γ hv hwz, map_zero, Int.toNat_zero,
        Nat.cast_zero]
      exact ⟨0, zero_mem_deltaPolyhedron γ, by simp⟩
    · have hk_pos : (0 : ℝ) < ((weight v).toNat : ℝ) := by
        exact_mod_cast (by omega : 0 < (weight v).toNat)
      have hv_cone := hv; rw [mem_conePoints_iff, mem_coneDelta_iff] at hv_cone
      obtain ⟨c, hc0, hcsum⟩ := hv_cone
      have hsum_c : ∑ i, c i = ((weight v).toNat : ℝ) := by
        have h := congrArg (fun f : Fin γ.dim → ℝ => f ⟨0, γ.dim_pos⟩) hcsum
        have hwkR : ((weight v).toNat : ℝ) = (v ⟨0, γ.dim_pos⟩ : ℝ) := by
          exact_mod_cast hwk.trans (weight_of_pos γ.dim_pos v)
        simpa [Finset.sum_apply] using h.trans hwkR.symm
      refine ⟨∑ i, (c i / ((weight v).toNat : ℝ)) • vertexVecR γ i, ?_, ?_⟩
      · rw [mem_deltaPolyhedron_iff]
        refine ⟨fun i => c i / ((weight v).toNat : ℝ), fun i => div_nonneg (hc0 i) hk_pos.le,
          ?_, rfl⟩
        simp_rw [div_eq_mul_inv]; rw [← Finset.sum_mul, hsum_c, mul_inv_cancel₀ hk_pos.ne']
      · change ((weight v).toNat : ℝ) •
          ∑ i, (c i / ((weight v).toNat : ℝ)) • vertexVecR γ i = _
        rw [Finset.smul_sum]; simp_rw [smul_smul, mul_div_cancel₀ _ hk_pos.ne']; exact hcsum
  · intro k ⟨y, hy, hy_eq⟩; rw [mem_deltaPolyhedron_iff] at hy; obtain ⟨c, _, hc1, rfl⟩ := hy
    have h0 : (weight v : ℝ) = (k : ℝ) * ∑ i, c i := by
      have h := congrArg (fun f : Fin γ.dim → ℝ => f ⟨0, γ.dim_pos⟩) hy_eq
      simpa [Finset.sum_apply, weight_of_pos γ.dim_pos] using h.symm
    have hleZ : weight v ≤ (k : ℤ) := by
      exact_mod_cast (h0 ▸ mul_le_of_le_one_right (Nat.cast_nonneg k) hc1)
    omega

/-- Finiteness of lattice points in `conePoints γ` of fixed weight `k`. -/
theorem finite_conePoints_weight (γ : GammaVec) (k : ℕ) :
    { v : Fin γ.dim → ℤ | v ∈ conePoints γ ∧ weight v = (k : ℤ) }.Finite := by
  let B : ℤ := (k : ℤ) * (γ.natLength : ℤ)
  have hsub : { v : Fin γ.dim → ℤ | v ∈ conePoints γ ∧ weight v = (k : ℤ) } ⊆
      Set.univ.pi (fun _ => Set.Icc (-B) B) := by
    rintro v ⟨hv, hw⟩ j _; rw [mem_conePoints_iff, mem_coneDelta_iff] at hv
    obtain ⟨c, hc0, hcsum⟩ := hv
    have hsum_c : ∑ i, c i = (k : ℝ) := by
      have h := congrArg (fun f : Fin γ.dim → ℝ => f ⟨0, γ.dim_pos⟩) hcsum
      rw [weight_of_pos γ.dim_pos] at hw; simpa [Finset.sum_apply, hw] using h
    have hv_coord : ∀ i, |vertexVecR γ i j| ≤ (γ.natLength : ℝ) := fun i => by
      rw [vertexVecR_apply, vertexVec_def]
      split_ifs
      · simp only [Int.cast_one, abs_one, Nat.one_le_cast]; exact γ.natLength_pos
      · simp
      · simp only [Int.cast_one, abs_one, Nat.one_le_cast]; exact γ.natLength_pos
      · simp
      · simp only [Int.cast_one, abs_one, Nat.one_le_cast]; exact γ.natLength_pos
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (γ.natLength_def ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _))
      · push_cast; rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (γ.natLength_eq_sum_q ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _))
    have hbound : |(v j : ℝ)| ≤ (B : ℝ) := by
      have h := congrArg (fun f : Fin γ.dim → ℝ => f j) hcsum
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, intEmbed_apply] at h
      rw [← h]
      calc |∑ i, c i * vertexVecR γ i j|
          ≤ ∑ i, |c i * vertexVecR γ i j| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i, c i * |vertexVecR γ i j| :=
            Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hc0 i)]
        _ ≤ ∑ i, c i * (γ.natLength : ℝ) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv_coord i) (hc0 i)
        _ = (B : ℝ) := by rw [← Finset.sum_mul, hsum_c]; simp [B]
    exact ⟨by exact_mod_cast (abs_le.mp hbound).1, by exact_mod_cast (abs_le.mp hbound).2⟩
  exact (Set.Finite.pi fun _ => Set.finite_Icc (-B) B).subset hsub

/-- Number `w_Δ(k)` of lattice points in `conePoints γ` of weight `k`. -/
noncomputable def coneWeightCount (γ : GammaVec) (k : ℕ) : ℕ :=
  Nat.card { v : Fin γ.dim → ℤ // v ∈ conePoints γ ∧ weight v = (k : ℤ) }
/-- Definitional unfolding of `coneWeightCount`. -/
theorem coneWeightCount_def (γ : GammaVec) (k : ℕ) :
    coneWeightCount γ k =
      Nat.card { v : Fin γ.dim → ℤ // v ∈ conePoints γ ∧ weight v = (k : ℤ) } := by rfl
/-- `w_Δ(0) = 1`. -/
@[simp] theorem coneWeightCount_zero (γ : GammaVec) : coneWeightCount γ 0 = 1 := by
  rw [coneWeightCount_def]
  have huniq : Unique { v : Fin γ.dim → ℤ // v ∈ conePoints γ ∧ weight v = (0 : ℤ) } :=
    { default := ⟨0, (conePoints γ).zero_mem, weight_zero _⟩
      uniq := fun ⟨v, hv, hw⟩ => Subtype.ext
        (eq_zero_of_mem_conePoints_of_weight_eq_zero γ hv (by simpa using hw)) }
  exact Nat.card_unique

/-- Hodge multiplicity `H_Δ(k) = ∑_{i=0}^n (-1)^i \binom{n}{i} w_Δ(k - i)` (with `w_Δ(m) = 0` for
`m < 0`). -/
noncomputable def hodgeMult (γ : GammaVec) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (γ.dim + 1),
    (-1 : ℤ) ^ i * (γ.dim.choose i : ℤ) *
      (if i ≤ k then (coneWeightCount γ (k - i) : ℤ) else 0)
/-- Definitional unfolding of `hodgeMult`. -/
theorem hodgeMult_def (γ : GammaVec) (k : ℕ) :
    hodgeMult γ k =
      ∑ i ∈ Finset.range (γ.dim + 1),
        (-1 : ℤ) ^ i * (γ.dim.choose i : ℤ) *
          (if i ≤ k then (coneWeightCount γ (k - i) : ℤ) else 0) := by rfl
/-- `H_Δ(0) = 1`. -/
@[simp] theorem hodgeMult_zero (γ : GammaVec) : hodgeMult γ 0 = 1 := by
  rw [hodgeMult_def, Finset.sum_eq_single 0]
  · simp
  · intro b _ hb; simp [hb]
  · simp

end Papers.arxiv_2404_02834

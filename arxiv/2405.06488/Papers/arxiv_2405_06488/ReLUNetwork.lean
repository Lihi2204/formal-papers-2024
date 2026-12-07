module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julia Novo, Eduardo Terrés, "Can Neural
   Networks learn Finite Elements?", arXiv:2405.06488 (v2), https://arxiv.org/abs/2405.06488.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.FreeKnotSpline
public import PaperLib.NumericalAnalysis.NeuralNetwork.Defs
public import PaperLib.NumericalAnalysis.NeuralNetwork.Operations
public import PaperLib.Order.Interval.Subdivision
public import PaperLib.Topology.PL.Interval
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FinCases

/-!
# ReLU Neural Networks Mimicking One-Dimensional Linear Finite Elements

One-dimensional ReLU neural network architectures, nodal Lagrange hat basis representations,
parameter spaces, and fixed-hidden-layer function spaces from Novo and Terrés
(`arXiv:2405.06488v2`), formalized under standard Lean axioms.

## Index Convention for Interior Nodes

For `N > 0` and a strict subdivision `0 = x_0 < x_1 < ... < x_N = 1` (`x : Fin (N + 1) → ℝ`), the
`N - 1` interior nodes `x_1, ..., x_{N-1}` are indexed 0-based by `i : Fin (N - 1)`:
- `i : Fin (N - 1)` represents the paper's `1`-based interior index `i + 1 ∈ {1, ..., N - 1}`;
- the paper's `x_{i-1}, x_i, x_{i+1}` correspond to `x ⟨i.val, _⟩`, `x ⟨i.val + 1, _⟩`, and
  `x ⟨i.val + 2, _⟩`, with step sizes `h_{i-1} = meshStep x ⟨i.val, _⟩` and
  `h_i = meshStep x ⟨i.val + 1, _⟩`.

## Main declarations

- **Partitions**: `meshStep`, `meshStep_pos`, `sum_meshStep`, `uniformPartition`,
  `isStrictIntervalSubdivision_uniformPartition`, `meshStep_uniformPartition`.
- **Nodal hat basis**: `nodalHatFun`, `nodalHatFun_apply_node`, `nodalHatFun_zero`,
  `nodalHatFun_one`, `continuous_nodalHatFun`, `nodalHatSlope`,
  `hasDerivAt_nodalHatFun_of_mem_Ioo`, `nodalHatExpansion`,
  `hasDerivAt_nodalHatExpansion_of_mem_Ioo`, `eqOn_nodalHatExpansion_of_cellwise_affine`.
- **Basis ReLU blocks**: `basisW2`, `basisB2`, `basisW3`, `nodalHatFun_eq_relu_sum`,
  `basisW3_mulVec_relu_eq_nodalHatFun`.
- **FEM-mimicking network**: `MimicNetParams`, `mimicNetParamsEquiv`, `finrank_mimicNetParams`,
  `evalMimicNet`, `MimicNetParams.toANN`, `MimicNetParams.realize_toANN`, `hiddenBlockEquiv`,
  `mimicParamsOfCoeffs`, `evalMimicNet_mimicParamsOfCoeffs`, `rescaleMimicParams`,
  `evalMimicNet_rescaleMimicParams`, `rescaleMimicParams_mimicParamsOfCoeffs_ne`.
- **Free-breakpoint & fixed-hidden spaces**: `evalMimicNet_eq_sum`, `isPLOn_evalMimicNet_Icc`,
  `evalMimicNet_zero_eq_zero_of_pos_breakpoints`, `evalMimicNet_one_eq_sum`, `fixedHiddenParams`,
  `evalFixedHiddenNet`, `evalFixedHiddenNet_eq_sum`, `evalFixedHiddenNet_zero`,
  `isPLOn_evalFixedHiddenNet_Icc`, `exists_evalFixedHiddenNet_eqOn_Icc_iff`, `limitFixedWeights`,
  `evalFixedHiddenNet_limitFixedWeights_of_mem_Icc`, `evalFixedHiddenNet_limitFixedWeights_one`.

## Source correspondence

From `NN_fem_v_final_3.tex` (`arXiv:2405.06488v2`):
- Partition `\eqref{partition}` (lines 121–125, 256): `meshStep`, `uniformPartition`,
  `isStrictIntervalSubdivision_uniformPartition`, `meshStep_uniformPartition`.
- Nodal basis and `\eqref{laphii}`, `\eqref{W2b2}`, `\eqref{W3}` (lines 131–184): `nodalHatFun`,
  `nodalHatExpansion`, `basisW2`, `basisB2`, `basisW3`, `nodalHatFun_eq_relu_sum`,
  `basisW3_mulVec_relu_eq_nodalHatFun`.
- Definition 1, Proposition 1, parameter count `9(N - 1)`, and rescaling
  (lines 186–232, 270): `MimicNetParams`, `mimicNetParamsEquiv`, `finrank_mimicNetParams`,
  `evalMimicNet`, `MimicNetParams.toANN`, `mimicParamsOfCoeffs`,
  `evalMimicNet_mimicParamsOfCoeffs`, `rescaleMimicParams`, `evalMimicNet_rescaleMimicParams`,
  `rescaleMimicParams_mimicParamsOfCoeffs_ne`, `exists_ne_mimicParams_eq_nodalHatExpansion`.
- Free breakpoints (line 288) and fixed-hidden network `\eqref{fix}` / limit `G(x) = x`
  (lines 340–345, 492–495): `evalMimicNet_eq_sum`, `isPLOn_evalMimicNet_Icc`,
  `evalMimicNet_zero_eq_zero_of_pos_breakpoints`, `evalMimicNet_one_eq_sum`, `fixedHiddenParams`,
  `evalFixedHiddenNet`, `evalFixedHiddenNet_eq_sum`, `evalFixedHiddenNet_zero`,
  `isPLOn_evalFixedHiddenNet_Icc`, `exists_evalFixedHiddenNet_eqOn_Icc_iff`, `limitFixedWeights`,
  `evalFixedHiddenNet_limitFixedWeights_of_mem_Icc`, `evalFixedHiddenNet_limitFixedWeights_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_06488

/-! ### 1. Interval Partitions, Step Sizes, and Uniform Meshes -/

section Partition

/-- Step size `x k.succ - x k.castSucc` of the `k`-th subinterval of `x : Fin (N + 1) → ℝ`. -/
def meshStep {N : ℕ} (x : Fin (N + 1) → ℝ) (k : Fin N) : ℝ := x k.succ - x k.castSucc
theorem meshStep_def {N : ℕ} (x : Fin (N + 1) → ℝ) :
    meshStep x = fun k : Fin N ↦ x k.succ - x k.castSucc := rfl
@[simp, grind =] theorem meshStep_apply {N : ℕ} (x : Fin (N + 1) → ℝ) (k : Fin N) :
    meshStep x k = x k.succ - x k.castSucc := rfl

/-- Step sizes of a strictly increasing node family `x : Fin (N + 1) → ℝ` are positive. -/
theorem meshStep_pos_of_strictMono {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : StrictMono x) (k : Fin N) :
    0 < meshStep x k := sub_pos.mpr (hx k.castSucc_lt_succ)

/-- Every step size of a strict interval subdivision of `[a, b]` is strictly positive. -/
theorem meshStep_pos {N : ℕ} {x : Fin (N + 1) → ℝ} {a b : ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (k : Fin N) : 0 < meshStep x k :=
  meshStep_pos_of_strictMono hx.strictMono k

/-- Every step size of a strict interval subdivision is nonzero. -/
theorem meshStep_ne_zero {N : ℕ} {x : Fin (N + 1) → ℝ} {a b : ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (k : Fin N) : meshStep x k ≠ 0 :=
  (meshStep_pos hx k).ne'

/-- Telescoping sum of step sizes across an interval subdivision of `[a, b]`. -/
theorem sum_meshStep {N : ℕ} {x : Fin (N + 1) → ℝ} {a b : ℝ}
    (hx : Order.IsIntervalSubdivision x a b) : ∑ k : Fin N, meshStep x k = b - a :=
  Order.sum_sub_apply_of_endpoints id hx.apply_zero hx.apply_last

/-- Uniform `(N + 1)`-node partition `k ↦ k / N` of `[0, 1]`. -/
noncomputable def uniformPartition (N : ℕ) (k : Fin (N + 1)) : ℝ := (k : ℝ) / (N : ℝ)
theorem uniformPartition_def (N : ℕ) :
    uniformPartition N = fun k : Fin (N + 1) ↦ (k : ℝ) / (N : ℝ) := rfl
@[simp, grind =] theorem uniformPartition_apply (N : ℕ) (k : Fin (N + 1)) :
    uniformPartition N k = (k : ℝ) / (N : ℝ) := rfl

/-- The initial node of `uniformPartition N` is `0`. -/
theorem uniformPartition_zero (N : ℕ) : uniformPartition N 0 = 0 := by simp

/-- For `0 < N`, the terminal node of `uniformPartition N` is `1`. -/
theorem uniformPartition_last {N : ℕ} (hN : 0 < N) : uniformPartition N (Fin.last N) = 1 := by
  rw [uniformPartition_apply, Fin.val_last, div_self (Nat.cast_ne_zero.mpr hN.ne')]

/-- For `0 < N`, `uniformPartition N` is strictly increasing. -/
theorem strictMono_uniformPartition {N : ℕ} (hN : 0 < N) : StrictMono (uniformPartition N) :=
  fun _ _ hij ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hij) (Nat.cast_pos.mpr hN)

/-- For `0 < N`, `uniformPartition N` is a strict interval subdivision of `[0, 1]`. -/
theorem isStrictIntervalSubdivision_uniformPartition {N : ℕ} (hN : 0 < N) :
    Order.IsStrictIntervalSubdivision (uniformPartition N) 0 1 :=
  Order.isStrictIntervalSubdivision_iff.mpr
    ⟨strictMono_uniformPartition hN, uniformPartition_zero N, uniformPartition_last hN⟩

/-- Every step size of `uniformPartition N` (`0 < N`) equals `1 / N`. -/
theorem meshStep_uniformPartition {N : ℕ} (hN : 0 < N) (k : Fin N) :
    meshStep (uniformPartition N) k = 1 / (N : ℝ) := by
  have hNe : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [meshStep_apply, uniformPartition_apply, uniformPartition_apply, Fin.val_succ,
    Fin.val_castSucc, Nat.cast_add, Nat.cast_one, eq_div_iff hNe]
  field_simp [hNe]; ring

end Partition

/-! ### 2. Interior Nodal Lagrange Hat Basis and Expansions -/

section NodalHatBasis

/-- Interior nodal Lagrange hat basis function associated with `i : Fin (N - 1)` (interior node
`x ⟨i.val + 1, _⟩`) of a partition `x : Fin (N + 1) → ℝ` (`0 < N`), vanishing outside
`[x 0, x (Fin.last N)]`. -/
noncomputable def nodalHatFun {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) (t : ℝ) : ℝ :=
  FreeKnotSpline.hatBasis (n := N - 1)
    (fun j ↦ x (j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))))
    ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1)⟩ t
theorem nodalHatFun_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    nodalHatFun hN x i = fun t : ℝ ↦ FreeKnotSpline.hatBasis (n := N - 1)
      (fun j ↦ x (j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))))
      ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1)⟩ t := rfl
theorem nodalHatFun_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) (t : ℝ) : nodalHatFun hN x i t = FreeKnotSpline.hatBasis (n := N - 1)
      (fun j ↦ x (j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))))
      ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1)⟩ t := rfl

private lemma strictMono_castNodes {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x) :
    StrictMono (fun j : Fin ((N - 1) + 2) ↦
      x (j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN)))) :=
  fun _ _ hlt ↦ hx (Fin.lt_def.mpr (Fin.lt_def.mp hlt))

/-- Kronecker-delta property of `nodalHatFun` at every partition node `x j` (`j : Fin (N + 1)`). -/
theorem nodalHatFun_apply_node {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) (j : Fin (N + 1)) :
    nodalHatFun hN x i (x j) = if i.val + 1 = j.val then 1 else 0 := by
  let j' : Fin ((N - 1) + 2) := j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN)).symm
  have hj : x j = x (j'.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) := congrArg x (Fin.ext rfl)
  rw [nodalHatFun_apply, hj, FreeKnotSpline.hatBasis_knot (strictMono_castNodes hN hx)]
  simp [j', Fin.ext_iff]

/-- Kronecker-delta property of `nodalHatFun` on interior nodes `i, j : Fin (N - 1)`. -/
theorem nodalHatFun_apply_interiorNode {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i j : Fin (N - 1)) :
    nodalHatFun hN x i (x ⟨j.val + 1, by omega⟩) = if i = j then 1 else 0 := by
  rw [nodalHatFun_apply_node hN hx i ⟨j.val + 1, by omega⟩]; simp [Fin.ext_iff]

/-- On a strict subdivision of `[0, 1]`, every interior hat basis function vanishes at `0`. -/
theorem nodalHatFun_zero {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    nodalHatFun hN x i 0 = 0 := by
  conv_lhs => rw [← hx.isIntervalSubdivision.apply_zero]
  rw [nodalHatFun_apply_node hN hx.strictMono i 0]; simp

/-- On a strict subdivision of `[0, 1]`, every interior hat basis function vanishes at `1`. -/
theorem nodalHatFun_one {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) :
    nodalHatFun hN x i 1 = 0 := by
  rw [← hx.isIntervalSubdivision.apply_last, nodalHatFun_apply_node hN hx.strictMono, Fin.val_last]
  have hne : i.val + 1 ≠ N := by omega
  simp [hne]

/-- Outside `[x 0, x (Fin.last N)]`, `nodalHatFun hN x i` vanishes identically. -/
theorem nodalHatFun_eq_zero_of_notMem {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) {t : ℝ} (ht : t ∉ Set.Icc (x 0) (x (Fin.last N))) :
    nodalHatFun hN x i t = 0 := by
  rw [nodalHatFun_apply]
  refine FreeKnotSpline.hatBasis_eq_zero_of_notMem _ _ ?_
  have h0 : x ((0 : Fin ((N - 1) + 2)).cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = x 0 :=
    congrArg x (Fin.ext rfl)
  have hl : x ((Fin.last ((N - 1) + 1)).cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) =
      x (Fin.last N) := congrArg x (Fin.ext (by simp))
  rwa [h0, hl]

/-- Global nonnegativity `0 ≤ nodalHatFun hN x i t` under `StrictMono x`. -/
theorem nodalHatFun_nonneg {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) (t : ℝ) : 0 ≤ nodalHatFun hN x i t :=
  FreeKnotSpline.hatBasis_nonneg (strictMono_castNodes hN hx) _ t

/-- Global upper bound `nodalHatFun hN x i t ≤ 1` under `StrictMono x`. -/
theorem nodalHatFun_le_one {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) (t : ℝ) : nodalHatFun hN x i t ≤ 1 :=
  FreeKnotSpline.hatBasis_le_one (strictMono_castNodes hN hx) _ t

/-- Global continuity of every interior nodal hat basis function on `ℝ`. -/
@[fun_prop] theorem continuous_nodalHatFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) : Continuous (nodalHatFun hN x i) := by
  refine FreeKnotSpline.continuous_hatBasis (strictMono_castNodes hN hx)
    (fun h ↦ Nat.succ_ne_zero i.val (congrArg Fin.val h)) fun h ↦ ?_
  have hv := congrArg Fin.val h; simp only [Fin.val_last] at hv; omega

/-- Ascending affine formula for `nodalHatFun hN x i` on `[x ⟨i.val, _⟩, x ⟨i.val + 1, _⟩]`. -/
theorem nodalHatFun_eq_left_cell {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (N - 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩)) :
    nodalHatFun hN x i t = (t - x ⟨i.val, by omega⟩) / meshStep x ⟨i.val, by omega⟩ := by
  let k : Fin ((N - 1) + 1) := ⟨i.val, by omega⟩
  have hcast : (⟨i.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1)⟩ :
      Fin ((N - 1) + 2)) = k.succ := Fin.ext rfl
  have hk0 : x (k.castSucc.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) =
      x ⟨i.val, by omega⟩ := congrArg x (Fin.ext rfl)
  have hk1 : x (k.succ.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) =
      x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext rfl)
  rw [nodalHatFun_apply, hcast, FreeKnotSpline.hatBasis_eq_right_of_mem_Icc
    (strictMono_castNodes hN hx) k (by rwa [hk0, hk1]), hk0, hk1, meshStep_apply]; rfl

/-- Descending affine formula for `nodalHatFun hN x i` on `[x ⟨i.val + 1, _⟩, x ⟨i.val + 2, _⟩]`. -/
theorem nodalHatFun_eq_right_cell {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ} (hx : StrictMono x)
    (i : Fin (N - 1)) {t : ℝ}
    (ht : t ∈ Set.Icc (x ⟨i.val + 1, by omega⟩) (x ⟨i.val + 2, by omega⟩)) :
    nodalHatFun hN x i t = (x ⟨i.val + 2, by omega⟩ - t) / meshStep x ⟨i.val + 1, by omega⟩ := by
  let k : Fin ((N - 1) + 1) := ⟨i.val + 1, by omega⟩
  have hcast : (⟨i.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1)⟩ :
      Fin ((N - 1) + 2)) = k.castSucc := Fin.ext rfl
  have hk0 : x (k.castSucc.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) =
      x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext rfl)
  have hk1 : x (k.succ.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) =
      x ⟨i.val + 2, by omega⟩ := congrArg x (Fin.ext rfl)
  rw [nodalHatFun_apply, hcast, FreeKnotSpline.hatBasis_eq_left_of_mem_Icc
    (strictMono_castNodes hN hx) k (by rwa [hk0, hk1]), hk0, hk1, meshStep_apply]; rfl

/-- On `[x k.castSucc, x k.succ]` with `k.val ≠ i.val` and `k.val ≠ i.val + 1`, `nodalHatFun`
vanishes identically. -/
theorem nodalHatFun_eq_zero_of_cell_ne {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {i : Fin (N - 1)} {k : Fin N}
    (hk1 : k.val ≠ i.val) (hk2 : k.val ≠ i.val + 1) {t : ℝ}
    (ht : t ∈ Set.Icc (x k.castSucc) (x k.succ)) : nodalHatFun hN x i t = 0 := by
  let k' : Fin ((N - 1) + 1) := k.cast (Nat.sub_add_cancel hN).symm
  have hk0 : x (k'.castSucc.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = x k.castSucc :=
    congrArg x (Fin.ext rfl)
  have hk1' : x (k'.succ.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = x k.succ :=
    congrArg x (Fin.ext rfl)
  rw [nodalHatFun_apply]
  refine FreeKnotSpline.hatBasis_eq_zero_of_mem_Icc_of_ne (strictMono_castNodes hN hx) ?_ ?_
    (by rwa [hk0, hk1'])
  · intro h; exact hk2 (by simpa [k', Fin.val_castSucc] using (congrArg Fin.val h).symm)
  · intro h; exact hk1 (Nat.succ.inj (by simpa [k', Fin.val_succ] using (congrArg Fin.val h).symm))

/-- Constant cellwise slope of `nodalHatFun hN x i` on open cell `(x k.castSucc, x k.succ)`. -/
noncomputable def nodalHatSlope {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) (k : Fin N) : ℝ :=
  if k.val = i.val then 1 / meshStep x k
  else if k.val = i.val + 1 then -(1 / meshStep x k) else 0
theorem nodalHatSlope_def {N : ℕ} (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    nodalHatSlope x i = fun k : Fin N ↦ if k.val = i.val then 1 / meshStep x k
      else if k.val = i.val + 1 then -(1 / meshStep x k) else 0 := rfl
@[simp, grind =] theorem nodalHatSlope_apply {N : ℕ} (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) (k : Fin N) : nodalHatSlope x i k = if k.val = i.val then 1 / meshStep x k
      else if k.val = i.val + 1 then -(1 / meshStep x k) else 0 := rfl

/-- Unified `HasDerivAt` formula for `nodalHatFun hN x i` on open cells
`(x k.castSucc, x k.succ)`. -/
theorem hasDerivAt_nodalHatFun_of_mem_Ioo {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) {k : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (x k.castSucc) (x k.succ)) :
    HasDerivAt (nodalHatFun hN x i) (nodalHatSlope x i k) t := by
  rcases k with ⟨kv, hklt⟩; rw [nodalHatSlope_apply]
  by_cases hk1 : kv = i.val
  · subst hk1; rw [ite_eq_left rfl]
    have hg : HasDerivAt (fun y : ℝ ↦ (y - x ⟨i.val, by omega⟩) / meshStep x ⟨i.val, hklt⟩)
        (1 / meshStep x ⟨i.val, hklt⟩) t := by
      simpa [div_eq_mul_inv, one_mul] using
        ((hasDerivAt_id t).sub_const (x ⟨i.val, by omega⟩)).mul_const (meshStep x ⟨i.val, hklt⟩)⁻¹
    exact hg.congr_of_eventuallyEq <| Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
      fun _ hy ↦ nodalHatFun_eq_left_cell hN hx i (Set.Ioo_subset_Icc_self hy)
  · rw [ite_eq_right hk1]
    by_cases hk2 : kv = i.val + 1
    · subst hk2; rw [ite_eq_left rfl]
      have hg : HasDerivAt
          (fun y : ℝ ↦ (x ⟨i.val + 2, by omega⟩ - y) / meshStep x ⟨i.val + 1, hklt⟩)
          (-(1 / meshStep x ⟨i.val + 1, hklt⟩)) t := by
        simpa [div_eq_mul_inv, neg_mul, one_mul] using
          ((hasDerivAt_id t).const_sub (x ⟨i.val + 2, by omega⟩)).mul_const
            (meshStep x ⟨i.val + 1, hklt⟩)⁻¹
      exact hg.congr_of_eventuallyEq <| Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)
        fun _ hy ↦ nodalHatFun_eq_right_cell hN hx i (Set.Ioo_subset_Icc_self hy)
    · rw [ite_eq_right hk2]
      exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq <|
        Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht) fun _ hy ↦
          nodalHatFun_eq_zero_of_cell_ne hN hx hk1 hk2 (Set.Ioo_subset_Icc_self hy)

/-- Derivative formula `deriv (nodalHatFun hN x i) t = nodalHatSlope x i k` on open cells. -/
theorem deriv_nodalHatFun_of_mem_Ioo {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) {k : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (x k.castSucc) (x k.succ)) :
    deriv (nodalHatFun hN x i) t = nodalHatSlope x i k :=
  (hasDerivAt_nodalHatFun_of_mem_Ioo hN hx i ht).deriv

/-- Homogeneous-Dirichlet linear finite element expansion
`∑ i : Fin (N - 1), c i * nodalHatFun hN x i t` over interior hat basis functions. -/
noncomputable def nodalHatExpansion {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (t : ℝ) : ℝ := ∑ i : Fin (N - 1), c i * nodalHatFun hN x i t
theorem nodalHatExpansion_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (c : Fin (N - 1) → ℝ) :
    nodalHatExpansion hN x c = fun t : ℝ ↦ ∑ i : Fin (N - 1), c i * nodalHatFun hN x i t := rfl
@[simp, grind =] theorem nodalHatExpansion_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (t : ℝ) :
    nodalHatExpansion hN x c t = ∑ i : Fin (N - 1), c i * nodalHatFun hN x i t := rfl

/-- Interpolation of interior nodal values `nodalHatExpansion hN x c (x_{j+1}) = c j`. -/
theorem nodalHatExpansion_apply_interiorNode {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (c : Fin (N - 1) → ℝ) (j : Fin (N - 1)) :
    nodalHatExpansion hN x c (x ⟨j.val + 1, by omega⟩) = c j := by
  rw [nodalHatExpansion_apply]; simp [nodalHatFun_apply_interiorNode hN hx]

/-- Homogeneous left boundary value `nodalHatExpansion hN x c 0 = 0` on `[0, 1]`. -/
theorem nodalHatExpansion_zero {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) :
    nodalHatExpansion hN x c 0 = 0 := by
  rw [nodalHatExpansion_apply]; simp [nodalHatFun_zero hN hx]

/-- Homogeneous right boundary value `nodalHatExpansion hN x c 1 = 0` on `[0, 1]`. -/
theorem nodalHatExpansion_one {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) :
    nodalHatExpansion hN x c 1 = 0 := by
  rw [nodalHatExpansion_apply]; simp [nodalHatFun_one hN hx]

/-- Global continuity of `nodalHatExpansion hN x c` on `ℝ` under `StrictMono x`. -/
@[fun_prop] theorem continuous_nodalHatExpansion {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (c : Fin (N - 1) → ℝ) : Continuous (nodalHatExpansion hN x c) := by
  rw [nodalHatExpansion_def]
  have _ := fun i : Fin (N - 1) ↦ continuous_nodalHatFun hN hx i
  fun_prop

/-- Differentiability of `nodalHatExpansion hN x c` on open cells `(x k.castSucc, x k.succ)`. -/
theorem hasDerivAt_nodalHatExpansion_of_mem_Ioo {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (c : Fin (N - 1) → ℝ) {k : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (x k.castSucc) (x k.succ)) :
    HasDerivAt (nodalHatExpansion hN x c) (∑ i : Fin (N - 1), c i * nodalHatSlope x i k) t :=
  HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_nodalHatFun_of_mem_Ioo hN hx i ht).const_mul (c i)

/-- Derivative formula for `nodalHatExpansion hN x c` on open cells. -/
theorem deriv_nodalHatExpansion_of_mem_Ioo {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (c : Fin (N - 1) → ℝ) {k : Fin N} {t : ℝ}
    (ht : t ∈ Set.Ioo (x k.castSucc) (x k.succ)) :
    deriv (nodalHatExpansion hN x c) t = ∑ i : Fin (N - 1), c i * nodalHatSlope x i k :=
  (hasDerivAt_nodalHatExpansion_of_mem_Ioo hN hx c ht).deriv

private lemma nodalHatExpansion_eq_nodalSpline {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (t : ℝ) :
    nodalHatExpansion hN x c t = FreeKnotSpline.nodalSpline
      (fun j : Fin ((N - 1) + 2) ↦ x (j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))))
      (fun j : Fin ((N - 1) + 2) ↦
        if 0 < j.val then if h2 : j.val - 1 < N - 1 then c ⟨j.val - 1, h2⟩ else 0 else 0) t := by
  rw [nodalHatExpansion_apply, FreeKnotSpline.nodalSpline_def]
  let emb : Fin (N - 1) → Fin ((N - 1) + 2) :=
    fun i ↦ ⟨i.val + 1, Nat.lt_succ_of_lt (Nat.add_lt_add_right i.isLt 1)⟩
  have hemb_inj : Function.Injective emb := fun _ _ h ↦ Fin.ext (Nat.succ.inj (congrArg Fin.val h))
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image emb))]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hemb_inj h]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [emb, i.isLt, nodalHatFun_apply]
  · intro j _ hj
    by_cases h1 : 0 < j.val
    · by_cases h2 : j.val - 1 < N - 1
      · exact False.elim (hj (Finset.mem_image.mpr
          ⟨⟨j.val - 1, h2⟩, Finset.mem_univ _, Fin.ext (by dsimp only [emb]; omega)⟩))
      · simp [h1, h2]
    · simp [h1]

/-- Piecewise linearity of `nodalHatExpansion hN x c` on `[0, 1]`. -/
theorem isPLOn_nodalHatExpansion_Icc {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) :
    TauCeti.IsPLOn (nodalHatExpansion hN x c) (Set.Icc 0 1) := by
  have hPL := FreeKnotSpline.isPLOn_nodalSpline (strictMono_castNodes hN hx.strictMono)
    (fun j : Fin ((N - 1) + 2) ↦
      if 0 < j.val then if h2 : j.val - 1 < N - 1 then c ⟨j.val - 1, h2⟩ else 0 else 0)
  have h0 : x ((0 : Fin ((N - 1) + 2)).cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = 0 :=
    (congrArg x (Fin.ext rfl)).trans hx.isIntervalSubdivision.apply_zero
  have hl : x ((Fin.last ((N - 1) + 1)).cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = 1 :=
    (congrArg x (Fin.ext (by simp))).trans hx.isIntervalSubdivision.apply_last
  rw [h0, hl] at hPL
  exact hPL.congr fun t _ ↦ nodalHatExpansion_eq_nodalSpline hN x c t

/-- Every function on `[0, 1]` that vanishes at `0` and `1` and agrees with a continuous affine
map on each cell `[x k.castSucc, x k.succ]` agrees on `[0, 1]` with its interior nodal hat
expansion. -/
theorem eqOn_nodalHatExpansion_of_cellwise_affine {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) {g : ℝ → ℝ} (hg0 : g 0 = 0) (hg1 : g 1 = 0)
    (haff : ∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ, Set.EqOn g A (Set.Icc (x k.castSucc) (x k.succ))) :
    Set.EqOn g (nodalHatExpansion hN x (fun i ↦ g (x ⟨i.val + 1, by omega⟩))) (Set.Icc 0 1) := by
  intro t ht
  rw [← hx.isIntervalSubdivision.iUnion_Icc_castSucc_succ hN, Set.mem_iUnion] at ht
  obtain ⟨k, hk⟩ := ht; obtain ⟨A, hA⟩ := haff k
  let u : Fin ((N - 1) + 2) → ℝ :=
    fun j ↦ g (x (j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))))
  have hu_eq : u = fun j : Fin ((N - 1) + 2) ↦ if 0 < j.val then
      if h2 : j.val - 1 < N - 1 then g (x ⟨j.val - 1 + 1, by omega⟩) else 0 else 0 := by
    ext j; dsimp only [u]; split_ifs with h1 h2
    · exact congrArg g (congrArg x (Fin.ext (by simp; omega)))
    · have hjlast : j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN)) = Fin.last N :=
        Fin.ext (by have := j.isLt; simp only [Fin.val_cast, Fin.val_last]; omega)
      rw [hjlast, hx.isIntervalSubdivision.apply_last, hg1]
    · have hj0 : j.cast (congrArg (· + 1) (Nat.sub_add_cancel hN)) = 0 :=
        Fin.ext (by simp only [Fin.val_cast, Fin.val_zero]; omega)
      rw [hj0, hx.isIntervalSubdivision.apply_zero, hg0]
  rw [nodalHatExpansion_eq_nodalSpline, ← hu_eq]
  let k' : Fin ((N - 1) + 1) := k.cast (Nat.sub_add_cancel hN).symm
  have hk0 : x (k'.castSucc.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = x k.castSucc :=
    congrArg x (Fin.ext rfl)
  have hk1 : x (k'.succ.cast (congrArg (· + 1) (Nat.sub_add_cancel hN))) = x k.succ :=
    congrArg x (Fin.ext rfl)
  rw [FreeKnotSpline.nodalSpline_eq_secantAffineMap (strictMono_castNodes hN hx.strictMono) u
    k' (by rwa [hk0, hk1]), hA hk]
  have hlt : x k.castSucc < x k.succ := hx.apply_castSucc_lt_succ k
  have hne : x k.succ - x k.castSucc ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have ht_line : t = AffineMap.lineMap (x k.castSucc) (x k.succ)
      ((x k.succ - x k.castSucc)⁻¹ * (t - x k.castSucc)) := by
    rw [AffineMap.lineMap_apply_module']; simp only [smul_eq_mul]; field_simp [hne]; ring
  conv_lhs =>
    rw [ht_line, A.apply_lineMap, AffineMap.lineMap_apply_module',
      ← hA ⟨le_rfl, hlt.le⟩, ← hA ⟨hlt.le, le_rfl⟩]
  rw [TauCeti.secantAffineMap_apply]; dsimp only [u]; rw [hk0, hk1]; simp only [smul_eq_mul]; ring

end NodalHatBasis

/-! ### 3. Single-Basis ReLU Representation -/

section BasisReLU

private lemma relu_eq_fks_relu (t : ℝ) : NeuralNetwork.relu t = FreeKnotSpline.relu t := by
  rw [NeuralNetwork.relu_def, FreeKnotSpline.relu_def, max_comm]

/-- Hidden-layer weight column `W_i^{[2]} ∈ ℝ^{3 × 1}` for the `i`-th interior hat basis function,
with entries `1 / h_{i-1}`, `1 / h_{i-1} + 1 / h_i`, and `1 / h_i`. -/
noncomputable def basisW2 {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) : Matrix (Fin 3) (Fin 1) ℝ :=
  let hLeft := meshStep x ⟨i.val, (Nat.lt_succ_of_lt i.isLt).trans_eq (Nat.sub_add_cancel hN)⟩
  let hRight := meshStep x ⟨i.val + 1, (Nat.add_lt_add_right i.isLt 1).trans_eq
    (Nat.sub_add_cancel hN)⟩
  Matrix.of fun r _ ↦ ![1 / hLeft, 1 / hLeft + 1 / hRight, 1 / hRight] r
theorem basisW2_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    basisW2 hN x i = Matrix.of fun r _ ↦ ![1 / meshStep x ⟨i.val, by omega⟩,
      1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩,
      1 / meshStep x ⟨i.val + 1, by omega⟩] r := rfl
@[simp, grind =] theorem basisW2_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) (r : Fin 3) (c : Fin 1) : basisW2 hN x i r c =
      ![1 / meshStep x ⟨i.val, by omega⟩,
        1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩,
        1 / meshStep x ⟨i.val + 1, by omega⟩] r := rfl

/-- Hidden-layer bias vector `b_i^{[2]} ∈ ℝ^3` for the `i`-th interior hat basis function, with
entries `-x_{i-1} / h_{i-1}`, `-x_i (1 / h_{i-1} + 1 / h_i)`, and `-x_{i+1} / h_i`. -/
noncomputable def basisB2 {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) : Fin 3 → ℝ :=
  let hLeft := meshStep x ⟨i.val, (Nat.lt_succ_of_lt i.isLt).trans_eq (Nat.sub_add_cancel hN)⟩
  let hRight := meshStep x ⟨i.val + 1, (Nat.add_lt_add_right i.isLt 1).trans_eq
    (Nat.sub_add_cancel hN)⟩
  ![-x ⟨i.val, by omega⟩ / hLeft, -x ⟨i.val + 1, by omega⟩ * (1 / hLeft + 1 / hRight),
    -x ⟨i.val + 2, by omega⟩ / hRight]
theorem basisB2_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ) (i : Fin (N - 1)) :
    basisB2 hN x i = ![-x ⟨i.val, by omega⟩ / meshStep x ⟨i.val, by omega⟩,
      -x ⟨i.val + 1, by omega⟩ *
        (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩),
      -x ⟨i.val + 2, by omega⟩ / meshStep x ⟨i.val + 1, by omega⟩] := rfl
@[simp, grind =] theorem basisB2_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) (r : Fin 3) : basisB2 hN x i r =
      ![-x ⟨i.val, by omega⟩ / meshStep x ⟨i.val, by omega⟩,
        -x ⟨i.val + 1, by omega⟩ *
          (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩),
        -x ⟨i.val + 2, by omega⟩ / meshStep x ⟨i.val + 1, by omega⟩] r := rfl

/-- Output weight row `W_i^{[3]} = (1, -1, 1) ∈ ℝ^{1 × 3}` for a single hat basis block. -/
def basisW3 : Matrix (Fin 1) (Fin 3) ℝ := Matrix.of fun _ c ↦ ![(1 : ℝ), -1, 1] c
theorem basisW3_def : basisW3 = Matrix.of fun _ c ↦ ![(1 : ℝ), -1, 1] c := rfl
@[simp, grind =] theorem basisW3_apply (r : Fin 1) (c : Fin 3) :
    basisW3 r c = ![(1 : ℝ), -1, 1] c := rfl

private lemma exists_cell_of_mem_partition {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) {t : ℝ} (ht : t ∈ Set.Icc (x 0) (x (Fin.last N))) :
    ∃ k : Fin N, t ∈ Set.Icc (x k.castSucc) (x k.succ) := by
  have hsub : Order.IsIntervalSubdivision x (x 0) (x (Fin.last N)) :=
    Order.isIntervalSubdivision_iff.mpr ⟨hx.monotone, rfl, rfl⟩
  rwa [← hsub.iUnion_Icc_castSucc_succ hN, Set.mem_iUnion] at ht

private lemma nodalHatFun_eq_zero_of_le_left {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) {t : ℝ} (ht : t ≤ x ⟨i.val, by omega⟩) :
    nodalHatFun hN x i t = 0 := by
  by_cases hmem : t ∈ Set.Icc (x 0) (x (Fin.last N))
  · obtain ⟨k, hk⟩ := exists_cell_of_mem_partition hN hx hmem
    by_cases hk1 : k.val = i.val
    · have hkcs : x k.castSucc = x ⟨i.val, by omega⟩ := congrArg x (Fin.ext hk1)
      rw [le_antisymm ht (hkcs ▸ hk.1), nodalHatFun_apply_node hN hx]; simp
    · by_cases hk2 : k.val = i.val + 1
      · have hkcs : x k.castSucc = x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext hk2)
        have hlt : x ⟨i.val, by omega⟩ < x ⟨i.val + 1, by omega⟩ := hx (by simp [Fin.lt_def])
        exact absurd (hlt.trans_le (hkcs ▸ hk.1)) (not_lt.mpr ht)
      · exact nodalHatFun_eq_zero_of_cell_ne hN hx hk1 hk2 hk
  · exact nodalHatFun_eq_zero_of_notMem hN x i hmem

private lemma nodalHatFun_eq_zero_of_right_le {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : StrictMono x) (i : Fin (N - 1)) {t : ℝ} (ht : x ⟨i.val + 2, by omega⟩ ≤ t) :
    nodalHatFun hN x i t = 0 := by
  by_cases hmem : t ∈ Set.Icc (x 0) (x (Fin.last N))
  · obtain ⟨k, hk⟩ := exists_cell_of_mem_partition hN hx hmem
    by_cases hk1 : k.val = i.val
    · have hksc : x k.succ = x ⟨i.val + 1, by omega⟩ := congrArg x (Fin.ext (by simp [hk1]))
      have hlt : x ⟨i.val + 1, by omega⟩ < x ⟨i.val + 2, by omega⟩ := hx (by simp [Fin.lt_def])
      exact absurd ((hksc ▸ hk.2).trans_lt hlt) (not_lt.mpr ht)
    · by_cases hk2 : k.val = i.val + 1
      · have hksc : x k.succ = x ⟨i.val + 2, by omega⟩ := congrArg x (Fin.ext (by simp [hk2]))
        rw [le_antisymm (hksc ▸ hk.2) ht, nodalHatFun_apply_node hN hx]; simp
      · exact nodalHatFun_eq_zero_of_cell_ne hN hx hk1 hk2 hk
  · exact nodalHatFun_eq_zero_of_notMem hN x i hmem

/-- Exact three-ReLU representation of every interior nodal Lagrange hat basis function on `ℝ`
for a strict subdivision `x` of `[0, 1]`. -/
theorem nodalHatFun_eq_relu_sum {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) (t : ℝ) :
    nodalHatFun hN x i t =
      NeuralNetwork.relu ((t - x ⟨i.val, by omega⟩) / meshStep x ⟨i.val, by omega⟩) -
        NeuralNetwork.relu ((t - x ⟨i.val + 1, by omega⟩) *
          (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩)) +
        NeuralNetwork.relu ((t - x ⟨i.val + 2, by omega⟩) / meshStep x ⟨i.val + 1, by omega⟩) := by
  let x₀ := x ⟨i.val, by omega⟩; let x₁ := x ⟨i.val + 1, by omega⟩
  let x₂ := x ⟨i.val + 2, by omega⟩
  let h₀ := meshStep x ⟨i.val, by omega⟩; let h₁ := meshStep x ⟨i.val + 1, by omega⟩
  have hh₀ : 0 < h₀ := meshStep_pos hx _; have hh₁ : 0 < h₁ := meshStep_pos hx _
  have hx₀₁ : x₀ < x₁ := hx.strictMono (by simp [Fin.lt_def])
  have hx₁₂ : x₁ < x₂ := hx.strictMono (by simp [Fin.lt_def])
  have hh₀_def : h₀ = x₁ - x₀ := rfl; have hh₁_def : h₁ = x₂ - x₁ := rfl
  have hsum : 0 < 1 / h₀ + 1 / h₁ := by positivity
  have hh₀_ne : h₀ ≠ 0 := hh₀.ne'; have hh₁_ne : h₁ ≠ 0 := hh₁.ne'
  change nodalHatFun hN x i t = NeuralNetwork.relu ((t - x₀) / h₀) -
    NeuralNetwork.relu ((t - x₁) * (1 / h₀ + 1 / h₁)) + NeuralNetwork.relu ((t - x₂) / h₁)
  rcases le_total t x₀ with ht₀ | ht₀
  · rw [nodalHatFun_eq_zero_of_le_left hN hx.strictMono i ht₀,
      NeuralNetwork.relu_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh₀.le),
      NeuralNetwork.relu_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum.le),
      NeuralNetwork.relu_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh₁.le)]
    ring
  · rcases le_total t x₁ with ht₁ | ht₁
    · rw [nodalHatFun_eq_left_cell hN hx.strictMono i ⟨ht₀, ht₁⟩,
        NeuralNetwork.relu_eq_self_of_nonneg (div_nonneg (by linarith) hh₀.le),
        NeuralNetwork.relu_eq_zero_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum.le),
        NeuralNetwork.relu_eq_zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hh₁.le)]
      change (t - x₀) / h₀ = (t - x₀) / h₀ - 0 + 0; ring
    · rcases le_total t x₂ with ht₂ | ht₂
      · rw [nodalHatFun_eq_right_cell hN hx.strictMono i ⟨ht₁, ht₂⟩,
          NeuralNetwork.relu_eq_self_of_nonneg (div_nonneg (by linarith) hh₀.le),
          NeuralNetwork.relu_eq_self_of_nonneg (mul_nonneg (by linarith) hsum.le),
          NeuralNetwork.relu_eq_zero_of_nonpos
            (div_nonpos_of_nonpos_of_nonneg (by linarith) hh₁.le)]
        change (x₂ - t) / h₁ = (t - x₀) / h₀ - (t - x₁) * (1 / h₀ + 1 / h₁) + 0
        field_simp [hh₀_ne, hh₁_ne]; rw [hh₀_def, hh₁_def]; ring
      · rw [nodalHatFun_eq_zero_of_right_le hN hx.strictMono i ht₂,
          NeuralNetwork.relu_eq_self_of_nonneg (div_nonneg (by linarith) hh₀.le),
          NeuralNetwork.relu_eq_self_of_nonneg (mul_nonneg (by linarith) hsum.le),
          NeuralNetwork.relu_eq_self_of_nonneg (div_nonneg (by linarith) hh₁.le)]
        field_simp [hh₀_ne, hh₁_ne]; rw [hh₀_def, hh₁_def]; ring

/-- Matrix-vector ReLU block representation `W_i^{[3]} σ(W_i^{[2]} t + b_i^{[2]}) = φ_i(t)` on `ℝ`
for a strict subdivision `x` of `[0, 1]`. -/
theorem basisW3_mulVec_relu_eq_nodalHatFun {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (i : Fin (N - 1)) (t : ℝ) :
    (basisW3.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu
      ((basisW2 hN x i).mulVec (fun _ ↦ t) + basisB2 hN x i))) 0 = nodalHatFun hN x i t := by
  rw [nodalHatFun_eq_relu_sum hN hx i t]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Fin.sum_univ_one, Fin.isValue,
    basisW3_apply, basisW2_apply, basisB2_apply, Pi.add_apply, NeuralNetwork.multidimAct_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have e0 : 1 / meshStep x ⟨i.val, by omega⟩ * t +
      -x ⟨i.val, by omega⟩ / meshStep x ⟨i.val, by omega⟩ =
      (t - x ⟨i.val, by omega⟩) / meshStep x ⟨i.val, by omega⟩ := by ring
  have e1 : (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) * t +
      -x ⟨i.val + 1, by omega⟩ *
        (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) =
      (t - x ⟨i.val + 1, by omega⟩) *
        (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) := by ring
  have e2 : 1 / meshStep x ⟨i.val + 1, by omega⟩ * t +
      -x ⟨i.val + 2, by omega⟩ / meshStep x ⟨i.val + 1, by omega⟩ =
      (t - x ⟨i.val + 2, by omega⟩) / meshStep x ⟨i.val + 1, by omega⟩ := by ring
  rw [e0, e1, e2]; ring

end BasisReLU

/-! ### 4. Three-Layer FEM-Mimicking ReLU Network and Parameter Space -/

section MimicNet

/-- Parameters `(W^{[2]}, b^{[2]}, W^{[3]})` of the three-layer ReLU neural network with `1` input
neuron, `3 * (N - 1)` hidden neurons, and `1` output neuron (zero output bias). -/
@[ext]
structure MimicNetParams (N : ℕ) where
  /-- Hidden-layer weight matrix `W^{[2]} ∈ ℝ^{3(N-1) × 1}`. -/
  w2 : Matrix (Fin (3 * (N - 1))) (Fin 1) ℝ
  /-- Hidden-layer bias vector `b^{[2]} ∈ ℝ^{3(N-1)}`. -/
  b2 : Fin (3 * (N - 1)) → ℝ
  /-- Output-layer weight matrix `W^{[3]} ∈ ℝ^{1 × 3(N-1)}`. -/
  w3 : Matrix (Fin 1) (Fin (3 * (N - 1))) ℝ

namespace MimicNetParams

/-- Zero parameter configuration for `MimicNetParams N`. -/
instance instZero (N : ℕ) : Zero (MimicNetParams N) := ⟨⟨0, 0, 0⟩⟩
/-- Componentwise addition on `MimicNetParams N`. -/
instance instAdd (N : ℕ) : Add (MimicNetParams N) :=
  ⟨fun P Q ↦ ⟨P.w2 + Q.w2, P.b2 + Q.b2, P.w3 + Q.w3⟩⟩
/-- Componentwise negation on `MimicNetParams N`. -/
instance instNeg (N : ℕ) : Neg (MimicNetParams N) := ⟨fun P ↦ ⟨-P.w2, -P.b2, -P.w3⟩⟩
/-- Componentwise subtraction on `MimicNetParams N`. -/
instance instSub (N : ℕ) : Sub (MimicNetParams N) :=
  ⟨fun P Q ↦ ⟨P.w2 - Q.w2, P.b2 - Q.b2, P.w3 - Q.w3⟩⟩
/-- Componentwise real scalar multiplication on `MimicNetParams N`. -/
instance instSMulReal (N : ℕ) : SMul ℝ (MimicNetParams N) :=
  ⟨fun r P ↦ ⟨r • P.w2, r • P.b2, r • P.w3⟩⟩

@[simp, grind =] lemma w2_zero (N : ℕ) : (0 : MimicNetParams N).w2 = 0 := rfl
@[simp, grind =] lemma b2_zero (N : ℕ) : (0 : MimicNetParams N).b2 = 0 := rfl
@[simp, grind =] lemma w3_zero (N : ℕ) : (0 : MimicNetParams N).w3 = 0 := rfl
@[simp, grind =] lemma w2_add {N : ℕ} (P Q : MimicNetParams N) : (P + Q).w2 = P.w2 + Q.w2 := rfl
@[simp, grind =] lemma b2_add {N : ℕ} (P Q : MimicNetParams N) : (P + Q).b2 = P.b2 + Q.b2 := rfl
@[simp, grind =] lemma w3_add {N : ℕ} (P Q : MimicNetParams N) : (P + Q).w3 = P.w3 + Q.w3 := rfl
@[simp, grind =] lemma w2_smul {N : ℕ} (r : ℝ) (P : MimicNetParams N) : (r • P).w2 = r • P.w2 := rfl
@[simp, grind =] lemma b2_smul {N : ℕ} (r : ℝ) (P : MimicNetParams N) : (r • P).b2 = r • P.b2 := rfl
@[simp, grind =] lemma w3_smul {N : ℕ} (r : ℝ) (P : MimicNetParams N) : (r • P).w3 = r • P.w3 := rfl

/-- Additive abelian group structure on `MimicNetParams N`. -/
instance instAddCommGroup (N : ℕ) : AddCommGroup (MimicNetParams N) where
  add := (· + ·); zero := 0; neg := Neg.neg; sub := Sub.sub
  nsmul n P := ⟨n • P.w2, n • P.b2, n • P.w3⟩
  zsmul z P := ⟨z • P.w2, z • P.b2, z • P.w3⟩
  add_assoc := by intros; ext <;> exact add_assoc _ _ _
  zero_add := by intros; ext <;> exact zero_add _
  add_zero := by intros; ext <;> exact add_zero _
  neg_add_cancel := by intros; ext <;> exact neg_add_cancel _
  add_comm := by intros; ext <;> exact add_comm _ _
  sub_eq_add_neg := by intros; ext <;> exact sub_eq_add_neg _ _
  nsmul_zero := by intros; ext <;> rfl
  nsmul_succ n P := by ext <;> exact succ_nsmul _ n
  zsmul_zero' := by intros; ext <;> rfl
  zsmul_succ' n P := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n P := by ext <;> exact SubNegMonoid.zsmul_neg' n _

/-- Real vector space structure on `MimicNetParams N`. -/
instance instModuleReal (N : ℕ) : Module ℝ (MimicNetParams N) where
  smul := (· • ·)
  one_smul := by intros; ext <;> simp
  mul_smul := by intros; ext <;> simp [mul_assoc]
  smul_zero := by intros; ext <;> simp
  smul_add := by intros; ext <;> simp [mul_add]
  add_smul := by intros; ext <;> simp [add_mul]
  zero_smul := by intros; ext <;> simp

end MimicNetParams

/-- Canonical `ℝ`-linear equivalence identifying `MimicNetParams N` with the flat
`9 * (N - 1)`-dimensional coordinate space `Fin (9 * (N - 1)) → ℝ`. -/
def mimicNetParamsEquiv (N : ℕ) : MimicNetParams N ≃ₗ[ℝ] (Fin (9 * (N - 1)) → ℝ) :=
  let e : Fin 3 × Fin (3 * (N - 1)) ≃ Fin (9 * (N - 1)) :=
    finProdFinEquiv.trans (finCongr (Nat.mul_assoc 3 3 (N - 1)).symm)
  { toFun := fun P k ↦ ![P.w2 (e.symm k).2 0, P.b2 (e.symm k).2, P.w3 0 (e.symm k).2] (e.symm k).1
    map_add' := by intro P Q; ext k; rcases h : e.symm k with ⟨c, j⟩; fin_cases c <;> simp [h]
    map_smul' := by intro r P; ext k; rcases h : e.symm k with ⟨c, j⟩; fin_cases c <;> simp [h]
    invFun := fun v ↦
      { w2 := Matrix.of fun j _ ↦ v (e (0, j))
        b2 := fun j ↦ v (e (1, j))
        w3 := Matrix.of fun _ j ↦ v (e (2, j)) }
    left_inv := by
      intro P
      exact MimicNetParams.ext (by ext j c; fin_cases c; simp) (by simp)
        (by ext j c; fin_cases j; simp)
    right_inv := by
      intro v; ext k; rw [← e.apply_symm_apply k]
      rcases e.symm k with ⟨c, j⟩; fin_cases c <;> simp }

/-- Finite-dimensionality of `MimicNetParams N` over `ℝ`. -/
instance instFiniteDimensionalMimicNetParams (N : ℕ) : FiniteDimensional ℝ (MimicNetParams N) :=
  Module.Finite.equiv (mimicNetParamsEquiv N).symm

/-- The parameter space `MimicNetParams N` has exact real dimension `9 * (N - 1)`. -/
theorem finrank_mimicNetParams (N : ℕ) : Module.finrank ℝ (MimicNetParams N) = 9 * (N - 1) := by
  rw [(mimicNetParamsEquiv N).finrank_eq, Module.finrank_fin_fun]

/-- Scalar function `F(t) = (W^{[3]} σ(W^{[2]} t + b^{[2]}))_0` realized by `MimicNetParams N`. -/
def evalMimicNet {N : ℕ} (P : MimicNetParams N) (t : ℝ) : ℝ :=
  (P.w3.mulVec (NeuralNetwork.multidimAct NeuralNetwork.relu (P.w2.mulVec (fun _ ↦ t) + P.b2))) 0
theorem evalMimicNet_def {N : ℕ} (P : MimicNetParams N) :
    evalMimicNet P = fun t : ℝ ↦ (P.w3.mulVec
      (NeuralNetwork.multidimAct NeuralNetwork.relu (P.w2.mulVec (fun _ ↦ t) + P.b2))) 0 := rfl
@[simp, grind =] theorem evalMimicNet_apply {N : ℕ} (P : MimicNetParams N) (t : ℝ) :
    evalMimicNet P t = (P.w3.mulVec
      (NeuralNetwork.multidimAct NeuralNetwork.relu (P.w2.mulVec (fun _ ↦ t) + P.b2))) 0 := rfl

namespace MimicNetParams

/-- Bundled `NeuralNetwork.ANN` representation of `P : MimicNetParams N`, with input dimension `1`,
hidden width `3 * (N - 1)`, output dimension `1`, and depth `2`. -/
def toANN {N : ℕ} (P : MimicNetParams N) : NeuralNetwork.ANN :=
  ⟨1, 1, NeuralNetwork.ANNChain.cons ⟨P.w2, P.b2⟩ (NeuralNetwork.ANNChain.single ⟨P.w3, 0⟩)⟩
theorem toANN_def {N : ℕ} (P : MimicNetParams N) : P.toANN =
    ⟨1, 1, NeuralNetwork.ANNChain.cons ⟨P.w2, P.b2⟩
      (NeuralNetwork.ANNChain.single ⟨P.w3, 0⟩)⟩ := rfl
@[simp, grind =] lemma inDim_toANN {N : ℕ} (P : MimicNetParams N) : P.toANN.inDim = 1 := rfl
@[simp, grind =] lemma outDim_toANN {N : ℕ} (P : MimicNetParams N) : P.toANN.outDim = 1 := rfl
@[simp, grind =] lemma length_toANN {N : ℕ} (P : MimicNetParams N) : P.toANN.length = 2 := rfl
@[simp, grind =] lemma hiddenLength_toANN {N : ℕ} (P : MimicNetParams N) :
    P.toANN.hiddenLength = 1 := rfl
@[simp, grind =] lemma dims_toANN {N : ℕ} (P : MimicNetParams N) :
    P.toANN.dims = [1, 3 * (N - 1), 1] := rfl
@[simp, grind =] lemma dimAt_toANN_one {N : ℕ} (P : MimicNetParams N) :
    P.toANN.dimAt 1 = 3 * (N - 1) := rfl

/-- Nonzero input dimension instance for `P.toANN`. -/
instance instNeZeroInDimToANN {N : ℕ} (P : MimicNetParams N) : NeZero P.toANN.inDim := ⟨by simp⟩
/-- Nonzero output dimension instance for `P.toANN`. -/
instance instNeZeroOutDimToANN {N : ℕ} (P : MimicNetParams N) : NeZero P.toANN.outDim := ⟨by simp⟩

/-- `P.toANN` has strictly positive layer dimensions if and only if `2 ≤ N`. -/
theorem hasPosDims_toANN_iff {N : ℕ} (P : MimicNetParams N) : P.toANN.HasPosDims ↔ 2 ≤ N := by
  rw [NeuralNetwork.ANN.hasPosDims_def, dims_toANN]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  exact ⟨fun h ↦ by have := h (3 * (N - 1)) (Or.inr (Or.inl rfl)); omega,
    by rintro hN2 d (rfl | rfl | rfl) <;> omega⟩

/-- Evaluating `P.toANN.realize NeuralNetwork.relu` at `fun _ ↦ t` agrees with
`evalMimicNet P t`. -/
theorem realize_toANN {N : ℕ} (P : MimicNetParams N) (t : ℝ) :
    (P.toANN.realize NeuralNetwork.relu (fun _ ↦ t)) 0 = evalMimicNet P t := by
  simp [toANN_def, evalMimicNet_apply, NeuralNetwork.AffineLayer.eval_def]; rfl

end MimicNetParams

end MimicNet

/-! ### 5. Stacked Basis Realization and Positive-Homogeneity Non-Uniqueness -/

section StackedRealization

/-- Block-to-neuron index equivalence `Fin (N - 1) × Fin 3 ≃ Fin (3 * (N - 1))`. -/
def hiddenBlockEquiv (N : ℕ) : Fin (N - 1) × Fin 3 ≃ Fin (3 * (N - 1)) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm (N - 1) 3))
theorem hiddenBlockEquiv_def (N : ℕ) :
    hiddenBlockEquiv N = finProdFinEquiv.trans (finCongr (Nat.mul_comm (N - 1) 3)) := rfl

/-- Stacked network parameters `(W^{[2]}, b^{[2]}, W^{[3]})` realizing `nodalHatExpansion hN x c`
by stacking `(basisW2, basisB2)` and scaling block `i` of `basisW3` by `c i`. -/
noncomputable def mimicParamsOfCoeffs {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) : MimicNetParams N where
  w2 := Matrix.of fun k col ↦
    basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col
  b2 := fun k ↦ basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2
  w3 := Matrix.of fun row k ↦
    c ((hiddenBlockEquiv N).symm k).1 * basisW3 row ((hiddenBlockEquiv N).symm k).2
theorem mimicParamsOfCoeffs_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) : mimicParamsOfCoeffs hN x c =
      { w2 := Matrix.of fun k col ↦
          basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col
        b2 := fun k ↦ basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2
        w3 := Matrix.of fun row k ↦
          c ((hiddenBlockEquiv N).symm k).1 * basisW3 row ((hiddenBlockEquiv N).symm k).2 } := rfl
@[simp, grind =] theorem w2_mimicParamsOfCoeffs {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (k : Fin (3 * (N - 1))) (col : Fin 1) :
    (mimicParamsOfCoeffs hN x c).w2 k col =
      basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col := rfl
@[simp, grind =] theorem b2_mimicParamsOfCoeffs {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (k : Fin (3 * (N - 1))) :
    (mimicParamsOfCoeffs hN x c).b2 k =
      basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 := rfl
@[simp, grind =] theorem w3_mimicParamsOfCoeffs {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) (row : Fin 1) (k : Fin (3 * (N - 1))) :
    (mimicParamsOfCoeffs hN x c).w3 row k =
      c ((hiddenBlockEquiv N).symm k).1 * basisW3 row ((hiddenBlockEquiv N).symm k).2 := rfl

/-- Exact finite-element reproduction: `evalMimicNet (mimicParamsOfCoeffs hN x c)` equals
`nodalHatExpansion hN x c` everywhere on `ℝ` for any strict subdivision `x` of `[0, 1]`. -/
theorem evalMimicNet_mimicParamsOfCoeffs {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (c : Fin (N - 1) → ℝ) (t : ℝ) :
    evalMimicNet (mimicParamsOfCoeffs hN x c) t = nodalHatExpansion hN x c t := by
  rw [evalMimicNet_apply, nodalHatExpansion_apply]
  simp only [Matrix.mulVec, dotProduct]
  rw [← (hiddenBlockEquiv N).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hinner := basisW3_mulVec_relu_eq_nodalHatFun hN hx i t
  simp only [Matrix.mulVec, dotProduct] at hinner
  rw [← hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, w3_mimicParamsOfCoeffs,
    w2_mimicParamsOfCoeffs, b2_mimicParamsOfCoeffs, Equiv.symm_apply_apply, Pi.add_apply,
    NeuralNetwork.multidimAct_apply, mul_assoc]

/-- Positive-homogeneity parameter rescaling `(α W^{[2]}, α b^{[2]}, α⁻¹ W^{[3]})`. -/
noncomputable def rescaleMimicParams {N : ℕ} (α : ℝ) (P : MimicNetParams N) : MimicNetParams N :=
  { w2 := α • P.w2, b2 := α • P.b2, w3 := α⁻¹ • P.w3 }
theorem rescaleMimicParams_def {N : ℕ} (α : ℝ) (P : MimicNetParams N) :
    rescaleMimicParams α P = { w2 := α • P.w2, b2 := α • P.b2, w3 := α⁻¹ • P.w3 } := rfl
@[simp, grind =] theorem w2_rescaleMimicParams {N : ℕ} (α : ℝ) (P : MimicNetParams N) :
    (rescaleMimicParams α P).w2 = α • P.w2 := rfl
@[simp, grind =] theorem b2_rescaleMimicParams {N : ℕ} (α : ℝ) (P : MimicNetParams N) :
    (rescaleMimicParams α P).b2 = α • P.b2 := rfl
@[simp, grind =] theorem w3_rescaleMimicParams {N : ℕ} (α : ℝ) (P : MimicNetParams N) :
    (rescaleMimicParams α P).w3 = α⁻¹ • P.w3 := rfl

/-- For `0 < α`, rescaling `(W^{[2]}, b^{[2]})` by `α` and `W^{[3]}` by `α⁻¹` leaves `evalMimicNet`
invariant at every `t : ℝ`. -/
theorem evalMimicNet_rescaleMimicParams {N : ℕ} {α : ℝ} (hα : 0 < α)
    (P : MimicNetParams N) (t : ℝ) :
    evalMimicNet (rescaleMimicParams α P) t = evalMimicNet P t := by
  simp only [evalMimicNet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    w3_rescaleMimicParams, w2_rescaleMimicParams, b2_rescaleMimicParams, Matrix.smul_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, NeuralNetwork.multidimAct_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show α * P.w2 k 0 * t + α * P.b2 k = α * (P.w2 k 0 * t + P.b2 k) by ring,
    NeuralNetwork.relu_mul_of_nonneg hα.le]
  have hα_ne : α ≠ 0 := hα.ne'; field_simp [hα_ne]

/-- For `2 ≤ N`, `α ≠ 1`, and any strict subdivision `x` of `[0, 1]`, rescaling
`mimicParamsOfCoeffs` by `α` yields a strictly distinct parameter tuple. -/
theorem rescaleMimicParams_mimicParamsOfCoeffs_ne {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    (c : Fin (N - 1) → ℝ) {α : ℝ} (hα1 : α ≠ 1) :
    rescaleMimicParams α (mimicParamsOfCoeffs (Nat.zero_lt_of_lt hN2) x c) ≠
      mimicParamsOfCoeffs (Nat.zero_lt_of_lt hN2) x c := by
  intro heq
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  have hentry := congrArg (fun Q : MimicNetParams N ↦ Q.w2 (hiddenBlockEquiv N (i0, 0)) 0) heq
  simp only [w2_rescaleMimicParams, Matrix.smul_apply, smul_eq_mul, w2_mimicParamsOfCoeffs,
    Equiv.symm_apply_apply, basisW2_apply, Fin.isValue, Matrix.cons_val_zero] at hentry
  exact hα1 (mul_right_cancel₀ (one_div_ne_zero (meshStep_ne_zero hx _))
    (hentry.trans (one_mul _).symm))

/-- Non-uniqueness of optimal network parameters: for `2 ≤ N`, `0 < α`, and `α ≠ 1`, the rescaled
parameters differ from `mimicParamsOfCoeffs` while realizing the same finite-element function. -/
theorem exists_ne_mimicParams_eq_nodalHatExpansion {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    (c : Fin (N - 1) → ℝ) {α : ℝ} (hα : 0 < α) (hα1 : α ≠ 1) :
    let hN := Nat.zero_lt_of_lt hN2
    rescaleMimicParams α (mimicParamsOfCoeffs hN x c) ≠ mimicParamsOfCoeffs hN x c ∧
      ∀ t : ℝ, evalMimicNet (rescaleMimicParams α (mimicParamsOfCoeffs hN x c)) t =
        nodalHatExpansion hN x c t :=
  ⟨rescaleMimicParams_mimicParamsOfCoeffs_ne hN2 hx c hα1, fun t ↦
    (evalMimicNet_rescaleMimicParams hα _ t).trans
      (evalMimicNet_mimicParamsOfCoeffs (Nat.zero_lt_of_lt hN2) hx c t)⟩

end StackedRealization

/-! ### 6. Free-Breakpoint Sum Expansion, Piecewise Linearity, and Boundary Behavior -/

section FreeBreakpoints

/-- Scalar sum expansion `F(t) = ∑_{k=1}^{3(N-1)} w^3_k σ(w^2_k t + b^2_k)` of `evalMimicNet`. -/
theorem evalMimicNet_eq_sum {N : ℕ} (P : MimicNetParams N) (t : ℝ) : evalMimicNet P t =
    ∑ k : Fin (3 * (N - 1)), P.w3 0 k * NeuralNetwork.relu (P.w2 k 0 * t + P.b2 k) := by
  simp only [evalMimicNet_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Pi.add_apply,
    NeuralNetwork.multidimAct_apply]

/-- Global continuity of `evalMimicNet P` on `ℝ` for arbitrary weights and biases. -/
@[fun_prop] theorem continuous_evalMimicNet {N : ℕ} (P : MimicNetParams N) :
    Continuous (evalMimicNet P) := by
  rw [show evalMimicNet P = fun t : ℝ ↦
      ∑ k : Fin (3 * (N - 1)), P.w3 0 k * NeuralNetwork.relu (P.w2 k 0 * t + P.b2 k) from
    funext (evalMimicNet_eq_sum P)]
  have _ := NeuralNetwork.continuous_relu; fun_prop

/-- Every `evalMimicNet P` belongs to `FreeKnotSpline.rawShallowReLUNetworkSpace (3 * (N - 1))`. -/
theorem evalMimicNet_mem_rawShallowReLUNetworkSpace {N : ℕ} (P : MimicNetParams N) :
    evalMimicNet P ∈ FreeKnotSpline.rawShallowReLUNetworkSpace (3 * (N - 1)) := by
  rw [FreeKnotSpline.mem_rawShallowReLUNetworkSpace_iff]
  refine ⟨0, fun k ↦ P.w3 0 k, fun k ↦ P.w2 k 0, fun k ↦ -P.b2 k, ?_⟩
  ext t; rw [evalMimicNet_eq_sum, zero_add]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [relu_eq_fks_relu, sub_neg_eq_add]

/-- Every `evalMimicNet P` is piecewise linear (`TauCeti.IsPLOn`) on any `[a, b]`. -/
theorem isPLOn_evalMimicNet_Icc {N : ℕ} (P : MimicNetParams N) (a b : ℝ) :
    TauCeti.IsPLOn (evalMimicNet P) (Set.Icc a b) := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact (FreeKnotSpline.isPLOn_Icc_iff_exists_shallowReLUNetworkSpace hab).mpr
      ⟨3 * (N - 1), FreeKnotSpline.rawShallowReLUNetworkSpace_subset_shallowReLUNetworkSpace hab
        (evalMimicNet_mem_rawShallowReLUNetworkSpace P)⟩
  · refine (TauCeti.isPLOn_continuousAffineMap
      (ContinuousAffineMap.const ℝ ℝ (evalMimicNet P a)) (Set.Icc a a)).congr fun t ht ↦ ?_
    rw [Set.Icc_self, Set.mem_singleton_iff] at ht; simp [ht]
  · rw [Set.Icc_eq_empty hba.not_ge]
    exact (TauCeti.isPLOn_continuousAffineMap (ContinuousAffineMap.const ℝ ℝ 0) ∅).congr
      fun _ h ↦ h.elim

/-- If every `P.w2 k 0 > 0` and every breakpoint `-P.b2 k / P.w2 k 0 ≥ 0`, then
`evalMimicNet P 0 = 0`. -/
theorem evalMimicNet_zero_eq_zero_of_nonneg_breakpoints {N : ℕ} {P : MimicNetParams N}
    (hw : ∀ k : Fin (3 * (N - 1)), 0 < P.w2 k 0)
    (hb : ∀ k : Fin (3 * (N - 1)), 0 ≤ -P.b2 k / P.w2 k 0) : evalMimicNet P 0 = 0 := by
  rw [evalMimicNet_eq_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hmul := mul_nonneg (hb k) (hw k).le
  rw [div_mul_cancel₀ _ (hw k).ne'] at hmul
  rw [mul_zero, zero_add, NeuralNetwork.relu_eq_zero_of_nonpos (neg_nonneg.mp hmul), mul_zero]

/-- If every `P.w2 k 0 > 0` and every breakpoint `-P.b2 k / P.w2 k 0 > 0`, then
`evalMimicNet P 0 = 0`. -/
theorem evalMimicNet_zero_eq_zero_of_pos_breakpoints {N : ℕ} {P : MimicNetParams N}
    (hw : ∀ k : Fin (3 * (N - 1)), 0 < P.w2 k 0)
    (hb : ∀ k : Fin (3 * (N - 1)), 0 < -P.b2 k / P.w2 k 0) : evalMimicNet P 0 = 0 :=
  evalMimicNet_zero_eq_zero_of_nonneg_breakpoints hw fun k ↦ (hb k).le

/-- Evaluation at `t = 1`: `evalMimicNet P 1 = ∑ k, P.w3 0 k * σ(P.w2 k 0 + P.b2 k)`. -/
theorem evalMimicNet_one_eq_sum {N : ℕ} (P : MimicNetParams N) : evalMimicNet P 1 =
    ∑ k : Fin (3 * (N - 1)), P.w3 0 k * NeuralNetwork.relu (P.w2 k 0 + P.b2 k) := by
  simpa [mul_one] using evalMimicNet_eq_sum P 1

end FreeBreakpoints

/-! ### 7. Fixed-Hidden-Layer Network, Function Space Characterization, and Limit Solution -/

section FixedHidden

/-- Linear equivalence flattening free output weights `Fin (N - 1) → Fin 3 → ℝ` into
`Fin (3 * (N - 1)) → ℝ`. -/
def fixedHiddenWeightEquiv (N : ℕ) : (Fin (N - 1) → Fin 3 → ℝ) ≃ₗ[ℝ] (Fin (3 * (N - 1)) → ℝ) where
  toFun w k := w ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2
  map_add' _ _ := rfl; map_smul' _ _ := rfl
  invFun v i r := v (hiddenBlockEquiv N (i, r))
  left_inv w := by ext i r; simp
  right_inv v := by ext k; simp

/-- Exact real dimension `3 * (N - 1)` of the free output-layer weight space when `W^{[2]}` and
`b^{[2]}` are fixed. -/
theorem finrank_fixedHiddenWeights (N : ℕ) :
    Module.finrank ℝ (Fin (N - 1) → Fin 3 → ℝ) = 3 * (N - 1) := by
  rw [(fixedHiddenWeightEquiv N).finrank_eq, Module.finrank_fin_fun]

/-- Network parameters obtained by fixing `(W^{[2]}, b^{[2]})` to the stacked hat-basis blocks on
`x` and retaining `3 * (N - 1)` free output weights `w : Fin (N - 1) → Fin 3 → ℝ`. -/
noncomputable def fixedHiddenParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) : MimicNetParams N where
  w2 := Matrix.of fun k col ↦
    basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col
  b2 := fun k ↦ basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2
  w3 := Matrix.of fun _ k ↦ w ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2
theorem fixedHiddenParams_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) : fixedHiddenParams hN x w =
      { w2 := Matrix.of fun k col ↦
          basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col
        b2 := fun k ↦ basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2
        w3 := Matrix.of fun _ k ↦
          w ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 } := rfl
@[simp, grind =] theorem w2_fixedHiddenParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) (k : Fin (3 * (N - 1))) (col : Fin 1) :
    (fixedHiddenParams hN x w).w2 k col =
      basisW2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 col := rfl
@[simp, grind =] theorem b2_fixedHiddenParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) (k : Fin (3 * (N - 1))) :
    (fixedHiddenParams hN x w).b2 k =
      basisB2 hN x ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 := rfl
@[simp, grind =] theorem w3_fixedHiddenParams {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) (row : Fin 1) (k : Fin (3 * (N - 1))) :
    (fixedHiddenParams hN x w).w3 row k =
      w ((hiddenBlockEquiv N).symm k).1 ((hiddenBlockEquiv N).symm k).2 := rfl

/-- Specializing `fixedHiddenParams` to `w i r = c i * basisW3 0 r` recovers
`mimicParamsOfCoeffs`. -/
theorem fixedHiddenParams_eq_mimicParamsOfCoeffs {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (c : Fin (N - 1) → ℝ) :
    fixedHiddenParams hN x (fun i r ↦ c i * basisW3 0 r) = mimicParamsOfCoeffs hN x c :=
  MimicNetParams.ext rfl rfl (by ext row k; fin_cases row; rfl)

/-- Evaluation of the fixed-hidden-layer ReLU network parameterized by `w`. -/
noncomputable def evalFixedHiddenNet {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) (t : ℝ) : ℝ := evalMimicNet (fixedHiddenParams hN x w) t
theorem evalFixedHiddenNet_def {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) :
    evalFixedHiddenNet hN x w = fun t : ℝ ↦ evalMimicNet (fixedHiddenParams hN x w) t := rfl
@[simp, grind =] theorem evalFixedHiddenNet_apply {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) (t : ℝ) :
    evalFixedHiddenNet hN x w t = evalMimicNet (fixedHiddenParams hN x w) t := rfl

/-- Explicit grouped three-term sum expansion of `evalFixedHiddenNet`. -/
theorem evalFixedHiddenNet_eq_sum {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) (t : ℝ) :
    evalFixedHiddenNet hN x w t = ∑ i : Fin (N - 1),
      (w i 0 * NeuralNetwork.relu ((t - x ⟨i.val, by omega⟩) / meshStep x ⟨i.val, by omega⟩) +
        w i 1 * NeuralNetwork.relu ((t - x ⟨i.val + 1, by omega⟩) *
          (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩)) +
        w i 2 * NeuralNetwork.relu
          ((t - x ⟨i.val + 2, by omega⟩) / meshStep x ⟨i.val + 1, by omega⟩)) := by
  rw [evalFixedHiddenNet_apply, evalMimicNet_eq_sum, ← (hiddenBlockEquiv N).sum_comp,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [w3_fixedHiddenParams, w2_fixedHiddenParams, b2_fixedHiddenParams,
    Equiv.symm_apply_apply, basisW2_apply, basisB2_apply, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  congr 2; · congr 2; ring
  · congr 2; ring
  · congr 2; ring

/-- Additivity of `evalFixedHiddenNet` in the output weights `w`. -/
theorem evalFixedHiddenNet_add {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w₁ w₂ : Fin (N - 1) → Fin 3 → ℝ) (t : ℝ) :
    evalFixedHiddenNet hN x (w₁ + w₂) t =
      evalFixedHiddenNet hN x w₁ t + evalFixedHiddenNet hN x w₂ t := by
  rw [evalFixedHiddenNet_eq_sum, evalFixedHiddenNet_eq_sum, evalFixedHiddenNet_eq_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.add_apply]; ring

/-- Scalar homogeneity of `evalFixedHiddenNet` in the output weights `w`. -/
theorem evalFixedHiddenNet_smul {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (r : ℝ) (w : Fin (N - 1) → Fin 3 → ℝ) (t : ℝ) :
    evalFixedHiddenNet hN x (r • w) t = r * evalFixedHiddenNet hN x w t := by
  rw [evalFixedHiddenNet_eq_sum, evalFixedHiddenNet_eq_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- Global continuity of `evalFixedHiddenNet hN x w` on `ℝ`. -/
@[fun_prop] theorem continuous_evalFixedHiddenNet {N : ℕ} (hN : 0 < N) (x : Fin (N + 1) → ℝ)
    (w : Fin (N - 1) → Fin 3 → ℝ) : Continuous (evalFixedHiddenNet hN x w) :=
  continuous_evalMimicNet (fixedHiddenParams hN x w)

/-- Strong left boundary condition: `evalFixedHiddenNet hN x w 0 = 0` for all `w`. -/
theorem evalFixedHiddenNet_zero {N : ℕ} (hN : 0 < N) {x : Fin (N + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x 0 1) (w : Fin (N - 1) → Fin 3 → ℝ) :
    evalFixedHiddenNet hN x w 0 = 0 := by
  rw [evalFixedHiddenNet_eq_sum]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hh₀ : 0 < meshStep x ⟨i.val, by omega⟩ := meshStep_pos hx _
  have hh₁ : 0 < meshStep x ⟨i.val + 1, by omega⟩ := meshStep_pos hx _
  have hx₀ : 0 ≤ x ⟨i.val, by omega⟩ := (hx.isIntervalSubdivision.mem_Icc _).1
  have hx₁ : 0 ≤ x ⟨i.val + 1, by omega⟩ := (hx.isIntervalSubdivision.mem_Icc _).1
  have hx₂ : 0 ≤ x ⟨i.val + 2, by omega⟩ := (hx.isIntervalSubdivision.mem_Icc _).1
  have hsum_pos : 0 < 1 / meshStep x ⟨i.val, by omega⟩ +
      1 / meshStep x ⟨i.val + 1, by omega⟩ := by positivity
  rw [NeuralNetwork.relu_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh₀.le),
    NeuralNetwork.relu_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hsum_pos.le),
    NeuralNetwork.relu_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hh₁.le)]
  ring

private noncomputable def nodeReluAffinePiece {N : ℕ} (x : Fin (N + 1) → ℝ)
    (m : Fin (N + 1)) (α : ℝ) (k : Fin N) : ℝ →ᴬ[ℝ] ℝ :=
  if m ≤ k.castSucc then α • (ContinuousAffineMap.id ℝ ℝ - ContinuousAffineMap.const ℝ ℝ (x m))
  else ContinuousAffineMap.const ℝ ℝ 0

private lemma eqOn_nodeReluAffinePiece {N : ℕ} {x : Fin (N + 1) → ℝ} (hx : Monotone x)
    (m : Fin (N + 1)) {α : ℝ} (hα : 0 ≤ α) (k : Fin N) :
    Set.EqOn (fun t : ℝ ↦ NeuralNetwork.relu ((t - x m) * α))
      (nodeReluAffinePiece x m α k) (Set.Icc (x k.castSucc) (x k.succ)) := by
  intro t ht; dsimp only [nodeReluAffinePiece]
  by_cases hmk : m ≤ k.castSucc
  · rw [ite_eq_left hmk, NeuralNetwork.relu_eq_self_of_nonneg
      (mul_nonneg (sub_nonneg.mpr ((hx hmk).trans ht.1)) hα)]; simp [mul_comm]
  · rw [ite_eq_right hmk]
    have hkm : k.succ ≤ m := Fin.le_iff_val_le_val.mpr (by
      rw [Fin.le_iff_val_le_val, Fin.val_castSucc] at hmk; rw [Fin.val_succ]; omega)
    rw [NeuralNetwork.relu_eq_zero_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (ht.2.trans (hx hkm))) hα)]; simp

private lemma continuousAffineMap_sum_apply {ι : Type*} (s : Finset ι)
    (f : ι → (ℝ →ᴬ[ℝ] ℝ)) (t : ℝ) : (∑ i ∈ s, f i) t = ∑ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Regardless of `w`, `evalFixedHiddenNet hN x w` agrees with a continuous affine map on every
closed subinterval `[x k.castSucc, x k.succ]` of `x`. -/
theorem exists_continuousAffineMap_eqOn_evalFixedHiddenNet {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    (w : Fin (N - 1) → Fin 3 → ℝ) (k : Fin N) :
    ∃ A : ℝ →ᴬ[ℝ] ℝ,
      Set.EqOn (evalFixedHiddenNet hN x w) A (Set.Icc (x k.castSucc) (x k.succ)) := by
  refine ⟨∑ i : Fin (N - 1),
    (w i 0 • nodeReluAffinePiece x ⟨i.val, by omega⟩ (1 / meshStep x ⟨i.val, by omega⟩) k +
      w i 1 • nodeReluAffinePiece x ⟨i.val + 1, by omega⟩
        (1 / meshStep x ⟨i.val, by omega⟩ + 1 / meshStep x ⟨i.val + 1, by omega⟩) k +
      w i 2 • nodeReluAffinePiece x ⟨i.val + 2, by omega⟩
        (1 / meshStep x ⟨i.val + 1, by omega⟩) k), fun t ht ↦ ?_⟩
  rw [evalFixedHiddenNet_eq_sum, continuousAffineMap_sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hh₀ : 0 < meshStep x ⟨i.val, by omega⟩ := meshStep_pos hx _
  have hh₁ : 0 < meshStep x ⟨i.val + 1, by omega⟩ := meshStep_pos hx _
  have h1 := eqOn_nodeReluAffinePiece hx.strictMono.monotone ⟨i.val, by omega⟩
    (by positivity : 0 ≤ 1 / meshStep x ⟨i.val, by omega⟩) k ht
  have h2 := eqOn_nodeReluAffinePiece hx.strictMono.monotone ⟨i.val + 1, by omega⟩
    (by positivity : 0 ≤ 1 / meshStep x ⟨i.val, by omega⟩ +
      1 / meshStep x ⟨i.val + 1, by omega⟩) k ht
  have h3 := eqOn_nodeReluAffinePiece hx.strictMono.monotone ⟨i.val + 2, by omega⟩
    (by positivity : 0 ≤ 1 / meshStep x ⟨i.val + 1, by omega⟩) k ht
  simp only [ContinuousAffineMap.add_apply, ContinuousAffineMap.smul_apply, smul_eq_mul]
  rw [← h1, ← h2, ← h3]; simp only [div_eq_mul_inv, one_mul]

/-- Regardless of `w`, `evalFixedHiddenNet hN x w` is piecewise affine on `[0, 1]`. -/
theorem isPiecewiseAffineOn_evalFixedHiddenNet_Icc {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    (w : Fin (N - 1) → Fin 3 → ℝ) :
    TauCeti.IsPiecewiseAffineOn (evalFixedHiddenNet hN x w) (Set.Icc 0 1) := by
  choose A hA using exists_continuousAffineMap_eqOn_evalFixedHiddenNet hN hx w
  refine TauCeti.isPiecewiseAffineOn_of_finite
    (C := fun k : Fin N ↦ Set.Icc (x k.castSucc) (x k.succ)) (A := A)
    (fun k ↦ TauCeti.isConvexPolyhedron_Icc _ _) ?_
    (fun k ↦ (hA k).mono Set.inter_subset_right)
  rw [hx.isIntervalSubdivision.iUnion_Icc_castSucc_succ hN]

/-- Regardless of `w`, `evalFixedHiddenNet hN x w` is piecewise linear (`TauCeti.IsPLOn`) on
`[0, 1]`. -/
theorem isPLOn_evalFixedHiddenNet_Icc {N : ℕ} (hN : 0 < N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1)
    (w : Fin (N - 1) → Fin 3 → ℝ) : TauCeti.IsPLOn (evalFixedHiddenNet hN x w) (Set.Icc 0 1) :=
  (isPiecewiseAffineOn_evalFixedHiddenNet_Icc hN hx w).isPLOn

/-- Output weights realizing `G(t) = t` on `[0, 1]` for `2 ≤ N`: entry `(0, 0)` equals
`meshStep x 0`, and all remaining `3 * (N - 1) - 1` entries equal `0`. -/
def limitFixedWeights {N : ℕ} (hN2 : 2 ≤ N) (x : Fin (N + 1) → ℝ) : Fin (N - 1) → Fin 3 → ℝ :=
  fun i r ↦ if i.val = 0 ∧ r.val = 0 then meshStep x ⟨0, Nat.zero_lt_of_lt hN2⟩ else 0
theorem limitFixedWeights_def {N : ℕ} (hN2 : 2 ≤ N) (x : Fin (N + 1) → ℝ) : limitFixedWeights hN2 x
    = fun i r ↦ if i.val = 0 ∧ r.val = 0 then meshStep x ⟨0, Nat.zero_lt_of_lt hN2⟩ else 0 := rfl
@[simp, grind =] theorem limitFixedWeights_apply {N : ℕ} (hN2 : 2 ≤ N) (x : Fin (N + 1) → ℝ)
    (i : Fin (N - 1)) (r : Fin 3) : limitFixedWeights hN2 x i r =
      if i.val = 0 ∧ r.val = 0 then meshStep x ⟨0, Nat.zero_lt_of_lt hN2⟩ else 0 := rfl

/-- Global identity `evalFixedHiddenNet _ x (limitFixedWeights hN2 x) t = σ(t)` on `ℝ`. -/
theorem evalFixedHiddenNet_limitFixedWeights {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) (t : ℝ) :
    evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x (limitFixedWeights hN2 x) t =
      NeuralNetwork.relu t := by
  let i0 : Fin (N - 1) := ⟨0, by omega⟩
  rw [evalFixedHiddenNet_eq_sum, Finset.sum_eq_single i0]
  · simp only [limitFixedWeights_apply, i0, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    have hx1 : 0 < x ⟨1, by omega⟩ :=
      hx.isIntervalSubdivision.apply_zero ▸ hx.strictMono (by simp [Fin.lt_def])
    rw [hx.isIntervalSubdivision.apply_zero, sub_zero, sub_zero, div_eq_mul_inv, mul_comm t,
      NeuralNetwork.relu_mul_of_nonneg (inv_nonneg.mpr hx1.le), ← mul_assoc,
      mul_inv_cancel₀ hx1.ne', one_mul]
  · intro i _ hi
    have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
    simp [limitFixedWeights_apply, hi0]
  · intro hi0; exact absurd (Finset.mem_univ i0) hi0

/-- Exact representation of `G(t) = t` on `[0, 1]` by the fixed-hidden-layer network (`2 ≤ N`). -/
theorem evalFixedHiddenNet_limitFixedWeights_of_mem_Icc {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x (limitFixedWeights hN2 x) t = t := by
  rw [evalFixedHiddenNet_limitFixedWeights hN2 hx t]
  exact NeuralNetwork.relu_eq_self_of_nonneg ht.1

/-- Non-homogeneous right endpoint value `F(1) = 1` for `limitFixedWeights`, witnessing that
`F(1) = 0` is not strongly imposed by the fixed-hidden-layer architecture. -/
theorem evalFixedHiddenNet_limitFixedWeights_one {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) :
    evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x (limitFixedWeights hN2 x) 1 = 1 :=
  evalFixedHiddenNet_limitFixedWeights_of_mem_Icc hN2 hx ⟨zero_le_one, le_rfl⟩

/-- Surjectivity of the fixed-hidden-layer network onto cellwise affine functions on `τ_N`
vanishing at `0` (`2 ≤ N`). -/
theorem exists_evalFixedHiddenNet_eqOn_Icc_of_cellwise_affine {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) {F : ℝ → ℝ}
    (hF0 : F 0 = 0)
    (haff : ∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ, Set.EqOn F A (Set.Icc (x k.castSucc) (x k.succ))) :
    ∃ w : Fin (N - 1) → Fin 3 → ℝ,
      Set.EqOn F (evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x w) (Set.Icc 0 1) := by
  let hN : 0 < N := Nat.zero_lt_of_lt hN2; let g : ℝ → ℝ := fun t ↦ F t - F 1 * t
  have hg0 : g 0 = 0 := by simp [g, hF0]
  have hg1 : g 1 = 0 := by simp [g]
  have hg_aff : ∀ k : Fin N, ∃ B : ℝ →ᴬ[ℝ] ℝ,
      Set.EqOn g B (Set.Icc (x k.castSucc) (x k.succ)) := fun k ↦ by
    obtain ⟨A, hA⟩ := haff k
    exact ⟨A - F 1 • ContinuousAffineMap.id ℝ ℝ, fun t ht ↦ by simp [g, hA ht]⟩
  let c : Fin (N - 1) → ℝ := fun i ↦ g (x ⟨i.val + 1, by omega⟩)
  let wg : Fin (N - 1) → Fin 3 → ℝ := fun i r ↦ c i * basisW3 0 r
  refine ⟨wg + F 1 • limitFixedWeights hN2 x, fun t ht ↦ ?_⟩
  have hg_eq := eqOn_nodalHatExpansion_of_cellwise_affine hN hx hg0 hg1 hg_aff ht
  have hwg_eq : evalFixedHiddenNet hN x wg t = nodalHatExpansion hN x c t := by
    rw [evalFixedHiddenNet_apply, fixedHiddenParams_eq_mimicParamsOfCoeffs,
      evalMimicNet_mimicParamsOfCoeffs hN hx c t]
  rw [evalFixedHiddenNet_add, evalFixedHiddenNet_smul, hwg_eq, ← hg_eq,
    evalFixedHiddenNet_limitFixedWeights_of_mem_Icc hN2 hx ht]
  dsimp only [g]; ring

/-- Complete characterization of the fixed-hidden-layer network space on `[0, 1]` for `2 ≤ N`:
`F : ℝ → ℝ` agrees on `[0, 1]` with `evalFixedHiddenNet hN x w` for some `w` if and only if `F` is
continuous on `[0, 1]`, affine on each cell `[x k.castSucc, x k.succ]`, and satisfies `F 0 = 0`. -/
theorem exists_evalFixedHiddenNet_eqOn_Icc_iff {N : ℕ} (hN2 : 2 ≤ N)
    {x : Fin (N + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x 0 1) (F : ℝ → ℝ) :
    (∃ w : Fin (N - 1) → Fin 3 → ℝ,
      Set.EqOn F (evalFixedHiddenNet (Nat.zero_lt_of_lt hN2) x w) (Set.Icc 0 1)) ↔
      ContinuousOn F (Set.Icc 0 1) ∧
        (∀ k : Fin N, ∃ A : ℝ →ᴬ[ℝ] ℝ, Set.EqOn F A (Set.Icc (x k.castSucc) (x k.succ))) ∧
        F 0 = 0 := by
  let hN : 0 < N := Nat.zero_lt_of_lt hN2
  refine ⟨?_, fun ⟨_, haff, hF0⟩ ↦ exists_evalFixedHiddenNet_eqOn_Icc_of_cellwise_affine
    hN2 hx hF0 haff⟩
  rintro ⟨w, hw⟩
  refine ⟨(continuous_evalFixedHiddenNet hN x w).continuousOn.congr hw, fun k ↦ ?_, ?_⟩
  · obtain ⟨A, hA⟩ := exists_continuousAffineMap_eqOn_evalFixedHiddenNet hN hx w k
    exact ⟨A, (hw.mono (Set.Icc_subset_Icc (hx.isIntervalSubdivision.mem_Icc k.castSucc).1
      (hx.isIntervalSubdivision.mem_Icc k.succ).2)).trans hA⟩
  · rw [hw ⟨le_rfl, zero_le_one⟩, evalFixedHiddenNet_zero hN hx w]

end FixedHidden

end Papers.arxiv_2405_06488

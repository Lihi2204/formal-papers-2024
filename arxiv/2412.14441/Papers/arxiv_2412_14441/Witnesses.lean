module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quentin F. Stout, "Fine-Grained Computation
   in 3-Space: Matrix Multiplication and Graph Problems", arXiv:2412.14441,
   https://arxiv.org/abs/2412.14441. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_14441.MeshModel
public import Papers.arxiv_2412_14441.GeneralMatMul
public import Papers.arxiv_2412_14441.RingMatMul
public import Papers.arxiv_2412_14441.GraphsAndPaths
public import Papers.arxiv_2412_14441.MazeGeom
public import Papers.arxiv_2412_14441.MazeMeshOps
public import Papers.arxiv_2412_14441.Mazes3D
public import CslibFrontier.Algorithms.ShortestPaths.Walk
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Data.Matrix.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Unconditional Non-Degenerate Witnesses for Main Theorems

This module provides concrete, unconditional, non-degenerate (`n ≥ 2`) joint-hypothesis witnesses
instantiating every headline theorem of Stout (arXiv:2412.14441):

- **Theorem 1 (`theorem_1_general_matmul_3d`, `theorem_1_optimal_three_fourths`)**: concrete
  non-commuting `2 × 2` integer matrices on `algAMatMulForN (9 / 4) 2`.
- **Theorem 2 (`theorem_2_ring_matmul_3d`)**: concrete non-commuting `2 × 2` integer matrices on
  `algBForN 2`.
- **Corollary 3 (`corollary_3_apsp_3d`, `corollary_3_apbp_3d`)**: concrete `3`-vertex weighted
  directed graphs where a 2-hop path (`0 → 1 → 2`) strictly beats the direct edge (`0 → 2`) in
  both shortest-path distance (`2 + 3 = 5 < 10`) and bottleneck capacity (`min 7 5 = 5 > 3`).
- **Corollary 4 (`corollary_4_transitive_closure_3d`)**: concrete `3`-vertex DAG `0 → 1 → 2`
  separating reflexive-transitive closure (`tcMesh3D 3`) from strict transitive closure
  (`strictTcMesh3D 3`) on `(0, 0)`, `(0, 2)`, and `(2, 0)`.
- **Theorem 5 (`theorem_5_3d_maze`, `theorem_5_3d_maze_nine_halves`)**: concrete solvable
  `3 × 3 × 3` 3-D maze (exercising both a black obstacle wall at `(1, 0, 0)` and non-trivial dyadic
  padding `3 < 4 = mazePadSide 3`) with unique shortest path `(0,0,0) → (0,1,0) → (1,1,0)`.
-/

namespace Papers.arxiv_2412_14441

public section

/-! ### Theorem 1 Witness: General Matrix Multiplication (`n = 2`, `α = 9 / 4`) -/

/-- Concrete non-degenerate `2 × 2` left factor `[[1, 2], [3, 4]]`. -/
@[expose] def witnessMatA : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = 0 then (if j = 0 then 1 else 2) else (if j = 0 then 3 else 4)

/-- Concrete non-degenerate `2 × 2` right factor `[[5, 6], [7, 8]]`. -/
@[expose] def witnessMatB : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j => if i = 0 then (if j = 0 then 5 else 6) else (if j = 0 then 7 else 8)

/-- Unconditional non-degenerate witness for Theorem 1 (`theorem_1_general_matmul_3d` at
`α = 9 / 4`, `n = 2`): exhibits a concrete initial configuration satisfying all input hypotheses
and verifies exact non-zero product entries `22` at `(0, 1)` and `43` at `(1, 0)`. -/
theorem witness_theorem_1_general_matmul_3d :
    ∃ cfg : Coord3D (algASide (9 / 4) 2) → Fin 60 → Option ℤ,
      (∀ i j, cfg (algAPos (9 / 4) 2 (i, j)) 0 = some (witnessMatA i j)) ∧
      (∀ i j, cfg (algAPos (9 / 4) 2 (i, j)) 1 = some (witnessMatB i j)) ∧
      ((algAMatMulForN (9 / 4) 2).toMesh3D (· + ·) (· * ·)).run cfg
        (algAPos (9 / 4) 2 (0, 1)) 2 = some 22 ∧
      ((algAMatMulForN (9 / 4) 2).toMesh3D (· + ·) (· * ·)).run cfg
        (algAPos (9 / 4) 2 (1, 0)) 2 = some 43 := by
  classical
  let h1 := theorem_1_general_matmul_3d (α := (9 : ℝ) / 4) (by norm_num) (by norm_num)
  let cfg : Coord3D (algASide (9 / 4) 2) → Fin 60 → Option ℤ := fun p r =>
    if h : ∃ ij : Fin 2 × Fin 2, algAPos (9 / 4) 2 ij = p then
      let ij := Classical.choose h
      if r = 0 then some (witnessMatA ij.1 ij.2)
      else if r = 1 then some (witnessMatB ij.1 ij.2)
      else none
    else none
  have hA : ∀ i j, cfg (algAPos (9 / 4) 2 (i, j)) 0 = some (witnessMatA i j) := fun i j => by
    have hex : ∃ ij : Fin 2 × Fin 2, algAPos (9 / 4) 2 ij = algAPos (9 / 4) 2 (i, j) :=
      ⟨(i, j), rfl⟩
    have hch : Classical.choose hex = (i, j) := h1.1 2 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, ite_true]
  have hB : ∀ i j, cfg (algAPos (9 / 4) 2 (i, j)) 1 = some (witnessMatB i j) := fun i j => by
    have hex : ∃ ij : Fin 2 × Fin 2, algAPos (9 / 4) 2 ij = algAPos (9 / 4) 2 (i, j) :=
      ⟨(i, j), rfl⟩
    have hch : Classical.choose hex = (i, j) := h1.1 2 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, Fin.reduceEq, ite_false, ite_true]
  refine ⟨cfg, hA, hB, ?_, ?_⟩
  · rw [h1.2.1 2 (· + ·) (· * ·) add_assoc witnessMatA witnessMatB cfg hA hB 0 1,
      generalMatMulOpt_eq_matrix_mul (by decide : 0 < 2)]
    decide
  · rw [h1.2.1 2 (· + ·) (· * ·) add_assoc witnessMatA witnessMatB cfg hA hB 1 0,
      generalMatMulOpt_eq_matrix_mul (by decide : 0 < 2)]
    decide

/-! ### Theorem 2 Witness: Ring Matrix Multiplication (`n = 2`) -/

/-- Unconditional non-degenerate witness for Theorem 2 (`theorem_2_ring_matmul_3d`, `n = 2` over
`ℤ`): exhibits a concrete initial configuration on `ringSide 2` and verifies exact entries
`(witnessMatA * witnessMatB) 0 1 = 22` and `(witnessMatA * witnessMatB) 1 0 = 43`. -/
theorem witness_theorem_2_ring_matmul_3d :
    ∃ cfg : Coord3D (ringSide 2) → Fin 6 → ℤ,
      (∀ i j, cfg (ringPos 2 (i, j)) 0 = witnessMatA i j) ∧
      (∀ i j, cfg (ringPos 2 (i, j)) 1 = witnessMatB i j) ∧
      ((algBForN 2).toMesh3D ℤ).run cfg (ringPos 2 (0, 1)) 2 = 22 ∧
      ((algBForN 2).toMesh3D ℤ).run cfg (ringPos 2 (1, 0)) 2 = 43 := by
  classical
  let h2 := theorem_2_ring_matmul_3d
  let cfg : Coord3D (ringSide 2) → Fin 6 → ℤ := fun p r =>
    if h : ∃ ij : Fin 2 × Fin 2, ringPos 2 ij = p then
      let ij := Classical.choose h
      if r = 0 then witnessMatA ij.1 ij.2
      else if r = 1 then witnessMatB ij.1 ij.2
      else 0
    else 0
  have hA : ∀ i j, cfg (ringPos 2 (i, j)) 0 = witnessMatA i j := fun i j => by
    have hex : ∃ ij : Fin 2 × Fin 2, ringPos 2 ij = ringPos 2 (i, j) := ⟨(i, j), rfl⟩
    have hch : Classical.choose hex = (i, j) := h2.1 2 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, ite_true]
  have hB : ∀ i j, cfg (ringPos 2 (i, j)) 1 = witnessMatB i j := fun i j => by
    have hex : ∃ ij : Fin 2 × Fin 2, ringPos 2 ij = ringPos 2 (i, j) := ⟨(i, j), rfl⟩
    have hch : Classical.choose hex = (i, j) := h2.1 2 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, Fin.reduceEq, ite_false, ite_true]
  refine ⟨cfg, hA, hB, ?_, ?_⟩
  · rw [h2.2.1 2 ℤ witnessMatA witnessMatB cfg hA hB 0 1]
    decide
  · rw [h2.2.1 2 ℤ witnessMatA witnessMatB cfg hA hB 1 0]
    decide

/-! ### Corollary 3 Witnesses: APSP and APBP (`n = 3`, `α = 9 / 4`) -/

/-- Concrete `3`-vertex weighted directed graph over `MinTropical (WithTop ℕ)`:
`0 → 1` has weight `2`, `1 → 2` has weight `3`, `0 → 2` has weight `10`, all other edges `⊤`. -/
@[expose] def witnessAPSPGraph : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ)) :=
  fun i j =>
    if i = 0 ∧ j = 1 then MinTropical.trop (2 : WithTop ℕ)
    else if i = 1 ∧ j = 2 then MinTropical.trop (3 : WithTop ℕ)
    else if i = 0 ∧ j = 2 then MinTropical.trop (10 : WithTop ℕ)
    else 0

/-- Unconditional non-degenerate witness for Corollary 3 APSP (`corollary_3_apsp_3d` at
`α = 9 / 4`, `n = 3`): verifies `NoNegCycle witnessAPSPGraph`, exhibits a valid initial
configuration, and proves the computed shortest distance from `0` to `2` is `5` (via `0 → 1 → 2`,
strictly beating direct edge weight `10`). -/
theorem witness_corollary_3_apsp_3d :
    Cslib.Algorithms.ShortestPaths.NoNegCycle witnessAPSPGraph ∧
    ∃ (cfg : Coord3D (algASide (9 / 4) 3) → Fin 60 → Option (MinTropical (WithTop ℕ)))
      (D : Matrix (Fin 3) (Fin 3) (MinTropical (WithTop ℕ))),
      (∀ i j, cfg (algAPos (9 / 4) 3 (i, j)) 0 =
        some (Cslib.Algorithms.ShortestPaths.withOneDiag witnessAPSPGraph i j)) ∧
      Cslib.Algorithms.ShortestPaths.IsShortestDistances witnessAPSPGraph D ∧
      (∀ i j, ((algARepeatSquare (9 / 4) 3).toMesh3D (· + ·) (· * ·)).run cfg
        (algAPos (9 / 4) 3 (i, j)) 2 = some (D i j)) ∧
      D 0 2 = MinTropical.trop (5 : WithTop ℕ) := by
  classical
  have hnoNeg : Cslib.Algorithms.ShortestPaths.NoNegCycle witnessAPSPGraph := fun i l _ =>
    MinTropical.untrop_le_iff.mp (bot_le : (0 : WithTop ℕ) ≤ _)
  let h3 := corollary_3_apsp_3d (α := (9 : ℝ) / 4) (by norm_num) (by norm_num)
  let cfg : Coord3D (algASide (9 / 4) 3) → Fin 60 → Option (MinTropical (WithTop ℕ)) :=
    fun p r =>
      if h : ∃ ij : Fin 3 × Fin 3, algAPos (9 / 4) 3 ij = p then
        let ij := Classical.choose h
        if r = 0 then
          some (Cslib.Algorithms.ShortestPaths.withOneDiag witnessAPSPGraph ij.1 ij.2)
        else none
      else none
  have hcfg : ∀ i j, cfg (algAPos (9 / 4) 3 (i, j)) 0 =
      some (Cslib.Algorithms.ShortestPaths.withOneDiag witnessAPSPGraph i j) := fun i j => by
    have hex : ∃ ij : Fin 3 × Fin 3, algAPos (9 / 4) 3 ij = algAPos (9 / 4) 3 (i, j) :=
      ⟨(i, j), rfl⟩
    have hch : Classical.choose hex = (i, j) :=
      algAPos_injective (9 / 4) 3 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, ite_true]
  obtain ⟨D, hD, hrun⟩ := h3.1 3 witnessAPSPGraph hnoNeg cfg hcfg
  refine ⟨hnoNeg, cfg, D, hcfg, hD, hrun, ?_⟩
  apply le_antisymm
  · have hmem : MinTropical.trop (5 : WithTop ℕ) ∈
        {x | ∃ l : List (Fin 3), l.getLastD 0 = 2 ∧
          Cslib.Algorithms.ShortestPaths.walkWeight witnessAPSPGraph 0 l = x} := by
      refine ⟨[1, 2], rfl, ?_⟩
      simp only [Cslib.Algorithms.ShortestPaths.walkWeight_cons,
        Cslib.Algorithms.ShortestPaths.walkWeight_nil, mul_one, witnessAPSPGraph]
      decide
    exact (hD 0 2).1 hmem
  · refine (hD 0 2).2 ?_
    rintro _ ⟨l, hl, rfl⟩
    cases l with
    | nil => simp at hl
    | cons v tl =>
      fin_cases v
      · simp only [Cslib.Algorithms.ShortestPaths.walkWeight_cons]
        change _ ≤ witnessAPSPGraph 0 0 * _
        have h00 : witnessAPSPGraph 0 0 = 0 := by simp [witnessAPSPGraph]
        rw [h00, zero_mul]
        exact MinTropical.untrop_le_iff.mp le_top
      · cases tl with
        | nil => simp at hl
        | cons w tl' =>
          fin_cases w
          · simp only [Cslib.Algorithms.ShortestPaths.walkWeight_cons]
            change _ ≤ witnessAPSPGraph 0 1 * (witnessAPSPGraph 1 0 * _)
            have h10 : witnessAPSPGraph 1 0 = 0 := by simp [witnessAPSPGraph]
            rw [h10, zero_mul, mul_zero]
            exact MinTropical.untrop_le_iff.mp le_top
          · simp only [Cslib.Algorithms.ShortestPaths.walkWeight_cons]
            change _ ≤ witnessAPSPGraph 0 1 * (witnessAPSPGraph 1 1 * _)
            have h11 : witnessAPSPGraph 1 1 = 0 := by simp [witnessAPSPGraph]
            rw [h11, zero_mul, mul_zero]
            exact MinTropical.untrop_le_iff.mp le_top
          · simp only [Cslib.Algorithms.ShortestPaths.walkWeight_cons]
            change _ ≤ witnessAPSPGraph 0 1 * (witnessAPSPGraph 1 2 *
              Cslib.Algorithms.ShortestPaths.walkWeight witnessAPSPGraph 2 tl')
            have h01 : witnessAPSPGraph 0 1 = MinTropical.trop (2 : WithTop ℕ) := by
              simp [witnessAPSPGraph]
            have h12 : witnessAPSPGraph 1 2 = MinTropical.trop (3 : WithTop ℕ) := by
              simp [witnessAPSPGraph]
            have h1le : (1 : MinTropical (WithTop ℕ)) ≤
                Cslib.Algorithms.ShortestPaths.walkWeight witnessAPSPGraph 2 tl' :=
              MinTropical.untrop_le_iff.mp (bot_le : (0 : WithTop ℕ) ≤ _)
            rw [h01, h12]
            have h23 : MinTropical.trop (2 : WithTop ℕ) * MinTropical.trop (3 : WithTop ℕ) =
                MinTropical.trop (5 : WithTop ℕ) := by decide
            rw [← mul_assoc, h23]
            exact le_mul_of_one_le_right' h1le
      · simp only [Cslib.Algorithms.ShortestPaths.walkWeight_cons]
        change _ ≤ witnessAPSPGraph 0 2 *
          Cslib.Algorithms.ShortestPaths.walkWeight witnessAPSPGraph 2 tl
        have h02 : witnessAPSPGraph 0 2 = MinTropical.trop (10 : WithTop ℕ) := by
          simp [witnessAPSPGraph]
        have h1le : (1 : MinTropical (WithTop ℕ)) ≤
            Cslib.Algorithms.ShortestPaths.walkWeight witnessAPSPGraph 2 tl :=
          MinTropical.untrop_le_iff.mp (bot_le : (0 : WithTop ℕ) ≤ _)
        rw [h02]
        exact le_trans (by decide : MinTropical.trop (5 : WithTop ℕ) ≤
          MinTropical.trop (10 : WithTop ℕ)) (le_mul_of_one_le_right' h1le)

/-- Concrete `3`-vertex capacitated directed graph over `Fin 11` (`⊥ = 0`, `⊤ = 10`):
`0 → 1` has capacity `7`, `1 → 2` has capacity `5`, `0 → 2` has capacity `3`, all others `0`. -/
@[expose] def witnessAPBPGraph : Matrix (Fin 3) (Fin 3) (Fin 11) :=
  fun i j =>
    if i = 0 ∧ j = 1 then 7
    else if i = 1 ∧ j = 2 then 5
    else if i = 0 ∧ j = 2 then 3
    else 0

/-- Unconditional non-degenerate witness for Corollary 3 APBP (`corollary_3_apbp_3d` at
`α = 9 / 4`, `n = 3`): verifies that the widest path from `0` to `2` has bottleneck capacity `5`
(via `0 → 1 → 2`, strictly beating direct edge capacity `3`). -/
theorem witness_corollary_3_apbp_3d :
    ∃ (cfg : Coord3D (algASide (9 / 4) 3) → Fin 60 → Option (Fin 11))
      (D : Matrix (Fin 3) (Fin 3) (Fin 11)),
      (∀ i j, cfg (algAPos (9 / 4) 3 (i, j)) 0 = some (withTopDiag witnessAPBPGraph i j)) ∧
      IsBottleneckDistances witnessAPBPGraph D ∧
      (∀ i j, ((algARepeatSquare (9 / 4) 3).toMesh3D max min).run cfg
        (algAPos (9 / 4) 3 (i, j)) 2 = some (D i j)) ∧
      D 0 2 = 5 := by
  classical
  let h3 := corollary_3_apbp_3d (α := (9 : ℝ) / 4) (by norm_num) (by norm_num)
  let cfg : Coord3D (algASide (9 / 4) 3) → Fin 60 → Option (Fin 11) := fun p r =>
    if h : ∃ ij : Fin 3 × Fin 3, algAPos (9 / 4) 3 ij = p then
      let ij := Classical.choose h
      if r = 0 then some (withTopDiag witnessAPBPGraph ij.1 ij.2) else none
    else none
  have hcfg : ∀ i j, cfg (algAPos (9 / 4) 3 (i, j)) 0 =
      some (withTopDiag witnessAPBPGraph i j) := fun i j => by
    have hex : ∃ ij : Fin 3 × Fin 3, algAPos (9 / 4) 3 ij = algAPos (9 / 4) 3 (i, j) :=
      ⟨(i, j), rfl⟩
    have hch : Classical.choose hex = (i, j) :=
      algAPos_injective (9 / 4) 3 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, ite_true]
  obtain ⟨D, hD, hrun⟩ := h3.1 3 witnessAPBPGraph cfg hcfg
  refine ⟨cfg, D, hcfg, hD, hrun, ?_⟩
  apply le_antisymm
  · obtain ⟨l, hl, hval⟩ := (hD 0 2).2
    rw [← hval]
    cases l with
    | nil => simp at hl
    | cons v tl =>
      fin_cases v
      · simp only [walkBottleneck_cons, witnessAPBPGraph]
        exact le_trans (min_le_left _ _) (by decide)
      · cases tl with
        | nil => simp at hl
        | cons w tl' =>
          fin_cases w
          · simp only [walkBottleneck_cons, witnessAPBPGraph]
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by decide))
          · simp only [walkBottleneck_cons, witnessAPBPGraph]
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by decide))
          · simp only [walkBottleneck_cons, witnessAPBPGraph]
            exact le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by decide))
      · simp only [walkBottleneck_cons, witnessAPBPGraph]
        exact le_trans (min_le_left _ _) (by decide)
  · have hw := (hD 0 2).1 [1, 2] rfl
    have h5 : walkBottleneck witnessAPBPGraph 0 [1, 2] = 5 := by
      simp [witnessAPBPGraph]
    rwa [h5] at hw

/-! ### Corollary 4 Witness: Transitive Closure (`n = 3` DAG `0 → 1 → 2`) -/

/-- Concrete `3`-vertex directed path `0 → 1 → 2`. -/
@[expose] def witnessDAG : Fin 3 → Fin 3 → Bool :=
  fun i j => decide ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2))

/-- Unconditional non-degenerate witness for Corollary 4 (`corollary_4_transitive_closure_3d`,
`n = 3`): verifies `tcMesh3D 3` outputs `1` at `(0, 2)` and `(0, 0)` and `0` at `(2, 0)`, while
`strictTcMesh3D 3` outputs `1` at `(0, 2)` and `0` at both `(0, 0)` and `(2, 0)`. -/
theorem witness_corollary_4_transitive_closure_3d :
    (∃ cfg : Coord3D (ringSide 3) → Fin 6 → ℤ,
      (∀ i j, cfg (ringPos 3 (i, j)) 0 = if witnessDAG i j then 1 else 0) ∧
      (tcMesh3D 3).run cfg (ringPos 3 (0, 2)) 2 = 1 ∧
      (tcMesh3D 3).run cfg (ringPos 3 (0, 0)) 2 = 1 ∧
      (tcMesh3D 3).run cfg (ringPos 3 (2, 0)) 2 = 0) ∧
    (∃ cfg : Coord3D (ringSide 3) → (Fin 6 → ℤ) × ℤ,
      (∀ i j, (cfg (ringPos 3 (i, j))).1 0 = if witnessDAG i j then 1 else 0) ∧
      ((strictTcMesh3D 3).run cfg (ringPos 3 (0, 2))).1 2 = 1 ∧
      ((strictTcMesh3D 3).run cfg (ringPos 3 (0, 0))).1 2 = 0 ∧
      ((strictTcMesh3D 3).run cfg (ringPos 3 (2, 0))).1 2 = 0) := by
  classical
  let h4 := corollary_4_transitive_closure_3d
  have h01 : witnessDAG 0 1 = true := by decide
  have h12 : witnessDAG 1 2 = true := by decide
  have h02_tr : Relation.TransGen (fun u v => witnessDAG u v = true) 0 2 :=
    Relation.TransGen.tail (Relation.TransGen.single h01) h12
  have h02_rt : Relation.ReflTransGen (fun u v => witnessDAG u v = true) 0 2 :=
    h02_tr.to_reflTransGen
  have hinc : ∀ u v : Fin 3, witnessDAG u v = true → u.val < v.val := by
    intro u v h; fin_cases u <;> fin_cases v <;> simp [witnessDAG] at h ⊢
  have htr_lt : ∀ u v : Fin 3,
      Relation.TransGen (fun a b => witnessDAG a b = true) u v → u.val < v.val := by
    intro u v h
    induction h with
    | single huv => exact hinc _ _ huv
    | tail _ hbc ih => exact lt_trans ih (hinc _ _ hbc)
  have hrt_le : ∀ u v : Fin 3,
      Relation.ReflTransGen (fun a b => witnessDAG a b = true) u v → u.val ≤ v.val := by
    intro u v h
    induction h with
    | refl => exact le_rfl
    | tail _ hbc ih => exact le_trans ih (le_of_lt (hinc _ _ hbc))
  have h20_nrt : ¬ Relation.ReflTransGen (fun u v => witnessDAG u v = true) 2 0 := fun h => by
    have := hrt_le 2 0 h; omega
  have h00_ntr : ¬ Relation.TransGen (fun u v => witnessDAG u v = true) 0 0 := fun h => by
    have := htr_lt 0 0 h; omega
  have h20_ntr : ¬ Relation.TransGen (fun u v => witnessDAG u v = true) 2 0 := fun h => by
    have := htr_lt 2 0 h; omega
  constructor
  · let cfg : Coord3D (ringSide 3) → Fin 6 → ℤ := fun p r =>
      if h : ∃ ij : Fin 3 × Fin 3, ringPos 3 ij = p then
        let ij := Classical.choose h
        if r = 0 then (if witnessDAG ij.1 ij.2 then 1 else 0) else 0
      else 0
    have hcfg : ∀ i j, cfg (ringPos 3 (i, j)) 0 = if witnessDAG i j then 1 else 0 := fun i j => by
      have hex : ∃ ij : Fin 3 × Fin 3, ringPos 3 ij = ringPos 3 (i, j) := ⟨(i, j), rfl⟩
      have hch : Classical.choose hex = (i, j) := h4.1 3 (Classical.choose_spec hex)
      dsimp only [cfg]; simp only [hex, dite_true, hch, ite_true]
    have hrun := h4.2.2.1 3 witnessDAG cfg hcfg
    refine ⟨cfg, hcfg, (hrun 0 2).1.mpr h02_rt, (hrun 0 0).1.mpr Relation.ReflTransGen.refl, ?_⟩
    rcases (hrun 2 0).2 with h0 | h1
    · exact h0
    · exact absurd ((hrun 2 0).1.mp h1) h20_nrt
  · let cfg : Coord3D (ringSide 3) → (Fin 6 → ℤ) × ℤ := fun p =>
      if h : ∃ ij : Fin 3 × Fin 3, ringPos 3 ij = p then
        let ij := Classical.choose h
        (fun r => if r = 0 then (if witnessDAG ij.1 ij.2 then 1 else 0) else 0, 0)
      else (fun _ => 0, 0)
    have hcfg : ∀ i j, (cfg (ringPos 3 (i, j))).1 0 = if witnessDAG i j then 1 else 0 :=
      fun i j => by
        have hex : ∃ ij : Fin 3 × Fin 3, ringPos 3 ij = ringPos 3 (i, j) := ⟨(i, j), rfl⟩
        have hch : Classical.choose hex = (i, j) := h4.1 3 (Classical.choose_spec hex)
        dsimp only [cfg]; simp only [hex, dite_true, hch, ite_true]
    have hrun := h4.2.2.2.2.1 3 witnessDAG cfg hcfg
    refine ⟨cfg, hcfg, (hrun 0 2).1.mpr h02_tr, ?_, ?_⟩
    · rcases (hrun 0 0).2 with h0 | h1
      · exact h0
      · exact absurd ((hrun 0 0).1.mp h1) h00_ntr
    · rcases (hrun 2 0).2 with h0 | h1
      · exact h0
      · exact absurd ((hrun 2 0).1.mp h1) h20_ntr

/-! ### Theorem 5 Witness: Solvable `3 × 3 × 3` 3-D Maze with Wall and Padding (`3 < 4`) -/

/-- Concrete solvable `3 × 3 × 3` 3-D maze with `start = (0, 0, 0)`, `finish = (1, 1, 0)`, a black
obstacle wall at `(1, 0, 0)` (and all other non-path voxels), and a unique shortest white path
`(0, 0, 0) → (0, 1, 0) → (1, 1, 0)` of length `2`. Choosing `n = 3` also exercises non-trivial
dyadic padding (`3 < 4 = mazePadSide 3`). -/
@[expose] def witnessMaze3 : Maze3D 3 where
  isWhite p :=
    decide (p = (0, 0, 0) ∨ p = (0, 1, 0) ∨ p = (1, 1, 0))
  start := (0, 0, 0)
  finish := (1, 1, 0)
  start_white := by decide
  finish_white := by decide

/-- Unconditional non-degenerate witness for Theorem 5 (`theorem_5_3d_maze_nine_halves`, `n = 3`,
`c = 9 / 2`): proves `witnessMaze3.Solvable`, constructs a concrete initial configuration
satisfying both `hIn` and non-vacuous `hPad` (`3 < 4`), and proves `mazeSolveForN (9 / 2) 3`
marks `(0, 0, 0)`, `(0, 1, 0)`, `(1, 1, 0)` while leaving the black obstacle `(1, 0, 0)` unmarked.
-/
theorem witness_theorem_5_3d_maze_nine_halves :
    witnessMaze3.Solvable ∧
    ∃ cfg : Coord3D (mazeSide (9 / 2) 3) → MazeState,
      (∀ v : Coord3D 3,
        (cfg (mazeInputPos (9 / 2) 3 v)).isWhite = witnessMaze3.isWhite v ∧
        (cfg (mazeInputPos (9 / 2) 3 v)).isStart = decide (v = witnessMaze3.start) ∧
        (cfg (mazeInputPos (9 / 2) 3 v)).isFinish = decide (v = witnessMaze3.finish)) ∧
      (∀ w : Coord3D (mazePadSide 3),
        ¬ (w.1.val < 3 ∧ w.2.1.val < 3 ∧ w.2.2.val < 3) →
        (cfg (mazeVoxelPos (9 / 2) (mazeExp 3) w)).isWhite = false ∧
        (cfg (mazeVoxelPos (9 / 2) (mazeExp 3) w)).isStart = false ∧
        (cfg (mazeVoxelPos (9 / 2) (mazeExp 3) w)).isFinish = false) ∧
      let marked : Coord3D 3 → Bool :=
        fun v => ((mazeSolveForN (9 / 2) 3).run cfg (mazeInputPos (9 / 2) 3 v)).marked
      witnessMaze3.MarksShortestPath marked ∧
      marked (0, 0, 0) = true ∧
      marked (0, 1, 0) = true ∧
      marked (1, 1, 0) = true ∧
      marked (1, 0, 0) = false := by
  have hsolv : witnessMaze3.Solvable := by
    refine ⟨[(0, 1, 0), (1, 1, 0)], ?_, rfl⟩
    exact ⟨by decide, by decide, by decide, by decide,
      (by decide : witnessMaze3.isWhite (1, 1, 0) = true)⟩
  classical
  let h5 := theorem_5_3d_maze_nine_halves
  let blank : MazeState :=
    { isWhite := false, isStart := false, isFinish := false, marked := false,
      portalDist := 0, portalActRow := false, portalActivePair := false,
      wsChildDist := 0, wsDiagAct := false, wsActRow := false, wsActCol := false,
      wsUnionDist := 0, wsActive := false, wsMid := none, wsBitL := false, wsBitR := false,
      wsChildAct := false, algW := fun _ => none, algM := fun _ => none, algB := fun _ => none,
      routeSlot := (0, false, false, false) }
  let cfg : Coord3D (mazeSide (9 / 2) 3) → MazeState := fun p =>
    if h : ∃ v : Coord3D 3, mazeInputPos (9 / 2) 3 v = p then
      let v := Classical.choose h
      { blank with
        isWhite := witnessMaze3.isWhite v
        isStart := decide (v = witnessMaze3.start)
        isFinish := decide (v = witnessMaze3.finish) }
    else blank
  have hIn : ∀ v : Coord3D 3,
      (cfg (mazeInputPos (9 / 2) 3 v)).isWhite = witnessMaze3.isWhite v ∧
      (cfg (mazeInputPos (9 / 2) 3 v)).isStart = decide (v = witnessMaze3.start) ∧
      (cfg (mazeInputPos (9 / 2) 3 v)).isFinish = decide (v = witnessMaze3.finish) := fun v => by
    have hex : ∃ u : Coord3D 3, mazeInputPos (9 / 2) 3 u = mazeInputPos (9 / 2) 3 v := ⟨v, rfl⟩
    have hch : Classical.choose hex = v := h5.1 3 (Classical.choose_spec hex)
    dsimp only [cfg]
    simp only [hex, dite_true, hch, and_self]
  have hPad : ∀ w : Coord3D (mazePadSide 3),
      ¬ (w.1.val < 3 ∧ w.2.1.val < 3 ∧ w.2.2.val < 3) →
      (cfg (mazeVoxelPos (9 / 2) (mazeExp 3) w)).isWhite = false ∧
      (cfg (mazeVoxelPos (9 / 2) (mazeExp 3) w)).isStart = false ∧
      (cfg (mazeVoxelPos (9 / 2) (mazeExp 3) w)).isFinish = false := fun w hnot => by
    have hnex : ¬ ∃ u : Coord3D 3,
        mazeInputPos (9 / 2) 3 u = mazeVoxelPos (9 / 2) (mazeExp 3) w := by
      rintro ⟨u, hu⟩
      have heq : padCoord u = w := mazeVoxelPos_injective (9 / 2) (mazeExp 3) hu
      exact hnot (by rw [← heq]; exact ⟨u.1.isLt, u.2.1.isLt, u.2.2.isLt⟩)
    dsimp only [cfg]
    simp only [hnex, dite_false]
    exact ⟨rfl, rfl, rfl⟩
  have hmark := h5.2.1 3 witnessMaze3 hsolv cfg hIn hPad
  refine ⟨hsolv, cfg, hIn, hPad, hmark, ?_, ?_, ?_, ?_⟩
  · obtain ⟨l, ⟨_, _, _⟩, hm⟩ := hmark
    exact (hm (0, 0, 0)).mpr (List.mem_cons_self ..)
  · obtain ⟨l, ⟨hval, hlast, _⟩, hm⟩ := hmark
    refine (hm (0, 1, 0)).mpr ?_
    cases l with
    | nil => simp [witnessMaze3] at hlast
    | cons v tl =>
      have hv_w : witnessMaze3.isWhite v = true :=
        witnessMaze3.isWhite_of_mem_validWalk hval.2.2 (List.mem_cons_self ..)
      have hv_d : dist3D (0, 0, 0) v = 1 := hval.2.1
      have hv_eq : v = (0, 1, 0) := by
        dsimp only [witnessMaze3] at hv_w
        simp only [decide_eq_true_eq] at hv_w
        rcases hv_w with rfl | rfl | rfl
        · exfalso; revert hv_d; decide
        · rfl
        · exfalso; revert hv_d; decide
      subst hv_eq
      exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
  · obtain ⟨l, ⟨_, hlast, _⟩, hm⟩ := hmark
    refine (hm (1, 1, 0)).mpr ?_
    cases l with
    | nil => simp [witnessMaze3] at hlast
    | cons v tl =>
      have hne : v :: tl ≠ [] := by simp
      have hgl : (v :: tl).getLast hne = (1, 1, 0) := by
        have h1 : ∀ (x : Coord3D 3) (xs : List (Coord3D 3)) (d : Coord3D 3),
            (x :: xs).getLastD d = (x :: xs).getLast (by simp) := by
          intro x xs
          induction xs generalizing x with
          | nil => intro _; rfl
          | cons y ys ihy =>
            intro d
            rw [List.getLastD_cons, ihy y x]
            symm
            exact List.getLast_cons (by simp)
        rw [← h1 v tl witnessMaze3.start]
        exact hlast
      rw [← hgl]
      exact List.mem_cons_of_mem _ (List.getLast_mem hne)
  · obtain ⟨l, ⟨hval, _, _⟩, hm⟩ := hmark
    apply Bool.eq_false_iff.mpr
    intro ht
    have hmem := (hm (1, 0, 0)).mp ht
    have hw : witnessMaze3.isWhite (1, 0, 0) = true :=
      witnessMaze3.isWhite_of_mem_validWalk hval hmem
    revert hw; decide

end

end Papers.arxiv_2412_14441

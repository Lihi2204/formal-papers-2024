module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Podrug, "Horadam cubes",
   arXiv:2410.03193, https://arxiv.org/abs/2410.03193. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_03193.Degrees
public import Papers.arxiv_2410_03193.Edges
public import Papers.arxiv_2410_03193.GridQuotient
public import Papers.arxiv_2410_03193.HamiltonianPath
public import Papers.arxiv_2410_03193.Median
public import PaperLib.Combinatorics.SimpleGraph.InducedCubePolynomial

import Mathlib.Tactic

/-!
# Verified Source-Discrepancy Counterexamples and Boundary Witnesses

This module collects self-contained, genuine-carrier counterexamples and concrete boundary checks
for all mathematical discrepancies identified in Luka Podrug, *"Horadam cubes"*
(`arXiv:2410.03193v1`), under standard Lean axioms:

1. **Modified Fibonacci polynomial index (`main.tex` line 120 vs. line 122)**:
   `discrepancy_modFibSeq_shift_counterexample` shows `horadamCount 2 1 0 = 1` and
   `modFibSeq (2 : ℕ) 1 0 = 1`, whereas `modFibSeq (2 : ℕ) 1 1 = 2 ≠ 1`, confirming
   $s^{a,b}_n = F_n(a, b)$ rather than $F_{n+1}(a, b)$.
2. **Edge-count formulas at `a = 0` (`main.tex` lines 567–616)**:
   `discrepancy_edgeCount_a_zero_counterexample` and `discrepancy_edgeCount_thm4_thm5_a_zero` show
   that for `a = 0, b = 2`, $\Pi^{0,2}_1$ is empty with `horadamEdgeCount 0 2 1 = 0 ≠ -1` and
   $\Pi^{0,2}_2 \simeq_g P_2$ has `horadamEdgeCount 0 2 2 = 1`, whereas the unguarded formula
   $2a^2 - 2a + b$, Theorem 4's convolution sum, and Theorem 5's binomial sum all evaluate to `2`.
3. **Remark 1 binary encoding of `04` (`main.tex` line 667 vs. line 767)**:
   `discrepancy_sigma_04_length_check` verifies `(3 + 2 - 1) * 2 = 8 ≠ 7` and computes the 8-bit
   image `11100001` under `sigmaEmbedding 3 2 2` (contrasted with the 7-bit misprint `1110001`).
4. **Degree distribution Theorem 10, Table 2, and `b = 0` omissions (`main.tex` lines 778–932)**:
   `discrepancy_thm10_and_b_zero_counterexamples` combines the Theorem 10 initial-value and Table 2
   witnesses (`discrepancy_thm10_init_witness`, `discrepancy_table2_one_two_row1`,
   `discrepancy_thm9_b_zero_counterexample`) with the `a = 1, b = 0, n = 2` counterexample showing
   `1 ≤ b` is also necessary in Theorem 10.
5. **Cube coefficient `c_1` initial value and `a = 0` (`main.tex` lines 974–986)**:
   `discrepancy_cubeCoeff_one_counterexample` proves
   `SimpleGraph.inducedCubeCount (horadamCube 2 1 2) 1 = 5` and
   `SimpleGraph.inducedCubeCount (horadamCube 2 1 1) 1 = 1`, refuting $c_1(\Pi^{a,b}_n) = a - 1$,
   and proves `SimpleGraph.inducedCubeCount (horadamCube 0 2 1) 1 = 0`,
   `(horadamCube 0 2 1).cubeNumber = 0`, and `(horadamCube 0 2 1).cubePolynomial ℕ = 0` at `a = 0`.
6. **Grid decomposition and Hamiltonicity at `a = 0` or `b = 0` (`main.tex` lines 460, 1012,
   1120, 1202, 1357)**: `discrepancy_b_zero_grid_and_a_zero_ham_counterexamples` verifies that
   Theorem 3 fails both at `b = 0` (`Fintype.card (HoradamVertex 1 0 2) = 1 < 2 = Nat.fib 3`) and
   at `a = 0` (`00` maps to `11`, not a Fibonacci string), and that at `a = 0` both $\Pi^{0,2}_1$,
   $\Pi^{0,2}_3$ (`b = 2` even), and $\Pi^{0,1}_3$ (`b = 1` odd) are empty (having neither a
   Hamiltonian path nor a Hamiltonian cycle).
7. **Figure 11 caption vs. vertex labels (`main.tex` lines 1285–1351)**:
   `discrepancy_fig11_dimension_check` verifies `Fintype.card (HoradamVertex 1 3 5) = 40` (even
   order, matching the 40 five-letter strings drawn in Figure 11 for $n = 3 \cdot 2 - 1 = 5$)
   against
   `Fintype.card (HoradamVertex 1 3 6) = 97` (odd order, and hence non-Hamiltonian since
   `horadamCube 1 3 6` is bipartite).

## Main declarations

* `Papers.arxiv_2410_03193.discrepancy_modFibSeq_shift_counterexample`
* `Papers.arxiv_2410_03193.discrepancy_edgeCount_a_zero_counterexample`
* `Papers.arxiv_2410_03193.discrepancy_edgeCount_thm4_thm5_a_zero`
* `Papers.arxiv_2410_03193.discrepancy_sigma_04_length_check`
* `Papers.arxiv_2410_03193.discrepancy_thm10_and_b_zero_counterexamples`
* `Papers.arxiv_2410_03193.discrepancy_cubeCoeff_one_counterexample`
* `Papers.arxiv_2410_03193.discrepancy_b_zero_grid_and_a_zero_ham_counterexamples`
* `Papers.arxiv_2410_03193.discrepancy_fig11_dimension_check`

## Source correspondence

Corresponds to the compiled discrepancies in `main.tex`
(`arXiv:2410.03193v1`) documented in `Papers/arxiv_2410_03193/README.md` (`## Formalization Notes`).
-/

public section

namespace Papers.arxiv_2410_03193

open SimpleGraph

/-! ### 1. Modified Fibonacci polynomial index shift (`main.tex` line 120 vs. line 122) -/

/-- Discrepancy witness for `main.tex` line 120:
with $F_0(x, y) = 1$ and $F_1(x, y) = x$ (`main.tex` line 122), at $a = 2, b = 1, n = 0$ we have
`Fintype.card (HoradamVertex 2 1 0) = 1`, `horadamCount 2 1 0 = 1`, and
`modFibSeq (2 : ℕ) 1 0 = 1`, whereas `modFibSeq (2 : ℕ) 1 1 = 2 ≠ 1`, confirming
$s^{a,b}_n = F_n(a, b)$ rather than $F_{n+1}(a, b)$. -/
theorem discrepancy_modFibSeq_shift_counterexample :
    Fintype.card (HoradamVertex 2 1 0) = 1 ∧
      horadamCount 2 1 0 = 1 ∧
      modFibSeq (2 : ℕ) 1 0 = 1 ∧
      modFibSeq (2 : ℕ) 1 1 = 2 ∧
      horadamCount 2 1 0 ≠ modFibSeq (2 : ℕ) 1 1 := by
  rw [card_horadamVertex, horadamCount_zero, modFibSeq_zero, modFibSeq_one]
  decide

/-! ### 2. Unguarded `a = 0` edge-count formulas (`main.tex` lines 567–616) -/

/-- Discrepancy witness for Section 4 at `a = 0, b = 2` (`main.tex` lines 567–616):
$\Pi^{0,2}_1$ is empty so `horadamEdgeCount 0 2 1 = 0`, contradicting $a - 1 = -1$; and
$\Pi^{0,2}_2 \simeq_g P_2$ has `horadamEdgeCount 0 2 2 = 1`, contradicting
$2 a^2 - 2 a + b = 2$. -/
theorem discrepancy_edgeCount_a_zero_counterexample :
    horadamEdgeCount 0 2 1 = 0 ∧
      (0 : ℤ) - 1 = -1 ∧
      (horadamEdgeCount 0 2 1 : ℤ) ≠ (0 : ℤ) - 1 ∧
      horadamEdgeCount 0 2 2 = 1 ∧
      (2 * (0 : ℤ) ^ 2 - 2 * 0 + 2 : ℤ) = 2 ∧
      (horadamEdgeCount 0 2 2 : ℤ) ≠ 2 * (0 : ℤ) ^ 2 - 2 * 0 + 2 := by
  have he1 : horadamEdgeCount 0 2 1 = 0 := by
    rw [horadamEdgeCount_one]
  have he2 : horadamEdgeCount 0 2 2 = 1 := horadamEdgeCount_zero_left_two 2
  refine ⟨he1, by norm_num, ?_, he2, by norm_num, ?_⟩
  · rw [he1]
    norm_num
  · rw [he2]
    norm_num

/-- Additional witness for Section 4 (`main.tex` lines 593 and 616): at `a = 0, b = 2, n = 2`,
both Theorem 4's convolution sum and Theorem 5's alternating binomial sum evaluate to `2`,
contradicting `horadamEdgeCount 0 2 2 = 1`. -/
theorem discrepancy_edgeCount_thm4_thm5_a_zero :
    (∑ k ∈ Finset.range 2,
        (horadamCount 0 2 k : ℤ) *
          ((horadamCount 0 2 (2 - k) : ℤ) - (horadamCount 0 2 (2 - 1 - k) : ℤ))) = 2 ∧
      (∑ k ∈ Finset.range 3,
        (-1 : ℤ) ^ (2 - k) * (((2 + k + 1) / 2 : ℕ) : ℤ) *
          (Nat.choose ((2 + k) / 2) k : ℤ) *
          (0 : ℤ) ^ k * (2 : ℤ) ^ ((2 - k) / 2)) = 2 ∧
      (horadamEdgeCount 0 2 2 : ℤ) = 1 := by
  have he2 : (horadamEdgeCount 0 2 2 : ℤ) = 1 := by
    exact_mod_cast horadamEdgeCount_zero_left_two 2
  refine ⟨?_, ?_, he2⟩
  · simp [Finset.sum_range_succ, horadamCount_zero, horadamCount_one, horadamCount_add_two]
  · decide

/-! ### 3. Remark 1 binary image `σ(04)` length and value (`main.tex` line 667 vs. line 767) -/

/-- Discrepancy witness for Remark 1 (`main.tex` line 667 vs. line 767): for $a = 3, b = 2, n = 2$,
`sigmaEmbedding 3 2 2` maps into `hypercubeGraph 8` (since `(3 + 2 - 1) * 2 = 8 ≠ 7`), and the
vertex `04` maps to the 8-bit vector `11100001` rather than the 7-bit misprint `1110001`. -/
theorem discrepancy_sigma_04_length_check :
    (3 + 2 - 1) * 2 = 8 ∧
      (3 + 2 - 1) * 2 ≠ 7 ∧
      let v04 : HoradamVertex 3 2 2 :=
        ⟨![0, 4], (isHoradamList_ofFn_iff (by decide : 1 ≤ 3) _).mpr (by decide)⟩
      sigmaEmbedding 3 2 2 (by decide) (by decide) v04 =
        ![true, true, true, false, false, false, false, true] := by
  refine ⟨rfl, by decide, ?_⟩
  exact sigmaEmbedding_three_two_examples.2.2.2.2

/-! ### 4. Theorem 10, Table 2, and `b = 0` degree-distribution counterexamples -/

/-- Discrepancy bundle for Section 6 (`main.tex` lines 778, 882, and 932):
re-exposes `discrepancy_thm10_init_witness` ($\Delta_{1,0} = 1$, $\Delta_{2,2} = b - 1$ vs.
$b - 2$), `discrepancy_table2_one_two_row1` ($\Delta_{1,0} = 1, \Delta_{1,1} = 0$ vs. $1$), and
`discrepancy_thm9_b_zero_counterexample` ($b = 0$ failure of Theorem 9 at $a = 2, n = 2$), and
proves that at $a = 1, b = 0, n = 2$, $\Pi^{1,0}_2$ is a singleton (`horadamCount 1 0 2 = 1`) with
`degreeCount 1 0 2 1 = 0 ≠ 2`, showing `1 ≤ b` is likewise required in Theorem 10. -/
theorem discrepancy_thm10_and_b_zero_counterexamples :
    (degreeCount 1 1 1 0 = 1 ∧ degreeCount 1 1 2 2 = 0 ∧
        degreeCount 1 2 1 0 = 1 ∧ degreeCount 1 2 2 2 = 1) ∧
      (degreeCount 1 2 1 0 = 1 ∧ degreeCount 1 2 1 1 = 0) ∧
      (degreeCount 2 0 2 2 = 4 ∧
        (2 * (degreeCountInt 2 0 1 1 : ℤ) + ((2 : ℤ) - 2) * degreeCountInt 2 0 1 0 +
          degreeCountInt 2 0 0 1 + ((0 : ℤ) - 2) * degreeCountInt 2 0 0 0 +
          degreeCountInt 2 0 0 (-1) = 2)) ∧
      (horadamCount 1 0 2 = 1 ∧
        degreeCount 1 0 2 0 = 1 ∧
        degreeCount 1 0 2 1 = 0 ∧
        degreeCount 1 0 2 1 ≠ 2) := by
  have hcount : horadamCount 1 0 2 = 1 := by
    rw [horadamCount_add_two, horadamCount_one, horadamCount_zero]
  have hcard : Fintype.card (HoradamVertex 1 0 2) = 1 := by
    rw [card_horadamVertex, hcount]
  have hsub : Subsingleton (HoradamVertex 1 0 2) :=
    Fintype.card_le_one_iff_subsingleton.mp hcard.le
  have hd0 : degreeCount 1 0 2 0 = 1 := by
    rw [degreeCount_def]
    have hfilt :
        (Finset.univ.filter fun v : HoradamVertex 1 0 2 ↦ (horadamCube 1 0 2).degree v = 0) =
          Finset.univ := by
      ext v
      simp
    rw [hfilt, Finset.card_univ, hcard]
  have hd1 : degreeCount 1 0 2 1 = 0 := by
    rw [degreeCount_def]
    have hfilt :
        (Finset.univ.filter fun v : HoradamVertex 1 0 2 ↦ (horadamCube 1 0 2).degree v = 1) =
          ∅ := by
      ext v
      simp
    rw [hfilt, Finset.card_empty]
  exact ⟨discrepancy_thm10_init_witness, discrepancy_table2_one_two_row1,
    discrepancy_thm9_b_zero_counterexample, hcount, hd0, hd1, by omega⟩

/-! ### 5. Cube coefficient `c_1` initial value and `a = 0` (`main.tex` lines 974–986) -/

/-- Discrepancy witness for Theorem 11 (`\label{tm: Horadam_cube_coef}`, `main.tex` line 974) and
Corollaries 1–2 (`main.tex` lines 981–986): the paper prints $c_1(\Pi^{a,b}_n) = a - 1$ (`n` typo
for `1`). For $a = 2, b = 1, n = 2$,
`SimpleGraph.inducedCubeCount (horadamCube 2 1 2) 1 = 5 ≠ 1 = 2 - 1`, whereas at $n = 1$ we have
`SimpleGraph.inducedCubeCount (horadamCube 2 1 1) 1 = 2 - 1 = 1`; and at `a = 0, b = 2, n = 1`,
`c_1`, `cubeNumber`, and `cubePolynomial` are all `0`. -/
theorem discrepancy_cubeCoeff_one_counterexample :
    SimpleGraph.inducedCubeCount (horadamCube 2 1 2) 1 = 5 ∧
      SimpleGraph.inducedCubeCount (horadamCube 2 1 2) 1 ≠ 2 - 1 ∧
      SimpleGraph.inducedCubeCount (horadamCube 2 1 1) 1 = 2 - 1 ∧
      SimpleGraph.inducedCubeCount (horadamCube 0 2 1) 1 = 0 ∧
      (horadamCube 0 2 1).cubeNumber = 0 ∧
      (horadamCube 0 2 1).cubePolynomial ℕ = 0 := by
  have hc2 : SimpleGraph.inducedCubeCount (horadamCube 2 1 2) 1 = 5 := by
    rw [SimpleGraph.inducedCubeCount_one_eq_card_edgeFinset, ← horadamEdgeCount_def,
      horadamEdgeCount_two (by decide : 1 ≤ 2) 1]
    decide
  have hc1 : SimpleGraph.inducedCubeCount (horadamCube 2 1 1) 1 = 2 - 1 := by
    rw [SimpleGraph.inducedCubeCount_one_eq_card_edgeFinset, ← horadamEdgeCount_def,
      horadamEdgeCount_one]
  have hc021_c1 : SimpleGraph.inducedCubeCount (horadamCube 0 2 1) 1 = 0 := by
    rw [SimpleGraph.inducedCubeCount_one_eq_card_edgeFinset, ← horadamEdgeCount_def,
      horadamEdgeCount_one]
  have hemp021 : IsEmpty (HoradamVertex 0 2 1) :=
    Fintype.card_eq_zero_iff.mp (by rw [card_horadamVertex, horadamCount_one])
  have hbot021 : horadamCube 0 2 1 = ⊥ := by
    ext x _
    exact (hemp021.false x).elim
  have hcard021 : Nat.card (HoradamVertex 0 2 1) = 0 := by
    rw [Nat.card_eq_fintype_card, card_horadamVertex, horadamCount_one]
  have hc021_num : (horadamCube 0 2 1).cubeNumber = 0 := by
    rw [hbot021, SimpleGraph.cubeNumber_bot, hcard021]
  have hc021_poly : (horadamCube 0 2 1).cubePolynomial ℕ = 0 := by
    rw [hbot021, SimpleGraph.cubePolynomial_bot, hcard021]
    simp
  exact ⟨hc2, by omega, hc1, hc021_c1, hc021_num, hc021_poly⟩

/-! ### 6. Standing `b = 0` grid and `a = 0` Hamiltonicity counterexamples -/

/-- Discrepancy witness for Theorem 3 (`main.tex` line 460), Theorem 12 (`main.tex` line 1012),
Theorem 13 (`main.tex` line 1120), Theorem 14 (`main.tex` line 1202), and Corollary 3
(`main.tex` line 1357):
* at `b = 0` (`a = 1, n = 2`), `Fintype.card (HoradamVertex 1 0 2) = 1 < 2 = Nat.fib 3` (so
  `HoradamVertex 1 0 2` cannot decompose into $F_3 = 2$ nonempty grids and `rhoMap` has range
  size `1 < 2`);
* at `a = 0` (`b = 2, n = 2`), the all-zero word `00` lies in `HoradamVertex 0 2 2`, while the
  threshold map `i ↦ decide (0 ≤ v.1 i)` (`a ≤ v.1 i`) sends it to `![true, true]`, which is not
  a `SimpleGraph.IsFibonacciString`;
* at `a = 0` (`(b, n) = (2, 1), (2, 3), (1, 3)`), `HoradamVertex 0 2 1`, `HoradamVertex 0 2 3`,
  and `HoradamVertex 0 1 3` are empty, so none of $\Pi^{0,2}_1$, $\Pi^{0,2}_3$, or $\Pi^{0,1}_3$
  has a Hamiltonian path or is Hamiltonian (even though `a = 0, b = 2` are both even, `a = 0, b = 1`
  are even/odd with `n = 3` odd, `3 > 2`, and `0 % 2 = 0`). -/
theorem discrepancy_b_zero_grid_and_a_zero_ham_counterexamples :
    (Fintype.card (HoradamVertex 1 0 2) = 1 ∧
        Nat.fib 3 = 2 ∧
        Fintype.card (HoradamVertex 1 0 2) < Nat.fib 3 ∧
        Fintype.card (Set.range (rhoMap (a := 1) (b := 0) (n := 2) le_rfl)) = 1) ∧
      (∃ v : HoradamVertex 0 2 2,
        (∀ i : Fin 2, v.1 i = 0) ∧
        (fun i : Fin 2 ↦ decide (0 ≤ v.1 i)) = ![true, true] ∧
        ¬ IsFibonacciString (fun i : Fin 2 ↦ decide (0 ≤ v.1 i))) ∧
      (IsEmpty (HoradamVertex 0 2 1) ∧
        ¬ (horadamCube 0 2 1).HasHamiltonianPath ∧
        ¬ (horadamCube 0 2 1).IsHamiltonian) ∧
      (IsEmpty (HoradamVertex 0 2 3) ∧
        ¬ (horadamCube 0 2 3).HasHamiltonianPath ∧
        ¬ (horadamCube 0 2 3).IsHamiltonian) ∧
      (IsEmpty (HoradamVertex 0 1 3) ∧
        ¬ (horadamCube 0 1 3).HasHamiltonianPath ∧
        ¬ (horadamCube 0 1 3).IsHamiltonian) := by
  have hcard102 : Fintype.card (HoradamVertex 1 0 2) = 1 := by
    rw [card_horadamVertex, horadamCount_add_two, horadamCount_one, horadamCount_zero]
  have hfib3 : Nat.fib 3 = 2 := by decide
  have hrange :
      Fintype.card (Set.range (rhoMap (a := 1) (b := 0) (n := 2) le_rfl)) = 1 := by
    have hv0 : HoradamVertex 1 0 2 := horadamVertexZero 1 0 2 le_rfl
    have hle : Fintype.card (Set.range (rhoMap (a := 1) (b := 0) (n := 2) le_rfl)) ≤ 1 := by
      calc
        Fintype.card (Set.range (rhoMap (a := 1) (b := 0) (n := 2) le_rfl))
            ≤ Fintype.card (HoradamVertex 1 0 2) := Fintype.card_range_le _
        _ = 1 := hcard102
    have hpos : 0 < Fintype.card (Set.range (rhoMap (a := 1) (b := 0) (n := 2) le_rfl)) :=
      Fintype.card_pos_iff.mpr ⟨⟨rhoMap le_rfl hv0, hv0, rfl⟩⟩
    omega
  have hv00 : IsHoradamList 0 2 (List.ofFn (![0, 0] : Fin 2 → ℕ)) := by
    rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]
    exact IsHoradamList.cons_pair le_rfl (by decide) IsHoradamList.nil
  let v00 : HoradamVertex 0 2 2 := ⟨![0, 0], hv00⟩
  have hrho00 : (fun i : Fin 2 ↦ decide (0 ≤ v00.1 i)) = ![true, true] := by
    ext i
    fin_cases i <;> rfl
  have hnot_fib : ¬ IsFibonacciString (fun i : Fin 2 ↦ decide (0 ≤ v00.1 i)) := by
    rw [hrho00]
    decide
  have hemp1 : IsEmpty (HoradamVertex 0 2 1) :=
    Fintype.card_eq_zero_iff.mp (by rw [card_horadamVertex, horadamCount_one])
  have hemp3 : IsEmpty (HoradamVertex 0 2 3) :=
    Fintype.card_eq_zero_iff.mp (by
      rw [card_horadamVertex, horadamCount_add_two, horadamCount_add_two, horadamCount_one,
        horadamCount_zero])
  have hemp013 : IsEmpty (HoradamVertex 0 1 3) :=
    Fintype.card_eq_zero_iff.mp (by
      rw [card_horadamVertex, horadamCount_add_two, horadamCount_add_two, horadamCount_one,
        horadamCount_zero])
  refine ⟨⟨hcard102, hfib3, by omega, hrange⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨v00, fun i ↦ by fin_cases i <;> rfl, hrho00, hnot_fib⟩
  · exact ⟨hemp1, fun ⟨u, _⟩ ↦ hemp1.false u, SimpleGraph.not_isHamiltonian_of_isEmpty⟩
  · exact ⟨hemp3, fun ⟨u, _⟩ ↦ hemp3.false u, SimpleGraph.not_isHamiltonian_of_isEmpty⟩
  · exact ⟨hemp013, fun ⟨u, _⟩ ↦ hemp013.false u, SimpleGraph.not_isHamiltonian_of_isEmpty⟩

/-! ### 7. Figure 11 caption vs. vertex labels (`main.tex` lines 1285–1351) -/

private lemma even_length_closed_walk_of_coloring_fin2 {V : Type*} {G : SimpleGraph V}
    (c : G.Coloring (Fin 2)) :
    ∀ {u v : V} (p : G.Walk u v), p.length % 2 = 0 ↔ c u = c v
  | _, _, .nil => by simp
  | u, v, .cons hadj q => by
    have hne : c u ≠ c _ := c.valid hadj
    have ih := even_length_closed_walk_of_coloring_fin2 c q
    rw [SimpleGraph.Walk.length_cons]
    have hfin : ∀ a b c' : Fin 2, a ≠ b → (a = c' ↔ b ≠ c') := by decide
    rw [hfin _ _ (c v) hne]
    omega

/-- Discrepancy witness for Figure 11 (`\label{fig: Hamil_cycle_in_Pi_6^{1,3}}`,
`main.tex` lines 1285–1351): the figure displays 40 vertices labeled by 5-letter strings, which
correspond to $\Pi^{1,3}_5$ (`Fintype.card (HoradamVertex 1 3 5) = 40`, even order for
$n = 3 \cdot 2 - 1 = 5$ in Theorem 15), whereas the caption writes $\Pi^{1,3}_6$, which has
`Fintype.card (HoradamVertex 1 3 6) = 97` (odd order) and is not Hamiltonian since every
Horadam cube is bipartite. -/
theorem discrepancy_fig11_dimension_check :
    Fintype.card (HoradamVertex 1 3 5) = 40 ∧
      Fintype.card (HoradamVertex 1 3 5) % 2 = 0 ∧
      Fintype.card (HoradamVertex 1 3 6) = 97 ∧
      Fintype.card (HoradamVertex 1 3 6) % 2 = 1 ∧
      Fintype.card (HoradamVertex 1 3 5) ≠ Fintype.card (HoradamVertex 1 3 6) ∧
      ¬ (horadamCube 1 3 6).IsHamiltonian := by
  have h5 : Fintype.card (HoradamVertex 1 3 5) = 40 := by
    rw [card_horadamVertex]
    simp only [horadamCount_add_two, horadamCount_one, horadamCount_zero]
    norm_num
  have h6 : Fintype.card (HoradamVertex 1 3 6) = 97 := by
    rw [card_horadamVertex]
    simp only [horadamCount_add_two, horadamCount_one, horadamCount_zero]
    norm_num
  have hnot_ham : ¬ (horadamCube 1 3 6).IsHamiltonian := by
    intro hH
    obtain ⟨a, p, hp⟩ := hH (by rw [h6]; decide)
    have heven := (even_length_closed_walk_of_coloring_fin2 (horadamGraphColoring 1 3 6) p).mpr rfl
    rw [hp.length_eq, h6] at heven
    omega
  exact ⟨h5, by omega, h6, by omega, by omega, hnot_ham⟩

end Papers.arxiv_2410_03193

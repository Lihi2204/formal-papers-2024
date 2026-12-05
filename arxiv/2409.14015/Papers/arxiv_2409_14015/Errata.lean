module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasong Liu, Huazhong Lü, "The
   vertex-pancyclicity of the simplified shuffle-cube and the vertex-bipancyclicity of the
   balanced shuffle-cube", arXiv:2409.14015 (v1), https://arxiv.org/abs/2409.14015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.VertexBipancyclicity
public import Papers.arxiv_2409_14015.Defs
public import Papers.arxiv_2409_14015.BSQSix

/-!
# Source Paper Errata Witnesses for $SSQ_n$ and $BSQ_n$

This module provides machine-checked witnesses under standard Lean axioms for the minor statement
and proof-prose discrepancies noted in Yasong Liu and Huazhong Lü, *The vertex-pancyclicity of the
simplified shuffle-cube and the vertex-bipancyclicity of the balanced shuffle-cube*
(`arXiv:2409.14015v1`, 2024), stated directly on the genuine graph carriers
`simplifiedShuffleCube` and `balancedShuffleCube`:

1. **Section 2 bipartiteness qualification for $SSQ_2$ (line 128)**: The remark after Definition 1
   states without a dimension bound that "$SSQ_n$ is $n$-regular and non-bipartite". While
   non-bipartiteness holds for all $n \ge 6$ (`not_isBipartite_simplifiedShuffleCube_of_six_le`),
   the base case $n = 2$ (which satisfies Definition 1's $n \equiv 2 \pmod{4}$ and
   $SSQ_2 \cong Q_2$) is bipartite (`isBipartite_simplifiedShuffleCube_two`), yielding the exact
   dichotomy `isBipartite_simplifiedShuffleCube_iff`.
2. **Section 4, Table 2 (`\label{tab4}`, lines 685–720) cycle-listing typos in $BSQ_6$**: Three
   entries in the explicit cycle listings for Lemma 9 fail adjacency or nodup in
   `balancedShuffleCube 6`:
   * $C_{48}$ (`table2_C48_source_not_adj`): `010011` (`19`) is repeated at steps 4–5 instead of
     `010001` (`17`); neither `19 ~ 19` nor `19 ~ 33` (`100001`) is an edge, whereas `19 ~ 17`
     and `17 ~ 33` hold.
   * $C_{52}$ (`table2_C52_source_not_adj`): `100000, 100010` (`32, 34`) appear at steps 46–47
     (and `100010` is then repeated at step 48) instead of `110000, 110010` (`48, 50`);
     `12 ~ 32` (`001100 ~ 100000`) is not an edge, whereas `12 ~ 48 ~ 50 ~ 34` is a valid path.
   * $C_{54}$ (`table2_C54_source_not_adj`): `011101` (`29`) appears at step 5 instead of
     `010001` (`17`) (and repeats at step 13); neither `19 ~ 29` nor `29 ~ 33` is an edge,
     whereas `19 ~ 17` and `17 ~ 33` hold.
3. **Section 4 subcube-count prose slips in the proofs of Lemma 8 (`\label{BHC}`, lines 531–534)
   and Theorem 10 (Cases 4–5, lines 817–819)**: $BSQ_n$ ($n \ge 6$, $n \equiv 2 \pmod{4}$)
   decomposes into $2^4 = 16$ disjoint $(n - 4)$-dimensional subcubes $BSQ_{n-4}^{p}$
   ($15$ outside $BSQ_{n-4}^{0000}$, and $14$ outside two subcubes), whereas the proof prose
   writes `32`, `31`, and `thirty` (conflating the length `32` of the cross-subcube cycle with the
   number `16` of subcubes; `bsqSubcube_count_and_stitch_length`).

## Main declarations

* `isBipartite_simplifiedShuffleCube_two`, `isBipartite_simplifiedShuffleCube_iff`: exact
  bipartiteness boundary for $SSQ_n$.
* `table2_errata_bitstrings`: 6-bit decodings of the `Fin 64` vertices appearing in the Table 2
  errata and their repairs.
* `table2_C48_source_not_adj`, `table2_C52_source_not_adj`, `table2_C54_source_not_adj`:
  non-adjacency counterexamples and repaired adjacency chains on `balancedShuffleCube 6`.
* `table2_source_cycleLists_invalid`, `table2_repaired_cycles_exist`: invalidation of the three
  raw source lists from Table 2 and verification of the repaired `48`-, `52`-, and `54`-cycles.
* `bsqSubcube_count_and_stitch_length`: exact `16` / `15` / `14` subcube counts and Hamiltonian
  cycle-stitching length arithmetic vs. the `32`-subcube prose formula on `balancedShuffleCube`.

## Source correspondence

* Section 2 remark after Definition 1 (line 128):
  `isBipartite_simplifiedShuffleCube_two`, `isBipartite_simplifiedShuffleCube_iff`.
* Section 4, Table 2 (`\label{tab4}`, lines 685–720, proof of Lemma 9 / `\label{BSQ6}`):
  `table2_errata_bitstrings`, `table2_C48_source_not_adj`, `table2_C52_source_not_adj`,
  `table2_C54_source_not_adj`, `table2_source_cycleLists_invalid`, `table2_repaired_cycles_exist`.
* Section 4, proof of Lemma 8 (`\label{BHC}`, lines 531–534) and Theorem 10 (lines 817–819):
  `bsqSubcube_count_and_stitch_length`.

## Formalization Notes

See `README.md#formalization-notes` for full details on all three items above.
-/

public section

namespace Papers.arxiv_2409_14015

open SimpleGraph

/-! ### Bipartiteness of $SSQ_2$ versus non-bipartiteness of $SSQ_n$ ($n \ge 6$) -/

section SSQTwoBipartite

/-- For $n = 2$ (satisfying $n \equiv 2 \pmod{4}$ and $SSQ_2 \simeq_g Q_2$), the simplified
shuffle-cube `simplifiedShuffleCube 2` is bipartite, whereas non-bipartiteness holds for all
$n \ge 6$ by `not_isBipartite_simplifiedShuffleCube_of_six_le`. -/
theorem isBipartite_simplifiedShuffleCube_two :
    (simplifiedShuffleCube 2 (by decide)).IsBipartite :=
  (isBipartite_hypercubeGraph 2).of_hom simplifiedShuffleCubeTwoIso.toHom

/-- Exact bipartiteness characterization for `simplifiedShuffleCube n hn` (`n % 4 = 2`):
$SSQ_n$ is bipartite if and only if $n = 2$. -/
theorem isBipartite_simplifiedShuffleCube_iff {n : ℕ} (hn : n % 4 = 2) :
    (simplifiedShuffleCube n hn).IsBipartite ↔ n = 2 := by
  refine ⟨fun hbip ↦ ?_, ?_⟩
  · by_contra hne
    exact not_isBipartite_simplifiedShuffleCube_of_six_le hn (by omega) hbip
  · rintro rfl
    exact isBipartite_simplifiedShuffleCube_two

end SSQTwoBipartite

/-! ### Cycle-listing counterexamples and repairs in $BSQ_6$ -/

section Table2Errata

private lemma bsqSix_adj_iff (x y : Fin 64) :
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm x) (bsqSixIsoFin64.symm y) ↔
      bsqSixFin64.Adj x y :=
  bsqSixIsoFin64.symm.map_adj_iff

/-- Exact 6-bit MSB-to-LSB decodings $(u_5, u_4, u_3, u_2, u_1, u_0)$ of the `Fin 64` vertices
in `balancedShuffleCube 6` appearing in the $C_{48}$, $C_{52}$, and $C_{54}$ cycle-listing
counterexamples and repairs (`12 = 001100`, `17 = 010001`, `19 = 010011`, `29 = 011101`,
`32 = 100000`, `33 = 100001`, `34 = 100010`, `48 = 110000`, `50 = 110010`). -/
theorem table2_errata_bitstrings :
    (let f := fun k : Fin 64 ↦
      let u := bsqSixIsoFin64.symm k
      (u 5, u 4, u 3, u 2, u 1, u 0)
     f 12 = (false, false, true, true, false, false) ∧
     f 17 = (false, true, false, false, false, true) ∧
     f 19 = (false, true, false, false, true, true) ∧
     f 29 = (false, true, true, true, false, true) ∧
     f 32 = (true, false, false, false, false, false) ∧
     f 33 = (true, false, false, false, false, true) ∧
     f 34 = (true, false, false, false, true, false) ∧
     f 48 = (true, true, false, false, false, false) ∧
     f 50 = (true, true, false, false, true, false)) := by
  simp

/-- Non-adjacency counterexample and repaired transitions for the $48$-cycle listing $C_{48}$ in
`balancedShuffleCube 6`: repeating `010011` (`19`) before `100001` (`33`) fails both `19 ~ 19` and
`19 ~ 33`, whereas replacing that entry by `010001` (`17`) yields valid edges `19 ~ 17` and
`17 ~ 33`. -/
theorem table2_C48_source_not_adj :
    ¬ (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 19) (bsqSixIsoFin64.symm 19) ∧
    ¬ (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 19) (bsqSixIsoFin64.symm 33) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 19) (bsqSixIsoFin64.symm 17) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 17) (bsqSixIsoFin64.symm 33) := by
  simp only [bsqSix_adj_iff]
  decide

/-- Non-adjacency counterexample and repaired transitions for the $52$-cycle listing $C_{52}$ in
`balancedShuffleCube 6`: placing `100000` (`32`) immediately after `001100` (`12`) fails `12 ~ 32`,
whereas inserting `110000, 110010` (`48, 50`) before `100010` (`34`) yields a valid path
`12 ~ 48 ~ 50 ~ 34`. -/
theorem table2_C52_source_not_adj :
    ¬ (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 12) (bsqSixIsoFin64.symm 32) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 12) (bsqSixIsoFin64.symm 48) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 48) (bsqSixIsoFin64.symm 50) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 50) (bsqSixIsoFin64.symm 34) := by
  simp only [bsqSix_adj_iff]
  decide

/-- Non-adjacency counterexample and repaired transitions for the $54$-cycle listing $C_{54}$ in
`balancedShuffleCube 6`: placing `011101` (`29`) between `010011` (`19`) and `100001` (`33`) fails
both `19 ~ 29` and `29 ~ 33`, whereas replacing that entry by `010001` (`17`) yields valid edges
`19 ~ 17` and `17 ~ 33`. -/
theorem table2_C54_source_not_adj :
    ¬ (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 19) (bsqSixIsoFin64.symm 29) ∧
    ¬ (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 29) (bsqSixIsoFin64.symm 33) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 19) (bsqSixIsoFin64.symm 17) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 17) (bsqSixIsoFin64.symm 33) := by
  simp only [bsqSix_adj_iff]
  decide

/-- The unedited vertex lists for $C_{48}$, $C_{52}$, and $C_{54}$ all fail
`bsqSixFin64.isCycleList`, whereas the repaired lists `bsqSixCycleList 48`,
`bsqSixCycleList 52`, and `bsqSixCycleList 54` satisfy `bsqSixFin64.isCycleList` (and the
continuation `34 ~ 32` holds in `balancedShuffleCube 6` while the self-loop `34 ~ 34` fails). -/
theorem table2_source_cycleLists_invalid :
    let srcC48 : List (Fin 64) :=
      [0, 1, 3, 19, 19, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43,
       59, 57, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 48, 50, 34, 32,
       16, 18, 2]
    let srcC52 : List (Fin 64) :=
      [0, 1, 3, 19, 17, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43,
       59, 57, 5, 7, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14, 12, 32,
       34, 34, 32, 16, 18, 2]
    let srcC54 : List (Fin 64) :=
      [0, 1, 3, 19, 29, 33, 35, 51, 49, 13, 15, 31, 29, 45, 47, 63, 61, 9, 11, 27, 25, 41, 43,
       59, 57, 5, 7, 23, 22, 6, 4, 56, 58, 42, 40, 24, 26, 10, 8, 60, 62, 46, 44, 28, 30, 14,
       12, 48, 50, 34, 32, 16, 18, 2]
    bsqSixFin64.isCycleList srcC48 = false ∧
    bsqSixFin64.isCycleList srcC52 = false ∧
    bsqSixFin64.isCycleList srcC54 = false ∧
    bsqSixFin64.isCycleList (bsqSixCycleList 48) = true ∧
    bsqSixFin64.isCycleList (bsqSixCycleList 52) = true ∧
    bsqSixFin64.isCycleList (bsqSixCycleList 54) = true ∧
    ¬ (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 34) (bsqSixIsoFin64.symm 34) ∧
    (balancedShuffleCube 6 (by decide)).Adj
        (bsqSixIsoFin64.symm 34) (bsqSixIsoFin64.symm 32) := by
  simp only [bsqSix_adj_iff]
  decide

/-- The repaired cycles of lengths `48`, `52`, and `54` exist in `balancedShuffleCube 6`
passing through `bsqZeroVertex 6`. -/
theorem table2_repaired_cycles_exist :
    (∃ c : (balancedShuffleCube 6 (by decide)).Walk (bsqZeroVertex 6) (bsqZeroVertex 6),
      c.IsCycle ∧ c.length = 48) ∧
    (∃ c : (balancedShuffleCube 6 (by decide)).Walk (bsqZeroVertex 6) (bsqZeroVertex 6),
      c.IsCycle ∧ c.length = 52) ∧
    (∃ c : (balancedShuffleCube 6 (by decide)).Walk (bsqZeroVertex 6) (bsqZeroVertex 6),
      c.IsCycle ∧ c.length = 54) :=
  ⟨balancedShuffleCube_six_exists_cycle_at_zero (by decide) (by decide) (by decide) (by decide),
   balancedShuffleCube_six_exists_cycle_at_zero (by decide) (by decide) (by decide) (by decide),
   balancedShuffleCube_six_exists_cycle_at_zero (by decide) (by decide) (by decide) (by decide)⟩

end Table2Errata

/-! ### Subcube counts and cycle-stitching length arithmetic in $BSQ_n$ ($n \ge 6$) -/

section SubcubeCountErrata

/-- For every $n \ge 6$ with $n \equiv 2 \pmod{4}$, the 4-bit prefix index type `Fin 4 → Bool` of
the $(n - 4)$-dimensional subcubes `bsqSubcube n hn hn6 p` has cardinality `16` (`≠ 32`), with `15`
non-zero prefixes (`≠ 31`) and `14` prefixes outside `{0000, 0100}` (`≠ 30`); consequently,
stitching `16` subcube Hamiltonian paths of length `Fintype.card (Fin (n - 4) → Bool) - 1` across
`16` cross-subcube edges produces exact Hamiltonian length `Fintype.card (Fin n → Bool)`, whereas
summing over `32` copies (`0 ≤ i ≤ 31`) produces `2 * Fintype.card (Fin n → Bool) ≠
Fintype.card (Fin n → Bool)`. -/
theorem bsqSubcube_count_and_stitch_length {n : ℕ} (hn : n % 4 = 2) (hn6 : 6 ≤ n) :
    let p0000 : Fin 4 → Bool := bits4 false false false false
    let p0100 : Fin 4 → Bool := bits4 false true false false
    let subOrder : ℕ := Fintype.card (Fin (n - 4) → Bool)
    let fullOrder : ℕ := Fintype.card (Fin n → Bool)
    Fintype.card (Fin 4 → Bool) = 16 ∧
    Fintype.card (Fin 4 → Bool) ≠ 32 ∧
    (Finset.univ.erase p0000).card = 15 ∧
    ((Finset.univ.erase p0000).erase p0100).card = 14 ∧
    (∀ p : Fin 4 → Bool, Nat.card (bsqSubcubeSet n (by omega) p) = subOrder) ∧
    16 * (subOrder - 1) + 16 = fullOrder ∧
    32 * (subOrder - 1) + 32 ≠ fullOrder := by
  intro p0000 p0100 subOrder fullOrder
  have hc4 : Fintype.card (Fin 4 → Bool) = 16 := by decide
  have her1 : (Finset.univ.erase p0000).card = 15 := by decide
  have her2 : ((Finset.univ.erase p0000).erase p0100).card = 14 := by decide
  have hsub_pos : 1 ≤ subOrder := by
    dsimp only [subOrder]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact Nat.one_le_two_pow
  have hfull : fullOrder = 16 * subOrder := by
    dsimp only [fullOrder, subOrder]
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]
    have hn_eq : n = 4 + (n - 4) := by omega
    conv_lhs => rw [hn_eq, pow_add]
    norm_num
  refine ⟨hc4, by omega, her1, her2, fun p ↦ ?_, by omega, by omega⟩
  exact (Nat.card_congr (bsqSubcubeIso hn hn6 p).toEquiv).trans Nat.card_eq_fintype_card

end SubcubeCountErrata

end Papers.arxiv_2409_14015

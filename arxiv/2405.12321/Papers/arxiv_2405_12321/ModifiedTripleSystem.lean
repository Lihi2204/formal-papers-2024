module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaston A. Brouwer, Jonathan Joe,
   Abby A. Noble, Matt Noble, "Problems on the Triangular Lattice", arXiv:2405.12321 (v1),
   https://arxiv.org/abs/2405.12321v1. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.BlockDesign.SteinerTriple
public import Papers.arxiv_2405_12321.PairCounting

import PaperLib.Combinatorics.BlockDesign.SteinerTripleExistence

/-!
# Modified Steiner Triple Systems and Triangular Lattice Realizations

Formalization of the modified Steiner triple system framework from Section 1 (`line 92`) and
Section 4 (`lines 422–435`) of Gaston A. Brouwer, Jonathan Joe, Abby A. Noble, and Matt Noble,
*Problems on the Triangular Lattice* (`arXiv:2405.12321v1`):

* **Modified Steiner triple systems (`IsModifiedSteinerTriple`)**: $3$-uniform
  block families on a finite ground type $V$ in which every $2$-element subset lies in at most $2$
  blocks, exactly $r$ pairs lie in $0$ blocks, and exactly $r$ pairs lie in $2$ blocks (with all
  remaining $\binom{|V|}{2} - 2r$ pairs lying in $1$ block). Double-counting shows that
  $3|\mathcal{B}| = \binom{|V|}{2}$ and $3 \mid \binom{|V|}{2}$ hold for every parameter $r$.
* **Reduction to Steiner triple systems at $r = 0$**:
  `Papers.arxiv_2405_12321.isModifiedSteinerTriple_zero_iff_isSteinerTriple` establishes equivalence
  with `IsSteinerTriple`, recovering order admissibility $|V| \equiv 1, 3 \pmod{6}$ and Bose's
  existence construction for $n \equiv 3 \pmod{6}$.
* **Triangular lattice realization ($N = m(m + 1) / 2$, $r = a_2(m)$)**:
  `triangularLatticeBlocks` restricts `equilateralHyperedges`
  to `↥(triangularRowLattice m)` and satisfies `IsModifiedSteinerTriple` with parameter
  `pairCountTwo m`, transporting to `{x : ℕ // 1 ≤ x ∧ x ≤ m * (m + 1) / 2}` and
  `Fin (m * (m + 1) / 2)`. At $m = 3$ ($N = 6$, $r = 3$), this yields an order-$6$ modified
  Steiner triple system where no ordinary Steiner triple system ($r = 0$) exists.
* **Nonexistence for literal $r = a_2(n)$ on $n \ge 3$ points**: for every $n \ge 3$,
  $\binom{n}{2} < 2\,a_2(n)$, so `{x : ℕ // 1 ≤ x ∧ x ≤ n}` admits no modified Steiner triple
  system with parameter $r = a_2(n)$.

## Main declarations

* `Papers.arxiv_2405_12321.pairBlockCount`, `Papers.arxiv_2405_12321.pairBlockCount_def`,
  `pairBlockCount_eq_card_filter`, `pairBlockCount_map`
* `IsModifiedSteinerTriple`, `isModifiedSteinerTriple_iff`,
  `Papers.arxiv_2405_12321.isModifiedSteinerTriple_iff_three_way`
* `card_one_pairs_add_two_mul`, `two_mul_le_choose_two`,
  `Papers.arxiv_2405_12321.card_one_pairs`, `Papers.arxiv_2405_12321.three_mul_card_blocks`,
  `Papers.arxiv_2405_12321.three_dvd_choose_two_card`,
  `Papers.arxiv_2405_12321.card_blocks_eq_choose_two_div_three`,
  `Papers.arxiv_2405_12321.instIsModifiedSteinerTripleMap`,
  `Papers.arxiv_2405_12321.isModifiedSteinerTriple_map_iff`
* `Papers.arxiv_2405_12321.isModifiedSteinerTriple_zero_iff_isSteinerTriple`,
  `Papers.arxiv_2405_12321.isAdmissibleOrder_of_isModifiedSteinerTriple_zero`,
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_zero_fin_of_mod_six_eq_three`
* `instFintypeSubtypeIcc`, `triangularLatticeBlocks`,
  `Papers.arxiv_2405_12321.triangularLatticeBlocks_def`,
  `Papers.arxiv_2405_12321.mem_triangularLatticeBlocks_iff`,
  `Papers.arxiv_2405_12321.card_triangularLatticeBlocks`,
  `Papers.arxiv_2405_12321.pairBlockCount_triangularLatticeBlocks`,
  `Papers.arxiv_2405_12321.card_pairs_triangularLatticeBlocks_eq_pairCountByExt`,
  `Papers.arxiv_2405_12321.card_two_pairs_triangularLatticeBlocks_eq_card_sixtyRhombiIn`,
  `Papers.arxiv_2405_12321.instIsModifiedSteinerTripleTriangularLatticeBlocks`,
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_iccOne_triangular`,
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_fin_triangular`,
  `Papers.arxiv_2405_12321.pairCountTwo_three`,
  `Papers.arxiv_2405_12321.exists_modifiedSteinerTriple_fin_six_and_not_zero`
* `Papers.arxiv_2405_12321.pairCountTwo_eq_zero_of_le_two`,
  `Papers.arxiv_2405_12321.choose_two_lt_two_mul_pairCountTwo`,
  `Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_fin_pairCountTwo_self`,
  `Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_iccOne_pairCountTwo_self`,
  `Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_six_pairCountTwo_six`

## Source correspondence

* Section 1 (`line 92`): modified triple system interpretation of $T_m$ on $k = m(m + 1) / 2$
  vertices with $r = a_0(m) = a_2(m)$ (`Papers.arxiv_2405_12321.triangularLatticeBlocks`,
  `Papers.arxiv_2405_12321.instIsModifiedSteinerTripleTriangularLatticeBlocks`).
* Section 4, Question 5 (`\label{modifiedstsproblem}`, `lines 424–434`):
  `Papers.arxiv_2405_12321.IsModifiedSteinerTriple`,
  `Papers.arxiv_2405_12321.isModifiedSteinerTriple_iff_three_way`,
  `Papers.arxiv_2405_12321.isModifiedSteinerTriple_zero_iff_isSteinerTriple`,
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_iccOne_triangular`,
  `Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_fin_triangular`,
  `Papers.arxiv_2405_12321.exists_modifiedSteinerTriple_fin_six_and_not_zero`.

## Formalization notes

* Section 4 (`line 433` of `arXiv:2405.12321v1`) reuses the letter $n$: Question 5 (`line 430`)
  denotes the ground-set size by $|\mathcal{X}| = n$ ($\mathcal{X} = \{1, \ldots, n\}$), and the
  immediately following remark writes that when $n$ is a triangular number, such a system exists
  with $r = a_2(n)$ via equilateral triangles in $T_n$. As stated in Section 1 (`line 92`), an
  $m$-row triangular lattice $T_m$ has $|\mathcal{X}| = m(m + 1) / 2$ points and parameter
  $r = a_2(m)$ (`Papers.arxiv_2405_12321.exists_isModifiedSteinerTriple_iccOne_triangular`). Taken
  literally on $n$ points, $2\,a_2(n) > \binom{n}{2}$ for every $n \ge 3$
  (`choose_two_lt_two_mul_pairCountTwo`), so no modified Steiner triple system
  exists on $\{1, \ldots, n\}$ with $r = a_2(n)$ for any $n \ge 3$
  (`Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_iccOne_pairCountTwo_self`, and
  concretely at the triangular number $n = 6 = 3 \cdot 4 / 2$ where $a_2(6) = 48$ in
  `Papers.arxiv_2405_12321.not_exists_isModifiedSteinerTriple_six_pairCountTwo_six`).
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2405_12321

open Combinatorics Combinatorics.Grid

/-! ### Pair block multiplicity and modified Steiner triple systems -/

section ModifiedSteinerTriple

/-- Number of blocks in `blocks` containing `P` as a subset, defined without `DecidableEq V`. -/
noncomputable def pairBlockCount {V : Type*} (blocks : Finset (Finset V)) (P : Finset V) : ℕ :=
  Nat.card {B : Finset V // B ∈ blocks ∧ (P : Set V) ⊆ (B : Set V)}

/-- Definitional unfolding of `Combinatorics.Grid.pairBlockCount`. -/
theorem pairBlockCount_def {V : Type*} (blocks : Finset (Finset V)) (P : Finset V) :
    pairBlockCount blocks P =
      Nat.card {B : Finset V // B ∈ blocks ∧ (P : Set V) ⊆ (B : Set V)} := rfl

/-- Over a type with decidable equality, `pairBlockCount blocks P` equals the cardinality of
`blocks.filter (P ⊆ ·)`. -/
theorem pairBlockCount_eq_card_filter {V : Type*} [DecidableEq V]
    (blocks : Finset (Finset V)) (P : Finset V) :
    pairBlockCount blocks P = #(blocks.filter (P ⊆ ·)) := by
  rw [pairBlockCount_def]
  have heq : {B : Finset V // B ∈ blocks ∧ (P : Set V) ⊆ (B : Set V)} ≃
      ↥(blocks.filter (P ⊆ ·)) :=
    Equiv.subtypeEquivRight fun B ↦ by rw [Finset.mem_filter, Finset.coe_subset]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Transporting both the block family and the subset along an equivalence `e : V ≃ W` preserves
`pairBlockCount`. -/
@[simp, grind =] theorem pairBlockCount_map {V W : Type*} (e : V ≃ W)
    (blocks : Finset (Finset V)) (P : Finset V) :
    pairBlockCount (SteinerTriple.map e blocks) (P.map e.toEmbedding) =
      pairBlockCount blocks P := by
  rw [pairBlockCount_def, pairBlockCount_def]
  refine Nat.card_congr
    { toFun := fun B' ↦ ⟨B'.1.map e.symm.toEmbedding,
        SteinerTriple.mem_map_iff.mp B'.2.1, fun x hx ↦ ?_⟩
      invFun := fun B ↦ ⟨B.1.map e.toEmbedding,
        SteinerTriple.map_mem_map_iff.mpr B.2.1, fun y hy ↦ ?_⟩
      left_inv := fun B' ↦ Subtype.ext (e.finsetCongr.apply_symm_apply B'.1)
      right_inv := fun B ↦ Subtype.ext (e.finsetCongr.symm_apply_apply B.1) }
  · have hy : e x ∈ (P.map e.toEmbedding : Set W) :=
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, Finset.mem_coe.mp hx, rfl⟩)
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨e x, Finset.mem_coe.mp (B'.2.2 hy), by simp⟩)
  · rcases Finset.mem_map.mp (Finset.mem_coe.mp hy) with ⟨x, hx, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨x, Finset.mem_coe.mp (B.2.2 hx), rfl⟩)

/-- A finite family `blocks : Finset (Finset V)` on `[Fintype V]` is a *modified Steiner triple
system* with defect parameter `r : ℕ` if every block has cardinality `3`, every `2`-element subset
of `V` lies in at most `2` blocks, exactly `r` pairs lie in `0` blocks, and exactly `r` pairs lie
in `2` blocks. -/
class IsModifiedSteinerTriple {V : Type*} [Fintype V] (blocks : Finset (Finset V)) (r : ℕ) :
    Prop where
  /-- Every block in `blocks` has cardinality `3`. -/
  card_eq_three : ∀ B ∈ blocks, #B = 3
  /-- Every `2`-element subset of `V` is contained in at most `2` blocks of `blocks`. -/
  pairBlockCount_le_two :
    ∀ P ∈ (Finset.univ : Finset V).powersetCard 2, pairBlockCount blocks P ≤ 2
  /-- Exactly `r` of the `2`-element subsets of `V` lie in `0` blocks of `blocks`. -/
  card_zero_pairs :
    Nat.card {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 0} = r
  /-- Exactly `r` of the `2`-element subsets of `V` lie in `2` blocks of `blocks`. -/
  card_two_pairs :
    Nat.card {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 2} = r

/-- Explicit conjunction characterization of `Combinatorics.Grid.IsModifiedSteinerTriple`. -/
@[simp, grind =] theorem isModifiedSteinerTriple_iff {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) :
    IsModifiedSteinerTriple blocks r ↔
      (∀ B ∈ blocks, #B = 3) ∧
      (∀ P ∈ (Finset.univ : Finset V).powersetCard 2, pairBlockCount blocks P ≤ 2) ∧
      Nat.card {P : Finset V //
        P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 0} = r ∧
      Nat.card {P : Finset V //
        P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 2} = r :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4⟩, fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Three-way multiplicity characterization of `Combinatorics.Grid.IsModifiedSteinerTriple`:
every block has size `3`, `r` pairs lie in `0` blocks, `r` pairs lie in `2` blocks, and every
other `2`-element subset of `V` lies in `1` block. -/
theorem isModifiedSteinerTriple_iff_three_way {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) :
    IsModifiedSteinerTriple blocks r ↔
      (∀ B ∈ blocks, #B = 3) ∧
      Nat.card {P : Finset V //
        P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 0} = r ∧
      Nat.card {P : Finset V //
        P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 2} = r ∧
      ∀ P ∈ (Finset.univ : Finset V).powersetCard 2,
        pairBlockCount blocks P ≠ 0 → pairBlockCount blocks P ≠ 2 →
          pairBlockCount blocks P = 1 := by
  rw [isModifiedSteinerTriple_iff]
  refine ⟨fun ⟨hc, hle, h0, h2⟩ ↦ ⟨hc, h0, h2, fun P hP hn0 hn2 ↦ ?_⟩,
    fun ⟨hc, h0, h2, h1⟩ ↦ ⟨hc, fun P hP ↦ ?_, h0, h2⟩⟩
  · have := hle P hP; omega
  · by_cases hn0 : pairBlockCount blocks P = 0
    · omega
    · by_cases hn2 : pairBlockCount blocks P = 2
      · omega
      · have := h1 P hP hn0 hn2; omega

private lemma natCard_pairBlockCount_eq_filter {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (i : ℕ) :
    Nat.card {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = i} =
      #(((Finset.univ : Finset V).powersetCard 2).filter
        fun P ↦ pairBlockCount blocks P = i) := by
  have heq : {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = i} ≃
      ↥(((Finset.univ : Finset V).powersetCard 2).filter
        fun P ↦ pairBlockCount blocks P = i) :=
    Equiv.subtypeEquivRight fun P ↦ by rw [Finset.mem_filter]
  rw [Nat.card_congr heq, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Partition identity over all `2`-subsets of `V`: in a modified Steiner triple system with
parameter `r`, the number of `1`-block pairs plus `2 * r` equals `(Fintype.card V).choose 2`. -/
theorem card_one_pairs_add_two_mul {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) [hM : IsModifiedSteinerTriple blocks r] :
    Nat.card {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 1} + 2 * r =
      (Fintype.card V).choose 2 := by
  have h0 := hM.card_zero_pairs; have h2 := hM.card_two_pairs
  rw [natCard_pairBlockCount_eq_filter] at h0 h2 ⊢
  set pairs := (Finset.univ : Finset V).powersetCard 2
  have hpairs : #pairs = (Fintype.card V).choose 2 := by
    rw [Finset.card_powersetCard, Finset.card_univ]
  have hpart : #(pairs.filter fun P ↦ pairBlockCount blocks P = 0) +
      #(pairs.filter fun P ↦ pairBlockCount blocks P = 1) +
      #(pairs.filter fun P ↦ pairBlockCount blocks P = 2) = #pairs := by
    rw [Finset.card_filter, Finset.card_filter, Finset.card_filter,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun P hP ↦ ?_).trans
      (by rw [Finset.sum_const, smul_eq_mul, mul_one])
    have := hM.pairBlockCount_le_two P hP; split_ifs <;> omega
  omega

/-- Upper bound `2 * r ≤ (Fintype.card V).choose 2` on the defect parameter `r` of a modified
Steiner triple system on `V`. -/
theorem two_mul_le_choose_two {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) [IsModifiedSteinerTriple blocks r] :
    2 * r ≤ (Fintype.card V).choose 2 := by
  have := card_one_pairs_add_two_mul blocks r; omega

/-- In a modified Steiner triple system with parameter `r` on `V`, exactly
`(Fintype.card V).choose 2 - 2 * r` pairs of points lie in a unique block. -/
theorem card_one_pairs {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) [IsModifiedSteinerTriple blocks r] :
    Nat.card {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = 1} =
      (Fintype.card V).choose 2 - 2 * r := by
  have := card_one_pairs_add_two_mul blocks r; omega

/-- Double-counting identity `3 * #blocks = (Fintype.card V).choose 2` for a modified Steiner
triple system on `V`, independent of the defect parameter `r`. -/
theorem three_mul_card_blocks {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) [hM : IsModifiedSteinerTriple blocks r] :
    3 * #blocks = (Fintype.card V).choose 2 := by
  classical
  have hsum := card_one_pairs_add_two_mul blocks r
  have h2 := hM.card_two_pairs
  rw [natCard_pairBlockCount_eq_filter] at hsum h2
  set pairs := (Finset.univ : Finset V).powersetCard 2
  have h1 : #(pairs.filter fun P ↦ pairBlockCount blocks P = 1) +
      2 * #(pairs.filter fun P ↦ pairBlockCount blocks P = 2) =
      (Fintype.card V).choose 2 := by omega
  have hleft : #(pairs.filter fun P ↦ pairBlockCount blocks P = 1) +
      2 * #(pairs.filter fun P ↦ pairBlockCount blocks P = 2) =
      ∑ P ∈ pairs, ∑ B ∈ blocks, if P ⊆ B then 1 else 0 := by
    simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have hle := hM.pairBlockCount_le_two P hP
    have hcnt : (∑ B ∈ blocks, if P ⊆ B then 1 else 0) = pairBlockCount blocks P := by
      rw [pairBlockCount_eq_card_filter, Finset.card_filter]
    rw [hcnt]; split_ifs <;> omega
  have hright : (∑ B ∈ blocks, ∑ P ∈ pairs, if P ⊆ B then 1 else 0) = 3 * #blocks := by
    have hB_sum : ∀ B ∈ blocks, (∑ P ∈ pairs, if P ⊆ B then 1 else 0) = 3 := fun B hB ↦ by
      have hfilt : pairs.filter (· ⊆ B) = B.powersetCard 2 := by
        ext P; simp only [pairs, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
          true_and]
        exact and_comm
      rw [← Finset.card_filter, hfilt, Finset.card_powersetCard, hM.card_eq_three B hB]; decide
    rw [Finset.sum_congr rfl hB_sum, Finset.sum_const, smul_eq_mul, mul_comm]
  exact hright.symm.trans (Finset.sum_comm.trans (hleft.symm.trans h1))

/-- Necessary divisibility condition `3 ∣ (Fintype.card V).choose 2` for the existence of a
modified Steiner triple system on `V`. -/
theorem three_dvd_choose_two_card {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) [IsModifiedSteinerTriple blocks r] :
    3 ∣ (Fintype.card V).choose 2 :=
  ⟨#blocks, (three_mul_card_blocks blocks r).symm⟩

/-- Exact block count `#blocks = (Fintype.card V).choose 2 / 3` for a modified Steiner triple
system on `V`. -/
theorem card_blocks_eq_choose_two_div_three {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) (r : ℕ) [IsModifiedSteinerTriple blocks r] :
    #blocks = (Fintype.card V).choose 2 / 3 := by
  have := three_mul_card_blocks blocks r; omega

private def pairSubtypeMapEquiv {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (blocks : Finset (Finset V)) (i : ℕ) :
    {P : Finset V //
      P ∈ (Finset.univ : Finset V).powersetCard 2 ∧ pairBlockCount blocks P = i} ≃
    {Q : Finset W //
      Q ∈ (Finset.univ : Finset W).powersetCard 2 ∧
        pairBlockCount (SteinerTriple.map e blocks) Q = i} where
  toFun P := ⟨P.1.map e.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp P.2.1).2]⟩,
    (pairBlockCount_map e blocks P.1).trans P.2.2⟩
  invFun Q := ⟨Q.1.map e.symm.toEmbedding,
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      by rw [Finset.card_map, (Finset.mem_powersetCard.mp Q.2.1).2]⟩, by
    have hmap : (Q.1.map e.symm.toEmbedding).map e.toEmbedding = Q.1 :=
      e.finsetCongr.apply_symm_apply Q.1
    rw [← pairBlockCount_map e blocks (Q.1.map e.symm.toEmbedding), hmap, Q.2.2]⟩
  left_inv P := Subtype.ext (e.finsetCongr.symm_apply_apply P.1)
  right_inv Q := Subtype.ext (e.finsetCongr.apply_symm_apply Q.1)

/-- Transporting a modified Steiner triple system along `e : V ≃ W` preserves
`IsModifiedSteinerTriple` with the same parameter `r`. -/
instance instIsModifiedSteinerTripleMap {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (blocks : Finset (Finset V)) (r : ℕ) [hM : IsModifiedSteinerTriple blocks r] :
    IsModifiedSteinerTriple (SteinerTriple.map e blocks) r where
  card_eq_three B' hB' := by
    rw [SteinerTriple.mem_map_iff] at hB'
    simpa using hM.card_eq_three _ hB'
  pairBlockCount_le_two Q hQ := by
    have hP : Q.map e.symm.toEmbedding ∈ (Finset.univ : Finset V).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
        by rw [Finset.card_map, (Finset.mem_powersetCard.mp hQ).2]⟩
    have hmap : (Q.map e.symm.toEmbedding).map e.toEmbedding = Q :=
      e.finsetCongr.apply_symm_apply Q
    rw [← hmap, pairBlockCount_map]
    exact hM.pairBlockCount_le_two _ hP
  card_zero_pairs :=
    (Nat.card_congr (pairSubtypeMapEquiv e blocks 0).symm).trans hM.card_zero_pairs
  card_two_pairs :=
    (Nat.card_congr (pairSubtypeMapEquiv e blocks 2).symm).trans hM.card_two_pairs

/-- Equivalence invariance of `Combinatorics.Grid.IsModifiedSteinerTriple` under
`SteinerTriple.map`. -/
@[grind =] theorem isModifiedSteinerTriple_map_iff {V W : Type*} [Fintype V] [Fintype W]
    (e : V ≃ W) (blocks : Finset (Finset V)) (r : ℕ) :
    IsModifiedSteinerTriple (SteinerTriple.map e blocks) r ↔
      IsModifiedSteinerTriple blocks r := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hsymm : SteinerTriple.map e.symm (SteinerTriple.map e blocks) = blocks := by
    ext B
    rw [SteinerTriple.mem_map_iff, Equiv.symm_symm, SteinerTriple.map_mem_map_iff]
  rw [← hsymm]
  exact instIsModifiedSteinerTripleMap e.symm (SteinerTriple.map e blocks) r

end ModifiedSteinerTriple

/-! ### Reduction to ordinary Steiner triple systems at $r = 0$ -/

section ZeroDefect

/-- A modified Steiner triple system with defect parameter `r = 0` on a finite type `V` is
equivalent to an ordinary Steiner triple system (`IsSteinerTriple`). -/
theorem isModifiedSteinerTriple_zero_iff_isSteinerTriple {V : Type*} [Fintype V]
    (blocks : Finset (Finset V)) :
    IsModifiedSteinerTriple blocks 0 ↔ IsSteinerTriple blocks := by
  classical
  rw [isModifiedSteinerTriple_iff, isSteinerTriple_iff, natCard_pairBlockCount_eq_filter,
    natCard_pairBlockCount_eq_filter, Finset.card_eq_zero, Finset.card_eq_zero,
    Finset.filter_eq_empty_iff, Finset.filter_eq_empty_iff]
  have hpair_card : ∀ {x y : V},
      pairBlockCount blocks ({x, y} : Finset V) = 1 ↔ ∃! B, B ∈ blocks ∧ x ∈ B ∧ y ∈ B := by
    intro x y
    have hcongr : Nat.card {B : Finset V // B ∈ blocks ∧ (({x, y} : Finset V) : Set V) ⊆ ↑B} =
        Nat.card {B : Finset V // B ∈ blocks ∧ x ∈ B ∧ y ∈ B} :=
      Nat.card_congr (Equiv.subtypeEquivRight fun B ↦ by
        rw [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
          Set.singleton_subset_iff]
        simp only [Finset.mem_coe])
    rw [pairBlockCount_def, hcongr, Nat.card_eq_one_iff_exists]
    exact ⟨fun ⟨⟨B, hB⟩, hu⟩ ↦ ⟨B, hB, fun C hC ↦ congrArg Subtype.val (hu ⟨C, hC⟩)⟩,
      fun ⟨B, hB, hu⟩ ↦ ⟨⟨B, hB⟩, fun ⟨C, hC⟩ ↦ Subtype.ext (hu C hC)⟩⟩
  refine ⟨fun ⟨hc, hle, h0, h2⟩ ↦ ⟨hc, fun x y hxy ↦ ?_⟩, fun ⟨hc, huniq⟩ ↦ ?_⟩
  · have hP : ({x, y} : Finset V) ∈ (Finset.univ : Finset V).powersetCard 2 :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hxy⟩
    have hle2 := hle _ hP; have hn0 := h0 hP; have hn2 := h2 hP
    exact hpair_card.mp (by omega)
  · have hall1 : ∀ P ∈ (Finset.univ : Finset V).powersetCard 2, pairBlockCount blocks P = 1 := by
      intro P hP
      rcases Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hP).2 with ⟨x, y, hxy, rfl⟩
      exact hpair_card.mpr (huniq hxy)
    exact ⟨hc, fun P hP ↦ by rw [hall1 P hP]; decide,
      fun P hP ↦ by rw [hall1 P hP]; decide,
      fun P hP ↦ by rw [hall1 P hP]; decide⟩

/-- Every modified Steiner triple system with `r = 0` on a nonempty finite type `V` has admissible
Steiner order (`Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3`). -/
theorem isAdmissibleOrder_of_isModifiedSteinerTriple_zero {V : Type*} [Fintype V] [Nonempty V]
    (blocks : Finset (Finset V)) [IsModifiedSteinerTriple blocks 0] :
    SteinerTriple.IsAdmissibleOrder (Fintype.card V) := by
  have : IsSteinerTriple blocks :=
    (isModifiedSteinerTriple_zero_iff_isSteinerTriple blocks).mp inferInstance
  exact SteinerTriple.isAdmissibleOrder_card blocks

/-- Every `n ≡ 3 [MOD 6]` admits a modified Steiner triple system with `r = 0` on `Fin n`. -/
theorem exists_isModifiedSteinerTriple_zero_fin_of_mod_six_eq_three {n : ℕ} (hn : n % 6 = 3) :
    ∃ blocks : Finset (Finset (Fin n)), IsModifiedSteinerTriple blocks 0 := by
  rcases SteinerTriple.exists_isSteinerTriple_fin_of_mod_six_eq_three hn with ⟨blocks, hS⟩
  exact ⟨blocks, (isModifiedSteinerTriple_zero_iff_isSteinerTriple blocks).mpr hS⟩

end ZeroDefect

/-! ### Triangular lattice realization ($N = m(m + 1) / 2$, $r = a_2(m)$) -/

section TriangularLatticeRealization

/-- Canonical `Fintype` instance on `{x : ℕ // a ≤ x ∧ x ≤ b}`, coinciding definitionally with
`Set.instFintypeIcc a b`. -/
instance instFintypeSubtypeIcc (a b : ℕ) : Fintype {x : ℕ // a ≤ x ∧ x ≤ b} :=
  Set.instFintypeIcc a b

private def subtypeIccOneEquivFin (n : ℕ) : {x : ℕ // 1 ≤ x ∧ x ≤ n} ≃ Fin n where
  toFun x := ⟨x.1 - 1, by omega⟩
  invFun i := ⟨i.1 + 1, by omega⟩
  left_inv x := Subtype.ext (by dsimp; omega)
  right_inv i := Fin.ext (Nat.add_sub_cancel i.1 1)

private lemma card_subtypeIccOne (n : ℕ) : Fintype.card {x : ℕ // 1 ≤ x ∧ x ≤ n} = n := by
  rw [Fintype.card_congr (subtypeIccOneEquivFin n), Fintype.card_fin]

/-- Block family of equilateral $3$-subsets of the $m$-row triangular lattice $T_m$, viewed on the
finite subtype `↥(triangularRowLattice m)` via `SteinerTriple.restrictBlocks`. -/
noncomputable def triangularLatticeBlocks (m : ℕ) :
    Finset (Finset ↥(triangularRowLattice m)) :=
  SteinerTriple.restrictBlocks (equilateralHyperedges m) (triangularRowLattice m)

/-- Definitional unfolding of `Combinatorics.Grid.triangularLatticeBlocks`. -/
theorem triangularLatticeBlocks_def (m : ℕ) :
    triangularLatticeBlocks m =
      SteinerTriple.restrictBlocks (equilateralHyperedges m) (triangularRowLattice m) := rfl

/-- Membership characterization for `Combinatorics.Grid.triangularLatticeBlocks`. -/
@[simp, grind =] theorem mem_triangularLatticeBlocks_iff {m : ℕ}
    {B : Finset ↥(triangularRowLattice m)} :
    B ∈ triangularLatticeBlocks m ↔
      B.map (Function.Embedding.subtype
        (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2))))) ∈
        equilateralHyperedges m := by
  rw [triangularLatticeBlocks_def, SteinerTriple.mem_restrictBlocks_iff]

private lemma map_subtype_univ_triangularRowLattice (m : ℕ) :
    (Finset.univ : Finset ↥(triangularRowLattice m)).map
      (Function.Embedding.subtype
        (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2))))) =
      triangularRowLattice m := by
  ext x
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Function.Embedding.coe_subtype,
    Subtype.exists, Finset.mem_coe, exists_prop, exists_eq_right]

/-- The restricted block family `triangularLatticeBlocks m` has cardinality
`triangularEquilateralCount m` ($\alpha(m)$). -/
@[simp, grind =] theorem card_triangularLatticeBlocks (m : ℕ) :
    #(triangularLatticeBlocks m) = triangularEquilateralCount m := by
  rw [triangularEquilateralCount_def]
  let emb := Function.Embedding.subtype
    (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2))))
  refine Finset.card_nbij (fun B ↦ B.map emb)
    (fun B hB ↦ Finset.mem_coe.mpr (mem_triangularLatticeBlocks_iff.mp (Finset.mem_coe.mp hB)))
    (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun E hE ↦ ?_)
  have hsub : E ⊆ (Finset.univ : Finset ↥(triangularRowLattice m)).map emb := by
    rw [map_subtype_univ_triangularRowLattice]
    exact (mem_equilateralHyperedges.mp (Finset.mem_coe.mp hE)).1
  rcases Finset.subset_map_iff.mp hsub with ⟨B, _, rfl⟩
  exact ⟨B, Finset.mem_coe.mpr (mem_triangularLatticeBlocks_iff.mpr (Finset.mem_coe.mp hE)), rfl⟩

/-- `pairBlockCount` on `triangularLatticeBlocks m` agrees with `pairEquilateralCount m` on the
embedded planar subset. -/
@[simp, grind =] theorem pairBlockCount_triangularLatticeBlocks (m : ℕ)
    (P : Finset ↥(triangularRowLattice m)) :
    pairBlockCount (triangularLatticeBlocks m) P =
      pairEquilateralCount m
        (P.map (Function.Embedding.subtype
          (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2)))))) := by
  classical
  rw [pairBlockCount_eq_card_filter, pairEquilateralCount_def]
  let emb := Function.Embedding.subtype
    (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2))))
  refine Finset.card_nbij (fun B ↦ B.map emb)
    (fun B hB ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun E hE ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, mem_triangularLatticeBlocks_iff] at hB
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hB.1, Finset.map_subset_map.mpr hB.2⟩)
  · rw [Finset.mem_coe, Finset.mem_filter] at hE
    have hsub : E ⊆ (Finset.univ : Finset ↥(triangularRowLattice m)).map emb := by
      rw [map_subtype_univ_triangularRowLattice]
      exact (mem_equilateralHyperedges.mp hE.1).1
    rcases Finset.subset_map_iff.mp hsub with ⟨B, _, rfl⟩
    refine ⟨B, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨mem_triangularLatticeBlocks_iff.mpr hE.1, Finset.map_subset_map.mp hE.2⟩), rfl⟩

private lemma map_subtype_subset_triangularRowLattice (m : ℕ)
    (P : Finset ↥(triangularRowLattice m)) :
    P.map (Function.Embedding.subtype
      (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2))))) ⊆
      triangularRowLattice m := by
  intro x hx
  rcases Finset.mem_map.mp hx with ⟨y, _, rfl⟩
  exact Finset.mem_coe.mp y.2

/-- For every multiplicity `i`, the number of `2`-subsets of `↥(triangularRowLattice m)` lying in
exactly `i` blocks of `triangularLatticeBlocks m` equals `pairCountByExt i m`. -/
theorem card_pairs_triangularLatticeBlocks_eq_pairCountByExt (i m : ℕ) :
    Nat.card {P : Finset ↥(triangularRowLattice m) //
      P ∈ (Finset.univ : Finset ↥(triangularRowLattice m)).powersetCard 2 ∧
        pairBlockCount (triangularLatticeBlocks m) P = i} =
      pairCountByExt i m := by
  classical
  rw [natCard_pairBlockCount_eq_filter, pairCountByExt_def]
  let emb := Function.Embedding.subtype
    (· ∈ (triangularRowLattice m : Set (EuclideanSpace ℝ (Fin 2))))
  refine Finset.card_nbij (fun P ↦ P.map emb)
    (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ Finset.map_inj.mp h) (fun Q hQ ↦ ?_)
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hP
    dsimp only
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨⟨map_subtype_subset_triangularRowLattice m P, by rw [Finset.card_map, hP.1.2]⟩,
      (pairBlockCount_triangularLatticeBlocks m P).symm.trans hP.2⟩
  · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hQ
    have hsub : Q ⊆ (Finset.univ : Finset ↥(triangularRowLattice m)).map emb := by
      rw [map_subtype_univ_triangularRowLattice]; exact hQ.1.1
    rcases Finset.subset_map_iff.mp hsub with ⟨P, hPsub, rfl⟩
    refine ⟨P, Finset.mem_coe.mpr (Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨hPsub, by simpa using hQ.1.2⟩, ?_⟩), rfl⟩
    rw [pairBlockCount_triangularLatticeBlocks, hQ.2]

/-- The number of `2`-block pairs in `triangularLatticeBlocks m` equals the number of
$60^\circ$–$120^\circ$ rhombi `#(sixtyRhombiIn m)` in $T_m$. -/
theorem card_two_pairs_triangularLatticeBlocks_eq_card_sixtyRhombiIn (m : ℕ) :
    Nat.card {P : Finset ↥(triangularRowLattice m) //
      P ∈ (Finset.univ : Finset ↥(triangularRowLattice m)).powersetCard 2 ∧
        pairBlockCount (triangularLatticeBlocks m) P = 2} =
      #(sixtyRhombiIn m) := by
  rw [card_pairs_triangularLatticeBlocks_eq_pairCountByExt, ← pairCountTwo_def,
    card_sixtyRhombiIn]

/-- The equilateral $3$-subsets of the $m$-row triangular lattice $T_m$ form a modified Steiner
triple system on `↥(triangularRowLattice m)` with defect parameter `pairCountTwo m` ($a_2(m)$). -/
instance instIsModifiedSteinerTripleTriangularLatticeBlocks (m : ℕ) :
    IsModifiedSteinerTriple (triangularLatticeBlocks m) (pairCountTwo m) where
  card_eq_three B hB := by
    rw [mem_triangularLatticeBlocks_iff, mem_equilateralHyperedges] at hB
    simpa using hB.2.card_eq_three
  pairBlockCount_le_two P hP := by
    rw [pairBlockCount_triangularLatticeBlocks]
    apply pairEquilateralCount_le_two
    rw [Finset.mem_powersetCard] at hP ⊢
    exact ⟨map_subtype_subset_triangularRowLattice m P, by rw [Finset.card_map, hP.2]⟩
  card_zero_pairs := by
    rw [card_pairs_triangularLatticeBlocks_eq_pairCountByExt, ← pairCountZero_def,
      pairCountZero_eq_pairCountTwo]
  card_two_pairs := by
    rw [card_pairs_triangularLatticeBlocks_eq_pairCountByExt, ← pairCountTwo_def]

/-- For every $m \in \mathbb{N}$, `Fin (m * (m + 1) / 2)` admits a modified Steiner triple system
with defect parameter `pairCountTwo m` ($a_2(m)$). -/
theorem exists_isModifiedSteinerTriple_fin_triangular (m : ℕ) :
    ∃ blocks : Finset (Finset (Fin (m * (m + 1) / 2))),
      IsModifiedSteinerTriple blocks (pairCountTwo m) := by
  have hcard : Fintype.card ↥(triangularRowLattice m) = Fintype.card (Fin (m * (m + 1) / 2)) := by
    rw [Fintype.card_coe, card_triangularRowLattice, Fintype.card_fin]
  let e : ↥(triangularRowLattice m) ≃ Fin (m * (m + 1) / 2) := Fintype.equivOfCardEq hcard
  exact ⟨SteinerTriple.map e (triangularLatticeBlocks m), inferInstance⟩

/-- For every $m \in \mathbb{N}$, the integer interval `{x : ℕ // 1 ≤ x ∧ x ≤ m * (m + 1) / 2}`
admits a modified Steiner triple system with defect parameter `pairCountTwo m` ($a_2(m)$). -/
theorem exists_isModifiedSteinerTriple_iccOne_triangular (m : ℕ) :
    ∃ blocks : Finset (Finset {x : ℕ // 1 ≤ x ∧ x ≤ m * (m + 1) / 2}),
      IsModifiedSteinerTriple blocks (pairCountTwo m) := by
  rcases exists_isModifiedSteinerTriple_fin_triangular m with ⟨blocks, _⟩
  exact ⟨SteinerTriple.map (subtypeIccOneEquivFin (m * (m + 1) / 2)).symm blocks, inferInstance⟩

/-- Exact value $a_2(3) = 3$ for the $3$-row triangular lattice $T_3$. -/
theorem pairCountTwo_three : pairCountTwo 3 = 3 := by
  rw [pairCountTwo_of_odd (by decide)]; decide

/-- Separation between modified and ordinary Steiner triple systems at order $6$: `Fin 6` admits a
modified Steiner triple system with $r = 3$ (from $T_3$, where $3 \cdot 4 / 2 = 6$ and
$a_2(3) = 3$), whereas no modified Steiner triple system with $r = 0$ exists on `Fin 6`. -/
theorem exists_modifiedSteinerTriple_fin_six_and_not_zero :
    (∃ blocks : Finset (Finset (Fin 6)), IsModifiedSteinerTriple blocks 3) ∧
      ¬ ∃ blocks : Finset (Finset (Fin 6)), IsModifiedSteinerTriple blocks 0 := by
  refine ⟨?_, ?_⟩
  · have hex := exists_isModifiedSteinerTriple_fin_triangular 3
    rwa [show 3 * (3 + 1) / 2 = 6 by decide, pairCountTwo_three] at hex
  · rintro ⟨blocks, h0⟩
    exact SteinerTriple.not_exists_isSteinerTriple_fin_six
      ⟨blocks, (isModifiedSteinerTriple_zero_iff_isSteinerTriple blocks).mp h0⟩

end TriangularLatticeRealization

/-! ### Nonexistence for the literal $r = a_2(n)$ parameterization on $n \ge 3$ points -/

section LiteralParameterDisproof

/-- For $n \le 2$, $a_2(n) = 0$ (showing sharpness of the $3 \le n$ threshold in
`Combinatorics.Grid.choose_two_lt_two_mul_pairCountTwo`). -/
theorem pairCountTwo_eq_zero_of_le_two {n : ℕ} (hn : n ≤ 2) : pairCountTwo n = 0 := by
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl
  · rw [pairCountTwo_of_even (by decide)]; decide
  · rw [pairCountTwo_of_odd (by decide)]; decide
  · rw [pairCountTwo_of_even (by decide)]; decide

/-- For every $n \ge 3$, twice $a_2(n)$ strictly exceeds $\binom{n}{2}$. -/
theorem choose_two_lt_two_mul_pairCountTwo {n : ℕ} (hn : 3 ≤ n) :
    n.choose 2 < 2 * pairCountTwo n := by
  have hchoose : 2 * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring,
        Nat.mul_div_right _ (by decide)]
    · rw [show 2 * k + 1 - 1 = 2 * k by omega,
        show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring,
        Nat.mul_div_right _ (by decide)]
  suffices h32 : 16 * (2 * n.choose 2) < 2 * (32 * pairCountTwo n) by omega
  rw [hchoose]
  rcases Nat.even_or_odd n with heven | hodd
  · have h32 := thirtyTwo_mul_pairCountTwo_of_even heven
    rcases heven with ⟨k, rfl⟩
    have hk2 : 2 ≤ k := by omega
    set m := k - 2
    have hkm : k = m + 2 := by omega
    rw [hkm] at h32 ⊢
    rw [h32, show m + 2 + (m + 2) - 1 = 2 * m + 3 by omega,
      show m + 2 + (m + 2) - 2 = 2 * m + 2 by omega,
      show m + 2 + (m + 2) = 2 * m + 4 by omega]
    nlinarith [sq_nonneg (m ^ 2), mul_nonneg (Nat.zero_le m) (sq_nonneg m)]
  · have h32 := thirtyTwo_mul_pairCountTwo_of_odd hodd
    rcases hodd with ⟨k, rfl⟩
    have hk1 : 1 ≤ k := by omega
    rw [show 2 * k + 1 - 1 = 2 * k by omega] at h32 ⊢
    rw [h32]
    nlinarith

/-- For every $n \ge 3$, no modified Steiner triple system exists on `Fin n` with defect parameter
`pairCountTwo n` ($a_2(n)$). -/
theorem not_exists_isModifiedSteinerTriple_fin_pairCountTwo_self {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ blocks : Finset (Finset (Fin n)), IsModifiedSteinerTriple blocks (pairCountTwo n) := by
  rintro ⟨blocks, _⟩
  have hle := two_mul_le_choose_two blocks (pairCountTwo n)
  rw [Fintype.card_fin] at hle
  have hlt := choose_two_lt_two_mul_pairCountTwo hn
  omega

/-- For every $n \ge 3$, no modified Steiner triple system exists on
`{x : ℕ // 1 ≤ x ∧ x ≤ n}` with defect parameter `pairCountTwo n` ($a_2(n)$). -/
theorem not_exists_isModifiedSteinerTriple_iccOne_pairCountTwo_self {n : ℕ} (hn : 3 ≤ n) :
    ¬ ∃ blocks : Finset (Finset {x : ℕ // 1 ≤ x ∧ x ≤ n}),
      IsModifiedSteinerTriple blocks (pairCountTwo n) := by
  rintro ⟨blocks, _⟩
  have hle := two_mul_le_choose_two blocks (pairCountTwo n)
  rw [card_subtypeIccOne] at hle
  have hlt := choose_two_lt_two_mul_pairCountTwo hn
  omega

/-- Concrete counterexample at the triangular number $n = 6 = 3 \cdot 4 / 2$: $a_2(6) = 48$, and
no modified Steiner triple system exists on `{x : ℕ // 1 ≤ x ∧ x ≤ 6}` with $r = a_2(6)$. -/
theorem not_exists_isModifiedSteinerTriple_six_pairCountTwo_six :
    (∃ m : ℕ, 1 ≤ m ∧ 6 = m * (m + 1) / 2) ∧
      pairCountTwo 6 = 48 ∧
      ¬ ∃ blocks : Finset (Finset {x : ℕ // 1 ≤ x ∧ x ≤ 6}),
        IsModifiedSteinerTriple blocks (pairCountTwo 6) :=
  ⟨⟨3, by decide, by decide⟩,
    by rw [pairCountTwo_of_even (by decide)]; decide,
    not_exists_isModifiedSteinerTriple_iccOne_pairCountTwo_self (by decide)⟩

end LiteralParameterDisproof

end Papers.arxiv_2405_12321

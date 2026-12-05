module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan F. Pulido, José L. Ramírez, Andrés R.
   Vindas-Meléndez, "Generating Trees and Fibonacci Polyominoes", arXiv:2411.17812,
   https://arxiv.org/abs/2411.17812v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17812.WordBijections
public import Papers.arxiv_2411_17812.BargraphGeometry

/-!
# $p$-Fibonacci Polyominoes, Parameter Sums, and Bijections

This module connects the combinatorial theory of $p$-Fibonacci words (`WordsAndTrees`,
`WordBijections`) with the planar lattice geometry of bargraphs (`BargraphGeometry`), formalizing
the $p$-Fibonacci polyominoes $\mathcal{B}_n^{(p)}$, $\mathcal{B}_n^{(p,i)}$, and
$\mathcal{B}^{(p)}$ from *Generating Trees and Fibonacci Polyominoes* (Pulido, Ramírez, and
Vindas-Meléndez, `arXiv:2411.17812v1`).

## Main declarations

- `fibPolyominoesOfLen`, `fibPolyominoesLastCol`, `IsFibPolyomino`,
  `isPolyomino_of_mem_fibPolyominoesOfLen`, `fibWordsPolyominoEquiv`,
  `fibWordsPolyominoLastColEquiv`, `card_fibPolyominoesOfLen_eq_genFibNat`,
  `fibPolyominoesOfLen_eq_biUnion_lastCol`, `pairwiseDisjoint_fibPolyominoesLastCol`:
  bargraph polyomino sets $\mathcal{B}_n^{(p)}$ and $\mathcal{B}_n^{(p,i)}$, grid connectivity,
  word–polyomino bijections, exact enumeration $|\mathcal{B}_n^{(p)}| = F_{p,n+1}$, and the
  disjoint last-column partition.
- `fibPolyLastColCase1Equiv`, `fibPolyLastColCase1_params`, `fibPolyLastColCase2Equiv`,
  `fibPolyLastColCase2_params`, `fibPolyLastCol_one_params`:
  suffix decompositions for $\mathcal{B}_{n+1}^{(p,i)}$ ($1 \le i \le p - 1$) and
  $\mathcal{B}_{n+1}^{(p,p)}$, together with exact shifts for area, semi-perimeter, and inner
  points.
- `totalArea`, `totalSper`, `totalInn`, `totalArea_add_genFibNat_eq`,
  `genFib_succ_eq_totalInn_add_totalSper_sub_totalArea`,
  `genFibNat_succ_eq_totalInn_add_totalSper_sub_totalArea`:
  aggregate sequences $a_p(n), s_p(n), i_p(n)$, the Pick–Fibonacci identity
  $F_{p,n+1} = i_p(n) + s_p(n) - a_p(n)$, and numerical benchmarks.
- `fibPolyominoesOfArea`, `fibPolyFixedAreaCount`, `fibWordsOfAreaPolyominoEquiv`,
  `fibPolyAreaCompositionEquiv`, `fibPolyFixedAreaCount_eq_card_compositions`,
  `fibPolyFixedAreaCount_two_nine`, `fibWordsOfArea_two_nine_eq`, `fibPolyLenBinaryEquiv`,
  `card_fibPolyominoesOfLen_eq_generatingTreeLevels`:
  fixed-area polyominoes $d_p(n)$, the bijection to compositions with parts in $A_p$, the
  correction of Table 2 at $(p, n) = (2, 9)$, and the chained family of bijections.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.17812v1`):
- Section 1 (lines 173–183, Figure 3 `\label{poliminoes4}`): `fibPolyominoesOfLen`,
  `isPolyomino_of_mem_fibPolyominoesOfLen`, `card_fibPolyominoesOfLen_eq_genFibNat`,
  `fibPolyominoesOfLen_three_four_card`.
- Section 2 (`\label{EqFibo}`, lines 216–225) and Tables 1, 3, 4: `totalArea`, `totalSper`,
  `totalInn`, `genFib_succ_eq_totalInn_add_totalSper_sub_totalArea`,
  `benchmark_eqFibo_four_five`, and table verification theorems.
- Subsection 2.1 (lines 231–256, Figure 5 `\label{p1}`): `fibPolyominoesLastCol`,
  `fibPolyominoesOfLen_eq_biUnion_lastCol`, `fibPolyLastColCase1Equiv`,
  `fibPolyLastColCase1_params`, `fibPolyLastColCase2Equiv`, `fibPolyLastColCase2_params`,
  `fibPolyLastCol_one_params`.
- Subsubsection 2.2.2 (`\label{fixed area}`, Table 2 `\label{tablecompositions}`):
  `fibPolyominoesOfArea`, `fibPolyFixedAreaCount`, `fibPolyAreaCompositionEquiv`,
  `fibPolyFixedAreaCount_eq_card_compositions`, `fibPolyFixedAreaCount_two_nine`,
  `fibWordsOfArea_two_nine_eq`.
- Subsection 2.4 (`\label{Bij}`, Figure 8): `fibPolyLenBinaryEquiv`,
  `card_fibPolyominoesOfLen_eq_generatingTreeLevels`.

## Formalization Notes

- Subsubsection 2.2.2, Table 2 (`\label{tablecompositions}`, line 388): the printed entry for
  $d_2(9)$ is `4`, whereas the exact count of $2$-Fibonacci polyominoes of area $9$ is `5`
  (`fibPolyFixedAreaCount_two_nine` and `fibPolyFixedAreaCount_two_nine_ne_four`), realized by the
  five words `[2,1,2,1,2,1]`, `[2,1,2,2,2]`, `[2,2,1,2,2]`, `[2,2,2,1,2]`, and `[2,2,2,2,1]`
  (`fibWordsOfArea_two_nine_eq`), corresponding to compositions `[3,3,3]`, `[3,2,2,2]`,
  `[2,3,2,2]`, `[2,2,3,2]`, and `[2,2,2,3]` with parts in $A_2 = \{2, 3\}$. Adjacent entries in
  Table 2 match `fibPolyFixedAreaCount`.
-/

@[expose] public section

namespace Papers.arxiv_2411_17812

section FibPolyominoes

/-- The finite set $\mathcal{B}_n^{(p)}$ of $p$-Fibonacci polyominoes with $n$ columns,
realized as `bargraphCells` of length-$n$ $p$-Fibonacci words. -/
def fibPolyominoesOfLen (p n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (fibWordsOfLen p n).image bargraphCells

/-- Definitional unfolding of `fibPolyominoesOfLen`. -/
lemma fibPolyominoesOfLen_def (p n : ℕ) :
    fibPolyominoesOfLen p n = (fibWordsOfLen p n).image bargraphCells := rfl

/-- Membership characterization for `fibPolyominoesOfLen p n` in terms of `fibWordsOfLen p n`. -/
lemma mem_fibPolyominoesOfLen_iff_mem_fibWordsOfLen {p n : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ fibPolyominoesOfLen p n ↔ ∃ u ∈ fibWordsOfLen p n, bargraphCells u = P :=
  Finset.mem_image

/-- Membership characterization for `fibPolyominoesOfLen p n`. -/
@[simp, grind =]
lemma mem_fibPolyominoesOfLen {p n : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ fibPolyominoesOfLen p n ↔ ∃ u, IsFibWord p u ∧ u.length = n ∧ bargraphCells u = P := by
  simp only [fibPolyominoesOfLen_def, Finset.mem_image, mem_fibWordsOfLen, and_assoc]

/-- The only length-$0$ $p$-Fibonacci polyomino is the empty cell configuration. -/
@[simp, grind =]
lemma fibPolyominoesOfLen_zero (p : ℕ) : fibPolyominoesOfLen p 0 = {∅} := by
  simp [fibPolyominoesOfLen_def]

/-- The finite set $\mathcal{B}_n^{(p,i)}$ of $p$-Fibonacci polyominoes with $n$ columns whose
last column has height $i$. -/
def fibPolyominoesLastCol (p n i : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (fibWordsLastCol p n i).image bargraphCells

/-- Definitional unfolding of `fibPolyominoesLastCol`. -/
lemma fibPolyominoesLastCol_def (p n i : ℕ) :
    fibPolyominoesLastCol p n i = (fibWordsLastCol p n i).image bargraphCells := rfl

/-- Membership characterization for `fibPolyominoesLastCol` in terms of `fibWordsLastCol`. -/
lemma mem_fibPolyominoesLastCol_iff_mem_fibWordsLastCol {p n i : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ fibPolyominoesLastCol p n i ↔ ∃ u ∈ fibWordsLastCol p n i, bargraphCells u = P :=
  Finset.mem_image

/-- Membership characterization for `fibPolyominoesLastCol p n i`. -/
@[simp, grind =]
lemma mem_fibPolyominoesLastCol {p n i : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ fibPolyominoesLastCol p n i ↔
      ∃ u, IsFibWord p u ∧ u.length = n ∧ u.getLast? = some i ∧ bargraphCells u = P := by
  simp only [fibPolyominoesLastCol_def, Finset.mem_image, mem_fibWordsLastCol, and_assoc]

/-- There are no length-$0$ $p$-Fibonacci polyominoes with a last column of height $i$. -/
@[simp]
lemma fibPolyominoesLastCol_zero (p i : ℕ) : fibPolyominoesLastCol p 0 i = ∅ := by
  ext P
  simp only [mem_fibPolyominoesLastCol, Finset.notMem_empty, iff_false, not_exists, not_and]
  intro u _ hlen hlast _
  have hnil : u = [] := List.length_eq_zero_iff.mp hlen
  subst hnil
  simp at hlast

/-- The unique length-$1$ $p$-Fibonacci polyomino with last column $p$ is the single column of
height $p$. -/
@[simp]
lemma fibPolyominoesLastCol_one_self (p : ℕ) :
    fibPolyominoesLastCol p 1 p = {bargraphCells [p]} := by
  simp [fibPolyominoesLastCol_def]

/-- No length-$1$ $p$-Fibonacci polyomino has last column height `i ≠ p`. -/
@[simp]
lemma fibPolyominoesLastCol_one_of_ne {p i : ℕ} (hi : i ≠ p) :
    fibPolyominoesLastCol p 1 i = ∅ := by
  simp [fibPolyominoesLastCol_def, fibWordsLastCol_one_of_ne hi]

/-- Predicate asserting that `P` belongs to
$\mathcal{B}^{(p)} = \bigcup_{n \ge 0} \mathcal{B}_n^{(p)}$. -/
def IsFibPolyomino (p : ℕ) (P : Finset (ℤ × ℤ)) : Prop :=
  ∃ n, P ∈ fibPolyominoesOfLen p n

/-- Definitional unfolding of `IsFibPolyomino`. -/
lemma isFibPolyomino_def (p : ℕ) (P : Finset (ℤ × ℤ)) :
    IsFibPolyomino p P ↔ ∃ n, P ∈ fibPolyominoesOfLen p n := Iff.rfl

/-- A configuration `P` is a $p$-Fibonacci polyomino if and only if it is `bargraphCells u` for
some $p$-Fibonacci word `u`. -/
lemma isFibPolyomino_iff_exists_isFibWord (p : ℕ) (P : Finset (ℤ × ℤ)) :
    IsFibPolyomino p P ↔ ∃ u, IsFibWord p u ∧ bargraphCells u = P := by
  rw [isFibPolyomino_def]
  constructor
  · rintro ⟨n, hP⟩
    rcases mem_fibPolyominoesOfLen.mp hP with ⟨u, hu, _, hPu⟩
    exact ⟨u, hu, hPu⟩
  · rintro ⟨u, hu, hPu⟩
    exact ⟨u.length, mem_fibPolyominoesOfLen.mpr ⟨u, hu, rfl, hPu⟩⟩

/-- Every $p$-Fibonacci polyomino of positive length (`p ≥ 1`, `n ≥ 1`) is a connected grid
polyomino in the sense of `Combinatorics.Grid.IsPolyomino`. -/
theorem isPolyomino_of_mem_fibPolyominoesOfLen {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    {P : Finset (ℤ × ℤ)} (hP : P ∈ fibPolyominoesOfLen p n) :
    Combinatorics.Grid.IsPolyomino P := by
  rcases mem_fibPolyominoesOfLen.mp hP with ⟨u, hu, hlen, rfl⟩
  have hne : u ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  exact isPolyomino_bargraphCells hne fun c hc ↦ hu.pos_of_mem hp hc

/-- Every nonempty $p$-Fibonacci polyomino (`p ≥ 1`) is a connected grid polyomino. -/
theorem isPolyomino_of_isFibPolyomino {p : ℕ} (hp : 1 ≤ p) {P : Finset (ℤ × ℤ)}
    (hP : IsFibPolyomino p P) (hne : P.Nonempty) :
    Combinatorics.Grid.IsPolyomino P := by
  rcases (isFibPolyomino_def p P).mp hP with ⟨n, hn⟩
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [fibPolyominoesOfLen_zero, Finset.mem_singleton] at hn
    subst hn
    exact (Finset.not_nonempty_empty hne).elim
  · exact isPolyomino_of_mem_fibPolyominoesOfLen hp (Nat.pos_of_ne_zero hn0) hn

private lemma injOn_bargraphCells_isFibWord {p : ℕ} (hp : 1 ≤ p) :
    Set.InjOn bargraphCells { u : List ℕ | IsFibWord p u } := by
  intro u hu v hv heq
  exact (bargraphCells_eq_iff (fun c hc ↦ hu.pos_of_mem hp hc)
    (fun c hc ↦ hv.pos_of_mem hp hc)).mp heq

/-- `bargraphCells` is injective on `fibWordsOfLen p n` for `p ≥ 1`. -/
lemma injOn_bargraphCells_fibWordsOfLen {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Set.InjOn bargraphCells (fibWordsOfLen p n : Set (List ℕ)) := by
  intro u hu v hv heq
  exact injOn_bargraphCells_isFibWord hp (mem_fibWordsOfLen.mp hu).1
    (mem_fibWordsOfLen.mp hv).1 heq

/-- `bargraphCells` is injective on `fibWordsLastCol p n i` for `p ≥ 1`. -/
lemma injOn_bargraphCells_fibWordsLastCol {p : ℕ} (hp : 1 ≤ p) (n i : ℕ) :
    Set.InjOn bargraphCells (fibWordsLastCol p n i : Set (List ℕ)) := by
  intro u hu v hv heq
  exact injOn_bargraphCells_isFibWord hp (mem_fibWordsLastCol.mp hu).1
    (mem_fibWordsLastCol.mp hv).1 heq

/-- `bargraphCells` is injective on `fibWordsOfArea p n` for `p ≥ 1`. -/
lemma injOn_bargraphCells_fibWordsOfArea {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    Set.InjOn bargraphCells (fibWordsOfArea p n : Set (List ℕ)) := by
  intro u hu v hv heq
  exact injOn_bargraphCells_isFibWord hp ((mem_fibWordsOfArea hp).mp hu).1
    ((mem_fibWordsOfArea hp).mp hv).1 heq

/-- Recovers column heights `u` from a bargraph cell configuration `P = bargraphCells u`
supported at heights `≥ 1` by counting cells in each column `0 ≤ k < |{c ∈ P : c.2 = 0}|`. -/
def bargraphColumnHeights (P : Finset (ℤ × ℤ)) : List ℕ :=
  (List.range (P.filter fun c ↦ c.2 = 0).card).map fun k : ℕ ↦
    (P.filter fun c ↦ c.1 = (k : ℤ)).card

private lemma filter_snd_zero_bargraphCells {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    ((bargraphCells u).filter fun c ↦ c.2 = 0).card = u.length := by
  have heq : (bargraphCells u).filter (fun c ↦ c.2 = 0) =
      (Finset.range u.length).image fun k : ℕ ↦ ((k : ℤ), (0 : ℤ)) := by
    ext c
    simp only [Finset.mem_filter, mem_bargraphCells, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k, hk, hc1, _, _⟩, hc2⟩
      exact ⟨k, hk, Prod.ext hc1.symm hc2.symm⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨⟨k, hk, rfl, le_rfl, ?_⟩, rfl⟩
      exact Nat.cast_pos.mpr (hu _ (List.getElem_mem hk))
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    have h1 := congrArg Prod.fst h
    omega), Finset.card_range]

private lemma filter_fst_bargraphCells_card {u : List ℕ} {k : ℕ} (hk : k < u.length) :
    ((bargraphCells u).filter fun c ↦ c.1 = (k : ℤ)).card = u[k] := by
  have heq : (bargraphCells u).filter (fun c ↦ c.1 = (k : ℤ)) =
      (Finset.range u[k]).image fun y : ℕ ↦ ((k : ℤ), (y : ℤ)) := by
    ext c
    simp only [Finset.mem_filter, mem_bargraphCells, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨k', hk', hc1, hy0, hyk⟩, hck⟩
      have hkk' : k' = k := by omega
      subst hkk'
      refine ⟨c.2.toNat, ?_, Prod.ext hck.symm (Int.toNat_of_nonneg hy0)⟩
      exact_mod_cast (by omega : (c.2.toNat : ℤ) < (u[k'] : ℤ))
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨k, hk, rfl, by omega, by omega⟩, rfl⟩
  rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ by
    have h2 := congrArg Prod.snd h
    omega), Finset.card_range]

/-- Recovering column heights via `bargraphColumnHeights` inverts `bargraphCells` on lists of
positive column heights. -/
lemma bargraphColumnHeights_bargraphCells {u : List ℕ} (hu : ∀ c ∈ u, 1 ≤ c) :
    bargraphColumnHeights (bargraphCells u) = u := by
  rw [bargraphColumnHeights, filter_snd_zero_bargraphCells hu]
  refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
  rw [List.getElem_map, List.getElem_range]
  exact filter_fst_bargraphCells_card hk2

/-- Bijection between a `Finset (List ℕ)` of positive column lists and its `bargraphCells`
image. -/
def bargraphImageEquiv (S : Finset (List ℕ))
    (hpos : ∀ u ∈ S, ∀ c ∈ u, 1 ≤ c) : S ≃ S.image bargraphCells where
  toFun u := ⟨bargraphCells u.1, Finset.mem_image_of_mem bargraphCells u.2⟩
  invFun P := ⟨bargraphColumnHeights P.1, by
    obtain ⟨u, hu, hPu⟩ := Finset.mem_image.mp P.2
    rw [← hPu, bargraphColumnHeights_bargraphCells (hpos u hu)]
    exact hu⟩
  left_inv u := Subtype.ext (bargraphColumnHeights_bargraphCells (hpos u.1 u.2))
  right_inv P := Subtype.ext (by
    obtain ⟨u, hu, hPu⟩ := Finset.mem_image.mp P.2
    change bargraphCells (bargraphColumnHeights P.1) = P.1
    rw [← hPu, bargraphColumnHeights_bargraphCells (hpos u hu)])

/-- Bijection between length-$n$ $p$-Fibonacci words and length-$n$ $p$-Fibonacci polyominoes
for `p ≥ 1`. -/
def fibWordsPolyominoEquiv {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fibWordsOfLen p n ≃ fibPolyominoesOfLen p n :=
  bargraphImageEquiv (fibWordsOfLen p n) fun _ hu _ hc ↦
    (mem_fibWordsOfLen.mp hu).1.pos_of_mem hp hc

/-- Forward evaluation of `fibWordsPolyominoEquiv`. -/
@[simp]
lemma fibWordsPolyominoEquiv_apply_val {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (u : fibWordsOfLen p n) :
    ((fibWordsPolyominoEquiv hp n u).1 : Finset (ℤ × ℤ)) = bargraphCells u.1 :=
  rfl

/-- Bijection between length-$n$ $p$-Fibonacci words ending in `i` and length-$n$ $p$-Fibonacci
polyominoes with last column height `i`, for `p ≥ 1`. -/
def fibWordsPolyominoLastColEquiv {p : ℕ} (hp : 1 ≤ p) (n i : ℕ) :
    fibWordsLastCol p n i ≃ fibPolyominoesLastCol p n i :=
  bargraphImageEquiv (fibWordsLastCol p n i) fun _ hu _ hc ↦
    (mem_fibWordsLastCol.mp hu).1.pos_of_mem hp hc

/-- Forward evaluation of `fibWordsPolyominoLastColEquiv`. -/
@[simp]
lemma fibWordsPolyominoLastColEquiv_apply_val {p : ℕ} (hp : 1 ≤ p) (n i : ℕ)
    (u : fibWordsLastCol p n i) :
    ((fibWordsPolyominoLastColEquiv hp n i u).1 : Finset (ℤ × ℤ)) = bargraphCells u.1 :=
  rfl

/-- Exact enumeration of $p$-Fibonacci polyominoes of length $n$:
$|\mathcal{B}_n^{(p)}| = F_{p, n+1}$ for `p ≥ 1`. -/
theorem card_fibPolyominoesOfLen_eq_genFibNat {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (fibPolyominoesOfLen p n).card = genFibNat p (n + 1) := by
  have heq := Fintype.card_congr (fibWordsPolyominoEquiv hp n)
  simp only [Fintype.card_coe] at heq
  rw [← heq, card_fibWordsOfLen_eq_genFibNat hp n]

/-- Benchmark check: there are exactly `7` $3$-Fibonacci polyominoes of length `4`. -/
theorem fibPolyominoesOfLen_three_four_card : (fibPolyominoesOfLen 3 4).card = 7 := by
  have heq := Fintype.card_congr (fibWordsPolyominoEquiv (p := 3) (by omega) 4)
  simp only [Fintype.card_coe, fibWordsOfLen_three_four_card] at heq
  exact heq.symm

/-- For `p ≥ 1` and `n ≥ 1`, `fibPolyominoesOfLen p n` partitions as the union of
`fibPolyominoesLastCol p n i` over `i ∈ Finset.Icc 1 p`. -/
theorem fibPolyominoesOfLen_eq_biUnion_lastCol {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibPolyominoesOfLen p n = (Finset.Icc 1 p).biUnion (fibPolyominoesLastCol p n) := by
  ext P
  rw [mem_fibPolyominoesOfLen_iff_mem_fibWordsOfLen, fibWordsOfLen_eq_biUnion_lastCol hp hn,
    Finset.mem_biUnion]
  simp only [Finset.mem_biUnion, mem_fibPolyominoesLastCol_iff_mem_fibWordsLastCol]
  constructor
  · rintro ⟨u, ⟨i, hi, hu⟩, rfl⟩
    exact ⟨i, hi, u, hu, rfl⟩
  · rintro ⟨i, hi, u, hu, rfl⟩
    exact ⟨u, ⟨i, hi, hu⟩, rfl⟩

/-- The sets `fibPolyominoesLastCol p n i` are pairwise disjoint as `i` ranges over
`Finset.Icc 1 p`. -/
lemma pairwiseDisjoint_fibPolyominoesLastCol (p n : ℕ) :
    (Finset.Icc 1 p : Set ℕ).PairwiseDisjoint (fibPolyominoesLastCol p n) := by
  intro i hi j hj hij
  rw [Function.onFun, Finset.disjoint_left]
  intro P hPi hPj
  rcases mem_fibPolyominoesLastCol_iff_mem_fibWordsLastCol.mp hPi with ⟨u, hu, rfl⟩
  rcases mem_fibPolyominoesLastCol_iff_mem_fibWordsLastCol.mp hPj with ⟨v, hv, huv⟩
  have hp : 1 ≤ p := by
    have hi' := Finset.mem_Icc.mp (Finset.mem_coe.mp hi)
    omega
  have huv_eq : u = v :=
    injOn_bargraphCells_isFibWord hp (mem_fibWordsLastCol.mp hu).1
      (mem_fibWordsLastCol.mp hv).1 huv.symm
  subst huv_eq
  exact hij (Option.some.inj ((mem_fibWordsLastCol.mp hu).2.2.symm.trans
    (mem_fibWordsLastCol.mp hv).2.2))

/-- For `p ≥ 1` and `n ≥ 1`, the cardinality of `fibPolyominoesOfLen p n` is the sum of the
cardinalities of `fibPolyominoesLastCol p n i` over `i ∈ Finset.Icc 1 p`. -/
lemma card_fibPolyominoesOfLen_eq_sum_lastCol {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    (fibPolyominoesOfLen p n).card =
      ∑ i ∈ Finset.Icc 1 p, (fibPolyominoesLastCol p n i).card := by
  rw [fibPolyominoesOfLen_eq_biUnion_lastCol hp hn]
  exact Finset.card_biUnion fun i hi j hj hij ↦
    pairwiseDisjoint_fibPolyominoesLastCol p n hi hj hij

/-- If `n + i ≤ p` (`p ≥ 1`), then `fibPolyominoesLastCol p n i = ∅`. -/
lemma fibPolyominoesLastCol_eq_empty_of_lt {p n i : ℕ} (hp : 1 ≤ p) (h : n + i ≤ p) :
    fibPolyominoesLastCol p n i = ∅ := by
  rw [fibPolyominoesLastCol_def, fibWordsLastCol_eq_empty_of_lt hp h, Finset.image_empty]

end FibPolyominoes

section SuffixDecompositions

/-- Case 1 suffix decomposition (`1 ≤ i ≤ p - 1`, `n ≥ 1`): dropping the last column gives a
bijection from `fibPolyominoesLastCol p (n + 1) i` to `fibPolyominoesLastCol p n (i + 1)`. -/
def fibPolyLastColCase1Equiv {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) :
    fibPolyominoesLastCol p (n + 1) i ≃ fibPolyominoesLastCol p n (i + 1) :=
  (fibWordsPolyominoLastColEquiv hp (n + 1) i).symm.trans
    ((fibWordsLastColCase1Equiv hp hn hi1 hip).trans
      (fibWordsPolyominoLastColEquiv hp n (i + 1)))

/-- Exact parameter shifts for the Case 1 suffix bijection (`1 ≤ i ≤ p - 1`, `n ≥ 1`): appending
a column of height `i` to `Q ∈ B_n^{(p, i+1)}` shifts area by `i`, semi-perimeter by `1`, and
inner points by `i - 1`. -/
theorem fibPolyLastColCase1_params {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) (Q : fibPolyominoesLastCol p n (i + 1)) :
    let P := (fibPolyLastColCase1Equiv hp hn hi1 hip).symm Q
    polyominoArea P.1 = polyominoArea Q.1 + i ∧
      polyominoSper P.1 = polyominoSper Q.1 + 1 ∧
      polyominoInn P.1 = polyominoInn Q.1 + (i - 1) := by
  intro P
  set v : fibWordsLastCol p n (i + 1) :=
    (fibWordsPolyominoLastColEquiv hp n (i + 1)).symm Q
  have hv := mem_fibWordsLastCol.mp v.2
  have hv_ne : v.1 ≠ [] := by
    intro h
    have hlen := hv.2.1
    rw [h, List.length_nil] at hlen
    omega
  have hv_pos : ∀ c ∈ v.1, 1 ≤ c := fun c hc ↦ hv.1.pos_of_mem hp hc
  have hv_last : v.1.getLast hv_ne = i + 1 := by
    have h? := hv.2.2
    rw [List.getLast?_eq_some_getLast hv_ne, Option.some.injEq] at h?
    exact h?
  have hQ : Q.1 = bargraphCells v.1 :=
    (congrArg Subtype.val ((fibWordsPolyominoLastColEquiv hp n (i + 1)).apply_symm_apply Q)).symm
  have hP : P.1 = bargraphCells (v.1 ++ [i]) := rfl
  have hmin : min (v.1.getLast hv_ne) i = i := by
    rw [hv_last]
    exact min_eq_right (by omega)
  rw [hP, hQ]
  refine ⟨?_, ?_, ?_⟩
  · exact polyominoArea_bargraphCells_append_singleton v.1 i
  · rw [polyominoSper_bargraphCells_append_singleton hv_ne hv_pos hi1, hmin]
    omega
  · rw [polyominoInn_bargraphCells_append_singleton hv_ne i, hmin]

/-- Area shift for Case 1 suffix extension. -/
lemma polyominoArea_fibPolyLastColCase1_symm {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) (Q : fibPolyominoesLastCol p n (i + 1)) :
    polyominoArea ((fibPolyLastColCase1Equiv hp hn hi1 hip).symm Q).1 =
      polyominoArea Q.1 + i :=
  (fibPolyLastColCase1_params hp hn hi1 hip Q).1

/-- Semi-perimeter shift for Case 1 suffix extension. -/
lemma polyominoSper_fibPolyLastColCase1_symm {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) (Q : fibPolyominoesLastCol p n (i + 1)) :
    polyominoSper ((fibPolyLastColCase1Equiv hp hn hi1 hip).symm Q).1 =
      polyominoSper Q.1 + 1 :=
  (fibPolyLastColCase1_params hp hn hi1 hip Q).2.1

/-- Inner-point shift for Case 1 suffix extension. -/
lemma polyominoInn_fibPolyLastColCase1_symm {p n i : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (hi1 : 1 ≤ i) (hip : i ≤ p - 1) (Q : fibPolyominoesLastCol p n (i + 1)) :
    polyominoInn ((fibPolyLastColCase1Equiv hp hn hi1 hip).symm Q).1 =
      polyominoInn Q.1 + (i - 1) :=
  (fibPolyLastColCase1_params hp hn hi1 hip Q).2.2

/-- Case 2 suffix decomposition (`i = p`, `n ≥ 1`): dropping the last column of height `p` gives
a bijection from `fibPolyominoesLastCol p (n + 1) p` onto pairs `⟨j, Q⟩` with
`j ∈ Finset.Icc 1 p` and `Q ∈ fibPolyominoesLastCol p n j`. -/
def fibPolyLastColCase2Equiv {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibPolyominoesLastCol p (n + 1) p ≃
      (j : Finset.Icc 1 p) × fibPolyominoesLastCol p n j.1 :=
  (fibWordsPolyominoLastColEquiv hp (n + 1) p).symm.trans
    ((fibWordsLastColCase2Equiv hp hn).trans
      (Equiv.sigmaCongrRight fun j ↦ fibWordsPolyominoLastColEquiv hp n j.1))

/-- Exact parameter shifts for the Case 2 suffix bijection (`i = p`, `n ≥ 1`): appending a column
of height `p` to `Q ∈ B_n^{(p, j)}` shifts area by `p`, semi-perimeter by `p + 1 - j`, and inner
points by `j - 1`. -/
theorem fibPolyLastColCase2_params {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (j : Finset.Icc 1 p) (Q : fibPolyominoesLastCol p n j.1) :
    let P := (fibPolyLastColCase2Equiv hp hn).symm ⟨j, Q⟩
    polyominoArea P.1 = polyominoArea Q.1 + p ∧
      polyominoSper P.1 = polyominoSper Q.1 + (p + 1 - j.1) ∧
      polyominoInn P.1 = polyominoInn Q.1 + (j.1 - 1) := by
  intro P
  set v : fibWordsLastCol p n j.1 :=
    (fibWordsPolyominoLastColEquiv hp n j.1).symm Q
  have hv := mem_fibWordsLastCol.mp v.2
  have hv_ne : v.1 ≠ [] := by
    intro h
    have hlen := hv.2.1
    rw [h, List.length_nil] at hlen
    omega
  have hv_pos : ∀ c ∈ v.1, 1 ≤ c := fun c hc ↦ hv.1.pos_of_mem hp hc
  have hv_last : v.1.getLast hv_ne = j.1 := by
    have h? := hv.2.2
    rw [List.getLast?_eq_some_getLast hv_ne, Option.some.injEq] at h?
    exact h?
  have hj_icc := Finset.mem_Icc.mp j.2
  have hQ : Q.1 = bargraphCells v.1 :=
    (congrArg Subtype.val ((fibWordsPolyominoLastColEquiv hp n j.1).apply_symm_apply Q)).symm
  have hP : P.1 = bargraphCells (v.1 ++ [p]) := rfl
  have hmin : min (v.1.getLast hv_ne) p = j.1 := by
    rw [hv_last]
    exact min_eq_left hj_icc.2
  rw [hP, hQ]
  refine ⟨?_, ?_, ?_⟩
  · exact polyominoArea_bargraphCells_append_singleton v.1 p
  · rw [polyominoSper_bargraphCells_append_singleton hv_ne hv_pos hp, hmin]
  · rw [polyominoInn_bargraphCells_append_singleton hv_ne p, hmin]

/-- Area shift for Case 2 suffix extension. -/
lemma polyominoArea_fibPolyLastColCase2_symm {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (j : Finset.Icc 1 p) (Q : fibPolyominoesLastCol p n j.1) :
    polyominoArea ((fibPolyLastColCase2Equiv hp hn).symm ⟨j, Q⟩).1 =
      polyominoArea Q.1 + p :=
  (fibPolyLastColCase2_params hp hn j Q).1

/-- Semi-perimeter shift for Case 2 suffix extension. -/
lemma polyominoSper_fibPolyLastColCase2_symm {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (j : Finset.Icc 1 p) (Q : fibPolyominoesLastCol p n j.1) :
    polyominoSper ((fibPolyLastColCase2Equiv hp hn).symm ⟨j, Q⟩).1 =
      polyominoSper Q.1 + (p + 1 - j.1) :=
  (fibPolyLastColCase2_params hp hn j Q).2.1

/-- Inner-point shift for Case 2 suffix extension. -/
lemma polyominoInn_fibPolyLastColCase2_symm {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n)
    (j : Finset.Icc 1 p) (Q : fibPolyominoesLastCol p n j.1) :
    polyominoInn ((fibPolyLastColCase2Equiv hp hn).symm ⟨j, Q⟩).1 =
      polyominoInn Q.1 + (j.1 - 1) :=
  (fibPolyLastColCase2_params hp hn j Q).2.2

/-- Single-column base case (`n = 1, i = p`, `p ≥ 1`): the unique element of
`fibPolyominoesLastCol p 1 p` is `bargraphCells [p]`, with area `p`, semi-perimeter `p + 1`,
and `0` inner points. -/
theorem fibPolyLastCol_one_params {p : ℕ} (hp : 1 ≤ p) {P : Finset (ℤ × ℤ)}
    (hP : P ∈ fibPolyominoesLastCol p 1 p) :
    P = bargraphCells [p] ∧
      polyominoArea P = p ∧ polyominoSper P = p + 1 ∧ polyominoInn P = 0 := by
  rw [fibPolyominoesLastCol_one_self, Finset.mem_singleton] at hP
  subst hP
  exact ⟨rfl, polyominoArea_bargraphCells_singleton p,
    polyominoSper_bargraphCells_singleton hp, polyominoInn_bargraphCells_singleton p⟩

end SuffixDecompositions

section AggregateSequences

/-- The total area $a_p(n) = \sum_{P \in \mathcal{B}_n^{(p)}} \mathrm{area}(P)$ across all
$p$-Fibonacci polyominoes of length $n$. -/
def totalArea (p n : ℕ) : ℕ :=
  ∑ P ∈ fibPolyominoesOfLen p n, polyominoArea P

/-- Definitional unfolding of `totalArea`. -/
lemma totalArea_def (p n : ℕ) :
    totalArea p n = ∑ P ∈ fibPolyominoesOfLen p n, polyominoArea P := rfl

/-- At length `0`, `totalArea p 0 = 0`. -/
@[simp]
lemma totalArea_zero (p : ℕ) : totalArea p 0 = 0 := by
  simp [totalArea_def]

/-- Word-sum characterization of `totalArea p n` for `p ≥ 1`. -/
lemma totalArea_eq_sum_fibWords {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    totalArea p n = ∑ u ∈ fibWordsOfLen p n, polyominoArea (bargraphCells u) := by
  rw [totalArea_def, fibPolyominoesOfLen_def]
  exact Finset.sum_image (injOn_bargraphCells_fibWordsOfLen hp n)

/-- At length `1`, `totalArea p 1 = p`. -/
@[simp]
lemma totalArea_one {p : ℕ} (hp : 1 ≤ p) : totalArea p 1 = p := by
  simp [totalArea_eq_sum_fibWords hp 1]

/-- The total semi-perimeter $s_p(n) = \sum_{P \in \mathcal{B}_n^{(p)}} \mathrm{sper}(P)$ across
all $p$-Fibonacci polyominoes of length $n$. -/
def totalSper (p n : ℕ) : ℕ :=
  ∑ P ∈ fibPolyominoesOfLen p n, polyominoSper P

/-- Definitional unfolding of `totalSper`. -/
lemma totalSper_def (p n : ℕ) :
    totalSper p n = ∑ P ∈ fibPolyominoesOfLen p n, polyominoSper P := rfl

/-- At length `0`, `totalSper p 0 = 0`. -/
@[simp]
lemma totalSper_zero (p : ℕ) : totalSper p 0 = 0 := by
  simp [totalSper_def]

/-- Word-sum characterization of `totalSper p n` for `p ≥ 1`. -/
lemma totalSper_eq_sum_fibWords {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    totalSper p n = ∑ u ∈ fibWordsOfLen p n, polyominoSper (bargraphCells u) := by
  rw [totalSper_def, fibPolyominoesOfLen_def]
  exact Finset.sum_image (injOn_bargraphCells_fibWordsOfLen hp n)

/-- At length `1` (`p ≥ 1`), `totalSper p 1 = p + 1`. -/
@[simp]
lemma totalSper_one {p : ℕ} (hp : 1 ≤ p) : totalSper p 1 = p + 1 := by
  simp [totalSper_eq_sum_fibWords hp 1, polyominoSper_bargraphCells_singleton hp]

/-- The total number of inner points $i_p(n) = \sum_{P \in \mathcal{B}_n^{(p)}} \mathrm{inn}(P)$
across all $p$-Fibonacci polyominoes of length $n$. -/
def totalInn (p n : ℕ) : ℕ :=
  ∑ P ∈ fibPolyominoesOfLen p n, polyominoInn P

/-- Definitional unfolding of `totalInn`. -/
lemma totalInn_def (p n : ℕ) :
    totalInn p n = ∑ P ∈ fibPolyominoesOfLen p n, polyominoInn P := rfl

/-- At length `0`, `totalInn p 0 = 0`. -/
@[simp]
lemma totalInn_zero (p : ℕ) : totalInn p 0 = 0 := by
  simp [totalInn_def]

/-- Word-sum characterization of `totalInn p n` for `p ≥ 1`. -/
lemma totalInn_eq_sum_fibWords {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    totalInn p n = ∑ u ∈ fibWordsOfLen p n, polyominoInn (bargraphCells u) := by
  rw [totalInn_def, fibPolyominoesOfLen_def]
  exact Finset.sum_image (injOn_bargraphCells_fibWordsOfLen hp n)

/-- At length `1` (`p ≥ 1`), `totalInn p 1 = 0`. -/
@[simp]
lemma totalInn_one {p : ℕ} (hp : 1 ≤ p) : totalInn p 1 = 0 := by
  simp [totalInn_eq_sum_fibWords hp 1, polyominoInn_bargraphCells_singleton]

/-- Additive Pick–Fibonacci identity for `p ≥ 1` and `n ≥ 1`:
$a_p(n) + F_{p, n+1} = i_p(n) + s_p(n)$. -/
theorem totalArea_add_genFibNat_eq {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    totalArea p n + genFibNat p (n + 1) = totalInn p n + totalSper p n := by
  rw [totalArea_eq_sum_fibWords hp n, totalInn_eq_sum_fibWords hp n,
    totalSper_eq_sum_fibWords hp n, ← card_fibWordsOfLen_eq_genFibNat hp n,
    Finset.card_eq_sum_ones, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_fibWordsOfLen.mp hu
  have hne : u ≠ [] := by
    intro h
    have hlen := hu'.2
    rw [h, List.length_nil] at hlen
    omega
  exact polyominoArea_bargraphCells_add_one hne fun c hc ↦ hu'.1.pos_of_mem hp hc

/-- Truncation guard for natural-number subtraction in the Pick–Fibonacci identity:
$a_p(n) \le i_p(n) + s_p(n)$ for `p ≥ 1` and `n ≥ 1`. -/
lemma totalArea_le_totalInn_add_totalSper {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    totalArea p n ≤ totalInn p n + totalSper p n := by
  have h := totalArea_add_genFibNat_eq hp hn
  omega

/-- Pick–Fibonacci identity in `ℤ` (`p ≥ 1`, `n ≥ 1`):
$F_{p, n+1} = i_p(n) + s_p(n) - a_p(n)$. -/
theorem genFib_succ_eq_totalInn_add_totalSper_sub_totalArea {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    genFib p (n + 1 : ℤ) =
      (totalInn p n : ℤ) + (totalSper p n : ℤ) - (totalArea p n : ℤ) := by
  have h := totalArea_add_genFibNat_eq hp hn
  have hcast : ((n + 1 : ℕ) : ℤ) = (n + 1 : ℤ) := by push_cast; rfl
  rw [genFibNat_def, hcast] at h
  omega

/-- Pick–Fibonacci identity in `ℕ` (`p ≥ 1`, `n ≥ 1`):
$F_{p, n+1} = i_p(n) + s_p(n) - a_p(n)$. -/
theorem genFibNat_succ_eq_totalInn_add_totalSper_sub_totalArea {p n : ℕ}
    (hp : 1 ≤ p) (hn : 1 ≤ n) :
    genFibNat p (n + 1) = totalInn p n + totalSper p n - totalArea p n := by
  have h := totalArea_add_genFibNat_eq hp hn
  omega

private lemma totalArea_eq_wordSum {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    totalArea p n = ∑ u ∈ fibWordsOfLen p n, u.sum := by
  rw [totalArea_eq_sum_fibWords hp n]
  refine Finset.sum_congr rfl fun u _ ↦ polyominoArea_bargraphCells u

private lemma totalInn_eq_wordInn {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    totalInn p n =
      ∑ u ∈ fibWordsOfLen p n,
        ∑ k ∈ Finset.range (u.length - 1), (min (u.getD k 0) (u.getD (k + 1) 0) - 1) := by
  rw [totalInn_eq_sum_fibWords hp n]
  refine Finset.sum_congr rfl fun u _ ↦ polyominoInn_bargraphCells

private lemma totalSper_eq_wordSper {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    totalSper p n =
      ∑ u ∈ fibWordsOfLen p n,
        (u.length + u.sum -
          ∑ k ∈ Finset.range (u.length - 1), min (u.getD k 0) (u.getD (k + 1) 0)) := by
  rw [totalSper_eq_sum_fibWords hp n]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hu' := mem_fibWordsOfLen.mp hu
  have hne : u ≠ [] := by
    intro h
    have hlen := hu'.2
    rw [h, List.length_nil] at hlen
    omega
  exact polyominoSper_bargraphCells hne fun c hc ↦ hu'.1.pos_of_mem hp hc

/-- Benchmark Pick–Fibonacci verification at `(p, n) = (4, 5)`:
`i_4(5) = 124`, `s_4(5) = 152`, `a_4(5) = 261`, and `F_{4, 6} = 15`. -/
theorem benchmark_eqFibo_four_five :
    totalInn 4 5 = 124 ∧ totalSper 4 5 = 152 ∧
      totalArea 4 5 = 261 ∧ genFibNat 4 6 = 15 := by
  have hi : totalInn 4 5 = 124 := by
    rw [totalInn_eq_wordInn (by omega) 5]
    decide
  have hs : totalSper 4 5 = 152 := by
    rw [totalSper_eq_wordSper (by omega) (by omega)]
    decide
  have ha : totalArea 4 5 = 261 := by
    rw [totalArea_eq_wordSum (by omega) 5]
    decide
  have hf : genFibNat 4 6 = 15 := by
    rw [← card_fibWordsOfLen_eq_genFibNat (by omega) 5]
    decide
  exact ⟨hi, hs, ha, hf⟩

/-- Benchmark values of `totalArea` for `p ∈ {2, 3, 4}` and `1 ≤ n ≤ 5`. -/
theorem totalArea_table_bench :
    [1, 2, 3, 4, 5].map (totalArea 2) = [2, 7, 16, 35, 70] ∧
      [1, 2, 3, 4, 5].map (totalArea 3) = [3, 11, 31, 73, 168] ∧
      [1, 2, 3, 4, 5].map (totalArea 4) = [4, 15, 43, 111, 261] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals (rw [totalArea_eq_wordSum (by omega) _]; decide)

/-- Benchmark values of `totalSper` for `p ∈ {2, 3, 4}` and `1 ≤ n ≤ 5`. -/
theorem totalSper_table_bench :
    [1, 2, 3, 4, 5].map (totalSper 2) = [3, 8, 16, 33, 63] ∧
      [1, 2, 3, 4, 5].map (totalSper 3) = [4, 10, 25, 54, 118] ∧
      [1, 2, 3, 4, 5].map (totalSper 4) = [5, 12, 29, 69, 152] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals (rw [totalSper_eq_wordSper (by omega) (by omega)]; decide)

/-- Benchmark values of `totalInn` for `p ∈ {2, 3, 4}` and `1 ≤ n ≤ 5`. -/
theorem totalInn_table_bench :
    [1, 2, 3, 4, 5].map (totalInn 2) = [0, 1, 3, 7, 15] ∧
      [1, 2, 3, 4, 5].map (totalInn 3) = [0, 3, 10, 26, 63] ∧
      [1, 2, 3, 4, 5].map (totalInn 4) = [0, 5, 18, 50, 124] := by
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  all_goals (rw [totalInn_eq_wordInn (by omega) _]; decide)

end AggregateSequences

section FixedAreaAndBijections

/-- The finite set of $p$-Fibonacci polyominoes having area equal to `n`. -/
def fibPolyominoesOfArea (p n : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (fibWordsOfArea p n).image bargraphCells

/-- Definitional unfolding of `fibPolyominoesOfArea`. -/
lemma fibPolyominoesOfArea_def (p n : ℕ) :
    fibPolyominoesOfArea p n = (fibWordsOfArea p n).image bargraphCells := rfl

/-- Membership characterization for `fibPolyominoesOfArea p n` in terms of `fibWordsOfArea p n`. -/
lemma mem_fibPolyominoesOfArea_iff_mem_fibWordsOfArea {p n : ℕ} {P : Finset (ℤ × ℤ)} :
    P ∈ fibPolyominoesOfArea p n ↔ ∃ u ∈ fibWordsOfArea p n, bargraphCells u = P :=
  Finset.mem_image

/-- Membership characterization for `fibPolyominoesOfArea p n` (`p ≥ 1`):
`P` is a $p$-Fibonacci polyomino of area `n`. -/
@[simp, grind =]
lemma mem_fibPolyominoesOfArea {p n : ℕ} (hp : 1 ≤ p) {P : Finset (ℤ × ℤ)} :
    P ∈ fibPolyominoesOfArea p n ↔ IsFibPolyomino p P ∧ polyominoArea P = n := by
  rw [mem_fibPolyominoesOfArea_iff_mem_fibWordsOfArea, isFibPolyomino_iff_exists_isFibWord]
  constructor
  · rintro ⟨u, hu, rfl⟩
    have hu' := (mem_fibWordsOfArea hp).mp hu
    exact ⟨⟨u, hu'.1, rfl⟩, (polyominoArea_bargraphCells u).trans hu'.2⟩
  · rintro ⟨⟨u, hu, rfl⟩, harea⟩
    refine ⟨u, (mem_fibWordsOfArea hp).mpr ⟨hu, ?_⟩, rfl⟩
    rwa [← polyominoArea_bargraphCells u]

/-- The only $p$-Fibonacci polyomino of area `0` is `∅`. -/
@[simp]
lemma fibPolyominoesOfArea_zero (p : ℕ) : fibPolyominoesOfArea p 0 = {∅} := by
  rcases eq_or_ne p 0 with rfl | hp0
  · decide
  · have hp : 1 ≤ p := Nat.pos_of_ne_zero hp0
    ext P
    rw [mem_fibPolyominoesOfArea hp, Finset.mem_singleton]
    constructor
    · rintro ⟨hP, harea⟩
      rcases (isFibPolyomino_iff_exists_isFibWord p P).mp hP with ⟨u, hu, rfl⟩
      rw [polyominoArea_bargraphCells] at harea
      have hlen : u.length ≤ u.sum :=
        List.length_le_sum_of_one_le u fun c hc ↦ hu.pos_of_mem hp hc
      have hnil : u = [] := List.length_eq_zero_iff.mp (by omega)
      subst hnil
      exact bargraphCells_nil
    · rintro rfl
      refine ⟨(isFibPolyomino_def p ∅).mpr ⟨0, by simp⟩, polyominoArea_empty⟩

/-- Disjoint length decomposition of fixed-area $p$-Fibonacci polyominoes (`p ≥ 1`):
every area-`n` $p$-Fibonacci polyomino has length at most `n`. -/
theorem fibPolyominoesOfArea_eq_biUnion {p n : ℕ} (hp : 1 ≤ p) :
    fibPolyominoesOfArea p n =
      (Finset.range (n + 1)).biUnion fun k ↦
        (fibPolyominoesOfLen p k).filter fun P ↦ polyominoArea P = n := by
  ext P
  simp only [mem_fibPolyominoesOfArea hp, isFibPolyomino_def, Finset.mem_biUnion,
    Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨⟨k, hk⟩, harea⟩
    rcases mem_fibPolyominoesOfLen.mp hk with ⟨u, hu, hlen, rfl⟩
    have hsum_le : u.length ≤ u.sum :=
      List.length_le_sum_of_one_le u fun c hc ↦ hu.pos_of_mem hp hc
    have hsum_eq : u.sum = n := by
      simpa only [polyominoArea_bargraphCells] using harea
    exact ⟨k, by omega, mem_fibPolyominoesOfLen.mpr ⟨u, hu, hlen, rfl⟩, harea⟩
  · rintro ⟨k, _, hk, harea⟩
    exact ⟨⟨k, hk⟩, harea⟩

/-- Length classes `fibPolyominoesOfLen p k` are pairwise disjoint as `k` varies (`p ≥ 1`). -/
lemma pairwiseDisjoint_fibPolyominoesOfLen {p : ℕ} (hp : 1 ≤ p) :
    (Set.univ : Set ℕ).PairwiseDisjoint (fibPolyominoesOfLen p) := by
  intro k₁ _ k₂ _ hk
  rw [Function.onFun, Finset.disjoint_left]
  intro P hP₁ hP₂
  rcases mem_fibPolyominoesOfLen.mp hP₁ with ⟨u, hu, hu_len, rfl⟩
  rcases mem_fibPolyominoesOfLen.mp hP₂ with ⟨v, hv, hv_len, huv⟩
  have huv_eq : u = v := injOn_bargraphCells_isFibWord hp hu hv huv.symm
  subst huv_eq
  exact hk (hu_len.symm.trans hv_len)

/-- Fixed-area slices `(fibPolyominoesOfLen p k).filter (fun P ↦ polyominoArea P = n)` are
pairwise disjoint across `k` (`p ≥ 1`). -/
lemma pairwiseDisjoint_fibPolyominoesOfLen_filter_area {p n : ℕ} (hp : 1 ≤ p) :
    (Set.univ : Set ℕ).PairwiseDisjoint
      fun k ↦ (fibPolyominoesOfLen p k).filter fun P ↦ polyominoArea P = n := by
  intro k₁ _ k₂ _ hk
  rw [Function.onFun, Finset.disjoint_left]
  intro P hP₁ hP₂
  have h1 := (Finset.mem_filter.mp hP₁).1
  have h2 := (Finset.mem_filter.mp hP₂).1
  exact Finset.disjoint_left.mp
    (pairwiseDisjoint_fibPolyominoesOfLen hp (Set.mem_univ k₁) (Set.mem_univ k₂) hk) h1 h2

/-- No $p$-Fibonacci polyomino (`p ≥ 1`) of length `k > n` can have area `n`. -/
lemma fibPolyominoesOfLen_filter_area_eq_empty {p n k : ℕ} (hp : 1 ≤ p) (hkn : n < k) :
    (fibPolyominoesOfLen p k).filter (fun P ↦ polyominoArea P = n) = ∅ := by
  ext P
  simp only [Finset.mem_filter, mem_fibPolyominoesOfLen, Finset.notMem_empty, iff_false, not_and]
  rintro ⟨u, hu, hlen, rfl⟩ harea
  have hsum_le : u.length ≤ u.sum :=
    List.length_le_sum_of_one_le u fun c hc ↦ hu.pos_of_mem hp hc
  rw [polyominoArea_bargraphCells] at harea
  omega

/-- The number $d_p(n)$ of $p$-Fibonacci polyominoes of area $n$. -/
def fibPolyFixedAreaCount (p n : ℕ) : ℕ :=
  (fibPolyominoesOfArea p n).card

/-- Definitional unfolding of `fibPolyFixedAreaCount`. -/
lemma fibPolyFixedAreaCount_def (p n : ℕ) :
    fibPolyFixedAreaCount p n = (fibPolyominoesOfArea p n).card := rfl

/-- At area `0`, `d_p(0) = 1`. -/
@[simp]
lemma fibPolyFixedAreaCount_zero (p : ℕ) : fibPolyFixedAreaCount p 0 = 1 := by
  simp [fibPolyFixedAreaCount_def]

/-- Length-sum decomposition of `d_p(n)` for `p ≥ 1`:
$d_p(n) = \sum_{k=0}^n |\{P \in \mathcal{B}_k^{(p)} : \mathrm{area}(P) = n\}|$. -/
theorem fibPolyFixedAreaCount_eq_sum_range {p n : ℕ} (hp : 1 ≤ p) :
    fibPolyFixedAreaCount p n =
      ∑ k ∈ Finset.range (n + 1),
        ((fibPolyominoesOfLen p k).filter fun P ↦ polyominoArea P = n).card := by
  rw [fibPolyFixedAreaCount_def, fibPolyominoesOfArea_eq_biUnion hp]
  exact Finset.card_biUnion fun k₁ _ k₂ _ hk ↦
    pairwiseDisjoint_fibPolyominoesOfLen_filter_area hp (Set.mem_univ k₁) (Set.mem_univ k₂) hk

/-- Bijection between area-`n` $p$-Fibonacci words and area-`n` $p$-Fibonacci polyominoes
for `p ≥ 1`. -/
def fibWordsOfAreaPolyominoEquiv {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fibWordsOfArea p n ≃ fibPolyominoesOfArea p n :=
  bargraphImageEquiv (fibWordsOfArea p n) fun _ hu _ hc ↦
    ((mem_fibWordsOfArea hp).mp hu).1.pos_of_mem hp hc

/-- Forward evaluation of `fibWordsOfAreaPolyominoEquiv`. -/
@[simp]
lemma fibWordsOfAreaPolyominoEquiv_apply_val {p : ℕ} (hp : 1 ≤ p) (n : ℕ)
    (u : fibWordsOfArea p n) :
    ((fibWordsOfAreaPolyominoEquiv hp n u).1 : Finset (ℤ × ℤ)) = bargraphCells u.1 :=
  rfl

/-- Cardinality equality `d_p(n) = (fibWordsOfArea p n).card` for `p ≥ 1`. -/
lemma fibPolyFixedAreaCount_eq_card_fibWordsOfArea {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fibPolyFixedAreaCount p n = (fibWordsOfArea p n).card := by
  have heq := Fintype.card_congr (fibWordsOfAreaPolyominoEquiv hp n)
  simp only [Fintype.card_coe] at heq
  rw [fibPolyFixedAreaCount_def, ← heq]

/-- Bijection between area-`n` $p$-Fibonacci polyominoes (`p ≥ 1`) and compositions of `n`
whose parts lie in $A_p = \{(p + i)(p - i + 1) / 2 : 1 \le i \le p\}$. -/
def fibPolyAreaCompositionEquiv {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fibPolyominoesOfArea p n ≃
      { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p } :=
  (fibWordsOfAreaPolyominoEquiv hp n).symm.trans (fibWordsAreaCompositionEquiv hp n)

/-- Cardinality corollary: $d_p(n)$ equals the number of compositions of $n$ with parts in
$A_p$ (`p ≥ 1`). -/
theorem fibPolyFixedAreaCount_eq_card_compositions {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    fibPolyFixedAreaCount p n =
      Fintype.card { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p } := by
  have heq := Fintype.card_congr (fibPolyAreaCompositionEquiv hp n)
  simpa only [Fintype.card_coe, fibPolyFixedAreaCount_def] using heq

private lemma comp_blocks_ne_nil {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    c.blocks ≠ [] := by
  intro h
  have h0 : n = 0 := c.blocks_eq_nil.mp h
  omega

private def compPartSplitEquiv {p n : ℕ} (hn : 1 ≤ n) :
    { c : Composition n // ∀ s ∈ c.blocks, s ∈ fibCompositionParts p } ≃
      (i : ((Finset.Icc 1 p).filter fun i ↦ fibPartVal p i ≤ n)) ×
        { c' : Composition (n - fibPartVal p i.1) //
          ∀ t ∈ c'.blocks, t ∈ fibCompositionParts p } where
  toFun c :=
    have hne := comp_blocks_ne_nil hn c.1
    let s := c.1.blocks.head hne
    have hne_filt : ((Finset.Icc 1 p).filter fun j ↦ fibPartVal p j = s).Nonempty := by
      rcases mem_fibCompositionParts.mp (c.2 s (List.head_mem hne)) with ⟨j, hj, hjs⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjs⟩⟩
    let i := ((Finset.Icc 1 p).filter fun j ↦ fibPartVal p j = s).min' hne_filt
    have hi_spec := Finset.mem_filter.mp (Finset.min'_mem _ hne_filt)
    have hsum_cons : s + c.1.blocks.tail.sum = n := by
      have hsum := c.1.blocks_sum
      rwa [← List.cons_head_tail hne, List.sum_cons] at hsum
    ⟨⟨i, Finset.mem_filter.mpr ⟨hi_spec.1, by rw [hi_spec.2]; omega⟩⟩,
      ⟨⟨c.1.blocks.tail, fun {t} ht ↦ c.1.blocks_pos (List.mem_of_mem_tail ht),
        by rw [hi_spec.2]; omega⟩, fun t ht ↦ c.2 t (List.mem_of_mem_tail ht)⟩⟩
  invFun ic :=
    have hi_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp ic.1.2).1
    have hi_le : fibPartVal p ic.1.1 ≤ n := (Finset.mem_filter.mp ic.1.2).2
    ⟨⟨fibPartVal p ic.1.1 :: ic.2.1.blocks, fun {t} ht ↦ by
        rcases List.mem_cons.mp ht with rfl | ht'
        · exact fibPartVal_pos hi_icc.1 hi_icc.2
        · exact ic.2.1.blocks_pos ht',
      by rw [List.sum_cons, ic.2.1.blocks_sum]; omega⟩,
    fun t ht ↦ by
      rcases List.mem_cons.mp ht with rfl | ht'
      · exact mem_fibCompositionParts.mpr ⟨ic.1.1, Finset.mem_Icc.mpr hi_icc, rfl⟩
      · exact ic.2.2 t ht'⟩
  left_inv c := by
    refine Subtype.ext (Composition.ext ?_)
    have hne := comp_blocks_ne_nil hn c.1
    let s := c.1.blocks.head hne
    have hne_filt : ((Finset.Icc 1 p).filter fun j ↦ fibPartVal p j = s).Nonempty := by
      rcases mem_fibCompositionParts.mp (c.2 s (List.head_mem hne)) with ⟨j, hj, hjs⟩
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjs⟩⟩
    have hi_spec := Finset.mem_filter.mp (Finset.min'_mem _ hne_filt)
    change fibPartVal p (((Finset.Icc 1 p).filter fun j ↦ fibPartVal p j = s).min' hne_filt) ::
        c.1.blocks.tail = c.1.blocks
    rw [hi_spec.2]
    exact List.cons_head_tail hne
  right_inv ic := by
    rcases ic with ⟨⟨i, hi⟩, ⟨c', hc'⟩⟩
    have hi_icc := Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1
    have hne_filt : ((Finset.Icc 1 p).filter fun j ↦ fibPartVal p j = fibPartVal p i).Nonempty :=
      ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hi_icc, rfl⟩⟩
    have hi'_spec := Finset.mem_filter.mp (Finset.min'_mem _ hne_filt)
    have hi'_eq : ((Finset.Icc 1 p).filter fun j ↦ fibPartVal p j = fibPartVal p i).min'
        hne_filt = i :=
      injOn_fibPartVal p hi'_spec.1 (Finset.mem_Icc.mpr hi_icc) hi'_spec.2
    refine Sigma.ext (Subtype.ext hi'_eq) ?_
    have hc_eq : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂)
        (x : { c : Composition m₁ // ∀ t ∈ c.blocks, t ∈ fibCompositionParts p })
        (y : { c : Composition m₂ // ∀ t ∈ c.blocks, t ∈ fibCompositionParts p }),
        x.1.blocks = y.1.blocks → HEq x y := by
      intro m₁ m₂ hm; subst hm; intro x y hblk
      exact heq_of_eq (Subtype.ext (Composition.ext hblk))
    exact hc_eq (congrArg (fun k ↦ n - fibPartVal p k) hi'_eq) _ _ rfl

/-- First-part recurrence for `fibPolyFixedAreaCount` (`p ≥ 1`, `n ≥ 1`):
$d_p(n) = \sum_{i=1}^p \mathbf{1}_{A_{p,i} \le n}\, d_p(n - A_{p,i})$. -/
theorem fibPolyFixedAreaCount_eq_sum_parts {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibPolyFixedAreaCount p n =
      ∑ i ∈ Finset.Icc 1 p,
        if fibPartVal p i ≤ n then fibPolyFixedAreaCount p (n - fibPartVal p i) else 0 := by
  rw [fibPolyFixedAreaCount_eq_card_compositions hp n,
    Fintype.card_congr (compPartSplitEquiv hn), Fintype.card_sigma]
  have hsum :
      (∑ i : ((Finset.Icc 1 p).filter fun i ↦ fibPartVal p i ≤ n),
        Fintype.card { c' : Composition (n - fibPartVal p i.1) //
          ∀ t ∈ c'.blocks, t ∈ fibCompositionParts p }) =
      ∑ i ∈ (Finset.Icc 1 p).filter (fun i ↦ fibPartVal p i ≤ n),
        fibPolyFixedAreaCount p (n - fibPartVal p i) := by
    rw [← Finset.sum_attach ((Finset.Icc 1 p).filter fun i ↦ fibPartVal p i ≤ n)
      fun i ↦ fibPolyFixedAreaCount p (n - fibPartVal p i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (fibPolyFixedAreaCount_eq_card_compositions hp (n - fibPartVal p i.1)).symm
  rw [hsum, Finset.sum_filter]

private lemma fibPolyFixedAreaCount_two_rec {n : ℕ} (hn : 1 ≤ n) :
    fibPolyFixedAreaCount 2 n =
      (if 3 ≤ n then fibPolyFixedAreaCount 2 (n - 3) else 0) +
        (if 2 ≤ n then fibPolyFixedAreaCount 2 (n - 2) else 0) := by
  rw [fibPolyFixedAreaCount_eq_sum_parts (by omega) hn]
  have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
  have hv1 : fibPartVal 2 1 = 3 := by decide
  have hv2 : fibPartVal 2 2 = 2 := by decide
  rw [hIcc, Finset.sum_pair (by decide), hv1, hv2]

private lemma fibPolyFixedAreaCount_three_rec {n : ℕ} (hn : 1 ≤ n) :
    fibPolyFixedAreaCount 3 n =
      (if 6 ≤ n then fibPolyFixedAreaCount 3 (n - 6) else 0) +
        (if 5 ≤ n then fibPolyFixedAreaCount 3 (n - 5) else 0) +
        (if 3 ≤ n then fibPolyFixedAreaCount 3 (n - 3) else 0) := by
  rw [fibPolyFixedAreaCount_eq_sum_parts (by omega) hn]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  have hv1 : fibPartVal 3 1 = 6 := by decide
  have hv2 : fibPartVal 3 2 = 5 := by decide
  have hv3 : fibPartVal 3 3 = 3 := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide), hv1, hv2, hv3, add_assoc]

/-- Exact values of `d_2(n)` for `1 ≤ n ≤ 10`, matching the printed table except at `n = 9`. -/
theorem fibPolyFixedAreaCount_table_two :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fibPolyFixedAreaCount 2) =
      [0, 1, 1, 1, 2, 2, 3, 4, 5, 7] := by
  let f := fibPolyFixedAreaCount 2
  have h0 : f 0 = 1 := fibPolyFixedAreaCount_zero 2
  have r2 : ∀ n, 1 ≤ n → f n =
      (if 3 ≤ n then f (n - 3) else 0) + (if 2 ≤ n then f (n - 2) else 0) :=
    fun _ hn ↦ fibPolyFixedAreaCount_two_rec hn
  have h1 : f 1 = 0 := by rw [r2 1 (by omega)]; simp
  have h2 : f 2 = 1 := by rw [r2 2 (by omega)]; simp; omega
  have h3 : f 3 = 1 := by rw [r2 3 (by omega)]; simp; omega
  have h4 : f 4 = 1 := by rw [r2 4 (by omega)]; simp; omega
  have h5 : f 5 = 2 := by rw [r2 5 (by omega)]; simp; omega
  have h6 : f 6 = 2 := by rw [r2 6 (by omega)]; simp; omega
  have h7 : f 7 = 3 := by rw [r2 7 (by omega)]; simp; omega
  have h8 : f 8 = 4 := by rw [r2 8 (by omega)]; simp; omega
  have h9 : f 9 = 5 := by rw [r2 9 (by omega)]; simp; omega
  have h10 : f 10 = 7 := by rw [r2 10 (by omega)]; simp; omega
  simp [f, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Exact value `d_2(9) = 5` (contradicting the printed entry `4` in the source table). -/
theorem fibPolyFixedAreaCount_two_nine : fibPolyFixedAreaCount 2 9 = 5 := by
  have h := congrArg (fun l : List ℕ ↦ l.getD 8 0) fibPolyFixedAreaCount_table_two
  simpa using h

/-- Source table discrepancy witness: `d_2(9) ≠ 4`. -/
theorem fibPolyFixedAreaCount_two_nine_ne_four : fibPolyFixedAreaCount 2 9 ≠ 4 := by
  rw [fibPolyFixedAreaCount_two_nine]
  omega

/-- Explicit five-element enumeration of `fibWordsOfArea 2 9`, showing the five words realizing
`d_2(9) = 5`. -/
theorem fibWordsOfArea_two_nine_eq :
    fibWordsOfArea 2 9 =
      {[2, 1, 2, 1, 2, 1], [2, 1, 2, 2, 2], [2, 2, 1, 2, 2],
       [2, 2, 2, 1, 2], [2, 2, 2, 2, 1]} := by
  let S : Finset (List ℕ) :=
    {[2, 1, 2, 1, 2, 1], [2, 1, 2, 2, 2], [2, 2, 1, 2, 2], [2, 2, 2, 1, 2], [2, 2, 2, 2, 1]}
  have hsub : S ⊆ fibWordsOfArea 2 9 := by
    intro u hu
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> · rw [mem_fibWordsOfArea (by omega)]; decide
  have hcardS : S.card = 5 := by decide
  have hcardW : (fibWordsOfArea 2 9).card ≤ S.card := by
    rw [← fibPolyFixedAreaCount_eq_card_fibWordsOfArea (by omega) 9,
      fibPolyFixedAreaCount_two_nine, hcardS]
  exact (Finset.eq_of_subset_of_card_le hsub hcardW).symm

/-- Composition block lists corresponding to the five `2`-Fibonacci words of area `9`:
`[3, 3, 3]`, `[3, 2, 2, 2]`, `[2, 3, 2, 2]`, `[2, 2, 3, 2]`, and `[2, 2, 2, 3]`. -/
theorem fibWordsOfArea_two_nine_compositions :
    [[2, 1, 2, 1, 2, 1], [2, 1, 2, 2, 2], [2, 2, 1, 2, 2], [2, 2, 2, 1, 2],
      [2, 2, 2, 2, 1]].map (fun u ↦ (splitFibBlocks 2 u).map List.sum) =
      [[3, 3, 3], [3, 2, 2, 2], [2, 3, 2, 2], [2, 2, 3, 2], [2, 2, 2, 3]] := by
  decide

/-- Exact values of `d_3(n)` for `1 ≤ n ≤ 10`, matching the printed table. -/
theorem fibPolyFixedAreaCount_table_three :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10].map (fibPolyFixedAreaCount 3) =
      [0, 0, 1, 0, 1, 2, 0, 2, 3, 1] := by
  let g := fibPolyFixedAreaCount 3
  have h0 : g 0 = 1 := fibPolyFixedAreaCount_zero 3
  have r3 : ∀ n, 1 ≤ n → g n =
      (if 6 ≤ n then g (n - 6) else 0) + (if 5 ≤ n then g (n - 5) else 0) +
        (if 3 ≤ n then g (n - 3) else 0) := fun _ hn ↦ fibPolyFixedAreaCount_three_rec hn
  have h1 : g 1 = 0 := by rw [r3 1 (by omega)]; simp
  have h2 : g 2 = 0 := by rw [r3 2 (by omega)]; simp
  have h3 : g 3 = 1 := by rw [r3 3 (by omega)]; simp; omega
  have h4 : g 4 = 0 := by rw [r3 4 (by omega)]; simp; omega
  have h5 : g 5 = 1 := by rw [r3 5 (by omega)]; simp; omega
  have h6 : g 6 = 2 := by rw [r3 6 (by omega)]; simp; omega
  have h7 : g 7 = 0 := by rw [r3 7 (by omega)]; simp; omega
  have h8 : g 8 = 2 := by rw [r3 8 (by omega)]; simp; omega
  have h9 : g 9 = 3 := by rw [r3 9 (by omega)]; simp; omega
  have h10 : g 10 = 1 := by rw [r3 10 (by omega)]; simp; omega
  simp [g, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

/-- Chained bijection between length-`n` $p$-Fibonacci polyominoes and length-`(n - 1)` binary
words avoiding `p` consecutive `true` (`1`) symbols (`p ≥ 1`, `n ≥ 1`). -/
def fibPolyLenBinaryEquiv {p n : ℕ} (hp : 1 ≤ p) (hn : 1 ≤ n) :
    fibPolyominoesOfLen p n ≃ binaryWordsAvoiding p (n - 1) :=
  (fibWordsPolyominoEquiv hp n).symm.trans (fibWordsOfLenBinaryEquiv hp hn)

/-- Tree-level cardinality equivalence: the number of length-`(n + 1)` $p$-Fibonacci polyominoes
equals the number of nodes at level `n` in the generating tree `Ω_p` (`p ≥ 1`). -/
theorem card_fibPolyominoesOfLen_eq_generatingTreeLevels {p : ℕ} (hp : 1 ≤ p) (n : ℕ) :
    (fibPolyominoesOfLen p (n + 1)).card =
      (generatingTreeLevels (omegaProdSystem p hp) n).length := by
  rw [generatingTreeLevels_length_eq_card_fibWordsOfLen hp n,
    card_fibPolyominoesOfLen_eq_genFibNat hp (n + 1), card_fibWordsOfLen_eq_genFibNat hp (n + 1)]

end FixedAreaAndBijections

end Papers.arxiv_2411_17812


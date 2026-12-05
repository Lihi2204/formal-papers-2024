module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Stephan Mertens, "Domination Polynomials of the Grid, the Cylinder, the Torus, and the King Graph",
arXiv:2408.08053 (v1), https://arxiv.org/abs/2408.08053. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2408_08053.Defs
public import PaperLib.Analysis.Subadditive.RectSuperadditive

/-!
# Domination Number of King Graphs and Asymptotic Growth Rates

Exact domination number of the $m \times n$ king graph $K_{m \times n}$, uniqueness of the minimum
dominating set when both side lengths are multiples of $3$, and asymptotic exponential growth rates
of the total number of dominating sets on grids, cylinders, tori, and king graphs.

## Main declarations

- **King graph domination number**: `natCeilDivThree`, `natCeilDivThree_eq_ceil`, `kingDomFinset`,
  `dominationNumber_kingGraph_eq_natCeilDivThree`, `dominationNumber_kingGraph`.
- **Unique minimum dominating set on `3a × 3b` king graphs**: `kingThreeMulCenterFinset`,
  `unique_min_dominatingSet_kingGraph_three_mul`, `dominatingSetsOfCard_kingGraph_three_mul`,
  `dominationCount_kingGraph_three_mul`.
- **Total dominating-set counts and structural inequalities**: `gridTotalDom`, `cylTotalDom`,
  `torusTotalDom`, `kingTotalDom`, `eval_one_gridGraph_eq_gridTotalDom`,
  `eval_one_cylinderGraph_eq_cylTotalDom`, `eval_one_torusGraph_eq_torusTotalDom`,
  `eval_one_kingGraph_eq_kingTotalDom`, `posRectSupermultiplicative_gridTotalDom`,
  `posRectSupermultiplicative_kingTotalDom`, `posSupermultiplicative_cylTotalDom`,
  `gridTotalDom_le_cylTotalDom`, `cylTotalDom_le_torusTotalDom`, `gridTotalDom_le_kingTotalDom`,
  `cylTotalDom_le_gridTotalDom_add_two`, `torusTotalDom_le_cylTotalDom_add_two`.
- **Asymptotic growth constants and limit theorems**: `gridGrowthConst`, `gridWidthGrowthConst`,
  `cylWidthGrowthConst`, `kingGrowthConst`, `kingWidthGrowthConst`, `tendsto_gridTotalDom_growth`,
  `tendsto_gridTotalDom_fixed_width`, `tendsto_gridWidthGrowthConst`, `tendsto_kingTotalDom_growth`,
  `tendsto_kingTotalDom_fixed_width`, `tendsto_kingWidthGrowthConst`,
  `gridGrowthConst_le_kingGrowthConst`, `tendsto_cylTotalDom_fixed_width`,
  `tendsto_cylTotalDom_joint`, `tendsto_cylWidthGrowthConst_eq_gridGrowthConst`,
  `tendsto_torusTotalDom_fixed_width`, `tendsto_torusTotalDom_joint`.

## Source correspondence

Corresponds to `grid_dominance.tex` (`arXiv:2408.08053v1`):
- Section 4, `\label{eq:gamma_kings_formular}`: `dominationNumber_kingGraph_eq_natCeilDivThree`,
  `dominationNumber_kingGraph`.
- Section 4, lines 990–994 and Table `\label{tab:mindom}` ($N_\gamma(K_{3a \times 3b}) = 1$):
  `unique_min_dominatingSet_kingGraph_three_mul`, `dominationCount_kingGraph_three_mul`.
- Section 5 (`\label{sec:growthrate}`), `\label{eq:fekete}`–`\label{eq:def-growth-rate-m}`,
  `\label{eq:mu_grid_bst}`–`\label{eq:mu-kings-bounds}`: total dominating-set counts,
  supermultiplicativity, boundary-shift sandwiches, joint and fixed-width limits, equality of the
  grid, cylinder, and torus asymptotic growth rates (proving the conjecture at line 1118), and
  monotonicity $\mu \le \eta$.
-/

@[expose] public section

namespace Papers.arxiv_2408_08053

open SimpleGraph Filter Set
open scoped Topology

/-! ### 1. Exact Domination Number of the King Graph -/

section KingDomination

/-- Ceiling division by `3` on `ℕ`: `(k + 2) / 3 = ⌈k / 3⌉`. -/
def natCeilDivThree (k : ℕ) : ℕ := (k + 2) / 3

lemma natCeilDivThree_def (k : ℕ) : natCeilDivThree k = (k + 2) / 3 := rfl

@[simp]
lemma natCeilDivThree_zero : natCeilDivThree 0 = 0 := rfl

@[simp]
lemma natCeilDivThree_three_mul (a : ℕ) : natCeilDivThree (3 * a) = a := by
  rw [natCeilDivThree_def]; omega

lemma natCeilDivThree_pos {k : ℕ} (hk : 1 ≤ k) : 1 ≤ natCeilDivThree k := by
  rw [natCeilDivThree_def]; omega

/-- `natCeilDivThree k` equals the real ceiling `⌈(k : ℝ) / 3⌉₊`. -/
theorem natCeilDivThree_eq_ceil (k : ℕ) : natCeilDivThree k = ⌈(k : ℝ) / 3⌉₊ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · symm
    rw [Nat.ceil_eq_iff (Nat.ne_of_gt (natCeilDivThree_pos hk))]
    have hc1 : 3 * (natCeilDivThree k - 1) < k := by rw [natCeilDivThree_def]; omega
    have hc2 : k ≤ 3 * natCeilDivThree k := by rw [natCeilDivThree_def]; omega
    have hr1 : ((natCeilDivThree k - 1 : ℕ) : ℝ) < (k : ℝ) / 3 := by
      have hcast : ((3 * (natCeilDivThree k - 1) : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast hc1
      push_cast at hcast; linarith
    have hr2 : (k : ℝ) / 3 ≤ (natCeilDivThree k : ℝ) := by
      have hcast : (k : ℝ) ≤ ((3 * natCeilDivThree k : ℕ) : ℝ) := by exact_mod_cast hc2
      push_cast at hcast; linarith
    exact ⟨by simpa [Nat.cast_sub (natCeilDivThree_pos hk)] using hr1, hr2⟩

private lemma mem_closedNeighborFinset_kingGraph_iff {m n : ℕ} {p w : Fin m × Fin n} :
    w ∈ (kingGraph m n).closedNeighborFinset p ↔
      (p.1.1 ≤ w.1.1 + 1 ∧ w.1.1 ≤ p.1.1 + 1) ∧
        (p.2.1 ≤ w.2.1 + 1 ∧ w.2.1 ≤ p.2.1 + 1) := by
  rw [mem_closedNeighborFinset, kingGraph_adj_coords]
  refine ⟨?_, ?_⟩
  · rintro (rfl | ⟨_, h1, h2⟩)
    · omega
    · refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1 | h1 <;> [have := congrArg Fin.val h1; skip; skip] <;> omega
      · rcases h2 with h2 | h2 | h2 <;> [have := congrArg Fin.val h2; skip; skip] <;> omega
  · rintro ⟨⟨h1a, h1b⟩, ⟨h2a, h2b⟩⟩
    by_cases hw : w = p
    · exact Or.inl hw
    · refine Or.inr ⟨Ne.symm hw, ?_, ?_⟩
      · have h1 : p.1.1 = w.1.1 ∨ p.1.1 + 1 = w.1.1 ∨ w.1.1 + 1 = p.1.1 := by omega
        exact h1.imp (fun h ↦ Fin.ext h) id
      · have h2 : p.2.1 = w.2.1 ∨ p.2.1 + 1 = w.2.1 ∨ w.2.1 + 1 = p.2.1 := by omega
        exact h2.imp (fun h ↦ Fin.ext h) id

/-- Canonical dominating coordinate map for the king graph. -/
def kingDomCoord (m : ℕ) (p : Fin (natCeilDivThree m)) : Fin m :=
  ⟨min (3 * p.1 + 1) (m - 1), by
    have hp : p.1 < (m + 2) / 3 := natCeilDivThree_def m ▸ p.2
    omega⟩

lemma kingDomCoord_def (m : ℕ) (p : Fin (natCeilDivThree m)) :
    (kingDomCoord m p).1 = min (3 * p.1 + 1) (m - 1) := rfl

private lemma kingDomCoord_injective (m : ℕ) : Function.Injective (kingDomCoord m) := by
  intro p₁ p₂ heq
  have hp1 : p₁.1 < (m + 2) / 3 := natCeilDivThree_def m ▸ p₁.2
  have hp2 : p₂.1 < (m + 2) / 3 := natCeilDivThree_def m ▸ p₂.2
  have hv := congrArg Fin.val heq
  rw [kingDomCoord_def, kingDomCoord_def] at hv
  exact Fin.ext (by omega)

/-- Explicit minimum dominating finset of `kingGraph m n` of cardinality
`natCeilDivThree m * natCeilDivThree n`. -/
def kingDomFinset (m n : ℕ) : Finset (Fin m × Fin n) :=
  Finset.univ.image fun p : Fin (natCeilDivThree m) × Fin (natCeilDivThree n) ↦
    (kingDomCoord m p.1, kingDomCoord n p.2)

lemma kingDomFinset_def (m n : ℕ) :
    kingDomFinset m n =
      Finset.univ.image fun p : Fin (natCeilDivThree m) × Fin (natCeilDivThree n) ↦
        (kingDomCoord m p.1, kingDomCoord n p.2) := rfl

/-- Cardinality of `kingDomFinset m n` equals `natCeilDivThree m * natCeilDivThree n`. -/
theorem card_kingDomFinset (m n : ℕ) :
    (kingDomFinset m n).card = natCeilDivThree m * natCeilDivThree n := by
  rw [kingDomFinset_def, Finset.card_image_of_injective]
  · simp
  · intro p₁ p₂ h
    exact Prod.ext
      (kingDomCoord_injective m (Prod.mk.inj h).1)
      (kingDomCoord_injective n (Prod.mk.inj h).2)

/-- `kingDomFinset m n` is a dominating set of `kingGraph m n`. -/
theorem isDominatingSet_kingDomFinset (m n : ℕ) :
    (kingGraph m n).IsDominatingSet (kingDomFinset m n : Set (Fin m × Fin n)) := by
  intro ⟨x, y⟩ hnot
  let px : Fin (natCeilDivThree m) := ⟨x.1 / 3, by rw [natCeilDivThree_def]; omega⟩
  let py : Fin (natCeilDivThree n) := ⟨y.1 / 3, by rw [natCeilDivThree_def]; omega⟩
  let v : Fin m × Fin n := (kingDomCoord m px, kingDomCoord n py)
  have hv_mem : v ∈ kingDomFinset m n :=
    kingDomFinset_def m n ▸ Finset.mem_image.mpr ⟨(px, py), Finset.mem_univ _, rfl⟩
  have hx : x = v.1 ∨ x.1 + 1 = v.1.1 ∨ v.1.1 + 1 = x.1 := by
    have h1 : x.1 = v.1.1 ∨ x.1 + 1 = v.1.1 ∨ v.1.1 + 1 = x.1 := by
      dsimp [v]; rw [kingDomCoord_def]; dsimp [px]; omega
    exact h1.imp (fun h ↦ Fin.ext h) id
  have hy : y = v.2 ∨ y.1 + 1 = v.2.1 ∨ v.2.1 + 1 = y.1 := by
    have h2 : y.1 = v.2.1 ∨ y.1 + 1 = v.2.1 ∨ v.2.1 + 1 = y.1 := by
      dsimp [v]; rw [kingDomCoord_def]; dsimp [py]; omega
    exact h2.imp (fun h ↦ Fin.ext h) id
  exact ⟨v, hv_mem, kingGraph_adj_coords.mpr ⟨fun h ↦ hnot (h ▸ hv_mem), hx, hy⟩⟩

private lemma packing_step {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (G : SimpleGraph V) (anchor : I → V)
    (hdisj : Pairwise fun p q ↦
      Disjoint (G.closedNeighborFinset (anchor p)) (G.closedNeighborFinset (anchor q)))
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    (∀ p : I, 1 ≤ (S ∩ G.closedNeighborFinset (anchor p)).card) ∧
      (((Finset.univ : Finset I) : Set I).PairwiseDisjoint
        (fun p ↦ S ∩ G.closedNeighborFinset (anchor p))) ∧
      (Finset.univ.biUnion (fun p : I ↦ S ∩ G.closedNeighborFinset (anchor p)) ⊆ S) := by
  refine ⟨fun p ↦ Finset.one_le_card.mpr ?_, fun p _ q _ hpq ↦ ?_, fun v hv ↦ ?_⟩
  · by_cases hp : anchor p ∈ S
    · exact ⟨anchor p, Finset.mem_inter.mpr ⟨hp, G.self_mem_closedNeighborFinset _⟩⟩
    · obtain ⟨v, hvS, hadj⟩ := hS (anchor p) hp
      exact ⟨v, Finset.mem_inter.mpr ⟨hvS, (G.mem_closedNeighborFinset _ _).mpr (Or.inr hadj)⟩⟩
  · exact (hdisj hpq).mono Finset.inter_subset_right Finset.inter_subset_right
  · obtain ⟨p, _, hvp⟩ := Finset.mem_biUnion.mp hv
    exact (Finset.mem_inter.mp hvp).1

private lemma card_ge_of_disjoint_closedNeighbors {V I : Type*} [Fintype V] [Fintype I]
    [DecidableEq V] (G : SimpleGraph V) (anchor : I → V)
    (hdisj : Pairwise fun p q ↦
      Disjoint (G.closedNeighborFinset (anchor p)) (G.closedNeighborFinset (anchor q)))
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) :
    Fintype.card I ≤ S.card := by
  obtain ⟨hpos, hdisj', hsub⟩ := packing_step G anchor hdisj hS
  calc Fintype.card I = ∑ _p : I, 1 := by simp
    _ ≤ ∑ p : I, (S ∩ G.closedNeighborFinset (anchor p)).card :=
        Finset.sum_le_sum fun p _ ↦ hpos p
    _ = (Finset.univ.biUnion fun p : I ↦ S ∩ G.closedNeighborFinset (anchor p)).card :=
        (Finset.card_biUnion hdisj').symm
    _ ≤ S.card := Finset.card_le_card hsub

/-- Exact domination number of the $m \times n$ king graph:
$\gamma(K_{m \times n}) = \lceil m / 3 \rceil \lceil n / 3 \rceil$ (natural-number form). -/
theorem dominationNumber_kingGraph_eq_natCeilDivThree (m n : ℕ) :
    (kingGraph m n).dominationNumber = natCeilDivThree m * natCeilDivThree n := by
  refine le_antisymm ?_ ?_
  · calc (kingGraph m n).dominationNumber
        ≤ (kingDomFinset m n).card :=
          (kingGraph m n).dominationNumber_le_of_isDominatingSet (isDominatingSet_kingDomFinset m n)
      _ = natCeilDivThree m * natCeilDivThree n := card_kingDomFinset m n
  · obtain ⟨S, hS, hScard⟩ := (kingGraph m n).exists_isDominatingSet_card_eq_dominationNumber
    rw [← hScard]
    let anchor : Fin (natCeilDivThree m) × Fin (natCeilDivThree n) → Fin m × Fin n :=
      fun p ↦
        (⟨3 * p.1.1, by have h : p.1.1 < (m + 2) / 3 := natCeilDivThree_def m ▸ p.1.2; omega⟩,
         ⟨3 * p.2.1, by have h : p.2.1 < (n + 2) / 3 := natCeilDivThree_def n ▸ p.2.2; omega⟩)
    have hdisj : Pairwise fun p q ↦
        Disjoint ((kingGraph m n).closedNeighborFinset (anchor p))
          ((kingGraph m n).closedNeighborFinset (anchor q)) := by
      intro p q hpq; rw [Finset.disjoint_left]
      intro w hwp hwq; rw [mem_closedNeighborFinset_kingGraph_iff] at hwp hwq
      dsimp [anchor] at hwp hwq
      exact hpq (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    simpa using card_ge_of_disjoint_closedNeighbors (kingGraph m n) anchor hdisj hS

/-- Exact domination number of the $m \times n$ king graph:
$\gamma(K_{m \times n}) = \lceil m / 3 \rceil \lceil n / 3 \rceil$. -/
theorem dominationNumber_kingGraph (m n : ℕ) :
    (kingGraph m n).dominationNumber = ⌈(m : ℝ) / 3⌉₊ * ⌈(n : ℝ) / 3⌉₊ := by
  rw [dominationNumber_kingGraph_eq_natCeilDivThree, natCeilDivThree_eq_ceil,
    natCeilDivThree_eq_ceil]

@[simp]
theorem dominationNumber_kingGraph_three_mul (a b : ℕ) :
    (kingGraph (3 * a) (3 * b)).dominationNumber = a * b := by
  simp [dominationNumber_kingGraph_eq_natCeilDivThree]

/-- The canonical center-king dominating finset
`{(3i + 1, 3j + 1) | i < a, j < b}` on `kingGraph (3 * a) (3 * b)`. -/
def kingThreeMulCenterFinset (a b : ℕ) : Finset (Fin (3 * a) × Fin (3 * b)) :=
  Finset.univ.image fun p : Fin a × Fin b ↦
    (⟨3 * p.1.1 + 1, by omega⟩, ⟨3 * p.2.1 + 1, by omega⟩)

lemma kingThreeMulCenterFinset_def (a b : ℕ) :
    kingThreeMulCenterFinset a b =
      Finset.univ.image fun p : Fin a × Fin b ↦
        (⟨3 * p.1.1 + 1, by omega⟩, ⟨3 * p.2.1 + 1, by omega⟩) := rfl

/-- On `3a × 3b`, `kingDomFinset` coincides with `kingThreeMulCenterFinset`. -/
theorem kingDomFinset_three_mul (a b : ℕ) :
    kingDomFinset (3 * a) (3 * b) = kingThreeMulCenterFinset a b := by
  ext ⟨x, y⟩
  simp only [kingDomFinset_def, kingThreeMulCenterFinset_def, Finset.mem_image, Finset.mem_univ,
    true_and, Prod.ext_iff, Fin.ext_iff, kingDomCoord_def]
  constructor
  · rintro ⟨⟨p₁, p₂⟩, h1, h2⟩
    have hp1 : p₁.1 < a := by simpa using p₁.2
    have hp2 : p₂.1 < b := by simpa using p₂.2
    exact ⟨(⟨p₁.1, hp1⟩, ⟨p₂.1, hp2⟩), by dsimp at h1 ⊢; omega, by dsimp at h2 ⊢; omega⟩
  · rintro ⟨⟨p₁, p₂⟩, h1, h2⟩
    refine ⟨(⟨p₁.1, by simp [p₁.2]⟩, ⟨p₂.1, by simp [p₂.2]⟩), ?_, ?_⟩
    · dsimp at h1 ⊢; omega
    · dsimp at h2 ⊢; omega

/-- Cardinality of `kingThreeMulCenterFinset a b` equals `a * b`. -/
@[simp]
theorem card_kingThreeMulCenterFinset (a b : ℕ) :
    (kingThreeMulCenterFinset a b).card = a * b := by
  rw [← kingDomFinset_three_mul, card_kingDomFinset, natCeilDivThree_three_mul,
    natCeilDivThree_three_mul]

/-- `kingThreeMulCenterFinset a b` dominates `kingGraph (3 * a) (3 * b)`. -/
theorem isDominatingSet_kingThreeMulCenterFinset (a b : ℕ) :
    (kingGraph (3 * a) (3 * b)).IsDominatingSet
      (kingThreeMulCenterFinset a b : Set (Fin (3 * a) × Fin (3 * b))) := by
  rw [← kingDomFinset_three_mul]
  exact isDominatingSet_kingDomFinset (3 * a) (3 * b)

private lemma exact_packing_biUnion_eq {V I : Type*} [Fintype V] [Fintype I] [DecidableEq V]
    (G : SimpleGraph V) (anchor : I → V)
    (hdisj : Pairwise fun p q ↦
      Disjoint (G.closedNeighborFinset (anchor p)) (G.closedNeighborFinset (anchor q)))
    {S : Finset V} (hS : G.IsDominatingSet (S : Set V)) (hcard : S.card = Fintype.card I) :
    (∀ p : I, (S ∩ G.closedNeighborFinset (anchor p)).card = 1) ∧
      Finset.univ.biUnion (fun p : I ↦ S ∩ G.closedNeighborFinset (anchor p)) = S := by
  classical
  obtain ⟨hpos, hdisj', hsub⟩ := packing_step G anchor hdisj hS
  let f : I → Finset V := fun p ↦ S ∩ G.closedNeighborFinset (anchor p)
  have hsum_le : ∑ p ∈ Finset.univ, (f p).card ≤ Fintype.card I := by
    rw [← Finset.card_biUnion hdisj']; exact (Finset.card_le_card hsub).trans_eq hcard
  have hsum_eq : ∑ p ∈ Finset.univ, (f p).card = Fintype.card I :=
    le_antisymm hsum_le (by simpa using Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦ hpos p)
  have hcard_one : ∀ p : I, (f p).card = 1 := fun p ↦ by
    by_contra hne
    have hgt : 2 ≤ (f p).card := Nat.lt_of_le_of_ne (hpos p) (Ne.symm hne)
    have hsplit : (f p).card + ∑ q ∈ Finset.univ.erase p, (f q).card =
        ∑ q ∈ Finset.univ, (f q).card :=
      Finset.add_sum_erase Finset.univ (fun q : I ↦ (f q).card) (Finset.mem_univ p)
    have herase : Fintype.card I - 1 ≤ ∑ q ∈ Finset.univ.erase p, (f q).card :=
      (by simp [Finset.card_erase_of_mem (Finset.mem_univ p)] :
          Fintype.card I - 1 = ∑ _q ∈ Finset.univ.erase p, 1).trans_le
        (Finset.sum_le_sum fun q _ ↦ hpos q)
    have hposI : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨p⟩
    have hlt : Fintype.card I < ∑ q ∈ Finset.univ, (f q).card :=
      (by omega : Fintype.card I < (f p).card + (Fintype.card I - 1)).trans_le
        ((Nat.add_le_add_left herase _).trans_eq hsplit)
    exact Nat.ne_of_lt hlt hsum_eq.symm
  refine ⟨hcard_one, Finset.eq_of_subset_of_card_le hsub ?_⟩
  rw [Finset.card_biUnion hdisj', hsum_eq]; exact hcard.le

private lemma kingGraph_three_mul_fst_eq {a b : ℕ} {S : Finset (Fin (3 * a) × Fin (3 * b))}
    (hS : (kingGraph (3 * a) (3 * b)).IsDominatingSet (S : Set _)) (hcard : S.card = a * b) :
    ∀ s ∈ S, ∃ i : Fin a, s.1.1 = 3 * i.1 + 1 := by
  let tl : Fin a × Fin b → Fin (3 * a) × Fin (3 * b) := fun p ↦
    (⟨3 * p.1.1, by omega⟩, ⟨3 * p.2.1, by omega⟩)
  let bl : Fin a × Fin b → Fin (3 * a) × Fin (3 * b) := fun p ↦
    (⟨3 * p.1.1 + 2, by omega⟩, ⟨3 * p.2.1, by omega⟩)
  have hdisj_tl : Pairwise fun p q ↦
      Disjoint ((kingGraph (3 * a) (3 * b)).closedNeighborFinset (tl p))
        ((kingGraph (3 * a) (3 * b)).closedNeighborFinset (tl q)) := fun p q hpq ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro w hwp hwq
    rw [mem_closedNeighborFinset_kingGraph_iff] at hwp hwq; dsimp [tl] at hwp hwq
    exact hpq (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hdisj_bl : Pairwise fun p q ↦
      Disjoint ((kingGraph (3 * a) (3 * b)).closedNeighborFinset (bl p))
        ((kingGraph (3 * a) (3 * b)).closedNeighborFinset (bl q)) := fun p q hpq ↦ by
    dsimp only; rw [Finset.disjoint_left]; intro w hwp hwq
    rw [mem_closedNeighborFinset_kingGraph_iff] at hwp hwq; dsimp [bl] at hwp hwq
    exact hpq (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  have hpack_tl := exact_packing_biUnion_eq (kingGraph (3 * a) (3 * b)) tl hdisj_tl hS
    (by simpa using hcard)
  have hpack_bl := exact_packing_biUnion_eq (kingGraph (3 * a) (3 * b)) bl hdisj_bl hS
    (by simpa using hcard)
  have hs_ge_one : ∀ s ∈ S, 1 ≤ s.1.1 := fun s hs ↦ by
    rw [← hpack_bl.2] at hs
    obtain ⟨p, _, hsp⟩ := Finset.mem_biUnion.mp hs
    have hnb := (Finset.mem_inter.mp hsp).2
    rw [mem_closedNeighborFinset_kingGraph_iff] at hnb; dsimp [bl] at hnb; omega
  have hrow : ∀ k : ℕ, ∀ hk : k < a, ∀ j : Fin b, ∀ s ∈ S,
      s ∈ (kingGraph (3 * a) (3 * b)).closedNeighborFinset (tl (⟨k, hk⟩, j)) →
      s.1.1 = 3 * k + 1 := by
    intro k; induction k with
    | zero =>
      intro hk j s hs hnb
      rw [mem_closedNeighborFinset_kingGraph_iff] at hnb; dsimp [tl] at hnb
      have hs1 := hs_ge_one s hs; omega
    | succ k ih =>
      intro hk1 j s hs hnb
      have hk : k < a := Nat.lt_of_succ_lt hk1
      obtain ⟨t, ht_mem⟩ := Finset.card_pos.mp (by rw [hpack_tl.1 (⟨k, hk⟩, j)]; omega)
      have ht_inter := Finset.mem_inter.mp ht_mem
      have ht_fst : t.1.1 = 3 * k + 1 := ih hk j t ht_inter.1 ht_inter.2
      have ht_bl : t ∈ S ∩ (kingGraph (3 * a) (3 * b)).closedNeighborFinset (bl (⟨k, hk⟩, j)) := by
        refine Finset.mem_inter.mpr ⟨ht_inter.1, ?_⟩
        have ht_nb := ht_inter.2
        rw [mem_closedNeighborFinset_kingGraph_iff] at ht_nb ⊢; dsimp [tl, bl] at ht_nb ⊢; omega
      rw [mem_closedNeighborFinset_kingGraph_iff] at hnb; dsimp [tl] at hnb
      by_contra hne
      have hs_bl : s ∈ S ∩ (kingGraph (3 * a) (3 * b)).closedNeighborFinset (bl (⟨k, hk⟩, j)) := by
        refine Finset.mem_inter.mpr ⟨hs, ?_⟩
        rw [mem_closedNeighborFinset_kingGraph_iff]; dsimp [bl]; omega
      obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hpack_bl.1 (⟨k, hk⟩, j))
      have hst : s = t :=
        (by simpa [hu] using hs_bl : s = u).trans (by simpa [hu] using ht_bl : t = u).symm
      have hfst_eq := congrArg (fun q : Fin (3 * a) × Fin (3 * b) ↦ q.1.1) hst
      omega
  intro s hs
  rw [← hpack_tl.2] at hs
  obtain ⟨⟨i, j⟩, _, hsp⟩ := Finset.mem_biUnion.mp hs
  exact ⟨i, hrow i.1 i.2 j s (Finset.mem_inter.mp hsp).1 (Finset.mem_inter.mp hsp).2⟩

/-- When both side lengths are multiples of `3`, `kingGraph (3 * a) (3 * b)` has a unique
minimum dominating set of cardinality `a * b`, namely `kingThreeMulCenterFinset a b`. -/
theorem unique_min_dominatingSet_kingGraph_three_mul {a b : ℕ}
    {S : Finset (Fin (3 * a) × Fin (3 * b))}
    (hS : (kingGraph (3 * a) (3 * b)).IsDominatingSet (S : Set _))
    (hcard : S.card = a * b) :
    S = kingThreeMulCenterFinset a b := by
  have hfst := kingGraph_three_mul_fst_eq hS hcard
  let e := kingGraphSwapIso (3 * a) (3 * b)
  let S' : Finset (Fin (3 * b) × Fin (3 * a)) := S.map e.toEquiv.toEmbedding
  have hS' : (kingGraph (3 * b) (3 * a)).IsDominatingSet (S' : Set _) := by
    simpa [S', Finset.coe_map] using (e.isDominatingSet_image_iff (S : Set _)).mpr hS
  have hsnd_swap := kingGraph_three_mul_fst_eq hS' (by rw [Finset.card_map, hcard, mul_comm])
  have hsub : S ⊆ kingThreeMulCenterFinset a b := by
    intro ⟨x, y⟩ hmem
    obtain ⟨i, hi⟩ := hfst (x, y) hmem
    obtain ⟨j, hj⟩ := hsnd_swap (e (x, y)) (Finset.mem_map.mpr ⟨(x, y), hmem, rfl⟩)
    have hj' : y.1 = 3 * j.1 + 1 := by simpa [e] using hj
    rw [kingThreeMulCenterFinset_def, Finset.mem_image]
    exact ⟨(i, j), Finset.mem_univ _, Prod.ext (Fin.ext hi.symm) (Fin.ext hj'.symm)⟩
  exact Finset.eq_of_subset_of_card_le hsub (by rw [card_kingThreeMulCenterFinset, hcard])

/-- The family of minimum dominating sets of `kingGraph (3 * a) (3 * b)` is the singleton
`{kingThreeMulCenterFinset a b}`. -/
theorem dominatingSetsOfCard_kingGraph_three_mul (a b : ℕ) :
    (kingGraph (3 * a) (3 * b)).dominatingSetsOfCard (a * b) =
      {kingThreeMulCenterFinset a b} := by
  ext S
  rw [mem_dominatingSetsOfCard, Finset.mem_singleton]
  refine ⟨fun ⟨hS, hcard⟩ ↦ unique_min_dominatingSet_kingGraph_three_mul hS hcard, ?_⟩
  rintro rfl
  exact ⟨isDominatingSet_kingThreeMulCenterFinset a b, card_kingThreeMulCenterFinset a b⟩

/-- On a `3a × 3b` king graph, there is a unique dominating set of minimum cardinality `a * b`. -/
theorem dominationCount_kingGraph_three_mul (a b : ℕ) :
    (kingGraph (3 * a) (3 * b)).dominationCount (a * b) = 1 := by
  rw [dominationCount_def, dominatingSetsOfCard_kingGraph_three_mul, Finset.card_singleton]

end KingDomination

/-! ### 2. Total Dominating-Set Counts, Sandwiches, and Supermultiplicativity -/

section TotalDomCounts

/-- Total number of dominating sets of `gridGraph m n` as a real number. -/
noncomputable def gridTotalDom (m n : ℕ) : ℝ := ((gridGraph m n).dominatingFinsets.card : ℝ)
/-- Total number of dominating sets of `cylinderGraph m n` as a real number. -/
noncomputable def cylTotalDom (m n : ℕ) : ℝ := ((cylinderGraph m n).dominatingFinsets.card : ℝ)
/-- Total number of dominating sets of `torusGraph m n` as a real number. -/
noncomputable def torusTotalDom (m n : ℕ) : ℝ := ((torusGraph m n).dominatingFinsets.card : ℝ)
/-- Total number of dominating sets of `kingGraph m n` as a real number. -/
noncomputable def kingTotalDom (m n : ℕ) : ℝ := ((kingGraph m n).dominatingFinsets.card : ℝ)

lemma gridTotalDom_def (m n : ℕ) :
    gridTotalDom m n = ((gridGraph m n).dominatingFinsets.card : ℝ) := rfl
lemma cylTotalDom_def (m n : ℕ) :
    cylTotalDom m n = ((cylinderGraph m n).dominatingFinsets.card : ℝ) := rfl
lemma torusTotalDom_def (m n : ℕ) :
    torusTotalDom m n = ((torusGraph m n).dominatingFinsets.card : ℝ) := rfl
lemma kingTotalDom_def (m n : ℕ) :
    kingTotalDom m n = ((kingGraph m n).dominatingFinsets.card : ℝ) := rfl

/-- Evaluating the domination polynomial of `gridGraph m n` at `1` gives `gridTotalDom m n`. -/
theorem eval_one_gridGraph_eq_gridTotalDom (m n : ℕ) :
    (((gridGraph m n).dominationPolynomial.eval 1 : ℤ) : ℝ) = gridTotalDom m n := by
  rw [gridTotalDom_def]; exact_mod_cast (gridGraph m n).eval_one_dominationPolynomial
/-- Evaluating the domination polynomial of `cylinderGraph m n` at `1` gives `cylTotalDom m n`. -/
theorem eval_one_cylinderGraph_eq_cylTotalDom (m n : ℕ) :
    (((cylinderGraph m n).dominationPolynomial.eval 1 : ℤ) : ℝ) = cylTotalDom m n := by
  rw [cylTotalDom_def]; exact_mod_cast (cylinderGraph m n).eval_one_dominationPolynomial
/-- Evaluating the domination polynomial of `torusGraph m n` at `1` gives `torusTotalDom m n`. -/
theorem eval_one_torusGraph_eq_torusTotalDom (m n : ℕ) :
    (((torusGraph m n).dominationPolynomial.eval 1 : ℤ) : ℝ) = torusTotalDom m n := by
  rw [torusTotalDom_def]; exact_mod_cast (torusGraph m n).eval_one_dominationPolynomial
/-- Evaluating the domination polynomial of `kingGraph m n` at `1` gives `kingTotalDom m n`. -/
theorem eval_one_kingGraph_eq_kingTotalDom (m n : ℕ) :
    (((kingGraph m n).dominationPolynomial.eval 1 : ℤ) : ℝ) = kingTotalDom m n := by
  rw [kingTotalDom_def]; exact_mod_cast (kingGraph m n).eval_one_dominationPolynomial

private lemma one_le_card_dominatingFinsets {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (1 : ℝ) ≤ (G.dominatingFinsets.card : ℝ) := by
  exact_mod_cast Finset.card_pos.mpr ⟨Finset.univ, G.univ_mem_dominatingFinsets⟩

private lemma card_dominatingFinsets_le_two_pow {m n : ℕ} (G : SimpleGraph (Fin m × Fin n)) :
    (G.dominatingFinsets.card : ℝ) ≤ (2 : ℝ) ^ (m * n) := by
  have hle : G.dominatingFinsets.card ≤ (Finset.univ : Finset (Finset (Fin m × Fin n))).card :=
    Finset.card_le_card (Finset.subset_univ _)
  have hpow : G.dominatingFinsets.card ≤ 2 ^ (m * n) := by
    simpa [Fintype.card_finset, Fintype.card_prod, Fintype.card_fin] using hle
  exact_mod_cast hpow

private lemma card_dominatingFinsets_eq_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    (G.dominatingFinsets.card : ℝ) = (H.dominatingFinsets.card : ℝ) := by
  exact_mod_cast (Fintype.card_coe G.dominatingFinsets).symm.trans
    ((Fintype.card_congr e.dominatingFinsetsEquiv).trans (Fintype.card_coe H.dominatingFinsets))

private lemma card_dominatingFinsets_mono {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (h : G ≤ H) : (G.dominatingFinsets.card : ℝ) ≤ (H.dominatingFinsets.card : ℝ) := by
  have hsub : G.dominatingFinsets ⊆ H.dominatingFinsets := fun S hS ↦
    (H.mem_dominatingFinsets S).mpr (((G.mem_dominatingFinsets S).mp hS).of_le h)
  exact_mod_cast Finset.card_le_card hsub

/-- Every grid graph has at least one dominating set. -/
theorem one_le_gridTotalDom (m n : ℕ) : 1 ≤ gridTotalDom m n :=
  one_le_card_dominatingFinsets (gridGraph m n)
/-- Every grid graph has at most `2 ^ (m * n)` dominating sets. -/
theorem gridTotalDom_le_two_pow (m n : ℕ) : gridTotalDom m n ≤ (2 : ℝ) ^ (m * n) :=
  card_dominatingFinsets_le_two_pow (gridGraph m n)
/-- Every cylinder graph has at least one dominating set. -/
theorem one_le_cylTotalDom (m n : ℕ) : 1 ≤ cylTotalDom m n :=
  one_le_card_dominatingFinsets (cylinderGraph m n)
/-- Every cylinder graph has at most `2 ^ (m * n)` dominating sets. -/
theorem cylTotalDom_le_two_pow (m n : ℕ) : cylTotalDom m n ≤ (2 : ℝ) ^ (m * n) :=
  card_dominatingFinsets_le_two_pow (cylinderGraph m n)
/-- Every torus graph has at least one dominating set. -/
theorem one_le_torusTotalDom (m n : ℕ) : 1 ≤ torusTotalDom m n :=
  one_le_card_dominatingFinsets (torusGraph m n)
/-- Every torus graph has at most `2 ^ (m * n)` dominating sets. -/
theorem torusTotalDom_le_two_pow (m n : ℕ) : torusTotalDom m n ≤ (2 : ℝ) ^ (m * n) :=
  card_dominatingFinsets_le_two_pow (torusGraph m n)
/-- Every king graph has at least one dominating set. -/
theorem one_le_kingTotalDom (m n : ℕ) : 1 ≤ kingTotalDom m n :=
  one_le_card_dominatingFinsets (kingGraph m n)
/-- Every king graph has at most `2 ^ (m * n)` dominating sets. -/
theorem kingTotalDom_le_two_pow (m n : ℕ) : kingTotalDom m n ≤ (2 : ℝ) ^ (m * n) :=
  card_dominatingFinsets_le_two_pow (kingGraph m n)
/-- Symmetry of `gridTotalDom` under swapping `m` and `n`. -/
theorem gridTotalDom_swap (m n : ℕ) : gridTotalDom m n = gridTotalDom n m :=
  card_dominatingFinsets_eq_of_iso (gridGraphSwapIso m n)
/-- Symmetry of `torusTotalDom` under swapping `m` and `n`. -/
theorem torusTotalDom_swap (m n : ℕ) : torusTotalDom m n = torusTotalDom n m :=
  card_dominatingFinsets_eq_of_iso (torusGraphSwapIso m n)
/-- Symmetry of `kingTotalDom` under swapping `m` and `n`. -/
theorem kingTotalDom_swap (m n : ℕ) : kingTotalDom m n = kingTotalDom n m :=
  card_dominatingFinsets_eq_of_iso (kingGraphSwapIso m n)
/-- Span-subgraph monotonicity between grid and cylinder graphs. -/
theorem gridTotalDom_le_cylTotalDom (m n : ℕ) : gridTotalDom m n ≤ cylTotalDom m n :=
  card_dominatingFinsets_mono (gridGraph_le_cylinderGraph m n)
/-- Span-subgraph monotonicity between cylinder and torus graphs. -/
theorem cylTotalDom_le_torusTotalDom (m n : ℕ) : cylTotalDom m n ≤ torusTotalDom m n :=
  card_dominatingFinsets_mono (cylinderGraph_le_torusGraph m n)
/-- Span-subgraph monotonicity between grid and king graphs. -/
theorem gridTotalDom_le_kingTotalDom (m n : ℕ) : gridTotalDom m n ≤ kingTotalDom m n :=
  card_dominatingFinsets_mono (gridGraph_le_kingGraph m n)

private lemma cycleGraph_adj_interior {m : ℕ} {i i' : Fin m}
    (hi1 : 1 ≤ i.1) (hi2 : i.1 + 2 ≤ m) (hadj : (cycleGraph m).Adj i i') :
    i.1 + 1 = i'.1 ∨ i'.1 + 1 = i.1 := by
  rw [cycleGraph_adj'] at hadj
  rcases hadj with h | h
  · rw [Fin.sub_def] at h; dsimp only at h
    by_cases hle : i'.1 ≤ i.1
    · have hm : (m - i'.1 + i.1) % m = i.1 - i'.1 := by
        rw [show m - i'.1 + i.1 = (i.1 - i'.1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · rw [Fin.sub_def] at h; dsimp only at h
    by_cases hle : i.1 ≤ i'.1
    · have hm : (m - i.1 + i'.1) % m = i'.1 - i.1 := by
        rw [show m - i.1 + i'.1 = (i'.1 - i.1) + m by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hm] at h; omega
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega

/-- Horizontal boundary-shift inequality: adding two full occupied boundary columns embeds
every dominating set of `cylinderGraph m n` injectively into a dominating set of
`gridGraph (m + 2) n`. -/
theorem cylTotalDom_le_gridTotalDom_add_two (m n : ℕ) :
    cylTotalDom m n ≤ gridTotalDom (m + 2) n := by
  let leftB : Finset (Fin (m + 2) × Fin n) :=
    Finset.univ.image fun j : Fin n ↦ (⟨0, by omega⟩, j)
  let rightB : Finset (Fin (m + 2) × Fin n) :=
    Finset.univ.image fun j : Fin n ↦ (⟨m + 1, by omega⟩, j)
  let shiftFun : Fin m × Fin n → Fin (m + 2) × Fin n := fun p ↦ (⟨p.1.1 + 1, by omega⟩, p.2)
  let shift : (Fin m × Fin n) ↪ (Fin (m + 2) × Fin n) :=
    ⟨shiftFun, fun p q h ↦ by
      simp only [shiftFun, Prod.mk.injEq, Fin.ext_iff] at h
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext h.2)⟩
  let φ : Finset (Fin m × Fin n) → Finset (Fin (m + 2) × Fin n) :=
    fun S ↦ leftB ∪ rightB ∪ S.map shift
  have hshift_apply : ∀ p, shift p = shiftFun p := fun _ ↦ rfl
  have hφ_inj : Function.Injective φ := fun S₁ S₂ heq ↦ Finset.ext fun p ↦ by
    have hmem : shift p ∈ φ S₁ ↔ shift p ∈ φ S₂ := by rw [heq]
    have hnotL : shift p ∉ leftB := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have hv := congrArg (fun q : Fin (m + 2) × Fin n ↦ q.1.1) (hj.trans (hshift_apply p))
      dsimp [shiftFun] at hv; omega
    have hnotR : shift p ∉ rightB := fun h ↦ by
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
      have hv := congrArg (fun q : Fin (m + 2) × Fin n ↦ q.1.1) (hj.trans (hshift_apply p))
      dsimp [shiftFun] at hv; omega
    simpa [φ, hnotL, hnotR] using hmem
  have hφ_maps : ∀ S ∈ (cylinderGraph m n).dominatingFinsets,
      φ S ∈ (gridGraph (m + 2) n).dominatingFinsets := by
    intro S hS; rw [mem_dominatingFinsets] at hS ⊢; intro ⟨x, j⟩ hx
    have hx0 : x.1 ≠ 0 := fun h ↦ hx <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext (Fin.ext h.symm) rfl⟩
    have hxm : x.1 ≠ m + 1 := fun h ↦ hx <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨j, Finset.mem_univ _, Prod.ext (Fin.ext h.symm) rfl⟩
    by_cases hx1 : x.1 = 1
    · refine ⟨(⟨0, by omega⟩, j), Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
        gridGraph_adj_coords.mpr (Or.inl ⟨Or.inr (by dsimp; omega), rfl⟩)⟩
    · by_cases hxm1 : x.1 = m
      · refine ⟨(⟨m + 1, by omega⟩, j), Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩,
          gridGraph_adj_coords.mpr (Or.inl ⟨Or.inl (by dsimp; omega), rfl⟩)⟩
      · have hx2 : 2 ≤ x.1 ∧ x.1 + 1 ≤ m := by omega
        let i : Fin m := ⟨x.1 - 1, by omega⟩
        have hi_not : (i, j) ∉ S := fun h ↦ hx <| Finset.mem_union_right _ <|
          Finset.mem_map.mpr ⟨(i, j), h,
            (hshift_apply (i, j)).trans (Prod.ext (Fin.ext (by dsimp [shiftFun, i]; omega)) rfl)⟩
        obtain ⟨⟨i', j'⟩, hij'S, hadj⟩ := hS (i, j) hi_not
        refine ⟨shift (i', j'), Finset.mem_union_right _ (Finset.mem_map_of_mem shift hij'S), ?_⟩
        rw [cylinderGraph_adj] at hadj; rw [gridGraph_adj_coords, hshift_apply]
        rcases hadj with ⟨hci, rfl⟩ | ⟨hpj, rfl⟩
        · have hstep := cycleGraph_adj_interior (i := i) (i' := i')
            (by dsimp [i]; omega) (by dsimp [i]; omega) hci
          dsimp [i] at hstep; exact Or.inl ⟨by dsimp [shiftFun]; omega, rfl⟩
        · rw [pathGraph_adj] at hpj; exact Or.inr ⟨hpj, Fin.ext (by dsimp [shiftFun, i]; omega)⟩
  rw [cylTotalDom_def, gridTotalDom_def]
  exact_mod_cast Finset.card_le_card_of_injOn φ hφ_maps (fun _ _ _ _ h ↦ hφ_inj h)

/-- Vertical boundary-shift inequality: adding two full occupied boundary rows embeds every
dominating set of `torusGraph m n` injectively into a dominating set of
`cylinderGraph m (n + 2)`. -/
theorem torusTotalDom_le_cylTotalDom_add_two (m n : ℕ) :
    torusTotalDom m n ≤ cylTotalDom m (n + 2) := by
  let topB : Finset (Fin m × Fin (n + 2)) := Finset.univ.image fun i : Fin m ↦ (i, ⟨0, by omega⟩)
  let botB : Finset (Fin m × Fin (n + 2)) :=
    Finset.univ.image fun i : Fin m ↦ (i, ⟨n + 1, by omega⟩)
  let shiftFun : Fin m × Fin n → Fin m × Fin (n + 2) := fun p ↦ (p.1, ⟨p.2.1 + 1, by omega⟩)
  let shift : (Fin m × Fin n) ↪ (Fin m × Fin (n + 2)) :=
    ⟨shiftFun, fun p q h ↦ by
      simp only [shiftFun, Prod.mk.injEq, Fin.ext_iff] at h
      exact Prod.ext (Fin.ext h.1) (Fin.ext (by omega))⟩
  let φ : Finset (Fin m × Fin n) → Finset (Fin m × Fin (n + 2)) :=
    fun S ↦ topB ∪ botB ∪ S.map shift
  have hshift_apply : ∀ p, shift p = shiftFun p := fun _ ↦ rfl
  have hφ_inj : Function.Injective φ := fun S₁ S₂ heq ↦ Finset.ext fun p ↦ by
    have hmem : shift p ∈ φ S₁ ↔ shift p ∈ φ S₂ := by rw [heq]
    have hnotT : shift p ∉ topB := fun h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have hv := congrArg (fun q : Fin m × Fin (n + 2) ↦ q.2.1) (hi.trans (hshift_apply p))
      dsimp [shiftFun] at hv; omega
    have hnotB : shift p ∉ botB := fun h ↦ by
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp h
      have hv := congrArg (fun q : Fin m × Fin (n + 2) ↦ q.2.1) (hi.trans (hshift_apply p))
      dsimp [shiftFun] at hv; omega
    simpa [φ, hnotT, hnotB] using hmem
  have hφ_maps : ∀ S ∈ (torusGraph m n).dominatingFinsets,
      φ S ∈ (cylinderGraph m (n + 2)).dominatingFinsets := by
    intro S hS; rw [mem_dominatingFinsets] at hS ⊢; intro ⟨i, y⟩ hy
    have hy0 : y.1 ≠ 0 := fun h ↦ hy <| Finset.mem_union_left _ <| Finset.mem_union_left _ <|
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl (Fin.ext h.symm)⟩
    have hyn : y.1 ≠ n + 1 := fun h ↦ hy <| Finset.mem_union_left _ <| Finset.mem_union_right _ <|
      Finset.mem_image.mpr ⟨i, Finset.mem_univ _, Prod.ext rfl (Fin.ext h.symm)⟩
    by_cases hy1 : y.1 = 1
    · refine ⟨(i, ⟨0, by omega⟩), Finset.mem_union_left _ <| Finset.mem_union_left _ <|
        Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
        cylinderGraph_adj.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inr (by dsimp; omega)), rfl⟩)⟩
    · by_cases hyn1 : y.1 = n
      · refine ⟨(i, ⟨n + 1, by omega⟩), Finset.mem_union_left _ <| Finset.mem_union_right _ <|
          Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩,
          cylinderGraph_adj.mpr (Or.inr ⟨pathGraph_adj.mpr (Or.inl (by dsimp; omega)), rfl⟩)⟩
      · have hy2 : 2 ≤ y.1 ∧ y.1 + 1 ≤ n := by omega
        let j : Fin n := ⟨y.1 - 1, by omega⟩
        have hj_not : (i, j) ∉ S := fun h ↦ hy <| Finset.mem_union_right _ <|
          Finset.mem_map.mpr ⟨(i, j), h,
            (hshift_apply (i, j)).trans (Prod.ext rfl (Fin.ext (by dsimp [shiftFun, j]; omega)))⟩
        obtain ⟨⟨i', j'⟩, hij'S, hadj⟩ := hS (i, j) hj_not
        refine ⟨shift (i', j'), Finset.mem_union_right _ (Finset.mem_map_of_mem shift hij'S), ?_⟩
        rw [torusGraph_adj] at hadj; rw [cylinderGraph_adj, hshift_apply]
        rcases hadj with ⟨hci, rfl⟩ | ⟨hcj, rfl⟩
        · exact Or.inl ⟨hci, Fin.ext (by dsimp [shiftFun, j]; omega)⟩
        · have hstep := cycleGraph_adj_interior (i := j) (i' := j')
            (by dsimp [j]; omega) (by dsimp [j]; omega) hcj
          dsimp [j] at hstep; exact Or.inr ⟨pathGraph_adj.mpr (by dsimp [shiftFun]; omega), rfl⟩
  rw [torusTotalDom_def, cylTotalDom_def]
  exact_mod_cast Finset.card_le_card_of_injOn φ hφ_maps (fun _ _ _ _ h ↦ hφ_inj h)

private lemma card_dominatingFinsets_mul_le_of_split {m n₁ n₂ : ℕ}
    (G₁ : SimpleGraph (Fin m × Fin n₁)) (G₂ : SimpleGraph (Fin m × Fin n₂))
    (G : SimpleGraph (Fin m × Fin (n₁ + n₂)))
    (h₁ : ∀ u v, G₁.Adj u v → G.Adj (u.1, Fin.castAdd n₂ u.2) (v.1, Fin.castAdd n₂ v.2))
    (h₂ : ∀ u v, G₂.Adj u v → G.Adj (u.1, Fin.natAdd n₁ u.2) (v.1, Fin.natAdd n₁ v.2)) :
    (G₁.dominatingFinsets.card : ℝ) * (G₂.dominatingFinsets.card : ℝ) ≤
      (G.dominatingFinsets.card : ℝ) := by
  let f₁ : Fin m × Fin n₁ → Fin m × Fin (n₁ + n₂) := fun p ↦ (p.1, Fin.castAdd n₂ p.2)
  let f₂ : Fin m × Fin n₂ → Fin m × Fin (n₁ + n₂) := fun p ↦ (p.1, Fin.natAdd n₁ p.2)
  let ι₁ : (Fin m × Fin n₁) ↪ (Fin m × Fin (n₁ + n₂)) := ⟨f₁, fun p q h ↦ by
    simp only [f₁, Prod.mk.injEq, Fin.castAdd_inj] at h; exact Prod.ext h.1 h.2⟩
  let ι₂ : (Fin m × Fin n₂) ↪ (Fin m × Fin (n₁ + n₂)) := ⟨f₂, fun p q h ↦ by
    simp only [f₂, Prod.mk.injEq, Fin.natAdd_inj] at h; exact Prod.ext h.1 h.2⟩
  let ψ : Finset (Fin m × Fin n₁) × Finset (Fin m × Fin n₂) →
      Finset (Fin m × Fin (n₁ + n₂)) := fun P ↦ P.1.map ι₁ ∪ P.2.map ι₂
  have hι₁ : ∀ p, ι₁ p = f₁ p := fun _ ↦ rfl
  have hι₂ : ∀ p, ι₂ p = f₂ p := fun _ ↦ rfl
  have hdisj_range : ∀ p₁ p₂, ι₁ p₁ ≠ ι₂ p₂ := fun p₁ p₂ h ↦ by
    have hv := congrArg (fun q : Fin m × Fin (n₁ + n₂) ↦ q.2.1)
      ((hι₁ p₁).symm.trans (h.trans (hι₂ p₂)))
    simp [f₁, f₂] at hv; omega
  have hψ_inj : Function.Injective ψ := by
    intro ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ heq
    have hS : S₁ = S₂ := Finset.ext fun p ↦ by
      have hmem : ι₁ p ∈ ψ (S₁, T₁) ↔ ι₁ p ∈ ψ (S₂, T₂) := by rw [heq]
      have h1 : ¬ ∃ q ∈ T₁, ι₂ q = ι₁ p := fun ⟨q, _, h⟩ ↦ hdisj_range p q h.symm
      have h2 : ¬ ∃ q ∈ T₂, ι₂ q = ι₁ p := fun ⟨q, _, h⟩ ↦ hdisj_range p q h.symm
      simpa [ψ, h1, h2] using hmem
    have hT : T₁ = T₂ := Finset.ext fun q ↦ by
      have hmem : ι₂ q ∈ ψ (S₁, T₁) ↔ ι₂ q ∈ ψ (S₂, T₂) := by rw [heq]
      have h1 : ¬ ∃ p ∈ S₁, ι₁ p = ι₂ q := fun ⟨p, _, h⟩ ↦ hdisj_range p q h
      have h2 : ¬ ∃ p ∈ S₂, ι₁ p = ι₂ q := fun ⟨p, _, h⟩ ↦ hdisj_range p q h
      simpa [ψ, h1, h2] using hmem
    exact Prod.ext hS hT
  have hψ_maps : ∀ P ∈ G₁.dominatingFinsets ×ˢ G₂.dominatingFinsets,
      ψ P ∈ G.dominatingFinsets := by
    intro ⟨S, T⟩ hP
    rw [Finset.mem_product, mem_dominatingFinsets, mem_dominatingFinsets] at hP
    rw [mem_dominatingFinsets]
    intro ⟨i, j⟩ hij
    by_cases hj : j.1 < n₁
    · let j₁ : Fin n₁ := ⟨j.1, hj⟩
      have heq1 : ι₁ (i, j₁) = (i, j) := (hι₁ (i, j₁)).trans (Prod.ext rfl (Fin.ext rfl))
      have hnot : (i, j₁) ∉ S := fun h ↦ hij <| Finset.mem_union_left _ <|
        Finset.mem_map.mpr ⟨(i, j₁), h, heq1⟩
      obtain ⟨v, hvS, hadj⟩ := hP.1 (i, j₁) hnot
      exact ⟨ι₁ v, Finset.mem_union_left _ (Finset.mem_map_of_mem ι₁ hvS),
        heq1 ▸ (hι₁ v).symm ▸ h₁ (i, j₁) v hadj⟩
    · let j₂ : Fin n₂ := ⟨j.1 - n₁, by omega⟩
      have heq2 : ι₂ (i, j₂) = (i, j) :=
        (hι₂ (i, j₂)).trans (Prod.ext rfl (Fin.ext (by dsimp [f₂, j₂]; omega)))
      have hnot : (i, j₂) ∉ T := fun h ↦ hij <| Finset.mem_union_right _ <|
        Finset.mem_map.mpr ⟨(i, j₂), h, heq2⟩
      obtain ⟨v, hvT, hadj⟩ := hP.2 (i, j₂) hnot
      exact ⟨ι₂ v, Finset.mem_union_right _ (Finset.mem_map_of_mem ι₂ hvT),
        heq2 ▸ (hι₂ v).symm ▸ h₂ (i, j₂) v hadj⟩
  have hcard := Finset.card_le_card_of_injOn ψ hψ_maps (fun _ _ _ _ h ↦ hψ_inj h)
  rw [Finset.card_product] at hcard
  exact_mod_cast hcard

/-- Vertical supermultiplicativity of `gridTotalDom`. -/
theorem gridTotalDom_mul_le_add_right (m n₁ n₂ : ℕ) :
    gridTotalDom m n₁ * gridTotalDom m n₂ ≤ gridTotalDom m (n₁ + n₂) := by
  refine card_dominatingFinsets_mul_le_of_split
    (gridGraph m n₁) (gridGraph m n₂) (gridGraph m (n₁ + n₂)) ?_ ?_
  · intro u v h; rw [gridGraph_adj] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg (Fin.castAdd n₂) h2⟩
    · rw [pathGraph_adj] at h1; exact Or.inr ⟨pathGraph_adj.mpr (by simpa using h1), h2⟩
  · intro u v h; rw [gridGraph_adj] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg (Fin.natAdd n₁) h2⟩
    · rw [pathGraph_adj] at h1
      exact Or.inr ⟨pathGraph_adj.mpr (by simp only [Fin.val_natAdd]; omega), h2⟩

/-- Horizontal supermultiplicativity of `gridTotalDom`. -/
theorem gridTotalDom_mul_le_add_left (m₁ m₂ n : ℕ) :
    gridTotalDom m₁ n * gridTotalDom m₂ n ≤ gridTotalDom (m₁ + m₂) n := by
  rw [gridTotalDom_swap m₁ n, gridTotalDom_swap m₂ n, gridTotalDom_swap (m₁ + m₂) n]
  exact gridTotalDom_mul_le_add_right n m₁ m₂

/-- `gridTotalDom` is positive-index rectangularly supermultiplicative. -/
theorem posRectSupermultiplicative_gridTotalDom :
    Subadditive.PosRectSupermultiplicative gridTotalDom :=
  ⟨fun m₁ m₂ n _ _ _ ↦ gridTotalDom_mul_le_add_left m₁ m₂ n,
   fun m n₁ n₂ _ _ _ ↦ gridTotalDom_mul_le_add_right m n₁ n₂⟩

/-- Vertical supermultiplicativity of `cylTotalDom`. -/
theorem cylTotalDom_mul_le_add_right (m n₁ n₂ : ℕ) :
    cylTotalDom m n₁ * cylTotalDom m n₂ ≤ cylTotalDom m (n₁ + n₂) := by
  refine card_dominatingFinsets_mul_le_of_split
    (cylinderGraph m n₁) (cylinderGraph m n₂) (cylinderGraph m (n₁ + n₂)) ?_ ?_
  · intro u v h; rw [cylinderGraph_adj] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg (Fin.castAdd n₂) h2⟩
    · rw [pathGraph_adj] at h1; exact Or.inr ⟨pathGraph_adj.mpr (by simpa using h1), h2⟩
  · intro u v h; rw [cylinderGraph_adj] at h ⊢
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, congrArg (Fin.natAdd n₁) h2⟩
    · rw [pathGraph_adj] at h1
      exact Or.inr ⟨pathGraph_adj.mpr (by simp only [Fin.val_natAdd]; omega), h2⟩

/-- For every fixed `m`, `cylTotalDom m` is positive-index supermultiplicative in `n`. -/
theorem posSupermultiplicative_cylTotalDom (m : ℕ) :
    Subadditive.PosSupermultiplicative (cylTotalDom m) :=
  fun n₁ n₂ _ _ ↦ cylTotalDom_mul_le_add_right m n₁ n₂

/-- Vertical supermultiplicativity of `kingTotalDom`. -/
theorem kingTotalDom_mul_le_add_right (m n₁ n₂ : ℕ) :
    kingTotalDom m n₁ * kingTotalDom m n₂ ≤ kingTotalDom m (n₁ + n₂) := by
  refine card_dominatingFinsets_mul_le_of_split
    (kingGraph m n₁) (kingGraph m n₂) (kingGraph m (n₁ + n₂)) ?_ ?_
  · intro u v h; rw [kingGraph_adj] at h ⊢
    refine ⟨fun heq ↦ h.1 (Prod.ext (Prod.mk.inj heq).1
      (Fin.castAdd_inj.mp (Prod.mk.inj heq).2)), h.2.1, ?_⟩
    rcases h.2.2 with h2 | h2
    · exact Or.inl (congrArg (Fin.castAdd n₂) h2)
    · rw [pathGraph_adj] at h2; exact Or.inr (pathGraph_adj.mpr (by simpa using h2))
  · intro u v h; rw [kingGraph_adj] at h ⊢
    refine ⟨fun heq ↦ h.1 (Prod.ext (Prod.mk.inj heq).1 (Fin.ext (by
      have hv := congrArg Fin.val (Prod.mk.inj heq).2
      simp only [Fin.val_natAdd] at hv; omega))), h.2.1, ?_⟩
    rcases h.2.2 with h2 | h2
    · exact Or.inl (congrArg (Fin.natAdd n₁) h2)
    · rw [pathGraph_adj] at h2
      exact Or.inr (pathGraph_adj.mpr (by simp only [Fin.val_natAdd]; omega))

/-- Horizontal supermultiplicativity of `kingTotalDom`. -/
theorem kingTotalDom_mul_le_add_left (m₁ m₂ n : ℕ) :
    kingTotalDom m₁ n * kingTotalDom m₂ n ≤ kingTotalDom (m₁ + m₂) n := by
  rw [kingTotalDom_swap m₁ n, kingTotalDom_swap m₂ n, kingTotalDom_swap (m₁ + m₂) n]
  exact kingTotalDom_mul_le_add_right n m₁ m₂

/-- `kingTotalDom` is positive-index rectangularly supermultiplicative. -/
theorem posRectSupermultiplicative_kingTotalDom :
    Subadditive.PosRectSupermultiplicative kingTotalDom :=
  ⟨fun m₁ m₂ n _ _ _ ↦ kingTotalDom_mul_le_add_left m₁ m₂ n,
   fun m n₁ n₂ _ _ _ ↦ kingTotalDom_mul_le_add_right m n₁ n₂⟩

end TotalDomCounts

/-! ### 3. Growth Constants and Asymptotic Limit Theorems -/

section GrowthRates

/-- The 2D asymptotic growth constant $\mu$ of dominating sets on the grid graph. -/
noncomputable def gridGrowthConst : ℝ := Subadditive.rectGrowthConst gridTotalDom
/-- The fixed-width growth constant $\mu_m$ of dominating sets on the width-`m` grid graph. -/
noncomputable def gridWidthGrowthConst (m : ℕ) : ℝ := Subadditive.rowGrowthConst gridTotalDom m
/-- The fixed-width growth constant $\overline{\mu}_m$ of dominating sets on the width-`m`
cylinder graph. -/
noncomputable def cylWidthGrowthConst (m : ℕ) : ℝ := Subadditive.rowGrowthConst cylTotalDom m
/-- The 2D asymptotic growth constant $\eta$ of dominating sets on the king graph. -/
noncomputable def kingGrowthConst : ℝ := Subadditive.rectGrowthConst kingTotalDom
/-- The fixed-width growth constant $\eta_m$ of dominating sets on the width-`m` king graph. -/
noncomputable def kingWidthGrowthConst (m : ℕ) : ℝ := Subadditive.rowGrowthConst kingTotalDom m

lemma gridGrowthConst_def : gridGrowthConst = Subadditive.rectGrowthConst gridTotalDom := rfl
lemma gridWidthGrowthConst_def (m : ℕ) :
    gridWidthGrowthConst m = Subadditive.rowGrowthConst gridTotalDom m := rfl
lemma cylWidthGrowthConst_def (m : ℕ) :
    cylWidthGrowthConst m = Subadditive.rowGrowthConst cylTotalDom m := rfl
lemma kingGrowthConst_def : kingGrowthConst = Subadditive.rectGrowthConst kingTotalDom := rfl
lemma kingWidthGrowthConst_def (m : ℕ) :
    kingWidthGrowthConst m = Subadditive.rowGrowthConst kingTotalDom m := rfl

/-- Bounds $1 \le \mu \le 2$ for the grid growth constant. -/
theorem gridGrowthConst_bounds : 1 ≤ gridGrowthConst ∧ gridGrowthConst ≤ 2 :=
  Subadditive.PosRectSupermultiplicative.rectGrowthConst_bounds
    (fun m n _ _ ↦ one_le_gridTotalDom m n) (fun m n _ _ ↦ gridTotalDom_le_two_pow m n)
    (by norm_num)

/-- Two-dimensional Fekete limit for the grid graph:
$G_{m \times n}(1)^{1 / (m n)} \to \mu$ as $m, n \to \infty$. -/
theorem tendsto_gridTotalDom_growth :
    Tendsto (fun p : ℕ × ℕ ↦ (gridTotalDom p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 gridGrowthConst) :=
  posRectSupermultiplicative_gridTotalDom.tendsto_rpow_rectGrowthConst
    (fun m n _ _ ↦ one_le_gridTotalDom m n) (fun m n _ _ ↦ gridTotalDom_le_two_pow m n)

/-- Fixed-width limit for the grid graph: for $m \ge 1$,
$G_{m \times n}(1)^{1 / (m n)} \to \mu_m$ as $n \to \infty$. -/
theorem tendsto_gridTotalDom_fixed_width {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (gridTotalDom m n) ^ (((m : ℝ) * (n : ℝ))⁻¹))
      atTop (𝓝 (gridWidthGrowthConst m)) :=
  posRectSupermultiplicative_gridTotalDom.tendsto_rpow_rowGrowthConst hm
    (fun m n _ _ ↦ one_le_gridTotalDom m n) (fun m n _ _ ↦ gridTotalDom_le_two_pow m n)

private lemma row_bounds_of_tendsto {f : ℕ → ℕ → ℝ} {L : ℝ} {m : ℕ}
    (hf : Tendsto (fun n : ℕ ↦ (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) atTop (𝓝 L))
    (hge : ∀ n, 1 ≤ n → 1 ≤ f m n) (hle : ∀ n, 1 ≤ n → f m n ≤ (2 : ℝ) ^ (m * n)) :
    1 ≤ L ∧ L ≤ 2 := by
  have hlow : ∀ᶠ n in atTop, (1 : ℝ) ≤ (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹) :=
    (eventually_ge_atTop 1).mono fun n hn ↦ Real.one_le_rpow (hge n hn) (by positivity)
  have hup : ∀ᶠ n in atTop, (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹) ≤ 2 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact (eventually_ge_atTop 1).mono fun n _ ↦ by simp
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hmn : (0 : ℝ) < (m : ℝ) * (n : ℝ) := mul_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hn)
      calc (f m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)
          ≤ ((2 : ℝ) ^ (m * n)) ^ (((m : ℝ) * (n : ℝ))⁻¹) :=
            Real.rpow_le_rpow (by linarith [hge n hn]) (hle n hn) (by positivity)
        _ = 2 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Nat.cast_mul,
              mul_inv_cancel₀ hmn.ne', Real.rpow_one]
  exact ⟨ge_of_tendsto hf hlow, le_of_tendsto hf hup⟩

/-- Bounds $1 \le \mu_m \le 2$ for the fixed-width grid growth constant ($m \ge 1$). -/
theorem gridWidthGrowthConst_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ gridWidthGrowthConst m ∧ gridWidthGrowthConst m ≤ 2 :=
  row_bounds_of_tendsto (tendsto_gridTotalDom_fixed_width hm)
    (fun n _ ↦ one_le_gridTotalDom m n) (fun n _ ↦ gridTotalDom_le_two_pow m n)

/-- Strip-to-plane convergence for the grid: $\mu_m \to \mu$ as $m \to \infty$. -/
theorem tendsto_gridWidthGrowthConst :
    Tendsto gridWidthGrowthConst atTop (𝓝 gridGrowthConst) :=
  posRectSupermultiplicative_gridTotalDom.tendsto_rowGrowthConst_rectGrowthConst
    (fun m n _ _ ↦ one_le_gridTotalDom m n) (fun m n _ _ ↦ gridTotalDom_le_two_pow m n)

/-- Bounds $1 \le \eta \le 2$ for the king-graph growth constant. -/
theorem kingGrowthConst_bounds : 1 ≤ kingGrowthConst ∧ kingGrowthConst ≤ 2 :=
  Subadditive.PosRectSupermultiplicative.rectGrowthConst_bounds
    (fun m n _ _ ↦ one_le_kingTotalDom m n) (fun m n _ _ ↦ kingTotalDom_le_two_pow m n)
    (by norm_num)

/-- Two-dimensional Fekete limit for the king graph:
$K_{m \times n}(1)^{1 / (m n)} \to \eta$ as $m, n \to \infty$. -/
theorem tendsto_kingTotalDom_growth :
    Tendsto (fun p : ℕ × ℕ ↦ (kingTotalDom p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 kingGrowthConst) :=
  posRectSupermultiplicative_kingTotalDom.tendsto_rpow_rectGrowthConst
    (fun m n _ _ ↦ one_le_kingTotalDom m n) (fun m n _ _ ↦ kingTotalDom_le_two_pow m n)

/-- Fixed-width limit for the king graph: for $m \ge 1$,
$K_{m \times n}(1)^{1 / (m n)} \to \eta_m$ as $n \to \infty$. -/
theorem tendsto_kingTotalDom_fixed_width {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (kingTotalDom m n) ^ (((m : ℝ) * (n : ℝ))⁻¹))
      atTop (𝓝 (kingWidthGrowthConst m)) :=
  posRectSupermultiplicative_kingTotalDom.tendsto_rpow_rowGrowthConst hm
    (fun m n _ _ ↦ one_le_kingTotalDom m n) (fun m n _ _ ↦ kingTotalDom_le_two_pow m n)

/-- Bounds $1 \le \eta_m \le 2$ for the fixed-width king-graph growth constant ($m \ge 1$). -/
theorem kingWidthGrowthConst_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ kingWidthGrowthConst m ∧ kingWidthGrowthConst m ≤ 2 :=
  row_bounds_of_tendsto (tendsto_kingTotalDom_fixed_width hm)
    (fun n _ ↦ one_le_kingTotalDom m n) (fun n _ ↦ kingTotalDom_le_two_pow m n)

/-- Strip-to-plane convergence for the king graph: $\eta_m \to \eta$ as $m \to \infty$. -/
theorem tendsto_kingWidthGrowthConst :
    Tendsto kingWidthGrowthConst atTop (𝓝 kingGrowthConst) :=
  posRectSupermultiplicative_kingTotalDom.tendsto_rowGrowthConst_rectGrowthConst
    (fun m n _ _ ↦ one_le_kingTotalDom m n) (fun m n _ _ ↦ kingTotalDom_le_two_pow m n)

/-- Monotonicity of growth constants: $\mu \le \eta$. -/
theorem gridGrowthConst_le_kingGrowthConst : gridGrowthConst ≤ kingGrowthConst := by
  refine le_of_tendsto_of_tendsto tendsto_gridTotalDom_growth tendsto_kingTotalDom_growth ?_
  filter_upwards [(eventually_ge_atTop (1 : ℕ)).prod_mk (eventually_ge_atTop (1 : ℕ))] with p _
  exact Real.rpow_le_rpow (by linarith [one_le_gridTotalDom p.1 p.2])
    (gridTotalDom_le_kingTotalDom p.1 p.2) (by positivity)

/-- Fixed-width Fekete limit for the cylinder graph: for $m \ge 1$,
$G_{\overline{m} \times n}(1)^{1 / (m n)} \to \overline{\mu}_m$ as $n \to \infty$. -/
theorem tendsto_cylTotalDom_fixed_width {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (cylTotalDom m n) ^ (((m : ℝ) * (n : ℝ))⁻¹))
      atTop (𝓝 (cylWidthGrowthConst m)) := by
  have hlim := (posSupermultiplicative_cylTotalDom m).tendsto_rpow_mul_sSup hm
    (fun n _ ↦ one_le_cylTotalDom m n) (fun n _ ↦ cylTotalDom_le_two_pow m n)
  have hset :
      (fun n : ℕ ↦ (cylTotalDom m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)) '' Set.Ici 1 =
        {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = (cylTotalDom m n) ^ (((m : ℝ) * (n : ℝ))⁻¹)} := by
    ext x; simp only [mem_image, mem_Ici, Set.mem_ofPred_eq]
    exact ⟨fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx.symm⟩, fun ⟨n, hn, hx⟩ ↦ ⟨n, hn, hx.symm⟩⟩
  rw [hset, ← Subadditive.rowGrowthConst_def cylTotalDom m] at hlim
  exact hlim

/-- Bounds $1 \le \overline{\mu}_m \le 2$ for the fixed-width cylinder growth constant
($m \ge 1$). -/
theorem cylWidthGrowthConst_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 ≤ cylWidthGrowthConst m ∧ cylWidthGrowthConst m ≤ 2 :=
  row_bounds_of_tendsto (tendsto_cylTotalDom_fixed_width hm)
    (fun n _ ↦ one_le_cylTotalDom m n) (fun n _ ↦ cylTotalDom_le_two_pow m n)

/-- Fixed-width comparison $\mu_m \le \overline{\mu}_m$ for $m \ge 1$. -/
theorem gridWidthGrowthConst_le_cylWidthGrowthConst {m : ℕ} (hm : 1 ≤ m) :
    gridWidthGrowthConst m ≤ cylWidthGrowthConst m := by
  refine le_of_tendsto_of_tendsto (tendsto_gridTotalDom_fixed_width hm)
    (tendsto_cylTotalDom_fixed_width hm) ?_
  filter_upwards [eventually_ge_atTop 1] with n _
  exact Real.rpow_le_rpow (by linarith [one_le_gridTotalDom m n])
    (gridTotalDom_le_cylTotalDom m n) (by positivity)

/-- Joint 2D asymptotic growth rate of the cylinder graph equals the grid growth constant $\mu$:
$G_{\overline{m} \times n}(1)^{1 / (m n)} \to \mu$ as $m, n \to \infty$. -/
theorem tendsto_cylTotalDom_joint :
    Tendsto (fun p : ℕ × ℕ ↦ (cylTotalDom p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 gridGrowthConst) :=
  Subadditive.tendsto_rpow_of_sandwich_rect (k₁ := 2) (k₂ := 0)
    gridGrowthConst_bounds.1 tendsto_gridTotalDom_growth
    (fun m n _ _ ↦ one_le_gridTotalDom m n)
    (fun m n _ _ ↦ ⟨gridTotalDom_le_cylTotalDom m n, cylTotalDom_le_gridTotalDom_add_two m n⟩)

/-- Strip-to-plane proof of the cylinder–grid growth-rate conjecture:
$\overline{\mu}_m \to \mu$ as $m \to \infty$. -/
theorem tendsto_cylWidthGrowthConst_eq_gridGrowthConst :
    Tendsto cylWidthGrowthConst atTop (𝓝 gridGrowthConst) :=
  Subadditive.tendsto_rowLimit_of_sandwich (k := 2) posRectSupermultiplicative_gridTotalDom
    (fun m n _ _ ↦ one_le_gridTotalDom m n) (fun m n _ _ ↦ gridTotalDom_le_two_pow m n)
    (by norm_num)
    (fun m n _ _ ↦ ⟨gridTotalDom_le_cylTotalDom m n, cylTotalDom_le_gridTotalDom_add_two m n⟩)
    (fun _ hm ↦ tendsto_cylTotalDom_fixed_width hm)

/-- Fixed-width limit for the torus graph equals that of the cylinder graph: for $m \ge 1$,
$G_{\overline{m} \times \overline{n}}(1)^{1 / (m n)} \to \overline{\mu}_m$ as $n \to \infty$. -/
theorem tendsto_torusTotalDom_fixed_width {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ ↦ (torusTotalDom m n) ^ (((m : ℝ) * (n : ℝ))⁻¹))
      atTop (𝓝 (cylWidthGrowthConst m)) :=
  Subadditive.tendsto_rpow_of_sandwich_row (k := 2) hm (cylWidthGrowthConst_bounds hm).1
    (tendsto_cylTotalDom_fixed_width hm) (fun n _ ↦ one_le_cylTotalDom m n)
    (fun n _ ↦ ⟨cylTotalDom_le_torusTotalDom m n, torusTotalDom_le_cylTotalDom_add_two m n⟩)

/-- Joint 2D asymptotic growth rate of the torus graph equals the grid growth constant $\mu$:
$G_{\overline{m} \times \overline{n}}(1)^{1 / (m n)} \to \mu$ as $m, n \to \infty$. -/
theorem tendsto_torusTotalDom_joint :
    Tendsto (fun p : ℕ × ℕ ↦ (torusTotalDom p.1 p.2) ^ (((p.1 : ℝ) * (p.2 : ℝ))⁻¹))
      (atTop ×ˢ atTop) (𝓝 gridGrowthConst) :=
  Subadditive.tendsto_rpow_of_sandwich_rect (k₁ := 0) (k₂ := 2)
    gridGrowthConst_bounds.1 tendsto_cylTotalDom_joint
    (fun m n _ _ ↦ one_le_cylTotalDom m n)
    (fun m n _ _ ↦ ⟨cylTotalDom_le_torusTotalDom m n, torusTotalDom_le_cylTotalDom_add_two m n⟩)

end GrowthRates

end Papers.arxiv_2408_08053

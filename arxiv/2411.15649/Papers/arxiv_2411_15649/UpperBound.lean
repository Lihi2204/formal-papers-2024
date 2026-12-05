module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ji Zeng, "3-uniform monotone
   paths and multicolor Ramsey numbers", arXiv:2411.15649, https://arxiv.org/abs/2411.15649.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.DiagonalBounds
public import Papers.arxiv_2411_15649.OrderedHypergraph
public import Papers.arxiv_2411_15649.LowerSetCount

import Mathlib.Data.Finset.Sort

/-!
# Upper Bound for Monotone Paths with Jumps

This module formalizes the canonical `n`-jump monotone path `canonicalJumpPath n` (`I_n` on
`Fin (2 * n + 1)`) and proves the upper bound
`R(P_{n+2}, \mathcal{J}_n) ≤ 4^n · r(3; n)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2411_15649.canonicalJumpPath`: the canonical ordered `3`-uniform monotone path
  with `n` jumps on `Fin (2 * n + 1)`.
* `Papers.arxiv_2411_15649.canonicalJumpPath_def`,
  `Papers.arxiv_2411_15649.canonicalJumpPath_one`,
  `Papers.arxiv_2411_15649.mem_canonicalJumpPath_edges_iff`,
  `Papers.arxiv_2411_15649.canonicalJumpPath_mem_jumps`: definitional characterization, `n = 1`
  specialization to `monotonePath 3`, edge membership, and jump-family membership.
* `Papers.arxiv_2411_15649.orderedHypergraphRamsey_canonicalJumpPath_le`: upper bound
  `orderedHypergraphRamsey 3 (monotonePath (n + 2)) (canonicalJumpPath n) ≤ 4 ^ n * r(3; n)`
  for `1 ≤ n`.
* `Papers.arxiv_2411_15649.orderedRamseyFamily_le_four_pow_mul`: upper bound
  `orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) ≤ 4 ^ n * r(3; n)`
  for `1 ≤ n`.
-/

public section

namespace Papers.arxiv_2411_15649

/-! ### 1. Canonical Monotone Path with `n` Jumps -/

section CanonicalJumpPath

private lemma card_triple_of_lt {α : Type*} [LinearOrder α] {a b c : α}
    (hab : a < b) (hbc : b < c) : ({a, b, c} : Finset α).card = 3 := by
  rw [Finset.card_insert_of_notMem, Finset.card_pair hbc.ne]
  simp [hab.ne, (hab.trans hbc).ne]

private lemma tightPathEdge_three_eq_triple {m i : ℕ} (hi : i + 3 ≤ m) :
    TauCeti.UniformHypergraph.tightPathEdge 3 m i =
      ({⟨i, by omega⟩, ⟨i + 1, by omega⟩, ⟨i + 2, by omega⟩} : Finset (Fin m)) := by
  ext x
  simp only [TauCeti.UniformHypergraph.mem_tightPathEdge_iff, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]
  omega

/-- The canonical ordered `3`-uniform monotone path with `n` jumps (`I_n`) on `Fin (2 * n + 1)`:
all consecutive triples together with `{2j, 2j + 2, 2j + 3}`, `{2j + 1, 2j + 2, 2j + 4}`, and
`{2j, 2j + 2, 2j + 4}` for `j + 1 < n`. -/
def canonicalJumpPath (n : ℕ) : TauCeti.UniformHypergraph 3 (Fin (2 * n + 1)) where
  edges :=
    (TauCeti.UniformHypergraph.tightPath 3 (2 * n + 1)).edges ∪
      (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) ↦
        let h4 : 2 * j.1 + 4 < 2 * n + 1 :=
          Nat.lt_succ_of_le
            (Nat.mul_add 2 j.1 2 ▸ Nat.mul_le_mul_left 2 (Nat.add_lt_of_lt_sub j.isLt))
        ({⟨2 * j.1,
            Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)))⟩,
          ⟨2 * j.1 + 2, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)⟩,
          ⟨2 * j.1 + 3, Nat.lt_of_succ_lt h4⟩} : Finset (Fin (2 * n + 1)))) ∪
      (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) ↦
        let h4 : 2 * j.1 + 4 < 2 * n + 1 :=
          Nat.lt_succ_of_le
            (Nat.mul_add 2 j.1 2 ▸ Nat.mul_le_mul_left 2 (Nat.add_lt_of_lt_sub j.isLt))
        ({⟨2 * j.1 + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4))⟩,
          ⟨2 * j.1 + 2, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)⟩,
          ⟨2 * j.1 + 4, h4⟩} : Finset (Fin (2 * n + 1)))) ∪
      (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) ↦
        let h4 : 2 * j.1 + 4 < 2 * n + 1 :=
          Nat.lt_succ_of_le
            (Nat.mul_add 2 j.1 2 ▸ Nat.mul_le_mul_left 2 (Nat.add_lt_of_lt_sub j.isLt))
        ({⟨2 * j.1,
            Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)))⟩,
          ⟨2 * j.1 + 2, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)⟩,
          ⟨2 * j.1 + 4, h4⟩} : Finset (Fin (2 * n + 1))))
  edge_card e he := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
    rcases he with ((he | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
    · exact (TauCeti.UniformHypergraph.tightPath 3 (2 * n + 1)).edge_card e he
    · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
    · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
    · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]

/-- Definitional unfolding of `canonicalJumpPath`. -/
lemma canonicalJumpPath_def (n : ℕ) :
    canonicalJumpPath n =
      ⟨(TauCeti.UniformHypergraph.tightPath 3 (2 * n + 1)).edges ∪
        (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) ↦
          let h4 : 2 * j.1 + 4 < 2 * n + 1 :=
            Nat.lt_succ_of_le
              (Nat.mul_add 2 j.1 2 ▸ Nat.mul_le_mul_left 2 (Nat.add_lt_of_lt_sub j.isLt))
          ({⟨2 * j.1,
              Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)))⟩,
            ⟨2 * j.1 + 2, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)⟩,
            ⟨2 * j.1 + 3, Nat.lt_of_succ_lt h4⟩} : Finset (Fin (2 * n + 1)))) ∪
        (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) ↦
          let h4 : 2 * j.1 + 4 < 2 * n + 1 :=
            Nat.lt_succ_of_le
              (Nat.mul_add 2 j.1 2 ▸ Nat.mul_le_mul_left 2 (Nat.add_lt_of_lt_sub j.isLt))
          ({⟨2 * j.1 + 1, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4))⟩,
            ⟨2 * j.1 + 2, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)⟩,
            ⟨2 * j.1 + 4, h4⟩} : Finset (Fin (2 * n + 1)))) ∪
        (Finset.univ : Finset (Fin (n - 1))).image (fun j : Fin (n - 1) ↦
          let h4 : 2 * j.1 + 4 < 2 * n + 1 :=
            Nat.lt_succ_of_le
              (Nat.mul_add 2 j.1 2 ▸ Nat.mul_le_mul_left 2 (Nat.add_lt_of_lt_sub j.isLt))
          ({⟨2 * j.1,
              Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)))⟩,
            ⟨2 * j.1 + 2, Nat.lt_of_succ_lt (Nat.lt_of_succ_lt h4)⟩,
            ⟨2 * j.1 + 4, h4⟩} : Finset (Fin (2 * n + 1)))),
        fun e he ↦ by
          simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
          rcases he with ((he | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩
          · exact (TauCeti.UniformHypergraph.tightPath 3 (2 * n + 1)).edge_card e he
          · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
          · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]
          · rw [Finset.card_insert_of_notMem, Finset.card_pair] <;> simp [Fin.ext_iff]⟩ := by
  rfl

/-- Edge membership characterization for `canonicalJumpPath n`. -/
@[simp, grind =]
lemma mem_canonicalJumpPath_edges_iff {n : ℕ} {e : Finset (Fin (2 * n + 1))} :
    e ∈ (canonicalJumpPath n).edges ↔
      (∃ i : ℕ, i + 3 ≤ 2 * n + 1 ∧
        e = TauCeti.UniformHypergraph.tightPathEdge 3 (2 * n + 1) i) ∨
      (∃ j : ℕ, ∃ hj : j + 1 < n,
        e = ({⟨2 * j, by omega⟩, ⟨2 * j + 2, by omega⟩, ⟨2 * j + 3, by omega⟩} :
            Finset (Fin (2 * n + 1))) ∨
        e = ({⟨2 * j + 1, by omega⟩, ⟨2 * j + 2, by omega⟩, ⟨2 * j + 4, by omega⟩} :
            Finset (Fin (2 * n + 1))) ∨
        e = ({⟨2 * j, by omega⟩, ⟨2 * j + 2, by omega⟩, ⟨2 * j + 4, by omega⟩} :
            Finset (Fin (2 * n + 1)))) := by
  rw [canonicalJumpPath_def]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
    TauCeti.UniformHypergraph.mem_tightPath_edges_iff]
  constructor
  · rintro (((h | ⟨j, rfl⟩) | ⟨j, rfl⟩) | ⟨j, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨j.1, by have := j.isLt; omega, Or.inl rfl⟩
    · exact Or.inr ⟨j.1, by have := j.isLt; omega, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨j.1, by have := j.isLt; omega, Or.inr (Or.inr rfl)⟩
  · rintro (h | ⟨j, hj, h1 | h2 | h3⟩)
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr ⟨⟨j, by omega⟩, h1.symm⟩))
    · exact Or.inl (Or.inr ⟨⟨j, by omega⟩, h2.symm⟩)
    · exact Or.inr ⟨⟨j, by omega⟩, h3.symm⟩

/-- At `n = 1`, `canonicalJumpPath 1` has no non-consecutive triples and equals `monotonePath 3`. -/
theorem canonicalJumpPath_one : canonicalJumpPath 1 = monotonePath 3 := by
  ext e
  rw [mem_canonicalJumpPath_edges_iff, mem_monotonePath_edges_iff]
  constructor
  · rintro (h | ⟨_, hj, _⟩)
    · exact h
    · omega
  · exact Or.inl

/-- For every `n : ℕ`, `canonicalJumpPath n` is a monotone path with `n` jumps, witnessed by
`J = {2i + 1 | i < n}`. -/
theorem canonicalJumpPath_mem_jumps (n : ℕ) :
    IsMonotonePathWithJumps n (canonicalJumpPath n) := by
  rw [isMonotonePathWithJumps_iff]
  let f : Fin n → Fin (2 * n + 1) := fun i ↦ ⟨2 * i.1 + 1, by omega⟩
  have hf : Function.Injective f := by
    intro i j hij
    exact Fin.ext (by have := congrArg Fin.val hij; dsimp [f] at this; omega)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Fintype.card_fin]
  · intro e he
    rw [mem_canonicalJumpPath_edges_iff]
    exact Or.inl (TauCeti.UniformHypergraph.mem_tightPath_edges_iff.mp he)
  · intro v hv
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    dsimp [f]
    omega
  · intro u hu v hv
    rcases Finset.mem_image.mp hu with ⟨i, -, rfl⟩
    rcases Finset.mem_image.mp hv with ⟨j, -, rfl⟩
    dsimp [f]
    omega
  · intro v hv h2 hv1
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    dsimp [f] at h2 hv1 ⊢
    rw [mem_canonicalJumpPath_edges_iff]
    refine Or.inr ⟨i.1 - 1, by omega, Or.inr (Or.inl ?_)⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  · intro v hv hv1 h2
    rcases Finset.mem_image.mp hv with ⟨i, -, rfl⟩
    dsimp [f] at hv1 h2 ⊢
    rw [mem_canonicalJumpPath_edges_iff]
    refine Or.inr ⟨i.1, by omega, Or.inl ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  · intro v h1 h2 hm hp
    rcases Finset.mem_image.mp hm with ⟨i, -, him⟩
    rcases Finset.mem_image.mp hp with ⟨j, -, hjp⟩
    have him' := congrArg Fin.val him
    have hjp' := congrArg Fin.val hjp
    dsimp [f] at him' hjp'
    rw [mem_canonicalJumpPath_edges_iff]
    refine Or.inr ⟨i.1, by omega, Or.inr (Or.inr ?_)⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega

end CanonicalJumpPath

/-! ### 2. Monotone Red Paths (`α`) and Alpha-Monochromatic Chains (`β`) -/

section UpperBoundProof

private lemma map_triple {W V : Type*} [DecidableEq W] [DecidableEq V]
    (f : W → V) (hf : Function.Injective f) (a b c : W) :
    ({a, b, c} : Finset W).map ⟨f, hf⟩ = {f a, f b, f c} := by
  ext x
  simp

private lemma mem_color_one_of_not_zero {N : ℕ}
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    {u v w : Fin N} (huv : u < v) (hvw : v < w)
    (hnot : ({u, v, w} : Finset (Fin N)) ∉ (colorHypergraph c 0).edges) :
    ({u, v, w} : Finset (Fin N)) ∈ (colorHypergraph c 1).edges := by
  have hcard := card_triple_of_lt huv hvw
  rw [mem_colorHypergraph_edges_iff_of_card hcard] at hnot ⊢
  omega

private def IsRedPath {N : ℕ} (c : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    (m : ℕ) (u v : Fin N) : Prop :=
  ∃ g : OrderedHypergraphCopy (monotonePath (m + 2)) (colorHypergraph c 0),
    g ⟨m, by omega⟩ = u ∧ g ⟨m + 1, by omega⟩ = v

private lemma isRedPath_zero {N : ℕ} (c : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    {u v : Fin N} (huv : u < v) : IsRedPath c 0 u v := by
  let f : Fin 2 → Fin N := fun k ↦ if k.1 = 0 then u else v
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact huv | exact absurd hab (by decide)
  refine ⟨OrderedHypergraphCopy.ofStrictMono f hf (fun e he ↦ ?_), rfl, rfl⟩
  rcases mem_monotonePath_edges_iff.mp he with ⟨i, hi, _⟩
  omega

private lemma isRedPath_succ {N : ℕ} {c : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    {m : ℕ} {u v w : Fin N} (hvw : v < w) (hpath : IsRedPath c m u v)
    (hedge : ({u, v, w} : Finset (Fin N)) ∈ (colorHypergraph c 0).edges) :
    IsRedPath c (m + 1) v w := by
  rcases hpath with ⟨g, hgu, hgv⟩
  let f : Fin (m + 3) → Fin N :=
    fun k ↦ if hk : k.1 < m + 2 then g ⟨k.1, hk⟩ else w
  have hf_lt : ∀ (k : Fin (m + 3)) (hk : k.1 < m + 2), f k = g ⟨k.1, hk⟩ := by
    intro k hk
    dsimp [f]
    split_ifs
    rfl
  have hf_lt_nat : ∀ (k : ℕ) (hk : k < m + 2), f ⟨k, by omega⟩ = g ⟨k, hk⟩ :=
    fun k hk ↦ hf_lt ⟨k, by omega⟩ hk
  have hf_ge : ∀ (k : Fin (m + 3)), ¬ k.1 < m + 2 → f k = w := by
    intro k hk
    dsimp [f]
    split_ifs
    rfl
  have hf : StrictMono f := by
    intro a b hab
    by_cases hb : b.1 < m + 2
    · have ha : a.1 < m + 2 := Nat.lt_trans hab hb
      rw [hf_lt a ha, hf_lt b hb]
      exact g.strictMono (Fin.mk_lt_mk.mpr hab)
    · have ha : a.1 < m + 2 := by omega
      have hle : g ⟨a.1, ha⟩ ≤ g ⟨m + 1, by omega⟩ :=
        g.strictMono.monotone (Fin.mk_le_mk.mpr (by omega))
      rw [hf_lt a ha, hf_ge b hb]
      exact lt_of_le_of_lt (hle.trans_eq hgv) hvw
  refine ⟨OrderedHypergraphCopy.ofStrictMono f hf (fun e he ↦ ?_), ?_, ?_⟩
  · rcases mem_monotonePath_edges_iff.mp he with ⟨i, hi, rfl⟩
    rw [tightPathEdge_three_eq_triple hi, map_triple]
    by_cases him : i + 3 ≤ m + 2
    · have he' : TauCeti.UniformHypergraph.tightPathEdge 3 (m + 2) i ∈
          (monotonePath (m + 2)).edges :=
        mem_monotonePath_edges_iff.mpr ⟨i, him, rfl⟩
      have hmem := g.map_mem he'
      rw [tightPathEdge_three_eq_triple him, map_triple] at hmem
      rw [hf_lt_nat i (by omega), hf_lt_nat (i + 1) (by omega), hf_lt_nat (i + 2) (by omega)]
      exact hmem
    · have him_eq : i = m := by omega
      have h0 : f ⟨i, by omega⟩ = u := by
        rw [hf_lt_nat i (by omega)]
        have hk : (⟨i, by omega⟩ : Fin (m + 2)) = ⟨m, by omega⟩ := Fin.ext him_eq
        rw [hk, hgu]
      have h1 : f ⟨i + 1, by omega⟩ = v := by
        rw [hf_lt_nat (i + 1) (by omega)]
        have hk : (⟨i + 1, by omega⟩ : Fin (m + 2)) = ⟨m + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hk, hgv]
      have h2 : f ⟨i + 2, by omega⟩ = w := hf_ge ⟨i + 2, by omega⟩ (by dsimp; omega)
      rw [h0, h1, h2]
      exact hedge
  · rw [OrderedHypergraphCopy.ofStrictMono_apply, hf_lt_nat (m + 1) (by omega), hgv]
  · rw [OrderedHypergraphCopy.ofStrictMono_apply]
    exact hf_ge ⟨m + 2, by omega⟩ (by dsimp; omega)

private lemma not_isRedPath_of_not_contained {n N : ℕ}
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    (hnoRed : ¬ IsOrderedContained (monotonePath (n + 2)) (colorHypergraph c 0))
    (u v : Fin N) : ¬ IsRedPath c n u v :=
  fun ⟨g, _⟩ ↦ hnoRed ⟨g⟩

private noncomputable def alphaNat (n : ℕ) {N : ℕ}
    (c : {e : Finset (Fin N) // e.card = 3} → Fin 2) (u v : Fin N) : ℕ := by
  classical
  exact if h : ((Finset.range n).filter (fun m ↦ IsRedPath c m u v)).Nonempty then
    ((Finset.range n).filter (fun m ↦ IsRedPath c m u v)).max' h else 0

private lemma alphaNat_lt {n N : ℕ} (hn : 1 ≤ n)
    (c : {e : Finset (Fin N) // e.card = 3} → Fin 2) (u v : Fin N) :
    alphaNat n c u v < n := by
  classical
  dsimp [alphaNat]
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · omega

private noncomputable def alpha {n N : ℕ} (hn : 1 ≤ n)
    (c : {e : Finset (Fin N) // e.card = 3} → Fin 2) (u v : Fin N) : Fin n :=
  ⟨alphaNat n c u v, alphaNat_lt hn c u v⟩

private lemma isRedPath_alphaNat {n N : ℕ} (hn : 1 ≤ n)
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2} {u v : Fin N} (huv : u < v) :
    IsRedPath c (alphaNat n c u v) u v := by
  classical
  let S := (Finset.range n).filter (fun m ↦ IsRedPath c m u v)
  have h0 : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), isRedPath_zero c huv⟩
  have hS : S.Nonempty := ⟨0, h0⟩
  have hmax : S.max' hS ∈ S := Finset.max'_mem S hS
  have heq : alphaNat n c u v = S.max' hS := by simp [alphaNat, S, hS]
  rw [heq]
  exact (Finset.mem_filter.mp hmax).2

private lemma mem_color_one_of_alpha_le {n N : ℕ} (hn : 1 ≤ n)
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    (hnoRed : ¬ IsOrderedContained (monotonePath (n + 2)) (colorHypergraph c 0))
    {u v w : Fin N} (huv : u < v) (hvw : v < w) (hle : alpha hn c v w ≤ alpha hn c u v) :
    ({u, v, w} : Finset (Fin N)) ∈ (colorHypergraph c 1).edges := by
  classical
  refine mem_color_one_of_not_zero huv hvw fun hedge ↦ ?_
  have hpath : IsRedPath c (alphaNat n c u v + 1) v w :=
    isRedPath_succ hvw (isRedPath_alphaNat hn huv) hedge
  have hne : alphaNat n c u v + 1 ≠ n :=
    fun heq ↦ not_isRedPath_of_not_contained hnoRed v w (heq ▸ hpath)
  have hlt : alphaNat n c u v + 1 < n := by
    have := alphaNat_lt hn c u v
    omega
  let S := (Finset.range n).filter (fun m ↦ IsRedPath c m v w)
  have hmem : alphaNat n c u v + 1 ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hpath⟩
  have hS : S.Nonempty := ⟨_, hmem⟩
  have hmax_le : alphaNat n c u v + 1 ≤ S.max' hS := Finset.le_max' S _ hmem
  have heq : alphaNat n c v w = S.max' hS := by simp [alphaNat, S, hS]
  have hle' : alphaNat n c v w ≤ alphaNat n c u v := hle
  omega

private def IsAlphaChain {n N : ℕ} (alpha : Fin N → Fin N → Fin n)
    (m : ℕ) (u v : Fin N) : Prop :=
  1 ≤ m ∧
  ∃ vseq : Fin (2 * m + 1) → Fin N,
    StrictMono vseq ∧
    vseq ⟨2 * m - 1, by omega⟩ = u ∧
    vseq ⟨2 * m, by omega⟩ = v ∧
    (∀ j : ℕ, ∀ hj : j < m,
      alpha (vseq ⟨2 * j, by omega⟩) (vseq ⟨2 * j + 1, by omega⟩) =
        alpha (vseq ⟨2 * j + 1, by omega⟩) (vseq ⟨2 * j + 2, by omega⟩) ∧
      alpha (vseq ⟨2 * j + 1, by omega⟩) (vseq ⟨2 * j + 2, by omega⟩) =
        alpha (vseq ⟨2 * j, by omega⟩) (vseq ⟨2 * j + 2, by omega⟩)) ∧
    (∀ j : ℕ, ∀ hj : j + 1 < m,
      alpha (vseq ⟨2 * j + 2, by omega⟩) (vseq ⟨2 * j + 4, by omega⟩) ≤
        alpha (vseq ⟨2 * j, by omega⟩) (vseq ⟨2 * j + 2, by omega⟩))

private lemma not_isAlphaChain_n {n N : ℕ} (hn : 1 ≤ n)
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    (hnoRed : ¬ IsOrderedContained (monotonePath (n + 2)) (colorHypergraph c 0))
    (hnoBlue : ¬ IsOrderedContained (canonicalJumpPath n) (colorHypergraph c 1))
    (u v : Fin N) : ¬ IsAlphaChain (alpha hn c) n u v := by
  rintro ⟨-, vseq, hvmono, -, -, htri, hdec⟩
  refine hnoBlue ⟨OrderedHypergraphCopy.ofStrictMono vseq hvmono (fun e he ↦ ?_)⟩
  have hblue : ∀ a b d : Fin (2 * n + 1), a < b → b < d →
      alpha hn c (vseq b) (vseq d) ≤ alpha hn c (vseq a) (vseq b) →
      ({a, b, d} : Finset (Fin (2 * n + 1))).map ⟨vseq, hvmono.injective⟩ ∈
        (colorHypergraph c 1).edges := by
    intro a b d hab hbd hle
    rw [map_triple]
    exact mem_color_one_of_alpha_le hn hnoRed (hvmono hab) (hvmono hbd) hle
  rw [mem_canonicalJumpPath_edges_iff] at he
  rcases he with ⟨i, hi, rfl⟩ | ⟨j, hj, h1 | h2 | h3⟩
  · rw [tightPathEdge_three_eq_triple hi]
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · have hjlt : j < n := by omega
      have htri_j := htri j hjlt
      refine hblue ⟨2 * j, by omega⟩ ⟨2 * j + 1, by omega⟩ ⟨2 * j + 2, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) ?_
      exact htri_j.1.symm.le
    · have hjlt : j + 1 < n := by omega
      have htri_j := htri j (by omega)
      have htri_j1 := htri (j + 1) hjlt
      have hdec_j := hdec j hjlt
      refine hblue ⟨2 * j + 1, by omega⟩ ⟨2 * j + 2, by omega⟩ ⟨2 * j + 3, by omega⟩
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) ?_
      have heqL :
          alpha hn c (vseq ⟨2 * j + 2, by omega⟩) (vseq ⟨2 * j + 3, by omega⟩) =
            alpha hn c (vseq ⟨2 * (j + 1), by omega⟩) (vseq ⟨2 * (j + 1) + 2, by omega⟩) := by
        have h1' : (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (j + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2' : (⟨2 * j + 3, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (j + 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [h1', h2']
        exact htri_j1.1.trans htri_j1.2
      have heqR :
          alpha hn c (vseq ⟨2 * j, by omega⟩) (vseq ⟨2 * j + 2, by omega⟩) =
            alpha hn c (vseq ⟨2 * j + 1, by omega⟩) (vseq ⟨2 * j + 2, by omega⟩) :=
        htri_j.2.symm
      rw [heqL, ← heqR]
      exact hdec_j
  · subst h1
    have htri_j1 := htri (j + 1) hj
    have hdec_j := hdec j hj
    refine hblue ⟨2 * j, by omega⟩ ⟨2 * j + 2, by omega⟩ ⟨2 * j + 3, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) ?_
    have heqL :
        alpha hn c (vseq ⟨2 * j + 2, by omega⟩) (vseq ⟨2 * j + 3, by omega⟩) =
          alpha hn c (vseq ⟨2 * j + 2, by omega⟩) (vseq ⟨2 * j + 4, by omega⟩) := by
      have h1' : (⟨2 * j + 2, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (j + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2' : (⟨2 * j + 3, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (j + 1) + 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h3' : (⟨2 * j + 4, by omega⟩ : Fin (2 * n + 1)) = ⟨2 * (j + 1) + 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [h1', h2', h3']
      exact htri_j1.1.trans htri_j1.2
    rw [heqL]
    exact hdec_j
  · subst h2
    have htri_j := htri j (by omega)
    have hdec_j := hdec j hj
    refine hblue ⟨2 * j + 1, by omega⟩ ⟨2 * j + 2, by omega⟩ ⟨2 * j + 4, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) ?_
    rw [htri_j.2]
    exact hdec_j
  · subst h3
    refine hblue ⟨2 * j, by omega⟩ ⟨2 * j + 2, by omega⟩ ⟨2 * j + 4, by omega⟩
      (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega)) (hdec j hj)

private lemma isAlphaChain_one_of_mono {n N : ℕ} {alpha : Fin N → Fin N → Fin n}
    {u v w : Fin N} (huv : u < v) (hvw : v < w)
    (heq1 : alpha u v = alpha v w) (heq2 : alpha v w = alpha u w) :
    IsAlphaChain alpha 1 v w := by
  let vseq : Fin 3 → Fin N := fun k ↦ if k.1 = 0 then u else if k.1 = 1 then v else w
  have hvmono : StrictMono vseq := by
    intro a b hab
    fin_cases a <;> fin_cases b <;>
      first | exact huv | exact huv.trans hvw | exact hvw | exact absurd hab (by decide)
  refine ⟨le_rfl, vseq, hvmono, rfl, rfl, fun j hj ↦ ?_, fun j hj ↦ by omega⟩
  have hj0 : j = 0 := by omega
  subst hj0
  exact ⟨heq1, heq2⟩

private lemma isAlphaChain_succ {n N : ℕ} {alpha : Fin N → Fin N → Fin n}
    {m : ℕ} {t u v w : Fin N} (huv : u < v) (hvw : v < w)
    (hchain : IsAlphaChain alpha m t u)
    (heq1 : alpha u v = alpha v w) (heq2 : alpha v w = alpha u w)
    (hle : alpha v w ≤ alpha t u) :
    IsAlphaChain alpha (m + 1) v w := by
  rcases hchain with ⟨hm1, vseq, hvmono, hvt, hvu, htri, hdec⟩
  let vseq' : Fin (2 * (m + 1) + 1) → Fin N :=
    fun k ↦ if hk : k.1 < 2 * m + 1 then vseq ⟨k.1, hk⟩ else if k.1 = 2 * m + 1 then v else w
  have hv_lt : ∀ (k : Fin (2 * (m + 1) + 1)) (hk : k.1 < 2 * m + 1),
      vseq' k = vseq ⟨k.1, hk⟩ := by
    intro k hk
    dsimp [vseq']
    split_ifs
    rfl
  have hv_lt_nat : ∀ (k : ℕ) (hk : k < 2 * m + 1), vseq' ⟨k, by omega⟩ = vseq ⟨k, hk⟩ :=
    fun k hk ↦ hv_lt ⟨k, by omega⟩ hk
  have hv_v : ∀ (k : Fin (2 * (m + 1) + 1)), k.1 = 2 * m + 1 → vseq' k = v := by
    intro k hk
    dsimp [vseq']
    split_ifs <;> omega
  have hv_w : ∀ (k : Fin (2 * (m + 1) + 1)), k.1 = 2 * m + 2 → vseq' k = w := by
    intro k hk
    dsimp [vseq']
    split_ifs <;> omega
  have hvmono' : StrictMono vseq' := by
    intro a b hab
    by_cases hb : b.1 < 2 * m + 1
    · have ha : a.1 < 2 * m + 1 := Nat.lt_trans hab hb
      rw [hv_lt a ha, hv_lt b hb]
      exact hvmono (Fin.mk_lt_mk.mpr hab)
    · have hb1 : b.1 = 2 * m + 1 ∨ b.1 = 2 * m + 2 := by omega
      rcases hb1 with hb1 | hb2
      · have ha : a.1 < 2 * m + 1 := by omega
        have hle_u : vseq ⟨a.1, ha⟩ ≤ vseq ⟨2 * m, by omega⟩ :=
          hvmono.monotone (Fin.mk_le_mk.mpr (by omega))
        rw [hv_lt a ha, hv_v b hb1]
        exact lt_of_le_of_lt (hle_u.trans_eq hvu) huv
      · rw [hv_w b hb2]
        by_cases ha : a.1 < 2 * m + 1
        · have hle_u : vseq ⟨a.1, ha⟩ ≤ vseq ⟨2 * m, by omega⟩ :=
            hvmono.monotone (Fin.mk_le_mk.mpr (by omega))
          rw [hv_lt a ha]
          exact lt_of_le_of_lt (hle_u.trans_eq hvu) (huv.trans hvw)
        · have ha1 : a.1 = 2 * m + 1 := by omega
          rw [hv_v a ha1]
          exact hvw
  have hv1 : vseq' ⟨2 * (m + 1) - 1, by omega⟩ = v := hv_v _ (by dsimp; omega)
  have hv2 : vseq' ⟨2 * (m + 1), by omega⟩ = w := hv_w _ (by dsimp; omega)
  refine ⟨by omega, vseq', hvmono', hv1, hv2, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · by_cases hjm : j < m
    · rw [hv_lt_nat (2 * j) (by omega), hv_lt_nat (2 * j + 1) (by omega),
        hv_lt_nat (2 * j + 2) (by omega)]
      exact htri j hjm
    · have ha0 : vseq' ⟨2 * j, by omega⟩ = u := by
        rw [hv_lt_nat (2 * j) (by omega)]
        have hk : (⟨2 * j, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hk, hvu]
      have ha1 : vseq' ⟨2 * j + 1, by omega⟩ = v := hv_v _ (by dsimp; omega)
      have ha2 : vseq' ⟨2 * j + 2, by omega⟩ = w := hv_w _ (by dsimp; omega)
      rw [ha0, ha1, ha2]
      exact ⟨heq1, heq2⟩
  · by_cases hj1 : j + 1 < m
    · rw [hv_lt_nat (2 * j + 2) (by omega), hv_lt_nat (2 * j + 4) (by omega),
        hv_lt_nat (2 * j) (by omega)]
      exact hdec j hj1
    · have hj_eq : j = m - 1 := by omega
      have ha0 : vseq' ⟨2 * j + 2, by omega⟩ = u := by
        rw [hv_lt_nat (2 * j + 2) (by omega)]
        have hk : (⟨2 * j + 2, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hk, hvu]
      have ha1 : vseq' ⟨2 * j + 4, by omega⟩ = w := hv_w _ (by dsimp; omega)
      have ha2 : vseq' ⟨2 * j, by omega⟩ = vseq ⟨2 * (m - 1), by omega⟩ := by
        rw [hv_lt_nat (2 * j) (by omega)]
        congr 1
        exact Fin.ext (by dsimp; omega)
      have htri_last := htri (m - 1) (by omega)
      have hk1 : (⟨2 * (m - 1) + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hk2 : (⟨2 * (m - 1) + 2, by omega⟩ : Fin (2 * m + 1)) = ⟨2 * m, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have htu_eq : alpha (vseq ⟨2 * (m - 1), by omega⟩) u = alpha t u := by
        rw [← hvu, ← hk2, ← htri_last.2, hk1, hk2, hvt, hvu]
      rw [ha0, ha1, ha2, htu_eq, ← heq2]
      exact hle

private noncomputable def betaNat {n N : ℕ} (alpha : Fin N → Fin N → Fin n) (u v : Fin N) : ℕ := by
  classical
  exact if h : ((Finset.range n).filter (fun m ↦ IsAlphaChain alpha m u v)).Nonempty then
    ((Finset.range n).filter (fun m ↦ IsAlphaChain alpha m u v)).max' h else 0

private lemma betaNat_lt {n N : ℕ} (hn : 1 ≤ n) (alpha : Fin N → Fin N → Fin n) (u v : Fin N) :
    betaNat alpha u v < n := by
  classical
  dsimp [betaNat]
  split_ifs with h
  · exact Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ h)).1
  · omega

private noncomputable def beta {n N : ℕ} (hn : 1 ≤ n)
    (alpha : Fin N → Fin N → Fin n) (u v : Fin N) : Fin n :=
  ⟨betaNat alpha u v, betaNat_lt hn alpha u v⟩

private lemma beta_contradiction {n N : ℕ} (hn : 1 ≤ n)
    {c : {e : Finset (Fin N) // e.card = 3} → Fin 2}
    (hnoRed : ¬ IsOrderedContained (monotonePath (n + 2)) (colorHypergraph c 0))
    (hnoBlue : ¬ IsOrderedContained (canonicalJumpPath n) (colorHypergraph c 1))
    {t u v w : Fin N} (huv : u < v) (hvw : v < w)
    (heq1 : alpha hn c u v = alpha hn c v w) (heq2 : alpha hn c v w = alpha hn c u w)
    (hleAlpha : alpha hn c v w ≤ alpha hn c t u)
    (hleBeta : beta hn (alpha hn c) v w ≤ beta hn (alpha hn c) t u) : False := by
  classical
  have hnoN := not_isAlphaChain_n hn hnoRed hnoBlue
  have hchain1 : IsAlphaChain (alpha hn c) 1 v w := isAlphaChain_one_of_mono huv hvw heq1 heq2
  have hne1 : (1 : ℕ) ≠ n :=
    fun h ↦ hnoN v w (cast (congrArg (fun k ↦ IsAlphaChain _ k v w) h) hchain1)
  have h1lt : 1 < n := lt_of_le_of_ne hn hne1
  let Svw := (Finset.range n).filter (fun m ↦ IsAlphaChain (alpha hn c) m v w)
  have hmem1 : 1 ∈ Svw := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h1lt, hchain1⟩
  have hSvw : Svw.Nonempty := ⟨1, hmem1⟩
  have h1_le_vw : 1 ≤ betaNat (alpha hn c) v w := by
    have heq : betaNat (alpha hn c) v w = Svw.max' hSvw := by simp [betaNat, Svw, hSvw]
    rw [heq]
    exact Finset.le_max' Svw 1 hmem1
  have hleBeta' : betaNat (alpha hn c) v w ≤ betaNat (alpha hn c) t u := hleBeta
  have h1_le_tu : 1 ≤ betaNat (alpha hn c) t u := h1_le_vw.trans hleBeta'
  let Stu := (Finset.range n).filter (fun m ↦ IsAlphaChain (alpha hn c) m t u)
  have hStu : Stu.Nonempty := by
    by_contra hne
    have h0 : betaNat (alpha hn c) t u = 0 := by simp [betaNat, Stu, hne]
    omega
  have hm_mem : betaNat (alpha hn c) t u ∈ Stu := by
    have heq : betaNat (alpha hn c) t u = Stu.max' hStu := by simp [betaNat, Stu, hStu]
    rw [heq]
    exact Finset.max'_mem Stu hStu
  rcases Finset.mem_filter.mp hm_mem with ⟨hm_range, hchain_tu⟩
  have hm_lt : betaNat (alpha hn c) t u < n := Finset.mem_range.mp hm_range
  have hchain_vw : IsAlphaChain (alpha hn c) (betaNat (alpha hn c) t u + 1) v w :=
    isAlphaChain_succ huv hvw hchain_tu heq1 heq2 hleAlpha
  by_cases heqn : betaNat (alpha hn c) t u + 1 = n
  · exact hnoN v w (cast (congrArg (fun k ↦ IsAlphaChain _ k v w) heqn) hchain_vw)
  · have hsucc_lt : betaNat (alpha hn c) t u + 1 < n := by omega
    have hmem_succ : betaNat (alpha hn c) t u + 1 ∈ Svw :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hsucc_lt, hchain_vw⟩
    have hle_max : betaNat (alpha hn c) t u + 1 ≤ Svw.max' hSvw :=
      Finset.le_max' Svw _ hmem_succ
    have heq : betaNat (alpha hn c) v w = Svw.max' hSvw := by simp [betaNat, Svw, hSvw]
    omega

private noncomputable def vertexLowerSet {n N : ℕ}
    (alpha beta : Fin N → Fin N → Fin n) (v : Fin N) : LowerSet (Fin n × Fin n) where
  carrier := {p : Fin n × Fin n | ∃ u : Fin N, u < v ∧ p.1 ≤ alpha u v ∧ p.2 ≤ beta u v}
  lower' := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨ha, hb⟩ ⟨u, huv, hua, hub⟩
    exact ⟨u, huv, ha.trans hua, hb.trans hub⟩

private lemma three_le_multicolorCliqueRamsey_three {n : ℕ} (hn : 1 ≤ n) :
    3 ≤ SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) := by
  let k : Fin n → ℕ := fun _ ↦ 3
  let C : (⊤ : SimpleGraph (Fin (SimpleGraph.multicolorCliqueRamsey k))).EdgeLabeling (Fin n) :=
    fun _ ↦ ⟨0, hn⟩
  obtain ⟨_, ⟨f⟩⟩ :=
    SimpleGraph.isEdgeRamsey_iff.mp (SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey k) C
  simpa using Fintype.card_le_of_injective f f.injective

private lemma not_avoiding_at_four_pow_mul {n M N : ℕ} (hn : 1 ≤ n)
    (hM : M = SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3))
    (hN : N = 4 ^ n * M)
    (c : {e : Finset (Fin N) // e.card = 3} → Fin 2)
    (hnoRed : ¬ IsOrderedContained (monotonePath (n + 2)) (colorHypergraph c 0))
    (hnoBlue : ¬ IsOrderedContained (canonicalJumpPath n) (colorHypergraph c 1)) : False := by
  classical
  have hM3 : 3 ≤ M := hM ▸ three_le_multicolorCliqueRamsey_three hn
  have hlt : 4 ^ n * (M - 1) < N := by
    rw [hN]
    exact Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
  let α : Fin N → Fin N → Fin n := alpha hn c
  let β : Fin N → Fin N → Fin n := beta hn α
  obtain ⟨Δ, hcard⟩ :=
    exists_card_fiber_ge_of_four_pow_mul_lt hlt (vertexLowerSet α β)
  let S : Finset (Fin N) := Finset.univ.filter (fun v ↦ vertexLowerSet α β v = Δ)
  have hMS : M ≤ S.card := by
    change M - 1 < S.card at hcard
    omega
  let sEmb := S.orderEmbOfFin rfl
  let φ : Fin M → Fin N := fun i ↦ sEmb ⟨i.1, lt_of_lt_of_le i.isLt hMS⟩
  have hφ_mono : StrictMono φ := fun i j hij ↦ sEmb.strictMono (Fin.mk_lt_mk.mpr hij)
  have hφ_mem : ∀ i : Fin M, vertexLowerSet α β (φ i) = Δ := fun i ↦
    (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl ⟨i.1, lt_of_lt_of_le i.isLt hMS⟩)).2
  let C : SimpleGraph.TopEdgeLabeling (Fin M) (Fin n) :=
    SimpleGraph.EdgeLabeling.mk
      (fun x y _ ↦ if x < y then α (φ x) (φ y) else α (φ y) (φ x))
      (fun x y hxy ↦ by
        by_cases hlt' : x < y
        · have hnot : ¬ y < x := by omega
          simp [hlt', hnot]
        · have hyx : y < x := lt_of_le_of_ne (not_lt.mp hlt') hxy.symm
          simp [hlt', hyx])
  have hRamsey : (⊤ : SimpleGraph (Fin M)).IsEdgeRamsey
      (fun _ : Fin n ↦ (⊤ : SimpleGraph (Fin 3))) := by
    rw [hM]
    exact SimpleGraph.isEdgeRamsey_top_multicolorCliqueRamsey _
  obtain ⟨col, ⟨f⟩⟩ := SimpleGraph.isEdgeRamsey_iff.mp hRamsey C
  let T : Finset (Fin M) := {f 0, f 1, f 2}
  have h01 : f 0 ≠ f 1 := f.injective.ne (by decide)
  have h02 : f 0 ≠ f 2 := f.injective.ne (by decide)
  have h12 : f 1 ≠ f 2 := f.injective.ne (by decide)
  have hTcard : T.card = 3 := by
    dsimp [T]
    rw [Finset.card_insert_of_notMem, Finset.card_pair h12]
    simp [h01, h02]
  let g := T.orderEmbOfFin hTcard
  let i₀ := g 0
  let i₁ := g 1
  let i₂ := g 2
  have hi01 : i₀ < i₁ := g.strictMono (by decide)
  have hi12 : i₁ < i₂ := g.strictMono (by decide)
  have hi02 : i₀ < i₂ := hi01.trans hi12
  have hcolor_pair : ∀ x y : Fin M, x ∈ T → y ∈ T → x < y → α (φ x) (φ y) = col := by
    intro x y hx hy hxy
    have hmem_ex : ∀ z ∈ T, ∃ p : Fin 3, f p = z := by
      intro z hz
      simp only [T, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
    obtain ⟨p, rfl⟩ := hmem_ex x hx
    obtain ⟨q, rfl⟩ := hmem_ex y hy
    have hpq : p ≠ q := fun heq ↦ hxy.ne (congrArg f heq)
    have hadj : (C.labelGraph col).Adj (f p) (f q) := f.toHom.map_adj hpq
    obtain ⟨hne, hC⟩ := (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f p) (f q)).mp hadj
    change C.get (f p) (f q) hne = col at hC
    rw [SimpleGraph.EdgeLabeling.get_mk] at hC
    split_ifs at hC
    exact hC
  have h0T : i₀ ∈ T := Finset.orderEmbOfFin_mem T hTcard 0
  have h1T : i₁ ∈ T := Finset.orderEmbOfFin_mem T hTcard 1
  have h2T : i₂ ∈ T := Finset.orderEmbOfFin_mem T hTcard 2
  have hc01 : α (φ i₀) (φ i₁) = col := hcolor_pair i₀ i₁ h0T h1T hi01
  have hc12 : α (φ i₁) (φ i₂) = col := hcolor_pair i₁ i₂ h1T h2T hi12
  have hc02 : α (φ i₀) (φ i₂) = col := hcolor_pair i₀ i₂ h0T h2T hi02
  have huv : φ i₀ < φ i₁ := hφ_mono hi01
  have hvw : φ i₁ < φ i₂ := hφ_mono hi12
  have hmem_w : (α (φ i₁) (φ i₂), β (φ i₁) (φ i₂)) ∈ vertexLowerSet α β (φ i₂) :=
    ⟨φ i₁, hvw, le_rfl, le_rfl⟩
  have hmem_u : (α (φ i₁) (φ i₂), β (φ i₁) (φ i₂)) ∈ vertexLowerSet α β (φ i₀) := by
    rwa [hφ_mem i₀, ← hφ_mem i₂]
  rcases hmem_u with ⟨t, htu, hleAlpha, hleBeta⟩
  exact beta_contradiction hn hnoRed hnoBlue huv hvw (hc01.trans hc12.symm)
    (hc12.trans hc02.symm) hleAlpha hleBeta

/-- Upper bound for the canonical `n`-jump monotone path: for every `n ≥ 1`,
`orderedHypergraphRamsey 3 (monotonePath (n + 2)) (canonicalJumpPath n) ≤ 4 ^ n * r(3; n)`. -/
theorem orderedHypergraphRamsey_canonicalJumpPath_le (n : ℕ) (hn : 1 ≤ n) :
    orderedHypergraphRamsey 3 (monotonePath (n + 2)) (canonicalJumpPath n) ≤
      4 ^ n * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) := by
  rw [orderedHypergraphRamsey_le_iff, isOrderedHypergraphRamsey_iff]
  intro c
  by_contra hnot
  rw [not_or] at hnot
  exact not_avoiding_at_four_pow_mul hn rfl rfl c hnot.1 hnot.2

/-- Upper bound for the full `n`-jump monotone path family: for every `n ≥ 1`,
`orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) ≤ 4 ^ n * r(3; n)`. -/
theorem orderedRamseyFamily_le_four_pow_mul (n : ℕ) (hn : 1 ≤ n) :
    orderedRamseyFamily 3 (monotonePath (n + 2)) (IsMonotonePathWithJumps n) ≤
      4 ^ n * SimpleGraph.multicolorCliqueRamsey (fun _ : Fin n ↦ 3) :=
  (orderedRamseyFamily_le_orderedHypergraphRamsey (canonicalJumpPath_mem_jumps n)).trans
    (orderedHypergraphRamsey_canonicalJumpPath_le n hn)

end UpperBoundProof

end Papers.arxiv_2411_15649

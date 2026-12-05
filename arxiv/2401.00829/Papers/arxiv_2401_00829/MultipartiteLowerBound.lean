module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Sadhukhan, "A Simple Construction of
   Tournaments with Finite and Uncountable Dichromatic Number", arXiv:2401.00829,
   https://arxiv.org/abs/2401.00829v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.InfiniteColoring
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite
public import Papers.arxiv_2401_00829.Checkerboard

/-!
# Oriented Complete Balanced n-Partite Graphs

This module formalizes Section 2.3 of Arpan Sadhukhan, *"A Simple Construction of Tournaments with
Finite and Uncountable Dichromatic Number"* (`arXiv:2401.00829`), constructing an explicit
orientation `multipartiteOrientation n m` of the complete balanced `n`-partite graph
`SimpleGraph.completeEquipartiteGraph n m` (`K_n^{(m)}`) and proving the lower bound
`n * m / (n + 2 * m - 2)` on both its triangle-free chromatic number and its dichromatic number:

- `multipartiteOrientation`: the oriented graph `K⃗_n^{(m)}` on `Fin n × Fin m` whose parts are
  the rows `p.1 = const`, directing between-part pairs forward in `toLex` when in the same column
  and backward in `toLex` when in different columns.
- `isOrientationOf_multipartiteOrientation`: proof that `multipartiteOrientation n m` is an
  orientation of `SimpleGraph.completeEquipartiteGraph n m`.
- `isWeakCSparse_of_not_exists_isCyclicTriangle`: if an induced subdigraph of
  `multipartiteOrientation n m` has no cyclic triangle, its vertex set is `weak-c-sparse`.
- `div_le_triangleFreeChromaticNumber_multipartiteOrientation`,
  `div_le_chromaticNumber_multipartiteOrientation`: for `1 ≤ n` and `1 ≤ m`, both the
  triangle-free chromatic number and the dichromatic number of `multipartiteOrientation n m` are at
  least `(n * m : ℝ) / ((n : ℝ) + 2 * (m : ℝ) - 2)`.

## Source correspondence

- `Tournaments_with_fixed_dichromatic_number.tex`
  (`arXiv:2401.00829`), Section 2.3:
  - Construction of `K⃗_n^{(m)}`: `multipartiteOrientation`,
    `isOrientationOf_multipartiteOrientation`.
  - `\label{equivalence n-partite}`: `isWeakCSparse_of_not_exists_isCyclicTriangle`.
  - `\label{n-partite coloring}`: `div_le_triangleFreeChromaticNumber_multipartiteOrientation`.
  - Remark following `\label{n-partite coloring}`:
    `div_le_chromaticNumber_multipartiteOrientation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_00829

section MultipartiteLowerBound

/-- The oriented complete balanced `n`-partite graph `K⃗_n^{(m)}` on `Fin n × Fin m`, with parts
given by the rows (`p.1 = const`): pairs from distinct rows in the same column are directed forward
(`toLex p < toLex q`), while pairs from distinct rows in different columns are directed backward
(`toLex q < toLex p`). -/
def multipartiteOrientation (n m : ℕ) : Digraph (Fin n × Fin m) where
  Adj p q :=
    p.1 ≠ q.1 ∧ ((p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p))

/-- Definitional unfolding of `multipartiteOrientation`. -/
lemma multipartiteOrientation_def (n m : ℕ) :
    multipartiteOrientation n m =
      ⟨fun p q ↦ p.1 ≠ q.1 ∧
        ((p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p))⟩ := rfl

@[simp, grind =] theorem multipartiteOrientation_adj (n m : ℕ) (p q : Fin n × Fin m) :
    (multipartiteOrientation n m).Adj p q ↔
      p.1 ≠ q.1 ∧ ((p.2 = q.2 ∧ toLex p < toLex q) ∨ (p.2 ≠ q.2 ∧ toLex q < toLex p)) := .rfl

/-- `multipartiteOrientation n m` is an orientation of `SimpleGraph.completeEquipartiteGraph n m`.
-/
theorem isOrientationOf_multipartiteOrientation (n m : ℕ) :
    (multipartiteOrientation n m).IsOrientationOf
      (SimpleGraph.completeEquipartiteGraph n m) := by
  refine ⟨?_, ?_⟩
  · intro p q hpq hqp
    rw [multipartiteOrientation_adj] at hpq hqp
    rcases hpq.2 with ⟨hc, hlt⟩ | ⟨hc, hlt⟩ <;> rcases hqp.2 with ⟨hc', hlt'⟩ | ⟨hc', hlt'⟩
    · exact lt_asymm hlt hlt'
    · exact hc' hc.symm
    · exact hc hc'.symm
    · exact lt_asymm hlt hlt'
  · ext p q
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      SimpleGraph.completeEquipartiteGraph_adj, multipartiteOrientation_adj]
    constructor
    · rintro ⟨_, h | h⟩
      · exact h.1
      · exact h.1.symm
    · intro hne
      refine ⟨fun h ↦ hne (congrArg Prod.fst h), ?_⟩
      have hlex : toLex p ≠ toLex q := fun h ↦ hne (congrArg Prod.fst (ofLex.injective h))
      rcases lt_or_gt_of_ne hlex with hlt | hgt <;> by_cases hc : p.2 = q.2
      · exact .inl ⟨hne, .inl ⟨hc, hlt⟩⟩
      · exact .inr ⟨hne.symm, .inr ⟨Ne.symm hc, hlt⟩⟩
      · exact .inr ⟨hne.symm, .inl ⟨hc.symm, hgt⟩⟩
      · exact .inl ⟨hne, .inr ⟨hc, hgt⟩⟩

/-- `multipartiteOrientation n m` is an oriented (asymmetric, hence loopless) digraph. -/
theorem isOriented_multipartiteOrientation (n m : ℕ) :
    (multipartiteOrientation n m).IsOriented :=
  (isOrientationOf_multipartiteOrientation n m).isOriented

/-- If an induced subdigraph `(multipartiteOrientation n m).induce S` has no cyclic triangle,
then `S` is `weak-c-sparse`. -/
theorem isWeakCSparse_of_not_exists_isCyclicTriangle (n m : ℕ) {S : Set (Fin n × Fin m)}
    (hnot : ¬ ∃ C : Set S, ((multipartiteOrientation n m).induce S).IsCyclicTriangle C) :
    IsWeakCSparse S := by
  rw [isWeakCSparse_iff]
  intro p₁ hp₁ p₂ hp₂ q hq hb h1 h2
  by_contra hne
  have h12_row : p₁.1 ≠ p₂.1 := (h1.trans h2).ne
  have h2q_row : p₂.1 ≠ q.1 := h2.ne'
  have hq1_row : q.1 ≠ p₁.1 := h1.ne'
  have h1q_lex : toLex p₁ < toLex q := Prod.Lex.toLex_lt_toLex.mpr (.inl h1)
  have hq2_lex : toLex q < toLex p₂ := Prod.Lex.toLex_lt_toLex.mpr (.inl h2)
  have h12_lex : toLex p₁ < toLex p₂ := h1q_lex.trans hq2_lex
  have hadj12 : (multipartiteOrientation n m).Adj p₁ p₂ :=
    ⟨h12_row, .inl ⟨hb, h12_lex⟩⟩
  have hadj2q : (multipartiteOrientation n m).Adj p₂ q :=
    ⟨h2q_row, .inr ⟨fun h ↦ hne (h.symm.trans hb.symm), hq2_lex⟩⟩
  have hadjq1 : (multipartiteOrientation n m).Adj q p₁ :=
    ⟨hq1_row, .inr ⟨hne, h1q_lex⟩⟩
  let u₁ : S := ⟨p₁, hp₁⟩
  let u₂ : S := ⟨p₂, hp₂⟩
  let u₃ : S := ⟨q, hq⟩
  refine hnot ⟨{u₁, u₂, u₃}, u₁, u₂, u₃, ?_, ?_, ?_, rfl, ?_, ?_, ?_⟩
  · exact fun h ↦ h12_row (congrArg (fun x : S ↦ x.1.1) h)
  · exact fun h ↦ h2q_row (congrArg (fun x : S ↦ x.1.1) h)
  · exact fun h ↦ hq1_row (congrArg (fun x : S ↦ x.1.1) h).symm
  · exact Digraph.induce_adj.mpr hadj12
  · exact Digraph.induce_adj.mpr hadj2q
  · exact Digraph.induce_adj.mpr hadjq1

/-- **Triangle-free chromatic lower bound**: for `1 ≤ n` and `1 ≤ m`, the triangle-free chromatic
number of `multipartiteOrientation n m` is at least `n * m / (n + 2 * m - 2)`. -/
theorem div_le_triangleFreeChromaticNumber_multipartiteOrientation {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n * m : ℝ) / ((n : ℝ) + 2 * (m : ℝ) - 2) ≤
      ((multipartiteOrientation n m).triangleFreeChromaticNumber : ℝ) := by
  have hBnat : 1 ≤ n + 2 * m - 2 := by omega
  have hBpos : (0 : ℝ) < ((n + 2 * m - 2 : ℕ) : ℝ) := by exact_mod_cast hBnat
  have hdiv := (multipartiteOrientation n m).div_le_triangleFreeChromaticNumber hBpos
    fun S hS ↦ by
      have hw : IsWeakCSparse S := isWeakCSparse_of_not_exists_isCyclicTriangle n m hS
      exact_mod_cast ncard_le_add_two_mul_sub_two_of_isWeakCSparse hn hm hw
  have hcard : (Fintype.card (Fin n × Fin m) : ℝ) = (n * m : ℝ) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.cast_mul]
  have hBcast : ((n + 2 * m - 2 : ℕ) : ℝ) = (n : ℝ) + 2 * (m : ℝ) - 2 := by
    have hge : 2 ≤ n + 2 * m := by omega
    rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_mul]
    norm_num
  rwa [hcard, hBcast] at hdiv

/-- **Dichromatic lower bound**: for `1 ≤ n` and `1 ≤ m`, the dichromatic number of
`multipartiteOrientation n m` is also at least `n * m / (n + 2 * m - 2)`. -/
theorem div_le_chromaticNumber_multipartiteOrientation {n m : ℕ}
    (hn : 1 ≤ n) (hm : 1 ≤ m) :
    (n * m : ℝ) / ((n : ℝ) + 2 * (m : ℝ) - 2) ≤
      ((multipartiteOrientation n m).chromaticNumber : ℝ) :=
  (div_le_triangleFreeChromaticNumber_multipartiteOrientation hn hm).trans
    (Nat.cast_le.mpr (Digraph.triangleFreeChromaticNumber_le_chromaticNumber
      (isOriented_multipartiteOrientation n m).isLoopless))

end MultipartiteLowerBound

end Papers.arxiv_2401_00829

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Umme Salma, H. M. Nagesh, and Narahari N,
"On edge irregularity strength of cycle-star graphs", arXiv:2405.12263 (v1),
https://arxiv.org/abs/2405.12263v1 (Proyecciones Journal of Mathematics, Vol. 43, No. 3,
pp. 725-741, June 2024). Original paper copyright (c) 2024 Umme Salma, H. M. Nagesh, and
Narahari N, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeIrregularity
public import Papers.arxiv_2405_12263.CycleStar

/-!
# Edge Irregularity Strength of Cycle-Star Graphs for Small Cycle Lengths ($3 \le k \le 7$)

This module formalizes the exact edge irregularity strength $\mathrm{es}(CS_{k, n-k})$ of
cycle-star graphs for all cycle lengths $3 \le k \le 7$ and leaf counts $n - k \ge 1$ from
Section 3 of Umme Salma, H. M. Nagesh, and Narahari N, *"On edge irregularity strength of
cycle-star graphs"* (`arXiv:2405.12263v1`, `Manuscript_File.tex`),
under standard Lean axioms.

For each $k \in \{3, 4, 5, 6, 7\}$, we specialize the Ahmad–Al-Mushayt–Bača lower bound to
`SimpleGraph.cycleStarGraph k m`, establish an edge-weight injectivity criterion along the
explicit edge enumeration `SimpleGraph.cycleStarEdgeEquiv`, construct the explicit optimal vertex
labelings on `Fin k ⊕ Fin m`, and prove exact closed-form formulas on both
`SimpleGraph.cycleStarGraph k (n - k)` and the paper's indexed carrier
`SimpleGraph.cycleStarIndexedGraph k n`, together with concrete evaluations for every example
illustrated in the paper.

## Main declarations

- **Cycle-star lower bounds, edge-weight criterion, and tightness**:
  - `SimpleGraph.max_le_edgeIrregularityStrength_cycleStarGraph`,
    `SimpleGraph.max_le_edgeIrregularityStrength_cycleStarGraph_sub`: specialized lower bounds
    $\max\{\lceil (k + m + 1) / 2 \rceil, m + 2\} \le \mathrm{es}(CS_{k, m})$ and
    $\max\{\lceil (n + 1) / 2 \rceil, n - k + 2\} \le \mathrm{es}(CS_{k, n - k})$.
  - `SimpleGraph.isEdgeIrregularLabeling_cycleStarGraph_iff`: characterization of
    `IsEdgeIrregularLabeling` on `cycleStarGraph k m` via injectivity along `cycleStarEdgeEquiv`.
  - `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_eq_of_le_max`: tightness criterion for
    exact values of `(cycleStarGraph k m).edgeIrregularityStrength`.
- **Explicit optimal labelings and exact formulas for $3 \le k \le 7$**:
  - $k = 3$: `SimpleGraph.cycleStarLabeling3`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling3`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_three_leaf`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_three`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_three`.
  - $k = 4$: `SimpleGraph.cycleStarLabeling4`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling4`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_four_leaf`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_four`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_four`.
  - $k = 5$: `SimpleGraph.cycleStarLabeling5`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling5_1`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling5`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_five_leaf`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_five`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_five`.
  - $k = 6$: `SimpleGraph.cycleStarLabeling6`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling6_small`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling6`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_six_leaf`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_six`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_six`.
  - $k = 7$: `SimpleGraph.cycleStarLabeling7`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling7_1`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling7_mid`,
    `SimpleGraph.isEdgeIrregularLabeling_cycleStarLabeling7`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_seven_leaf`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_seven`,
    `SimpleGraph.edgeIrregularityStrength_cycleStarIndexedGraph_seven`.
- **Concrete evaluations**:
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_3_1`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_3_4`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_4_1`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_4_3`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_5_1`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_5_2`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_6_1`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_6_2`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_6_3`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_7_1`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_7_2`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_7_3`,
  `SimpleGraph.edgeIrregularityStrength_cycleStarGraph_7_4`.

## Source correspondence

- Section 3, Theorem 3.1 (lines 100–103 of `Manuscript_File.tex`): general lower bound specialized
  to $CS_{k, m}$ and $CS_{k, n-k}$ (`max_le_edgeIrregularityStrength_cycleStarGraph`,
  `max_le_edgeIrregularityStrength_cycleStarGraph_sub`).
- Section 3, Theorem 3.2 and Figure 2 (lines 108–141): exact value
  $\mathrm{es}(CS_{3, n-3}) = n - 1$ for $n - 3 \ge 1$ (`cycleStarLabeling3`,
  `edgeIrregularityStrength_cycleStarGraph_three`,
  `edgeIrregularityStrength_cycleStarIndexedGraph_three`,
  `edgeIrregularityStrength_cycleStarGraph_3_1`), plus Figure 1 example $CS_{3, 4}$
  (`edgeIrregularityStrength_cycleStarGraph_3_4`).
- Section 3, Theorem 3.3 and Figure 3 (lines 144–182): exact value
  $\mathrm{es}(CS_{4, n-4}) = n - 2$ for $n - 4 \ge 1$ (`cycleStarLabeling4`,
  `edgeIrregularityStrength_cycleStarGraph_four`,
  `edgeIrregularityStrength_cycleStarIndexedGraph_four`,
  `edgeIrregularityStrength_cycleStarGraph_4_1`), plus Figure 1 example $CS_{4, 3}$
  (`edgeIrregularityStrength_cycleStarGraph_4_3`).
- Section 3, Theorem 3.4 and Figures 4–5 (lines 185–260): exact value of $\mathrm{es}(CS_{5, n-5})$
  for $n = 6$ and $n \ge 7$ (`cycleStarLabeling5`, `edgeIrregularityStrength_cycleStarGraph_five`,
  `edgeIrregularityStrength_cycleStarIndexedGraph_five`,
  `edgeIrregularityStrength_cycleStarGraph_5_1`, `edgeIrregularityStrength_cycleStarGraph_5_2`).
- Section 3, Theorem 3.5 and Figures 6–7 (lines 262–342): exact value of $\mathrm{es}(CS_{6, n-6})$
  for $n \in \{7, 8\}$ and $n \ge 9$ (`cycleStarLabeling6`,
  `edgeIrregularityStrength_cycleStarGraph_six`,
  `edgeIrregularityStrength_cycleStarIndexedGraph_six`,
  `edgeIrregularityStrength_cycleStarGraph_6_1`, `edgeIrregularityStrength_cycleStarGraph_6_2`,
  `edgeIrregularityStrength_cycleStarGraph_6_3`).
- Section 3, Theorem 3.6 and Figures 8–10 (lines 344–453): exact value of $\mathrm{es}(CS_{7, n-7})$
  for $n = 8$, $n \in \{9, 10\}$, and $n \ge 11$ (`cycleStarLabeling7`,
  `edgeIrregularityStrength_cycleStarGraph_seven`,
  `edgeIrregularityStrength_cycleStarIndexedGraph_seven`,
  `edgeIrregularityStrength_cycleStarGraph_7_1`, `edgeIrregularityStrength_cycleStarGraph_7_2`,
  `edgeIrregularityStrength_cycleStarGraph_7_3`, `edgeIrregularityStrength_cycleStarGraph_7_4`).

-/

@[expose] public section

open scoped Finset
open SimpleGraph

namespace Papers.arxiv_2405_12263

/-! ### 1. Cycle-Star Lower Bound, Edge-Weight Criterion, and Tightness Helpers -/

/-- For `3 ≤ k`, the edge irregularity strength of `SimpleGraph.cycleStarGraph k m` is bounded
below by `max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2)`. -/
theorem max_le_edgeIrregularityStrength_cycleStarGraph {k m : ℕ} (hk : 3 ≤ k) :
    max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2) ≤ (cycleStarGraph k m).edgeIrregularityStrength := by
  have h := max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength (cycleStarGraph k m)
  rwa [card_edgeFinset_cycleStarGraph hk, Nat.cast_add, maxDegree_cycleStarGraph hk] at h

/-- For `3 ≤ k` and `k ≤ n`, the edge irregularity strength of
`SimpleGraph.cycleStarGraph k (n - k)` is bounded below by
`max ⌈((n : ℚ) + 1) / 2⌉₊ (n - k + 2)`. -/
theorem max_le_edgeIrregularityStrength_cycleStarGraph_sub {k n : ℕ} (hk : 3 ≤ k) (hn : k ≤ n) :
    max ⌈((n : ℚ) + 1) / 2⌉₊ (n - k + 2) ≤
      (cycleStarGraph k (n - k)).edgeIrregularityStrength := by
  have h :=
    max_ceil_card_edgeFinset_maxDegree_le_edgeIrregularityStrength (cycleStarGraph k (n - k))
  rwa [card_edgeFinset_cycleStarGraph_sub hk hn, maxDegree_cycleStarGraph_sub hk hn] at h

/-- For `3 ≤ k`, a map `φ : Fin k ⊕ Fin m → ℕ` is an edge-irregular `B`-labeling of
`SimpleGraph.cycleStarGraph k m` if and only if `φ` is a vertex `B`-labeling and the composite
edge-weight map along `SimpleGraph.cycleStarEdgeEquiv` is injective. -/
theorem isEdgeIrregularLabeling_cycleStarGraph_iff {k m B : ℕ} (hk : 3 ≤ k)
    {φ : Fin k ⊕ Fin m → ℕ} :
    (cycleStarGraph k m).IsEdgeIrregularLabeling B φ ↔
      IsVertexLabeling B φ ∧
        Function.Injective
          (fun x : Fin k ⊕ Fin m ↦ edgeWeight φ (cycleStarEdgeEquiv hk x).val) := by
  rw [isEdgeIrregularLabeling_iff]
  refine and_congr_right' ⟨fun hinj x y hxy ↦ ?_, fun hinj e₁ he₁ e₂ he₂ heq ↦ ?_⟩
  · have hval : (cycleStarEdgeEquiv hk x).val = (cycleStarEdgeEquiv hk y).val :=
      hinj (cycleStarEdgeEquiv hk x).2 (cycleStarEdgeEquiv hk y).2 hxy
    exact (cycleStarEdgeEquiv hk).injective (Subtype.ext hval)
  · let x := (cycleStarEdgeEquiv hk).symm ⟨e₁, he₁⟩
    let y := (cycleStarEdgeEquiv hk).symm ⟨e₂, he₂⟩
    have hx : (cycleStarEdgeEquiv hk x).val = e₁ :=
      congrArg Subtype.val ((cycleStarEdgeEquiv hk).apply_symm_apply ⟨e₁, he₁⟩)
    have hy : (cycleStarEdgeEquiv hk y).val = e₂ :=
      congrArg Subtype.val ((cycleStarEdgeEquiv hk).apply_symm_apply ⟨e₂, he₂⟩)
    have hxy : x = y := hinj (by dsimp only; rw [hx, hy]; exact heq)
    rw [← hx, ← hy, hxy]

/-- Tightness criterion for `SimpleGraph.cycleStarGraph k m`: if `3 ≤ k`,
`B ≤ max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2)`, and `cycleStarGraph k m` is edge-irregularly
`B`-labelable, then `(cycleStarGraph k m).edgeIrregularityStrength = B`. -/
theorem edgeIrregularityStrength_cycleStarGraph_eq_of_le_max {k m B : ℕ} (hk : 3 ≤ k)
    (hB : B ≤ max ⌈((k + m : ℚ) + 1) / 2⌉₊ (m + 2))
    (hlab : (cycleStarGraph k m).EdgeIrregularLabelable B) :
    (cycleStarGraph k m).edgeIrregularityStrength = B :=
  le_antisymm (edgeIrregularityStrength_le hlab)
    (hB.trans (max_le_edgeIrregularityStrength_cycleStarGraph hk))

private lemma edgeIrregularityStrength_cycleStarGraph_eq_of_labeling {k m B : ℕ} (hk : 3 ≤ k)
    {φ : Fin k ⊕ Fin m → ℕ} (hB : B ≤ max ((k + m + 2) / 2) (m + 2))
    (hφ : (cycleStarGraph k m).IsEdgeIrregularLabeling B φ) :
    (cycleStarGraph k m).edgeIrregularityStrength = B := by
  refine edgeIrregularityStrength_cycleStarGraph_eq_of_le_max hk ?_ ⟨φ, hφ⟩
  have hceil : ⌈((k + m : ℚ) + 1) / 2⌉₊ = (k + m + 2) / 2 := by
    rw [← Nat.cast_add, ceil_add_one_div_two_rat]
  rwa [hceil]

private lemma isEdgeIrregularLabeling_cycleStarGraph_of_parts {k m B : ℕ} (hk : 3 ≤ k)
    (c : Fin k → ℕ) (ℓ : Fin m → ℕ) {φ : Fin k ⊕ Fin m → ℕ}
    (hφc : ∀ i, φ (.inl i) = c i) (hφl : ∀ j, φ (.inr j) = ℓ j)
    (hc_bound : ∀ i : Fin k, 1 ≤ c i ∧ c i ≤ B)
    (hl_bound : ∀ j : Fin m, 1 ≤ ℓ j ∧ ℓ j ≤ B)
    (hc_inj : ∀ i₁ i₂ : Fin k,
      c i₁ + c ⟨(i₁.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        c i₂ + c ⟨(i₂.val + 1) % k, Nat.mod_lt _ (by omega)⟩ →
      i₁ = i₂)
    (hl_inj : Function.Injective ℓ)
    (hcl_disj : ∀ (i : Fin k) (j : Fin m),
      c i + c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠ c ⟨0, by omega⟩ + ℓ j) :
    (cycleStarGraph k m).IsEdgeIrregularLabeling B φ := by
  rw [isEdgeIrregularLabeling_cycleStarGraph_iff hk, isVertexLabeling_iff]
  refine ⟨⟨(hc_bound ⟨0, by omega⟩).1.trans (hc_bound ⟨0, by omega⟩).2, ?_⟩, ?_⟩
  · rintro (i | j)
    · rw [hφc i]; exact hc_bound i
    · rw [hφl j]; exact hl_bound j
  · rintro (i₁ | j₁) (i₂ | j₂) hweq
    · simp only [cycleStarEdgeEquiv_inl_val, edgeWeight_mk, hφc] at hweq
      exact congrArg Sum.inl (hc_inj i₁ i₂ hweq)
    · simp only [cycleStarEdgeEquiv_inl_val, cycleStarEdgeEquiv_inr_val, edgeWeight_mk,
        hφc, hφl] at hweq
      exact False.elim (hcl_disj i₁ j₂ hweq)
    · simp only [cycleStarEdgeEquiv_inl_val, cycleStarEdgeEquiv_inr_val, edgeWeight_mk,
        hφc, hφl] at hweq
      exact False.elim (hcl_disj i₂ j₁ hweq.symm)
    · simp only [cycleStarEdgeEquiv_inr_val, edgeWeight_mk, hφc, hφl] at hweq
      exact congrArg Sum.inr (hl_inj (Nat.add_left_cancel hweq))

private lemma shiftLeaf_bounds {m a B : ℕ} (ha : 1 ≤ a) (hB : m + a ≤ B + 1) (j : Fin m) :
    1 ≤ j.val + a ∧ j.val + a ≤ B := by
  have hj := j.isLt
  omega

private lemma shiftLeaf_injective (m a : ℕ) :
    Function.Injective (fun j : Fin m ↦ j.val + a) := by
  intro j₁ j₂ h
  ext
  dsimp only at h
  omega

private lemma gapLeaf_bounds {m a b B : ℕ} (ha : 1 ≤ a) (haB : a ≤ B) (hbB : m + b ≤ B + 1)
    (j : Fin m) :
    1 ≤ (if j.val = 0 then a else j.val + b) ∧
      (if j.val = 0 then a else j.val + b) ≤ B := by
  have hj := j.isLt
  split_ifs <;> omega

private lemma gapLeaf_injective {m a b : ℕ} (hab : a ≤ b) :
    Function.Injective (fun j : Fin m ↦ if j.val = 0 then a else j.val + b) := by
  intro j₁ j₂ h
  dsimp only at h
  ext
  split_ifs at h <;> omega

private lemma isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf {k m B : ℕ} (hk : 3 ≤ k)
    (a : ℕ) (ha : 1 ≤ a) (hB : m + a ≤ B + 1) (c : Fin k → ℕ) {φ : Fin k ⊕ Fin m → ℕ}
    (hφc : ∀ i, φ (.inl i) = c i) (hφl : ∀ j, φ (.inr j) = j.val + a)
    (hc_bound : ∀ i : Fin k, 1 ≤ c i ∧ c i ≤ B)
    (hc_inj : ∀ i₁ i₂ : Fin k,
      c i₁ + c ⟨(i₁.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        c i₂ + c ⟨(i₂.val + 1) % k, Nat.mod_lt _ (by omega)⟩ →
      i₁ = i₂)
    (hcl_disj : ∀ (i : Fin k) (j : Fin m),
      c i + c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠ c ⟨0, by omega⟩ + (j.val + a)) :
    (cycleStarGraph k m).IsEdgeIrregularLabeling B φ :=
  isEdgeIrregularLabeling_cycleStarGraph_of_parts hk c (fun j ↦ j.val + a) hφc hφl
    hc_bound (shiftLeaf_bounds ha hB) hc_inj (shiftLeaf_injective m a) hcl_disj

private lemma isEdgeIrregularLabeling_cycleStarGraph_gapLeaf {k m B : ℕ} (hk : 3 ≤ k)
    (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (haB : a ≤ B) (hbB : m + b ≤ B + 1)
    (c : Fin k → ℕ) {φ : Fin k ⊕ Fin m → ℕ}
    (hφc : ∀ i, φ (.inl i) = c i)
    (hφl : ∀ j, φ (.inr j) = if j.val = 0 then a else j.val + b)
    (hc_bound : ∀ i : Fin k, 1 ≤ c i ∧ c i ≤ B)
    (hc_inj : ∀ i₁ i₂ : Fin k,
      c i₁ + c ⟨(i₁.val + 1) % k, Nat.mod_lt _ (by omega)⟩ =
        c i₂ + c ⟨(i₂.val + 1) % k, Nat.mod_lt _ (by omega)⟩ →
      i₁ = i₂)
    (hcl_disj : ∀ (i : Fin k) (j : Fin m),
      c i + c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ ≠
        c ⟨0, by omega⟩ + (if j.val = 0 then a else j.val + b)) :
    (cycleStarGraph k m).IsEdgeIrregularLabeling B φ :=
  isEdgeIrregularLabeling_cycleStarGraph_of_parts hk
    c (fun j ↦ if j.val = 0 then a else j.val + b) hφc hφl
    hc_bound (gapLeaf_bounds ha haB hbB) hc_inj (gapLeaf_injective hab) hcl_disj

/-! ### 2. Cycle Length $k = 3$ -/

/-- Optimal vertex labeling of `SimpleGraph.cycleStarGraph 3 m` with cycle labels
`(1, m + 1, m + 2)` and leaf labels `j ↦ j.val + 1`. -/
def cycleStarLabeling3 (m : ℕ) : Fin 3 ⊕ Fin m → ℕ
  | .inl i => if i.val = 0 then 1 else if i.val = 1 then m + 1 else m + 2
  | .inr j => j.val + 1

/-- Definitional unfolding of `SimpleGraph.cycleStarLabeling3`. -/
theorem cycleStarLabeling3_def (m : ℕ) (x : Fin 3 ⊕ Fin m) :
    cycleStarLabeling3 m x =
      match x with
      | .inl i => if i.val = 0 then 1 else if i.val = 1 then m + 1 else m + 2
      | .inr j => j.val + 1 := by
  cases x <;> rfl

@[simp, grind =]
theorem cycleStarLabeling3_inl (m : ℕ) (i : Fin 3) :
    cycleStarLabeling3 m (.inl i) =
      if i.val = 0 then 1 else if i.val = 1 then m + 1 else m + 2 :=
  rfl

@[simp, grind =]
theorem cycleStarLabeling3_inr (m : ℕ) (j : Fin m) :
    cycleStarLabeling3 m (.inr j) = j.val + 1 :=
  rfl

/-- For `1 ≤ m`, `SimpleGraph.cycleStarLabeling3 m` is an edge-irregular `(m + 2)`-labeling of
`SimpleGraph.cycleStarGraph 3 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling3 {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 3 m).IsEdgeIrregularLabeling (m + 2) (cycleStarLabeling3 m) := by
  refine isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf (by decide) 1 (by omega) (by omega)
    (fun i ↦ cycleStarLabeling3 m (.inl i)) (fun _ ↦ rfl) (cycleStarLabeling3_inr m) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp <;> omega

/-- For `1 ≤ m`, the cycle-star graph $CS_{3, m}$ has edge irregularity strength `m + 2`. -/
theorem edgeIrregularityStrength_cycleStarGraph_three_leaf {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 3 m).edgeIrregularityStrength = m + 2 :=
  edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
    (isEdgeIrregularLabeling_cycleStarLabeling3 hm)

/-- For `k = 3` and `1 ≤ n - k`, the cycle-star graph $CS_{k, n - k}$ has edge irregularity
strength `n - 1`. -/
theorem edgeIrregularityStrength_cycleStarGraph_three {k n : ℕ} (hk : k = 3) (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength = n - 1 := by
  subst hk
  rw [edgeIrregularityStrength_cycleStarGraph_three_leaf hn]
  omega

/-- For `k = 3` and `1 ≤ n - k`, the indexed cycle-star graph
`SimpleGraph.cycleStarIndexedGraph k n` has edge irregularity strength `n - 1`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_three {k n : ℕ} (hk : k = 3)
    (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength = n - 1 := by
  rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
  exact edgeIrregularityStrength_cycleStarGraph_three hk hn

/-! ### 3. Cycle Length $k = 4$ -/

/-- Optimal vertex labeling of `SimpleGraph.cycleStarGraph 4 m` with cycle labels
`(1, m + 1, 3, m + 2)` and leaf labels `j ↦ j.val + 1`. -/
def cycleStarLabeling4 (m : ℕ) : Fin 4 ⊕ Fin m → ℕ
  | .inl i =>
    if i.val = 0 then 1 else if i.val = 1 then m + 1 else if i.val = 2 then 3 else m + 2
  | .inr j => j.val + 1

/-- Definitional unfolding of `SimpleGraph.cycleStarLabeling4`. -/
theorem cycleStarLabeling4_def (m : ℕ) (x : Fin 4 ⊕ Fin m) :
    cycleStarLabeling4 m x =
      match x with
      | .inl i =>
        if i.val = 0 then 1 else if i.val = 1 then m + 1 else if i.val = 2 then 3 else m + 2
      | .inr j => j.val + 1 := by
  cases x <;> rfl

@[simp, grind =]
theorem cycleStarLabeling4_inl (m : ℕ) (i : Fin 4) :
    cycleStarLabeling4 m (.inl i) =
      if i.val = 0 then 1 else if i.val = 1 then m + 1 else if i.val = 2 then 3 else m + 2 :=
  rfl

@[simp, grind =]
theorem cycleStarLabeling4_inr (m : ℕ) (j : Fin m) :
    cycleStarLabeling4 m (.inr j) = j.val + 1 :=
  rfl

/-- For `1 ≤ m`, `SimpleGraph.cycleStarLabeling4 m` is an edge-irregular `(m + 2)`-labeling of
`SimpleGraph.cycleStarGraph 4 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling4 {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 4 m).IsEdgeIrregularLabeling (m + 2) (cycleStarLabeling4 m) := by
  refine isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf (by decide) 1 (by omega) (by omega)
    (fun i ↦ cycleStarLabeling4 m (.inl i)) (fun _ ↦ rfl) (cycleStarLabeling4_inr m) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp <;> omega

/-- For `1 ≤ m`, the cycle-star graph $CS_{4, m}$ has edge irregularity strength `m + 2`. -/
theorem edgeIrregularityStrength_cycleStarGraph_four_leaf {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 4 m).edgeIrregularityStrength = m + 2 :=
  edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
    (isEdgeIrregularLabeling_cycleStarLabeling4 hm)

/-- For `k = 4` and `1 ≤ n - k`, the cycle-star graph $CS_{k, n - k}$ has edge irregularity
strength `n - 2`. -/
theorem edgeIrregularityStrength_cycleStarGraph_four {k n : ℕ} (hk : k = 4) (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength = n - 2 := by
  subst hk
  rw [edgeIrregularityStrength_cycleStarGraph_four_leaf hn]
  omega

/-- For `k = 4` and `1 ≤ n - k`, the indexed cycle-star graph
`SimpleGraph.cycleStarIndexedGraph k n` has edge irregularity strength `n - 2`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_four {k n : ℕ} (hk : k = 4)
    (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength = n - 2 := by
  rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
  exact edgeIrregularityStrength_cycleStarGraph_four hk hn

/-! ### 4. Cycle Length $k = 5$ -/

/-- Optimal vertex labeling of `SimpleGraph.cycleStarGraph 5 m`, assigning cycle labels
`(1, 2, 4, 4, 3)` when `m = 1` and `(1, m + 1, m + 1, m + 2, m + 2)` when `m ≠ 1`, with leaf
labels `j ↦ j.val + 1`. -/
def cycleStarLabeling5 (m : ℕ) : Fin 5 ⊕ Fin m → ℕ
  | .inl i =>
    if m = 1 then
      if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val ≤ 3 then 4 else 3
    else
      if i.val = 0 then 1 else if i.val ≤ 2 then m + 1 else m + 2
  | .inr j => j.val + 1

/-- Definitional unfolding of `SimpleGraph.cycleStarLabeling5`. -/
theorem cycleStarLabeling5_def (m : ℕ) (x : Fin 5 ⊕ Fin m) :
    cycleStarLabeling5 m x =
      match x with
      | .inl i =>
        if m = 1 then
          if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val ≤ 3 then 4 else 3
        else
          if i.val = 0 then 1 else if i.val ≤ 2 then m + 1 else m + 2
      | .inr j => j.val + 1 := by
  cases x <;> rfl

@[simp, grind =]
theorem cycleStarLabeling5_inl (m : ℕ) (i : Fin 5) :
    cycleStarLabeling5 m (.inl i) =
      if m = 1 then
        if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val ≤ 3 then 4 else 3
      else
        if i.val = 0 then 1 else if i.val ≤ 2 then m + 1 else m + 2 :=
  rfl

@[simp, grind =]
theorem cycleStarLabeling5_inr (m : ℕ) (j : Fin m) :
    cycleStarLabeling5 m (.inr j) = j.val + 1 :=
  rfl

/-- `SimpleGraph.cycleStarLabeling5 1` is an edge-irregular `4`-labeling of
`SimpleGraph.cycleStarGraph 5 1`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling5_1 :
    (cycleStarGraph 5 1).IsEdgeIrregularLabeling 4 (cycleStarLabeling5 1) := by
  refine isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf (by decide) 1 (by decide) (by decide)
    (fun i ↦ cycleStarLabeling5 1 (.inl i)) (fun _ ↦ rfl) (cycleStarLabeling5_inr 1) ?_ ?_ ?_
  · intro i; fin_cases i <;> decide
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp at h; omega)
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- For `2 ≤ m`, `SimpleGraph.cycleStarLabeling5 m` is an edge-irregular `(m + 2)`-labeling of
`SimpleGraph.cycleStarGraph 5 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling5 {m : ℕ} (hm : 2 ≤ m) :
    (cycleStarGraph 5 m).IsEdgeIrregularLabeling (m + 2) (cycleStarLabeling5 m) := by
  have hm1 : m ≠ 1 := by omega
  let c : Fin 5 → ℕ := fun i ↦ if i.val = 0 then 1 else if i.val ≤ 2 then m + 1 else m + 2
  refine isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf (by decide) 1 (by omega) (by omega) c
    (fun i ↦ by simp only [cycleStarLabeling5_inl, hm1, ↓reduceIte, c])
    (cycleStarLabeling5_inr m) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [c] <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp [c] at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp [c] <;> omega

/-- For `1 ≤ m`, the cycle-star graph $CS_{5, m}$ has edge irregularity strength `4` when `m = 1`
and `m + 2` when `2 ≤ m`. -/
theorem edgeIrregularityStrength_cycleStarGraph_five_leaf {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 5 m).edgeIrregularityStrength = if m = 1 then 4 else m + 2 := by
  split_ifs with hm1
  · subst hm1
    exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by decide)
      isEdgeIrregularLabeling_cycleStarLabeling5_1
  · exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
      (isEdgeIrregularLabeling_cycleStarLabeling5 (by omega))

/-- For `k = 5` and `1 ≤ n - k`, the cycle-star graph $CS_{k, n - k}$ has edge irregularity
strength `n - 2` when `n = 6` and `n - 3` when `7 ≤ n`. -/
theorem edgeIrregularityStrength_cycleStarGraph_five {k n : ℕ} (hk : k = 5) (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength = if n = 6 then n - 2 else n - 3 := by
  subst hk
  rw [edgeIrregularityStrength_cycleStarGraph_five_leaf hn]
  split_ifs <;> omega

/-- For `k = 5` and `1 ≤ n - k`, the indexed cycle-star graph
`SimpleGraph.cycleStarIndexedGraph k n` has edge irregularity strength `n - 2` when `n = 6` and
`n - 3` when `7 ≤ n`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_five {k n : ℕ} (hk : k = 5)
    (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength = if n = 6 then n - 2 else n - 3 := by
  rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
  exact edgeIrregularityStrength_cycleStarGraph_five hk hn

/-! ### 5. Cycle Length $k = 6$ -/

/-- Optimal vertex labeling of `SimpleGraph.cycleStarGraph 6 m`, assigning cycle labels
`(1, 1, m + 3, m + 3, m + 2, m + 2)` and leaf labels `j ↦ j.val + 2` when `m ≤ 2`, and cycle
labels `(m + 2, 1, 1, 2, 2, 3)` with leaf labels `0 ↦ 2` and `j ↦ j.val + 3` (`1 ≤ j`) when
`3 ≤ m`. -/
def cycleStarLabeling6 (m : ℕ) : Fin 6 ⊕ Fin m → ℕ
  | .inl i =>
    if m ≤ 2 then
      if i.val ≤ 1 then 1 else if i.val ≤ 3 then m + 3 else m + 2
    else
      if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3
  | .inr j =>
    if m ≤ 2 then j.val + 2 else if j.val = 0 then 2 else j.val + 3

/-- Definitional unfolding of `SimpleGraph.cycleStarLabeling6`. -/
theorem cycleStarLabeling6_def (m : ℕ) (x : Fin 6 ⊕ Fin m) :
    cycleStarLabeling6 m x =
      match x with
      | .inl i =>
        if m ≤ 2 then
          if i.val ≤ 1 then 1 else if i.val ≤ 3 then m + 3 else m + 2
        else
          if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3
      | .inr j =>
        if m ≤ 2 then j.val + 2 else if j.val = 0 then 2 else j.val + 3 := by
  cases x <;> rfl

@[simp, grind =]
theorem cycleStarLabeling6_inl (m : ℕ) (i : Fin 6) :
    cycleStarLabeling6 m (.inl i) =
      if m ≤ 2 then
        if i.val ≤ 1 then 1 else if i.val ≤ 3 then m + 3 else m + 2
      else
        if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3 :=
  rfl

@[simp, grind =]
theorem cycleStarLabeling6_inr (m : ℕ) (j : Fin m) :
    cycleStarLabeling6 m (.inr j) =
      if m ≤ 2 then j.val + 2 else if j.val = 0 then 2 else j.val + 3 :=
  rfl

/-- For `1 ≤ m` and `m ≤ 2`, `SimpleGraph.cycleStarLabeling6 m` is an edge-irregular
`(m + 3)`-labeling of `SimpleGraph.cycleStarGraph 6 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling6_small {m : ℕ} (hm₁ : 1 ≤ m) (hm₂ : m ≤ 2) :
    (cycleStarGraph 6 m).IsEdgeIrregularLabeling (m + 3) (cycleStarLabeling6 m) := by
  let c : Fin 6 → ℕ := fun i ↦ if i.val ≤ 1 then 1 else if i.val ≤ 3 then m + 3 else m + 2
  refine isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf (by decide) 2 (by omega) (by omega) c
    (fun i ↦ by simp only [cycleStarLabeling6_inl, hm₂, ↓reduceIte, c])
    (fun j ↦ by simp only [cycleStarLabeling6_inr, hm₂, ↓reduceIte]) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [c] <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp [c] at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp [c] <;> omega

/-- For `3 ≤ m`, `SimpleGraph.cycleStarLabeling6 m` is an edge-irregular `(m + 2)`-labeling of
`SimpleGraph.cycleStarGraph 6 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling6 {m : ℕ} (hm : 3 ≤ m) :
    (cycleStarGraph 6 m).IsEdgeIrregularLabeling (m + 2) (cycleStarLabeling6 m) := by
  have hm2 : ¬ m ≤ 2 := by omega
  let c : Fin 6 → ℕ :=
    fun i ↦ if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3
  refine isEdgeIrregularLabeling_cycleStarGraph_gapLeaf (by decide) 2 3 (by omega) (by omega)
    (by omega) (by omega) c (fun i ↦ by simp only [cycleStarLabeling6_inl, hm2, ↓reduceIte, c])
    (fun j ↦ by simp only [cycleStarLabeling6_inr, hm2, ↓reduceIte]) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [c] <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp [c] at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp [c] <;> split_ifs <;> omega

/-- For `1 ≤ m`, the cycle-star graph $CS_{6, m}$ has edge irregularity strength `m + 3` when
`m = 1 ∨ m = 2` and `m + 2` when `3 ≤ m`. -/
theorem edgeIrregularityStrength_cycleStarGraph_six_leaf {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 6 m).edgeIrregularityStrength =
      if m = 1 ∨ m = 2 then m + 3 else m + 2 := by
  split_ifs with hsmall
  · exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
      (isEdgeIrregularLabeling_cycleStarLabeling6_small hm (by omega))
  · exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
      (isEdgeIrregularLabeling_cycleStarLabeling6 (by omega))

/-- For `k = 6` and `1 ≤ n - k`, the cycle-star graph $CS_{k, n - k}$ has edge irregularity
strength `n - 3` when `n = 7 ∨ n = 8` and `n - 4` when `9 ≤ n`. -/
theorem edgeIrregularityStrength_cycleStarGraph_six {k n : ℕ} (hk : k = 6) (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength =
      if n = 7 ∨ n = 8 then n - 3 else n - 4 := by
  subst hk
  rw [edgeIrregularityStrength_cycleStarGraph_six_leaf hn]
  split_ifs <;> omega

/-- For `k = 6` and `1 ≤ n - k`, the indexed cycle-star graph
`SimpleGraph.cycleStarIndexedGraph k n` has edge irregularity strength `n - 3` when
`n = 7 ∨ n = 8` and `n - 4` when `9 ≤ n`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_six {k n : ℕ} (hk : k = 6)
    (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength =
      if n = 7 ∨ n = 8 then n - 3 else n - 4 := by
  rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
  exact edgeIrregularityStrength_cycleStarGraph_six hk hn

/-! ### 6. Cycle Length $k = 7$ -/

/-- Optimal vertex labeling of `SimpleGraph.cycleStarGraph 7 m`, assigning:
- for `m = 1`: cycle `(1, 2, 3, 3, 4, 5, 3)` and leaf `0 ↦ 1`;
- for `2 ≤ m ≤ 3`: cycle `(5, 1, 1, 2, 2, 3, 4)` and leaves `0 ↦ 3`, `j ↦ j.val + 4` (`1 ≤ j`);
- for `4 ≤ m`: cycle `(m + 2, 1, 1, 2, 2, 3, 3)` and leaves `0 ↦ 2`, `j ↦ j.val + 3` (`1 ≤ j`). -/
def cycleStarLabeling7 (m : ℕ) : Fin 7 ⊕ Fin m → ℕ
  | .inl i =>
    if m = 1 then
      if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val ≤ 3 then 3
      else if i.val = 4 then 4 else if i.val = 5 then 5 else 3
    else if m ≤ 3 then
      if i.val = 0 then 5 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2
      else if i.val = 5 then 3 else 4
    else
      if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3
  | .inr j =>
    if m = 1 then 1
    else if m ≤ 3 then
      if j.val = 0 then 3 else j.val + 4
    else
      if j.val = 0 then 2 else j.val + 3

/-- Definitional unfolding of `SimpleGraph.cycleStarLabeling7`. -/
theorem cycleStarLabeling7_def (m : ℕ) (x : Fin 7 ⊕ Fin m) :
    cycleStarLabeling7 m x =
      match x with
      | .inl i =>
        if m = 1 then
          if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val ≤ 3 then 3
          else if i.val = 4 then 4 else if i.val = 5 then 5 else 3
        else if m ≤ 3 then
          if i.val = 0 then 5 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2
          else if i.val = 5 then 3 else 4
        else
          if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3
      | .inr j =>
        if m = 1 then 1
        else if m ≤ 3 then
          if j.val = 0 then 3 else j.val + 4
        else
          if j.val = 0 then 2 else j.val + 3 := by
  cases x <;> rfl

@[simp, grind =]
theorem cycleStarLabeling7_inl (m : ℕ) (i : Fin 7) :
    cycleStarLabeling7 m (.inl i) =
      if m = 1 then
        if i.val = 0 then 1 else if i.val = 1 then 2 else if i.val ≤ 3 then 3
        else if i.val = 4 then 4 else if i.val = 5 then 5 else 3
      else if m ≤ 3 then
        if i.val = 0 then 5 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2
        else if i.val = 5 then 3 else 4
      else
        if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3 :=
  rfl

@[simp, grind =]
theorem cycleStarLabeling7_inr (m : ℕ) (j : Fin m) :
    cycleStarLabeling7 m (.inr j) =
      if m = 1 then 1
      else if m ≤ 3 then
        if j.val = 0 then 3 else j.val + 4
      else
        if j.val = 0 then 2 else j.val + 3 :=
  rfl

/-- `SimpleGraph.cycleStarLabeling7 1` is an edge-irregular `5`-labeling of
`SimpleGraph.cycleStarGraph 7 1`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling7_1 :
    (cycleStarGraph 7 1).IsEdgeIrregularLabeling 5 (cycleStarLabeling7 1) := by
  refine isEdgeIrregularLabeling_cycleStarGraph_shiftLeaf (by decide) 1 (by decide) (by decide)
    (fun i ↦ cycleStarLabeling7 1 (.inl i)) (fun _ ↦ rfl)
    (fun j ↦ by rw [cycleStarLabeling7_inr, show j.val = 0 by omega]; rfl) ?_ ?_ ?_
  · intro i; fin_cases i <;> decide
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp at h; omega)
  · intro i j; fin_cases i <;> fin_cases j <;> decide

/-- For `2 ≤ m` and `m ≤ 3`, `SimpleGraph.cycleStarLabeling7 m` is an edge-irregular
`(m + 3)`-labeling of `SimpleGraph.cycleStarGraph 7 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling7_mid {m : ℕ} (hm₁ : 2 ≤ m) (hm₂ : m ≤ 3) :
    (cycleStarGraph 7 m).IsEdgeIrregularLabeling (m + 3) (cycleStarLabeling7 m) := by
  have hm1 : m ≠ 1 := by omega
  let c : Fin 7 → ℕ := fun i ↦
    if i.val = 0 then 5 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2
    else if i.val = 5 then 3 else 4
  refine isEdgeIrregularLabeling_cycleStarGraph_gapLeaf (by decide) 3 4 (by omega) (by omega)
    (by omega) (by omega) c (fun i ↦ by simp only [cycleStarLabeling7_inl, hm1, hm₂, ↓reduceIte, c])
    (fun j ↦ by simp only [cycleStarLabeling7_inr, hm1, hm₂, ↓reduceIte]) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [c] <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp [c] at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp [c] <;> split_ifs <;> omega

/-- For `4 ≤ m`, `SimpleGraph.cycleStarLabeling7 m` is an edge-irregular `(m + 2)`-labeling of
`SimpleGraph.cycleStarGraph 7 m`. -/
theorem isEdgeIrregularLabeling_cycleStarLabeling7 {m : ℕ} (hm : 4 ≤ m) :
    (cycleStarGraph 7 m).IsEdgeIrregularLabeling (m + 2) (cycleStarLabeling7 m) := by
  have hm1 : m ≠ 1 := by omega
  have hm3 : ¬ m ≤ 3 := by omega
  let c : Fin 7 → ℕ :=
    fun i ↦ if i.val = 0 then m + 2 else if i.val ≤ 2 then 1 else if i.val ≤ 4 then 2 else 3
  refine isEdgeIrregularLabeling_cycleStarGraph_gapLeaf (by decide) 2 3 (by omega) (by omega)
    (by omega) (by omega) c (fun i ↦ by simp only [cycleStarLabeling7_inl, hm1, hm3, ↓reduceIte, c])
    (fun j ↦ by simp only [cycleStarLabeling7_inr, hm1, hm3, ↓reduceIte]) ?_ ?_ ?_
  · intro i; fin_cases i <;> dsimp [c] <;> omega
  · intro i₁ i₂ h; fin_cases i₁ <;> fin_cases i₂ <;> first | rfl | (dsimp [c] at h; omega)
  · intro i j; have hj := j.isLt; fin_cases i <;> dsimp [c] <;> split_ifs <;> omega

/-- For `1 ≤ m`, the cycle-star graph $CS_{7, m}$ has edge irregularity strength `5` when `m = 1`,
`m + 3` when `m = 2 ∨ m = 3`, and `m + 2` when `4 ≤ m`. -/
theorem edgeIrregularityStrength_cycleStarGraph_seven_leaf {m : ℕ} (hm : 1 ≤ m) :
    (cycleStarGraph 7 m).edgeIrregularityStrength =
      if m = 1 then 5 else if m = 2 ∨ m = 3 then m + 3 else m + 2 := by
  split_ifs with hm1 hmid
  · subst hm1
    exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by decide)
      isEdgeIrregularLabeling_cycleStarLabeling7_1
  · exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
      (isEdgeIrregularLabeling_cycleStarLabeling7_mid (by omega) (by omega))
  · exact edgeIrregularityStrength_cycleStarGraph_eq_of_labeling (by decide) (by omega)
      (isEdgeIrregularLabeling_cycleStarLabeling7 (by omega))

/-- For `k = 7` and `1 ≤ n - k`, the cycle-star graph $CS_{k, n - k}$ has edge irregularity
strength `n - 3` when `n = 8`, `n - 4` when `n = 9 ∨ n = 10`, and `n - 5` when `11 ≤ n`. -/
theorem edgeIrregularityStrength_cycleStarGraph_seven {k n : ℕ} (hk : k = 7) (hn : 1 ≤ n - k) :
    (cycleStarGraph k (n - k)).edgeIrregularityStrength =
      if n = 8 then n - 3 else if n = 9 ∨ n = 10 then n - 4 else n - 5 := by
  subst hk
  rw [edgeIrregularityStrength_cycleStarGraph_seven_leaf hn]
  split_ifs <;> omega

/-- For `k = 7` and `1 ≤ n - k`, the indexed cycle-star graph
`SimpleGraph.cycleStarIndexedGraph k n` has edge irregularity strength `n - 3` when `n = 8`,
`n - 4` when `n = 9 ∨ n = 10`, and `n - 5` when `11 ≤ n`. -/
theorem edgeIrregularityStrength_cycleStarIndexedGraph_seven {k n : ℕ} (hk : k = 7)
    (hn : 1 ≤ n - k) :
    (cycleStarIndexedGraph k n).edgeIrregularityStrength =
      if n = 8 then n - 3 else if n = 9 ∨ n = 10 then n - 4 else n - 5 := by
  rw [(cycleStarIndexedIso (by omega) (by omega)).edgeIrregularityStrength_eq]
  exact edgeIrregularityStrength_cycleStarGraph_seven hk hn

/-! ### 7. Concrete Evaluations -/

/-- The cycle-star graph $CS_{3, 1}$ has edge irregularity strength `3`. -/
theorem edgeIrregularityStrength_cycleStarGraph_3_1 :
    (cycleStarGraph 3 1).edgeIrregularityStrength = 3 := by
  rw [edgeIrregularityStrength_cycleStarGraph_three_leaf (by decide)]

/-- The cycle-star graph $CS_{3, 4}$ has edge irregularity strength `6`. -/
theorem edgeIrregularityStrength_cycleStarGraph_3_4 :
    (cycleStarGraph 3 4).edgeIrregularityStrength = 6 := by
  rw [edgeIrregularityStrength_cycleStarGraph_three_leaf (by decide)]

/-- The cycle-star graph $CS_{4, 1}$ has edge irregularity strength `3`. -/
theorem edgeIrregularityStrength_cycleStarGraph_4_1 :
    (cycleStarGraph 4 1).edgeIrregularityStrength = 3 := by
  rw [edgeIrregularityStrength_cycleStarGraph_four_leaf (by decide)]

/-- The cycle-star graph $CS_{4, 3}$ has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_cycleStarGraph_4_3 :
    (cycleStarGraph 4 3).edgeIrregularityStrength = 5 := by
  rw [edgeIrregularityStrength_cycleStarGraph_four_leaf (by decide)]

/-- The cycle-star graph $CS_{5, 1}$ has edge irregularity strength `4`. -/
theorem edgeIrregularityStrength_cycleStarGraph_5_1 :
    (cycleStarGraph 5 1).edgeIrregularityStrength = 4 := by
  rw [edgeIrregularityStrength_cycleStarGraph_five_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{5, 2}$ has edge irregularity strength `4`. -/
theorem edgeIrregularityStrength_cycleStarGraph_5_2 :
    (cycleStarGraph 5 2).edgeIrregularityStrength = 4 := by
  rw [edgeIrregularityStrength_cycleStarGraph_five_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{6, 1}$ has edge irregularity strength `4`. -/
theorem edgeIrregularityStrength_cycleStarGraph_6_1 :
    (cycleStarGraph 6 1).edgeIrregularityStrength = 4 := by
  rw [edgeIrregularityStrength_cycleStarGraph_six_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{6, 2}$ has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_cycleStarGraph_6_2 :
    (cycleStarGraph 6 2).edgeIrregularityStrength = 5 := by
  rw [edgeIrregularityStrength_cycleStarGraph_six_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{6, 3}$ has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_cycleStarGraph_6_3 :
    (cycleStarGraph 6 3).edgeIrregularityStrength = 5 := by
  rw [edgeIrregularityStrength_cycleStarGraph_six_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{7, 1}$ has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_cycleStarGraph_7_1 :
    (cycleStarGraph 7 1).edgeIrregularityStrength = 5 := by
  rw [edgeIrregularityStrength_cycleStarGraph_seven_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{7, 2}$ has edge irregularity strength `5`. -/
theorem edgeIrregularityStrength_cycleStarGraph_7_2 :
    (cycleStarGraph 7 2).edgeIrregularityStrength = 5 := by
  rw [edgeIrregularityStrength_cycleStarGraph_seven_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{7, 3}$ has edge irregularity strength `6`. -/
theorem edgeIrregularityStrength_cycleStarGraph_7_3 :
    (cycleStarGraph 7 3).edgeIrregularityStrength = 6 := by
  rw [edgeIrregularityStrength_cycleStarGraph_seven_leaf (by decide)]; decide

/-- The cycle-star graph $CS_{7, 4}$ has edge irregularity strength `6`. -/
theorem edgeIrregularityStrength_cycleStarGraph_7_4 :
    (cycleStarGraph 7 4).edgeIrregularityStrength = 6 := by
  rw [edgeIrregularityStrength_cycleStarGraph_seven_leaf (by decide)]; decide

end Papers.arxiv_2405_12263

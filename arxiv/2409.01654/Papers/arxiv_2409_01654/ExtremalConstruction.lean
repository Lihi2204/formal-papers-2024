module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2409_01654.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal Construction $\mathcal{H}_{k,r}(\alpha, m)$ and Lower Bounds for `arXiv:2409.01654`

Formalizes $\mathcal{H}_{k,r}(\alpha, m)$ from Xizhi Liu, Jie Ma, Tianhen Wang, and Tianming Zhu,
*Uniquely colorable hypergraphs* (`arXiv:2409.01654`), its two non-equivalent $k$-colorings
$\psi_1, \psi_2$, exact positive $i$-degree and codegree evaluations, threshold lower bounds,
optimality witnesses, and Conjecture 4.3 in Lean with standard Lean
axioms.

## Main declarations

- Construction & colorings: `ExtremalVertex`, `card_extremalVertex*`, `extremalPartL`,
  `extremalPartR`, `extremalU₁`, `extremalU₂`, `extremalColoring₁`, `extremalColoring₂`,
  `extremalHypergraph`, `mem_extremalHypergraph_edges_iff`, `extremalColoring₁_isHom`,
  `extremalColoring₂_isHom`, `extremalHypergraph_isKPartite`,
  `extremalHypergraph_hasNoIsolatedVertices`, `not_isUniquelyKColorable_extremalHypergraph`.
- Degree & threshold bounds: `minPosDegree_extremalHypergraph_one`,
  `minPosCodegree_extremalHypergraph_one`, `minPosCodegree_extremalHypergraph_three`,
  `minPosDegree_extremalHypergraph_three_three_two`, `div_k_add_two_le_phiCodegree`,
  `div_three_k_sub_two_le_phiCodegree`, `max_le_phiCodegree`, `extremalSimpleGraph`,
  `bollobas_extremal_witness`, `bollobas_threshold_optimal`, `main_extremal_witness_*`,
  `main_threshold_optimal_*`, `choose_mul_pow_le_phiIDegree`,
  `one_div_eighteen_le_phiIDegree_three_three_one`, `extremalIDegreeRatioSet`,
  `sSup_extremalIDegreeRatioSet_le_phiIDegree`, `PosIDegreeConjecture`, `posIDegreeConjecture_iff*`.

## Source correspondence (`main.tex`)

- Lines `181–190`: `bollobas_extremal_witness`,
  `bollobas_threshold_optimal`.
- Lines `202–229`: `div_k_add_two_le_phiCodegree`,
  `div_three_k_sub_two_le_phiCodegree`, `max_le_phiCodegree`, `main_extremal_witness_*`,
  `main_threshold_optimal_*`.
- Lines `239–264`: `ExtremalVertex`, `extremalHypergraph`, `extremalColoring₁`,
  `extremalColoring₂`, `not_isUniquelyKColorable_extremalHypergraph`.
- Lines `371–384`, `3212–3229`:
  `minPosDegree_extremalHypergraph_one`, `choose_mul_pow_le_phiIDegree`.
- Lines `3265–3273`: `extremalIDegreeRatioSet`,
  `sSup_extremalIDegreeRatioSet_le_phiIDegree`, `PosIDegreeConjecture`.
- Lines `3278–3408`:
  `minPosDegree_extremalHypergraph_three_three_two`,
  `one_div_eighteen_le_phiIDegree_three_three_one`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Vertex type, partition classes, slices $U_1, U_2$, and $\mathcal{H}_{k,r}(\alpha, m)$ -/

section Construction

/-- Vertex type of $\mathcal{H}_{k,r}(\alpha, m)$: $k - 2$ parts of size $\lfloor \alpha m
\rfloor$ on the left and four parts $V_{k-1,1}, V_{k-1,2}, V_{k,1}, V_{k,2}$ of size $m$ on the
right. -/
abbrev ExtremalVertex (k : ℕ) (α : ℝ) (m : ℕ) : Type :=
  (Fin (k - 2) × Fin ⌊α * (m : ℝ)⌋₊) ⊕ (Fin 2 × Fin 2 × Fin m)

/-- Exact vertex count $v(\mathcal{H}_{k,r}(\alpha, m)) = (k - 2)\lfloor \alpha m \rfloor + 4m$. -/
theorem card_extremalVertex (k : ℕ) (α : ℝ) (m : ℕ) :
    Fintype.card (ExtremalVertex k α m) = (k - 2) * ⌊α * (m : ℝ)⌋₊ + 4 * m := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]
  ring

private lemma nat_floor_natCast_mul (a m : ℕ) : ⌊(a : ℝ) * (m : ℝ)⌋₊ = a * m := by
  rw [← Nat.cast_mul, Nat.floor_natCast]

private lemma one_le_nat_floor_mul {α : ℝ} {m : ℕ} (hα : 1 ≤ α) (hm : 1 ≤ m) :
    1 ≤ ⌊α * (m : ℝ)⌋₊ := by
  rw [Nat.one_le_floor_iff]; have hm' : (1 : ℝ) ≤ (m : ℝ) := (by exact_mod_cast hm); nlinarith

/-- Vertex count of $\mathcal{H}_{k,r}(a, m)$ for natural parameter $a$. -/
theorem card_extremalVertex_nat (k a m : ℕ) :
    Fintype.card (ExtremalVertex k (a : ℝ) m) = (k - 2) * (a * m) + 4 * m := by
  rw [card_extremalVertex, nat_floor_natCast_mul]

/-- Vertex count $v(\mathcal{H}_{k,r}(1, m)) = (k + 2) m$ for $2 \le k$. -/
theorem card_extremalVertex_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Fintype.card (ExtremalVertex k 1 m) = (k + 2) * m := by
  rw [show (1 : ℝ) = ((1 : ℕ) : ℝ) by norm_num, card_extremalVertex_nat, one_mul, ← Nat.add_mul]
  congr 1; omega

/-- Vertex count $v(\mathcal{H}_{k,r}(3, m)) = (3k - 2) m$ for $2 \le k$. -/
theorem card_extremalVertex_three {k : ℕ} (hk : 2 ≤ k) (m : ℕ) :
    Fintype.card (ExtremalVertex k 3 m) = (3 * k - 2) * m := by
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, card_extremalVertex_nat,
    show (k - 2) * (3 * m) + 4 * m = (3 * (k - 2) + 4) * m by ring,
    show 3 * (k - 2) + 4 = 3 * k - 2 by omega]

/-- Vertex count $v(\mathcal{H}_{3,3}(2, m)) = 6m$. -/
theorem card_extremalVertex_three_two (m : ℕ) : Fintype.card (ExtremalVertex 3 2 m) = 6 * m := by
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, card_extremalVertex_nat]; omega

/-- Left partition class $V_{i+1}$ for $i : \mathrm{Fin}\,(k - 2)$. -/
noncomputable def extremalPartL (k : ℕ) (α : ℝ) (m : ℕ) (i : Fin (k - 2)) :
    Finset (ExtremalVertex k α m) :=
  Finset.univ.map ⟨fun a ↦ Sum.inl (i, a), fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2⟩

/-- Definitional unfolding of `extremalPartL`. -/
lemma extremalPartL_def (k : ℕ) (α : ℝ) (m : ℕ) (i : Fin (k - 2)) :
    extremalPartL k α m i = Finset.univ.map ⟨fun a ↦ Sum.inl (i, a),
      fun _ _ h ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).2⟩ := by rfl

/-- Membership characterization of `extremalPartL`. -/
lemma mem_extremalPartL_iff {k : ℕ} {α : ℝ} {m : ℕ} {i : Fin (k - 2)} {v : ExtremalVertex k α m} :
    v ∈ extremalPartL k α m i ↔ ∃ a, v = Sum.inl (i, a) := by
  rw [extremalPartL_def, mem_map]
  exact ⟨fun ⟨a, _, h⟩ ↦ ⟨a, h.symm⟩, fun ⟨a, h⟩ ↦ ⟨a, mem_univ _, h.symm⟩⟩

/-- Membership in `extremalPartL` for a left vertex. -/
@[simp] lemma inl_mem_extremalPartL_iff {k : ℕ} {α : ℝ} {m : ℕ} {i j : Fin (k - 2)}
    {a : Fin ⌊α * (m : ℝ)⌋₊} :
    (Sum.inl (j, a) : ExtremalVertex k α m) ∈ extremalPartL k α m i ↔ j = i := by
  rw [mem_extremalPartL_iff]
  exact ⟨fun ⟨_, h⟩ ↦ (Prod.ext_iff.mp (Sum.inl.inj h)).1, fun h ↦ ⟨a, by rw [h]⟩⟩

/-- No right vertex belongs to `extremalPartL`. -/
@[simp] lemma inr_notMem_extremalPartL {k : ℕ} {α : ℝ} {m : ℕ} {i : Fin (k - 2)}
    {x : Fin 2 × Fin 2 × Fin m} : (Sum.inr x : ExtremalVertex k α m) ∉ extremalPartL k α m i := by
  rw [mem_extremalPartL_iff]; rintro ⟨_, h⟩; cases h

/-- Cardinality of `extremalPartL`. -/
@[simp] lemma card_extremalPartL (k : ℕ) (α : ℝ) (m : ℕ) (i : Fin (k - 2)) :
    #(extremalPartL k α m i) = ⌊α * (m : ℝ)⌋₊ := by
  rw [extremalPartL_def, card_map, card_univ, Fintype.card_fin]

/-- Right partition classes $V_{k-1,1}, V_{k-1,2}, V_{k,1}, V_{k,2}$, indexed by
$b, s : \mathrm{Fin}\,2$. -/
noncomputable def extremalPartR (k : ℕ) (α : ℝ) (m : ℕ) (b s : Fin 2) :
    Finset (ExtremalVertex k α m) :=
  Finset.univ.map ⟨fun c ↦ Sum.inr (b, s, c),
    fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp (Sum.inr.inj h)).2).2⟩

/-- Definitional unfolding of `extremalPartR`. -/
lemma extremalPartR_def (k : ℕ) (α : ℝ) (m : ℕ) (b s : Fin 2) :
    extremalPartR k α m b s = Finset.univ.map ⟨fun c ↦ Sum.inr (b, s, c),
      fun _ _ h ↦ (Prod.ext_iff.mp (Prod.ext_iff.mp (Sum.inr.inj h)).2).2⟩ := by rfl

/-- Membership characterization of `extremalPartR`. -/
lemma mem_extremalPartR_iff {k : ℕ} {α : ℝ} {m : ℕ} {b s : Fin 2} {v : ExtremalVertex k α m} :
    v ∈ extremalPartR k α m b s ↔ ∃ c, v = Sum.inr (b, s, c) := by
  rw [extremalPartR_def, mem_map]
  exact ⟨fun ⟨c, _, h⟩ ↦ ⟨c, h.symm⟩, fun ⟨c, h⟩ ↦ ⟨c, mem_univ _, h.symm⟩⟩

/-- Membership in `extremalPartR` for a right vertex. -/
@[simp] lemma inr_mem_extremalPartR_iff {k : ℕ} {α : ℝ} {m : ℕ} {b b' s s' : Fin 2} {c : Fin m} :
    (Sum.inr (b', s', c) : ExtremalVertex k α m) ∈ extremalPartR k α m b s ↔ b' = b ∧ s' = s := by
  rw [mem_extremalPartR_iff]; refine ⟨fun ⟨_, h⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨c, by rw [h1, h2]⟩⟩
  have h1 := Prod.ext_iff.mp (Sum.inr.inj h); exact ⟨h1.1, (Prod.ext_iff.mp h1.2).1⟩

/-- No left vertex belongs to `extremalPartR`. -/
@[simp] lemma inl_notMem_extremalPartR {k : ℕ} {α : ℝ} {m : ℕ} {b s : Fin 2}
    {x : Fin (k - 2) × Fin ⌊α * (m : ℝ)⌋₊} :
    (Sum.inl x : ExtremalVertex k α m) ∉ extremalPartR k α m b s := by
  rw [mem_extremalPartR_iff]; rintro ⟨_, h⟩; cases h

/-- Cardinality of `extremalPartR`. -/
@[simp] lemma card_extremalPartR (k : ℕ) (α : ℝ) (m : ℕ) (b s : Fin 2) :
    #(extremalPartR k α m b s) = m := by
  rw [extremalPartR_def, card_map, card_univ, Fintype.card_fin]

/-- Vertex subset $U_1 = V \setminus (V_{k-1,2} \cup V_{k,2})$. -/
noncomputable def extremalU₁ (k : ℕ) (α : ℝ) (m : ℕ) : Finset (ExtremalVertex k α m) :=
  Finset.univ \ (extremalPartR k α m 0 1 ∪ extremalPartR k α m 1 1)

/-- Definitional unfolding of `extremalU₁`. -/
lemma extremalU₁_def (k : ℕ) (α : ℝ) (m : ℕ) :
    extremalU₁ k α m = Finset.univ \ (extremalPartR k α m 0 1 ∪ extremalPartR k α m 1 1) := by rfl

/-- Vertex subset $U_2 = V \setminus (V_{k-1,1} \cup V_{k,1})$. -/
noncomputable def extremalU₂ (k : ℕ) (α : ℝ) (m : ℕ) : Finset (ExtremalVertex k α m) :=
  Finset.univ \ (extremalPartR k α m 0 0 ∪ extremalPartR k α m 1 0)

/-- Definitional unfolding of `extremalU₂`. -/
lemma extremalU₂_def (k : ℕ) (α : ℝ) (m : ℕ) :
    extremalU₂ k α m = Finset.univ \ (extremalPartR k α m 0 0 ∪ extremalPartR k α m 1 0) := by rfl

/-- Every left vertex belongs to `extremalU₁`. -/
@[simp] lemma inl_mem_extremalU₁ {k : ℕ} {α : ℝ} {m : ℕ} {x : Fin (k - 2) × Fin ⌊α * (m : ℝ)⌋₊} :
    (Sum.inl x : ExtremalVertex k α m) ∈ extremalU₁ k α m := by simp [extremalU₁_def]

/-- A right vertex belongs to `extremalU₁` iff its copy index is `0`. -/
@[simp] lemma inr_mem_extremalU₁_iff {k : ℕ} {α : ℝ} {m : ℕ} {b s : Fin 2} {c : Fin m} :
    (Sum.inr (b, s, c) : ExtremalVertex k α m) ∈ extremalU₁ k α m ↔ s = 0 := by
  rw [extremalU₁_def, mem_sdiff, mem_union, inr_mem_extremalPartR_iff, inr_mem_extremalPartR_iff]
  fin_cases b <;> fin_cases s <;> simp

/-- Every left vertex belongs to `extremalU₂`. -/
@[simp] lemma inl_mem_extremalU₂ {k : ℕ} {α : ℝ} {m : ℕ} {x : Fin (k - 2) × Fin ⌊α * (m : ℝ)⌋₊} :
    (Sum.inl x : ExtremalVertex k α m) ∈ extremalU₂ k α m := by simp [extremalU₂_def]

/-- A right vertex belongs to `extremalU₂` iff its copy index is `1`. -/
@[simp] lemma inr_mem_extremalU₂_iff {k : ℕ} {α : ℝ} {m : ℕ} {b s : Fin 2} {c : Fin m} :
    (Sum.inr (b, s, c) : ExtremalVertex k α m) ∈ extremalU₂ k α m ↔ s = 1 := by
  rw [extremalU₂_def, mem_sdiff, mem_union, inr_mem_extremalPartR_iff, inr_mem_extremalPartR_iff]
  fin_cases b <;> fin_cases s <;> simp

private lemma card_sdiff_two_parts (k : ℕ) (α : ℝ) (m : ℕ) (s : Fin 2) :
    #(Finset.univ \ (extremalPartR k α m 0 s ∪ extremalPartR k α m 1 s)) =
      (k - 2) * ⌊α * (m : ℝ)⌋₊ + 2 * m := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, card_extremalVertex]
  have hdisj : Disjoint (extremalPartR k α m 0 s) (extremalPartR k α m 1 s) := by
    rw [disjoint_left]; rintro (x | ⟨b, s', c⟩) hx h'
    · exact inl_notMem_extremalPartR hx
    · exact absurd ((inr_mem_extremalPartR_iff.mp hx).1.symm.trans
        (inr_mem_extremalPartR_iff.mp h').1) (by decide)
  rw [card_union_of_disjoint hdisj, card_extremalPartR, card_extremalPartR]; omega

/-- Cardinality of `extremalU₁`. -/
theorem card_extremalU₁ (k : ℕ) (α : ℝ) (m : ℕ) :
    #(extremalU₁ k α m) = (k - 2) * ⌊α * (m : ℝ)⌋₊ + 2 * m := card_sdiff_two_parts k α m 1

/-- Cardinality of `extremalU₂`. -/
theorem card_extremalU₂ (k : ℕ) (α : ℝ) (m : ℕ) :
    #(extremalU₂ k α m) = (k - 2) * ⌊α * (m : ℝ)⌋₊ + 2 * m := card_sdiff_two_parts k α m 0

/-- First canonical $k$-coloring $\psi_1$ of $\mathcal{H}_{k,r}(\alpha, m)$. -/
def extremalColoring₁ {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} : ExtremalVertex k α m → Fin k :=
  Sum.elim (fun p ↦ ⟨p.1.1, by omega⟩)
    (fun p ↦ if p.1 = 0 then ⟨k - 2, by omega⟩ else ⟨k - 1, by omega⟩)

/-- Second canonical $k$-coloring $\psi_2$ of $\mathcal{H}_{k,r}(\alpha, m)$, swapping colors on
the second copy. -/
def extremalColoring₂ {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} : ExtremalVertex k α m → Fin k :=
  Sum.elim (fun p ↦ ⟨p.1.1, by omega⟩)
    (fun p ↦ if p.1 = p.2.1 then ⟨k - 2, by omega⟩ else ⟨k - 1, by omega⟩)

/-- Evaluation of `extremalColoring₁` on a left vertex. -/
@[simp] lemma extremalColoring₁_inl {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ}
    (i : Fin (k - 2)) (a : Fin ⌊α * (m : ℝ)⌋₊) :
    extremalColoring₁ hk (Sum.inl (i, a) : ExtremalVertex k α m) = ⟨i.1, by omega⟩ := by rfl

/-- Evaluation of `extremalColoring₁` on a right vertex. -/
@[simp] lemma extremalColoring₁_inr {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} (b s : Fin 2) (c : Fin m) :
    extremalColoring₁ hk (Sum.inr (b, s, c) : ExtremalVertex k α m) =
      if b = 0 then ⟨k - 2, by omega⟩ else ⟨k - 1, by omega⟩ := by rfl

/-- Evaluation of `extremalColoring₂` on a left vertex. -/
@[simp] lemma extremalColoring₂_inl {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ}
    (i : Fin (k - 2)) (a : Fin ⌊α * (m : ℝ)⌋₊) :
    extremalColoring₂ hk (Sum.inl (i, a) : ExtremalVertex k α m) = ⟨i.1, by omega⟩ := by rfl

/-- Evaluation of `extremalColoring₂` on a right vertex. -/
@[simp] lemma extremalColoring₂_inr {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} (b s : Fin 2) (c : Fin m) :
    extremalColoring₂ hk (Sum.inr (b, s, c) : ExtremalVertex k α m) =
      if b = s then ⟨k - 2, by omega⟩ else ⟨k - 1, by omega⟩ := by rfl

/-- On $U_1$, $\psi_2$ agrees pointwise with $\psi_1$. -/
lemma extremalColoring₂_eq_of_mem_extremalU₁ {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ}
    {v : ExtremalVertex k α m} (hv : v ∈ extremalU₁ k α m) :
    extremalColoring₂ hk v = extremalColoring₁ hk v := by
  rcases v with _ | ⟨_, _, _⟩ <;> [rfl; (rw [inr_mem_extremalU₁_iff.mp hv]; simp)]

/-- On $U_2$, $\psi_2$ equals $\psi_1$ composed with swapping colors $k - 2$ and $k - 1$. -/
lemma extremalColoring₂_eq_swap_of_mem_extremalU₂ {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ}
    {v : ExtremalVertex k α m} (hv : v ∈ extremalU₂ k α m) :
    extremalColoring₂ hk v =
      Equiv.swap ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (extremalColoring₁ hk v) := by
  rcases v with ⟨_, _⟩ | ⟨b, _, _⟩
  · simp only [extremalColoring₂_inl, extremalColoring₁_inl]; rw [Equiv.swap_apply_of_ne_of_ne] <;>
      · intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  · rw [inr_mem_extremalU₂_iff.mp hv]
    fin_cases b <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]

private lemma card_filter_extremalU_aux {k : ℕ} (hk : 2 ≤ k) (α : ℝ) (m : ℕ) (s : Fin 2)
    (U : Finset (ExtremalVertex k α m)) (hU_inl : ∀ x, Sum.inl x ∈ U)
    (hU_inr : ∀ b s' c, Sum.inr (b, s', c) ∈ U ↔ s' = s) (c : Fin k) :
    #(U.filter (fun v ↦ extremalColoring₁ hk v = c)) =
      if c.1 < k - 2 then ⌊α * (m : ℝ)⌋₊ else m := by
  split_ifs with hc
  · rw [show U.filter (fun v ↦ extremalColoring₁ hk v = c) = extremalPartL k α m ⟨c.1, hc⟩ from by
      ext (⟨i, a⟩ | ⟨b, s', d⟩)
      · simp [hU_inl, Fin.ext_iff]
      · simp only [mem_filter, hU_inr, extremalColoring₁_inr, inr_notMem_extremalPartL,
          iff_false, not_and]
        intro _; split_ifs <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega,
      card_extremalPartL]
  · let b₀ : Fin 2 := if c.1 = k - 2 then 0 else 1
    rw [show U.filter (fun v ↦ extremalColoring₁ hk v = c) = extremalPartR k α m b₀ s from by
      ext (⟨i, a⟩ | ⟨b, s', d⟩)
      · simp only [mem_filter, hU_inl, extremalColoring₁_inl, true_and, inl_notMem_extremalPartR,
          iff_false]; intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
      · simp only [mem_filter, hU_inr, extremalColoring₁_inr, inr_mem_extremalPartR_iff]
        fin_cases b <;> dsimp [b₀] <;> split_ifs with hc2 <;>
          simp [Fin.ext_iff] <;> omega, card_extremalPartR]

/-- Fiber size of $U_1$ under $\psi_1$ for each color $c : \mathrm{Fin}\,k$. -/
theorem card_filter_extremalU₁_extremalColoring₁ {k : ℕ} (hk : 2 ≤ k) (α : ℝ) (m : ℕ) (c : Fin k) :
    #((extremalU₁ k α m).filter (fun v ↦ extremalColoring₁ hk v = c)) =
      if c.1 < k - 2 then ⌊α * (m : ℝ)⌋₊ else m :=
  card_filter_extremalU_aux hk α m 0 (extremalU₁ k α m) (fun _ ↦ inl_mem_extremalU₁)
    (fun _ _ _ ↦ inr_mem_extremalU₁_iff) c

/-- Fiber size of $U_2$ under $\psi_1$ for each color $c : \mathrm{Fin}\,k$. -/
theorem card_filter_extremalU₂_extremalColoring₁ {k : ℕ} (hk : 2 ≤ k) (α : ℝ) (m : ℕ) (c : Fin k) :
    #((extremalU₂ k α m).filter (fun v ↦ extremalColoring₁ hk v = c)) =
      if c.1 < k - 2 then ⌊α * (m : ℝ)⌋₊ else m :=
  card_filter_extremalU_aux hk α m 1 (extremalU₂ k α m) (fun _ ↦ inl_mem_extremalU₂)
    (fun _ _ _ ↦ inr_mem_extremalU₂_iff) c

/-- For $\alpha = 1$, every color class of $\psi_1$ in $U_1$ has exact size $m$. -/
theorem card_filter_extremalU₁_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (c : Fin k) :
    #((extremalU₁ k 1 m).filter (fun v ↦ extremalColoring₁ hk v = c)) = m := by
  rw [card_filter_extremalU₁_extremalColoring₁, show (1 : ℝ) * (m : ℝ) = ((m : ℕ) : ℝ) by ring,
    Nat.floor_natCast, ite_self]

/-- For $\alpha = 1$, every color class of $\psi_1$ in $U_2$ has exact size $m$. -/
theorem card_filter_extremalU₂_one {k : ℕ} (hk : 2 ≤ k) (m : ℕ) (c : Fin k) :
    #((extremalU₂ k 1 m).filter (fun v ↦ extremalColoring₁ hk v = c)) = m := by
  rw [card_filter_extremalU₂_extremalColoring₁, show (1 : ℝ) * (m : ℝ) = ((m : ℕ) : ℝ) by ring,
    Nat.floor_natCast, ite_self]

/-- The extremal $r$-uniform hypergraph $\mathcal{H}_{k,r}(\alpha, m)$. -/
noncomputable def extremalHypergraph (k r : ℕ) (α : ℝ) (m : ℕ) :
    UniformHypergraph r (ExtremalVertex k α m) where
  edges := (Finset.univ.powersetCard r).filter fun e ↦
    (e ⊆ extremalU₁ k α m ∧ (∀ i : Fin (k - 2), #(e ∩ extremalPartL k α m i) ≤ 1) ∧
      #(e ∩ extremalPartR k α m 0 0) ≤ 1 ∧ #(e ∩ extremalPartR k α m 1 0) ≤ 1) ∨
    (e ⊆ extremalU₂ k α m ∧ (∀ i : Fin (k - 2), #(e ∩ extremalPartL k α m i) ≤ 1) ∧
      #(e ∩ extremalPartR k α m 0 1) ≤ 1 ∧ #(e ∩ extremalPartR k α m 1 1) ≤ 1)
  edge_card _e he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `(extremalHypergraph k r α m).edges`. -/
lemma extremalHypergraph_edges_def (k r : ℕ) (α : ℝ) (m : ℕ) :
    (extremalHypergraph k r α m).edges = (Finset.univ.powersetCard r).filter fun e ↦
      (e ⊆ extremalU₁ k α m ∧ (∀ i : Fin (k - 2), #(e ∩ extremalPartL k α m i) ≤ 1) ∧
        #(e ∩ extremalPartR k α m 0 0) ≤ 1 ∧ #(e ∩ extremalPartR k α m 1 0) ≤ 1) ∨
      (e ⊆ extremalU₂ k α m ∧ (∀ i : Fin (k - 2), #(e ∩ extremalPartL k α m i) ≤ 1) ∧
        #(e ∩ extremalPartR k α m 0 1) ≤ 1 ∧ #(e ∩ extremalPartR k α m 1 1) ≤ 1) := by rfl

private lemma injOn_extremalColoring₁_iff_card_inter_le_one {k : ℕ} (hk : 2 ≤ k)
    {α : ℝ} {m : ℕ} (s : Fin 2) {e : Finset (ExtremalVertex k α m)}
    (hs : ∀ v ∈ e, match v with | Sum.inl _ => True | Sum.inr (_, s', _) => s' = s) :
    Set.InjOn (extremalColoring₁ hk) (e : Set (ExtremalVertex k α m)) ↔
      (∀ i : Fin (k - 2), #(e ∩ extremalPartL k α m i) ≤ 1) ∧
        #(e ∩ extremalPartR k α m 0 s) ≤ 1 ∧ #(e ∩ extremalPartR k α m 1 s) ≤ 1 := by
  constructor
  · intro hinj
    refine ⟨fun i ↦ card_le_one.mpr fun x hx y hy ↦ ?_,
      card_le_one.mpr fun x hx y hy ↦ ?_, card_le_one.mpr fun x hx y hy ↦ ?_⟩ <;>
      [(rcases mem_extremalPartL_iff.mp (mem_inter.mp hx).2 with ⟨_, rfl⟩;
        rcases mem_extremalPartL_iff.mp (mem_inter.mp hy).2 with ⟨_, rfl⟩);
       (rcases mem_extremalPartR_iff.mp (mem_inter.mp hx).2 with ⟨_, rfl⟩;
        rcases mem_extremalPartR_iff.mp (mem_inter.mp hy).2 with ⟨_, rfl⟩);
       (rcases mem_extremalPartR_iff.mp (mem_inter.mp hx).2 with ⟨_, rfl⟩;
        rcases mem_extremalPartR_iff.mp (mem_inter.mp hy).2 with ⟨_, rfl⟩)] <;>
      exact hinj (mem_inter.mp hx).1 (mem_inter.mp hy).1 rfl
  · rintro ⟨hL, hR0, hR1⟩ x hx y hy hEq
    rcases x with ⟨i₁, _⟩ | ⟨b₁, s₁, _⟩ <;> rcases y with ⟨i₂, _⟩ | ⟨b₂, s₂, _⟩
    · have hi : i₁ = i₂ := Fin.ext (by simpa [extremalColoring₁_inl] using congrArg Fin.val hEq)
      subst hi; exact card_le_one.mp (hL i₁) _
        (mem_inter.mpr ⟨hx, inl_mem_extremalPartL_iff.mpr rfl⟩)
        _ (mem_inter.mpr ⟨hy, inl_mem_extremalPartL_iff.mpr rfl⟩)
    · exfalso; simp only [extremalColoring₁_inl, extremalColoring₁_inr] at hEq
      split_ifs at hEq <;> have hv := congrArg Fin.val hEq <;> dsimp at hv <;> omega
    · exfalso; simp only [extremalColoring₁_inl, extremalColoring₁_inr] at hEq
      split_ifs at hEq <;> have hv := congrArg Fin.val hEq <;> dsimp at hv <;> omega
    · have hs₁ : s₁ = s := hs _ hx; have hs₂ : s₂ = s := hs _ hy; subst hs₁ hs₂
      fin_cases b₁ <;> fin_cases b₂ <;>
        [exact card_le_one.mp hR0 _ (mem_inter.mpr ⟨hx, inr_mem_extremalPartR_iff.mpr ⟨rfl, rfl⟩⟩)
          _ (mem_inter.mpr ⟨hy, inr_mem_extremalPartR_iff.mpr ⟨rfl, rfl⟩⟩);
         (exfalso; have hv := congrArg Fin.val hEq; simp at hv; omega);
         (exfalso; have hv := congrArg Fin.val hEq; simp at hv; omega);
         exact card_le_one.mp hR1 _ (mem_inter.mpr ⟨hx, inr_mem_extremalPartR_iff.mpr ⟨rfl, rfl⟩⟩)
          _ (mem_inter.mpr ⟨hy, inr_mem_extremalPartR_iff.mpr ⟨rfl, rfl⟩⟩)]

/-- Characterization of edges of $\mathcal{H}_{k,r}(\alpha, m)$ ($2 \le k$): an $r$-subset $e$
lies in $U_1$ or $U_2$ and is injective under $\psi_1$. -/
theorem mem_extremalHypergraph_edges_iff {k r : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ}
    {e : Finset (ExtremalVertex k α m)} :
    e ∈ (extremalHypergraph k r α m).edges ↔
      #e = r ∧ ((e ⊆ extremalU₁ k α m ∧
          Set.InjOn (extremalColoring₁ hk) (e : Set (ExtremalVertex k α m))) ∨
         (e ⊆ extremalU₂ k α m ∧
          Set.InjOn (extremalColoring₁ hk) (e : Set (ExtremalVertex k α m)))) := by
  rw [extremalHypergraph_edges_def, mem_filter, mem_powersetCard]; simp only [subset_univ, true_and]
  refine and_congr_right fun _ ↦ or_congr ?_ ?_
  · refine and_congr_right fun heU₁ ↦ (injOn_extremalColoring₁_iff_card_inter_le_one hk 0 ?_).symm
    intro v hv; rcases v with _ | ⟨_, _, _⟩ <;> [trivial; exact inr_mem_extremalU₁_iff.mp (heU₁ hv)]
  · refine and_congr_right fun heU₂ ↦ (injOn_extremalColoring₁_iff_card_inter_le_one hk 1 ?_).symm
    intro v hv; rcases v with _ | ⟨_, _, _⟩ <;> [trivial; exact inr_mem_extremalU₂_iff.mp (heU₂ hv)]

end Construction

/-! ### 2. $k$-colorability, non-isolation, and non-unique $k$-colorability -/

section Colorability

/-- $\psi_1$ is a homomorphism from $\mathcal{H}_{k,r}(\alpha, m)$ to $K_k^r$. -/
theorem extremalColoring₁_isHom {k r : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} :
    (extremalHypergraph k r α m).IsHom (complete r (Fin k)) (extremalColoring₁ hk) := by
  rw [isHom_complete_right_iff]; intro e he
  rcases (mem_extremalHypergraph_edges_iff hk).mp he with ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ <;> exact h

/-- $\psi_2$ is a homomorphism from $\mathcal{H}_{k,r}(\alpha, m)$ to $K_k^r$. -/
theorem extremalColoring₂_isHom {k r : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} :
    (extremalHypergraph k r α m).IsHom (complete r (Fin k)) (extremalColoring₂ hk) := by
  rw [isHom_complete_right_iff]; intro e he
  rcases (mem_extremalHypergraph_edges_iff hk).mp he with ⟨_, ⟨heU₁, hinj⟩ | ⟨heU₂, hinj⟩⟩
  · intro x hx y hy hEq; rw [extremalColoring₂_eq_of_mem_extremalU₁ hk (heU₁ hx),
      extremalColoring₂_eq_of_mem_extremalU₁ hk (heU₁ hy)] at hEq; exact hinj hx hy hEq
  · intro x hx y hy hEq; rw [extremalColoring₂_eq_swap_of_mem_extremalU₂ hk (heU₂ hx),
      extremalColoring₂_eq_swap_of_mem_extremalU₂ hk (heU₂ hy)] at hEq
    exact hinj hx hy ((Equiv.swap _ _).injective hEq)

/-- $\mathcal{H}_{k,r}(\alpha, m)$ is $k$-colorable whenever $2 \le k$. -/
theorem extremalHypergraph_isKPartite {k r : ℕ} (hk : 2 ≤ k) (α : ℝ) (m : ℕ) :
    (extremalHypergraph k r α m).IsKPartite k :=
  isKPartite_iff.mpr ⟨extremalColoring₁ hk, extremalColoring₁_isHom hk⟩

private lemma exists_edge_mem_extremalU_of_mem {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {α : ℝ} {m : ℕ} (hm : 1 ≤ m) (hα : k = 2 ∨ 1 ≤ ⌊α * (m : ℝ)⌋₊) (s : Fin 2)
    {v : ExtremalVertex k α m}
    (hv : match v with | Sum.inl _ => True | Sum.inr (_, s', _) => s' = s) :
    ∃ e ∈ (extremalHypergraph k r α m).edges, v ∈ e := by
  have hk : 2 ≤ k := (by omega)
  let f₀ : Fin k → ExtremalVertex k α m := fun c ↦
    if hc : c.1 < k - 2 then Sum.inl (⟨c.1, hc⟩, ⟨0, by rcases hα with rfl | hpos <;> omega⟩)
    else if c.1 = k - 2 then Sum.inr (0, s, ⟨0, hm⟩) else Sum.inr (1, s, ⟨0, hm⟩)
  let f : Fin k → ExtremalVertex k α m := fun c ↦ if c = extremalColoring₁ hk v then v else f₀ c
  have hf_col : ∀ c : Fin k, extremalColoring₁ hk (f c) = c := fun c ↦ by
    dsimp [f]; split_ifs with h <;>
      [exact h.symm; (dsimp [f₀]; split_ifs with hc h0 <;> simp [Fin.ext_iff] <;> omega)]
  have hf_inj : Function.Injective f := fun _ _ hEq ↦ by
    have := congrArg (extremalColoring₁ hk) hEq; rwa [hf_col, hf_col] at this
  have hf_slice : ∀ c : Fin k,
      match f c with | Sum.inl _ => True | Sum.inr (_, s', _) => s' = s := fun c ↦ by
    dsimp [f]; split_ifs <;> [exact hv; (dsimp [f₀]; split_ifs <;> simp)]
  rcases exists_subset_card_eq (s := (Finset.univ : Finset (Fin k)).erase (extremalColoring₁ hk v))
      (n := r - 1) (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
    with ⟨C₀, hC₀sub, hC₀card⟩
  let C : Finset (Fin k) := insert (extremalColoring₁ hk v) C₀; have hCcard : #C = r := by
    rw [card_insert_of_notMem fun h ↦ notMem_erase _ Finset.univ (hC₀sub h), hC₀card]; omega
  refine ⟨C.image f, (mem_extremalHypergraph_edges_iff hk).mpr ⟨?_, ?_⟩,
    mem_image.mpr ⟨extremalColoring₁ hk v, mem_insert_self _ _, by simp [f]⟩⟩
  · rw [card_image_of_injective C hf_inj, hCcard]
  · have hinj_im : Set.InjOn (extremalColoring₁ hk)
        ((C.image f : Finset (ExtremalVertex k α m)) : Set (ExtremalVertex k α m)) := by
      intro x hx y hy hEq; rcases mem_image.mp (mem_coe.mp hx) with ⟨c₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hy) with ⟨c₂, _, rfl⟩; rw [hf_col, hf_col] at hEq; rw [hEq]
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> simp) with rfl | rfl <;>
      [exact Or.inl ⟨fun u hu ↦ by
        rcases mem_image.mp hu with ⟨c, _, rfl⟩
        have hfc := hf_slice c; rcases hfc_eq : f c with _ | ⟨_, _, _⟩ <;>
          [exact inl_mem_extremalU₁; (rw [hfc_eq] at hfc; exact inr_mem_extremalU₁_iff.mpr hfc)],
        hinj_im⟩;
       exact Or.inr ⟨fun u hu ↦ by
        rcases mem_image.mp hu with ⟨c, _, rfl⟩
        have hfc := hf_slice c; rcases hfc_eq : f c with _ | ⟨_, _, _⟩ <;>
          [exact inl_mem_extremalU₂; (rw [hfc_eq] at hfc; exact inr_mem_extremalU₂_iff.mpr hfc)],
        hinj_im⟩]

/-- $\mathcal{H}_{k,r}(\alpha, m)$ has no isolated vertices whenever $2 \le r \le k$, $1 \le m$,
and either $k = 2$ or $1 \le \lfloor \alpha m \rfloor$. -/
theorem extremalHypergraph_hasNoIsolatedVertices {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    {α : ℝ} {m : ℕ} (hm : 1 ≤ m) (hα : k = 2 ∨ 1 ≤ ⌊α * (m : ℝ)⌋₊) :
    HasNoIsolatedVertices (extremalHypergraph k r α m) := by
  rw [hasNoIsolatedVertices_iff_exists_mem_edges]; rintro (x | ⟨b, s, c⟩)
  · exact exists_edge_mem_extremalU_of_mem hr hrk hm hα 0 (v := Sum.inl x) trivial
  · exact exists_edge_mem_extremalU_of_mem hr hrk hm hα s (v := Sum.inr (b, s, c)) rfl

/-- Vertex count lower bound $k \le v(\mathcal{H}_{k,r}(\alpha, m))$ when non-degenerate. -/
theorem k_le_card_extremalVertex {k : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} (hm : 1 ≤ m)
    (hα : k = 2 ∨ 1 ≤ ⌊α * (m : ℝ)⌋₊) : k ≤ Fintype.card (ExtremalVertex k α m) := by
  rw [card_extremalVertex]; rcases hα with rfl | hpos
  · omega
  · have := Nat.le_mul_of_pos_right (k - 2) hpos; omega

/-- The two canonical $k$-colorings $\psi_1$ and $\psi_2$ of $\mathcal{H}_{k,r}(\alpha, m)$ are
not homomorphism-equivalent whenever $2 \le k$ and $1 \le m$. -/
theorem not_homEquiv_extremalColorings {k r : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ} (hm : 1 ≤ m) :
    ¬ HomEquiv (extremalHypergraph k r α m) (complete r (Fin k))
      (extremalColoring₁ hk) (extremalColoring₂ hk) := by
  intro heq; rcases homEquiv_complete_iff_exists_perm.mp heq with ⟨σ, hσ⟩
  let x : ExtremalVertex k α m := Sum.inr (0, 0, ⟨0, hm⟩)
  let y : ExtremalVertex k α m := Sum.inr (0, 1, ⟨0, hm⟩)
  have h2 : extremalColoring₂ hk x = extremalColoring₂ hk y := (by rw [hσ x, hσ y]; simp [x, y])
  simp only [x, y, extremalColoring₂_inr, ↓reduceIte] at h2
  split_ifs at h2 with h01 <;>
    [exact absurd h01 (by decide); (have hv := congrArg Fin.val h2; dsimp at hv; omega)]

/-- $\mathcal{H}_{k,r}(\alpha, m)$ is not uniquely $k$-colorable ($2 \le k$, $1 \le m$). -/
theorem not_isUniquelyKColorable_extremalHypergraph {k r : ℕ} (hk : 2 ≤ k)
    {α : ℝ} {m : ℕ} (hm : 1 ≤ m) : ¬ IsUniquelyKColorable k (extremalHypergraph k r α m) :=
  fun huniq ↦ not_homEquiv_extremalColorings hk hm
    ((isUniquelyKColorable_iff.mp huniq).2 (extremalColoring₁ hk) (extremalColoring₂ hk)
      (extremalColoring₁_isHom hk) (extremalColoring₂_isHom hk))

end Colorability

/-! ### 3. Exact positive $i$-degree and codegree evaluations -/

section DegreeEvaluations

private lemma injOn_insert_of_notMem_image {V W : Type*} [DecidableEq V] [DecidableEq W]
    {f : V → W} {S : Finset V} {v : V} (hinj : Set.InjOn f (S : Set V))
    (hnot : f v ∉ S.image f) :
    Set.InjOn f ((insert v S : Finset V) : Set V) := fun x hx y hy hEq ↦ by
  rcases mem_insert.mp (mem_coe.mp hx) with rfl | hxS <;>
    rcases mem_insert.mp (mem_coe.mp hy) with rfl | hyS <;>
    [rfl; exact absurd (mem_image.mpr ⟨y, hyS, hEq.symm⟩) hnot;
     exact absurd (mem_image.mpr ⟨x, hxS, hEq⟩) hnot; exact hinj hxS hyS hEq]

private def colorChoiceSubsets {V W : Type*} [DecidableEq W]
    (U : Finset V) (ψ : V → W) (C : Finset W) (d : ℕ) : Finset (Finset V) :=
  (U.powersetCard d).filter (fun f ↦ Set.InjOn ψ (f : Set V) ∧ f.image ψ ⊆ C)

private lemma mem_colorChoiceSubsets_iff {V W : Type*} [DecidableEq W]
    {U : Finset V} {ψ : V → W} {C : Finset W} {d : ℕ} {f : Finset V} :
    f ∈ colorChoiceSubsets U ψ C d ↔ f ⊆ U ∧ #f = d ∧ Set.InjOn ψ (f : Set V) ∧ f.image ψ ⊆ C := by
  rw [colorChoiceSubsets, mem_filter, mem_powersetCard, and_assoc]

private lemma card_colorChoiceSubsets_zero {V W : Type*} [DecidableEq W]
    (U : Finset V) (ψ : V → W) (C : Finset W) : #(colorChoiceSubsets U ψ C 0) = 1 := by
  rw [show colorChoiceSubsets U ψ C 0 = {∅} from by
    ext f; rw [mem_colorChoiceSubsets_iff, mem_singleton]
    exact ⟨fun ⟨_, hc, _⟩ ↦ card_eq_zero.mp hc, fun h ↦ h ▸ ⟨empty_subset _, card_empty, by simp⟩⟩]
  exact card_singleton _

private lemma card_colorChoiceSubsets {V W : Type*} [DecidableEq W]
    (U : Finset V) (ψ : V → W) (C : Finset W) (d m : ℕ)
    (hfib : ∀ c ∈ C, #(U.filter (fun v ↦ ψ v = c)) = m) :
    #(colorChoiceSubsets U ψ C d) = (#C).choose d * m ^ d := by
  classical
  induction C using Finset.induction generalizing d with
  | empty =>
    cases d with
    | zero =>
      rw [card_colorChoiceSubsets_zero, card_empty, Nat.choose_zero_right, pow_zero, mul_one]
    | succ d' =>
      rw [show colorChoiceSubsets U ψ ∅ (d' + 1) = ∅ from by
        ext f; simp only [mem_colorChoiceSubsets_iff, subset_empty, image_eq_empty, notMem_empty,
          iff_false, not_and]; intro _ hcard _ h0; rw [h0, card_empty] at hcard; omega,
        card_empty, card_empty, Nat.choose_zero_succ, zero_mul]
  | insert a C ha ih =>
    cases d with
    | zero => rw [card_colorChoiceSubsets_zero, Nat.choose_zero_right, pow_zero, mul_one]
    | succ d' =>
      let A := colorChoiceSubsets U ψ C (d' + 1); let F_a := U.filter (fun v ↦ ψ v = a)
      let B := (F_a ×ˢ colorChoiceSubsets U ψ C d').image (fun p ↦ insert p.1 p.2)
      have hAB : colorChoiceSubsets U ψ (insert a C) (d' + 1) = A ∪ B := by
        ext f; simp only [mem_union, A, B, mem_image, mem_product, mem_colorChoiceSubsets_iff]
        refine ⟨?_, ?_⟩
        · rintro ⟨hfU, hfcard, hfinj, hfim⟩
          by_cases ha_im : a ∈ f.image ψ
          · right; rcases mem_image.mp ha_im with ⟨v, hvf, hψv⟩
            refine ⟨(v, f.erase v), ⟨mem_filter.mpr ⟨hfU hvf, hψv⟩, (erase_subset v f).trans hfU,
              card_erase_of_mem hvf ▸ by omega, hfinj.mono (erase_subset v f), fun c hc ↦ ?_⟩,
              insert_erase hvf⟩
            rcases mem_image.mp hc with ⟨u, hu, rfl⟩; rcases mem_erase.mp hu with ⟨huv, huf⟩
            exact (mem_insert.mp (hfim (mem_image_of_mem ψ huf))).resolve_left
              (fun hEq ↦ huv (hfinj huf hvf (hEq.trans hψv.symm)))
          · exact Or.inl ⟨hfU, hfcard, hfinj, fun c hc ↦
              (mem_insert.mp (hfim hc)).resolve_left fun hEq ↦ ha_im (hEq ▸ hc)⟩
        · rintro (⟨hfU, hfcard, hfinj, hfim⟩ | ⟨⟨v, g⟩, ⟨hvFa, hgU, hgcard, hginj, hgim⟩, rfl⟩)
          · exact ⟨hfU, hfcard, hfinj, hfim.trans (subset_insert a C)⟩
          · rcases mem_filter.mp hvFa with ⟨hvU, hψv⟩
            have hv_not : v ∉ g := fun hvg ↦ ha (hψv ▸ hgim (mem_image_of_mem ψ hvg))
            refine ⟨insert_subset hvU hgU, by rw [card_insert_of_notMem hv_not, hgcard],
              injOn_insert_of_notMem_image hginj (hψv ▸ fun h ↦ ha (hgim h)), ?_⟩
            rw [image_insert, hψv]; exact insert_subset_insert a hgim
      have hdisj : Disjoint A B := disjoint_left.mpr fun _ hfA hfB ↦ by
        rcases mem_image.mp hfB with ⟨⟨v, g⟩, hmem, rfl⟩
        exact ha ((mem_colorChoiceSubsets_iff.mp hfA).2.2.2
          ((mem_filter.mp (mem_product.mp hmem).1).2 ▸ mem_image_of_mem ψ (mem_insert_self v g)))
      have hinjB : Set.InjOn (fun p : V × Finset V ↦ insert p.1 p.2)
          (F_a ×ˢ colorChoiceSubsets U ψ C d' : Finset (V × Finset V)) := by
        rintro ⟨v₁, g₁⟩ h1 ⟨v₂, g₂⟩ h2 hEq; dsimp at hEq
        rcases mem_product.mp (mem_coe.mp h1) with ⟨hv₁, hg₁⟩
        rcases mem_product.mp (mem_coe.mp h2) with ⟨hv₂, hg₂⟩
        have hnot : ∀ {v g}, v ∈ F_a → g ∈ colorChoiceSubsets U ψ C d' → v ∉ g :=
          fun hv hg hvg ↦ ha ((mem_filter.mp hv).2 ▸
            (mem_colorChoiceSubsets_iff.mp hg).2.2.2 (mem_image_of_mem ψ hvg))
        have hv12 : v₁ = v₂ :=
          (mem_insert.mp (hEq ▸ mem_insert_self v₁ g₁)).resolve_right (hnot hv₁ hg₂)
        subst hv12; have he := congrArg (fun s ↦ s.erase v₁) hEq
        rw [erase_insert (hnot hv₁ hg₁), erase_insert (hnot hv₂ hg₂)] at he; exact Prod.ext rfl he
      rw [hAB, card_union_of_disjoint hdisj, card_image_of_injOn hinjB, card_product,
        hfib a (mem_insert_self a C), ih (d' + 1) fun c hc ↦ hfib c (mem_insert_of_mem hc),
        ih d' fun c hc ↦ hfib c (mem_insert_of_mem hc), card_insert_of_notMem ha,
        Nat.choose_succ_succ]; ring

/-- Exact positive minimum $i$-degree of $\mathcal{H}_{k,r}(1, m)$:
$\delta_i^+(\mathcal{H}_{k,r}(1, m)) = \binom{k-i}{r-i} m^{r-i}$ for $1 \le i < r \le k$ and
$1 \le m$. -/
theorem minPosDegree_extremalHypergraph_one {k r i m : ℕ} (hi : 1 ≤ i) (hir : i < r)
    (hrk : r ≤ k) (hm : 1 ≤ m) :
    minPosDegree (extremalHypergraph k r 1 m) i = (k - i).choose (r - i) * m ^ (r - i) := by
  have hk : 2 ≤ k := (by omega); have : Nonempty (ExtremalVertex k 1 m) := ⟨Sum.inr (0, 0, ⟨0, hm⟩)⟩
  let H := extremalHypergraph k r 1 m; let ψ₁ := extremalColoring₁ hk (α := (1 : ℝ)) (m := m)
  have hm_floor : 1 ≤ ⌊(1 : ℝ) * (m : ℝ)⌋₊ := one_le_nat_floor_mul le_rfl hm
  have hno : HasNoIsolatedVertices H :=
    extremalHypergraph_hasNoIsolatedVertices (by omega) hrk hm (Or.inr hm_floor)
  have hsub_link : ∀ U, (U = extremalU₁ k 1 m ∨ U = extremalU₂ k 1 m) →
      ∀ S : Finset (ExtremalVertex k 1 m), #S = i → S ⊆ U → Set.InjOn ψ₁ (S : Set _) →
        colorChoiceSubsets U ψ₁ (Finset.univ \ S.image ψ₁) (r - i) ⊆ (H.setLink S).edges :=
    fun U hU S hScard hSU hSinj f hf ↦ by
      rcases mem_colorChoiceSubsets_iff.mp hf with ⟨hfU, hfcard, hfinj, hfim⟩
      have hdisj_im : Disjoint (S.image ψ₁) (f.image ψ₁) :=
        Finset.disjoint_left.mpr fun _ hcS hcf ↦ (mem_sdiff.mp (hfim hcf)).2 hcS
      have hdisj_Sf : Disjoint S f := Finset.disjoint_left.mpr fun _ hvS hvf ↦
        Finset.disjoint_left.mp hdisj_im (mem_image_of_mem ψ₁ hvS) (mem_image_of_mem ψ₁ hvf)
      have hunion_inj : Set.InjOn ψ₁ ((S ∪ f : Finset _) : Set _) := fun x hx y hy hEq ↦ by
        rcases mem_union.mp (mem_coe.mp hx) with hxS | hxf <;>
          rcases mem_union.mp (mem_coe.mp hy) with hyS | hyf <;>
          [exact hSinj hxS hyS hEq;
           exact absurd (hEq ▸ mem_image_of_mem ψ₁ hyf)
             (Finset.disjoint_left.mp hdisj_im (mem_image_of_mem ψ₁ hxS));
           exact absurd (hEq.symm ▸ mem_image_of_mem ψ₁ hxf)
             (Finset.disjoint_left.mp hdisj_im (mem_image_of_mem ψ₁ hyS));
           exact hfinj hxf hyf hEq]
      have hunion_edge : S ∪ f ∈ H.edges := by
        rw [mem_extremalHypergraph_edges_iff hk]
        refine ⟨by rw [card_union_of_disjoint hdisj_Sf, hScard, hfcard]; omega, ?_⟩
        rcases hU with rfl | rfl <;>
          [exact Or.inl ⟨union_subset hSU hfU, hunion_inj⟩;
           exact Or.inr ⟨union_subset hSU hfU, hunion_inj⟩]
      exact mem_setLink_edges_iff_disjoint_union.mpr ⟨hdisj_Sf, hunion_edge⟩
  have hlower : (k - i).choose (r - i) * m ^ (r - i) ≤ minPosDegree H i := by
    rw [le_minPosDegree_iff (edges_iterShadowHypergraph_nonempty (by omega) hno.edges_nonempty)]
    intro S hS
    rcases (mem_iterShadowHypergraph_edges_iff (by omega)).mp hS with ⟨hScard, E, hEH, hSE⟩
    have hstep : ∀ U, (U = extremalU₁ k 1 m ∨ U = extremalU₂ k 1 m) →
        (∀ c : Fin k, #(U.filter (fun v ↦ ψ₁ v = c)) = m) → E ⊆ U → Set.InjOn ψ₁ (E : Set _) →
        (k - i).choose (r - i) * m ^ (r - i) ≤ #(H.setLink S).edges := fun U hU hfib hEU hEinj ↦ by
      have hSinj : Set.InjOn ψ₁ (S : Set _) := hEinj.mono hSE
      have hcnt := card_colorChoiceSubsets U ψ₁ (Finset.univ \ S.image ψ₁) (r - i) m
        fun c _ ↦ hfib c
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_image_of_injOn hSinj, show #S = i by omega] at hcnt
      exact hcnt ▸ card_le_card (hsub_link U hU S (by omega) (hSE.trans hEU) hSinj)
    rcases (mem_extremalHypergraph_edges_iff hk).mp hEH with ⟨_, ⟨hEU₁, hEinj⟩ | ⟨hEU₂, hEinj⟩⟩ <;>
      [exact hstep _ (Or.inl rfl) (card_filter_extremalU₁_one hk m) hEU₁ hEinj;
       exact hstep _ (Or.inr rfl) (card_filter_extremalU₂_one hk m) hEU₂ hEinj]
  let x₀ : ExtremalVertex k 1 m := Sum.inr (0, 0, ⟨0, hm⟩)
  rcases exists_edge_mem_extremalU_of_mem (by omega) hrk hm (Or.inr hm_floor) 0 (v := x₀) rfl
    with ⟨E₀, hE₀H, hx₀E₀⟩
  rcases exists_subset_card_eq (s := E₀.erase x₀) (n := i - 1)
    (by rw [card_erase_of_mem hx₀E₀, H.edge_card E₀ hE₀H]; omega) with ⟨S', hS'sub, hS'card⟩
  let S₀ := insert x₀ S'; have hS₀card : #S₀ = i := by
    rw [card_insert_of_notMem fun h ↦ notMem_erase x₀ E₀ (hS'sub h), hS'card]; omega
  have hS₀E₀ : S₀ ⊆ E₀ := insert_subset hx₀E₀ (hS'sub.trans (erase_subset x₀ E₀))
  have hS₀inj : Set.InjOn ψ₁ (S₀ : Set _) := (extremalColoring₁_isHom hk).injOn hE₀H |>.mono hS₀E₀
  have hupper_set : (H.setLink S₀).edges ⊆
      colorChoiceSubsets (extremalU₁ k 1 m) ψ₁ (Finset.univ \ S₀.image ψ₁) (r - i) := by
    intro f hf; rcases mem_setLink_edges_iff.mp hf with ⟨hdisj, hfcard, hunion⟩
    rcases (mem_extremalHypergraph_edges_iff hk).mp hunion with ⟨_, ⟨hU₁, hinj⟩ | ⟨hU₂, _⟩⟩
    · refine mem_colorChoiceSubsets_iff.mpr ⟨subset_union_right.trans hU₁, hS₀card ▸ hfcard,
        hinj.mono subset_union_right, fun c hc ↦ mem_sdiff.mpr ⟨mem_univ c, fun hcS ↦ ?_⟩⟩
      rcases mem_image.mp hc with ⟨v, hvf, rfl⟩; rcases mem_image.mp hcS with ⟨u, huS, hEq⟩
      exact Finset.disjoint_left.mp hdisj huS
        ((hinj (mem_union_left f huS) (mem_union_right S₀ hvf) hEq) ▸ hvf)
    · exfalso; exact absurd (inr_mem_extremalU₂_iff.mp
        (hU₂ (mem_union_left f (mem_insert_self x₀ S')))) (by decide)
  have hcnt₀ := card_colorChoiceSubsets (extremalU₁ k 1 m) ψ₁
    (Finset.univ \ S₀.image ψ₁) (r - i) m fun c _ ↦ card_filter_extremalU₁_one hk m c
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injOn hS₀inj, hS₀card] at hcnt₀
  have hS₀sh : S₀ ∈ (H.iterShadowHypergraph (r - i)).edges :=
    (mem_iterShadowHypergraph_edges_iff (by omega)).mpr ⟨by omega, E₀, hE₀H, hS₀E₀⟩
  exact le_antisymm
    ((minPosDegree_le_card_setLink hS₀sh).trans ((card_le_card hupper_set).trans_eq hcnt₀)) hlower

/-- Exact minimum positive codegree of $\mathcal{H}_{k,r}(1, m)$:
$\delta_{r-1}^+(\mathcal{H}_{k,r}(1, m)) = (k - r + 1) m$ for $2 \le r \le k$ and $1 \le m$. -/
theorem minPosCodegree_extremalHypergraph_one {k r m : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hm : 1 ≤ m) : (extremalHypergraph k r 1 m).minPosCodegree = (k - r + 1) * m := by
  rw [minPosCodegree_eq_minPosDegree_sub_one _ (by omega),
    minPosDegree_extremalHypergraph_one (by omega) (by omega) hrk hm,
    show r - (r - 1) = 1 by omega, show k - (r - 1) = k - r + 1 by omega,
    Nat.choose_one_right, pow_one]

private lemma insert_mem_neighborhood_of_U {k r : ℕ} (hk : 2 ≤ k) {α : ℝ} {m : ℕ}
    {S : Finset (ExtremalVertex k α m)} (hScard : #S = r - 1) (hr : 2 ≤ r)
    (hSinj : Set.InjOn (extremalColoring₁ hk) (S : Set (ExtremalVertex k α m)))
    {v : ExtremalVertex k α m} (hv_not : extremalColoring₁ hk v ∉ S.image (extremalColoring₁ hk))
    (hU : (S ⊆ extremalU₁ k α m ∧ v ∈ extremalU₁ k α m) ∨
      (S ⊆ extremalU₂ k α m ∧ v ∈ extremalU₂ k α m)) :
    v ∈ (extremalHypergraph k r α m).neighborhood S := by
  rw [mem_neighborhood_iff_insert_edges (by omega) hScard, mem_extremalHypergraph_edges_iff hk]
  exact ⟨by rw [card_insert_of_notMem fun h ↦ hv_not (mem_image_of_mem _ h), hScard]; omega,
    hU.imp (fun h ↦ ⟨insert_subset h.2 h.1, injOn_insert_of_notMem_image hSinj hv_not⟩)
      (fun h ↦ ⟨insert_subset h.2 h.1, injOn_insert_of_notMem_image hSinj hv_not⟩)⟩

/-- Exact minimum positive codegree of $\mathcal{H}_{k,r}(3, m)$:
$\delta_{r-1}^+(\mathcal{H}_{k,r}(3, m)) = (3k - 3r + 1) m$ for $2 \le r \le k$ and $1 \le m$. -/
theorem minPosCodegree_extremalHypergraph_three {k r m : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hm : 1 ≤ m) :
    (extremalHypergraph k r 3 m).minPosCodegree = (3 * k - 3 * r + 1) * m := by
  have hk : 2 ≤ k := (by omega); have : Nonempty (ExtremalVertex k 3 m) := ⟨Sum.inr (0, 0, ⟨0, hm⟩)⟩
  let H := extremalHypergraph k r 3 m; let ψ₁ := extremalColoring₁ hk (α := (3 : ℝ)) (m := m)
  have h3_floor : ⌊(3 : ℝ) * (m : ℝ)⌋₊ = 3 * m := nat_floor_natCast_mul 3 m
  have hm_floor : 1 ≤ ⌊(3 : ℝ) * (m : ℝ)⌋₊ := (by rw [h3_floor]; omega)
  have hno : HasNoIsolatedVertices H :=
    extremalHypergraph_hasNoIsolatedVertices hr hrk hm (Or.inr hm_floor)
  have hψ_ne : ∀ {i a b s c}, ψ₁ (Sum.inr (b, s, c)) ≠ ψ₁ (Sum.inl (i, a)) := fun h ↦ by
    simp only [ψ₁, extremalColoring₁_inr, extremalColoring₁_inl] at h
    split_ifs at h <;> have hv := congrArg Fin.val h <;> dsimp at hv <;> omega
  have hlower : (3 * k - 3 * r + 1) * m ≤ H.minPosCodegree := by
    rw [le_minPosCodegree_iff_shadow (by omega) hno.edges_nonempty]; intro S hS
    rw [← H.card_neighborhood_eq_codegree (by omega) (card_eq_of_mem_shadow hS)]
    rcases (mem_shadow_iff (by omega)).mp hS with ⟨hScard, E, hEH, hSE⟩
    have hE_slice : (E ⊆ extremalU₁ k 3 m ∨ E ⊆ extremalU₂ k 3 m) ∧ Set.InjOn ψ₁ (E : Set _) :=
      ((mem_extremalHypergraph_edges_iff hk).mp hEH).2.elim
        (fun h ↦ ⟨Or.inl h.1, h.2⟩) (fun h ↦ ⟨Or.inr h.1, h.2⟩)
    have hSinj : Set.InjOn ψ₁ (S : Set _) := hE_slice.2.mono hSE
    let S_L := S.filter (fun v ↦ v.isLeft); let S_R := S.filter (fun v ↦ v.isRight)
    have hLR_union : S_L ∪ S_R = S := by
      ext v; simp only [S_L, S_R, mem_union, mem_filter]
      exact ⟨fun h ↦ h.elim And.left And.left, fun h ↦ by cases v <;> simp [h]⟩
    have hLR_disj : Disjoint S_L S_R := disjoint_left.mpr fun v hvL hvR ↦ by
      cases v <;> simp [S_L, S_R] at hvL hvR
    have hLR_card : #S_L + #S_R = r - 1 := by
      rw [← card_union_of_disjoint hLR_disj, hLR_union, hScard]
    let used : Finset (Fin (k - 2)) :=
      Finset.univ.filter (fun i ↦ (⟨i.1, by omega⟩ : Fin k) ∈ S.image ψ₁)
    let C_L : Finset (Fin (k - 2)) := Finset.univ \ used
    have hused_eq : #used = #S_L := by
      rw [← card_image_of_injOn (f := ψ₁) (hSinj.mono (filter_subset _ S))]
      refine card_bij (fun i _ ↦ (⟨i.1, by omega⟩ : Fin k)) (fun i hi ↦ ?_)
        (fun _ _ _ _ hEq ↦ Fin.ext (by simpa using congrArg Fin.val hEq)) (fun c hc ↦ ?_)
      · rcases mem_image.mp (mem_filter.mp hi).2 with ⟨v, hvS, hvEq⟩
        refine mem_image.mpr ⟨v, mem_filter.mpr ⟨hvS, ?_⟩, hvEq⟩
        rcases v with ⟨_, _⟩ | ⟨_, _, _⟩
        · rfl
        · exfalso; simp only [ψ₁, extremalColoring₁_inr] at hvEq
          split_ifs at hvEq <;> have hv := congrArg Fin.val hvEq <;> dsimp at hv <;> omega
      · rcases mem_image.mp hc with ⟨v, hvSL, rfl⟩; rcases mem_filter.mp hvSL with ⟨hvS, hvL⟩
        rcases v with ⟨j, _⟩ | ⟨_, _, _⟩ <;>
          [exact ⟨j, mem_filter.mpr ⟨mem_univ j, mem_image_of_mem ψ₁ hvS⟩, rfl⟩; simp at hvL]
    let leftN : Finset (ExtremalVertex k 3 m) :=
      (C_L ×ˢ (Finset.univ : Finset (Fin ⌊(3 : ℝ) * (m : ℝ)⌋₊))).image Sum.inl
    have hleftN_sub : leftN ⊆ H.neighborhood S := fun v hv ↦ by
      rcases mem_image.mp hv with ⟨⟨i, a⟩, hia, rfl⟩
      have hi_not : ψ₁ (Sum.inl (i, a)) ∉ S.image ψ₁ := by
        simpa [used, ψ₁] using (mem_sdiff.mp (mem_product.mp hia).1).2
      exact insert_mem_neighborhood_of_U hk hScard hr hSinj hi_not
        (hE_slice.1.imp (fun h ↦ ⟨hSE.trans h, inl_mem_extremalU₁⟩)
          (fun h ↦ ⟨hSE.trans h, inl_mem_extremalU₂⟩))
    have hleftN_card : #leftN = ((k - 2) - #S_L) * (3 * m) := by
      rw [card_image_of_injective _ Sum.inl_injective, card_product, card_univ, Fintype.card_fin,
        card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hused_eq, h3_floor]
    have hSR_le_2 : #S_R ≤ 2 := by
      have him_sub : S_R.image ψ₁ ⊆ ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) := by
        intro c hc; rcases mem_image.mp hc with ⟨v, hvSR, rfl⟩
        rcases v with _ | ⟨_, _, _⟩ <;> [(exfalso; have := (mem_filter.mp hvSR).2; simp at this);
          (simp only [ψ₁, extremalColoring₁_inr, mem_insert, mem_singleton]; split_ifs <;> simp)]
      exact (card_image_of_injOn (hSinj.mono (filter_subset _ S))).symm.trans_le
        ((card_le_card him_sub).trans card_le_two)
    rcases (show #S_R = 0 ∨ #S_R = 1 ∨ #S_R = 2 by omega) with h0 | h1 | h2
    · have hSL_card : #S_L = r - 1 := (by omega)
      have hS_left : ∀ v ∈ S, v.isLeft := fun v hv ↦ by
        rcases mem_union.mp (hLR_union ▸ hv) with hvL | hvR <;>
          [exact (mem_filter.mp hvL).2;
           (exfalso; rw [card_eq_zero.mp h0] at hvR; exact notMem_empty v hvR)]
      let rightN : Finset (ExtremalVertex k 3 m) :=
        (Finset.univ : Finset (Fin 2 × Fin 2 × Fin m)).image Sum.inr
      have hrightN_sub : rightN ⊆ H.neighborhood S := fun v hv ↦ by
        rcases mem_image.mp hv with ⟨⟨b, s, c⟩, _, rfl⟩
        have hv_not_im : ψ₁ (Sum.inr (b, s, c)) ∉ S.image ψ₁ := by
          intro him; rcases mem_image.mp him with ⟨u, huS, hEq⟩
          rcases u with ⟨_, _⟩ | _ <;> [exact hψ_ne hEq.symm; (have := hS_left _ huS; simp at this)]
        refine insert_mem_neighborhood_of_U hk hScard hr hSinj hv_not_im ?_
        rcases (show s = 0 ∨ s = 1 by fin_cases s <;> simp) with rfl | rfl <;>
          [exact Or.inl ⟨fun u hu ↦ by
            rcases u with _ | _ <;>
              [exact inl_mem_extremalU₁; (have := hS_left _ hu; simp at this)],
            inr_mem_extremalU₁_iff.mpr rfl⟩;
           exact Or.inr ⟨fun u hu ↦ by
            rcases u with _ | _ <;>
              [exact inl_mem_extremalU₂; (have := hS_left _ hu; simp at this)],
            inr_mem_extremalU₂_iff.mpr rfl⟩]
      have hdisj_LR : Disjoint leftN rightN := disjoint_left.mpr fun _ hvL hvR ↦ by
        rcases mem_image.mp hvL with ⟨_, _, rfl⟩; rcases mem_image.mp hvR with ⟨_, _, hEq⟩
        cases hEq
      have hrightN_card : #rightN = 4 * m := by
        simp only [rightN, card_image_of_injective _ Sum.inr_injective, card_univ,
          Fintype.card_prod, Fintype.card_fin]; ring
      have hSL_le : #S_L ≤ k - 2 := hused_eq ▸ (card_le_univ _).trans_eq (Fintype.card_fin _)
      have hEq : (3 * k - 3 * r + 1) * m = #(leftN ∪ rightN) := by
        rw [card_union_of_disjoint hdisj_LR, hleftN_card, hrightN_card, hSL_card,
          show (k - 2) - (r - 1) = k - r - 1 by omega,
          show (k - r - 1) * (3 * m) + 4 * m = (3 * (k - r - 1) + 4) * m by ring,
          show 3 * (k - r - 1) + 4 = 3 * k - 3 * r + 1 by omega]
      exact hEq.trans_le (card_le_card (union_subset hleftN_sub hrightN_sub))
    · have hSL_card : #S_L = r - 2 := (by omega)
      rcases card_eq_one.mp h1 with ⟨x₀, hx₀_eq⟩
      have hx₀S : x₀ ∈ S := (mem_filter.mp (hx₀_eq ▸ mem_singleton_self x₀)).1
      rcases hx₀_def : x₀ with _ | ⟨b₀, s₀, _⟩
      · exfalso; have := (mem_filter.mp (hx₀_eq ▸ mem_singleton_self x₀)).2; simp [hx₀_def] at this
      let b₁ : Fin 2 := if b₀ = 0 then 1 else 0; let rightN := extremalPartR k 3 m b₁ s₀
      have hrightN_sub : rightN ⊆ H.neighborhood S := fun v hv ↦ by
        rcases mem_extremalPartR_iff.mp hv with ⟨c, rfl⟩
        have hv_not_im : ψ₁ (Sum.inr (b₁, s₀, c)) ∉ S.image ψ₁ := by
          intro him; rcases mem_image.mp him with ⟨u, huS, hEq⟩
          rcases mem_union.mp (hLR_union ▸ huS) with huL | huR
          · rcases u with ⟨_, _⟩ | _ <;>
              [exact hψ_ne hEq.symm; (exfalso; have := (mem_filter.mp huL).2; simp at this)]
          · have hu_eq : u = x₀ := mem_singleton.mp (hx₀_eq ▸ huR); subst hu_eq; rw [hx₀_def] at hEq
            have hv := congrArg Fin.val hEq; simp only [ψ₁, b₁, extremalColoring₁_inr] at hv
            fin_cases b₀ <;> (dsimp at hv; omega)
        refine insert_mem_neighborhood_of_U hk hScard hr hSinj hv_not_im ?_
        rcases (show s₀ = 0 ∨ s₀ = 1 by fin_cases s₀ <;> simp) with rfl | rfl <;>
          [exact Or.inl ⟨hSE.trans (hE_slice.1.elim id fun hEU₂ ↦ absurd
            (inr_mem_extremalU₂_iff.mp (hEU₂ (hSE (hx₀_def ▸ hx₀S)))) (by decide)),
            inr_mem_extremalU₁_iff.mpr rfl⟩;
           exact Or.inr ⟨hSE.trans (hE_slice.1.elim (fun hEU₁ ↦ absurd
            (inr_mem_extremalU₁_iff.mp (hEU₁ (hSE (hx₀_def ▸ hx₀S)))) (by decide)) id),
            inr_mem_extremalU₂_iff.mpr rfl⟩]
      have hdisj_LR : Disjoint leftN rightN := disjoint_left.mpr fun _ hvL hvR ↦ by
        rcases mem_image.mp hvL with ⟨_, _, rfl⟩; exact inl_notMem_extremalPartR hvR
      have hEq : (3 * k - 3 * r + 1) * m = #(leftN ∪ rightN) := by
        rw [card_union_of_disjoint hdisj_LR, hleftN_card, card_extremalPartR, hSL_card,
          show (k - 2) - (r - 2) = k - r by omega,
          show (k - r) * (3 * m) + m = (3 * (k - r) + 1) * m by ring,
          show 3 * (k - r) + 1 = 3 * k - 3 * r + 1 by omega]
      exact hEq.trans_le (card_le_card (union_subset hleftN_sub hrightN_sub))
    · have hSL_card : #S_L = r - 3 := (by omega)
      have hEq : ((k - 2) - (r - 3)) * (3 * m) = 3 * (k - r + 1) * m := by
        rw [show (k - 2) - (r - 3) = k - r + 1 by omega]; ring
      have hle : (3 * k - 3 * r + 1) * m ≤ #leftN :=
        ((Nat.mul_le_mul_right m (by omega : 3 * k - 3 * r + 1 ≤ 3 * (k - r + 1))).trans_eq
          (hleftN_card ▸ hSL_card ▸ hEq.symm))
      exact hle.trans (card_le_card hleftN_sub)
  let fL : Fin (r - 2) → ExtremalVertex k 3 m := fun i ↦ Sum.inl (⟨i.1, by omega⟩, ⟨0, hm_floor⟩)
  have hfL_inj : Function.Injective fL := fun _ _ hEq ↦
    Fin.ext (by simpa [fL] using congrArg Fin.val (Prod.ext_iff.mp (Sum.inl.inj hEq)).1)
  let S₀L := (Finset.univ : Finset (Fin (r - 2))).image fL
  let x₀ : ExtremalVertex k 3 m := Sum.inr (0, 0, ⟨0, hm⟩)
  let y₀ : ExtremalVertex k 3 m := Sum.inr (1, 0, ⟨0, hm⟩)
  let S₀ := insert x₀ S₀L; let E₀ := insert y₀ S₀
  have hS₀card : #S₀ = r - 1 := by
    have hx₀ : x₀ ∉ S₀L := fun h ↦ by
      rcases mem_image.mp h with ⟨_, _, hEq⟩; dsimp [x₀, fL] at hEq; cases hEq
    rw [card_insert_of_notMem hx₀, card_image_of_injective _ hfL_inj, card_univ,
      Fintype.card_fin]; omega
  have hE₀card : #E₀ = r := by
    have hy₀ : y₀ ∉ S₀ := fun h ↦ by
      rcases mem_insert.mp h with h1 | h2
      · dsimp [y₀, x₀] at h1; have := congrArg Fin.val (Prod.ext_iff.mp (Sum.inr.inj h1)).1
        simp at this
      · rcases mem_image.mp h2 with ⟨_, _, hEq⟩; dsimp [y₀, fL] at hEq; cases hEq
    rw [card_insert_of_notMem hy₀, hS₀card]; omega
  have hE₀U₁ : E₀ ⊆ extremalU₁ k 3 m := fun v hv ↦ by
    rcases mem_insert.mp hv with rfl | hv' <;> [exact inr_mem_extremalU₁_iff.mpr rfl;
      (rcases mem_insert.mp hv' with rfl | hv'' <;>
        [exact inr_mem_extremalU₁_iff.mpr rfl;
         (rcases mem_image.mp hv'' with ⟨_, _, rfl⟩; exact inl_mem_extremalU₁)])]
  have hE₀inj : Set.InjOn ψ₁ (E₀ : Set _) := by
    have hfψ : ∀ i : Fin (r - 2), ψ₁ (fL i) = ⟨i.1, by omega⟩ := fun i ↦ by simp [ψ₁, fL]
    have hS₀L_inj : Set.InjOn ψ₁ (S₀L : Set _) := fun u hu v hv hEq ↦ by
      rcases mem_image.mp (mem_coe.mp hu) with ⟨i₁, _, rfl⟩
      rcases mem_image.mp (mem_coe.mp hv) with ⟨i₂, _, rfl⟩
      rw [hfψ, hfψ] at hEq; exact congrArg fL (Fin.ext (by simpa using congrArg Fin.val hEq))
    have hS₀inj : Set.InjOn ψ₁ (S₀ : Set _) := injOn_insert_of_notMem_image hS₀L_inj fun h ↦ by
      rcases mem_image.mp h with ⟨_, hmem, hEq⟩
      rcases mem_image.mp hmem with ⟨i, _, rfl⟩; exact hψ_ne hEq.symm
    exact injOn_insert_of_notMem_image hS₀inj fun h ↦ by
      rcases mem_image.mp h with ⟨u, hu, hEq⟩; rcases mem_insert.mp hu with rfl | huL
      · have hv := congrArg Fin.val hEq; simp [ψ₁, x₀, y₀] at hv; omega
      · rcases mem_image.mp huL with ⟨i, _, rfl⟩; exact hψ_ne hEq.symm
  have hS₀_sh : S₀ ∈ H.shadow := (mem_shadow_iff (by omega)).mpr
    ⟨hS₀card, E₀, (mem_extremalHypergraph_edges_iff hk).mpr ⟨hE₀card, Or.inl ⟨hE₀U₁, hE₀inj⟩⟩,
      subset_insert y₀ S₀⟩
  let fT (p : Fin (k - r) × Fin ⌊(3 : ℝ) * (m : ℝ)⌋₊) : ExtremalVertex k 3 m :=
    Sum.inl (⟨p.1.1 + (r - 2), by omega⟩, p.2)
  have hfT_inj : Function.Injective fT := fun p₁ p₂ hEq ↦ by
    have hp := Prod.ext_iff.mp (Sum.inl.inj hEq)
    exact Prod.ext (Fin.ext (by have h := congrArg Fin.val hp.1; dsimp [fT] at h; omega)) hp.2
  let targetL := (Finset.univ : Finset (Fin (k - r) × Fin ⌊(3 : ℝ) * (m : ℝ)⌋₊)).image fT
  let targetR := extremalPartR k 3 m 1 0
  have hnbhd_sub : H.neighborhood S₀ ⊆ targetL ∪ targetR := fun v hv ↦ by
    rcases (mem_extremalHypergraph_edges_iff hk).mp
      ((mem_neighborhood_iff_insert_edges (by omega) hS₀card).mp hv) with
      ⟨hcard, ⟨hU₁, hinj⟩ | ⟨hU₂, _⟩⟩
    · have hv_not_S₀ : v ∉ S₀ := fun hvS ↦ by rw [insert_eq_of_mem hvS, hS₀card] at hcard; omega
      rcases v with ⟨i, a⟩ | ⟨b, s, c⟩
      · apply mem_union_left
        have hir2 : r - 2 ≤ i.1 := by
          by_contra hlt; push Not at hlt; let i' : Fin (r - 2) := ⟨i.1, hlt⟩
          have hEq := hinj (mem_insert_self _ S₀)
            (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem fL (mem_univ i')))) rfl
          exact hv_not_S₀ (hEq ▸ mem_insert_of_mem (mem_image_of_mem fL (mem_univ i')))
        exact mem_image.mpr ⟨(⟨i.1 - (r - 2), by omega⟩, a), mem_univ _,
          congrArg Sum.inl (Prod.ext (Fin.ext (by dsimp [fT]; omega)) rfl)⟩
      · apply mem_union_right
        have hs0 : s = 0 := inr_mem_extremalU₁_iff.mp (hU₁ (mem_insert_self _ S₀)); subst hs0
        have hb1 : b = 1 := by
          fin_cases b
          · exfalso; have hEq := hinj (mem_insert_self _ S₀)
              (mem_insert_of_mem (mem_insert_self x₀ S₀L)) rfl
            exact hv_not_S₀ (hEq ▸ mem_insert_self x₀ S₀L)
          · rfl
        exact inr_mem_extremalPartR_iff.mpr ⟨hb1, rfl⟩
    · exfalso; exact absurd (inr_mem_extremalU₂_iff.mp
        (hU₂ (mem_insert_of_mem (mem_insert_self x₀ S₀L)))) (by decide)
  have hdisj_t : Disjoint targetL targetR := disjoint_left.mpr fun _ hvL hvR ↦ by
    rcases mem_image.mp hvL with ⟨_, _, rfl⟩; exact inl_notMem_extremalPartR hvR
  refine le_antisymm ((minPosCodegree_le_card_neighborhood (by omega) hS₀_sh).trans
    ((card_le_card hnbhd_sub).trans_eq ?_)) hlower
  rw [card_union_of_disjoint hdisj_t, card_image_of_injective _ hfT_inj, card_univ,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, h3_floor, card_extremalPartR,
    show (k - r) * (3 * m) + m = (3 * (k - r) + 1) * m by ring,
    show 3 * (k - r) + 1 = 3 * k - 3 * r + 1 by omega]

private lemma card_triple_three_two {m : ℕ} (a : Fin ⌊(2 : ℝ) * (m : ℝ)⌋₊) (s : Fin 2)
    (c₁ c₂ : Fin m) :
    #({Sum.inl (0, a), Sum.inr (0, s, c₁), Sum.inr (1, s, c₂)} :
      Finset (ExtremalVertex 3 2 m)) = 3 := by
  have h12 : (Sum.inr (0, s, c₁) : ExtremalVertex 3 2 m) ≠ Sum.inr (1, s, c₂) := fun h ↦ by
    have := congrArg Fin.val (Prod.ext_iff.mp (Sum.inr.inj h)).1; simp at this
  rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp [h12]), card_singleton]

private lemma mem_extremalHypergraph_three_three_two_edges_iff {m : ℕ}
    {e : Finset (ExtremalVertex 3 2 m)} :
    e ∈ (extremalHypergraph 3 3 2 m).edges ↔
      ∃ (a : Fin ⌊(2 : ℝ) * (m : ℝ)⌋₊) (s : Fin 2) (c₁ c₂ : Fin m),
        e = {Sum.inl (0, a), Sum.inr (0, s, c₁), Sum.inr (1, s, c₂)} := by
  rw [mem_extremalHypergraph_edges_iff (by omega : 2 ≤ 3)]; constructor
  · rintro ⟨hecard, heslice⟩
    have hinj : Set.InjOn (extremalColoring₁ (by omega : 2 ≤ 3))
        (e : Set (ExtremalVertex 3 2 m)) := heslice.elim And.right And.right
    have hmap : e.image (extremalColoring₁ (by omega : 2 ≤ 3)) = Finset.univ :=
      eq_of_subset_of_card_le (subset_univ _)
        (by rw [card_image_of_injOn hinj, hecard, card_univ, Fintype.card_fin])
    rcases mem_image.mp (hmap ▸ mem_univ (0 : Fin 3)) with ⟨v₀, hv₀e, hψv₀⟩
    rcases mem_image.mp (hmap ▸ mem_univ (1 : Fin 3)) with ⟨v₁, hv₁e, hψv₁⟩
    rcases mem_image.mp (hmap ▸ mem_univ (2 : Fin 3)) with ⟨v₂, hv₂e, hψv₂⟩
    rcases hv₀_eq : v₀ with ⟨i₀, a⟩ | ⟨b₀, _, _⟩
    · have hi₀ : i₀ = 0 := Fin.ext (by omega); subst hi₀
      rcases hv₁_eq : v₁ with ⟨_, _⟩ | ⟨b₁, s₁, c₁⟩
      · exfalso; rw [hv₁_eq] at hψv₁
        have hv := congrArg Fin.val hψv₁; dsimp [extremalColoring₁] at hv; omega
      · have hb₁ : b₁ = 0 := by fin_cases b₁ <;>
          [rfl; (exfalso; rw [hv₁_eq] at hψv₁; change (2 : Fin 3) = 1 at hψv₁; cases hψv₁)]
        subst hb₁; rcases hv₂_eq : v₂ with ⟨_, _⟩ | ⟨b₂, s₂, c₂⟩
        · exfalso; rw [hv₂_eq] at hψv₂
          have hv := congrArg Fin.val hψv₂; dsimp [extremalColoring₁] at hv; omega
        · have hb₂ : b₂ = 1 := by fin_cases b₂ <;>
            [(exfalso; rw [hv₂_eq] at hψv₂; change (1 : Fin 3) = 2 at hψv₂; cases hψv₂); rfl]
          subst hb₂; have hs : s₁ = s₂ := heslice.elim
            (fun ⟨hU₁, _⟩ ↦ (inr_mem_extremalU₁_iff.mp (hU₁ (hv₁_eq ▸ hv₁e))).trans
              (inr_mem_extremalU₁_iff.mp (hU₁ (hv₂_eq ▸ hv₂e))).symm)
            (fun ⟨hU₂, _⟩ ↦ (inr_mem_extremalU₂_iff.mp (hU₂ (hv₁_eq ▸ hv₁e))).trans
              (inr_mem_extremalU₂_iff.mp (hU₂ (hv₂_eq ▸ hv₂e))).symm)
          subst hs; refine ⟨a, s₁, c₁, c₂, (eq_of_subset_of_card_le (fun w hw ↦ by
            simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
            exacts [hv₀_eq ▸ hv₀e, hv₁_eq ▸ hv₁e, hv₂_eq ▸ hv₂e])
            (by rw [card_triple_three_two, hecard])).symm⟩
    · exfalso; rw [hv₀_eq] at hψv₀; fin_cases b₀ <;>
        [exact absurd hψv₀ (by change (1 : Fin 3) ≠ 0; decide);
         exact absurd hψv₀ (by change (2 : Fin 3) ≠ 0; decide)]
  · rintro ⟨a, s, c₁, c₂, rfl⟩
    have hinj : Set.InjOn (extremalColoring₁ (by omega : 2 ≤ 3))
        (({Sum.inl (0, a), Sum.inr (0, s, c₁), Sum.inr (1, s, c₂)} :
          Finset (ExtremalVertex 3 2 m)) : Set (ExtremalVertex 3 2 m)) := by
      intro x hx y hy hEq; simp only [mem_coe, mem_insert, mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
        first | rfl | (simp [extremalColoring₁] at hEq)
    refine ⟨card_triple_three_two a s c₁ c₂, ?_⟩
    rcases (show s = 0 ∨ s = 1 by fin_cases s <;> simp) with rfl | rfl
    · exact Or.inl ⟨fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
        exacts [inl_mem_extremalU₁, inr_mem_extremalU₁_iff.mpr rfl, inr_mem_extremalU₁_iff.mpr rfl],
        hinj⟩
    · exact Or.inr ⟨fun w hw ↦ by
        simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl | rfl
        exacts [inl_mem_extremalU₂, inr_mem_extremalU₂_iff.mpr rfl, inr_mem_extremalU₂_iff.mpr rfl],
        hinj⟩

private lemma degree_extremalHypergraph_three_three_two {m : ℕ} (v : ExtremalVertex 3 2 m) :
    (extremalHypergraph 3 3 2 m).degree v = 2 * m ^ 2 := by
  let H := extremalHypergraph 3 3 2 m
  have h2_floor : ⌊(2 : ℝ) * (m : ℝ)⌋₊ = 2 * m := nat_floor_natCast_mul 2 m
  rw [degree_def]; rcases v with ⟨i, a⟩ | ⟨b, s, c⟩
  · have hi0 : i = 0 := Fin.ext (by omega); subst hi0
    let f : Fin 2 × Fin m × Fin m → Finset (ExtremalVertex 3 2 m) :=
      fun (s, c₁, c₂) ↦ {Sum.inl (0, a), Sum.inr (0, s, c₁), Sum.inr (1, s, c₂)}
    have hinj : Function.Injective f := by
      rintro ⟨s₁, c₁, c₂⟩ ⟨s₂, d₁, d₂⟩ hEq
      have h0 : (Sum.inr (0, s₁, c₁) : ExtremalVertex 3 2 m) ∈ f (s₂, d₁, d₂) := hEq ▸ by simp [f]
      have h1 : (Sum.inr (1, s₁, c₂) : ExtremalVertex 3 2 m) ∈ f (s₂, d₁, d₂) := hEq ▸ by simp [f]
      simp only [f, mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at h0 h1
      rcases h0 with h | ⟨_, rfl, rfl⟩ | ⟨h01, _⟩ <;>
        [cases h; rcases h1 with h | ⟨h10, _⟩ | ⟨_, _, rfl⟩ <;>
          [cases h; exact absurd h10 (by decide); rfl]; exact absurd h01 (by decide)]
    have hEq_set : H.incEdges (Sum.inl (0, a)) = Finset.univ.image f := by
      ext e; rw [mem_incEdges_iff, mem_extremalHypergraph_three_three_two_edges_iff, mem_image]
      constructor
      · rintro ⟨⟨a', s, c₁, c₂, rfl⟩, ha_mem⟩
        simp only [mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq] at ha_mem
        rcases ha_mem with ⟨_, rfl⟩ | h | h <;>
          [exact ⟨(s, c₁, c₂), mem_univ _, rfl⟩; cases h; cases h]
      · rintro ⟨⟨s, c₁, c₂⟩, _, rfl⟩; exact ⟨⟨a, s, c₁, c₂, rfl⟩, mem_insert_self _ _⟩
    rw [hEq_set, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_fin]; ring
  · let g : Fin ⌊(2 : ℝ) * (m : ℝ)⌋₊ × Fin m → Finset (ExtremalVertex 3 2 m) :=
      fun (a, c') ↦ {Sum.inr (b, s, c), Sum.inl (0, a), Sum.inr (1 - b, s, c')}
    have hinj : Function.Injective g := by
      rintro ⟨a₁, c₁'⟩ ⟨a₂, c₂'⟩ hEq
      have hL : (Sum.inl (0, a₁) : ExtremalVertex 3 2 m) ∈ g (a₂, c₂') := hEq ▸ by simp [g]
      have hR : (Sum.inr (1 - b, s, c₁') : ExtremalVertex 3 2 m) ∈ g (a₂, c₂') := hEq ▸ by simp [g]
      have hb_ne : (1 - b : Fin 2) ≠ b := (by fin_cases b <;> decide)
      simp only [g, mem_insert, mem_singleton, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq] at hL hR
      rcases hL with h | ⟨_, rfl⟩ | h <;>
        [cases h; rcases hR with ⟨hb, _⟩ | h | ⟨_, _, rfl⟩ <;>
          [exact absurd hb hb_ne; cases h; rfl]; cases h]
    have hEq_set : H.incEdges (Sum.inr (b, s, c)) = Finset.univ.image g := by
      ext e; rw [mem_incEdges_iff, mem_extremalHypergraph_three_three_two_edges_iff, mem_image]
      constructor
      · rintro ⟨⟨a, s', c₁, c₂, rfl⟩, hv_mem⟩
        simp only [mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hv_mem
        rcases hv_mem with h | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> [cases h;
          exact ⟨(a, c₂), mem_univ _, by dsimp [g]; ext w; simp [mem_insert, mem_singleton]; tauto⟩;
          exact ⟨(a, c₁), mem_univ _, by dsimp [g]; ext w; simp [mem_insert, mem_singleton]; tauto⟩]
      · rintro ⟨⟨a, c'⟩, _, rfl⟩
        refine ⟨⟨a, s, (if b = 0 then c else c'), (if b = 0 then c' else c), ?_⟩,
          mem_insert_self _ _⟩
        fin_cases b <;> (dsimp [g]; ext w; simp only [mem_insert, mem_singleton]; tauto)
    rw [hEq_set, card_image_of_injective _ hinj, card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_fin, h2_floor]; ring

/-- Exact minimum positive $1$-degree of $\mathcal{H}_{3,3}(2, m)$:
$\delta_1^+(\mathcal{H}_{3,3}(2, m)) = 2 m^2$ for $1 \le m$. -/
theorem minPosDegree_extremalHypergraph_three_three_two {m : ℕ} (hm : 1 ≤ m) :
    minPosDegree (extremalHypergraph 3 3 2 m) 1 = 2 * m ^ 2 := by
  have : Nonempty (ExtremalVertex 3 2 m) := ⟨Sum.inr (0, 0, ⟨0, hm⟩)⟩
  have hno : HasNoIsolatedVertices (extremalHypergraph 3 3 2 m) :=
    extremalHypergraph_hasNoIsolatedVertices (by omega) le_rfl hm
      (Or.inr (one_le_nat_floor_mul (by norm_num) hm))
  rw [minPosDegree_one_eq_minDegree (by omega) hno]
  exact le_antisymm ((extremalHypergraph 3 3 2 m).minDegree_le_degree _ |>.trans_eq
      (degree_extremalHypergraph_three_three_two (Sum.inr (0, 0, ⟨0, hm⟩))))
    (le_minDegree_of_forall_le_degree fun v ↦ (degree_extremalHypergraph_three_three_two v).ge)

end DegreeEvaluations

/-! ### 4. Threshold lower bounds, optimality witnesses, and Conjecture 4.3 -/

section ThresholdLowerBounds

/-- Lower bound $\frac{k - r + 1}{k + 2} \le \Phi_{k,r}$ for $2 \le r \le k$. -/
theorem div_k_add_two_le_phiCodegree {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    ((k : ℝ) - r + 1) / (k + 2) ≤ phiCodegree k r := by
  have hk : 2 ≤ k := (by omega)
  refine le_phiCodegree_of_counterexample hr hrk
    (by rw [card_extremalVertex_one hk 1, mul_one]; omega)
    (extremalHypergraph_isKPartite hk 1 1) (extremalHypergraph_hasNoIsolatedVertices hr hrk
      le_rfl (Or.inr (one_le_nat_floor_mul le_rfl le_rfl)))
    (not_isUniquelyKColorable_extremalHypergraph hk le_rfl) ?_
  rw [minPosCodegree_extremalHypergraph_one hr hrk le_rfl, mul_one, card_extremalVertex_one hk 1,
    mul_one, show ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - r + 1 by
      rw [Nat.cast_add, Nat.cast_sub hrk]; push_cast; ring,
    Nat.cast_add, show ((2 : ℕ) : ℝ) = 2 by norm_num, div_mul_cancel₀ _ (by positivity)]

/-- Lower bound $\frac{3k - 3r + 1}{3k - 2} \le \Phi_{k,r}$ for $2 \le r \le k$. -/
theorem div_three_k_sub_two_le_phiCodegree {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    (3 * (k : ℝ) - 3 * r + 1) / (3 * k - 2) ≤ phiCodegree k r := by
  have hk : 2 ≤ k := (by omega)
  refine le_phiCodegree_of_counterexample hr hrk
    (by rw [card_extremalVertex_three hk 1, mul_one]; omega)
    (extremalHypergraph_isKPartite hk 3 1) (extremalHypergraph_hasNoIsolatedVertices hr hrk
      le_rfl (Or.inr (one_le_nat_floor_mul (by norm_num) le_rfl)))
    (not_isUniquelyKColorable_extremalHypergraph hk le_rfl) ?_
  rw [minPosCodegree_extremalHypergraph_three hr hrk le_rfl, mul_one,
    card_extremalVertex_three hk 1, mul_one]
  have hk' : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk)
  rw [show ((3 * k - 3 * r + 1 : ℕ) : ℝ) = 3 * (k : ℝ) - 3 * r + 1 by
      rw [Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring,
    show ((3 * k - 2 : ℕ) : ℝ) = 3 * (k : ℝ) - 2 by rw [Nat.cast_sub (by omega)]; push_cast; ring,
    div_mul_cancel₀ _ (by linarith)]

/-- Combined lower bound $\max\left\{\frac{k - r + 1}{k + 2},\ \frac{3k - 3r + 1}{3k - 2}\right\}
\le \Phi_{k,r}$ for $2 \le r \le k$. -/
theorem max_le_phiCodegree {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) :
    max (((k : ℝ) - r + 1) / (k + 2)) ((3 * (k : ℝ) - 3 * r + 1) / (3 * k - 2)) ≤
      phiCodegree k r :=
  max_le (div_k_add_two_le_phiCodegree hr hrk) (div_three_k_sub_two_le_phiCodegree hr hrk)

/-- The extremal $2$-uniform construction $\mathcal{H}_{k,2}(\alpha, m)$ realized as a
`SimpleGraph`. -/
def extremalSimpleGraph (k : ℕ) (α : ℝ) (m : ℕ) : SimpleGraph (ExtremalVertex k α m) where
  Adj u v := u ≠ v ∧ ({u, v} : Finset (ExtremalVertex k α m)) ∈ (extremalHypergraph k 2 α m).edges
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Finset.pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `extremalSimpleGraph`. -/
lemma extremalSimpleGraph_adj_iff (k : ℕ) (α : ℝ) (m : ℕ) (u v : ExtremalVertex k α m) :
    (extremalSimpleGraph k α m).Adj u v ↔
      u ≠ v ∧ ({u, v} : Finset (ExtremalVertex k α m)) ∈ (extremalHypergraph k 2 α m).edges :=
  Iff.rfl

noncomputable instance (k : ℕ) (α : ℝ) (m : ℕ) : DecidableRel (extremalSimpleGraph k α m).Adj :=
  fun _ _ ↦ decidable_of_iff' _ (extremalSimpleGraph_adj_iff k α m _ _)

/-- `(extremalSimpleGraph k α m).toUniformHypergraph = extremalHypergraph k 2 α m`. -/
@[simp] theorem toUniformHypergraph_extremalSimpleGraph (k : ℕ) (α : ℝ) (m : ℕ) :
    (extremalSimpleGraph k α m).toUniformHypergraph = extremalHypergraph k 2 α m := by
  ext e; rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff]
  refine ⟨fun ⟨hclique, hecard⟩ ↦ ?_, fun he ↦ ?_⟩
  · rcases card_eq_two.mp hecard with ⟨u, v, huv, rfl⟩
    exact (hclique (mem_coe.mpr (mem_insert_self u {v}))
      (mem_coe.mpr (mem_insert_of_mem (mem_singleton_self v))) huv).2
  · have hecard : #e = 2 := (extremalHypergraph k 2 α m).edge_card e he
    refine ⟨fun u hu v hv huv ↦ ⟨huv, ?_⟩, hecard⟩
    rcases card_eq_two.mp hecard with ⟨a, b, _, rfl⟩
    rcases mem_insert.mp (mem_coe.mp hu) with rfl | hu' <;>
      rcases mem_insert.mp (mem_coe.mp hv) with rfl | hv' <;>
      [exact absurd rfl huv; (rw [mem_singleton.mp hv']; exact he);
       (rw [mem_singleton.mp hu', Finset.pair_comm]; exact he);
       (rw [mem_singleton.mp hu', mem_singleton.mp hv'] at huv; exact absurd rfl huv)]

/-- `extremalSimpleGraph k α m` is $k$-colorable when $2 \le k$. -/
theorem extremalSimpleGraph_colorable {k : ℕ} (hk : 2 ≤ k) (α : ℝ) (m : ℕ) :
    (extremalSimpleGraph k α m).Colorable k := by
  refine ⟨SimpleGraph.Coloring.mk (extremalColoring₁ hk) fun {u v} hadj ↦ ?_⟩
  have hinj := (extremalColoring₁_isHom hk).injOn hadj.2
  exact fun hEq ↦ hadj.1
    (hinj (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v)) hEq)

/-- Exact minimum degree of `extremalSimpleGraph k 3 m`: $\delta(G) = (3k - 5)m$ ($2 \le k$,
$m \ge 1$). -/
theorem minDegree_extremalSimpleGraph_three {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    (extremalSimpleGraph k 3 m).minDegree = (3 * k - 5) * m := by
  have : Nonempty (ExtremalVertex k 3 m) := ⟨Sum.inr (0, 0, ⟨0, hm⟩)⟩
  have hno : HasNoIsolatedVertices (extremalSimpleGraph k 3 m).toUniformHypergraph :=
    (toUniformHypergraph_extremalSimpleGraph k 3 m).symm ▸ extremalHypergraph_hasNoIsolatedVertices
      le_rfl hk hm (Or.inr (one_le_nat_floor_mul (by norm_num) hm))
  rw [← minPosCodegree_toUniformHypergraph_eq_minDegree (extremalSimpleGraph k 3 m) hno,
    toUniformHypergraph_extremalSimpleGraph, minPosCodegree_extremalHypergraph_three le_rfl hk hm,
    show 3 * k - 3 * 2 + 1 = 3 * k - 5 by omega]

private lemma toUniformHypergraph_comap_eq {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (G0 : SimpleGraph V) [DecidableRel G0.Adj] (φ : V ≃ W)
    (G : SimpleGraph W) [DecidableRel G.Adj]
    (hAdj : ∀ u v, G.Adj u v ↔ G0.Adj (φ.symm u) (φ.symm v)) :
    G.toUniformHypergraph = G0.toUniformHypergraph.mapEquiv φ := by
  ext e; rw [SimpleGraph.mem_toUniformHypergraph_edges, SimpleGraph.isNClique_iff,
    SimpleGraph.isClique_iff, mem_mapEquiv_edges_iff, SimpleGraph.mem_toUniformHypergraph_edges,
    SimpleGraph.isNClique_iff, SimpleGraph.isClique_iff]
  refine ⟨fun ⟨hclique, hecard⟩ ↦ ⟨fun u hu v hv huv ↦ ?_, by simpa using hecard⟩,
    fun ⟨hclique, hecard⟩ ↦ ⟨fun u hu v hv huv ↦ ?_, by simpa using hecard⟩⟩
  · rcases mem_map.mp (mem_coe.mp hu) with ⟨u', hu', rfl⟩
    rcases mem_map.mp (mem_coe.mp hv) with ⟨v', hv', rfl⟩
    simpa [hAdj] using hclique hu' hv' (fun hEq ↦ huv (congrArg φ.symm hEq))
  · exact (hAdj u v).mpr (hclique (mem_map.mpr ⟨u, mem_coe.mp hu, rfl⟩)
      (mem_map.mpr ⟨v, mem_coe.mp hv, rfl⟩) (fun hEq ↦ huv (φ.symm.injective hEq)))

private lemma real_three_mul_ratio {k r m : ℕ} (hk : 2 ≤ k) (hrk : r ≤ k) :
    (((3 * k - 3 * r + 1) * m : ℕ) : ℝ) =
      (3 * (k : ℝ) - 3 * r + 1) / (3 * k - 2) * (((3 * k - 2) * m : ℕ) : ℝ) := by
  have hk' : (2 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast hk)
  rw [show (((3 * k - 2) * m : ℕ) : ℝ) = (3 * (k : ℝ) - 2) * (m : ℝ) by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring,
    show (((3 * k - 3 * r + 1) * m : ℕ) : ℝ) = (3 * (k : ℝ) - 3 * r + 1) * (m : ℝ) by
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega)]; push_cast; ring]
  field_simp [(by linarith : 3 * (k : ℝ) - 2 ≠ 0)]

/-- Explicit optimality family for $r = 2$, $k \ge 2$, $m \ge 1$: an $n = (3k - 2)m$-vertex
$k$-partite graph without isolated vertices and $\delta(G) = (3k - 5)m$ that is not uniquely
$k$-colorable. -/
theorem bollobas_extremal_witness {k m : ℕ} (hk : 2 ≤ k) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin ((3 * k - 2) * m))) (_ : DecidableRel G.Adj),
      k ≤ (3 * k - 2) * m ∧ G.Colorable k ∧ G.toUniformHypergraph.IsKPartite k ∧
      HasNoIsolatedVertices G.toUniformHypergraph ∧ G.minDegree = (3 * k - 5) * m ∧
      (G.minDegree : ℝ) = (3 * (k : ℝ) - 5) / (3 * k - 2) * (((3 * k - 2) * m : ℕ) : ℝ) ∧
      ¬ IsUniquelyKColorable k G.toUniformHypergraph := by
  classical
  let φ : ExtremalVertex k 3 m ≃ Fin ((3 * k - 2) * m) :=
    (Fintype.equivFin _).trans (finCongr (card_extremalVertex_three hk m))
  let G0 := extremalSimpleGraph k 3 m
  let G : SimpleGraph (Fin ((3 * k - 2) * m)) :=
    { Adj := fun u v ↦ G0.Adj (φ.symm u) (φ.symm v), symm := ⟨fun _ _ h ↦ G0.symm.symm _ _ h⟩,
      loopless := ⟨fun _ h ↦ G0.loopless.irrefl _ h⟩ }
  have htoU : G.toUniformHypergraph = G0.toUniformHypergraph.mapEquiv φ :=
    toUniformHypergraph_comap_eq G0 φ G fun _ _ ↦ Iff.rfl
  have hno : HasNoIsolatedVertices G.toUniformHypergraph := htoU ▸
    ((toUniformHypergraph_extremalSimpleGraph k 3 m).symm ▸
      extremalHypergraph_hasNoIsolatedVertices le_rfl hk hm
        (Or.inr (one_le_nat_floor_mul (by norm_num) hm))).mapEquiv φ
  have hcol_graph : G.Colorable k := by
    rcases extremalSimpleGraph_colorable hk 3 m with ⟨c⟩
    exact ⟨SimpleGraph.Coloring.mk (fun v ↦ c (φ.symm v)) fun hadj ↦ c.valid hadj⟩
  have : Nonempty (Fin ((3 * k - 2) * m)) := ⟨⟨0, Nat.mul_pos (by omega) hm⟩⟩
  have hmin : G.minDegree = (3 * k - 5) * m := by
    rw [← minPosCodegree_toUniformHypergraph_eq_minDegree G hno, htoU, minPosCodegree_mapEquiv,
      toUniformHypergraph_extremalSimpleGraph, minPosCodegree_extremalHypergraph_three le_rfl hk hm,
      show 3 * k - 3 * 2 + 1 = 3 * k - 5 by omega]
  have hmin_real : (G.minDegree : ℝ) =
      (3 * (k : ℝ) - 5) / (3 * k - 2) * (((3 * k - 2) * m : ℕ) : ℝ) := by
    have hrat := real_three_mul_ratio (k := k) (r := 2) (m := m) hk hk
    rw [show 3 * (k : ℝ) - 3 * ((2 : ℕ) : ℝ) + 1 = 3 * (k : ℝ) - 5 by push_cast; ring] at hrat
    rwa [hmin, show 3 * k - 5 = 3 * k - 3 * 2 + 1 by omega]
  exact ⟨G, inferInstance, (by omega : k ≤ 3 * k - 2).trans (Nat.le_mul_of_pos_right _ hm),
    hcol_graph,
    by rw [htoU, isKPartite_mapEquiv_iff, toUniformHypergraph_extremalSimpleGraph]
       exact extremalHypergraph_isKPartite hk 3 m, hno, hmin, hmin_real,
    by rw [htoU, isUniquelyKColorable_mapEquiv_iff, toUniformHypergraph_extremalSimpleGraph]
       exact not_isUniquelyKColorable_extremalHypergraph hk hm⟩

/-- Optimality of the graph threshold $\frac{3k - 5}{3k - 2}$: for every $k \ge 2$ and every
$c < \frac{3k - 5}{3k - 2}$, there exist arbitrarily large $n$-vertex $k$-colorable graphs without
isolated vertices satisfying $\delta(G) > c \cdot n$ that are not uniquely $k$-colorable. -/
theorem bollobas_threshold_optimal {k : ℕ} (hk : 2 ≤ k) {c : ℝ}
    (hc : c < (3 * (k : ℝ) - 5) / (3 * k - 2)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (G : SimpleGraph (Fin ((3 * k - 2) * m))) (_ : DecidableRel G.Adj),
      k ≤ (3 * k - 2) * m ∧ G.Colorable k ∧ G.toUniformHypergraph.IsKPartite k ∧
      HasNoIsolatedVertices G.toUniformHypergraph ∧
      c * (((3 * k - 2) * m : ℕ) : ℝ) < (G.minDegree : ℝ) ∧
      ¬ IsUniquelyKColorable k G.toUniformHypergraph := by
  rcases bollobas_extremal_witness hk hm with ⟨G, decG, hkn, hcg, hcH, hno, _, hmin_real, hnot⟩
  exact ⟨G, decG, hkn, hcg, hcH, hno, hmin_real ▸ mul_lt_mul_of_pos_right hc
    (by exact_mod_cast (by omega : 0 < (3 * k - 2) * m)), hnot⟩

/-- Explicit optimality family for the $\frac{k - r + 1}{k + 2}$ codegree bound ($2 \le r \le k$,
$m \ge 1$). -/
theorem main_extremal_witness_one {k r m : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m) :
    ∃ H : UniformHypergraph r (Fin ((k + 2) * m)),
      k ≤ (k + 2) * m ∧ H.IsKPartite k ∧ HasNoIsolatedVertices H ∧
      H.minPosCodegree = (k - r + 1) * m ∧
      (H.minPosCodegree : ℝ) = ((k : ℝ) - r + 1) / (k + 2) * (((k + 2) * m : ℕ) : ℝ) ∧
      ¬ IsUniquelyKColorable k H := by
  have hk : 2 ≤ k := (by omega)
  let φ : ExtremalVertex k 1 m ≃ Fin ((k + 2) * m) :=
    (Fintype.equivFin _).trans (finCongr (card_extremalVertex_one hk m))
  let H := (extremalHypergraph k r 1 m).mapEquiv φ
  have hmin : H.minPosCodegree = (k - r + 1) * m :=
    (minPosCodegree_mapEquiv _ _).trans (minPosCodegree_extremalHypergraph_one hr hrk hm)
  have hmin_real : (H.minPosCodegree : ℝ) =
      ((k : ℝ) - r + 1) / (k + 2) * (((k + 2) * m : ℕ) : ℝ) := by
    rw [hmin, show (((k + 2) * m : ℕ) : ℝ) = ((k : ℝ) + 2) * (m : ℝ) by push_cast; ring,
      show (((k - r + 1) * m : ℕ) : ℝ) = ((k : ℝ) - r + 1) * (m : ℝ) by
        rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hrk]; push_cast; ring]
    field_simp [(by positivity : (k : ℝ) + 2 ≠ 0)]
  exact ⟨H, by nlinarith,
    (isKPartite_mapEquiv_iff φ _).mpr (extremalHypergraph_isKPartite hk 1 m),
    (extremalHypergraph_hasNoIsolatedVertices hr hrk hm
      (Or.inr (one_le_nat_floor_mul le_rfl hm))).mapEquiv φ, hmin, hmin_real,
    (isUniquelyKColorable_mapEquiv_iff φ _).not.mpr
      (not_isUniquelyKColorable_extremalHypergraph hk hm)⟩

/-- Explicit optimality family for the $\frac{3k - 3r + 1}{3k - 2}$ codegree bound ($2 \le r \le k$,
$m \ge 1$). -/
theorem main_extremal_witness_three {k r m : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) (hm : 1 ≤ m) :
    ∃ H : UniformHypergraph r (Fin ((3 * k - 2) * m)),
      k ≤ (3 * k - 2) * m ∧ H.IsKPartite k ∧ HasNoIsolatedVertices H ∧
      H.minPosCodegree = (3 * k - 3 * r + 1) * m ∧
      (H.minPosCodegree : ℝ) =
        (3 * (k : ℝ) - 3 * r + 1) / (3 * k - 2) * (((3 * k - 2) * m : ℕ) : ℝ) ∧
      ¬ IsUniquelyKColorable k H := by
  have hk : 2 ≤ k := (by omega)
  let φ : ExtremalVertex k 3 m ≃ Fin ((3 * k - 2) * m) :=
    (Fintype.equivFin _).trans (finCongr (card_extremalVertex_three hk m))
  let H := (extremalHypergraph k r 3 m).mapEquiv φ
  have hmin : H.minPosCodegree = (3 * k - 3 * r + 1) * m :=
    (minPosCodegree_mapEquiv _ _).trans (minPosCodegree_extremalHypergraph_three hr hrk hm)
  exact ⟨H, (by omega : k ≤ 3 * k - 2).trans (Nat.le_mul_of_pos_right _ hm),
    (isKPartite_mapEquiv_iff φ _).mpr (extremalHypergraph_isKPartite hk 3 m),
    (extremalHypergraph_hasNoIsolatedVertices hr hrk hm
      (Or.inr (one_le_nat_floor_mul (by norm_num) hm))).mapEquiv φ,
    hmin, hmin ▸ real_three_mul_ratio hk hrk,
    (isUniquelyKColorable_mapEquiv_iff φ _).not.mpr
      (not_isUniquelyKColorable_extremalHypergraph hk hm)⟩

/-- Optimality of the constant $\frac{k - r + 1}{k + 2}$ for every $2 \le r \le k$. -/
theorem main_threshold_optimal_one {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {c : ℝ}
    (hc : c < ((k : ℝ) - r + 1) / (k + 2)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : UniformHypergraph r (Fin ((k + 2) * m)),
      k ≤ (k + 2) * m ∧ H.IsKPartite k ∧ HasNoIsolatedVertices H ∧
      c * (((k + 2) * m : ℕ) : ℝ) < (H.minPosCodegree : ℝ) ∧ ¬ IsUniquelyKColorable k H := by
  rcases main_extremal_witness_one hr hrk hm with ⟨H, hkn, hcol, hno, _, hmin_real, hnot⟩
  exact ⟨H, hkn, hcol, hno, hmin_real ▸ mul_lt_mul_of_pos_right hc (by positivity), hnot⟩

/-- Optimality of the constant $\frac{3k - 3r + 1}{3k - 2}$ for every $2 \le r \le k$. -/
theorem main_threshold_optimal_three {k r : ℕ} (hr : 2 ≤ r) (hrk : r ≤ k) {c : ℝ}
    (hc : c < (3 * (k : ℝ) - 3 * r + 1) / (3 * k - 2)) (m : ℕ) (hm : 1 ≤ m) :
    ∃ H : UniformHypergraph r (Fin ((3 * k - 2) * m)),
      k ≤ (3 * k - 2) * m ∧ H.IsKPartite k ∧ HasNoIsolatedVertices H ∧
      c * (((3 * k - 2) * m : ℕ) : ℝ) < (H.minPosCodegree : ℝ) ∧ ¬ IsUniquelyKColorable k H := by
  rcases main_extremal_witness_three hr hrk hm with ⟨H, hkn, hcol, hno, _, hmin_real, hnot⟩
  exact ⟨H, hkn, hcol, hno, hmin_real ▸ mul_lt_mul_of_pos_right hc
    (by exact_mod_cast (by omega : 0 < (3 * k - 2) * m)), hnot⟩

/-- Lower bound $\binom{k - i}{r - i} \left(\frac{1}{k + 2}\right)^{r - i} \le \Phi_{k,r,i}$ for
$1 \le i < r \le k$. -/
theorem choose_mul_pow_le_phiIDegree {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r) (hrk : r ≤ k) :
    ((k - i).choose (r - i) : ℝ) * (1 / ((k : ℝ) + 2)) ^ (r - i) ≤ phiIDegree k r i := by
  have hk : 2 ≤ k := (by omega)
  have hcard : Fintype.card (ExtremalVertex k 1 1) = k + 2 :=
    (by rw [card_extremalVertex_one hk 1, mul_one])
  refine le_phiIDegree_of_counterexample hi hir hrk (by rw [hcard]; omega)
    (extremalHypergraph_isKPartite hk 1 1)
    (extremalHypergraph_hasNoIsolatedVertices (by omega) hrk le_rfl
      (Or.inr (one_le_nat_floor_mul le_rfl le_rfl)))
    (not_isUniquelyKColorable_extremalHypergraph hk le_rfl) ?_
  rw [minPosDegree_extremalHypergraph_one hi hir hrk le_rfl, one_pow, mul_one, hcard,
    Nat.cast_add, show ((2 : ℕ) : ℝ) = 2 by norm_num, div_pow, one_pow, mul_assoc,
    one_div_mul_cancel (by positivity), mul_one]

/-- Lower bound $\frac{1}{18} \le \Phi_{3,3,1}$ from $\mathcal{H}_{3,3}(2, 1)$. -/
theorem one_div_eighteen_le_phiIDegree_three_three_one : (1 : ℝ) / 18 ≤ phiIDegree 3 3 1 := by
  refine le_phiIDegree_of_counterexample le_rfl (by omega) le_rfl
    (by rw [card_extremalVertex_three_two 1, mul_one]; omega)
    (extremalHypergraph_isKPartite (by omega) 2 1)
    (extremalHypergraph_hasNoIsolatedVertices (by omega) le_rfl le_rfl
      (Or.inr (one_le_nat_floor_mul (by norm_num) le_rfl)))
    (not_isUniquelyKColorable_extremalHypergraph (by omega) le_rfl) ?_
  rw [minPosDegree_extremalHypergraph_three_three_two le_rfl, card_extremalVertex_three_two 1,
    mul_one]; norm_num

/-! ### 5. Normalized $i$-degree ratio set and Conjecture 4.3 -/

/-- Set of normalized positive minimum $i$-degrees $\delta_i^+(\mathcal{H}_{k,r}(\alpha, m)) /
v(\mathcal{H}_{k,r}(\alpha, m))^{r - i}$ for $\alpha > 0$ and $m \ge 1$. -/
def extremalIDegreeRatioSet (k r i : ℕ) : Set ℝ :=
  {x : ℝ | ∃ (α : ℝ) (m : ℕ), 0 < α ∧ 1 ≤ m ∧
    x = (minPosDegree (extremalHypergraph k r α m) i : ℝ) /
      (Fintype.card (ExtremalVertex k α m) : ℝ) ^ (r - i)}

/-- Definitional unfolding of `extremalIDegreeRatioSet k r i`. -/
lemma extremalIDegreeRatioSet_def (k r i : ℕ) : extremalIDegreeRatioSet k r i =
    {x : ℝ | ∃ (α : ℝ) (m : ℕ), 0 < α ∧ 1 ≤ m ∧
      x = (minPosDegree (extremalHypergraph k r α m) i : ℝ) /
        (Fintype.card (ExtremalVertex k α m) : ℝ) ^ (r - i)} := by rfl

/-- Membership characterization of `extremalIDegreeRatioSet k r i`. -/
@[simp, grind =] lemma mem_extremalIDegreeRatioSet_iff {k r i : ℕ} {x : ℝ} :
    x ∈ extremalIDegreeRatioSet k r i ↔ ∃ (α : ℝ) (m : ℕ), 0 < α ∧ 1 ≤ m ∧
      x = (minPosDegree (extremalHypergraph k r α m) i : ℝ) /
        (Fintype.card (ExtremalVertex k α m) : ℝ) ^ (r - i) := by rfl

/-- `extremalIDegreeRatioSet k r i` is nonempty. -/
theorem extremalIDegreeRatioSet_nonempty (k r i : ℕ) : (extremalIDegreeRatioSet k r i).Nonempty :=
  ⟨_, mem_extremalIDegreeRatioSet_iff.mpr ⟨1, 1, zero_lt_one, le_rfl, rfl⟩⟩

/-- `extremalIDegreeRatioSet k r i` is bounded above by $1$. -/
theorem bddAbove_extremalIDegreeRatioSet (k r i : ℕ) :
    BddAbove (extremalIDegreeRatioSet k r i) := by
  refine ⟨1, fun x hx ↦ ?_⟩; rcases mem_extremalIDegreeRatioSet_iff.mp hx with ⟨α, m, _, hm, rfl⟩
  rw [div_le_one (pow_pos (Nat.cast_pos.mpr (by rw [card_extremalVertex]; omega)) (r - i))]
  exact_mod_cast minPosDegree_le_pow_card (extremalHypergraph k r α m) i

/-- Every normalized $i$-degree ratio from $\mathcal{H}_{k,r}(\alpha, m)$ is at most
$\Phi_{k,r,i}$. -/
theorem extremalIDegreeRatioSet_le_phiIDegree {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r)
    (hrk : r ≤ k) : ∀ x ∈ extremalIDegreeRatioSet k r i, x ≤ phiIDegree k r i := by
  intro x hx; rcases mem_extremalIDegreeRatioSet_iff.mp hx with ⟨α, m, _, hm, rfl⟩
  have hk : 2 ≤ k := (by omega)
  have hden_pos : (0 : ℝ) < (Fintype.card (ExtremalVertex k α m) : ℝ) ^ (r - i) :=
    pow_pos (Nat.cast_pos.mpr (by rw [card_extremalVertex]; omega)) (r - i)
  by_cases hα : k = 2 ∨ 1 ≤ ⌊α * (m : ℝ)⌋₊
  · refine le_phiIDegree_of_counterexample hi hir hrk (k_le_card_extremalVertex hk hm hα)
      (extremalHypergraph_isKPartite hk α m)
      (extremalHypergraph_hasNoIsolatedVertices (by omega) hrk hm hα)
      (not_isUniquelyKColorable_extremalHypergraph hk hm) ?_
    rw [div_mul_cancel₀ _ hden_pos.ne']
  · push Not at hα; have hfloor0 : ⌊α * (m : ℝ)⌋₊ = 0 := (by omega)
    by_cases hr3 : 3 ≤ r
    · have hed_empty : (extremalHypergraph k r α m).edges = ∅ := eq_empty_iff_forall_notMem.mpr
        fun e he ↦ by
          rcases (mem_extremalHypergraph_edges_iff hk).mp he with ⟨hecard, heslice⟩
          have him_sub : e.image (extremalColoring₁ hk) ⊆
              ({⟨k - 2, by omega⟩, ⟨k - 1, by omega⟩} : Finset (Fin k)) := fun c hc ↦ by
            rcases mem_image.mp hc with ⟨v, _, rfl⟩; rcases v with ⟨_, a⟩ | ⟨b, s, d⟩ <;>
              [exact absurd (Nat.lt_of_lt_of_eq a.2 hfloor0) (Nat.not_lt_zero _);
               (simp only [extremalColoring₁_inr, mem_insert, mem_singleton]; split_ifs <;> simp)]
          have hle2 := (card_image_of_injOn (heslice.elim And.right And.right)).symm.trans_le
            ((card_le_card him_sub).trans card_le_two)
          omega
      have hsh_empty : ((extremalHypergraph k r α m).iterShadowHypergraph (r - i)).edges = ∅ := by
        rw [edges_iterShadowHypergraph, hed_empty, Function.iterate_fixed Finset.shadow_empty]
      rw [minPosDegree_of_iterShadowHypergraph_eq_empty hsh_empty, Nat.cast_zero, zero_div]
      exact phiIDegree_nonneg hi hir hrk
    · have hr2 : r = 2 := (by omega); have hi1 : i = 1 := (by omega); subst hr2 hi1
      have hmin_le : minPosDegree (extremalHypergraph k 2 α m) 1 ≤ m := by
        let x₀ : ExtremalVertex k α m := Sum.inr (0, 0, ⟨0, hm⟩)
        let y₀ : ExtremalVertex k α m := Sum.inr (1, 0, ⟨0, hm⟩)
        have hed0 : ({x₀, y₀} : Finset _) ∈ (extremalHypergraph k 2 α m).edges := by
          rw [Finset.pair_comm,
            ← mem_neighborhood_iff_insert_edges (r := 2) (by omega) (card_singleton x₀)]
          exact insert_mem_neighborhood_of_U hk (card_singleton x₀) le_rfl (by simp)
            (fun h ↦ by
              rcases mem_image.mp h with ⟨u, hu, hEq⟩; rw [mem_singleton.mp hu] at hEq
              have hv := congrArg Fin.val hEq; simp [x₀, y₀] at hv; omega)
            (Or.inl ⟨singleton_subset_iff.mpr (inr_mem_extremalU₁_iff.mpr rfl),
              inr_mem_extremalU₁_iff.mpr rfl⟩)
        have hSsh : ({x₀} : Finset _) ∈
            ((extremalHypergraph k 2 α m).iterShadowHypergraph (2 - 1)).edges :=
          (mem_iterShadowHypergraph_edges_iff (by omega)).mpr ⟨card_singleton x₀, {x₀, y₀}, hed0,
            singleton_subset_iff.mpr (mem_insert_self x₀ {y₀})⟩
        have hsub : (extremalHypergraph k 2 α m).incEdges x₀ ⊆
            (extremalPartR k α m 1 0).image (fun w ↦ {x₀, w}) := fun e he ↦ by
          rcases mem_incEdges_iff.mp he with ⟨heH, hx₀e⟩
          have hecard : #e = 2 := (extremalHypergraph k 2 α m).edge_card e heH
          rcases card_eq_one.mp (by rw [card_erase_of_mem hx₀e, hecard] : #(e.erase x₀) = 1) with
            ⟨w, hw⟩
          have he_eq : e = {x₀, w} := by have := insert_erase hx₀e; rw [← this, hw, insert_eq]
          have hw_mem : w ∈ e := (by rw [he_eq]; exact mem_insert_of_mem (mem_singleton_self w))
          have hwx₀ : w ≠ x₀ := fun h ↦ by
            rw [he_eq, h, pair_eq_singleton, card_singleton] at hecard; omega
          rcases (mem_extremalHypergraph_edges_iff hk).mp heH with ⟨_, ⟨hU₁, hinj⟩ | ⟨hU₂, _⟩⟩
          · rcases hw_eq : w with ⟨_, a⟩ | ⟨b, s, c⟩
            · exact absurd (Nat.lt_of_lt_of_eq a.2 hfloor0) (Nat.not_lt_zero _)
            · have hb1 : b = 1 := by fin_cases b <;>
                [(exfalso; exact hwx₀ (hinj hw_mem hx₀e (by rw [hw_eq]; simp [x₀]))); rfl]
              exact mem_image.mpr ⟨w, hw_eq ▸ inr_mem_extremalPartR_iff.mpr
                ⟨hb1, inr_mem_extremalU₁_iff.mp (hU₁ (hw_eq ▸ hw_mem))⟩, he_eq.symm⟩
          · exfalso; exact absurd (inr_mem_extremalU₂_iff.mp (hU₂ hx₀e)) (by decide)
        exact (minPosDegree_le_card_setLink hSsh).trans <| by
          rw [(extremalHypergraph k 2 α m).card_edges_setLink_eq_codegree {x₀}, codegree_singleton,
            degree_def]
          exact (card_le_card hsub).trans (card_image_le.trans (card_extremalPartR k α m 1 0).le)
      have hx_le : (minPosDegree (extremalHypergraph k 2 α m) 1 : ℝ) /
          (Fintype.card (ExtremalVertex k α m) : ℝ) ^ (2 - 1) ≤ (1 : ℝ) / 4 := by
        rw [pow_one, show Fintype.card (ExtremalVertex k α m) = 4 * m by
            rw [card_extremalVertex, hfloor0, mul_zero, zero_add],
          Nat.cast_mul, show ((4 : ℕ) : ℝ) = 4 by norm_num]
        have hm_pos : (0 : ℝ) < (m : ℝ) := (by exact_mod_cast (by omega : 0 < m))
        exact (div_le_div_of_nonneg_right (by exact_mod_cast hmin_le :
          (minPosDegree (extremalHypergraph k 2 α m) 1 : ℝ) ≤ (m : ℝ))
            (by positivity)).trans_eq (by field_simp [hm_pos.ne'])
      have hquarter_le : (1 : ℝ) / 4 ≤ (3 * (k : ℝ) - 3 * ((2 : ℕ) : ℝ) + 1) / (3 * k - 2) := by
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := (by exact_mod_cast (by omega : 3 ≤ k))
        rw [div_le_div_iff₀ (by norm_num) (by linarith)]; norm_num; linarith
      exact hx_le.trans (hquarter_le.trans ((phiIDegree_succ_self le_rfl).symm ▸
        div_three_k_sub_two_le_phiCodegree le_rfl hk))

/-- Supremum of `extremalIDegreeRatioSet k r i` is at most $\Phi_{k,r,i}$ ($1 \le i < r \le k$). -/
theorem sSup_extremalIDegreeRatioSet_le_phiIDegree {k r i : ℕ} (hi : 1 ≤ i) (hir : i < r)
    (hrk : r ≤ k) : sSup (extremalIDegreeRatioSet k r i) ≤ phiIDegree k r i :=
  csSup_le (extremalIDegreeRatioSet_nonempty k r i)
    (extremalIDegreeRatioSet_le_phiIDegree hi hir hrk)

/-- Conjecture proposing that for $k \ge r > i \ge 1$ with $k > \frac{4i+2}{3}$, $\Phi_{k,r,i}$
equals the supremum of normalized positive minimum $i$-degrees of $\mathcal{H}_{k,r}(\alpha, m)$. -/
def PosIDegreeConjecture : Prop :=
  ∀ ⦃k r i : ℕ⦄, 1 ≤ i → i < r → r ≤ k → (4 * (i : ℝ) + 2) / 3 < (k : ℝ) →
    phiIDegree k r i = sSup (extremalIDegreeRatioSet k r i)

/-- Definitional unfolding of `PosIDegreeConjecture`. -/
lemma posIDegreeConjecture_def : PosIDegreeConjecture =
    (∀ ⦃k r i : ℕ⦄, 1 ≤ i → i < r → r ≤ k → (4 * (i : ℝ) + 2) / 3 < (k : ℝ) →
      phiIDegree k r i = sSup (extremalIDegreeRatioSet k r i)) := by rfl

/-- Logical characterization of `PosIDegreeConjecture`. -/
@[grind =] lemma posIDegreeConjecture_iff : PosIDegreeConjecture ↔
    ∀ ⦃k r i : ℕ⦄, 1 ≤ i → i < r → r ≤ k → (4 * (i : ℝ) + 2) / 3 < (k : ℝ) →
      phiIDegree k r i = sSup (extremalIDegreeRatioSet k r i) := by rfl

/-- Natural-number inequality characterization of `PosIDegreeConjecture`. -/
theorem posIDegreeConjecture_iff_nat :
    PosIDegreeConjecture ↔ ∀ ⦃k r i : ℕ⦄, 1 ≤ i → i < r → r ≤ k → 4 * i + 2 < 3 * k →
      phiIDegree k r i = sSup (extremalIDegreeRatioSet k r i) := by
  rw [posIDegreeConjecture_iff]
  refine forall₃_congr fun k r i ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦
    forall_congr' fun _ ↦ imp_congr_left ?_
  rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 3),
    show (4 * (i : ℝ) + 2) = ((4 * i + 2 : ℕ) : ℝ) by push_cast; ring,
    show (k : ℝ) * 3 = ((3 * k : ℕ) : ℝ) by push_cast; ring]; exact_mod_cast Iff.rfl

end ThresholdLowerBounds
end Papers.arxiv_2409_01654

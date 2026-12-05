module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Charles Gong, "Minimizing Monochromatic
   Subgraphs of $K_{n,n}$", arXiv:2410.19076, https://arxiv.org/abs/2410.19076. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.EdgeColoring.LocalEdgeColoring
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Edge Colorings of $K_{n,n}$, Coloring Squares, and Empirical Proportions

Core definitions for minimizing the largest monochromatic subgraph (by touched vertex count)
in an $r$-edge coloring of the complete bipartite graph
$K_{n,n} = \mathrm{completeBipartiteGraph}\ (\mathrm{Fin}\ n)\ (\mathrm{Fin}\ n)$,
together with the coloring-square bijection and the empirical proportion constraints.

## Main declarations

- **Finite extremal quantity $g(n, r)$**: `touchCount`, `maxTouchCount`,
  `bipartiteMinMonoTouch`, and their characterization lemmas.
- **Coloring squares**: `coloringSquare`, `ofColoringSquare`, `coloringSquareEquiv`,
  `columnColorSet`, `rowColorSet`, the projection-count identity `touchCount_eq_card_proj_add`,
  and the Section 2 concrete bounds `bipartiteMinMonoTouch_four_two_le` and
  `bipartiteMinMonoTouch_two_le_of_even`.
- **Empirical proportions and coloring constraints**: `colColorProp`, `rowColorProp`,
  `colExactProp`, `rowExactProp`, `colorMarginal`, `IsColoringSolution`,
  `colColorProp_eq_colorMarginal`, `rowColorProp_eq_colorMarginal`, and
  `isColoringSolution_exactProp`.

## Source correspondence

Charles Gong, *Minimizing Monochromatic Subgraphs of $K_{n,n}$*, `arXiv:2410.19076`
(`duluth_paper.tex`):
- Section 1, Definition 1 (lines 40–46): `touchCount`, `maxTouchCount`,
  `bipartiteMinMonoTouch`.
- Section 2 (lines 118–220): `coloringSquare`, `ofColoringSquare`, `coloringSquareEquiv`,
  `columnColorSet`, `rowColorSet`, `touchCount_eq_card_proj_add`,
  `bipartiteMinMonoTouch_four_two_le`, `bipartiteMinMonoTouch_two_le_of_even`.
- Section 3, Definitions 2–5 and constraints (1)–(5) (lines 225–313): `colColorProp`,
  `rowColorProp`, `colExactProp`, `rowExactProp`, `colorMarginal`, `IsColoringSolution`,
  `colColorProp_eq_colorMarginal`, `rowColorProp_eq_colorMarginal`,
  `isColoringSolution_exactProp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2410_19076

open SimpleGraph

/-! ### Section 1: Edge Colorings of $K_{n,n}$ and $g(n, r)$ -/

/-- Number of vertices of $K_{n,n}$ touched by color `i` under edge coloring `f`. -/
noncomputable def touchCount {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) : ℕ :=
  {v : Fin n ⊕ Fin n | i ∈ f.incidentColorSet v}.ncard

/-- Unfolding identity for `touchCount`. -/
theorem touchCount_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    touchCount f i = {v : Fin n ⊕ Fin n | i ∈ f.incidentColorSet v}.ncard := by
  unfold touchCount
  rfl

/-- Maximum number of vertices of $K_{n,n}$ touched by any color in `Fin r`. -/
noncomputable def maxTouchCount {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) : ℕ :=
  Finset.univ.sup (touchCount f)

/-- Unfolding identity for `maxTouchCount`. -/
theorem maxTouchCount_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    maxTouchCount f = Finset.univ.sup (touchCount f) := by
  unfold maxTouchCount
  rfl

/-- Every color's touch count is at most `maxTouchCount f`. -/
theorem touchCount_le_maxTouchCount {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    touchCount f i ≤ maxTouchCount f := by
  rw [maxTouchCount_def]
  exact Finset.le_sup (f := touchCount f) (Finset.mem_univ i)

/-- `maxTouchCount f ≤ k` iff every color touches at most `k` vertices. -/
@[simp, grind =]
theorem maxTouchCount_le_iff {n r k : ℕ}
    {f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)} :
    maxTouchCount f ≤ k ↔ ∀ i : Fin r, touchCount f i ≤ k := by
  simp [maxTouchCount_def, Finset.sup_le_iff]

/-- For `0 < r`, some color attains `maxTouchCount f`. -/
theorem exists_touchCount_eq_maxTouchCount {n r : ℕ} (hr : 0 < r)
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    ∃ i : Fin r, touchCount f i = maxTouchCount f := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_mem_eq_sup (s := (Finset.univ : Finset (Fin r))) Finset.univ_nonempty
      (touchCount f)
  exact ⟨i, by rw [maxTouchCount_def]; exact hi.symm⟩

/-- Every color touches at most `2 * n` vertices in $K_{n,n}$. -/
theorem touchCount_le_two_mul {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    touchCount f i ≤ 2 * n := by
  rw [touchCount_def]
  calc
    {v : Fin n ⊕ Fin n | i ∈ f.incidentColorSet v}.ncard ≤
        (Set.univ : Set (Fin n ⊕ Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
    _ = 2 * n := by
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin]
      omega

/-- Minimum over all $r$-edge colorings of $K_{n,n}$ of the maximum number of vertices touched by a
single color. -/
noncomputable def bipartiteMinMonoTouch (n r : ℕ) : ℕ :=
  sInf (Set.range (maxTouchCount (n := n) (r := r)))

/-- Unfolding identity for `bipartiteMinMonoTouch`. -/
theorem bipartiteMinMonoTouch_def (n r : ℕ) :
    bipartiteMinMonoTouch n r = sInf (Set.range (maxTouchCount (n := n) (r := r))) := by
  unfold bipartiteMinMonoTouch
  rfl

/-- Any $r$-edge coloring of $K_{n,n}$ gives an upper bound on `bipartiteMinMonoTouch n r`. -/
theorem bipartiteMinMonoTouch_le_maxTouchCount {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    bipartiteMinMonoTouch n r ≤ maxTouchCount f := by
  rw [bipartiteMinMonoTouch_def]
  exact Nat.sInf_le ⟨f, rfl⟩

/-- For `0 < r`, there exists an $r$-edge coloring achieving `bipartiteMinMonoTouch n r`. -/
theorem exists_coloring_maxTouchCount_eq {n r : ℕ} (hr : 0 < r) :
    ∃ f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r),
      maxTouchCount f = bipartiteMinMonoTouch n r := by
  have : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr
  have hne : (Set.range (maxTouchCount (n := n) (r := r))).Nonempty :=
    Set.range_nonempty _
  rw [bipartiteMinMonoTouch_def]
  exact Nat.sInf_mem hne

/-- Upper-bound characterization of `bipartiteMinMonoTouch n r`. -/
theorem bipartiteMinMonoTouch_le_iff {n r k : ℕ} (hr : 0 < r) :
    bipartiteMinMonoTouch n r ≤ k ↔
      ∃ f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r),
        ∀ i : Fin r, touchCount f i ≤ k := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := exists_coloring_maxTouchCount_eq (n := n) hr
    exact ⟨f, maxTouchCount_le_iff.mp (hf ▸ h)⟩
  · rintro ⟨f, hf⟩
    exact (bipartiteMinMonoTouch_le_maxTouchCount f).trans (maxTouchCount_le_iff.mpr hf)

/-- Lower-bound characterization of `bipartiteMinMonoTouch n r`. -/
theorem le_bipartiteMinMonoTouch_iff {n r k : ℕ} (hr : 0 < r) :
    k ≤ bipartiteMinMonoTouch n r ↔
      ∀ f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r),
        ∃ i : Fin r, k ≤ touchCount f i := by
  constructor
  · intro h f
    obtain ⟨i, hi⟩ := exists_touchCount_eq_maxTouchCount hr f
    exact ⟨i, h.trans ((bipartiteMinMonoTouch_le_maxTouchCount f).trans hi.ge)⟩
  · intro h
    obtain ⟨f, hf⟩ := exists_coloring_maxTouchCount_eq (n := n) hr
    obtain ⟨i, hi⟩ := h f
    exact hi.trans ((touchCount_le_maxTouchCount f i).trans hf.le)

/-! ### Section 2: Coloring Squares -/

private lemma completeBipartiteGraph_adj_inl_inr {n : ℕ} (u v : Fin n) :
    (completeBipartiteGraph (Fin n) (Fin n)).Adj (Sum.inl u) (Sum.inr v) := by
  simp [completeBipartiteGraph_adj]

/-- The coloring square $F : A_n \times B_n \to [r]$ associated with an $r$-edge coloring of
$K_{n,n}$. -/
def coloringSquare {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    Fin n × Fin n → Fin r :=
  fun p ↦ f.get (Sum.inl p.1) (Sum.inr p.2) (by simp [completeBipartiteGraph_adj])

/-- Unfolding identity for `coloringSquare`. -/
theorem coloringSquare_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (p : Fin n × Fin n) :
    coloringSquare f p =
      f.get (Sum.inl p.1) (Sum.inr p.2) (by simp [completeBipartiteGraph_adj]) := by
  unfold coloringSquare
  rfl

/-- Construct an $r$-edge coloring of $K_{n,n}$ from a coloring square $F : A_n \times B_n \to
[r]$. -/
def ofColoringSquare {n r : ℕ} (F : Fin n × Fin n → Fin r) :
    (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) :=
  EdgeLabeling.mk
    (fun x y h ↦
      match x, y with
      | Sum.inl u, Sum.inr v => F (u, v)
      | Sum.inr v, Sum.inl u => F (u, v)
      | Sum.inl _, Sum.inl _ => False.elim (by simp [completeBipartiteGraph_adj] at h)
      | Sum.inr _, Sum.inr _ => False.elim (by simp [completeBipartiteGraph_adj] at h))
    (fun x y h ↦ by
      cases x <;> cases y
      · exact False.elim (by simp [completeBipartiteGraph_adj] at h)
      · rfl
      · rfl
      · exact False.elim (by simp [completeBipartiteGraph_adj] at h))

/-- Evaluation of `coloringSquare (ofColoringSquare F)`. -/
@[simp, grind =]
theorem coloringSquare_ofColoringSquare {n r : ℕ} (F : Fin n × Fin n → Fin r) :
    coloringSquare (ofColoringSquare F) = F := by
  ext ⟨u, v⟩
  rw [coloringSquare_def]
  unfold ofColoringSquare
  rw [EdgeLabeling.get_mk]

/-- Evaluation of `ofColoringSquare (coloringSquare f)`. -/
@[simp, grind =]
theorem ofColoringSquare_coloringSquare {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    ofColoringSquare (coloringSquare f) = f := by
  refine EdgeLabeling.ext_get fun x y h ↦ ?_
  cases x with
  | inl u =>
    cases y with
    | inl u' => simp [completeBipartiteGraph_adj] at h
    | inr v =>
      unfold ofColoringSquare
      rw [EdgeLabeling.get_mk]
      dsimp only
      rw [coloringSquare_def]
  | inr v =>
    cases y with
    | inl u =>
      unfold ofColoringSquare
      rw [EdgeLabeling.get_mk]
      dsimp only
      rw [coloringSquare_def]
      exact (f.get_comm (Sum.inl u) (Sum.inr v) h).symm
    | inr v' => simp [completeBipartiteGraph_adj] at h

/-- Bijection between $r$-edge colorings of $K_{n,n}$ and $n \times n$ coloring squares. -/
def coloringSquareEquiv (n r : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r) ≃ (Fin n × Fin n → Fin r) where
  toFun := coloringSquare
  invFun := ofColoringSquare
  left_inv := ofColoringSquare_coloringSquare
  right_inv := coloringSquare_ofColoringSquare

@[simp]
theorem coloringSquareEquiv_apply {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    coloringSquareEquiv n r f = coloringSquare f := by
  unfold coloringSquareEquiv
  rfl

@[simp]
theorem coloringSquareEquiv_symm_apply {n r : ℕ} (F : Fin n × Fin n → Fin r) :
    (coloringSquareEquiv n r).symm F = ofColoringSquare F := by
  unfold coloringSquareEquiv
  rfl

/-- Set of colors appearing in column `u` of the coloring square of `f`. -/
def columnColorSet {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (u : Fin n) :
    Finset (Fin r) :=
  Finset.univ.image fun v ↦ coloringSquare f (u, v)

/-- Unfolding identity for `columnColorSet`. -/
theorem columnColorSet_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (u : Fin n) :
    columnColorSet f u = Finset.univ.image fun v ↦ coloringSquare f (u, v) := by
  unfold columnColorSet
  rfl

/-- Set of colors appearing in row `v` of the coloring square of `f`. -/
def rowColorSet {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (v : Fin n) :
    Finset (Fin r) :=
  Finset.univ.image fun u ↦ coloringSquare f (u, v)

/-- Unfolding identity for `rowColorSet`. -/
theorem rowColorSet_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (v : Fin n) :
    rowColorSet f v = Finset.univ.image fun u ↦ coloringSquare f (u, v) := by
  unfold rowColorSet
  rfl

@[simp, grind =]
theorem mem_columnColorSet_iff {n r : ℕ}
    {f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)} {u : Fin n} {i : Fin r} :
    i ∈ columnColorSet f u ↔ ∃ v : Fin n, coloringSquare f (u, v) = i := by
  simp [columnColorSet_def]

@[simp, grind =]
theorem mem_rowColorSet_iff {n r : ℕ}
    {f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)} {v : Fin n} {i : Fin r} :
    i ∈ rowColorSet f v ↔ ∃ u : Fin n, coloringSquare f (u, v) = i := by
  simp [rowColorSet_def]

/-- A left vertex `Sum.inl u` touches color `i` iff column `u` contains `i`. -/
theorem mem_incidentColorSet_inl_iff {n r : ℕ}
    {f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)} {u : Fin n} {i : Fin r} :
    i ∈ f.incidentColorSet (Sum.inl u) ↔ i ∈ columnColorSet f u := by
  rw [EdgeLabeling.mem_incidentColorSet_iff, mem_columnColorSet_iff]
  constructor
  · rintro ⟨w, hadj, hcol⟩
    cases w with
    | inl u' => simp [completeBipartiteGraph_adj] at hadj
    | inr v => exact ⟨v, by rw [coloringSquare_def]; exact hcol⟩
  · rintro ⟨v, hcol⟩
    rw [coloringSquare_def] at hcol
    exact ⟨Sum.inr v, completeBipartiteGraph_adj_inl_inr u v, hcol⟩

/-- A right vertex `Sum.inr v` touches color `i` iff row `v` contains `i`. -/
theorem mem_incidentColorSet_inr_iff {n r : ℕ}
    {f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)} {v : Fin n} {i : Fin r} :
    i ∈ f.incidentColorSet (Sum.inr v) ↔ i ∈ rowColorSet f v := by
  rw [EdgeLabeling.mem_incidentColorSet_iff, mem_rowColorSet_iff]
  constructor
  · rintro ⟨w, hadj, hcol⟩
    cases w with
    | inl u =>
      refine ⟨u, ?_⟩
      rw [coloringSquare_def]
      exact (f.get_comm (Sum.inl u) (Sum.inr v) hadj).symm.trans hcol
    | inr v' => simp [completeBipartiteGraph_adj] at hadj
  · rintro ⟨u, hcol⟩
    rw [coloringSquare_def] at hcol
    refine ⟨Sum.inl u, (completeBipartiteGraph_adj_inl_inr u v).symm, ?_⟩
    rw [f.get_comm (Sum.inl u) (Sum.inr v) (completeBipartiteGraph_adj_inl_inr u v).symm]
    exact hcol

/-- Decomposition of `touchCount f i` into touched left vertices (columns) and right vertices
(rows). -/
theorem touchCount_eq_card_col_add_card_row {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    touchCount f i =
      (Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f u).card +
      (Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f v).card := by
  rw [touchCount_def]
  have hsplit : {v : Fin n ⊕ Fin n | i ∈ f.incidentColorSet v} =
      Sum.inl '' {u : Fin n | i ∈ columnColorSet f u} ∪
      Sum.inr '' {v : Fin n | i ∈ rowColorSet f v} := by
    ext x
    cases x with
    | inl u =>
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, Sum.inl.injEq,
        exists_eq_right, reduceCtorEq, and_false, exists_false, or_false]
      exact mem_incidentColorSet_inl_iff
    | inr v =>
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, reduceCtorEq,
        and_false, exists_false, false_or, Sum.inr.injEq, exists_eq_right]
      exact mem_incidentColorSet_inr_iff
  have hdisj : Disjoint (Sum.inl '' {u : Fin n | i ∈ columnColorSet f u})
      (Sum.inr '' {v : Fin n | i ∈ rowColorSet f v}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, -, rfl⟩ ⟨v, -, h⟩
    cases h
  rw [hsplit, Set.ncard_union_eq hdisj, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]
  simp [Set.ncard_eq_toFinset_card']

/-- Projection-count identity: the number of vertices touched by color `i` equals
$|\pi_a(F^{-1}(i))| + |\pi_b(F^{-1}(i))|$. -/
theorem touchCount_eq_card_proj_add {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    touchCount f i =
      (Prod.fst '' (coloringSquare f ⁻¹' {i})).ncard +
      (Prod.snd '' (coloringSquare f ⁻¹' {i})).ncard := by
  rw [touchCount_eq_card_col_add_card_row]
  have h1 : Prod.fst '' (coloringSquare f ⁻¹' {i}) = {u : Fin n | i ∈ columnColorSet f u} := by
    ext u
    simp [mem_columnColorSet_iff]
  have h2 : Prod.snd '' (coloringSquare f ⁻¹' {i}) = {v : Fin n | i ∈ rowColorSet f v} := by
    ext v
    simp [mem_rowColorSet_iff]
  rw [h1, h2]
  simp [Set.ncard_eq_toFinset_card']

/-- For positive even `n`, the two-halves column coloring gives $g(n, 2) \le \frac{3n}{2}$. -/
theorem bipartiteMinMonoTouch_two_le_of_even {n : ℕ} (hn : 0 < n) (heven : 2 ∣ n) :
    bipartiteMinMonoTouch n 2 ≤ 3 * n / 2 := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 0 < m := by omega
  let F : Fin (2 * m) × Fin (2 * m) → Fin 2 := fun p ↦ if p.1.1 < m then 0 else 1
  let f := ofColoringSquare F
  rw [bipartiteMinMonoTouch_le_iff (by norm_num)]
  refine ⟨f, fun i ↦ ?_⟩
  rw [touchCount_eq_card_col_add_card_row]
  have hcol : ∀ u : Fin (2 * m), i ∈ columnColorSet f u ↔ (if u.1 < m then 0 else 1) = i := by
    intro u
    rw [mem_columnColorSet_iff]
    simp only [f, coloringSquare_ofColoringSquare, F]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨⟨0, by omega⟩, h⟩⟩
  have hrow_card : (Finset.univ.filter fun v : Fin (2 * m) ↦ i ∈ rowColorSet f v).card ≤ 2 * m :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hcol_card : (Finset.univ.filter fun u : Fin (2 * m) ↦ i ∈ columnColorSet f u).card ≤ m := by
    fin_cases i
    · have hsub : Finset.univ.filter (fun u : Fin (2 * m) ↦ (0 : Fin 2) ∈ columnColorSet f u) ⊆
          Finset.univ.map ⟨fun k : Fin m ↦ ⟨k.1, by omega⟩, fun a b h ↦ by
            simpa [Fin.ext_iff] using h⟩ := by
        intro u hu
        rw [Finset.mem_filter] at hu
        have hlt : u.1 < m := by
          have := (hcol u).mp hu.2
          by_contra hge
          simp [hge] at this
        rw [Finset.mem_map]
        exact ⟨⟨u.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩
      exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : Finset.univ.filter (fun u : Fin (2 * m) ↦ (1 : Fin 2) ∈ columnColorSet f u) ⊆
          Finset.univ.map ⟨fun k : Fin m ↦ ⟨m + k.1, by omega⟩, fun a b h ↦ by
            have : m + a.1 = m + b.1 := congrArg Fin.val h
            exact Fin.ext (by omega)⟩ := by
        intro u hu
        rw [Finset.mem_filter] at hu
        have hge : m ≤ u.1 := by
          have := (hcol u).mp hu.2
          by_contra hlt
          push Not at hlt
          simp [hlt] at this
        rw [Finset.mem_map]
        refine ⟨⟨u.1 - m, by omega⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change m + (u.1 - m) = u.1
        omega
      exact (Finset.card_le_card hsub).trans (by simp)
  omega

/-- Concrete $4 \times 4$ two-coloring construction showing $g(4, 2) \le 6$. -/
theorem bipartiteMinMonoTouch_four_two_le : bipartiteMinMonoTouch 4 2 ≤ 6 :=
  bipartiteMinMonoTouch_two_le_of_even (by norm_num) ⟨2, rfl⟩

/-! ### Section 3: Empirical Proportions and Coloring Solutions -/

/-- Proportion $a_i$ of left vertices (columns) touching color `i`. -/
noncomputable def colColorProp {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) : ℝ :=
  ((Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f u).card : ℝ) / (n : ℝ)

/-- Unfolding identity for `colColorProp`. -/
theorem colColorProp_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    colColorProp f i =
      ((Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f u).card : ℝ) / (n : ℝ) := by
  unfold colColorProp
  rfl

/-- Proportion $b_i$ of right vertices (rows) touching color `i`. -/
noncomputable def rowColorProp {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) : ℝ :=
  ((Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f v).card : ℝ) / (n : ℝ)

/-- Unfolding identity for `rowColorProp`. -/
theorem rowColorProp_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    rowColorProp f i =
      ((Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f v).card : ℝ) / (n : ℝ) := by
  unfold rowColorProp
  rfl

/-- The total number of vertices touched by color `i` is `(a_i + b_i) * n`. -/
theorem touchCount_cast_eq_add_mul {n r : ℕ} (hn : 0 < n)
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    (touchCount f i : ℝ) = (colColorProp f i + rowColorProp f i) * (n : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [touchCount_eq_card_col_add_card_row, Nat.cast_add, colColorProp_def, rowColorProp_def]
  field_simp [hn0]

/-- Proportion $a(R)$ of columns whose exact color set equals `R`. -/
noncomputable def colExactProp {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (R : Finset (Fin r)) :
    ℝ :=
  ((Finset.univ.filter fun u : Fin n ↦ columnColorSet f u = R).card : ℝ) / (n : ℝ)

/-- Unfolding identity for `colExactProp`. -/
theorem colExactProp_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (R : Finset (Fin r)) :
    colExactProp f R =
      ((Finset.univ.filter fun u : Fin n ↦ columnColorSet f u = R).card : ℝ) / (n : ℝ) := by
  unfold colExactProp
  rfl

/-- Proportion $b(R)$ of rows whose exact color set equals `R`. -/
noncomputable def rowExactProp {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (R : Finset (Fin r)) :
    ℝ :=
  ((Finset.univ.filter fun v : Fin n ↦ rowColorSet f v = R).card : ℝ) / (n : ℝ)

/-- Unfolding identity for `rowExactProp`. -/
theorem rowExactProp_def {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (R : Finset (Fin r)) :
    rowExactProp f R =
      ((Finset.univ.filter fun v : Fin n ↦ rowColorSet f v = R).card : ℝ) / (n : ℝ) := by
  unfold rowExactProp
  rfl

/-- Marginal color weight $a_i = \sum_{R \ni i} a(R)$ induced by a subset-weight function `a`. -/
def colorMarginal {r : ℕ} (a : Finset (Fin r) → ℝ) (i : Fin r) : ℝ :=
  ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), a R

/-- Unfolding identity for `colorMarginal`. -/
theorem colorMarginal_def {r : ℕ} (a : Finset (Fin r) → ℝ) (i : Fin r) :
    colorMarginal a i = ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R), a R := by
  unfold colorMarginal
  rfl

/-- Alternative indicator-sum formula for `colorMarginal`. -/
theorem colorMarginal_eq_sum_ite {r : ℕ} (a : Finset (Fin r) → ℝ) (i : Fin r) :
    colorMarginal a i = ∑ R : Finset (Fin r), if i ∈ R then a R else 0 := by
  rw [colorMarginal_def, Finset.sum_filter]

/-- Valid coloring-problem solution: pair of probability weight functions
$a, b : \mathcal{P}([r]) \to [0, 1]$ with $\sum_R a(R) = \sum_R b(R) = 1$ such that whenever
$R_1 \cap R_2 = \emptyset$, either $a(R_1) = 0$ or $b(R_2) = 0$. -/
def IsColoringSolution {r : ℕ} (a b : Finset (Fin r) → ℝ) : Prop :=
  (∀ R, 0 ≤ a R ∧ a R ≤ 1) ∧
  (∀ R, 0 ≤ b R ∧ b R ≤ 1) ∧
  (∑ R, a R = 1) ∧
  (∑ R, b R = 1) ∧
  (∀ R₁ R₂, Disjoint R₁ R₂ → a R₁ = 0 ∨ b R₂ = 0)

/-- Unfolding identity for `IsColoringSolution`. -/
theorem isColoringSolution_def {r : ℕ} (a b : Finset (Fin r) → ℝ) :
    IsColoringSolution a b =
      ((∀ R, 0 ≤ a R ∧ a R ≤ 1) ∧
       (∀ R, 0 ≤ b R ∧ b R ≤ 1) ∧
       (∑ R, a R = 1) ∧
       (∑ R, b R = 1) ∧
       (∀ R₁ R₂, Disjoint R₁ R₂ → a R₁ = 0 ∨ b R₂ = 0)) := by
  unfold IsColoringSolution
  rfl

@[simp, grind =]
theorem isColoringSolution_iff {r : ℕ} {a b : Finset (Fin r) → ℝ} :
    IsColoringSolution a b ↔
      (∀ R, 0 ≤ a R ∧ a R ≤ 1) ∧
      (∀ R, 0 ≤ b R ∧ b R ≤ 1) ∧
      (∑ R, a R = 1) ∧
      (∑ R, b R = 1) ∧
      (∀ R₁ R₂, Disjoint R₁ R₂ → a R₁ = 0 ∨ b R₂ = 0) := by
  rw [isColoringSolution_def]

/-- Constructor for `IsColoringSolution` requiring only nonnegativity, unit sums, and
disjointness (the upper bounds `≤ 1` follow automatically). -/
theorem isColoringSolution_of_nonneg {r : ℕ} {a b : Finset (Fin r) → ℝ}
    (ha0 : ∀ R, 0 ≤ a R) (hb0 : ∀ R, 0 ≤ b R)
    (hasum : ∑ R, a R = 1) (hbsum : ∑ R, b R = 1)
    (hdisj : ∀ R₁ R₂, Disjoint R₁ R₂ → a R₁ = 0 ∨ b R₂ = 0) :
    IsColoringSolution a b := by
  rw [isColoringSolution_iff]
  refine ⟨fun R ↦ ⟨ha0 R, ?_⟩, fun R ↦ ⟨hb0 R, ?_⟩, hasum, hbsum, hdisj⟩
  · calc
      a R ≤ ∑ T, a T := Finset.single_le_sum (fun T _ ↦ ha0 T) (Finset.mem_univ R)
      _ = 1 := hasum
  · calc
      b R ≤ ∑ T, b T := Finset.single_le_sum (fun T _ ↦ hb0 T) (Finset.mem_univ R)
      _ = 1 := hbsum

/-- Each empirical column proportion `colColorProp f i` equals the marginal sum
`colorMarginal (colExactProp f) i`. -/
theorem colColorProp_eq_colorMarginal {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    colColorProp f i = colorMarginal (colExactProp f) i := by
  rw [colColorProp_def, colorMarginal_def]
  simp_rw [colExactProp_def]
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have hcard :
      (Finset.univ.filter fun u : Fin n ↦ i ∈ columnColorSet f u).card =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R),
        (Finset.univ.filter fun u : Fin n ↦ columnColorSet f u = R).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext u
      simp
    · intro R₁ _ R₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact hne (hu₁.symm.trans hu₂)
  exact hcard

/-- Each empirical row proportion `rowColorProp f i` equals the marginal sum
`colorMarginal (rowExactProp f) i`. -/
theorem rowColorProp_eq_colorMarginal {n r : ℕ}
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) (i : Fin r) :
    rowColorProp f i = colorMarginal (rowExactProp f) i := by
  rw [rowColorProp_def, colorMarginal_def]
  simp_rw [rowExactProp_def]
  rw [← Finset.sum_div]
  congr 1
  norm_cast
  have hcard :
      (Finset.univ.filter fun v : Fin n ↦ i ∈ rowColorSet f v).card =
      ∑ R ∈ Finset.univ.filter (fun R : Finset (Fin r) ↦ i ∈ R),
        (Finset.univ.filter fun v : Fin n ↦ rowColorSet f v = R).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro R₁ _ R₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  exact hcard

/-- Every edge coloring of $K_{n,n}$ (`0 < n`) yields a valid `IsColoringSolution`. -/
theorem isColoringSolution_exactProp {n r : ℕ} (hn : 0 < n)
    (f : (completeBipartiteGraph (Fin n) (Fin n)).EdgeLabeling (Fin r)) :
    IsColoringSolution (colExactProp f) (rowExactProp f) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  refine isColoringSolution_of_nonneg
    (fun R ↦ by rw [colExactProp_def]; positivity)
    (fun R ↦ by rw [rowExactProp_def]; positivity) ?_ ?_ ?_
  · simp_rw [colExactProp_def]
    rw [← Finset.sum_div, div_eq_one_iff_eq hn0]
    norm_cast
    rw [← Finset.card_biUnion]
    · have huniv :
          Finset.univ.biUnion (fun R : Finset (Fin r) ↦
            Finset.univ.filter fun u : Fin n ↦ columnColorSet f u = R) = Finset.univ := by
        ext u
        simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro R₁ _ R₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro u hu₁ hu₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu₁ hu₂
      exact hne (hu₁.symm.trans hu₂)
  · simp_rw [rowExactProp_def]
    rw [← Finset.sum_div, div_eq_one_iff_eq hn0]
    norm_cast
    rw [← Finset.card_biUnion]
    · have huniv :
          Finset.univ.biUnion (fun R : Finset (Fin r) ↦
            Finset.univ.filter fun v : Fin n ↦ rowColorSet f v = R) = Finset.univ := by
        ext v
        simp
      rw [huniv, Finset.card_univ, Fintype.card_fin]
    · intro R₁ _ R₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro v hv₁ hv₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      exact hne (hv₁.symm.trans hv₂)
  · intro R₁ R₂ hdisj
    by_contra h
    push Not at h
    obtain ⟨h1, h2⟩ := h
    have hc1 : (Finset.univ.filter fun u : Fin n ↦ columnColorSet f u = R₁).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply h1
      simp [colExactProp_def, hemp]
    have hc2 : (Finset.univ.filter fun v : Fin n ↦ rowColorSet f v = R₂).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      apply h2
      simp [rowExactProp_def, hemp]
    obtain ⟨u, hu⟩ := hc1
    obtain ⟨v, hv⟩ := hc2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    have hmem1 : coloringSquare f (u, v) ∈ R₁ := by
      rw [← hu, mem_columnColorSet_iff]
      exact ⟨v, rfl⟩
    have hmem2 : coloringSquare f (u, v) ∈ R₂ := by
      rw [← hv, mem_rowColorSet_iff]
      exact ⟨u, rfl⟩
    exact Finset.disjoint_left.mp hdisj hmem1 hmem2

end Papers.arxiv_2410_19076

end

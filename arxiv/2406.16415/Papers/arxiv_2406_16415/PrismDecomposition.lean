module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José L. Ramírez, Diego Villamizar,
   "Counting Colored Tilings on Grids and Graphs", arXiv:2406.16415 (v1),
   https://arxiv.org/abs/2406.16415v1 (EPTCS 403, 2024, pp. 164–168,
   doi:10.4204/EPTCS.403.33). Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_16415.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card

/-!
# Slice Decomposition for Monochromatic Components on Complete-Graph Prisms

This module develops the general column-extension recursion for monochromatic connected components
on the prism $K_m \mathbin{\square} P_n$ for any $m, k \in \mathbb{N}$:

Because every two distinct vertices in $K_m$ are adjacent, within any single slice
$K_m \times \{j\}$ all vertices assigned the same color already belong to the same monochromatic
connected component. Consequently, extending a vertex coloring of $K_m \mathbin{\square} P_n$ by a
new final slice $f : \mathrm{Fin}\, m \to \mathrm{Fin}\, k$ never merges two previously distinct
components from $K_m \mathbin{\square} P_n$. Instead, the number of monochromatic connected
components increases by precisely the number of colors appearing in the new slice $f$ that do not
match the previous final slice $g$ at any vertex $i \in \mathrm{Fin}\, m$:
$$
  \Delta(g, f) = \bigl|\{c \in \mathrm{im}(f) \mid
    \forall i,\, \neg(g(i) = c \wedge f(i) = c)\}\bigr|.
$$

This single general theorem yields the exact transfer recurrences for both
$K_2 \mathbin{\square} P_n$ ($= P_2 \mathbin{\square} P_n$, the $2 \times n$ grid in Section 1)
and $K_3 \mathbin{\square} P_n$ (Section 3.1).

## Main declarations

- `Papers.arxiv_2406_16415.sliceColors`: the `Finset (Fin k)` of colors occurring in a slice
  `f : Fin m → Fin k`.
- `matchedSliceColors`: the `Finset (Fin k)` of colors matched at some vertex between
  two slices `g, f : Fin m → Fin k`.
- `newSliceComponents`: the component increment $\Delta(g, f)$ when appending slice `f`
  after slice `g` in $K_m \mathbin{\square} P_n$.
- `snocPrismColoring`: extends a coloring of $K_m \mathbin{\square} P_n$ by a new last
  slice `f : Fin m → Fin k`.
- `card_monoComponents_completeGraph_boxProd_one`: on $K_m \mathbin{\square} P_1$, the
  number of monochromatic components equals `(sliceColors f).card`.
- `Papers.arxiv_2406_16415.card_monoComponents_completeGraph_boxProd_snoc`: exact recursion
  `c(snocPrismColoring c f) = c(c) + newSliceComponents (lastSliceColoring c) f` for $n \ge 1$.

## Source correspondence

- `example.tex` (`arXiv:2406.16415v1`), Section 3.1 (Proof of
  Theorem `\label{teo2col}` and Tables `\label{deco1}`, `\label{deco2}`): formal foundation for the
  last-slice decomposition $T = T_1 K_3$ / $T = T_2 K_3$ (and analogously for $K_2 = P_2$ in
  Section 1).
-/

@[expose] public section

namespace Papers.arxiv_2406_16415

open SimpleGraph

section SliceCombinatorics

variable {m k : ℕ}

/-- The set of colors appearing in a slice coloring `f : Fin m → Fin k`. -/
def sliceColors (f : Fin m → Fin k) : Finset (Fin k) :=
  Finset.univ.image f

/-- Definitional unfolding of `SimpleGraph.sliceColors`. -/
lemma sliceColors_def (f : Fin m → Fin k) : sliceColors f = Finset.univ.image f := rfl

/-- Membership characterization for `SimpleGraph.sliceColors`. -/
@[simp, grind =] lemma mem_sliceColors_iff {f : Fin m → Fin k} {a : Fin k} :
    a ∈ sliceColors f ↔ ∃ i : Fin m, f i = a := by
  simp [sliceColors_def]

/-- The set of colors that agree at some vertex `i : Fin m` between slices `g` and `f`. -/
def matchedSliceColors (g f : Fin m → Fin k) : Finset (Fin k) :=
  (Finset.univ.filter fun i : Fin m ↦ g i = f i).image f

/-- Definitional unfolding of `SimpleGraph.matchedSliceColors`. -/
lemma matchedSliceColors_def (g f : Fin m → Fin k) :
    matchedSliceColors g f = (Finset.univ.filter fun i : Fin m ↦ g i = f i).image f := rfl

/-- Membership characterization for `SimpleGraph.matchedSliceColors`. -/
@[simp, grind =] lemma mem_matchedSliceColors_iff {g f : Fin m → Fin k} {a : Fin k} :
    a ∈ matchedSliceColors g f ↔ ∃ i : Fin m, g i = a ∧ f i = a := by
  simp only [matchedSliceColors_def, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hgf, hfa⟩; exact ⟨i, hgf.trans hfa, hfa⟩
  · rintro ⟨i, hga, hfa⟩; exact ⟨i, hga.trans hfa.symm, hfa⟩

/-- Every matched color appears in the new slice `f`. -/
lemma matchedSliceColors_subset_sliceColors (g f : Fin m → Fin k) :
    matchedSliceColors g f ⊆ sliceColors f := by
  intro a ha
  rw [mem_matchedSliceColors_iff] at ha
  obtain ⟨i, _, hfa⟩ := ha
  exact mem_sliceColors_iff.mpr ⟨i, hfa⟩

/-- The number of new monochromatic components created when appending slice `f` after slice `g` in
$K_m \mathbin{\square} P_{n+1}$: colors present in `f` that are not matched at any vertex with `g`.
-/
def newSliceComponents (g f : Fin m → Fin k) : ℕ :=
  (sliceColors f \ matchedSliceColors g f).card

/-- Definitional unfolding of `SimpleGraph.newSliceComponents`. -/
lemma newSliceComponents_def (g f : Fin m → Fin k) :
    newSliceComponents g f = (sliceColors f \ matchedSliceColors g f).card := rfl

/-- Equivalent formula
`newSliceComponents g f = (sliceColors f).card - (matchedSliceColors g f).card`. -/
lemma newSliceComponents_eq_sub (g f : Fin m → Fin k) :
    newSliceComponents g f = (sliceColors f).card - (matchedSliceColors g f).card := by
  rw [newSliceComponents_def,
    Finset.card_sdiff_of_subset (matchedSliceColors_subset_sliceColors g f)]

end SliceCombinatorics

section PrismDecomposition

variable {m k n : ℕ}

/-- Restrict a coloring of `Fin m × Fin (n + 1)` to its initial prefix `Fin m × Fin n`. -/
def initPrismColoring (c : (Fin m × Fin (n + 1)) → Fin k) : (Fin m × Fin n) → Fin k :=
  fun p ↦ c (p.1, p.2.castSucc)

/-- Definitional unfolding of `SimpleGraph.initPrismColoring`. -/
lemma initPrismColoring_def (c : (Fin m × Fin (n + 1)) → Fin k) :
    initPrismColoring c = fun p ↦ c (p.1, p.2.castSucc) := rfl

/-- Evaluation of `SimpleGraph.initPrismColoring`. -/
@[simp, grind =] lemma initPrismColoring_apply (c : (Fin m × Fin (n + 1)) → Fin k)
    (v : Fin m) (j : Fin n) :
    initPrismColoring c (v, j) = c (v, j.castSucc) := rfl

/-- Extract the final slice coloring `Fin m → Fin k` from a coloring of `Fin m × Fin (n + 1)`. -/
def lastSliceColoring (c : (Fin m × Fin (n + 1)) → Fin k) : Fin m → Fin k :=
  fun v ↦ c (v, Fin.last n)

/-- Definitional unfolding of `SimpleGraph.lastSliceColoring`. -/
lemma lastSliceColoring_def (c : (Fin m × Fin (n + 1)) → Fin k) :
    lastSliceColoring c = fun v ↦ c (v, Fin.last n) := rfl

/-- Evaluation of `SimpleGraph.lastSliceColoring`. -/
@[simp, grind =] lemma lastSliceColoring_apply (c : (Fin m × Fin (n + 1)) → Fin k) (v : Fin m) :
    lastSliceColoring c v = c (v, Fin.last n) := rfl

/-- Extend a coloring `c` of `Fin m × Fin n` by appending a new last slice `f : Fin m → Fin k`. -/
def snocPrismColoring (c : (Fin m × Fin n) → Fin k) (f : Fin m → Fin k) :
    (Fin m × Fin (n + 1)) → Fin k :=
  fun p ↦ Fin.lastCases (f p.1) (fun j ↦ c (p.1, j)) p.2

/-- Definitional unfolding of `SimpleGraph.snocPrismColoring`. -/
lemma snocPrismColoring_def (c : (Fin m × Fin n) → Fin k) (f : Fin m → Fin k) :
    snocPrismColoring c f = fun p ↦ Fin.lastCases (f p.1) (fun j ↦ c (p.1, j)) p.2 := rfl

/-- Evaluating `SimpleGraph.snocPrismColoring` on an earlier slice recovers `c`. -/
@[simp, grind =] lemma snocPrismColoring_castSucc (c : (Fin m × Fin n) → Fin k)
    (f : Fin m → Fin k) (v : Fin m) (j : Fin n) :
    snocPrismColoring c f (v, j.castSucc) = c (v, j) := by
  simp [snocPrismColoring_def]

/-- Evaluating `SimpleGraph.snocPrismColoring` on the last slice recovers `f`. -/
@[simp, grind =] lemma snocPrismColoring_last (c : (Fin m × Fin n) → Fin k)
    (f : Fin m → Fin k) (v : Fin m) :
    snocPrismColoring c f (v, Fin.last n) = f v := by
  simp [snocPrismColoring_def]

/-- Splitting a coloring of `Fin m × Fin (n + 1)` into prefix and final slice is an equivalence. -/
def prismColoringSuccEquiv (m k n : ℕ) :
    ((Fin m × Fin (n + 1)) → Fin k) ≃ (((Fin m × Fin n) → Fin k) × (Fin m → Fin k)) where
  toFun c := (initPrismColoring c, lastSliceColoring c)
  invFun p := snocPrismColoring p.1 p.2
  left_inv c := by
    funext ⟨v, j⟩
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i; simp
  right_inv := by
    rintro ⟨c, f⟩
    refine Prod.ext ?_ ?_
    · funext ⟨v, j⟩; simp
    · funext v; simp

/-- Applying `SimpleGraph.prismColoringSuccEquiv` returns `(initPrismColoring, lastSliceColoring)`.
-/
@[simp, grind =] lemma prismColoringSuccEquiv_apply (c : (Fin m × Fin (n + 1)) → Fin k) :
    prismColoringSuccEquiv m k n c = (initPrismColoring c, lastSliceColoring c) := rfl

/-- Applying the inverse of `SimpleGraph.prismColoringSuccEquiv` returns `snocPrismColoring`. -/
@[simp, grind =] lemma prismColoringSuccEquiv_symm_apply
    (p : ((Fin m × Fin n) → Fin k) × (Fin m → Fin k)) :
    (prismColoringSuccEquiv m k n).symm p = snocPrismColoring p.1 p.2 := rfl

/-- Within any single slice of `completeGraph (Fin m) □ pathGraph n`, any two vertices with the
same color are reachable in the monochromatic subgraph. -/
lemma reachable_same_slice_completeGraph_boxProd {c : (Fin m × Fin n) → Fin k}
    {u v : Fin m} {j : Fin n} (hcol : c (u, j) = c (v, j)) :
    (monoSubgraph (completeGraph (Fin m) □ pathGraph n) c).Reachable (u, j) (v, j) := by
  by_cases huv : u = v
  · subst huv; exact Reachable.refl _
  · refine Adj.reachable ?_
    refine ⟨?_, hcol⟩
    rw [boxProd_adj]
    left
    exact ⟨huv, rfl⟩

/-- On $K_m \mathbin{\square} P_1$, the number of monochromatic connected components equals the
number of distinct colors appearing in the unique slice. -/
theorem card_monoComponents_completeGraph_boxProd_one (c : (Fin m × Fin 1) → Fin k) :
    Nat.card (monoSubgraph (completeGraph (Fin m) □ pathGraph 1) c).ConnectedComponent =
      (sliceColors fun v ↦ c (v, 0)).card := by
  classical
  let G := monoSubgraph (completeGraph (Fin m) □ pathGraph 1) c
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Fintype.card_coe (sliceColors fun v ↦ c (v, 0))]
  refine Fintype.card_eq.mpr ⟨?_⟩
  refine
    { toFun := fun C ↦ ⟨monoComponentColor C, ?_⟩
      invFun := fun a ↦
        G.connectedComponentMk ((mem_sliceColors_iff.mp a.2).choose, 0)
      left_inv := ?_
      right_inv := ?_ }
  · induction C using ConnectedComponent.ind with
    | h p =>
      rcases p with ⟨v, j⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      exact mem_sliceColors_iff.mpr ⟨v, rfl⟩
  · intro C
    induction C using ConnectedComponent.ind with
    | h p =>
      rcases p with ⟨v, j⟩
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj
      apply ConnectedComponent.sound
      apply reachable_same_slice_completeGraph_boxProd
      exact (mem_sliceColors_iff.mp
        (mem_sliceColors_iff.mpr ⟨v, rfl⟩ : c (v, 0) ∈ sliceColors fun w ↦ c (w, 0))).choose_spec
  · rintro ⟨a, ha⟩
    apply Subtype.ext
    change c ((mem_sliceColors_iff.mp ha).choose, 0) = a
    exact (mem_sliceColors_iff.mp ha).choose_spec

/-- Embedding a walk in `(completeGraph (Fin m) □ pathGraph n).monoSubgraph c` into the extended
prism with appended slice `f`. -/
private lemma reachable_snoc_of_reachable_init {c : (Fin m × Fin n) → Fin k} {f : Fin m → Fin k}
    {p q : Fin m × Fin n}
    (h : (monoSubgraph (completeGraph (Fin m) □ pathGraph n) c).Reachable p q) :
    (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) (snocPrismColoring c f)).Reachable
      (p.1, p.2.castSucc) (q.1, q.2.castSucc) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b d hab _ ih =>
    refine Adj.reachable ?_ |>.trans ih
    refine ⟨?_, ?_⟩
    · have hab1 := hab.1
      rw [boxProd_adj] at hab1 ⊢
      rcases hab1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
      · left; exact ⟨h1, congrArg Fin.castSucc h2⟩
      · right
        refine ⟨?_, h1⟩
        rw [pathGraph_adj] at h2 ⊢
        simpa [Fin.val_castSucc] using h2
    · simp only [snocPrismColoring_castSucc]
      exact hab.2

/-- Helper for `reachable_init_of_reachable_snoc`: any walk starting in the last slice
`Fin.last (n + 1)` and ending in the prefix `Fin (n + 1)` has a first return vertex
`(u.1, (Fin.last n).castSucc)` with the same color and a strictly shorter remaining walk. -/
private lemma exists_first_return_from_last {c : (Fin m × Fin (n + 1)) → Fin k}
    {f : Fin m → Fin k} {a b : Fin m × Fin (n + 2)}
    (w : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
      (snocPrismColoring c f)).Walk a b)
    (ha : a.2 = Fin.last (n + 1)) (hb : b.2 ≠ Fin.last (n + 1)) :
    ∃ (u : Fin m × Fin (n + 1))
      (w₂ : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
        (snocPrismColoring c f)).Walk (u.1, u.2.castSucc) b),
      u.2 = Fin.last n ∧ c u = snocPrismColoring c f a ∧ w₂.length < w.length := by
  induction w with
  | nil => exact absurd ha hb
  | @cons x y z hxy w' ih =>
    cases hy : y.2 using Fin.lastCases with
    | cast j =>
      have hj : j = Fin.last n := by
        have hadj := hxy.1
        rw [boxProd_adj, ha, hy] at hadj
        rcases hadj with ⟨_, h2⟩ | ⟨h2, _⟩
        · exact absurd h2.symm (Fin.castSucc_ne_last j)
        · rw [pathGraph_adj] at h2
          ext
          simp only [Fin.val_castSucc, Fin.val_last] at h2 ⊢
          omega
      rcases y with ⟨yv, yj⟩
      simp only at hy
      subst hy
      have hcol : c (yv, j) = snocPrismColoring c f x := by
        have := hxy.2.symm
        simpa [snocPrismColoring_castSucc] using this
      exact ⟨(yv, j), w', hj, hcol, by simp⟩
    | last =>
      obtain ⟨u, w₂, hu, hcol, hlt⟩ := ih hy hb
      exact ⟨u, w₂, hu, hcol.trans hxy.2.symm, Nat.lt_trans hlt (by simp)⟩

/-- Key topological lemma for $K_m \mathbin{\square} P_{n+1}$ ($n \ge 1$): extending a coloring `c`
of `K_m □ P_{n+1}` by a new final slice `f` never merges two distinct monochromatic components of
`K_m □ P_{n+1}`. -/
private lemma reachable_init_of_reachable_snoc {c : (Fin m × Fin (n + 1)) → Fin k}
    {f : Fin m → Fin k} {p q : Fin m × Fin (n + 1)}
    (h : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
      (snocPrismColoring c f)).Reachable (p.1, p.2.castSucc) (q.1, q.2.castSucc)) :
    (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) c).Reachable p q := by
  obtain ⟨w⟩ := h
  suffices ∀ (L : ℕ) (a b : Fin m × Fin (n + 2))
      (w : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
        (snocPrismColoring c f)).Walk a b),
      ∀ (p q : Fin m × Fin (n + 1)),
        a = (p.1, p.2.castSucc) → b = (q.1, q.2.castSucc) → w.length = L →
        (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) c).Reachable p q from
    this w.length (p.1, p.2.castSucc) (q.1, q.2.castSucc) w p q rfl rfl rfl
  intro L
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro a b w
    cases w with
    | nil =>
      intro p q ha hb _
      rw [ha] at hb
      have hpq : p = q :=
        Prod.ext (Prod.mk.inj hb).1 (Fin.castSucc_injective _ (Prod.mk.inj hb).2)
      subst hpq
      exact Reachable.refl _
    | @cons _ b₁ _ hab w' =>
      intro p q ha hb hlen
      subst ha
      rcases b₁ with ⟨bv, bj⟩
      cases hbj : bj using Fin.lastCases with
      | cast j =>
        subst hbj
        have hstep :
            (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) c).Adj p (bv, j) := by
          have hab' := hab
          rw [monoSubgraph_adj, boxProd_adj] at hab' ⊢
          refine ⟨?_, ?_⟩
          · rcases hab'.1 with ⟨h1, h2⟩ | ⟨h2, h1⟩
            · left
              exact ⟨h1, Fin.castSucc_injective _ h2⟩
            · right
              refine ⟨?_, h1⟩
              rw [pathGraph_adj] at h2 ⊢
              simpa [Fin.val_castSucc] using h2
          · simpa [snocPrismColoring_castSucc] using hab'.2
        have hrest := ih w'.length (by rw [← hlen]; simp) (bv, j.castSucc) b w' (bv, j) q
          rfl hb rfl
        exact hstep.reachable.trans hrest
      | last =>
        subst hbj
        have hp_last : p.2 = Fin.last n := by
          have hadj := hab.1
          rw [boxProd_adj] at hadj
          rcases hadj with ⟨_, h2⟩ | ⟨h2, _⟩
          · exact absurd h2 (Fin.castSucc_ne_last p.2)
          · rw [pathGraph_adj] at h2
            ext
            simp only [Fin.val_castSucc, Fin.val_last] at h2 ⊢
            omega
        have hbn : b.2 ≠ Fin.last (n + 1) := by
          rw [hb]
          exact Fin.castSucc_ne_last q.2
        obtain ⟨u, w₂, hu_last, hcol_u, hw₂_lt⟩ := exists_first_return_from_last w' rfl hbn
        have hcol_pu : c p = c u := by
          have h1 : c p = snocPrismColoring c f (bv, Fin.last (n + 1)) := by
            simpa [snocPrismColoring_castSucc] using hab.2
          exact h1.trans hcol_u.symm
        have hpu : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) c).Reachable p u := by
          have hp_eq : p = (p.1, Fin.last n) := Prod.ext rfl hp_last
          have hu_eq : u = (u.1, Fin.last n) := Prod.ext rfl hu_last
          rw [hp_eq, hu_eq]
          apply reachable_same_slice_completeGraph_boxProd
          rw [← hp_eq, ← hu_eq]
          exact hcol_pu
        have huq := ih w₂.length (Nat.lt_trans hw₂_lt (by rw [← hlen]; simp))
          (u.1, u.2.castSucc) b w₂ u q rfl hb rfl
        exact hpu.trans huq

/-- Every vertex in the final slice `(v, Fin.last (n + 1))` of `K_m □ P_{n+2}` whose color `f v`
is matched with the previous slice `lastSliceColoring c` is reachable from the prefix in the
monochromatic subgraph. -/
private lemma reachable_last_to_prefix_iff {c : (Fin m × Fin (n + 1)) → Fin k}
    {f : Fin m → Fin k} (v : Fin m) :
    (∃ p : Fin m × Fin (n + 1),
      (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2)) (snocPrismColoring c f)).Reachable
        (p.1, p.2.castSucc) (v, Fin.last (n + 1))) ↔
      f v ∈ matchedSliceColors (lastSliceColoring c) f := by
  constructor
  · rintro ⟨p, hreach⟩
    obtain ⟨w⟩ := hreach
    suffices ∀ {a b : Fin m × Fin (n + 2)}
        (w : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
          (snocPrismColoring c f)).Walk a b),
        a.2 ≠ Fin.last (n + 1) → b.2 = Fin.last (n + 1) →
        snocPrismColoring c f b ∈ matchedSliceColors (lastSliceColoring c) f by
      have h := this w (Fin.castSucc_ne_last p.2) rfl
      simpa [snocPrismColoring_last] using h
    intro a b w
    induction w with
    | nil => intro ha hb; exact absurd hb ha
    | @cons x y z hxy w' ih =>
      intro hx hz
      by_cases hy : y.2 = Fin.last (n + 1)
      · have hcol_yz : snocPrismColoring c f y = snocPrismColoring c f z :=
          eq_of_monoSubgraph_reachable ⟨w'⟩
        rw [← hcol_yz]
        have hadj := hxy.1
        rw [boxProd_adj, hy] at hadj
        rcases hadj with ⟨_, h2⟩ | ⟨h2, h1⟩
        · exact absurd h2 hx
        · have hx_val : x.2 = (Fin.last n).castSucc := by
            rw [pathGraph_adj] at h2
            ext
            simp only [Fin.val_castSucc, Fin.val_last] at h2 ⊢
            omega
          have hx_eq : x = (x.1, (Fin.last n).castSucc) := Prod.ext rfl hx_val
          have hy_eq : y = (x.1, Fin.last (n + 1)) := Prod.ext h1.symm hy
          have hcol := hxy.2
          rw [hx_eq, hy_eq, snocPrismColoring_castSucc, snocPrismColoring_last] at hcol
          rw [hy_eq, snocPrismColoring_last, mem_matchedSliceColors_iff]
          exact ⟨x.1, hcol, rfl⟩
      · exact ih hy hz
  · intro hmem
    rw [mem_matchedSliceColors_iff] at hmem
    obtain ⟨i, hci, hfi⟩ := hmem
    refine ⟨(i, Fin.last n), ?_⟩
    have hstep : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
        (snocPrismColoring c f)).Adj (i, (Fin.last n).castSucc) (i, Fin.last (n + 1)) := by
      refine ⟨?_, ?_⟩
      · rw [boxProd_adj]
        right
        refine ⟨?_, rfl⟩
        rw [pathGraph_adj]
        simp [Fin.val_castSucc, Fin.val_last]
      · simp only [snocPrismColoring_castSucc, snocPrismColoring_last]
        exact hci.trans hfi.symm
    have hslice : (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
        (snocPrismColoring c f)).Reachable (i, Fin.last (n + 1)) (v, Fin.last (n + 1)) := by
      apply reachable_same_slice_completeGraph_boxProd
      simp only [snocPrismColoring_last]
      exact hfi
    exact hstep.reachable.trans hslice

/-- Exact recursion for the number of monochromatic connected components on
$K_m \mathbin{\square} P_{n+2}$: appending a new final slice `f` to a coloring `c` of
$K_m \mathbin{\square} P_{n+1}$ adds precisely `newSliceComponents (lastSliceColoring c) f` new
monochromatic components. -/
theorem card_monoComponents_completeGraph_boxProd_snoc
    (c : (Fin m × Fin (n + 1)) → Fin k) (f : Fin m → Fin k) :
    Nat.card (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2))
        (snocPrismColoring c f)).ConnectedComponent =
      Nat.card (monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) c).ConnectedComponent +
        newSliceComponents (lastSliceColoring c) f := by
  classical
  let G₁ := monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 1)) c
  let G₂ := monoSubgraph (completeGraph (Fin m) □ pathGraph (n + 2)) (snocPrismColoring c f)
  have : Fintype G₁.ConnectedComponent := Fintype.ofFinite _
  have : Fintype G₂.ConnectedComponent := Fintype.ofFinite _
  let S : Finset (Fin k) := sliceColors f \ matchedSliceColors (lastSliceColoring c) f
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, newSliceComponents_def]
  change Fintype.card G₂.ConnectedComponent = Fintype.card G₁.ConnectedComponent + S.card
  rw [← Fintype.card_coe S, ← Fintype.card_sum]
  refine Fintype.card_eq.mpr ⟨?_⟩
  let inv : G₁.ConnectedComponent ⊕ S → G₂.ConnectedComponent := fun z ↦
    match z with
    | Sum.inl C₁ =>
      C₁.lift (fun p ↦ G₂.connectedComponentMk (p.1, p.2.castSucc))
        (fun _ _ w _ ↦ ConnectedComponent.sound (reachable_snoc_of_reachable_init ⟨w⟩))
    | Sum.inr a =>
      let v := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a.2).1).choose
      G₂.connectedComponentMk (v, Fin.last (n + 1))
  have hinv_inj : Function.Injective inv := by
    rintro (C₁ | a₁) (C₂ | a₂) h
    · congr 1
      induction C₁ using ConnectedComponent.ind with
      | h p =>
        induction C₂ using ConnectedComponent.ind with
        | h q =>
          simp only [inv] at h
          exact ConnectedComponent.sound
            (reachable_init_of_reachable_snoc (ConnectedComponent.exact h))
    · exfalso
      induction C₁ using ConnectedComponent.ind with
      | h p =>
        simp only [inv] at h
        set v := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a₂.2).1).choose
        have hv : f v = a₂.1 := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a₂.2).1).choose_spec
        have hmatch : f v ∈ matchedSliceColors (lastSliceColoring c) f :=
          (reachable_last_to_prefix_iff v).mp ⟨p, ConnectedComponent.exact h⟩
        rw [hv] at hmatch
        exact (Finset.mem_sdiff.mp a₂.2).2 hmatch
    · exfalso
      induction C₂ using ConnectedComponent.ind with
      | h p =>
        simp only [inv] at h
        set v := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a₁.2).1).choose
        have hv : f v = a₁.1 := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a₁.2).1).choose_spec
        have hmatch : f v ∈ matchedSliceColors (lastSliceColoring c) f :=
          (reachable_last_to_prefix_iff v).mp ⟨p, ConnectedComponent.exact h.symm⟩
        rw [hv] at hmatch
        exact (Finset.mem_sdiff.mp a₁.2).2 hmatch
    · congr 1
      apply Subtype.ext
      simp only [inv] at h
      have hcol := eq_of_monoSubgraph_reachable (ConnectedComponent.exact h)
      simp only [snocPrismColoring_last] at hcol
      have h₁ := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a₁.2).1).choose_spec
      have h₂ := (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp a₂.2).1).choose_spec
      exact h₁.symm.trans (hcol.trans h₂)
  have hinv_surj : Function.Surjective inv := by
    intro C
    induction C using ConnectedComponent.ind with
    | h x =>
      rcases x with ⟨xv, xj⟩
      cases hxj : xj using Fin.lastCases with
      | cast j =>
        subst hxj
        exact ⟨Sum.inl (G₁.connectedComponentMk (xv, j)), rfl⟩
      | last =>
        subst hxj
        by_cases hmatch : f xv ∈ matchedSliceColors (lastSliceColoring c) f
        · obtain ⟨p, hp⟩ := (reachable_last_to_prefix_iff xv).mpr hmatch
          refine ⟨Sum.inl (G₁.connectedComponentMk p), ?_⟩
          simp only [inv]
          exact ConnectedComponent.sound hp
        · have hmem : f xv ∈ S :=
            Finset.mem_sdiff.mpr ⟨mem_sliceColors_iff.mpr ⟨xv, rfl⟩, hmatch⟩
          refine ⟨Sum.inr ⟨f xv, hmem⟩, ?_⟩
          simp only [inv]
          apply ConnectedComponent.sound
          apply reachable_same_slice_completeGraph_boxProd
          simp only [snocPrismColoring_last]
          exact (mem_sliceColors_iff.mp (Finset.mem_sdiff.mp hmem).1).choose_spec
  exact (Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩).symm

end PrismDecomposition

end Papers.arxiv_2406_16415

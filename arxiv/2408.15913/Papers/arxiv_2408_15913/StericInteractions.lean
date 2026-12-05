module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondrej Maxian, Aleksandar Donev, "A
   simulation platform for slender, semiflexible, and inextensible fibers with Brownian
   hydrodynamics and steric repulsion", arXiv:2408.15913 (v2; initial submission v1),
   https://arxiv.org/abs/2408.15913v2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_15913.StericInteractions.RepulsivePotential
public import Papers.arxiv_2408_15913.StericInteractions.ClosestPoint
public import Papers.arxiv_2408_15913.StericInteractions.ContactAndBundling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

import Mathlib.Data.List.Sort

/-!
# Steric Repulsion, Domain Combination, Cross-Linked Networks, and Joint Non-Vacuity

This file re-exports `StericInteractions.RepulsivePotential`, `StericInteractions.ClosestPoint`,
and `StericInteractions.ContactAndBundling`, and completes the formalization of Sections 4 and 7
and Appendix B of Maxian and Donev (`arXiv:2408.15913v2`; initial submission `arXiv:2408.15913v1`)
under standard Lean axioms by proving two-dimensional integration-domain overlap and merging
properties (Appendix B.4, Fig. `\ref{fig:DomComb}`), transient cross-linker spring mechanics and
filament bundle graph topology (Section 7), and a joint intended-domain non-vacuity witness across
all steric and bundling components.

## Main declarations

* `Papers.arxiv_2408_15913.ArclengthRect`,
  `Papers.arxiv_2408_15913.ArclengthRect.overlaps_iff_nonempty_inter`,
  `Papers.arxiv_2408_15913.combineRects`,
  `Papers.arxiv_2408_15913.combineRects_length_le`,
  `Papers.arxiv_2408_15913.biUnion_subset_combineRects`:
  axis-aligned integration rectangles, overlap equivalence with nonempty 2D box intersection,
  and length-reducing, coverage- and box-preserving rectangle merging.
* `Papers.arxiv_2408_15913.crossLinkerEnergy`,
  `Papers.arxiv_2408_15913.crossLinkerBindRate`,
  `Papers.arxiv_2408_15913.crossLinkerForceI`, `Papers.arxiv_2408_15913.crossLinkerForceJ`,
  `Papers.arxiv_2408_15913.hasGradientAt_crossLinkerDiscreteEnergy_left`,
  `Papers.arxiv_2408_15913.sum_crossLinkerForce_add_eq_zero`,
  `Papers.arxiv_2408_15913.bundleGraph`, `Papers.arxiv_2408_15913.FiberBundle`:
  cross-linker spring energy, detailed-balance attachment rate, nodal gradients, action-reaction
  force balance, and filament bundle graph connected components.
* `Papers.arxiv_2408_15913.stericInteractions_nonvacuity_witness`,
  `Papers.arxiv_2408_15913.stericInteractions_joint_nonvacuity`:
  joint intended-domain non-vacuity witness instantiating nodal steric force gradients,
  projected Newton-Armijo backtracking, `ellipse_bounding_box` on `fiberQuadDistCoeffs`,
  `combineRects` on the four-rectangle configuration of Fig. `\ref{fig:DomComb}`, and
  `bundleGraph` on a three-fiber network.

## Source correspondence

* Section 4, Section 7 (`\label{sec:Bundling}`, Subsections 7.1
  `\label{sec:CLs}` and 7.2, `\eqref{eq:ECL}`, `\eqref{eq:koneqn}`, `\eqref{eq:ForceCL}`), and
  Appendix B (`\label{sec:StericAppen}`, Subsections B.1–B.4, Fig. `\ref{fig:DomComb}`).
-/

public section

noncomputable section

open scoped RealInnerProductSpace Gradient Topology

namespace Papers.arxiv_2408_15913

/-! ### 1. Combining 2D Integration Domains (Appendix B.4) -/

/-- Axis-aligned two-dimensional arclength rectangle `[a_i, b_i] × [a_j, b_j]`. -/
structure ArclengthRect where
  /-- Lower arclength endpoint on fiber `i`. -/ a_i : ℝ
  /-- Upper arclength endpoint on fiber `i`. -/ b_i : ℝ
  /-- Lower arclength endpoint on fiber `j`. -/ a_j : ℝ
  /-- Upper arclength endpoint on fiber `j`. -/ b_j : ℝ

/-- Set of `(s_i, s_j)` pairs represented by `R : ArclengthRect`. -/
def ArclengthRect.toSet (R : ArclengthRect) : Set (ℝ × ℝ) :=
  Set.Icc R.a_i R.b_i ×ˢ Set.Icc R.a_j R.b_j

/-- Unfolding identity for `ArclengthRect.toSet`. -/
theorem ArclengthRect.toSet_def (R : ArclengthRect) :
    R.toSet = Set.Icc R.a_i R.b_i ×ˢ Set.Icc R.a_j R.b_j := by
  unfold ArclengthRect.toSet; rfl

/-- Two rectangles overlap iff their coordinate intervals intersect on both axes. -/
def ArclengthRect.overlaps (R₁ R₂ : ArclengthRect) : Bool :=
  decide (max R₁.a_i R₂.a_i ≤ min R₁.b_i R₂.b_i ∧ max R₁.a_j R₂.a_j ≤ min R₁.b_j R₂.b_j)

/-- Unfolding identity for `ArclengthRect.overlaps`. -/
theorem ArclengthRect.overlaps_def (R₁ R₂ : ArclengthRect) :
    R₁.overlaps R₂ =
      decide (max R₁.a_i R₂.a_i ≤ min R₁.b_i R₂.b_i ∧ max R₁.a_j R₂.a_j ≤ min R₁.b_j R₂.b_j) := by
  unfold ArclengthRect.overlaps; rfl

/-- Equivalence between `R₁.overlaps R₂ = true` and nonempty 2D box intersection
`(R₁.toSet ∩ R₂.toSet).Nonempty`. -/
theorem ArclengthRect.overlaps_iff_nonempty_inter (R₁ R₂ : ArclengthRect) :
    R₁.overlaps R₂ = true ↔ (R₁.toSet ∩ R₂.toSet).Nonempty := by
  rw [ArclengthRect.overlaps_def, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hj⟩
    refine ⟨(max R₁.a_i R₂.a_i, max R₁.a_j R₂.a_j), ?_, ?_⟩
    · exact ⟨⟨le_max_left _ _, hi.trans (min_le_left _ _)⟩,
        ⟨le_max_left _ _, hj.trans (min_le_left _ _)⟩⟩
    · exact ⟨⟨le_max_right _ _, hi.trans (min_le_right _ _)⟩,
        ⟨le_max_right _ _, hj.trans (min_le_right _ _)⟩⟩
  · rintro ⟨⟨si, sj⟩, ⟨⟨ha1i, hb1i⟩, ⟨ha1j, hb1j⟩⟩, ⟨⟨ha2i, hb2i⟩, ⟨ha2j, hb2j⟩⟩⟩
    exact ⟨(max_le ha1i ha2i).trans (le_min hb1i hb2i),
      (max_le ha1j ha2j).trans (le_min hb1j hb2j)⟩

/-- Bounding-box hull merging two integration rectangles into an enclosing rectangle. -/
def ArclengthRect.hull (R₁ R₂ : ArclengthRect) : ArclengthRect where
  a_i := min R₁.a_i R₂.a_i; b_i := max R₁.b_i R₂.b_i
  a_j := min R₁.a_j R₂.a_j; b_j := max R₁.b_j R₂.b_j

/-- Unfolding identity for `ArclengthRect.hull`. -/
theorem ArclengthRect.hull_def (R₁ R₂ : ArclengthRect) :
    R₁.hull R₂ =
      { a_i := min R₁.a_i R₂.a_i, b_i := max R₁.b_i R₂.b_i
        a_j := min R₁.a_j R₂.a_j, b_j := max R₁.b_j R₂.b_j } := by
  unfold ArclengthRect.hull; rfl

/-- Sequential sweep merging overlapping adjacent rectangles in a sorted list. -/
def mergeSortedRects : List ArclengthRect → List ArclengthRect
  | [] => []
  | [R] => [R]
  | R₁ :: R₂ :: rest =>
      if R₁.overlaps R₂ then mergeSortedRects (R₁.hull R₂ :: rest)
      else R₁ :: mergeSortedRects (R₂ :: rest)
termination_by l => l.length

/-- Sort rectangles by starting `s_i` coordinate and merge overlapping consecutive rectangles. -/
def combineRects (rects : List ArclengthRect) : List ArclengthRect :=
  mergeSortedRects (rects.mergeSort fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i))

/-- Unfolding identity for `combineRects`. -/
theorem combineRects_def (rects : List ArclengthRect) :
    combineRects rects =
      mergeSortedRects (rects.mergeSort fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)) := by
  unfold combineRects; rfl

/-- Inclusion of the left operand's point set in `ArclengthRect.hull`. -/
theorem toSet_subset_hull_left (R₁ R₂ : ArclengthRect) : R₁.toSet ⊆ (R₁.hull R₂).toSet := by
  rintro ⟨s_i, s_j⟩ ⟨⟨hai, hbi⟩, ⟨haj, hbj⟩⟩
  exact ⟨⟨min_le_of_left_le hai, le_max_of_le_left hbi⟩,
    ⟨min_le_of_left_le haj, le_max_of_le_left hbj⟩⟩

/-- Inclusion of the right operand's point set in `ArclengthRect.hull`. -/
theorem toSet_subset_hull_right (R₁ R₂ : ArclengthRect) : R₂.toSet ⊆ (R₁.hull R₂).toSet := by
  rintro ⟨s_i, s_j⟩ ⟨⟨hai, hbi⟩, ⟨haj, hbj⟩⟩
  exact ⟨⟨min_le_of_right_le hai, le_max_of_le_right hbi⟩,
    ⟨min_le_of_right_le haj, le_max_of_le_right hbj⟩⟩

/-- Auxiliary length bound for `mergeSortedRects` by induction on list length. -/
private theorem mergeSortedRects_length_le_aux :
    ∀ (n : ℕ) (l : List ArclengthRect), l.length = n → (mergeSortedRects l).length ≤ l.length
  | 0, [], _ => by simp [mergeSortedRects]
  | 1, [R], _ => by simp [mergeSortedRects]
  | n + 2, R₁ :: R₂ :: rest, hlen => by
      have hrest_len : (R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      have hhull_len : (R₁.hull R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      rw [mergeSortedRects]; split_ifs with hov
      · exact (mergeSortedRects_length_le_aux (n + 1) (R₁.hull R₂ :: rest) hhull_len).trans
          (by simp)
      · simp only [List.length_cons]
        exact Nat.succ_le_succ (mergeSortedRects_length_le_aux (n + 1) (R₂ :: rest) hrest_len)

/-- Merging overlapping rectangles never increases the number of integration domains:
`(combineRects rects).length ≤ rects.length`. -/
theorem combineRects_length_le (rects : List ArclengthRect) :
    (combineRects rects).length ≤ rects.length := by
  rw [combineRects_def]
  set sorted := rects.mergeSort fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  exact (mergeSortedRects_length_le_aux sorted.length sorted rfl).trans
    (by simp [sorted, List.length_mergeSort])

/-- Auxiliary non-emptiness equivalence for `mergeSortedRects`. -/
private theorem mergeSortedRects_ne_nil_iff_aux :
    ∀ (n : ℕ) (l : List ArclengthRect), l.length = n → (mergeSortedRects l ≠ [] ↔ l ≠ [])
  | 0, [], _ => by simp [mergeSortedRects]
  | 1, [R], _ => by simp [mergeSortedRects]
  | n + 2, R₁ :: R₂ :: rest, hlen => by
      have hhull_len : (R₁.hull R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      rw [mergeSortedRects]; split_ifs with hov
      · simp only [ne_eq, List.cons_ne_nil, not_false_eq_true, iff_true]
        exact (mergeSortedRects_ne_nil_iff_aux (n + 1) (R₁.hull R₂ :: rest) hhull_len).mpr
          (List.cons_ne_nil _ _)
      · simp

/-- `combineRects rects` is nonempty if and only if `rects` is nonempty. -/
theorem combineRects_ne_nil_iff (rects : List ArclengthRect) :
    combineRects rects ≠ [] ↔ rects ≠ [] := by
  rw [combineRects_def]
  set sorted := rects.mergeSort fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  have hperm := List.mergeSort_perm rects fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  rw [mergeSortedRects_ne_nil_iff_aux sorted.length sorted rfl, ← List.length_pos_iff_ne_nil,
    ← List.length_pos_iff_ne_nil, hperm.length_eq]

/-- Auxiliary invariant preservation under `mergeSortedRects` for predicates closed under `hull`. -/
private theorem mergeSortedRects_forall_aux (P : ArclengthRect → Prop)
    (hhull : ∀ R₁ R₂, P R₁ → P R₂ → P (R₁.hull R₂)) :
    ∀ (n : ℕ) (l : List ArclengthRect), l.length = n →
      (∀ R ∈ l, P R) → ∀ R ∈ mergeSortedRects l, P R
  | 0, [], _, _, R, hR => by simp [mergeSortedRects] at hR
  | 1, [R₀], _, hall, R, hR => by
      simp only [mergeSortedRects, List.mem_singleton] at hR
      exact hR ▸ hall R₀ (List.mem_singleton.mpr rfl)
  | n + 2, R₁ :: R₂ :: rest, hlen, hall, R, hR => by
      have hrest_len : (R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      have hhull_len : (R₁.hull R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      rw [mergeSortedRects] at hR; split_ifs at hR with hov
      · refine mergeSortedRects_forall_aux P hhull (n + 1) (R₁.hull R₂ :: rest) hhull_len
          (fun R' hR' => ?_) R hR
        rcases List.mem_cons.mp hR' with rfl | hrest
        · exact hhull R₁ R₂ (hall R₁ (by simp)) (hall R₂ (by simp))
        · exact hall R' (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest))
      · rcases List.mem_cons.mp hR with hhead | htail
        · exact hhead ▸ hall R₁ (by simp)
        · exact mergeSortedRects_forall_aux P hhull (n + 1) (R₂ :: rest) hrest_len
            (fun R' hR' => hall R' (List.mem_cons_of_mem _ hR')) R htail

/-- Every output rectangle of `combineRects rects` stays within the global `[0, L] × [0, L]`
domain whenever all input rectangles are nonempty subboxes of `[0, L] × [0, L]`. -/
theorem combineRects_subset_box {L : ℝ} (rects : List ArclengthRect)
    (hne : ∀ R ∈ rects, R.toSet.Nonempty)
    (hbox : ∀ R ∈ rects, R.toSet ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L) :
    ∀ R ∈ combineRects rects, R.toSet ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L := by
  rw [combineRects_def]
  set sorted := rects.mergeSort fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  have hperm := List.mergeSort_perm rects fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  intro R hR
  have hpres : ∀ R₁ R₂ : ArclengthRect,
      (R₁.toSet.Nonempty ∧ R₁.toSet ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L) →
      (R₂.toSet.Nonempty ∧ R₂.toSet ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L) →
      (R₁.hull R₂).toSet.Nonempty ∧ (R₁.hull R₂).toSet ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L := by
    intro R₁ R₂ ⟨hne1, hsub1⟩ ⟨hne2, hsub2⟩
    obtain ⟨⟨x1, y1⟩, ⟨hx1a, hx1b⟩, ⟨hy1a, hy1b⟩⟩ := hne1
    obtain ⟨⟨x2, y2⟩, ⟨hx2a, hx2b⟩, ⟨hy2a, hy2b⟩⟩ := hne2
    refine ⟨⟨(x1, y1), toSet_subset_hull_left R₁ R₂ ⟨⟨hx1a, hx1b⟩, ⟨hy1a, hy1b⟩⟩⟩, ?_⟩
    obtain ⟨⟨h0x1, _⟩, ⟨h0y1, _⟩⟩ :=
      @hsub1 (R₁.a_i, R₁.a_j) ⟨⟨le_rfl, hx1a.trans hx1b⟩, ⟨le_rfl, hy1a.trans hy1b⟩⟩
    obtain ⟨⟨_, hLx1⟩, ⟨_, hLy1⟩⟩ :=
      @hsub1 (R₁.b_i, R₁.b_j) ⟨⟨hx1a.trans hx1b, le_rfl⟩, ⟨hy1a.trans hy1b, le_rfl⟩⟩
    obtain ⟨⟨h0x2, _⟩, ⟨h0y2, _⟩⟩ :=
      @hsub2 (R₂.a_i, R₂.a_j) ⟨⟨le_rfl, hx2a.trans hx2b⟩, ⟨le_rfl, hy2a.trans hy2b⟩⟩
    obtain ⟨⟨_, hLx2⟩, ⟨_, hLy2⟩⟩ :=
      @hsub2 (R₂.b_i, R₂.b_j) ⟨⟨hx2a.trans hx2b, le_rfl⟩, ⟨hy2a.trans hy2b, le_rfl⟩⟩
    rintro ⟨si, sj⟩ hp
    rw [ArclengthRect.toSet_def, ArclengthRect.hull_def] at hp
    dsimp only at hp
    rcases hp with ⟨⟨hai, hbi⟩, ⟨haj, hbj⟩⟩
    exact ⟨⟨(le_min h0x1 h0x2).trans hai, hbi.trans (max_le hLx1 hLx2)⟩,
      ⟨(le_min h0y1 h0y2).trans haj, hbj.trans (max_le hLy1 hLy2)⟩⟩
  exact (mergeSortedRects_forall_aux
    (fun R' => R'.toSet.Nonempty ∧ R'.toSet ⊆ Set.Icc 0 L ×ˢ Set.Icc 0 L)
    hpres sorted.length sorted rfl
    (fun R' hR' => ⟨hne R' (hperm.subset hR'), hbox R' (hperm.subset hR')⟩) R hR).2

/-- Auxiliary coverage preservation for `mergeSortedRects` by induction on list length. -/
private theorem biUnion_subset_mergeSortedRects_len :
    ∀ (n : ℕ) (l : List ArclengthRect), l.length = n →
      (⋃ R ∈ l, R.toSet) ⊆ ⋃ R ∈ mergeSortedRects l, R.toSet
  | 0, [], _ => by simp [mergeSortedRects]
  | 1, [R], _ => by simp [mergeSortedRects]
  | n + 2, R₁ :: R₂ :: rest, hlen => by
      have hrest_len : (R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      have hhull_len : (R₁.hull R₂ :: rest).length = n + 1 := by simp at hlen ⊢; omega
      rw [mergeSortedRects]; split_ifs with hov
      · intro p hp
        have hp' : p ∈ ⋃ R ∈ (R₁.hull R₂ :: rest), R.toSet := by
          simp only [Set.mem_iUnion, List.mem_cons, exists_prop] at hp ⊢
          rcases hp with ⟨R, hmem, hpR⟩
          rcases hmem with rfl | rfl | hrest
          · exact ⟨R.hull R₂, Or.inl rfl, toSet_subset_hull_left R R₂ hpR⟩
          · exact ⟨R₁.hull R, Or.inl rfl, toSet_subset_hull_right R₁ R hpR⟩
          · exact ⟨R, Or.inr hrest, hpR⟩
        exact biUnion_subset_mergeSortedRects_len (n + 1) (R₁.hull R₂ :: rest) hhull_len hp'
      · intro p hp
        simp only [Set.mem_iUnion, List.mem_cons, exists_prop] at hp ⊢
        rcases hp with ⟨R, rfl | hmem2, hpR⟩
        · exact ⟨R, Or.inl rfl, hpR⟩
        · have hp2 : p ∈ ⋃ R' ∈ (R₂ :: rest), R'.toSet := by
            simp only [Set.mem_iUnion, List.mem_cons, exists_prop]; exact ⟨R, hmem2, hpR⟩
          have hm := biUnion_subset_mergeSortedRects_len (n + 1) (R₂ :: rest) hrest_len hp2
          simp only [Set.mem_iUnion, exists_prop] at hm
          rcases hm with ⟨R', hmem', hpR'⟩; exact ⟨R', Or.inr hmem', hpR'⟩

/-- Merging overlapping rectangles preserves total 2D integration coverage. -/
theorem biUnion_subset_combineRects (rects : List ArclengthRect) :
    (⋃ R ∈ rects, R.toSet) ⊆ ⋃ R ∈ combineRects rects, R.toSet := by
  unfold combineRects
  set sorted := rects.mergeSort fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  have hperm := List.mergeSort_perm rects fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)
  have heq : (⋃ R ∈ rects, R.toSet) = ⋃ R ∈ sorted, R.toSet := by
    ext p; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨R, hR, hp⟩ => ⟨R, hperm.symm.subset hR, hp⟩,
      fun ⟨R, hR, hp⟩ => ⟨R, hperm.subset hR, hp⟩⟩
  rw [heq]; exact biUnion_subset_mergeSortedRects_len sorted.length sorted rfl

/-! ### 2. Cross-Linked Fiber Networks and Filament Bundle Graph (Section 7) -/

/-- Radial harmonic spring energy `(K_c / 2) * (ℓ - ℓ_c)²` of a cross-linker at length `ℓ`. -/
def crossLinkerSpringPotential (Kc lc ℓ : ℝ) : ℝ := (Kc / 2) * (ℓ - lc) ^ 2

/-- Unfolding identity for `crossLinkerSpringPotential`. -/
theorem crossLinkerSpringPotential_def (Kc lc ℓ : ℝ) :
    crossLinkerSpringPotential Kc lc ℓ = (Kc / 2) * (ℓ - lc) ^ 2 := by
  unfold crossLinkerSpringPotential; rfl

/-- Cross-linker binding energy `(K_c / 2) * (‖x_i - x_j‖ - ℓ_c)²` (`\eqref{eq:ECL}`). -/
def crossLinkerEnergy (Kc lc : ℝ) (x_i x_j : Vec3) : ℝ := (Kc / 2) * (‖x_i - x_j‖ - lc) ^ 2

/-- Unfolding identity for `crossLinkerEnergy`. -/
@[simp, grind =]
theorem crossLinkerEnergy_def (Kc lc : ℝ) (x_i x_j : Vec3) :
    crossLinkerEnergy Kc lc x_i x_j = (Kc / 2) * (‖x_i - x_j‖ - lc) ^ 2 := by
  unfold crossLinkerEnergy; rfl

/-- Second-end cross-linker attachment rate `k_{on,s}(ℓ)` (`\eqref{eq:koneqn}`). -/
def crossLinkerBindRate (kon0 kBT Kc lc ℓ : ℝ) : ℝ :=
  kon0 * Real.exp (-(Kc / 2 * (ℓ - lc) ^ 2) / kBT)

/-- Unfolding identity for `crossLinkerBindRate`. -/
theorem crossLinkerBindRate_def (kon0 kBT Kc lc ℓ : ℝ) :
    crossLinkerBindRate kon0 kBT Kc lc ℓ =
      kon0 * Real.exp (-(Kc / 2 * (ℓ - lc) ^ 2) / kBT) := by
  unfold crossLinkerBindRate; rfl

/-- Detailed-balance Boltzmann ratio `k_{on,s}(ℓ) / k_{off,s}`. -/
theorem crossLinkerBindRate_div_koff (kon0 koff kBT Kc lc ℓ : ℝ) :
    crossLinkerBindRate kon0 kBT Kc lc ℓ / koff =
      (kon0 / koff) * Real.exp (-crossLinkerSpringPotential Kc lc ℓ / kBT) := by
  unfold crossLinkerBindRate crossLinkerSpringPotential; ring

/-- At the `2σ` Gaussian cutoff `ℓ_c + 2 √(k_B T / K_c)`, the binding rate is `k_{on,s}^0 e⁻²`. -/
theorem crossLinkerBindRate_two_sigma (kon0 : ℝ) {kBT Kc : ℝ} (lc : ℝ)
    (hkBT : 0 < kBT) (hKc : 0 < Kc) :
    crossLinkerBindRate kon0 kBT Kc lc (lc + 2 * Real.sqrt (kBT / Kc)) =
      kon0 * Real.exp (-2) := by
  unfold crossLinkerBindRate; congr 2
  have hsub : lc + 2 * Real.sqrt (kBT / Kc) - lc = 2 * Real.sqrt (kBT / Kc) := by ring
  rw [hsub, mul_pow, Real.sq_sqrt (div_nonneg hkBT.le hKc.le)]; field_simp [hkBT.ne', hKc.ne']

/-- Discretized cross-linker energy on Chebyshev fiber nodes via uniform resampling matrix `R_u`. -/
def crossLinkerDiscreteEnergy {Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ) (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) : ℝ :=
  crossLinkerEnergy Kc lc (upsamplePoint R_u X_i p) (upsamplePoint R_u X_j q)

/-- Unfolding identity for `crossLinkerDiscreteEnergy`. -/
theorem crossLinkerDiscreteEnergy_def {Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ) (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) :
    crossLinkerDiscreteEnergy Kc lc R_u p q X_i X_j =
      crossLinkerEnergy Kc lc (upsamplePoint R_u X_i p) (upsamplePoint R_u X_j q) := by
  unfold crossLinkerDiscreteEnergy; rfl

/-- Chebyshev nodal cross-linker force `F^(i)_a` on node `a` of fiber `i` (`\eqref{eq:ForceCL}`). -/
def crossLinkerForceI {Ncl Nx : ℕ} (Kc lc : ℝ) (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) (a : Fin Nx) : Vec3 :=
  let diff := upsamplePoint R_u X_i p - upsamplePoint R_u X_j q
  (-(Kc * (‖diff‖ - lc) * R_u p a)) • (‖diff‖⁻¹ • diff)

/-- Unfolding identity for `crossLinkerForceI`. -/
theorem crossLinkerForceI_def {Ncl Nx : ℕ} (Kc lc : ℝ) (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) (a : Fin Nx) :
    crossLinkerForceI Kc lc R_u p q X_i X_j a =
      let diff := upsamplePoint R_u X_i p - upsamplePoint R_u X_j q
      (-(Kc * (‖diff‖ - lc) * R_u p a)) • (‖diff‖⁻¹ • diff) := by
  unfold crossLinkerForceI; rfl

/-- Chebyshev nodal cross-linker force `F^(j)_b` on node `b` of fiber `j` (`\eqref{eq:ForceCL}`). -/
def crossLinkerForceJ {Ncl Nx : ℕ} (Kc lc : ℝ) (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) (b : Fin Nx) : Vec3 :=
  let diff := upsamplePoint R_u X_i p - upsamplePoint R_u X_j q
  (Kc * (‖diff‖ - lc) * R_u q b) • (‖diff‖⁻¹ • diff)

/-- Unfolding identity for `crossLinkerForceJ`. -/
theorem crossLinkerForceJ_def {Ncl Nx : ℕ} (Kc lc : ℝ) (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ)
    (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) (b : Fin Nx) :
    crossLinkerForceJ Kc lc R_u p q X_i X_j b =
      let diff := upsamplePoint R_u X_i p - upsamplePoint R_u X_j q
      (Kc * (‖diff‖ - lc) * R_u q b) • (‖diff‖⁻¹ • diff) := by
  unfold crossLinkerForceJ; rfl

/-- Exact gradient of `crossLinkerDiscreteEnergy` wrt `X_i a` equals `-crossLinkerForceI`. -/
theorem hasGradientAt_crossLinkerDiscreteEnergy_left {Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ) (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) (a : Fin Nx)
    (hne : upsamplePoint R_u X_i p ≠ upsamplePoint R_u X_j q) :
    HasGradientAt
      (fun y : Vec3 => crossLinkerDiscreteEnergy Kc lc R_u p q (Function.update X_i a y) X_j)
      (-crossLinkerForceI Kc lc R_u p q X_i X_j a) (X_i a) := by
  unfold crossLinkerDiscreteEnergy crossLinkerEnergy crossLinkerForceI; dsimp only
  rw [neg_smul, neg_neg]
  set r0 := ‖upsamplePoint R_u X_i p - upsamplePoint R_u X_j q‖
  have hspring : HasDerivAt (fun ℓ : ℝ => (Kc / 2) * (ℓ - lc) ^ 2) (Kc * (r0 - lc)) r0 := by
    have h1 := (((hasDerivAt_id r0).sub_const lc).pow 2).const_mul (Kc / 2)
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  exact hasGradientAt_radial_upsample R_u X_i p a (upsamplePoint R_u X_j q) hne hspring

/-- Exact gradient of `crossLinkerDiscreteEnergy` wrt `X_j b` equals `-crossLinkerForceJ`. -/
theorem hasGradientAt_crossLinkerDiscreteEnergy_right {Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ) (p q : Fin Ncl) (X_i X_j : Fin Nx → Vec3) (b : Fin Nx)
    (hne : upsamplePoint R_u X_i p ≠ upsamplePoint R_u X_j q) :
    HasGradientAt
      (fun y : Vec3 => crossLinkerDiscreteEnergy Kc lc R_u p q X_i (Function.update X_j b y))
      (-crossLinkerForceJ Kc lc R_u p q X_i X_j b) (X_j b) := by
  unfold crossLinkerDiscreteEnergy crossLinkerEnergy crossLinkerForceJ; dsimp only
  set r0 := ‖upsamplePoint R_u X_j q - upsamplePoint R_u X_i p‖
  have hspring : HasDerivAt (fun ℓ : ℝ => (Kc / 2) * (ℓ - lc) ^ 2) (Kc * (r0 - lc)) r0 := by
    have h1 := (((hasDerivAt_id r0).sub_const lc).pow 2).const_mul (Kc / 2)
    refine h1.congr_deriv ?_; simp only [id_eq]; ring
  have hrad := hasGradientAt_radial_upsample R_u X_j q b (upsamplePoint R_u X_i p) hne.symm hspring
  have hrew : (fun y : Vec3 => (Kc / 2) *
      (‖upsamplePoint R_u X_i p - upsamplePoint R_u (Function.update X_j b y) q‖ - lc) ^ 2) =
      fun y : Vec3 => (Kc / 2) *
        (‖upsamplePoint R_u (Function.update X_j b y) q - upsamplePoint R_u X_i p‖ - lc) ^ 2 :=
    funext fun y => by rw [norm_sub_rev]
  rw [hrew, hasGradientAt_iff_hasFDerivAt]; refine hrad.hasFDerivAt.congr_fderiv ?_
  rw [norm_sub_rev (upsamplePoint R_u X_j q),
    show upsamplePoint R_u X_j q - upsamplePoint R_u X_i p =
      -(upsamplePoint R_u X_i p - upsamplePoint R_u X_j q) from (neg_sub _ _).symm]
  ext v; simp only [InnerProductSpace.toDual_apply_apply, smul_neg, inner_neg_left, inner_smul_left,
    RCLike.conj_to_real]
  simp only [r0, norm_sub_rev (upsamplePoint R_u X_j q)]

/-- Zero net cross-linker force whenever `∑ a, R_u p a = 1` and `∑ b, R_u q b = 1`. -/
theorem sum_crossLinkerForce_add_eq_zero {Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ) (p q : Fin Ncl)
    (hp : ∑ a : Fin Nx, R_u p a = 1) (hq : ∑ b : Fin Nx, R_u q b = 1)
    (X_i X_j : Fin Nx → Vec3) :
    (∑ a : Fin Nx, crossLinkerForceI Kc lc R_u p q X_i X_j a) +
      (∑ b : Fin Nx, crossLinkerForceJ Kc lc R_u p q X_i X_j b) = 0 := by
  unfold crossLinkerForceI crossLinkerForceJ; dsimp only
  set diff := upsamplePoint R_u X_i p - upsamplePoint R_u X_j q
  set uvec : Vec3 := ‖diff‖⁻¹ • diff
  have hi : ∑ a : Fin Nx, (-(Kc * (‖diff‖ - lc) * R_u p a)) • uvec =
      -((Kc * (‖diff‖ - lc)) • uvec) := by
    have hfac : ∀ a : Fin Nx, (-(Kc * (‖diff‖ - lc) * R_u p a)) • uvec =
        R_u p a • (-((Kc * (‖diff‖ - lc)) • uvec)) := fun a => by
      dsimp only [uvec]; rw [neg_smul, smul_neg, neg_inj, smul_smul, smul_smul, smul_smul]; ring_nf
    simp_rw [hfac, ← Finset.sum_smul, hp, one_smul]
  have hj : ∑ b : Fin Nx, (Kc * (‖diff‖ - lc) * R_u q b) • uvec =
      (Kc * (‖diff‖ - lc)) • uvec := by
    have hfac : ∀ b : Fin Nx, (Kc * (‖diff‖ - lc) * R_u q b) • uvec =
        R_u q b • ((Kc * (‖diff‖ - lc)) • uvec) := fun b => by
      dsimp only [uvec]; rw [smul_smul, smul_smul, smul_smul]; ring_nf
    simp_rw [hfac, ← Finset.sum_smul, hq, one_smul]
  rw [hi, hj, neg_add_cancel]

/-- Kronecker-delta collocation specialization (`R^(u)_{p,a} = δ_{a,a₀}`,
`R^(u)_{q,b} = δ_{b,b₀}`). -/
theorem crossLinkerForce_collocation_delta {Ncl Nx : ℕ} (Kc lc : ℝ)
    (R_u : Matrix (Fin Ncl) (Fin Nx) ℝ) (p q : Fin Ncl) (a₀ b₀ : Fin Nx)
    (hp : ∀ a : Fin Nx, R_u p a = if a = a₀ then 1 else 0)
    (hq : ∀ b : Fin Nx, R_u q b = if b = b₀ then 1 else 0)
    (X_i X_j : Fin Nx → Vec3) (a b : Fin Nx) :
    crossLinkerForceI Kc lc R_u p q X_i X_j a =
      (if a = a₀ then -(Kc * (‖X_i a₀ - X_j b₀‖ - lc)) • (‖X_i a₀ - X_j b₀‖⁻¹ • (X_i a₀ - X_j b₀))
        else 0) ∧
    crossLinkerForceJ Kc lc R_u p q X_i X_j b =
      (if b = b₀ then (Kc * (‖X_i a₀ - X_j b₀‖ - lc)) • (‖X_i a₀ - X_j b₀‖⁻¹ • (X_i a₀ - X_j b₀))
        else 0) := by
  have hup_i : upsamplePoint R_u X_i p = X_i a₀ := by simp [upsamplePoint_apply, hp]
  have hup_j : upsamplePoint R_u X_j q = X_j b₀ := by simp [upsamplePoint_apply, hq]
  constructor
  · unfold crossLinkerForceI; dsimp only; rw [hup_i, hup_j, hp a]; split_ifs <;> simp [neg_smul]
  · unfold crossLinkerForceJ; dsimp only; rw [hup_i, hup_j, hq b]; split_ifs <;> simp

/-- Doubly-bound cross-linker record connecting filament `fiberI` at `sI` to `fiberJ` at `sJ`. -/
structure CrossLink (F : ℕ) where
  /-- First bound filament index. -/ fiberI : Fin F
  /-- Arclength coordinate on `fiberI`. -/ sI : ℝ
  /-- Second bound filament index. -/ fiberJ : Fin F
  /-- Arclength coordinate on `fiberJ`. -/ sJ : ℝ

/-- Symmetric predicate asserting `cl` connects filaments `i` and `j` at `(s_i, s_j)`. -/
def CrossLink.connectsAt {F : ℕ} (cl : CrossLink F) (i j : Fin F) (s_i s_j : ℝ) : Prop :=
  (cl.fiberI = i ∧ cl.fiberJ = j ∧ cl.sI = s_i ∧ cl.sJ = s_j) ∨
    (cl.fiberI = j ∧ cl.fiberJ = i ∧ cl.sI = s_j ∧ cl.sJ = s_i)

/-- Unfolding equivalence for `CrossLink.connectsAt`. -/
theorem CrossLink.connectsAt_def {F : ℕ} (cl : CrossLink F) (i j : Fin F) (s_i s_j : ℝ) :
    cl.connectsAt i j s_i s_j ↔
      (cl.fiberI = i ∧ cl.fiberJ = j ∧ cl.sI = s_i ∧ cl.sJ = s_j) ∨
        (cl.fiberI = j ∧ cl.fiberJ = i ∧ cl.sI = s_j ∧ cl.sJ = s_i) := by
  unfold CrossLink.connectsAt; exact Iff.rfl

/-- Symmetry of `CrossLink.connectsAt`. -/
theorem CrossLink.connectsAt_symm {F : ℕ} {cl : CrossLink F} {i j : Fin F} {s_i s_j : ℝ}
    (h : cl.connectsAt i j s_i s_j) : cl.connectsAt j i s_j s_i := h.symm

/-- Filament bundle graph (`SimpleGraph (Fin F)`): distinct filaments `i ≠ j` are adjacent iff two
cross-linkers connect `i` and `j` at points separated by at least `L / 4` along each fiber. -/
def bundleGraph {F : ℕ} (L : ℝ) (links : List (CrossLink F)) : SimpleGraph (Fin F) where
  Adj i j := i ≠ j ∧ ∃ cl₁ ∈ links, ∃ cl₂ ∈ links, ∃ s_i1 s_j1 s_i2 s_j2 : ℝ,
    cl₁.connectsAt i j s_i1 s_j1 ∧ cl₂.connectsAt i j s_i2 s_j2 ∧
      L / 4 ≤ |s_i1 - s_i2| ∧ L / 4 ≤ |s_j1 - s_j2|
  symm := ⟨fun _ _ ⟨hne, cl₁, hcl₁, cl₂, hcl₂, s_i1, s_j1, s_i2, s_j2, hc₁, hc₂, hdi, hdj⟩ =>
    ⟨hne.symm, cl₁, hcl₁, cl₂, hcl₂, s_j1, s_i1, s_j2, s_i2, hc₁.symm, hc₂.symm, hdj, hdi⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Adjacency characterization in `bundleGraph`. -/
@[simp, grind =]
theorem bundleGraph_adj_iff {F : ℕ} (L : ℝ) (links : List (CrossLink F)) (i j : Fin F) :
    (bundleGraph L links).Adj i j ↔
      i ≠ j ∧ ∃ cl₁ ∈ links, ∃ cl₂ ∈ links, ∃ s_i1 s_j1 s_i2 s_j2 : ℝ,
        cl₁.connectsAt i j s_i1 s_j1 ∧ cl₂.connectsAt i j s_i2 s_j2 ∧
          L / 4 ≤ |s_i1 - s_i2| ∧ L / 4 ≤ |s_j1 - s_j2| := by
  unfold bundleGraph; exact Iff.rfl

/-- A filament bundle in a cross-linked network is a connected component of
`bundleGraph L links`. -/
abbrev FiberBundle {F : ℕ} (L : ℝ) (links : List (CrossLink F)) :=
  (bundleGraph L links).ConnectedComponent

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint intended-domain non-vacuity witness across Sections 4 and 7 and Appendix B:
1. Exact nodal steric force gradient and action-reaction force balance on two parallel fibers
   separated by `0.5 < r_max = 1`;
2. Projected Newton-Armijo backtracking step (`exists_projectedNewton_armijo_step`) on two skew
   unit-speed fibers at interior point `(1 / 2, 1 / 2) ∈ [0, 1]²` with Hessian `2 I₂`, yielding a
   strictly decreasing feasible step with `‖WithLp.toLp 2 p‖ ≤ 0.1 * 1`;
3. Exact ellipse bounding-box theorem (`ellipse_bounding_box`) applied directly to
   `fiberQuadDistCoeffs` on the two skew fibers;
4. Domain combination (`combineRects`) on the four explicit normalized rectangles from
   Fig. `\ref{fig:DomComb}` (`DomainCombine.pdf`), merging the two overlapping rectangles
   `[0.04, 0.22] × [0.06, 0.23]` and `[0.18, 0.35] × [0.17, 0.34]` into
   `[0.04, 0.35] × [0.06, 0.34]` while keeping the two isolated rectangles
   `[0.53, 0.70] × [0.47, 0.76]` and `[0.71, 0.91] × [0.17, 0.36]` separate (3 output rectangles
   total);
5. Filament bundle graph (`bundleGraph`) on a 3-fiber network where fibers `0` and `1` are joined
   by two cross-linkers separated by `1 / 2 ≥ 1 / 4` (hence in the same `FiberBundle`) while
   fiber `2` has only a single cross-linker (hence isolated in its own `FiberBundle`). -/
theorem stericInteractions_nonvacuity_witness :
    let E_id : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w_trap : Fin 2 → ℝ := fun _ => 1 / 2
    let X_nodes_i : Fin 2 → Vec3 := fun p =>
      if p = 0 then WithLp.toLp 2 ![0, 0, 0] else WithLp.toLp 2 ![1, 0, 0]
    let X_nodes_j : Fin 2 → Vec3 := fun p =>
      if p = 0 then WithLp.toLp 2 ![0, 1 / 2, 0] else WithLp.toLp 2 ![1, 1 / 2, 0]
    let X_curve_i : ℝ → Vec3 := fun s => WithLp.toLp 2 ![s, 0, 0]
    let X_curve_j : ℝ → Vec3 := fun s => WithLp.toLp 2 ![0, 1 / 2, s]
    let s0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Q := fiberQuadDistCoeffs X_curve_i X_curve_j (1 / 2) (1 / 2) 1
    let R_blue : ArclengthRect := ⟨4 / 100, 22 / 100, 6 / 100, 23 / 100⟩
    let R_red : ArclengthRect := ⟨18 / 100, 35 / 100, 17 / 100, 34 / 100⟩
    let R_yellow : ArclengthRect := ⟨53 / 100, 70 / 100, 47 / 100, 76 / 100⟩
    let R_purple : ArclengthRect := ⟨71 / 100, 91 / 100, 17 / 100, 36 / 100⟩
    let links : List (CrossLink 3) :=
      [⟨0, 1 / 10, 1, 1 / 10⟩, ⟨0, 6 / 10, 1, 6 / 10⟩, ⟨1, 1 / 2, 2, 1 / 2⟩]
    -- (1) Exact nodal steric force gradient and action-reaction balance
    HasGradientAt
        (fun y : Vec3 => discreteStericPairEnergy 1 1 (1 / 4) E_id w_trap
          (Function.update X_nodes_i 0 y) X_nodes_j)
        (-stericNodalForce 1 1 (1 / 4) E_id w_trap X_nodes_i X_nodes_j 0) (X_nodes_i 0) ∧
    (∑ node : Fin 2, stericNodalForce 1 1 (1 / 4) E_id w_trap X_nodes_i X_nodes_j node) +
      (∑ node : Fin 2, stericNodalForce 1 1 (1 / 4) E_id w_trap X_nodes_j X_nodes_i node) = 0 ∧
    -- (2) Projected Newton-Armijo step on [0, 1]²
    (∃ (hH : H.IsHermitian),
      let B := newtonBoundarySet 1 (1 / 1000) s0 (sqDistGrad X_curve_i X_curve_j s0)
      let g_red := newtonReducedGrad B (sqDistGrad X_curve_i X_curve_j s0)
      let p := cappedNewtonDirection 1
        (newtonRawDirection B (modifiedNewtonInvHess 1000 hH) (sqDistGrad X_curve_i X_curve_j s0))
      ‖WithLp.toLp 2 p‖ ≤ 0.1 * 1 ∧ g_red ⬝ᵥ p < 0 ∧
        ∃ n : ℕ,
          let α : ℝ := (2 : ℝ) ^ (-(n : ℤ))
          let s_next := boxProject 1 (s0 + α • p)
          (∀ q : Fin 2, s_next q ∈ Set.Icc 0 1) ∧
          satisfiesArmijo X_curve_i X_curve_j 1 s0 g_red p α ∧
          sqDistObjective X_curve_i X_curve_j s_next < sqDistObjective X_curve_i X_curve_j s0) ∧
    -- (3) Exact ellipse bounding box on fiberQuadDistCoeffs
    (0 < Q.a ∧ 0 < Q.a * Q.b - Q.e ^ 2 ∧ Q.f < 0 ∧
      0 < ellipseDiscrimI Q ∧ 0 < ellipseDiscrimJ Q) ∧
    -- (4) Domain combination matching Fig. DomainCombine.pdf (4 rects -> 3 rects)
    (combineRects [R_blue, R_red, R_yellow, R_purple] = [R_blue.hull R_red, R_yellow, R_purple] ∧
      (combineRects [R_blue, R_red, R_yellow, R_purple]).length = 3) ∧
    -- (5) Filament bundle graph on a 3-fiber network
    ((bundleGraph 1 links).Adj 0 1 ∧ ¬(bundleGraph 1 links).Adj 0 2 ∧
      ¬(bundleGraph 1 links).Adj 1 2 ∧
      (bundleGraph 1 links).connectedComponentMk 0 = (bundleGraph 1 links).connectedComponentMk 1 ∧
      (bundleGraph 1 links).connectedComponentMk 0 ≠
        (bundleGraph 1 links).connectedComponentMk 2) := by
  dsimp only
  set E_id : Matrix (Fin 2) (Fin 2) ℝ := 1
  set w_trap : Fin 2 → ℝ := fun _ => 1 / 2
  let X_nodes_i : Fin 2 → Vec3 := fun p =>
    if p = 0 then WithLp.toLp 2 ![0, 0, 0] else WithLp.toLp 2 ![1, 0, 0]
  let X_nodes_j : Fin 2 → Vec3 := fun p =>
    if p = 0 then WithLp.toLp 2 ![0, 1 / 2, 0] else WithLp.toLp 2 ![1, 1 / 2, 0]
  -- (1) Nodal steric force gradient and force balance
  have hne_nodes : ∀ k j : Fin 2, w_trap k * w_trap j ≠ 0 →
      upsamplePoint E_id X_nodes_i k ≠ upsamplePoint E_id X_nodes_j j := by
    intro k j _ heq
    have hy := congrArg (fun v : Vec3 => v.ofLp 1) heq
    fin_cases k <;> fin_cases j <;>
      simp [E_id, upsamplePoint_apply, X_nodes_i, X_nodes_j] at hy
  have hE_row : ∀ k : Fin 2, ∑ node : Fin 2, E_id k node = 1 := fun k => by
    fin_cases k <;> simp [E_id]
  have hgrad_steric := hasGradientAt_discreteStericPairEnergy 1 1 (by norm_num : (0 : ℝ) < 1 / 4)
    E_id w_trap X_nodes_i X_nodes_j 0 hne_nodes
  have hbal_steric := sum_stericNodalForce_add_eq_zero 1 1 (1 / 4) E_id w_trap hE_row
    X_nodes_i X_nodes_j
  -- (2) Projected Newton-Armijo step
  let X_curve_i : ℝ → Vec3 := fun s => WithLp.toLp 2 ![s, 0, 0]
  let X_curve_j : ℝ → Vec3 := fun s => WithLp.toLp 2 ![0, 1 / 2, s]
  let s0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hs0 : ∀ q : Fin 2, s0 q ∈ Set.Icc (0 : ℝ) 1 := fun q => by
    fin_cases q <;> simp [s0] <;> norm_num
  have hXi_diff : Differentiable ℝ X_curve_i := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiable.comp ?_
    rw [differentiable_pi]; intro a
    fin_cases a
    · exact differentiable_id
    · exact differentiable_const (0 : ℝ)
    · exact differentiable_const (0 : ℝ)
  have hXj_diff : Differentiable ℝ X_curve_j := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiable.comp ?_
    rw [differentiable_pi]; intro a
    fin_cases a
    · exact differentiable_const (0 : ℝ)
    · exact differentiable_const (1 / 2 : ℝ)
    · exact differentiable_id
  have hderiv_i : ∀ s : ℝ, deriv X_curve_i s = WithLp.toLp 2 ![1, 0, 0] := by
    intro s
    have h1 : HasDerivAt X_curve_i (WithLp.toLp 2 ![1, 0, 0]) s := by
      have hpi : HasDerivAt (fun t : ℝ => (![t, 0, 0] : Fin 3 → ℝ)) ![1, 0, 0] s :=
        (((hasDerivAt_id s).smul_const (![1, 0, 0] : Fin 3 → ℝ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by ext a; fin_cases a <;> simp)).congr_deriv
          (by ext a; fin_cases a <;> simp)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        s hpi
    exact h1.deriv
  have hderiv_j : ∀ s : ℝ, deriv X_curve_j s = WithLp.toLp 2 ![0, 0, 1] := by
    intro s
    have h1 : HasDerivAt X_curve_j (WithLp.toLp 2 ![0, 0, 1]) s := by
      have hpi : HasDerivAt (fun t : ℝ => (![0, 1 / 2, t] : Fin 3 → ℝ)) ![0, 0, 1] s :=
        (((hasDerivAt_const s (![0, 1 / 2, 0] : Fin 3 → ℝ)).add
          ((hasDerivAt_id s).smul_const (![0, 0, 1] : Fin 3 → ℝ))).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t => by ext a; fin_cases a <;> simp)).congr_deriv
          (by ext a; fin_cases a <;> simp)
      exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt
        s hpi
    exact h1.deriv
  have hgrad_val : sqDistGrad X_curve_i X_curve_j s0 = ![1, 1] := by
    ext q; fin_cases q
    · change sqDistGrad X_curve_i X_curve_j s0 0 = 1
      rw [sqDistGrad_zero, hderiv_i]
      simp [s0, X_curve_i, X_curve_j, PiLp.inner_apply, Fin.sum_univ_three]
    · change sqDistGrad X_curve_i X_curve_j s0 1 = 1
      rw [sqDistGrad_one, hderiv_j]
      simp [s0, X_curve_i, X_curve_j, PiLp.inner_apply, Fin.sum_univ_three]
  have hg_ne : newtonReducedGrad (newtonBoundarySet 1 (1 / 1000) s0
      (sqDistGrad X_curve_i X_curve_j s0)) (sqDistGrad X_curve_i X_curve_j s0) ≠ 0 := by
    intro h0
    have h0' := congrFun h0 0
    rw [newtonReducedGrad_apply, hgrad_val] at h0'
    by_cases hmem : (0 : Fin 2) ∈ newtonBoundarySet 1 (1 / 1000) s0 ![1, 1]
    · rw [mem_newtonBoundarySet_iff] at hmem
      simp [s0] at hmem
      norm_num at hmem
    · simp only [hmem, ↓reduceIte, Matrix.cons_val_zero] at h0'
      norm_num at h0'
  let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hH : H.IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext i j; fin_cases i <;> fin_cases j <;> simp [H]
  have hpos_eig : 0 < max (hH.eigenvalues 0) (hH.eigenvalues 1) := by
    have he0 : hH.eigenvalues 0 = 2 := by
      rw [hH.eigenvalues_eq 0]
      have hnorm : star (hH.eigenvectorBasis 0).ofLp ⬝ᵥ (hH.eigenvectorBasis 0).ofLp = 1 := by
        have hor : ‖hH.eigenvectorBasis 0‖ ^ 2 = 1 := by
          rw [hH.eigenvectorBasis.orthonormal.1 (0 : Fin 2), one_pow]
        have hsq : ‖hH.eigenvectorBasis 0‖ ^ 2 =
            ∑ i : Fin 2, ‖(hH.eigenvectorBasis 0).ofLp i‖ ^ 2 :=
          EuclideanSpace.norm_sq_eq (hH.eigenvectorBasis 0)
        rw [hsq, Fin.sum_univ_two] at hor
        rw [dotProduct, Fin.sum_univ_two]
        simpa [Real.norm_eq_abs, sq_abs, star_trivial, sq] using hor
      dsimp only [H]
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm, mul_one,
        RCLike.re_to_real]
    rw [he0]; exact lt_max_of_lt_left zero_lt_two
  have hnewton := exists_projectedNewton_armijo_step zero_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
    (by norm_num : (1 : ℝ) ≤ 1000) hs0 (hXi_diff (s0 0)) (hXj_diff (s0 1)) hH hpos_eig hg_ne
  -- (3) Ellipse bounding box on fiberQuadDistCoeffs
  let Q := fiberQuadDistCoeffs X_curve_i X_curve_j (1 / 2) (1 / 2) 1
  have hdd_i : deriv (deriv X_curve_i) (1 / 2) = 0 := by
    have hfn : deriv X_curve_i = fun _ => WithLp.toLp 2 ![1, 0, 0] := funext hderiv_i
    rw [hfn]; simp
  have hdd_j : deriv (deriv X_curve_j) (1 / 2) = 0 := by
    have hfn : deriv X_curve_j = fun _ => WithLp.toLp 2 ![0, 0, 1] := funext hderiv_j
    rw [hfn]; simp
  have hQa : Q.a = 1 := by
    dsimp only [Q]; rw [fiberQuadDistCoeffs_def, hderiv_i, hdd_i]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hQb : Q.b = 1 := by
    dsimp only [Q]; rw [fiberQuadDistCoeffs_def, hderiv_j, hdd_j]
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have hQe : Q.e = 0 := by
    dsimp only [Q]; rw [fiberQuadDistCoeffs_def, hderiv_i, hderiv_j]
    simp [PiLp.inner_apply, Fin.sum_univ_three]
  have hQf : Q.f = -(1 / 4) := by
    dsimp only [Q]; rw [fiberQuadDistCoeffs_def]
    simp only [X_curve_i, X_curve_j, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three,
      PiLp.sub_apply, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hQa_pos : 0 < Q.a := by linarith
  have hQdet_pos : 0 < Q.a * Q.b - Q.e ^ 2 := by rw [hQa, hQb, hQe]; norm_num
  have hQf_neg : Q.f < 0 := by linarith
  obtain ⟨⟨hdiscI, hdiscJ⟩, _, _, _, _⟩ := ellipse_bounding_box Q hQa_pos hQdet_pos hQf_neg
  -- (4) Domain combination matching DomainCombine.pdf
  let R_blue : ArclengthRect := ⟨4 / 100, 22 / 100, 6 / 100, 23 / 100⟩
  let R_red : ArclengthRect := ⟨18 / 100, 35 / 100, 17 / 100, 34 / 100⟩
  let R_yellow : ArclengthRect := ⟨53 / 100, 70 / 100, 47 / 100, 76 / 100⟩
  let R_purple : ArclengthRect := ⟨71 / 100, 91 / 100, 17 / 100, 36 / 100⟩
  have hcomb : combineRects [R_blue, R_red, R_yellow, R_purple] =
      [R_blue.hull R_red, R_yellow, R_purple] := by
    rw [combineRects_def]
    have hsort : ([R_blue, R_red, R_yellow, R_purple].mergeSort
        fun R₁ R₂ => decide (R₁.a_i ≤ R₂.a_i)) = [R_blue, R_red, R_yellow, R_purple] := by
      refine List.mergeSort_of_pairwise ?_
      simp [R_blue, R_red, R_yellow, R_purple]
      norm_num
    rw [hsort]
    have hov12 : R_blue.overlaps R_red = true := by
      rw [ArclengthRect.overlaps_def, decide_eq_true_eq]
      simp [R_blue, R_red]; norm_num
    have hov12_3 : (R_blue.hull R_red).overlaps R_yellow = false := by
      rw [ArclengthRect.overlaps_def, decide_eq_false_iff_not]
      simp [ArclengthRect.hull, R_blue, R_red, R_yellow]; norm_num
    have hov34 : R_yellow.overlaps R_purple = false := by
      rw [ArclengthRect.overlaps_def, decide_eq_false_iff_not]
      simp [R_yellow, R_purple]; norm_num
    simp [mergeSortedRects, hov12, hov12_3, hov34]
  -- (5) Filament bundle graph on 3 fibers
  let links : List (CrossLink 3) :=
    [⟨0, 1 / 10, 1, 1 / 10⟩, ⟨0, 6 / 10, 1, 6 / 10⟩, ⟨1, 1 / 2, 2, 1 / 2⟩]
  have hadj01 : (bundleGraph 1 links).Adj 0 1 := by
    rw [bundleGraph_adj_iff]
    refine ⟨by decide, ⟨0, 1 / 10, 1, 1 / 10⟩, by simp [links],
      ⟨0, 6 / 10, 1, 6 / 10⟩, by simp [links], 1 / 10, 1 / 10, 6 / 10, 6 / 10,
      Or.inl ⟨rfl, rfl, rfl, rfl⟩, Or.inl ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩ <;> norm_num
  have hnot02 : ¬(bundleGraph 1 links).Adj 0 2 := by
    rw [bundleGraph_adj_iff]
    rintro ⟨_, cl₁, hcl₁, _, _, _, _, _, _, hc₁, _, _, _⟩
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hcl₁
    rcases hcl₁ with rfl | rfl | rfl <;>
      simp [CrossLink.connectsAt] at hc₁
  have hnot12 : ¬(bundleGraph 1 links).Adj 1 2 := by
    rw [bundleGraph_adj_iff]
    rintro ⟨_, cl₁, hcl₁, cl₂, hcl₂, s1_1, s2_1, s1_2, s2_2, hc₁, hc₂, hdi, _⟩
    simp only [links, List.mem_cons, List.not_mem_nil, or_false] at hcl₁ hcl₂
    have hs1 : (2 : ℝ)⁻¹ = s1_1 ∧ (2 : ℝ)⁻¹ = s2_1 := by
      rcases hcl₁ with rfl | rfl | rfl
      · simp [CrossLink.connectsAt] at hc₁
      · simp [CrossLink.connectsAt] at hc₁
      · simpa [CrossLink.connectsAt] using hc₁
    have hs2 : (2 : ℝ)⁻¹ = s1_2 ∧ (2 : ℝ)⁻¹ = s2_2 := by
      rcases hcl₂ with rfl | rfl | rfl
      · simp [CrossLink.connectsAt] at hc₂
      · simp [CrossLink.connectsAt] at hc₂
      · simpa [CrossLink.connectsAt] using hc₂
    rw [← hs1.1, ← hs2.1, sub_self, abs_zero] at hdi
    norm_num at hdi
  have hcc01 : (bundleGraph 1 links).connectedComponentMk 0 =
      (bundleGraph 1 links).connectedComponentMk 1 :=
    SimpleGraph.ConnectedComponent.eq.mpr hadj01.reachable
  have hcc02 : (bundleGraph 1 links).connectedComponentMk 0 ≠
      (bundleGraph 1 links).connectedComponentMk 2 := by
    intro hcc
    obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.mp hcc
    have hadj01_only : ∀ v : Fin 3, (bundleGraph 1 links).Adj 0 v → v = 1 := by
      intro v hadj
      fin_cases v
      · exact absurd hadj ((bundleGraph 1 links).loopless.irrefl 0)
      · rfl
      · exact absurd hadj hnot02
    have hadj10_only : ∀ v : Fin 3, (bundleGraph 1 links).Adj 1 v → v = 0 := by
      intro v hadj
      fin_cases v
      · rfl
      · exact absurd hadj ((bundleGraph 1 links).loopless.irrefl 1)
      · exact absurd hadj hnot12
    have hwalk : ∀ {u v : Fin 3}, (bundleGraph 1 links).Walk u v → v = 2 → u = 0 ∨ u = 1 →
      False := by
      intro u v w' hv hu
      induction w' with
      | nil =>
        subst hv
        rcases hu with h0 | h1
        · exact absurd h0 (by decide)
        · exact absurd h1 (by decide)
      | @cons u' v' _ hadj _ ih =>
        rcases hu with rfl | rfl
        · exact ih hv (Or.inr (hadj01_only v' hadj))
        · exact ih hv (Or.inl (hadj10_only v' hadj))
    exact hwalk w rfl (Or.inl rfl)
  exact ⟨hgrad_steric, hbal_steric, ⟨hH, hnewton⟩, ⟨hQa_pos, hQdet_pos, hQf_neg, hdiscI, hdiscJ⟩,
    ⟨hcomb, by rw [hcomb]; rfl⟩, ⟨hadj01, hnot02, hnot12, hcc01, hcc02⟩⟩

/-- Alias export of `stericInteractions_nonvacuity_witness`. -/
theorem stericInteractions_joint_nonvacuity :
    let E_id : Matrix (Fin 2) (Fin 2) ℝ := 1
    let w_trap : Fin 2 → ℝ := fun _ => 1 / 2
    let X_nodes_i : Fin 2 → Vec3 := fun p =>
      if p = 0 then WithLp.toLp 2 ![0, 0, 0] else WithLp.toLp 2 ![1, 0, 0]
    let X_nodes_j : Fin 2 → Vec3 := fun p =>
      if p = 0 then WithLp.toLp 2 ![0, 1 / 2, 0] else WithLp.toLp 2 ![1, 1 / 2, 0]
    let X_curve_i : ℝ → Vec3 := fun s => WithLp.toLp 2 ![s, 0, 0]
    let X_curve_j : ℝ → Vec3 := fun s => WithLp.toLp 2 ![0, 1 / 2, s]
    let s0 : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    let H : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)
    let Q := fiberQuadDistCoeffs X_curve_i X_curve_j (1 / 2) (1 / 2) 1
    let R_blue : ArclengthRect := ⟨4 / 100, 22 / 100, 6 / 100, 23 / 100⟩
    let R_red : ArclengthRect := ⟨18 / 100, 35 / 100, 17 / 100, 34 / 100⟩
    let R_yellow : ArclengthRect := ⟨53 / 100, 70 / 100, 47 / 100, 76 / 100⟩
    let R_purple : ArclengthRect := ⟨71 / 100, 91 / 100, 17 / 100, 36 / 100⟩
    let links : List (CrossLink 3) :=
      [⟨0, 1 / 10, 1, 1 / 10⟩, ⟨0, 6 / 10, 1, 6 / 10⟩, ⟨1, 1 / 2, 2, 1 / 2⟩]
    HasGradientAt
        (fun y : Vec3 => discreteStericPairEnergy 1 1 (1 / 4) E_id w_trap
          (Function.update X_nodes_i 0 y) X_nodes_j)
        (-stericNodalForce 1 1 (1 / 4) E_id w_trap X_nodes_i X_nodes_j 0) (X_nodes_i 0) ∧
    (∑ node : Fin 2, stericNodalForce 1 1 (1 / 4) E_id w_trap X_nodes_i X_nodes_j node) +
      (∑ node : Fin 2, stericNodalForce 1 1 (1 / 4) E_id w_trap X_nodes_j X_nodes_i node) = 0 ∧
    (∃ (hH : H.IsHermitian),
      let B := newtonBoundarySet 1 (1 / 1000) s0 (sqDistGrad X_curve_i X_curve_j s0)
      let g_red := newtonReducedGrad B (sqDistGrad X_curve_i X_curve_j s0)
      let p := cappedNewtonDirection 1
        (newtonRawDirection B (modifiedNewtonInvHess 1000 hH) (sqDistGrad X_curve_i X_curve_j s0))
      ‖WithLp.toLp 2 p‖ ≤ 0.1 * 1 ∧ g_red ⬝ᵥ p < 0 ∧
        ∃ n : ℕ,
          let α : ℝ := (2 : ℝ) ^ (-(n : ℤ))
          let s_next := boxProject 1 (s0 + α • p)
          (∀ q : Fin 2, s_next q ∈ Set.Icc 0 1) ∧
          satisfiesArmijo X_curve_i X_curve_j 1 s0 g_red p α ∧
          sqDistObjective X_curve_i X_curve_j s_next < sqDistObjective X_curve_i X_curve_j s0) ∧
    (0 < Q.a ∧ 0 < Q.a * Q.b - Q.e ^ 2 ∧ Q.f < 0 ∧
      0 < ellipseDiscrimI Q ∧ 0 < ellipseDiscrimJ Q) ∧
    (combineRects [R_blue, R_red, R_yellow, R_purple] = [R_blue.hull R_red, R_yellow, R_purple] ∧
      (combineRects [R_blue, R_red, R_yellow, R_purple]).length = 3) ∧
    ((bundleGraph 1 links).Adj 0 1 ∧ ¬(bundleGraph 1 links).Adj 0 2 ∧
      ¬(bundleGraph 1 links).Adj 1 2 ∧
      (bundleGraph 1 links).connectedComponentMk 0 = (bundleGraph 1 links).connectedComponentMk 1 ∧
      (bundleGraph 1 links).connectedComponentMk 0 ≠
        (bundleGraph 1 links).connectedComponentMk 2) :=
  stericInteractions_nonvacuity_witness

end Papers.arxiv_2408_15913

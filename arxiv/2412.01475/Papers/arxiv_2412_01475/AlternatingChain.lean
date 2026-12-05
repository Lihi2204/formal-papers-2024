module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. Haddad, "Planar radial mean bodies are
   convex", arXiv:2412.01475, https://arxiv.org/abs/2412.01475, DOI:
   https://doi.org/10.1090/proc/17444. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_01475.PolygonXRay

/-!
# Height-Ordered Alternation Insertion and Slice Bounds for Planar Convex Polygons

This module builds the combinatorial alternation-insertion machinery and orthogonal slice endpoint
bounds used to construct alternating generating families for planar convex polygons in
J. Haddad, *Planar radial mean bodies are convex* (`arXiv:2412.01475`, Section `\label{sec_cones}`):

- **Sorted labeled merges (`Papers.arxiv_2412_01475.mergeLabeled`)**: merges two strictly
  increasing height lists (`false` for the lower arc, `true` for the upper arc) while ordering
  equal heights `(h, false)` before `(h, true)`.
- **Alternating height insertion (`Papers.arxiv_2412_01475.altInsert`,
  `Papers.arxiv_2412_01475.AltInsertProp`)**: inserts midpoint heights whenever consecutive
  vertices lie on the same arc, preserving strict two-step growth and tracking parity and
  adjacent equal-height pairs.
- **Orthogonal slice bounds (`Papers.arxiv_2412_01475.sliceLo`,
  `Papers.arxiv_2412_01475.sliceHi`)**: lower and upper boundary coordinates along
  $t \cdot R u_0 + \mathbb{R} u_0 \cap K$, with convexity/concavity, strict separation on $(0, H)$,
  boundary characterization, and endpoint evaluation.

## Main declarations

- `Papers.arxiv_2412_01475.mergeLabeled`, `Papers.arxiv_2412_01475.mem_mergeLabeled`,
  `Papers.arxiv_2412_01475.pairwise_le_mergeLabeled`,
  `Papers.arxiv_2412_01475.mergeLabeled_eq_strict_or_pair`,
  `Papers.arxiv_2412_01475.mergeLabeled_append_of_lt`,
  `Papers.arxiv_2412_01475.mergeLabeled_cons_eq`.
- `Papers.arxiv_2412_01475.altInsert`, `Papers.arxiv_2412_01475.AltInsertProp`,
  `Papers.arxiv_2412_01475.altInsert_nil`, `Papers.arxiv_2412_01475.altInsert_weak_props`,
  `Papers.arxiv_2412_01475.altInsert_pair_false_true`.
- `Papers.arxiv_2412_01475.sliceLo`, `Papers.arxiv_2412_01475.sliceHi`,
  `Papers.arxiv_2412_01475.sliceLo_def`, `Papers.arxiv_2412_01475.sliceHi_def`,
  `Papers.arxiv_2412_01475.sliceSet_eq_Icc`,
  `Papers.arxiv_2412_01475.sliceLo_convex_sliceHi_concave`,
  `Papers.arxiv_2412_01475.sliceLo_lt_and_frontier_height_eq`,
  `Papers.arxiv_2412_01475.sliceEndpoints_zero_and_H`.

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2412.01475`):
- Section `\label{sec_cones}`, Propositions `\label{prop_convexinsomecone}`,
  `\label{prop_cone_union_tangent}` (height-ordered arc
  merging and slice geometry).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Pointwise RealInnerProductSpace Topology

namespace Papers.arxiv_2412_01475

open Convex

private lemma inner_self_rotRight (x : EuclideanSpace ℝ (Fin 2)) : ⟪x, rotRight x⟫ = 0 := by
  rw [real_inner_comm, inner_rotRight_self]

/-! ### Sorted labeled merge and alternating insertion -/

section AlternationLists

/-- Merge two strictly increasing height lists into a labeled non-decreasing list of `(h, isUpper)`
pairs, placing `(h, false)` before `(h, true)` when `l = u`. -/
noncomputable def mergeLabeled : List ℝ → List ℝ → List (ℝ × Bool)
  | [], us => us.map (·, true)
  | ls, [] => ls.map (·, false)
  | l :: ls, u :: us =>
    if l ≤ u then (l, false) :: mergeLabeled ls (u :: us)
    else (u, true) :: mergeLabeled (l :: ls) us

/-- Merging with an empty lower-arc list maps the upper-arc list with `true`. -/
@[simp, grind =]
theorem mergeLabeled_nil_left (us : List ℝ) :
    mergeLabeled [] us = us.map (·, true) := by
  simp [mergeLabeled]

/-- Merging with an empty upper-arc list maps the lower-arc list with `false`. -/
@[simp, grind =]
theorem mergeLabeled_nil_right (ls : List ℝ) :
    mergeLabeled ls [] = ls.map (·, false) := by
  cases ls <;> simp [mergeLabeled]

/-- When both input lists begin with the same height `h` and all elements of `ls` strictly exceed
`h`, `mergeLabeled (h :: ls) (h :: us)` places `(h, false)` immediately before `(h, true)` followed
by `mergeLabeled ls us`. -/
theorem mergeLabeled_cons_eq (h : ℝ) (ls us : List ℝ) (hls : ∀ x ∈ ls, h < x) :
    mergeLabeled (h :: ls) (h :: us) = (h, false) :: (h, true) :: mergeLabeled ls us := by
  rw [mergeLabeled, ite_eq_left_iff.mpr (fun hnot ↦ absurd le_rfl hnot)]
  cases ls with
  | nil => simp
  | cons l ls' =>
    have hnot : ¬ (l ≤ h) := not_le.mpr (hls l List.mem_cons_self)
    rw [mergeLabeled, ite_eq_right_iff.mpr (fun hle ↦ absurd hle hnot)]

/-- Membership characterization for `mergeLabeled`. -/
@[simp, grind =]
theorem mem_mergeLabeled :
    ∀ (ls us : List ℝ) (x : ℝ) (b : Bool),
      (x, b) ∈ mergeLabeled ls us ↔ if b then x ∈ us else x ∈ ls
  | [], us, x, b => by cases b <;> simp
  | l :: ls, [], x, b => by cases b <;> simp
  | l :: ls, u :: us, x, b => by
    by_cases hlu : l ≤ u
    · simp only [mergeLabeled, hlu, ↓reduceIte, List.mem_cons, mem_mergeLabeled ls (u :: us) x b]
      cases b <;> simp [eq_comm]
    · simp only [mergeLabeled, hlu, ↓reduceIte, List.mem_cons, mem_mergeLabeled (l :: ls) us x b]
      cases b <;> simp [eq_comm]

/-- If both input height lists are strictly increasing, the merged first coordinates are pairwise
non-decreasing. -/
theorem pairwise_le_mergeLabeled :
    ∀ (ls us : List ℝ),
      ls.Pairwise (· < ·) → us.Pairwise (· < ·) →
      ((mergeLabeled ls us).map Prod.fst).Pairwise (· ≤ ·)
  | [], us, _, hus => by
    simpa [mergeLabeled, List.map_map, Function.comp_def] using hus.imp (fun {a b} h ↦ h.le)
  | l :: ls, [], hls, _ => by
    simpa [mergeLabeled, List.map_map, Function.comp_def] using hls.imp (fun {a b} h ↦ h.le)
  | l :: ls, u :: us, hls, hus => by
    simp only [mergeLabeled]; split_ifs with hlu
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, pairwise_le_mergeLabeled ls (u :: us)
        (List.pairwise_cons.mp hls).2 hus⟩
      rcases List.mem_map.mp hy with ⟨⟨y', b⟩, hy_mem, rfl⟩
      rw [mem_mergeLabeled] at hy_mem; cases b
      · exact ((List.pairwise_cons.mp hls).1 y' hy_mem).le
      · rcases List.mem_cons.mp hy_mem with rfl | hy'
        · exact hlu
        · exact hlu.trans ((List.pairwise_cons.mp hus).1 y' hy').le
    · simp only [List.map_cons, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, pairwise_le_mergeLabeled (l :: ls) us hls
        (List.pairwise_cons.mp hus).2⟩
      rcases List.mem_map.mp hy with ⟨⟨y', b⟩, hy_mem, rfl⟩
      rw [mem_mergeLabeled] at hy_mem; cases b
      · rcases List.mem_cons.mp hy_mem with rfl | hy'
        · exact (not_le.mp hlu).le
        · exact ((not_le.mp hlu).trans ((List.pairwise_cons.mp hls).1 y' hy')).le
      · exact ((List.pairwise_cons.mp hus).1 y' hy_mem).le

/-- Adjacent pairs in `mergeLabeled ls us` either strictly increase in height or share equal height
with labels `(false, true)`. -/
theorem mergeLabeled_eq_strict_or_pair :
    ∀ (ls us : List ℝ),
      ls.Pairwise (· < ·) → us.Pairwise (· < ·) →
      ∀ (i : ℕ) (hi : i + 1 < (mergeLabeled ls us).length),
        (mergeLabeled ls us)[i].1 < (mergeLabeled ls us)[i + 1].1 ∨
        ((mergeLabeled ls us)[i].1 = (mergeLabeled ls us)[i + 1].1 ∧
          (mergeLabeled ls us)[i].2 = false ∧ (mergeLabeled ls us)[i + 1].2 = true)
  | [], [], _, _, i, hi => by simp at hi
  | [], u :: us, _, hus, i, hi => by
    have hlt : ((u :: us).map (·, true)).Pairwise (fun a b ↦ a.1 < b.1) := by
      simpa [List.pairwise_map] using hus
    left
    have hi' : i + 1 < ((u :: us).map (·, true)).length := by simpa [mergeLabeled] using hi
    simpa [mergeLabeled] using List.pairwise_iff_getElem.mp hlt i (i + 1) (by omega) hi' (by omega)
  | l :: ls, [], hls, _, i, hi => by
    have hlt : ((l :: ls).map (·, false)).Pairwise (fun a b ↦ a.1 < b.1) := by
      simpa [List.pairwise_map] using hls
    left
    have hi' : i + 1 < ((l :: ls).map (·, false)).length := by simpa [mergeLabeled] using hi
    simpa [mergeLabeled] using List.pairwise_iff_getElem.mp hlt i (i + 1) (by omega) hi' (by omega)
  | l :: ls, u :: us, hls, hus, i, hi => by
    by_cases hlu : l ≤ u
    · have heq : mergeLabeled (l :: ls) (u :: us) =
          (l, false) :: mergeLabeled ls (u :: us) := by simp [mergeLabeled, hlu]
      simp only [heq] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        cases ls with
        | nil =>
          rcases hlu.lt_or_eq with hlt | heqlu
          · exact Or.inl (by simp [hlt])
          · exact Or.inr (by simp [heqlu])
        | cons l' ls' =>
          have hll' : l < l' := (List.pairwise_cons.mp hls).1 l' List.mem_cons_self
          by_cases hl'u : l' ≤ u
          · exact Or.inl (by simp [mergeLabeled, hl'u, hll'])
          · rcases hlu.lt_or_eq with hlt | heqlu
            · exact Or.inl (by simp [mergeLabeled, hl'u, hlt])
            · exact Or.inr (by simp [mergeLabeled, hl'u, heqlu])
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact mergeLabeled_eq_strict_or_pair ls (u :: us) (List.pairwise_cons.mp hls).2 hus i'
          (by simp only [List.length_cons] at hi; omega)
    · have heq : mergeLabeled (l :: ls) (u :: us) =
          (u, true) :: mergeLabeled (l :: ls) us := by simp [mergeLabeled, hlu]
      simp only [heq] at hi ⊢
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hul : u < l := not_le.mp hlu
        cases us with
        | nil => exact Or.inl (by simp [hul])
        | cons u' us' =>
          have huu' : u < u' := (List.pairwise_cons.mp hus).1 u' List.mem_cons_self
          by_cases hlu' : l ≤ u'
          · exact Or.inl (by simp [mergeLabeled, hlu', hul])
          · exact Or.inl (by simp [mergeLabeled, hlu', huu'])
      | succ i' =>
        simp only [List.getElem_cons_succ]
        exact mergeLabeled_eq_strict_or_pair (l :: ls) us hls (List.pairwise_cons.mp hus).2 i'
          (by simp only [List.length_cons] at hi; omega)

/-- Block decomposition of `mergeLabeled` across two strictly separated prefixes and suffixes. -/
theorem mergeLabeled_append_of_lt :
    ∀ (l₁ u₁ ls₂ us₂ : List ℝ),
      (∀ x ∈ l₁, ∀ y ∈ us₂, x < y) → (∀ y ∈ u₁, ∀ x ∈ ls₂, y < x) →
      (∀ x ∈ l₁, ∀ y ∈ ls₂, x < y) → (∀ y ∈ u₁, ∀ x ∈ us₂, y < x) →
      mergeLabeled (l₁ ++ ls₂) (u₁ ++ us₂) = mergeLabeled l₁ u₁ ++ mergeLabeled ls₂ us₂
  | [], [], ls₂, us₂, _, _, _, _ => by simp
  | [], y :: u₁, ls₂, us₂, hlu, hul, hll, huu => by
    cases ls₂ with
    | nil => simp [List.map_append]
    | cons x ls₂' =>
      have hnot : ¬ (x ≤ y) := not_le.mpr (hul y List.mem_cons_self x List.mem_cons_self)
      simp only [List.nil_append, List.cons_append, mergeLabeled, hnot, ↓reduceIte]
      rw [← List.nil_append (x :: ls₂'), mergeLabeled_append_of_lt [] u₁ (x :: ls₂') us₂
        (fun _ h _ _ ↦ by cases h) (fun z hz w hw ↦ hul z (List.mem_cons_of_mem y hz) w hw)
        (fun _ h _ _ ↦ by cases h) (fun z hz w hw ↦ huu z (List.mem_cons_of_mem y hz) w hw)]
      simp [List.map_cons]
  | x :: l₁, [], ls₂, us₂, hlu, hul, hll, huu => by
    cases us₂ with
    | nil => simp [mergeLabeled_nil_right, List.map_append]
    | cons y us₂' =>
      have hxy : x ≤ y := (hlu x List.mem_cons_self y List.mem_cons_self).le
      simp only [List.nil_append, List.cons_append, mergeLabeled, hxy, ↓reduceIte]
      rw [← List.nil_append (y :: us₂'), mergeLabeled_append_of_lt l₁ [] ls₂ (y :: us₂')
        (fun z hz w hw ↦ hlu z (List.mem_cons_of_mem x hz) w hw) (fun _ h _ _ ↦ by cases h)
        (fun z hz w hw ↦ hll z (List.mem_cons_of_mem x hz) w hw) (fun _ h _ _ ↦ by cases h)]
      simp [mergeLabeled_nil_right, List.map_cons]
  | x :: l₁, y :: u₁, ls₂, us₂, hlu, hul, hll, huu => by
    simp only [List.cons_append, mergeLabeled]; split_ifs with hxy
    · rw [← List.cons_append,
        mergeLabeled_append_of_lt l₁ (y :: u₁) ls₂ us₂
          (fun z hz w hw ↦ hlu z (List.mem_cons_of_mem x hz) w hw) hul
          (fun z hz w hw ↦ hll z (List.mem_cons_of_mem x hz) w hw) huu]
      rfl
    · rw [← List.cons_append,
        mergeLabeled_append_of_lt (x :: l₁) u₁ ls₂ us₂ hlu
          (fun z hz w hw ↦ hul z (List.mem_cons_of_mem y hz) w hw) hll
          (fun z hz w hw ↦ huu z (List.mem_cons_of_mem y hz) w hw)]
      rfl

/-- Given a previous height `prev` and expected parity label `needUpper`, `altInsert` transforms
a non-decreasing labeled height list into an alternating height list by inserting midpoints
`(prev + h) / 2` whenever `isUpper ≠ needUpper`. -/
noncomputable def altInsert (prev : ℝ) (needUpper : Bool) : List (ℝ × Bool) → List ℝ
  | [] => []
  | (h, isUpper) :: rest =>
    if isUpper == needUpper then h :: altInsert h (!needUpper) rest
    else (prev + h) / 2 :: h :: altInsert h needUpper rest

/-- Evaluation of `altInsert` on an empty list. -/
@[simp, grind =]
theorem altInsert_nil (prev : ℝ) (needUpper : Bool) : altInsert prev needUpper [] = [] :=
  rfl

/-- Structural invariants satisfied by the height list `L` produced by `altInsert`: membership in
`Ioo prev H`, non-decreasing order, strict two-step growth, adjacent equalities only at `(false,
true)` pairs with fixed parity, and parity-preserving inclusion of all elements of `xs`. -/
def AltInsertProp (H : ℝ) (xs : List (ℝ × Bool)) (prev : ℝ) (needUpper : Bool)
    (L : List ℝ) : Prop :=
  (∀ y ∈ L, y ∈ Ioo prev H) ∧
  L.Pairwise (· ≤ ·) ∧
  (∀ (i : ℕ) (hi : i + 2 < L.length), L[i] < L[i + 2]) ∧
  (∀ (i : ℕ) (hi : i + 1 < L.length),
    L[i] < L[i + 1] ∨
    (L[i] = L[i + 1] ∧ ((i % 2 = 0) ↔ needUpper = false) ∧
      (L[i], false) ∈ xs ∧ (L[i], true) ∈ xs)) ∧
  (∀ p ∈ xs, ∃ (i : ℕ) (hi : i < L.length), L[i] = p.1 ∧ ((i % 2 = 0) ↔ p.2 = needUpper))

/-- Definitional unfolding of `AltInsertProp`. -/
theorem altInsertProp_def (H : ℝ) (xs : List (ℝ × Bool)) (prev : ℝ) (needUpper : Bool)
    (L : List ℝ) :
    AltInsertProp H xs prev needUpper L =
      ((∀ y ∈ L, y ∈ Ioo prev H) ∧
      L.Pairwise (· ≤ ·) ∧
      (∀ (i : ℕ) (hi : i + 2 < L.length), L[i] < L[i + 2]) ∧
      (∀ (i : ℕ) (hi : i + 1 < L.length),
        L[i] < L[i + 1] ∨
        (L[i] = L[i + 1] ∧ ((i % 2 = 0) ↔ needUpper = false) ∧
          (L[i], false) ∈ xs ∧ (L[i], true) ∈ xs)) ∧
      (∀ p ∈ xs, ∃ (i : ℕ) (hi : i < L.length), L[i] = p.1 ∧ ((i % 2 = 0) ↔ p.2 = needUpper))) :=
  rfl

/-- Correctness of `altInsert`: every height list produced by `altInsert prev needUpper xs`
satisfies `AltInsertProp H xs prev needUpper`. -/
theorem altInsert_weak_props {H : ℝ} :
    ∀ (n : ℕ) (xs : List (ℝ × Bool)) (prev : ℝ) (needUpper : Bool),
      xs.length ≤ n →
      (∀ p ∈ xs, p.1 ∈ Ioo prev H) →
      ((xs.map Prod.fst).Pairwise (· ≤ ·)) →
      (∀ (i : ℕ) (hi : i + 1 < xs.length),
        xs[i].1 < xs[i + 1].1 ∨
        (xs[i].1 = xs[i + 1].1 ∧ xs[i].2 = false ∧ xs[i + 1].2 = true)) →
      AltInsertProp H xs prev needUpper (altInsert prev needUpper xs) := by
  intro n; induction n with
  | zero =>
    intro xs prev needUpper hlen _ _ _
    cases xs with
    | nil => simp [AltInsertProp, altInsert]
    | cons _ _ => simp at hlen
  | succ n ih =>
    intro xs prev needUpper hlen hmem hpair hstrict
    cases xs with
    | nil => simp [AltInsertProp, altInsert]
    | cons p₀ rest =>
      rcases p₀ with ⟨h, b⟩
      have hh_mem : h ∈ Ioo prev H := hmem (h, b) List.mem_cons_self
      by_cases heq_next : ∃ (p₁ : ℝ × Bool) (rest' : List (ℝ × Bool)),
          rest = p₁ :: rest' ∧ h = p₁.1
      · obtain ⟨⟨h', b'⟩, rest', rfl, rfl⟩ := heq_next
        have hstep0 := hstrict 0 (by simp)
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, lt_self_iff_false,
          false_or] at hstep0
        obtain ⟨_, hb, hb'⟩ := hstep0
        subst hb; subst hb'
        have hrest'_gt : ∀ p ∈ rest', h < p.1 := fun p hp ↦ by
          have hle_p : h ≤ p.1 :=
            (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 p.1 (List.mem_map_of_mem hp)
          rcases hle_p.lt_or_eq with hlt | heqp
          · exact hlt
          · exfalso
            cases rest' with
            | nil => cases hp
            | cons p2 rest'' =>
              have h01 := hstrict 1 (by simp only [List.length_cons]; omega)
              simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h01
              rcases h01 with hlt | ⟨_, htrue, _⟩
              · have hp2 : p2.1 ≤ p.1 := by
                  rcases List.mem_cons.mp hp with rfl | hp''
                  · exact le_rfl
                  · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp
                      (List.pairwise_cons.mp hpair).2).2).1 p.1 (List.mem_map_of_mem hp''))
                linarith
              · exact Bool.noConfusion htrue
        have hrest'_mem : ∀ p ∈ rest', p.1 ∈ Ioo h H := fun p hp ↦
          ⟨hrest'_gt p hp, (hmem p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp))).2⟩
        have hrest'_pair : (rest'.map Prod.fst).Pairwise (· ≤ ·) :=
          (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).2
        have hrest'_strict : ∀ (i : ℕ) (hi : i + 1 < rest'.length),
            rest'[i].1 < rest'[i + 1].1 ∨
            (rest'[i].1 = rest'[i + 1].1 ∧ rest'[i].2 = false ∧ rest'[i + 1].2 = true) :=
          fun i hi ↦ hstrict (i + 2) (by simp only [List.length_cons]; omega)
        obtain ⟨ih_mem, ih_pair, ih_lt2, ih_adj, ih_par⟩ := ih rest' h false
          (by simp only [List.length_cons] at hlen; omega) hrest'_mem hrest'_pair hrest'_strict
        cases needUpper
        · have heq : altInsert prev false ((h, false) :: (h, true) :: rest') =
              h :: h :: altInsert h false rest' := by simp [altInsert]
          have ih_gt : ∀ y ∈ altInsert h false rest', h < y := fun y hy ↦ (ih_mem y hy).1
          rw [AltInsertProp, heq]
          refine ⟨fun y hy ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hh_mem
            · rcases List.mem_cons.mp hy' with rfl | hy''
              · exact hh_mem
              · exact ⟨hh_mem.1.trans (ih_mem y hy'').1, (ih_mem y hy'').2⟩
          · exact List.pairwise_cons.mpr ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun h1 ↦ h1.ge)
              fun hy' ↦ (ih_gt y hy').le,
              List.pairwise_cons.mpr ⟨fun y hy ↦ (ih_gt y hy).le, ih_pair⟩⟩
          · intro i hi
            cases i with
            | zero =>
              have hget : (h :: h :: altInsert h false rest')[2] ∈
                  altInsert h false rest' := by simp
              exact ih_gt _ hget
            | succ i' =>
              cases i' with
              | zero =>
                have hget : (h :: h :: altInsert h false rest')[3] ∈
                    altInsert h false rest' := by simp
                exact ih_gt _ hget
              | succ i'' => exact ih_lt2 i'' (by simp only [List.length_cons] at hi; omega)
          · intro i hi
            cases i with
            | zero =>
              right
              exact ⟨rfl, by simp, List.mem_cons_self,
                List.mem_cons_of_mem _ List.mem_cons_self⟩
            | succ i' =>
              cases i' with
              | zero =>
                left
                have hget : (h :: h :: altInsert h false rest')[2] ∈
                    altInsert h false rest' := by simp
                exact ih_gt _ hget
              | succ i'' =>
                rcases ih_adj i'' (by simp only [List.length_cons] at hi; omega) with
                  hlt | ⟨heqi, hpar, hm1, hm2⟩
                · exact Or.inl hlt
                · right
                  refine ⟨heqi, ?_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm1),
                    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)⟩
                  have ha : ((i'' + 2) % 2 = 0) ↔ (i'' % 2 = 0) := by omega
                  exact ha.trans hpar
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨0, by simp, rfl, by simp⟩
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · exact ⟨1, by simp, rfl, by simp⟩
              · obtain ⟨i, hi, hget, hiff⟩ := ih_par p hp''
                refine ⟨i + 2, by simp only [List.length_cons]; omega, hget, ?_⟩
                have ha : ((i + 2) % 2 = 0) ↔ (i % 2 = 0) := by omega
                exact ha.trans hiff
        · have heq : altInsert prev true ((h, false) :: (h, true) :: rest') =
              (prev + h) / 2 :: h :: h :: altInsert h false rest' := by simp [altInsert]
          have hmid_mem : (prev + h) / 2 ∈ Ioo prev H :=
            ⟨by linarith [hh_mem.1], by linarith [hh_mem.1, hh_mem.2]⟩
          have ih_gt : ∀ y ∈ altInsert h false rest', h < y := fun y hy ↦ (ih_mem y hy).1
          rw [AltInsertProp, heq]
          refine ⟨fun y hy ↦ ?_, ?_, ?_, ?_, fun p hp ↦ ?_⟩
          · rcases List.mem_cons.mp hy with rfl | hy'
            · exact hmid_mem
            · rcases List.mem_cons.mp hy' with rfl | hy''
              · exact hh_mem
              · rcases List.mem_cons.mp hy'' with rfl | hy'''
                · exact hh_mem
                · exact ⟨hh_mem.1.trans (ih_mem y hy''').1, (ih_mem y hy''').2⟩
          · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_,
              List.pairwise_cons.mpr ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun h1 ↦ h1.ge)
                fun hy' ↦ (ih_gt y hy').le,
                List.pairwise_cons.mpr ⟨fun y hy ↦ (ih_gt y hy).le, ih_pair⟩⟩⟩
            rcases List.mem_cons.mp hy with rfl | hy'; · linarith [hh_mem.1]
            rcases List.mem_cons.mp hy' with rfl | hy''; · linarith [hh_mem.1]
            linarith [hh_mem.1, ih_gt y hy'']
          · intro i hi
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              linarith [hh_mem.1]
            | succ i' =>
              cases i' with
              | zero =>
                have hget : ((prev + h) / 2 :: h :: h :: altInsert h false rest')[3] ∈
                    altInsert h false rest' := by simp
                exact ih_gt _ hget
              | succ i'' =>
                cases i'' with
                | zero =>
                  have hget : ((prev + h) / 2 :: h :: h :: altInsert h false rest')[4] ∈
                      altInsert h false rest' := by simp
                  exact ih_gt _ hget
                | succ i''' => exact ih_lt2 i''' (by simp only [List.length_cons] at hi; omega)
          · intro i hi
            cases i with
            | zero =>
              left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; linarith [hh_mem.1]
            | succ i' =>
              cases i' with
              | zero =>
                right
                exact ⟨rfl, by simp, List.mem_cons_self,
                  List.mem_cons_of_mem _ List.mem_cons_self⟩
              | succ i'' =>
                cases i'' with
                | zero =>
                  left
                  have hget : ((prev + h) / 2 :: h :: h :: altInsert h false rest')[3] ∈
                      altInsert h false rest' := by simp
                  exact ih_gt _ hget
                | succ i''' =>
                  rcases ih_adj i''' (by simp only [List.length_cons] at hi; omega) with
                    hlt | ⟨heqi, hpar, hm1, hm2⟩
                  · exact Or.inl hlt
                  · right
                    refine ⟨heqi, ?_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm1),
                      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm2)⟩
                    have ha : ((i''' + 3) % 2 = 0) ↔ ¬ (i''' % 2 = 0) := by omega
                    have hb : (true = false) ↔ ¬ (false = false) := by simp
                    exact ha.trans ((not_congr hpar).trans hb.symm)
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨1, by simp, rfl, by simp⟩
            · rcases List.mem_cons.mp hp' with rfl | hp''
              · exact ⟨2, by simp, rfl, by simp⟩
              · obtain ⟨i, hi, hget, hiff⟩ := ih_par p hp''
                refine ⟨i + 3, by simp only [List.length_cons]; omega, hget, ?_⟩
                have ha : ((i + 3) % 2 = 0) ↔ ¬ (i % 2 = 0) := by omega
                have hb : (p.2 = true) ↔ ¬ (p.2 = false) := by cases p.2 <;> simp
                exact ha.trans ((not_congr hiff).trans hb.symm)
      · push Not at heq_next
        have hrest_gt : ∀ p ∈ rest, h < p.1 := fun p hp ↦ by
          have hle : h ≤ p.1 := (List.pairwise_cons.mp hpair).1 p.1 (List.mem_map_of_mem hp)
          rcases hle.lt_or_eq with hlt | heqp
          · exact hlt
          · exfalso
            cases rest with
            | nil => cases hp
            | cons p₁ rest' =>
              have hp₁ : h ≤ p₁.1 := (List.pairwise_cons.mp hpair).1 p₁.1
                (List.mem_map_of_mem List.mem_cons_self)
              have hp₁p : p₁.1 ≤ p.1 := by
                rcases List.mem_cons.mp hp with rfl | hp'
                · exact le_rfl
                · exact (List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 p.1
                    (List.mem_map_of_mem hp')
              exact heq_next p₁ rest' rfl (by linarith)
        have hrest_mem : ∀ p ∈ rest, p.1 ∈ Ioo h H := fun p hp ↦
          ⟨hrest_gt p hp, (hmem p (List.mem_cons_of_mem _ hp)).2⟩
        have hrest_pair : (rest.map Prod.fst).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hpair).2
        have hrest_strict : ∀ (i : ℕ) (hi : i + 1 < rest.length),
            rest[i].1 < rest[i + 1].1 ∨
            (rest[i].1 = rest[i + 1].1 ∧ rest[i].2 = false ∧ rest[i + 1].2 = true) :=
          fun i hi ↦ hstrict (i + 1) (by simp only [List.length_cons]; omega)
        by_cases hbn : b = needUpper
        · obtain ⟨ih_mem, ih_pair, ih_lt2, ih_adj, ih_par⟩ := ih rest h (!needUpper)
            (by simp only [List.length_cons] at hlen; omega) hrest_mem hrest_pair hrest_strict
          have heq : altInsert prev needUpper ((h, b) :: rest) =
              h :: altInsert h (!needUpper) rest := by simp [altInsert, hbn]
          have ih_gt : ∀ y ∈ altInsert h (!needUpper) rest, h < y := fun y hy ↦ (ih_mem y hy).1
          rw [AltInsertProp, heq]
          refine ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun h1 ↦ h1 ▸ hh_mem)
              fun hy' ↦ ⟨hh_mem.1.trans (ih_mem y hy').1, (ih_mem y hy').2⟩,
            List.pairwise_cons.mpr ⟨fun y hy ↦ (ih_gt y hy).le, ih_pair⟩, fun i hi ↦ ?_,
            fun i hi ↦ ?_, fun p hp ↦ ?_⟩
          · cases i with
            | zero =>
              have hget : (h :: altInsert h (!needUpper) rest)[2] ∈
                  altInsert h (!needUpper) rest := by simp
              exact ih_gt _ hget
            | succ i' => exact ih_lt2 i' (by simp only [List.length_cons] at hi; omega)
          · cases i with
            | zero =>
              left
              have hget : (h :: altInsert h (!needUpper) rest)[1] ∈
                  altInsert h (!needUpper) rest := by simp
              exact ih_gt _ hget
            | succ i' =>
              rcases ih_adj i' (by simp only [List.length_cons] at hi; omega) with
                hlt | ⟨heqi, hpar, hm1, hm2⟩
              · exact Or.inl hlt
              · right
                refine ⟨heqi, ?_, List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩
                have ha : ((i' + 1) % 2 = 0) ↔ ¬ (i' % 2 = 0) := by omega
                have hb : (needUpper = false) ↔ ¬ ((!needUpper) = false) := by
                  cases needUpper <;> simp
                exact ha.trans ((not_congr hpar).trans hb.symm)
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨0, by simp, rfl, by simp [hbn]⟩
            · obtain ⟨i, hi, hget, hiff⟩ := ih_par p hp'
              refine ⟨i + 1, by simp only [List.length_cons]; omega, hget, ?_⟩
              have h1 : ((i + 1) % 2 = 0) ↔ ¬ (i % 2 = 0) := by omega
              have h2 : (p.2 = needUpper) ↔ ¬ (p.2 = !needUpper) := by
                cases p.2 <;> cases needUpper <;> simp
              exact h1.trans ((not_congr hiff).trans h2.symm)
        · obtain ⟨ih_mem, ih_pair, ih_lt2, ih_adj, ih_par⟩ := ih rest h needUpper
            (by simp only [List.length_cons] at hlen; omega) hrest_mem hrest_pair hrest_strict
          have hbeq : (b == needUpper) = false := by
            cases b <;> cases needUpper <;> first | exact rfl | exact absurd rfl hbn
          have heq : altInsert prev needUpper ((h, b) :: rest) =
              (prev + h) / 2 :: h :: altInsert h needUpper rest := by simp [altInsert, hbeq]
          have hmid_mem : (prev + h) / 2 ∈ Ioo prev H :=
            ⟨by linarith [hh_mem.1], by linarith [hh_mem.1, hh_mem.2]⟩
          have ih_gt : ∀ y ∈ altInsert h needUpper rest, h < y := fun y hy ↦ (ih_mem y hy).1
          rw [AltInsertProp, heq]
          refine ⟨fun y hy ↦ (List.mem_cons.mp hy).elim (fun h1 ↦ h1 ▸ hmid_mem) fun hy' ↦
              (List.mem_cons.mp hy').elim (fun h2 ↦ h2 ▸ hh_mem) fun hy'' ↦
              ⟨hh_mem.1.trans (ih_mem y hy'').1, (ih_mem y hy'').2⟩,
            List.pairwise_cons.mpr ⟨fun y hy ↦
                (List.mem_cons.mp hy).elim (fun h1 ↦ by linarith [hh_mem.1])
                fun hy' ↦ by linarith [hh_mem.1, ih_gt y hy'],
              List.pairwise_cons.mpr ⟨fun y hy ↦ (ih_gt y hy).le, ih_pair⟩⟩,
            fun i hi ↦ ?_, fun i hi ↦ ?_, fun p hp ↦ ?_⟩
          · cases i with
            | zero =>
              have hget : ((prev + h) / 2 :: h :: altInsert h needUpper rest)[2] ∈
                  altInsert h needUpper rest := by simp
              exact (by linarith [hh_mem.1] : (prev + h) / 2 < h).trans (ih_gt _ hget)
            | succ i' =>
              cases i' with
              | zero =>
                have hget : ((prev + h) / 2 :: h :: altInsert h needUpper rest)[3] ∈
                    altInsert h needUpper rest := by simp
                exact ih_gt _ hget
              | succ i'' => exact ih_lt2 i'' (by simp only [List.length_cons] at hi; omega)
          · cases i with
            | zero =>
              left; simp only [List.getElem_cons_zero, List.getElem_cons_succ]; linarith [hh_mem.1]
            | succ i' =>
              cases i' with
              | zero =>
                left
                have hget : ((prev + h) / 2 :: h :: altInsert h needUpper rest)[2] ∈
                    altInsert h needUpper rest := by simp
                exact ih_gt _ hget
              | succ i'' =>
                rcases ih_adj i'' (by simp only [List.length_cons] at hi; omega) with
                  hlt | ⟨heqi, hpar, hm1, hm2⟩
                · exact Or.inl hlt
                · right
                  refine ⟨heqi, ?_, List.mem_cons_of_mem _ hm1, List.mem_cons_of_mem _ hm2⟩
                  have h1 : ((i'' + 2) % 2 = 0) ↔ (i'' % 2 = 0) := by omega
                  exact h1.trans hpar
          · rcases List.mem_cons.mp hp with rfl | hp'
            · exact ⟨1, by simp only [List.length_cons]; omega, rfl, by simp [hbn]⟩
            · obtain ⟨i, hi, hget, hiff⟩ := ih_par p hp'
              refine ⟨i + 2, by simp only [List.length_cons]; omega, hget, ?_⟩
              have h1 : ((i + 2) % 2 = 0) ↔ (i % 2 = 0) := by omega
              exact h1.trans hiff

/-- Locating an adjacent `(h₁, false) :: (h₂, true)` block inside the output of `altInsert`,
with exact parity. -/
theorem altInsert_pair_false_true (p s : List (ℝ × Bool)) (prev h₁ h₂ : ℝ)
    (needUpper : Bool) :
    ∃ (j : ℕ)
      (hj : j + 1 < (altInsert prev needUpper (p ++ (h₁, false) :: (h₂, true) :: s)).length),
      (altInsert prev needUpper (p ++ (h₁, false) :: (h₂, true) :: s))[j] = h₁ ∧
      (altInsert prev needUpper (p ++ (h₁, false) :: (h₂, true) :: s))[j + 1] = h₂ ∧
      ((j % 2 = 0) ↔ needUpper = false) := by
  induction p generalizing prev needUpper with
  | nil =>
    cases needUpper
    · exact ⟨0, by simp [altInsert], by simp [altInsert], by simp [altInsert], by simp⟩
    · exact ⟨1, by simp [altInsert], by simp [altInsert], by simp [altInsert], by simp⟩
  | cons p₀ rest ih =>
    rcases p₀ with ⟨h, b⟩
    by_cases hbn : b = needUpper
    · obtain ⟨j, hj, h1, h2, hiff⟩ := ih h (!needUpper)
      have heq :
          altInsert prev needUpper (((h, b) :: rest) ++ (h₁, false) :: (h₂, true) :: s) =
          h :: altInsert h (!needUpper) (rest ++ (h₁, false) :: (h₂, true) :: s) := by
        simp [altInsert, hbn]
      refine ⟨j + 1, by rw [heq]; simp only [List.length_cons]; omega,
        by simp only [heq, List.getElem_cons_succ]; exact h1,
        by simp only [heq, List.getElem_cons_succ]; exact h2, ?_⟩
      have ha : ((j + 1) % 2 = 0) ↔ ¬ (j % 2 = 0) := by omega
      have hb : (needUpper = false) ↔ ¬ ((!needUpper) = false) := by cases needUpper <;> simp
      exact ha.trans ((not_congr hiff).trans hb.symm)
    · obtain ⟨j, hj, h1, h2, hiff⟩ := ih h needUpper
      have hbeq : (b == needUpper) = false := by cases b <;> cases needUpper <;> simp_all
      have heq :
          altInsert prev needUpper (((h, b) :: rest) ++ (h₁, false) :: (h₂, true) :: s) =
          (prev + h) / 2 :: h ::
            altInsert h needUpper (rest ++ (h₁, false) :: (h₂, true) :: s) := by
        simp [altInsert, hbeq]
      refine ⟨j + 2, by rw [heq]; simp only [List.length_cons]; omega,
        by simp only [heq, List.getElem_cons_succ]; exact h1,
        by simp only [heq, List.getElem_cons_succ]; exact h2, ?_⟩
      have ha : ((j + 2) % 2 = 0) ↔ (j % 2 = 0) := by omega
      exact ha.trans hiff

end AlternationLists

/-! ### Lower and upper slice boundary graphs along a direction -/

section SliceGeometry

/-- Lower slice coordinate of $K$ in direction $u_0$ at height $t$:
$\inf \{s \in \mathbb{R} \mid t R u_0 + s u_0 \in K\}$. -/
noncomputable def sliceLo (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  sInf {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K}

/-- Definitional unfolding of `sliceLo`. -/
theorem sliceLo_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sliceLo K u₀ t = sInf {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K} :=
  rfl

/-- Upper slice coordinate of $K$ in direction $u_0$ at height $t$:
$\sup \{s \in \mathbb{R} \mid t R u_0 + s u_0 \in K\}$. -/
noncomputable def sliceHi (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) : ℝ :=
  sSup {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K}

/-- Definitional unfolding of `sliceHi`. -/
theorem sliceHi_def (K : Set (EuclideanSpace ℝ (Fin 2)))
    (u₀ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    sliceHi K u₀ t = sSup {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K} :=
  rfl

/-- Along any height $t \in [0, H]$ between $0 \in K$ and a top point $p_{\max} \in K$, the slice
set $\{s \mid t R u_0 + s u_0 \in K\}$ equals the closed interval
`[sliceLo K u₀ t, sliceHi K u₀ t]`. -/
theorem sliceSet_eq_Icc {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : IsConvexBody K)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {pMax : EuclideanSpace ℝ (Fin 2)}
    (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K) (hpMax_mem : pMax ∈ K)
    {t : ℝ} (ht0 : 0 ≤ t) (htH : t ≤ ⟪pMax, rotRight u₀⟫) (hH_pos : 0 < ⟪pMax, rotRight u₀⟫) :
    sliceLo K u₀ t ≤ sliceHi K u₀ t ∧
      {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K} = Icc (sliceLo K u₀ t) (sliceHi K u₀ t) := by
  let S := {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K}
  have hS_cpt : IsCompact S :=
    (Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hu₀, mul_one,
        Real.norm_eq_abs, Real.dist_eq]).isClosedEmbedding.isCompact_preimage hK.isCompact
  have hS_conv : Convex ℝ S := fun a ha b hb lam mu hla hmu hsum ↦ by
    change t • rotRight u₀ + (lam * a + mu * b) • u₀ ∈ K
    have hpt : t • rotRight u₀ + (lam * a + mu * b) • u₀ =
        lam • (t • rotRight u₀ + a • u₀) + mu • (t • rotRight u₀ + b • u₀) := by
      have h1 : lam • (t • rotRight u₀) + mu • (t • rotRight u₀) = t • rotRight u₀ := by
        rw [← add_smul, hsum, one_smul]
      calc _ = (lam • (t • rotRight u₀) + mu • (t • rotRight u₀)) +
              (lam • (a • u₀) + mu • (b • u₀)) := by rw [h1, smul_smul, smul_smul, add_smul]
        _ = _ := by rw [smul_add, smul_add]; abel
    rw [hpt]; exact hK.convex ha hb hla hmu hsum
  have hS_ne : S.Nonempty := by
    set lam := t / ⟪pMax, rotRight u₀⟫
    have hmem : lam • pMax ∈ K := by
      simpa using hK.convex h0_mem hpMax_mem (sub_nonneg.mpr ((div_le_one hH_pos).mpr htH))
        (div_nonneg ht0 hH_pos.le) (sub_add_cancel 1 lam)
    refine ⟨⟪lam • pMax, u₀⟫, ?_⟩
    have hrx : ⟪lam • pMax, rotRight u₀⟫ = t := by
      rw [real_inner_smul_left]; simp [lam, div_mul_cancel₀ _ hH_pos.ne']
    have heq := eq_inner_smul_add_rotRight hu₀ (lam • pMax)
    rw [hrx, add_comm] at heq; change t • rotRight u₀ + ⟪lam • pMax, u₀⟫ • u₀ ∈ K; rwa [← heq]
  obtain ⟨a, ha, hamin⟩ := hS_cpt.exists_isLeast hS_ne
  obtain ⟨b, hb, hbmax⟩ := hS_cpt.exists_isGreatest hS_ne
  have hS_eq : S = Icc a b := Subset.antisymm (fun _ hz ↦ ⟨hamin hz, hbmax hz⟩)
    ((hS_conv.isConnected hS_ne).Icc_subset ha hb)
  have hlo : sliceLo K u₀ t = a := by
    rw [sliceLo_def]; change sInf S = a; rw [hS_eq, csInf_Icc (hamin hb)]
  have hhi : sliceHi K u₀ t = b := by
    rw [sliceHi_def]; change sSup S = b; rw [hS_eq, csSup_Icc (hamin hb)]
  rw [hlo, hhi]; exact ⟨hamin hb, hS_eq⟩

/-- Convexity of `sliceLo K u₀` and concavity of `sliceHi K u₀` on $[0, H]$. -/
theorem sliceLo_convex_sliceHi_concave {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexBody K) {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {pMax : EuclideanSpace ℝ (Fin 2)} (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (hpMax_mem : pMax ∈ K) (hH_pos : 0 < ⟪pMax, rotRight u₀⟫)
    {t₁ t₂ a b : ℝ} (ht₁ : t₁ ∈ Icc 0 ⟪pMax, rotRight u₀⟫)
    (ht₂ : t₂ ∈ Icc 0 ⟪pMax, rotRight u₀⟫) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    sliceLo K u₀ (a * t₁ + b * t₂) ≤ a * sliceLo K u₀ t₁ + b * sliceLo K u₀ t₂ ∧
      a * sliceHi K u₀ t₁ + b * sliceHi K u₀ t₂ ≤ sliceHi K u₀ (a * t₁ + b * t₂) := by
  have ht_mem : a * t₁ + b * t₂ ∈ Icc 0 ⟪pMax, rotRight u₀⟫ :=
    ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩
  obtain ⟨hle1, hS1⟩ := sliceSet_eq_Icc hK hu₀ h0_mem hpMax_mem ht₁.1 ht₁.2 hH_pos
  obtain ⟨hle2, hS2⟩ := sliceSet_eq_Icc hK hu₀ h0_mem hpMax_mem ht₂.1 ht₂.2 hH_pos
  obtain ⟨_, hSt⟩ := sliceSet_eq_Icc hK hu₀ h0_mem hpMax_mem ht_mem.1 ht_mem.2 hH_pos
  have hcomb : ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc (sliceLo K u₀ t₁) (sliceHi K u₀ t₁) →
      s₂ ∈ Icc (sliceLo K u₀ t₂) (sliceHi K u₀ t₂) →
      a * s₁ + b * s₂ ∈ Icc (sliceLo K u₀ (a * t₁ + b * t₂))
        (sliceHi K u₀ (a * t₁ + b * t₂)) := fun {s₁ s₂} hs₁ hs₂ ↦ by
    have hc := hK.convex (hS1.ge hs₁) (hS2.ge hs₂) ha hb hab
    have hpt : a • (t₁ • rotRight u₀ + s₁ • u₀) + b • (t₂ • rotRight u₀ + s₂ • u₀) =
        (a * t₁ + b * t₂) • rotRight u₀ + (a * s₁ + b * s₂) • u₀ := by module
    rw [hpt] at hc; exact hSt.subset hc
  exact ⟨(hcomb (left_mem_Icc.mpr hle1) (left_mem_Icc.mpr hle2)).1,
    (hcomb (right_mem_Icc.mpr hle1) (right_mem_Icc.mpr hle2)).2⟩

/-- Strict separation `sliceLo K u₀ t < sliceHi K u₀ t` and characterization of $\partial K$ at
every interior height $t \in (0, H)$. -/
theorem sliceLo_lt_and_frontier_height_eq {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsConvexBody K) {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1)
    {pMax : EuclideanSpace ℝ (Fin 2)} (h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ K)
    (hpMax_mem : pMax ∈ K) (hH_pos : 0 < ⟪pMax, rotRight u₀⟫)
    (hK_ht : ∀ y ∈ K, ⟪y, rotRight u₀⟫ ∈ Icc 0 ⟪pMax, rotRight u₀⟫)
    {t : ℝ} (ht : t ∈ Ioo 0 ⟪pMax, rotRight u₀⟫) :
    sliceLo K u₀ t < sliceHi K u₀ t ∧
      ∀ y : EuclideanSpace ℝ (Fin 2), y ∈ frontier K ∧ ⟪y, rotRight u₀⟫ = t ↔
        y = t • rotRight u₀ + sliceLo K u₀ t • u₀ ∨
        y = t • rotRight u₀ + sliceHi K u₀ t • u₀ := by
  obtain ⟨c, hc⟩ := hK.nonempty_interior
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hnrx : ‖rotRight u₀‖ = 1 := by rw [norm_rotRight, hu₀]
  have hc_ht : ⟪c, rotRight u₀⟫ ∈ Ioo 0 ⟪pMax, rotRight u₀⟫ := by
    have hmem_pm : ∀ (s : ℝ), |s| < r → c + s • rotRight u₀ ∈ K := fun s hs ↦
      (hr_ball.trans interior_subset) (by
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hnrx, mul_one]
        exact hs)
    have h1 := (hK_ht _ (hmem_pm (-(r / 2)) (by
      rw [abs_neg, abs_of_pos (half_pos hr_pos)]; linarith))).1
    have h2 := (hK_ht _ (hmem_pm (r / 2) (by rw [abs_of_pos (half_pos hr_pos)]; linarith))).2
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hnrx, one_pow,
      mul_one] at h1 h2
    exact ⟨by linarith, by linarith⟩
  have hct_ex : ∃ c_t ∈ interior K, ⟪c_t, rotRight u₀⟫ = t := by
    rcases lt_trichotomy t ⟪c, rotRight u₀⟫ with hlt | heq | hgt
    · set lam := t / ⟪c, rotRight u₀⟫
      refine ⟨(1 - lam) • 0 + lam • c, hK.convex.combo_self_interior_mem_interior h0_mem hc
        (sub_nonneg.mpr ((div_le_one hc_ht.1).mpr hlt.le)) (div_pos ht.1 hc_ht.1)
        (sub_add_cancel 1 lam), ?_⟩
      rw [smul_zero, zero_add, real_inner_smul_left]; simp [lam, div_mul_cancel₀ _ hc_ht.1.ne']
    · exact ⟨c, hc, heq.symm⟩
    · set lam := (t - ⟪c, rotRight u₀⟫) / (⟪pMax, rotRight u₀⟫ - ⟪c, rotRight u₀⟫)
      have hden : 0 < ⟪pMax, rotRight u₀⟫ - ⟪c, rotRight u₀⟫ := sub_pos.mpr hc_ht.2
      refine ⟨(1 - lam) • c + lam • pMax, hK.convex.combo_interior_self_mem_interior hc hpMax_mem
        (sub_pos.mpr ((div_lt_one hden).mpr (by linarith [ht.2])))
        (div_nonneg (sub_nonneg.mpr hgt.le) hden.le) (sub_add_cancel 1 lam), ?_⟩
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
      simp only [lam]; field_simp [hden.ne']; ring
  obtain ⟨c_t, hct_int, hct_ht⟩ := hct_ex
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp isOpen_interior c_t hct_int
  have hct_eq : c_t = t • rotRight u₀ + ⟪c_t, u₀⟫ • u₀ := by
    conv_lhs => rw [eq_inner_smul_add_rotRight hu₀ c_t, hct_ht, add_comm]
  obtain ⟨hle, hS_eq⟩ := sliceSet_eq_Icc hK hu₀ h0_mem hpMax_mem ht.1.le ht.2.le hH_pos
  have hpm_K : ∀ s : ℝ, |s| < δ → t • rotRight u₀ + (⟪c_t, u₀⟫ + s) • u₀ ∈ K := fun s hs ↦
    (hδ_ball.trans interior_subset) (by
      rw [mem_ball, dist_eq_norm, show t • rotRight u₀ + (⟪c_t, u₀⟫ + s) • u₀ - c_t = s • u₀ by
        conv_lhs => rhs; rw [hct_eq]
        module, norm_smul, Real.norm_eq_abs, hu₀, mul_one]; exact hs)
  have hlo_lt : sliceLo K u₀ t ≤ ⟪c_t, u₀⟫ - δ / 2 :=
    (hS_eq.subset (hpm_K (-(δ / 2)) (by rw [abs_neg, abs_of_pos (half_pos hδ_pos)]; linarith))).1
  have hhi_gt : ⟪c_t, u₀⟫ + δ / 2 ≤ sliceHi K u₀ t :=
    (hS_eq.subset (hpm_K (δ / 2) (by rw [abs_of_pos (half_pos hδ_pos)]; linarith))).2
  have hseg_pt : ∀ (a b : ℝ), b ≠ a → ∀ s : ℝ,
      let lam := (s - a) / (b - a)
      (1 - lam) • (t • rotRight u₀ + a • u₀) + lam • (t • rotRight u₀ + b • u₀) =
        t • rotRight u₀ + s • u₀ := fun a b hba s ↦ by
    intro lam; have hc2 : (1 - lam) * a + lam * b = s := by
      simp only [lam]; field_simp [sub_ne_zero.mpr hba]; ring
    calc _ = ((1 - lam) + lam) • (t • rotRight u₀) + ((1 - lam) * a + lam * b) • u₀ := by module
      _ = _ := by rw [sub_add_cancel, one_smul, hc2]
  refine ⟨by linarith, fun y ↦ ⟨fun ⟨hy_front, hy_ht⟩ ↦ ?_, ?_⟩⟩
  · have hy_K : y ∈ K := hK.isClosed.closure_eq ▸ hy_front.1
    have hy_eq : y = t • rotRight u₀ + ⟪y, u₀⟫ • u₀ := by
      conv_lhs => rw [eq_inner_smul_add_rotRight hu₀ y, hy_ht, add_comm]
    have hy_mem_S : ⟪y, u₀⟫ ∈ {s : ℝ | t • rotRight u₀ + s • u₀ ∈ K} := by
      change t • rotRight u₀ + ⟪y, u₀⟫ • u₀ ∈ K; rwa [← hy_eq]
    have hy_Icc := hS_eq.subset hy_mem_S
    rcases hy_Icc.1.eq_or_lt with hlo_eq | hlo_lt'
    · left; rw [hy_eq, hlo_eq]
    · rcases hy_Icc.2.eq_or_lt with hhi_eq | hhi_lt'
      · right; rw [hy_eq, hhi_eq]
      · exfalso; apply hy_front.2
        rcases lt_trichotomy ⟪y, u₀⟫ ⟪c_t, u₀⟫ with hlt | heq | hgt
        · have hden : 0 < ⟪c_t, u₀⟫ - sliceLo K u₀ t := by linarith
          have hcomb := hseg_pt (sliceLo K u₀ t) ⟪c_t, u₀⟫ (sub_ne_zero.mp hden.ne') ⟪y, u₀⟫
          dsimp only at hcomb; rw [← hct_eq, ← hy_eq] at hcomb; rw [← hcomb]
          exact hK.convex.combo_self_interior_mem_interior (hS_eq.ge (left_mem_Icc.mpr hle))
            hct_int (sub_nonneg.mpr ((div_le_one hden).mpr (by linarith)))
            (div_pos (sub_pos.mpr hlo_lt') hden) (sub_add_cancel _ _)
        · rwa [hy_eq, heq, ← hct_eq]
        · have hden : 0 < sliceHi K u₀ t - ⟪c_t, u₀⟫ := by linarith
          have hcomb := hseg_pt ⟪c_t, u₀⟫ (sliceHi K u₀ t) (sub_ne_zero.mp hden.ne') ⟪y, u₀⟫
          dsimp only at hcomb; rw [← hct_eq, ← hy_eq] at hcomb; rw [← hcomb]
          exact hK.convex.combo_interior_self_mem_interior hct_int
            (hS_eq.ge (right_mem_Icc.mpr hle))
            (sub_pos.mpr ((div_lt_one hden).mpr (by linarith)))
            (div_nonneg (sub_nonneg.mpr hgt.le) hden.le)
            (sub_add_cancel _ _)
  · rintro (rfl | rfl)
    · refine ⟨⟨subset_closure (hS_eq.ge (left_mem_Icc.mpr hle)), fun hint ↦ ?_⟩,
        (inner_add_smul_rotRight hu₀ t (sliceLo K u₀ t)).1⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      have hmem : t • rotRight u₀ + (sliceLo K u₀ t - ε / 2) • u₀ ∈ K :=
        (hball.trans interior_subset)
        (by rw [mem_ball, dist_eq_norm, show _ - _ = (-(ε / 2)) • u₀ by module,
          norm_smul, norm_neg, Real.norm_of_nonneg (by positivity), hu₀, mul_one]; linarith)
      linarith [(hS_eq.subset hmem).1]
    · refine ⟨⟨subset_closure (hS_eq.ge (right_mem_Icc.mpr hle)), fun hint ↦ ?_⟩,
        (inner_add_smul_rotRight hu₀ t (sliceHi K u₀ t)).1⟩
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hint
      have hmem : t • rotRight u₀ + (sliceHi K u₀ t + ε / 2) • u₀ ∈ K :=
        (hball.trans interior_subset)
        (by rw [mem_ball, dist_eq_norm, show _ - _ = (ε / 2) • u₀ by module,
          norm_smul, Real.norm_of_nonneg (by positivity), hu₀, mul_one]; linarith)
      linarith [(hS_eq.subset hmem).2]

/-- When $q_{i_{\min}} = 0$ and $q_{i_{\max}}$ are the unique minimum- and maximum-height vertices
of a convex polygon $K$, both `sliceLo` and `sliceHi` collapse to singletons at heights $0$ and $H$.
-/
theorem sliceEndpoints_zero_and_H {K : Set (EuclideanSpace ℝ (Fin 2))} {k : ℕ}
    {q : Fin k → EuclideanSpace ℝ (Fin 2)} (hpoly : IsPolygonBoundary K q)
    {u₀ : EuclideanSpace ℝ (Fin 2)} (hu₀ : ‖u₀‖ = 1) {i_min i_max : Fin k}
    (hq_min : q i_min = 0)
    (hmin_lt : ∀ i, i ≠ i_min → 0 < ⟪q i, rotRight u₀⟫)
    (hmax_gt : ∀ i, i ≠ i_max → ⟪q i, rotRight u₀⟫ < ⟪q i_max, rotRight u₀⟫) :
    (sliceLo K u₀ 0 = 0 ∧ sliceHi K u₀ 0 = 0) ∧
    (sliceLo K u₀ ⟪q i_max, rotRight u₀⟫ = ⟪q i_max, u₀⟫ ∧
      sliceHi K u₀ ⟪q i_max, rotRight u₀⟫ = ⟪q i_max, u₀⟫) := by
  have huniq : ∀ (i₀ : Fin k) (sgn : ℝ),
      (∀ i, i ≠ i₀ → 0 < sgn * ⟪q i - q i₀, rotRight u₀⟫) →
      ∀ y ∈ K, ⟪y, rotRight u₀⟫ = ⟪q i₀, rotRight u₀⟫ → y = q i₀ := by
    intro i₀ sgn hpos y hy hy_ht
    rw [hpoly.eq_convexHull, convexHull_range_eq_exists_affineCombination] at hy
    obtain ⟨s, w, hw_nn, hw_sum, rfl⟩ := hy
    rw [s.affineCombination_eq_linear_combination q w hw_sum] at hy_ht ⊢
    have hsum_diff : ∑ i ∈ s, w i * (sgn * ⟪q i - q i₀, rotRight u₀⟫) = 0 := by
      have h0 : ∑ i ∈ s, w i * ⟪q i - q i₀, rotRight u₀⟫ = 0 := by
        simp_rw [inner_sub_left, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum,
          one_mul]
        have h1 : ∑ i ∈ s, w i * ⟪q i, rotRight u₀⟫ = ⟪∑ i ∈ s, w i • q i, rotRight u₀⟫ := by
          rw [sum_inner]; refine Finset.sum_congr rfl fun i _ ↦ (real_inner_smul_left _ _ _).symm
        rw [h1, hy_ht, sub_self]
      calc ∑ i ∈ s, w i * (sgn * ⟪q i - q i₀, rotRight u₀⟫)
          = sgn * ∑ i ∈ s, w i * ⟪q i - q i₀, rotRight u₀⟫ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 0 := by rw [h0, mul_zero]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦
      mul_nonneg (hw_nn i hi) (if h : i = i₀ then by simp [h] else (hpos i h).le)).mp hsum_diff
    have hw_zero : ∀ i ∈ s, i ≠ i₀ → w i = 0 := fun i hi hne ↦
      (mul_eq_zero.mp (hzero i hi)).resolve_right (hpos i hne).ne'
    by_cases hi₀ : i₀ ∈ s
    · have hwi₀ : w i₀ = 1 := by
        rw [← hw_sum, ← Finset.add_sum_erase s w hi₀,
          Finset.sum_eq_zero fun i hi ↦ hw_zero i (Finset.mem_of_mem_erase hi)
            (Finset.ne_of_mem_erase hi), add_zero]
      rw [← Finset.add_sum_erase s _ hi₀, Finset.sum_eq_zero fun i hi ↦ by
        rw [hw_zero i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), zero_smul],
        add_zero, hwi₀, one_smul]
    · exfalso; have : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi ↦
        hw_zero i hi (fun h ↦ hi₀ (h ▸ hi)); linarith
  have hz_set : {s : ℝ | (0 : ℝ) • rotRight u₀ + s • u₀ ∈ K} = {0} := by
    ext s; simp only [zero_smul, zero_add, mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hs ↦ ?_, fun hs ↦ by rw [hs, zero_smul, ← hq_min]; exact
      hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ _ ⟨i_min, rfl⟩⟩
    have heq := huniq i_min 1 (fun i hi ↦ by simpa [hq_min] using hmin_lt i hi) (s • u₀) hs (by
      rw [real_inner_smul_left, inner_self_rotRight, mul_zero, hq_min, inner_zero_left])
    rw [hq_min] at heq
    exact smul_eq_zero.mp heq |>.resolve_right (fun h0 ↦ by simp [h0] at hu₀)
  have hH_set : {s : ℝ | ⟪q i_max, rotRight u₀⟫ • rotRight u₀ + s • u₀ ∈ K} =
      {⟪q i_max, u₀⟫} := by
    ext s; simp only [mem_ofPred_eq, mem_singleton_iff]
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have heq := huniq i_max (-1) (fun i hi ↦ by
        rw [inner_sub_left]; linarith [hmax_gt i hi]) _ hs
        (inner_add_smul_rotRight hu₀ _ s).1
      simpa [(inner_add_smul_rotRight hu₀ _ s).2] using congrArg (fun v ↦ ⟪v, u₀⟫) heq
    · rw [hs, add_comm, ← eq_inner_smul_add_rotRight hu₀ (q i_max)]
      exact hpoly.eq_convexHull.symm ▸ subset_convexHull ℝ _ ⟨i_max, rfl⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [sliceLo_def, hz_set, csInf_singleton]
  · rw [sliceHi_def, hz_set, csSup_singleton]
  · rw [sliceLo_def, hH_set, csInf_singleton]
  · rw [sliceHi_def, hH_set, csSup_singleton]

end SliceGeometry

end Papers.arxiv_2412_01475

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Buchin, Maike Buchin, Joachim
   Gudmundsson, Aleksandr Popov, Sampson Wong, "Map-Matching Queries under Fréchet Distance on
   Low-Density Spanners", arXiv:2407.19304, https://arxiv.org/abs/2407.19304. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19304.GonzalezCluster
public import Papers.arxiv_2407_19304.DyadicPointLoc

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressed 2D Dyadic Clustering Data Structure (`lem:cluster_ds`, Section 4.2)

This module formalizes **Lemma 14 (`lem:cluster_ds`, `main.tex:820-826`)** of `arXiv:2407.19304`:
combining Gonzalez's `k`-center ordering (`GonzalezCluster.lean`), four orthant compressed 2D
dyadic trees (`DyadicTree.lean`), centroid box-location (`DyadicPointLoc.lean`), and bounded-scale
DFS (`collectDFS`), `ClusterDS` uses `O(n) ≤ O(n log n)` space and returns
`gonzalezCandidateSet P eps S` in `O(log n + (t / ε)²)` steps.
-/

public section

namespace Papers.arxiv_2407_19304

section ClusterDSSection

variable {V : Type*} [Fintype V] [DecidableEq V]

private theorem dist_le_of_mem_dyadicBox2 {B : DyadicBox 2} {x y : Point2}
    (hx : B.mem x) (hy : B.mem y) : dist x y ≤ Real.sqrt 2 * B.side := by
  have hmemx := DyadicBox.mem_iff.mp hx
  have hmemy := DyadicBox.mem_iff.mp hy
  have hcoord : ∀ i : Fin 2, |x i - y i| ≤ B.side := by
    intro i
    rcases hmemx i with ⟨hx1, hx2⟩
    rcases hmemy i with ⟨hy1, hy2⟩
    simp only [Int.cast_add, Int.cast_one] at hx2 hy2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  calc dist x y
      ≤ Real.sqrt 2 * max |x 0 - y 0| |x 1 - y 1| := dist_le_sqrt_two_mul_max x y
    _ ≤ Real.sqrt 2 * B.side :=
        mul_le_mul_of_nonneg_left (max_le (hcoord 0) (hcoord 1)) (Real.sqrt_nonneg _)

/-- All node boxes appearing in a compressed dyadic tree `T`. -/
def treeNodeBoxes {d : ℕ} : DyadicTree d → Finset (DyadicBox d)
  | .node b _ cs => insert b (go cs)
where
  go : List (DyadicTree d) → Finset (DyadicBox d)
    | [] => ∅
    | c :: rest => treeNodeBoxes c ∪ go rest

private theorem treeNodeBoxes_go_mem {d : ℕ} (cs : List (DyadicTree d)) (B : DyadicBox d) :
    B ∈ treeNodeBoxes.go cs ↔ ∃ c ∈ cs, B ∈ treeNodeBoxes c := by
  induction cs with
  | nil => simp [treeNodeBoxes.go]
  | cons c rest ih =>
    simp only [treeNodeBoxes.go, Finset.mem_union, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨c', hc', hB⟩)
      · exact ⟨c, Or.inl rfl, h⟩
      · exact ⟨c', Or.inr hc', hB⟩
    · rintro ⟨c', rfl | hc', hB⟩
      · exact Or.inl hB
      · exact Or.inr ⟨c', hc', hB⟩

private theorem mem_treeNodeBoxes_iff {d : ℕ} (T : DyadicTree d) (B : DyadicBox d) :
    B ∈ treeNodeBoxes T ↔ B = T.box ∨ ∃ c ∈ T.children, B ∈ treeNodeBoxes c := by
  cases T with
  | node b f cs =>
    simp only [treeNodeBoxes, Finset.mem_insert, DyadicTree.box_node, DyadicTree.children_node,
      treeNodeBoxes_go_mem]

private theorem card_treeNodeBoxes_le_size {d : ℕ} (T : DyadicTree d) :
    (treeNodeBoxes T).card ≤ T.size := by
  match T with
  | .node b f cs =>
    have hgo : ∀ l : List (DyadicTree d),
        (∀ c ∈ l, (treeNodeBoxes c).card ≤ c.size) →
        (treeNodeBoxes.go l).card ≤ (l.map DyadicTree.size).sum := by
      intro l
      induction l with
      | nil => intro _; simp [treeNodeBoxes.go]
      | cons c rest ih =>
        intro hall
        simp only [treeNodeBoxes.go, List.map_cons, List.sum_cons]
        have hc := hall c List.mem_cons_self
        have hrest := ih fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)
        have hu := Finset.card_union_le (treeNodeBoxes c) (treeNodeBoxes.go rest)
        omega
    have h1 := hgo cs fun c hc ↦ card_treeNodeBoxes_le_size c
    rw [DyadicTree.size_eq, DyadicTree.children_node]
    have h2 : (insert b (treeNodeBoxes.go cs)).card ≤ (treeNodeBoxes.go cs).card + 1 :=
      Finset.card_insert_le _ _
    simp only [treeNodeBoxes]
    omega
termination_by T.size
decreasing_by exact DyadicTree.size_child_lt hc

private theorem famBoxes_subset_treeNodeBoxes {d : ℕ} {T : DyadicTree d} {B : DyadicBox d}
    (hB : B ∈ T.famBoxes) : B ∈ treeNodeBoxes T := by
  match T with
  | .node b f cs =>
    rw [mem_treeNodeBoxes_iff]
    rcases DyadicTree.mem_famBoxes_iff.mp hB with ⟨_, rfl⟩ | ⟨c, hc, hBc⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨c, hc, famBoxes_subset_treeNodeBoxes hBc⟩
termination_by T.size
decreasing_by exact DyadicTree.size_child_lt hc

private theorem subbox_root_of_mem_treeNodeBoxes {d : ℕ} {T : DyadicTree d} (hval : T.IsValid)
    {B : DyadicBox d} (hB : B ∈ treeNodeBoxes T) : B.subbox T.box := by
  match T with
  | .node b f cs =>
    rw [mem_treeNodeBoxes_iff] at hB
    rcases hB with rfl | ⟨c, hc, hBc⟩
    · exact DyadicBox.subbox_refl _
    · have ⟨hc_strict, hc_val⟩ := hval.children_valid c hc
      exact DyadicBox.subbox_trans (subbox_root_of_mem_treeNodeBoxes hc_val hBc)
        (DyadicBox.subbox_of_strictSubbox hc_strict)
termination_by T.size
decreasing_by exact DyadicTree.size_child_lt hc

/-- Lookup a subtree of `T` by its root box `B`. -/
def lookupSubtree {d : ℕ} (B : DyadicBox d) : DyadicTree d → Option (DyadicTree d)
  | .node b f cs => if B = b then some (.node b f cs) else go B cs
where
  go (B : DyadicBox d) : List (DyadicTree d) → Option (DyadicTree d)
    | [] => none
    | c :: rest =>
      match lookupSubtree B c with
      | some U => some U
      | none => go B rest

private theorem mem_treeNodeBoxes_of_lookupSubtree_ne_none {d : ℕ} {B : DyadicBox d}
    {T : DyadicTree d} (hne : lookupSubtree B T ≠ none) : B ∈ treeNodeBoxes T := by
  match T with
  | .node b f cs =>
    unfold lookupSubtree at hne
    by_cases hEq : B = b
    · rw [mem_treeNodeBoxes_iff]; exact Or.inl hEq
    · simp only [hEq, ↓reduceIte] at hne
      rw [mem_treeNodeBoxes_iff]; right
      have hgo : ∀ l : List (DyadicTree d),
          (∀ c ∈ l, lookupSubtree B c ≠ none → B ∈ treeNodeBoxes c) →
          lookupSubtree.go B l ≠ none → ∃ c ∈ l, B ∈ treeNodeBoxes c := by
        intro l
        induction l with
        | nil => intro _ h; exact absurd rfl h
        | cons c rest ih =>
          intro hall hne'
          unfold lookupSubtree.go at hne'
          cases hlc : lookupSubtree B c with
          | some _ =>
            exact ⟨c, List.mem_cons_self, hall c List.mem_cons_self (by simp [hlc])⟩
          | none =>
            rw [hlc] at hne'
            obtain ⟨c', hc', hBc'⟩ := ih (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx)) hne'
            exact ⟨c', List.mem_cons_of_mem _ hc', hBc'⟩
      exact hgo cs (fun c hc h ↦ mem_treeNodeBoxes_of_lookupSubtree_ne_none h) hne
termination_by T.size
decreasing_by exact DyadicTree.size_child_lt hc

private theorem lookupSubtree_spec {d : ℕ} {T : DyadicTree d} (hval : T.IsValid)
    {B : DyadicBox d} (hB : B ∈ treeNodeBoxes T) :
    ∃ U : DyadicTree d, lookupSubtree B T = some U ∧ U.box = B ∧ U.IsValid ∧
      (∀ C ∈ U.famBoxes, C ∈ T.famBoxes) ∧
      (∀ C ∈ T.famBoxes, C.subbox B → C ∈ U.famBoxes) ∧
      (∀ C ∈ treeNodeBoxes U, C ∈ treeNodeBoxes T) := by
  match T with
  | .node b f cs =>
    rw [mem_treeNodeBoxes_iff] at hB
    unfold lookupSubtree
    by_cases hEq : B = b
    · subst hEq
      simp only [↓reduceIte]
      exact ⟨.node B f cs, rfl, rfl, hval, fun _ h ↦ h, fun _ h _ ↦ h, fun _ h ↦ h⟩
    · simp only [hEq, ↓reduceIte]
      rcases hB with hB0 | ⟨c₀, hc₀, hBc₀⟩
      · exact absurd hB0 hEq
      · have hch_val := hval.children_valid
        have hch_pw := hval.children_pairwise
        have hgo : ∀ l : List (DyadicTree d),
            (∀ c ∈ l, c.box.strictSubbox b ∧ c.IsValid) →
            (l.Pairwise fun c₁ c₂ ↦
              DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) →
            (∃ c ∈ l, B ∈ treeNodeBoxes c) →
            (∀ c ∈ l, B ∈ treeNodeBoxes c →
              ∃ U, lookupSubtree B c = some U ∧ U.box = B ∧ U.IsValid ∧
                (∀ C ∈ U.famBoxes, C ∈ c.famBoxes) ∧
                (∀ C ∈ c.famBoxes, C.subbox B → C ∈ U.famBoxes) ∧
                (∀ C ∈ treeNodeBoxes U, C ∈ treeNodeBoxes c)) →
            ∃ U, lookupSubtree.go B l = some U ∧ U.box = B ∧ U.IsValid ∧
              (∀ C ∈ U.famBoxes, ∃ c ∈ l, C ∈ c.famBoxes) ∧
              (∀ c ∈ l, ∀ C ∈ c.famBoxes, C.subbox B → C ∈ U.famBoxes) ∧
              (∀ C ∈ treeNodeBoxes U, ∃ c ∈ l, C ∈ treeNodeBoxes c) := by
          intro l
          induction l with
          | nil => rintro _ _ ⟨_, h, _⟩; exact absurd h List.not_mem_nil
          | cons c rest ih =>
            intro hcv hpw hex hih
            have ⟨hc_strict, hc_val⟩ := hcv c List.mem_cons_self
            have ⟨hc_ne_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw
            have hrest_cv : ∀ x ∈ rest, x.box.strictSubbox b ∧ x.IsValid := fun x hx ↦
              hcv x (List.mem_cons_of_mem _ hx)
            unfold lookupSubtree.go
            by_cases hBc : B ∈ treeNodeBoxes c
            · obtain ⟨U, hlu, hUbox, hUval, hUsub, hUcomp, hUnodes⟩ :=
                hih c List.mem_cons_self hBc
              rw [hlu]
              refine ⟨U, rfl, hUbox, hUval, fun C hCU ↦ ⟨c, List.mem_cons_self, hUsub C hCU⟩,
                fun x hx C hCx hCB ↦ ?_, fun C hCU ↦ ⟨c, List.mem_cons_self, hUnodes C hCU⟩⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact hUcomp C hCx hCB
              · have hBsubc := subbox_root_of_mem_treeNodeBoxes hc_val hBc
                have hCsubx := DyadicTree.mem_of_mem_famBoxes (hrest_cv x hx').2 hCx
                have hx1 := DyadicBox.mem_of_subbox (DyadicBox.subbox_trans hCB hBsubc) C.center_mem
                have hx2 := DyadicBox.mem_of_subbox hCsubx C.center_mem
                exact absurd ⟨hx1, hx2⟩ (DyadicBox.subOrthant_ne_disjoint hc_strict
                  (hrest_cv x hx').1 (hc_ne_rest x hx') C.center)
            · have hnone : lookupSubtree B c = none := by
                by_contra hne
                exact hBc (mem_treeNodeBoxes_of_lookupSubtree_ne_none hne)
              rw [hnone]
              have hex_rest : ∃ x ∈ rest, B ∈ treeNodeBoxes x := by
                rcases hex with ⟨x, hx, hBx⟩
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact absurd hBx hBc
                · exact ⟨x, hx', hBx⟩
              obtain ⟨U, hlu, hUbox, hUval, hUsub, hUcomp, hUnodes⟩ :=
                ih hrest_cv hrest_pw hex_rest fun x hx hBx ↦
                  hih x (List.mem_cons_of_mem _ hx) hBx
              refine ⟨U, hlu, hUbox, hUval,
                fun C hCU ↦ let ⟨x, hx, hCx⟩ := hUsub C hCU; ⟨x, List.mem_cons_of_mem _ hx, hCx⟩,
                fun x hx C hCx hCB ↦ ?_,
                fun C hCU ↦ let ⟨x, hx, hCx⟩ := hUnodes C hCU;
                  ⟨x, List.mem_cons_of_mem _ hx, hCx⟩⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · obtain ⟨y, hy, hBy⟩ := hex_rest
                have hBsuby := subbox_root_of_mem_treeNodeBoxes (hrest_cv y hy).2 hBy
                have hCsubc := DyadicTree.mem_of_mem_famBoxes hc_val hCx
                have hx1 := DyadicBox.mem_of_subbox (DyadicBox.subbox_trans hCB hBsuby) C.center_mem
                have hx2 := DyadicBox.mem_of_subbox hCsubc C.center_mem
                exact absurd ⟨hx2, hx1⟩
                  (DyadicBox.subOrthant_ne_disjoint hc_strict (hrest_cv y hy).1
                    (hc_ne_rest y hy) C.center)
              · exact hUcomp x hx' C hCx hCB
        obtain ⟨U, hlu, hUbox, hUval, hUsub, hUcomp, hUnodes⟩ :=
          hgo cs hch_val hch_pw ⟨c₀, hc₀, hBc₀⟩ fun c hc hBc ↦
            lookupSubtree_spec (hch_val c hc).2 hBc
        refine ⟨U, hlu, hUbox, hUval, ?_, ?_, ?_⟩
        · intro C hCU
          obtain ⟨c, hc, hCc⟩ := hUsub C hCU
          exact DyadicTree.mem_famBoxes_iff.mpr (Or.inr ⟨c, hc, hCc⟩)
        · intro C hCT hCB
          rcases DyadicTree.mem_famBoxes_iff.mp hCT with ⟨_, rfl⟩ | ⟨c, hc, hCc⟩
          · have hBsubc₀ := subbox_root_of_mem_treeNodeBoxes (hch_val c₀ hc₀).2 hBc₀
            have hBstrict := DyadicBox.strictSubbox_scale_lt (hch_val c₀ hc₀).1
            rw [DyadicTree.box_node] at hBstrict
            have h1 := DyadicBox.subbox_scale_le hBsubc₀
            have h2 := DyadicBox.subbox_scale_le hCB
            omega
          · exact hUcomp c hc C hCc hCB
        · intro C hCU
          obtain ⟨c, hc, hCc⟩ := hUnodes C hCU
          rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c, hc, hCc⟩
termination_by T.size
decreasing_by exact DyadicTree.size_child_lt hc

/-- Prune any subtree whose root box has scale `< kMin` (preserving all family boxes of scale
`≥ kMin`, structural validity, root box, and bounding size). -/
private def pruneScale {d : ℕ} (kMin : ℤ) : DyadicTree d → DyadicTree d
  | .node b f cs => .node b f (go kMin cs)
where
  go (kMin : ℤ) : List (DyadicTree d) → List (DyadicTree d)
    | [] => []
    | c :: rest => if kMin ≤ c.box.scale then pruneScale kMin c :: go kMin rest else go kMin rest

private theorem pruneScale_box {d : ℕ} (kMin : ℤ) (T : DyadicTree d) :
    (pruneScale kMin T).box = T.box := by
  cases T; rfl

private theorem pruneScale_go_mem {d : ℕ} (kMin : ℤ) (l : List (DyadicTree d))
    {x : DyadicTree d} (hx : x ∈ pruneScale.go kMin l) :
    ∃ y ∈ l, x = pruneScale kMin y := by
  induction l with
  | nil => simp [pruneScale.go] at hx
  | cons y ys ihy =>
    unfold pruneScale.go at hx
    split_ifs at hx
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨y, List.mem_cons_self, rfl⟩
      · obtain ⟨z, hz, rfl⟩ := ihy hx'
        exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩
    · obtain ⟨z, hz, rfl⟩ := ihy hx
      exact ⟨z, List.mem_cons_of_mem _ hz, rfl⟩

private theorem pruneScale_spec {d : ℕ} (kMin : ℤ) (T : DyadicTree d)
    (hval : T.IsValid) (hroot : kMin ≤ T.box.scale) (hfam : ∀ B ∈ T.famBoxes, kMin ≤ B.scale) :
    (pruneScale kMin T).IsValid ∧
    (pruneScale kMin T).famBoxes = T.famBoxes ∧
    (pruneScale kMin T).size ≤ T.size ∧
    ∀ B ∈ treeNodeBoxes (pruneScale kMin T), kMin ≤ B.scale := by
  match T with
  | .node b f cs =>
    have hch_val := hval.children_valid
    have hch_pw := hval.children_pairwise
    have hgo : ∀ l : List (DyadicTree d),
        (∀ c ∈ l, c.box.strictSubbox b ∧ c.IsValid) →
        (l.Pairwise fun c₁ c₂ ↦
          DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) →
        (∀ c ∈ l, ∀ B ∈ c.famBoxes, kMin ≤ B.scale) →
        (∀ c ∈ l, kMin ≤ c.box.scale →
          (pruneScale kMin c).IsValid ∧ (pruneScale kMin c).famBoxes = c.famBoxes ∧
          (pruneScale kMin c).size ≤ c.size ∧
          ∀ B ∈ treeNodeBoxes (pruneScale kMin c), kMin ≤ B.scale) →
        (∀ c ∈ pruneScale.go kMin l, c.box.strictSubbox b ∧ c.IsValid) ∧
        ((pruneScale.go kMin l).Pairwise fun c₁ c₂ ↦
          DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) ∧
        (∀ B, (∃ c ∈ pruneScale.go kMin l, B ∈ c.famBoxes) ↔ ∃ c ∈ l, B ∈ c.famBoxes) ∧
        ((pruneScale.go kMin l).map DyadicTree.size).sum ≤ (l.map DyadicTree.size).sum ∧
        (∀ c ∈ pruneScale.go kMin l, ∀ B ∈ treeNodeBoxes c, kMin ≤ B.scale) := by
      intro l
      induction l with
      | nil => intro _ _ _ _; simp [pruneScale.go]
      | cons c rest ih =>
        intro hcv hpw hfl hih
        have ⟨hc_strict, hc_val⟩ := hcv c List.mem_cons_self
        have ⟨hc_ne_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw
        have ⟨hr_ch, hr_pw, hr_fam, hr_sz, hr_sc⟩ :=
          ih (fun x hx ↦ hcv x (List.mem_cons_of_mem _ hx)) hrest_pw
            (fun x hx ↦ hfl x (List.mem_cons_of_mem _ hx))
            (fun x hx ↦ hih x (List.mem_cons_of_mem _ hx))
        unfold pruneScale.go
        by_cases hck : kMin ≤ c.box.scale
        · simp only [hck, ↓reduceIte]
          have ⟨hc'_val, hc'_fam, hc'_sz, hc'_sc⟩ := hih c List.mem_cons_self hck
          refine ⟨?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | hx'
            · rw [pruneScale_box]; exact ⟨hc_strict, hc'_val⟩
            · exact hr_ch x hx'
          · refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hr_pw⟩
            obtain ⟨y, hy, rfl⟩ := pruneScale_go_mem kMin rest hx
            rw [pruneScale_box, pruneScale_box]
            exact hc_ne_rest y hy
          · intro B
            simp only [List.mem_cons, exists_eq_or_imp, hc'_fam, hr_fam B]
          · simp only [List.map_cons, List.sum_cons]; omega
          · intro x hx B hB
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hc'_sc B hB
            · exact hr_sc x hx' B hB
        · simp only [hck, ↓reduceIte]
          have hc_empty : ∀ B, B ∉ c.famBoxes := fun B hBc ↦ by
            have hle1 : kMin ≤ B.scale := hfl c List.mem_cons_self B hBc
            have hle2 : B.scale ≤ c.box.scale :=
              DyadicBox.subbox_scale_le (DyadicTree.mem_of_mem_famBoxes hc_val hBc)
            omega
          refine ⟨hr_ch, hr_pw, fun B ↦ ?_, ?_, hr_sc⟩
          · rw [hr_fam B]
            constructor
            · rintro ⟨x, hx, hBx⟩; exact ⟨x, List.mem_cons_of_mem _ hx, hBx⟩
            · rintro ⟨x, hx, hBx⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact absurd hBx (hc_empty B)
              · exact ⟨x, hx', hBx⟩
          · simp only [List.map_cons, List.sum_cons]; omega
    have ⟨hres_ch, hres_pw, hres_fam, hres_sz, hres_sc⟩ :=
      hgo cs hch_val hch_pw
        (fun c hc B hB ↦ hfam B (DyadicTree.mem_famBoxes_iff.mpr (Or.inr ⟨c, hc, hB⟩)))
        (fun c hc hck ↦ pruneScale_spec kMin c (hch_val c hc).2 hck
          (fun B hB ↦ hfam B (DyadicTree.mem_famBoxes_iff.mpr (Or.inr ⟨c, hc, hB⟩))))
    refine ⟨?_, ?_, ?_, ?_⟩
    · unfold pruneScale; rw [DyadicTree.isValid_node_iff]; exact ⟨hres_ch, hres_pw⟩
    · ext B
      unfold pruneScale
      rw [DyadicTree.mem_famBoxes_iff, DyadicTree.mem_famBoxes_iff]
      simp only [DyadicTree.inFam_node, DyadicTree.box_node, DyadicTree.children_node]
      rw [hres_fam B]
    · unfold pruneScale
      rw [DyadicTree.size_eq, DyadicTree.size_eq]
      simp only [DyadicTree.children_node]
      omega
    · intro B hB
      unfold pruneScale at hB
      rw [mem_treeNodeBoxes_iff] at hB
      rcases hB with rfl | ⟨c, hc, hBc⟩
      · exact hroot
      · exact hres_sc c hc B hBc
termination_by T.size
decreasing_by exact DyadicTree.size_child_lt hc

/-- Bounded-scale DFS on a compressed 2D dyadic subtree `U` with stopping threshold `δ`, collecting
the minimum-Gonzalez-rank vertex of each stopped subtree whenever its rank is `≤ i`. -/
noncomputable def collectDFS (minVert : DyadicBox 2 → Option V) (rank : V → ℕ)
    (i : ℕ) (δ : ℝ) : DyadicTree 2 → Finset V
  | .node b _ cs =>
    @ite _ (b.side < δ ∨ cs = []) (Classical.propDecidable _)
      (match minVert b with
      | some v => if rank v ≤ i then {v} else ∅
      | none => ∅)
      (go minVert rank i δ cs)
where
  go (minVert : DyadicBox 2 → Option V) (rank : V → ℕ) (i : ℕ) (δ : ℝ) :
      List (DyadicTree 2) → Finset V
    | [] => ∅
    | c :: rest => collectDFS minVert rank i δ c ∪ go minVert rank i δ rest

/-- Exact number of tree nodes visited during `collectDFS`. -/
noncomputable def collectDFSSteps (δ : ℝ) : DyadicTree 2 → ℕ
  | .node b _ cs =>
    @ite _ (b.side < δ ∨ cs = []) (Classical.propDecidable _) 1 (1 + go δ cs)
where
  go (δ : ℝ) : List (DyadicTree 2) → ℕ
    | [] => 0
    | c :: rest => collectDFSSteps δ c + go δ rest

/-- Set of internal (non-stopped) node boxes visited during `collectDFS` (all satisfy `δ ≤ side`).
-/
noncomputable def collectDFSInternal (δ : ℝ) : DyadicTree 2 → Finset (DyadicBox 2)
  | .node b _ cs =>
    @ite _ (b.side < δ ∨ cs = []) (Classical.propDecidable _) ∅ (insert b (go δ cs))
where
  go (δ : ℝ) : List (DyadicTree 2) → Finset (DyadicBox 2)
    | [] => ∅
    | c :: rest => collectDFSInternal δ c ∪ go δ rest

private theorem collectDFSInternal_go_mem (δ : ℝ) (l : List (DyadicTree 2)) {B : DyadicBox 2}
    (hB : B ∈ collectDFSInternal.go δ l) : ∃ x ∈ l, B ∈ collectDFSInternal δ x := by
  induction l with
  | nil => simp [collectDFSInternal.go] at hB
  | cons y ys ihy =>
    simp only [collectDFSInternal.go, Finset.mem_union] at hB
    rcases hB with hy' | hys'
    · exact ⟨y, List.mem_cons_self, hy'⟩
    · obtain ⟨x, hx, hBx⟩ := ihy hys'
      exact ⟨x, List.mem_cons_of_mem _ hx, hBx⟩

private theorem collectDFSInternal_spec {U : DyadicTree 2} (hval : U.IsValid) (δ : ℝ) :
    (∀ B ∈ collectDFSInternal δ U, B.subbox U.box ∧ δ ≤ B.side) ∧
    collectDFSSteps δ U ≤ 1 + 4 * (collectDFSInternal δ U).card := by
  match U with
  | .node b f cs =>
    by_cases hstop : b.side < δ ∨ cs = []
    · unfold collectDFSInternal collectDFSSteps
      simp only [hstop, ↓reduceIte, Finset.notMem_empty, Finset.card_empty, mul_zero, add_zero,
        le_rfl, IsEmpty.forall_iff, implies_true, and_self]
    · have hb_ge : δ ≤ b.side := by push Not at hstop; exact hstop.1
      have hch_val := hval.children_valid
      have hch_len : cs.length ≤ 4 := by
        simpa [DyadicTree.children_node] using DyadicTree.children_length_le hval
      have hch_pw := hval.children_pairwise
      have hgo : ∀ l : List (DyadicTree 2),
          (∀ c ∈ l, c.box.strictSubbox b ∧ c.IsValid) →
          (l.Pairwise fun c₁ c₂ ↦
            DyadicBox.subOrthant b c₁.box ≠ DyadicBox.subOrthant b c₂.box) →
          (∀ c ∈ l, (∀ B ∈ collectDFSInternal δ c, B.subbox c.box ∧ δ ≤ B.side) ∧
            collectDFSSteps δ c ≤ 1 + 4 * (collectDFSInternal δ c).card) →
          (∀ B ∈ collectDFSInternal.go δ l, B.strictSubbox b ∧ δ ≤ B.side) ∧
          collectDFSSteps.go δ l ≤ l.length + 4 * (collectDFSInternal.go δ l).card := by
        intro l
        induction l with
        | nil => intro _ _ _; simp [collectDFSInternal.go, collectDFSSteps.go]
        | cons c rest ih =>
          intro hcv hpw hih
          have ⟨hc_strict, hc_val⟩ := hcv c List.mem_cons_self
          have ⟨hc_ne_rest, hrest_pw⟩ := List.pairwise_cons.mp hpw
          have hrest_cv : ∀ x ∈ rest, x.box.strictSubbox b ∧ x.IsValid := fun x hx ↦
            hcv x (List.mem_cons_of_mem _ hx)
          have ⟨hc_sub, hc_st⟩ := hih c List.mem_cons_self
          have ⟨hrest_sub, hrest_st⟩ :=
            ih hrest_cv hrest_pw fun x hx ↦ hih x (List.mem_cons_of_mem _ hx)
          have hdisj : Disjoint (collectDFSInternal δ c) (collectDFSInternal.go δ rest) := by
            refine Finset.disjoint_left.mpr fun B hBc hBr ↦ ?_
            have hBc_sub := (hc_sub B hBc).1
            obtain ⟨x, hx, hBx⟩ := collectDFSInternal_go_mem δ rest hBr
            have hBx_sub := (hih x (List.mem_cons_of_mem _ hx)).1 B hBx
            have h1 := DyadicBox.mem_of_subbox hBc_sub B.center_mem
            have h2 := DyadicBox.mem_of_subbox hBx_sub.1 B.center_mem
            exact DyadicBox.subOrthant_ne_disjoint hc_strict (hrest_cv x hx).1
              (hc_ne_rest x hx) B.center ⟨h1, h2⟩
          refine ⟨?_, ?_⟩
          · intro B hB
            simp only [collectDFSInternal.go, Finset.mem_union] at hB
            rcases hB with hBc | hBr
            · have ⟨hBs, hBd⟩ := hc_sub B hBc
              have hBstrict : B.strictSubbox b := by
                have hlt : B.scale < b.scale :=
                  lt_of_le_of_lt (DyadicBox.subbox_scale_le hBs)
                    (DyadicBox.strictSubbox_scale_lt hc_strict)
                have hsub := DyadicBox.subbox_trans hBs (DyadicBox.subbox_of_strictSubbox hc_strict)
                exact DyadicBox.strictSubbox_of_subbox_of_ne hsub fun heq ↦ by
                  rw [heq] at hlt; omega
              exact ⟨hBstrict, hBd⟩
            · exact hrest_sub B hBr
          · simp only [collectDFSSteps.go, collectDFSInternal.go, List.length_cons,
              Finset.card_union_of_disjoint hdisj]
            omega
      have ⟨hgo_sub, hgo_st⟩ := hgo cs hch_val hch_pw fun c hc ↦
        collectDFSInternal_spec (hch_val c hc).2 δ
      have hb_not_in : b ∉ collectDFSInternal.go δ cs := fun hmem ↦ by
        have hlt := DyadicBox.strictSubbox_scale_lt (hgo_sub b hmem).1
        omega
      unfold collectDFSInternal collectDFSSteps
      simp only [hstop, ↓reduceIte, Finset.card_insert_of_notMem hb_not_in]
      refine ⟨fun B hB ↦ ?_, by omega⟩
      rcases Finset.mem_insert.mp hB with rfl | hBgo
      · exact ⟨DyadicBox.subbox_refl B, hb_ge⟩
      · exact ⟨DyadicBox.subbox_of_strictSubbox (hgo_sub B hBgo).1, (hgo_sub B hBgo).2⟩
termination_by U.size
decreasing_by exact DyadicTree.size_child_lt hc

private theorem collectDFS_sound_and_complete
    (P : GeometricGraph V) (minVert : DyadicBox 2 → Option V) (kMin : ℤ) (i : ℕ) (δ : ℝ)
    (U : DyadicTree 2) (hval : U.IsValid)
    (hscale_ge : ∀ B ∈ treeNodeBoxes U, kMin ≤ B.scale)
    (hmin_spec : ∀ B ∈ treeNodeBoxes U,
      match minVert B with
      | none => ∀ v : V, ¬ B.mem (P.pos v)
      | some v => B.mem (P.pos v) ∧
          ∀ w : V, B.mem (P.pos w) → gonzalezRank P v ≤ gonzalezRank P w)
    (hcell_disj : ∀ v w : V, (DyadicBox.cellAt kMin (P.pos v)).mem (P.pos w) → v = w)
    (hsep : ∀ v w : V, gonzalezRank P v ≤ i → gonzalezRank P w ≤ i → v ≠ w →
      Real.sqrt 2 * δ ≤ dist (P.pos v) (P.pos w)) :
    (∀ v ∈ collectDFS minVert (gonzalezRank P) i δ U, gonzalezRank P v ≤ i) ∧
    (∀ v : V, gonzalezRank P v ≤ i → DyadicBox.cellAt kMin (P.pos v) ∈ U.famBoxes →
      v ∈ collectDFS minVert (gonzalezRank P) i δ U) := by
  match U with
  | .node b f cs =>
    by_cases hstop : b.side < δ ∨ cs = []
    · unfold collectDFS
      simp only [hstop, ↓reduceIte]
      have hmb := hmin_spec b (by rw [mem_treeNodeBoxes_iff]; exact Or.inl rfl)
      cases hm : minVert b with
      | none =>
        rw [hm] at hmb
        refine ⟨fun _ h ↦ absurd h (Finset.notMem_empty _), fun v _ hvF ↦ ?_⟩
        have hsub := DyadicTree.mem_of_mem_famBoxes hval hvF
        exact absurd (DyadicBox.mem_of_subbox hsub (DyadicBox.mem_cellAt kMin (P.pos v))) (hmb v)
      | some u =>
        rw [hm] at hmb
        dsimp only at hmb ⊢
        constructor
        · intro v hv
          split_ifs at hv with hu
          · rw [Finset.mem_singleton.mp hv]; exact hu
          · exact absurd hv (Finset.notMem_empty _)
        · intro v hvi hvF
          have hsub := DyadicTree.mem_of_mem_famBoxes hval hvF
          have hvb : b.mem (P.pos v) :=
            DyadicBox.mem_of_subbox hsub (DyadicBox.mem_cellAt kMin (P.pos v))
          have hu_le : gonzalezRank P u ≤ i := le_trans (hmb.2 v hvb) hvi
          simp only [hu_le, ↓reduceIte, Finset.mem_singleton]
          rcases hstop with hlt | hnil
          · by_contra hne
            have h1 := hsep v u hvi hu_le hne
            have h2 := dist_le_of_mem_dyadicBox2 hvb hmb.1
            have hsq : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
            nlinarith
          · rcases DyadicTree.mem_famBoxes_iff.mp hvF with ⟨_, heq⟩ | ⟨_, h, _⟩
            · rw [DyadicTree.box_node] at heq
              rw [← heq] at hmb
              exact hcell_disj v u hmb.1
            · rw [DyadicTree.children_node, hnil] at h
              exact absurd h List.not_mem_nil
    · unfold collectDFS
      simp only [hstop, ↓reduceIte]
      have hch_val := hval.children_valid
      have hgo : ∀ l : List (DyadicTree 2),
          (∀ c ∈ l, c ∈ cs) →
          (∀ v ∈ collectDFS.go minVert (gonzalezRank P) i δ l, gonzalezRank P v ≤ i) ∧
          (∀ c ∈ l, ∀ v : V, gonzalezRank P v ≤ i →
            DyadicBox.cellAt kMin (P.pos v) ∈ c.famBoxes →
            v ∈ collectDFS.go minVert (gonzalezRank P) i δ l) := by
        intro l hl
        induction l with
        | nil => simp [collectDFS.go]
        | cons c rest ih =>
          have hc : c ∈ cs := hl c List.mem_cons_self
          have ⟨hc_snd, hc_cmp⟩ :=
            collectDFS_sound_and_complete P minVert kMin i δ c (hch_val c hc).2
              (fun B hB ↦ hscale_ge B (by rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c, hc, hB⟩))
              (fun B hB ↦ hmin_spec B (by rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c, hc, hB⟩))
              hcell_disj hsep
          have ⟨hr_snd, hr_cmp⟩ := ih fun x hx ↦ hl x (List.mem_cons_of_mem _ hx)
          simp only [collectDFS.go, Finset.mem_union]
          refine ⟨fun v hv ↦ ?_, fun x hx v hvi hvF ↦ ?_⟩
          · rcases hv with hvc | hvr
            · exact hc_snd v hvc
            · exact hr_snd v hvr
          · rcases List.mem_cons.mp hx with rfl | hx'
            · exact Or.inl (hc_cmp v hvi hvF)
            · exact Or.inr (hr_cmp x hx' v hvi hvF)
      have ⟨hgo_snd, hgo_cmp⟩ := hgo cs fun _ h ↦ h
      refine ⟨hgo_snd, fun v hvi hvF ↦ ?_⟩
      rcases DyadicTree.mem_famBoxes_iff.mp hvF with ⟨_, heq⟩ | ⟨c, hc, hvc⟩
      · exfalso
        have hcs_ne : cs ≠ [] := by push Not at hstop; exact hstop.2
        obtain ⟨c₀, rest, rfl⟩ := List.exists_cons_of_ne_nil hcs_ne
        have hc₀_lt := DyadicBox.strictSubbox_scale_lt (hch_val c₀ List.mem_cons_self).1
        rw [DyadicTree.box_node] at hc₀_lt
        have hc₀_ge : kMin ≤ c₀.box.scale := hscale_ge c₀.box
          (by rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c₀, List.mem_cons_self,
                by rw [mem_treeNodeBoxes_iff]; exact Or.inl rfl⟩)
        have hbeq : b.scale = kMin := by
          have := congrArg DyadicBox.scale heq
          simpa [DyadicTree.box_node, DyadicBox.cellAt_scale] using this.symm
        omega
      · exact hgo_cmp c hc v hvi hvc
termination_by U.size
decreasing_by exact DyadicTree.size_child_lt hc

end ClusterDSSection

/-- Concrete data structure for **Lemma 14 (`lem:cluster_ds`, `main.tex:820-826`)**:
stores the Gonzalez ordering and radii, four orthant compressed 2D dyadic trees over pairwise
disjoint fine-scale leaf cells, a `DyadicPointLoc 2` centroid lookup structure over all tree nodes,
and per-node minimum-rank vertex pointers. -/
structure ClusterDS {V : Type*} [Fintype V] [DecidableEq V]
    (P : GeometricGraph V) (t eps : ℝ) where
  /-- Full Gonzalez ordering of `V`. -/
  vertsOrder : List V
  /-- Gonzalez clustering radii `r_1, ..., r_n`. -/
  radii : ℕ → WithTop ℝ
  /-- Fine leaf dyadic scale `k_min` separating all vertex positions. -/
  leafScale : ℤ
  /-- Compressed 2D dyadic tree per orthant over `{ cellAt leafScale (P.pos v) }`. -/
  orthantTree : (Fin 2 → Bool) → DyadicTree 2
  /-- Centroid box-location structure over all node boxes across the four orthant trees. -/
  boxLoc : DyadicPointLoc 2
  /-- Per-node lookup from box to subtree. -/
  nodeSubtree : DyadicBox 2 → Option (DyadicTree 2)
  /-- Per-node minimum-Gonzalez-rank vertex pointer. -/
  minRankVert : DyadicBox 2 → Option V
  /-- 1-based Gonzalez rank of each vertex. -/
  rank : V → ℕ

namespace ClusterDS

section

variable {V : Type*} [Fintype V] [DecidableEq V] {P : GeometricGraph V} {t eps : ℝ}

/-- Total space of `ClusterDS`: Gonzalez arrays + centroid point-location structure + compressed
dyadic trees and per-node tables (`O(n) ≤ O(n log n)`). -/
def space (ds : ClusterDS P t eps) : ℕ :=
  2 * Fintype.card V + ds.boxLoc.space +
    2 * ∑ o : Fin 2 → Bool, (ds.orthantTree o).size

/-- Query `ClusterDS` for a single canonical dyadic box `Q` at Gonzalez rank threshold `i` and
stopping scale `δ`. -/
noncomputable def queryBox (ds : ClusterDS P t eps) (i : ℕ) (δ : ℝ) (Q : DyadicBox 2) :
    Finset V := by
  classical
  let o := DyadicBox.orthantOfBox Q
  exact match ds.boxLoc.locateBox Q with
  | none =>
    if (ds.orthantTree o).box.subbox Q then
      collectDFS ds.minRankVert ds.rank i δ (ds.orthantTree o)
    else ∅
  | some W =>
    match ds.nodeSubtree W with
    | none => ∅
    | some Tw =>
      if W = Q ∨ Tw.children = [] then
        collectDFS ds.minRankVert ds.rank i δ Tw
      else
        match Tw.children.find? (fun c ↦ decide (c.box.subbox Q)) with
        | none => ∅
        | some c => collectDFS ds.minRankVert ds.rank i δ c

/-- Exact step count for `queryBox` (`locateBoxSteps + O(1) + collectDFSSteps`). -/
noncomputable def queryBoxSteps (ds : ClusterDS P t eps) (δ : ℝ) (Q : DyadicBox 2) : ℕ :=
  let o := DyadicBox.orthantOfBox Q
  ds.boxLoc.locateBoxSteps Q + 1 +
    match ds.boxLoc.locateBox Q with
    | none =>
      if (ds.orthantTree o).box.subbox Q then collectDFSSteps δ (ds.orthantTree o) else 0
    | some W =>
      match ds.nodeSubtree W with
      | none => 0
      | some Tw =>
        if W = Q ∨ Tw.children = [] then collectDFSSteps δ Tw
        else
          Tw.children.length +
            match Tw.children.find? (fun c ↦ decide (c.box.subbox Q)) with
            | none => 0
            | some c => collectDFSSteps δ c

/-- Full query algorithm of `ClusterDS`: binary searches `radii` via `Cslib.Query.lowerBoundQ`,
covers `S.scale 2` by `≤ 4` canonical dyadic boxes, runs bounded-scale DFS, adds `c_{i+1}`, and
filters to `S.scale 2`. -/
noncomputable def query (ds : ClusterDS P t eps) (S : Square2D) : Finset V := by
  classical
  let n := Fintype.card V
  let k := (Cslib.Query.lowerBoundQ 1 (n + 1)).eval
    (Cslib.Query.ProbeQuery.oracleOf fun m ↦
      decide (((eps * S.halfSide : ℝ) : WithTop ℝ) ≤ ds.radii m))
  exact if k ≤ 1 then
    match ds.vertsOrder.head? with
    | some v => {v}
    | none => ∅
  else
    let i := k - 1
    let δ := (eps * S.halfSide) / (2 * t)
    let cover := DyadicBox.canonicalCover S.center (2 * S.halfSide)
    let fromBoxes := cover.biUnion fun Q ↦ ds.queryBox i δ Q
    let extra : Finset V := match ds.vertsOrder[i]? with | some v => {v} | none => ∅
    (fromBoxes ∪ extra).filter fun v ↦ P.pos v ∈ (S.scale 2).toSet

/-- Exact query step count of `ClusterDS.query`: binary search probes (`Cslib.Query.lowerBoundQ`)
plus the `≤ 4` canonical box lookups and bounded-scale DFS traversals. -/
noncomputable def querySteps (ds : ClusterDS P t eps) (S : Square2D) : ℕ := by
  classical
  let n := Fintype.card V
  let bsSteps := (Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
    (Cslib.Query.ProbeQuery.oracleOf fun m ↦
      decide (((eps * S.halfSide : ℝ) : WithTop ℝ) ≤ ds.radii m))
  let k := (Cslib.Query.lowerBoundQ 1 (n + 1)).eval
    (Cslib.Query.ProbeQuery.oracleOf fun m ↦
      decide (((eps * S.halfSide : ℝ) : WithTop ℝ) ≤ ds.radii m))
  exact if k ≤ 1 then bsSteps + 1
  else
    let δ := (eps * S.halfSide) / (2 * t)
    let cover := DyadicBox.canonicalCover S.center (2 * S.halfSide)
    bsSteps + 1 + ∑ Q ∈ cover, ds.queryBoxSteps δ Q

end

end ClusterDS

section ClusterDSProofs

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
private theorem exists_separating_leafScale [Finite V] (P : GeometricGraph V) :
    ∃ kMin : ℤ, ∀ v w : V, (DyadicBox.cellAt kMin (P.pos v)).mem (P.pos w) → v = w := by
  classical
  let _ := Fintype.ofFinite V
  by_cases hsub : Subsingleton V
  · exact ⟨0, fun v w _ ↦ Subsingleton.elim v w⟩
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    let pairs := (Finset.univ : Finset (V × V)).filter fun p ↦ p.1 ≠ p.2
    have hne : pairs.Nonempty := by
      obtain ⟨a, b, hab⟩ := exists_pair_ne V
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩⟩
    obtain ⟨p₀, hp₀, hp₀_min⟩ :=
      Finset.exists_min_image pairs (fun p ↦ dist (P.pos p.1) (P.pos p.2)) hne
    set dMin := dist (P.pos p₀.1) (P.pos p₀.2)
    have hdMin_pos : 0 < dMin :=
      dist_pos.mpr fun heq ↦ (Finset.mem_filter.mp hp₀).2 (P.pos_injective heq)
    set kMin : ℤ := Int.floor (Real.log (dMin / 2) / Real.log 2) - 1
    refine ⟨kMin, fun v w hmem ↦ ?_⟩
    by_contra hvw
    have hd_ge : dMin ≤ dist (P.pos v) (P.pos w) :=
      hp₀_min (v, w) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩)
    have hside_lt : (DyadicBox.cellAt kMin (P.pos v)).side < dMin / 2 := by
      rw [DyadicBox.side_eq, DyadicBox.cellAt_scale]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hpow_eq : (2 : ℝ) ^ kMin = Real.exp ((kMin : ℝ) * Real.log 2) := by
        rw [← Real.rpow_intCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hk_lt : (kMin : ℝ) < Real.log (dMin / 2) / Real.log 2 := by
        have hfl := Int.floor_le (Real.log (dMin / 2) / Real.log 2)
        simp only [kMin, Int.cast_sub, Int.cast_one]
        linarith
      have hmul : (kMin : ℝ) * Real.log 2 < Real.log (dMin / 2) := (lt_div_iff₀ hlog2).mp hk_lt
      rw [hpow_eq, ← Real.exp_log (show 0 < dMin / 2 by positivity)]
      exact Real.exp_lt_exp.mpr hmul
    have hdist_le := dist_le_of_mem_dyadicBox2 (DyadicBox.mem_cellAt kMin (P.pos v)) hmem
    have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
    have hs_pos := (DyadicBox.cellAt kMin (P.pos v)).side_pos
    nlinarith

/-- Helper: bound on `collectDFSSteps` inside a canonical box `Q` of side `≤ 8r` with stopping
threshold `δ = (ε r) / (2 t)`. -/
private theorem collectDFSSteps_bound_in_canonical
    {t eps r : ℝ} (ht : 1 ≤ t) (h0 : 0 < eps) (h1 : eps ≤ 1) (hr : 0 < r)
    {Q : DyadicBox 2} (hQ_side : Q.side ≤ 8 * r)
    {U : DyadicTree 2} (hUval : U.IsValid) (hUQ : U.box.subbox Q) :
    (collectDFSSteps ((eps * r) / (2 * t)) U : ℝ) ≤ 1 + 10000 * (t / eps) ^ 2 := by
  set δ := (eps * r) / (2 * t)
  have ht_pos : 0 < t := by linarith
  have hδ_pos : 0 < δ := by positivity
  have ⟨hint_sub, hsteps_le⟩ := collectDFSInternal_spec hUval δ
  set m := Nat.log 2 (Nat.ceil (16 * t / eps)) + 1
  have hscale_bound : ∀ B ∈ collectDFSInternal δ U, B.subbox Q ∧ Q.scale - (m : ℤ) ≤ B.scale := by
    intro B hB
    have ⟨hBU, hBδ⟩ := hint_sub B hB
    refine ⟨DyadicBox.subbox_trans hBU hUQ, ?_⟩
    by_contra hlt
    push Not at hlt
    have hdiff_gt : m < (Q.scale - B.scale).toNat := by omega
    have hpow_ge : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (Q.scale - B.scale).toNat :=
      pow_le_pow_right₀ (by norm_num) hdiff_gt.le
    have hratio : Q.side / B.side = (2 : ℝ) ^ (Q.scale - B.scale).toNat := by
      rw [DyadicBox.side_eq, DyadicBox.side_eq, ← zpow_sub₀ (by norm_num : (2 : ℝ) ≠ 0)]
      have heq : Q.scale - B.scale = ((Q.scale - B.scale).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      conv_lhs => rw [heq]
      exact zpow_natCast (2 : ℝ) _
    have hratio_le : Q.side / B.side ≤ 16 * t / eps := by
      have h1' : Q.side / B.side ≤ (8 * r) / δ := by
        calc Q.side / B.side ≤ (8 * r) / B.side := div_le_div_of_nonneg_right hQ_side B.side_pos.le
          _ ≤ (8 * r) / δ := div_le_div_of_nonneg_left (by positivity) hδ_pos hBδ
      have h2' : (8 * r) / δ = 16 * t / eps := by
        simp only [δ]; field_simp [hr.ne', h0.ne', ht_pos.ne']; ring
      linarith
    have hlt_pow : 16 * t / eps < (2 : ℝ) ^ m := by
      have hnat : Nat.ceil (16 * t / eps) < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) _
      exact lt_of_le_of_lt (Nat.le_ceil _) (by exact_mod_cast hnat)
    linarith
  have hcard_le : (collectDFSInternal δ U).card ≤ 2 * 4 ^ m :=
    card_subboxes_scale_ge_le Q m (collectDFSInternal δ U) hscale_bound
  have h2m_le : (2 : ℝ) ^ m ≤ 34 * (t / eps) := by
    have hpow_log : (2 : ℝ) ^ Nat.log 2 (Nat.ceil (16 * t / eps)) ≤
        (Nat.ceil (16 * t / eps) : ℝ) := by
      have hne : Nat.ceil (16 * t / eps) ≠ 0 := by
        have hpos : (0 : ℝ) < 16 * t / eps := by positivity
        exact (Nat.ceil_pos.mpr hpos).ne'
      exact_mod_cast Nat.pow_log_le_self 2 hne
    have hceil_lt : (Nat.ceil (16 * t / eps) : ℝ) < 16 * t / eps + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    have h1le : (1 : ℝ) ≤ t / eps := by rw [le_div_iff₀ h0]; linarith
    have heq : 16 * t / eps = 16 * (t / eps) := by ring
    simp only [m, pow_succ']
    linarith
  have h4m_le : (4 : ℝ) ^ m ≤ 1156 * (t / eps) ^ 2 := by
    have h4eq : (4 : ℝ) ^ m = ((2 : ℝ) ^ m) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4eq]
    have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ (34 * (t / eps)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h2m_le 2
    linarith [show (34 * (t / eps)) ^ 2 = 1156 * (t / eps) ^ 2 by ring]
  have hsteps_R : (collectDFSSteps δ U : ℝ) ≤ 1 + 4 * (collectDFSInternal δ U).card := by
    exact_mod_cast hsteps_le
  have hcard_R : ((collectDFSInternal δ U).card : ℝ) ≤ 2 * (4 : ℝ) ^ m := by
    exact_mod_cast hcard_le
  linarith

/-- **Lemma 14 (`lem:cluster_ds`, `main.tex:820-826`)**:
For any `t`-spanner `P` (`1 ≤ t`, `Nonempty V`) and `0 < ε ≤ 1`, constructs `ClusterDS P t eps`
using `O(n) ≤ O(n log n)` space, returning `gonzalezCandidateSet P eps S` (satisfying
`lem:clustered`) in `O(log n + (t / ε)²)` steps, together with exact vertex lookup at `O(log n)`.
-/
theorem lemma_cluster_ds (P : GeometricGraph V) [Nonempty V]
    {t : ℝ} (hspan : P.IsSpanner t) (ht : 1 ≤ t)
    {eps : ℝ} (h0 : 0 < eps) (h1 : eps ≤ 1) :
    ∃ ds : ClusterDS P t eps,
      (∀ S : Square2D, 0 < S.halfSide →
        ds.query S = gonzalezCandidateSet P eps S ∧
        ((ds.query S).card : ℝ) ≤ 82 * (t / eps) ^ 2 ∧
        (∀ v : V, P.pos v ∈ S.toSet → ∃ z ∈ ds.query S, P.vertexDist v z ≤ eps * S.halfSide) ∧
        (ds.querySteps S : ℝ) ≤
          25 * ((Nat.log 2 (4 * Fintype.card V + 9) + 1 : ℕ) : ℝ) + 40050 * (t / eps) ^ 2) ∧
      ds.space ≤ 10 * Fintype.card V + 20 ∧
      (∀ v : V, ds.boxLoc.locate (P.pos v) = some (DyadicBox.cellAt ds.leafScale (P.pos v)) ∧
        ds.minRankVert (DyadicBox.cellAt ds.leafScale (P.pos v)) = some v) ∧
      (∀ x : Point2, ds.boxLoc.locateSteps x ≤ 5 * (Nat.log 2 (4 * Fintype.card V + 9) + 1)) ∧
      (∀ B : DyadicBox 2, ∀ v : V, ds.minRankVert B = some v → B.mem (P.pos v)) ∧
      ds.radii = gonzalezRadius P := by
  classical
  have hconn : P.graph.Connected := hspan.connected
  set n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos
  obtain ⟨kMin, hcell_disj⟩ := exists_separating_leafScale P
  let leafBox : V → DyadicBox 2 := fun v ↦ DyadicBox.cellAt kMin (P.pos v)
  let F : Finset (DyadicBox 2) := (Finset.univ : Finset V).image leafBox
  obtain ⟨K0, hK0⟩ := DyadicBox.exists_orthantRoot_scale F
  set K : ℤ := max K0 kMin
  have hK : ∀ B ∈ F, B.subbox (DyadicBox.orthantRoot (DyadicBox.orthantOfBox B) K) := fun B hB ↦
    DyadicBox.subbox_trans (hK0 B hB)
      (DyadicBox.orthantRoot_subbox_of_le (DyadicBox.orthantOfBox B) (le_max_left _ _))
  let Fo : (Fin 2 → Bool) → Finset (DyadicBox 2) := fun o ↦
    F.filter fun B ↦ DyadicBox.orthantOfBox B = o
  let ToRaw : (Fin 2 → Bool) → DyadicTree 2 := fun o ↦
    DyadicTree.buildFromFinset (DyadicBox.orthantRoot o K) (Fo o)
  let To : (Fin 2 → Bool) → DyadicTree 2 := fun o ↦ pruneScale kMin (ToRaw o)
  have hTo_all : ∀ o, (To o).IsValid ∧ (To o).box = DyadicBox.orthantRoot o K ∧
      (To o).famBoxes = (Fo o : Set (DyadicBox 2)) ∧ (To o).size ≤ 2 * (Fo o).card + 1 ∧
      ∀ B ∈ treeNodeBoxes (To o), kMin ≤ B.scale := by
    intro o
    have hraw := DyadicTree.buildFromFinset_spec (DyadicBox.orthantRoot o K) (Fo o) fun B hB ↦ by
      rcases Finset.mem_filter.mp hB with ⟨hBF, ho⟩
      rw [← ho]; exact hK B hBF
    have hroot_sc : kMin ≤ (ToRaw o).box.scale := by
      rw [hraw.2.1, DyadicBox.orthantRoot_scale]; exact le_max_right _ _
    have hfam_sc : ∀ B ∈ (ToRaw o).famBoxes, kMin ≤ B.scale := by
      intro B hB
      rw [hraw.2.2.1] at hB
      obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hB).1
      simp [leafBox, DyadicBox.cellAt_scale]
    have hpr := pruneScale_spec kMin (ToRaw o) hraw.1 hroot_sc hfam_sc
    refine ⟨hpr.1, (pruneScale_box kMin (ToRaw o)).trans hraw.2.1, hpr.2.1.trans hraw.2.2.1,
      le_trans hpr.2.2.1 hraw.2.2.2, hpr.2.2.2⟩
  have hTo_spec : ∀ o, (To o).IsValid ∧ (To o).box = DyadicBox.orthantRoot o K ∧
      (To o).famBoxes = (Fo o : Set (DyadicBox 2)) ∧ (To o).size ≤ 2 * (Fo o).card + 1 :=
    fun o ↦ ⟨(hTo_all o).1, (hTo_all o).2.1, (hTo_all o).2.2.1, (hTo_all o).2.2.2.1⟩
  have hTo_scale : ∀ o, ∀ B ∈ treeNodeBoxes (To o), kMin ≤ B.scale :=
    fun o ↦ (hTo_all o).2.2.2.2
  let allNodes : Finset (DyadicBox 2) :=
    (Finset.univ : Finset (Fin 2 → Bool)).biUnion fun o ↦ treeNodeBoxes (To o)
  have hsum_To_sz : ∑ o : Fin 2 → Bool, (To o).size ≤ 2 * n + 4 := by
    have hF_card : F.card ≤ n := Finset.card_image_le
    have hpart : ∑ o : Fin 2 → Bool, (Fo o).card = F.card :=
      (Finset.card_eq_sum_card_fiberwise (f := DyadicBox.orthantOfBox)
        (s := F) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)).symm
    calc ∑ o : Fin 2 → Bool, (To o).size
        ≤ ∑ o : Fin 2 → Bool, (2 * (Fo o).card + 1) :=
          Finset.sum_le_sum fun o _ ↦ (hTo_spec o).2.2.2
      _ = 2 * F.card + 4 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hpart]; simp [Fintype.card_pi]
      _ ≤ 2 * n + 4 := by omega
  have hallNodes_card : allNodes.card ≤ 2 * n + 4 :=
    calc allNodes.card
        ≤ ∑ o : Fin 2 → Bool, (treeNodeBoxes (To o)).card := Finset.card_biUnion_le
      _ ≤ ∑ o : Fin 2 → Bool, (To o).size :=
          Finset.sum_le_sum fun o _ ↦ card_treeNodeBoxes_le_size (To o)
      _ ≤ 2 * n + 4 := hsum_To_sz
  let pl : DyadicPointLoc 2 := DyadicPointLoc.build allNodes
  have ⟨hpl_space, hpl_locSteps, hpl_loc, hpl_boxSteps, hpl_boxLoc⟩ :=
    DyadicPointLoc.build_spec allNodes
  let minVert : DyadicBox 2 → Option V := fun B ↦
    let vertsIn : Finset V := (Finset.univ : Finset V).filter fun v ↦ B.mem (P.pos v)
    if hne : vertsIn.Nonempty then
      some (Classical.choose (Finset.exists_min_image vertsIn (gonzalezRank P) hne))
    else none
  have hminVert_spec : ∀ B : DyadicBox 2,
      match minVert B with
      | none => ∀ v : V, ¬ B.mem (P.pos v)
      | some v => B.mem (P.pos v) ∧
          ∀ w : V, B.mem (P.pos w) → gonzalezRank P v ≤ gonzalezRank P w := by
    intro B
    simp only [minVert]
    split_ifs with hne
    · have hs := Classical.choose_spec (Finset.exists_min_image _ (gonzalezRank P) hne)
      exact ⟨(Finset.mem_filter.mp hs.1).2,
        fun w hw ↦ hs.2 w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)⟩
    · intro v hv
      exact hne ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩⟩
  let ds : ClusterDS P t eps :=
    { vertsOrder := gonzalezList P n
      radii := gonzalezRadius P
      leafScale := kMin
      orthantTree := To
      boxLoc := pl
      nodeSubtree := fun B ↦ lookupSubtree B (To (DyadicBox.orthantOfBox B))
      minRankVert := minVert
      rank := gonzalezRank P }
  have horth_node : ∀ o, ∀ B ∈ treeNodeBoxes (To o), DyadicBox.orthantOfBox B = o := by
    intro o B hB
    have hsub := subbox_root_of_mem_treeNodeBoxes (hTo_spec o).1 hB
    rw [(hTo_spec o).2.1] at hsub
    have h1 := DyadicBox.orthantOfBox_eq_of_mem B.center_mem
    have h2 := DyadicBox.orthantOfBox_eq_of_mem (DyadicBox.mem_of_subbox hsub B.center_mem)
    have ho_root : DyadicBox.orthantOfBox (DyadicBox.orthantRoot o K) = o :=
      DyadicBox.orthantOfBox_orthantRoot o K
    rw [← ho_root, h2, ← h1]
  have hspace_le : ds.space ≤ 10 * n + 20 := by
    unfold ClusterDS.space
    dsimp only [ds]
    have hpl_le : pl.space ≤ 2 * (2 * n + 4) + 4 := by
      have h4 : 2 ^ 2 = 4 := by norm_num
      have h1' : pl.space ≤ 2 * allNodes.card + 4 := h4 ▸ hpl_space
      omega
    omega
  have hloc_vert : ∀ v : V, ds.boxLoc.locate (P.pos v) = some (leafBox v) ∧
      ds.minRankVert (leafBox v) = some v := by
    intro v
    have hlv_mem : leafBox v ∈ allNodes := by
      refine Finset.mem_biUnion.mpr ⟨DyadicBox.orthantOfBox (leafBox v), Finset.mem_univ _, ?_⟩
      refine famBoxes_subset_treeNodeBoxes ?_
      rw [(hTo_spec _).2.2.1]
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, rfl⟩
    have hlv_pt : (leafBox v).mem (P.pos v) := DyadicBox.mem_cellAt kMin (P.pos v)
    constructor
    · have hd := hpl_loc (P.pos v)
      cases hl : pl.locate (P.pos v) with
      | none =>
        rw [hl, DyadicTree.isDeepestIn_none_iff] at hd
        exact absurd hlv_pt (hd (leafBox v) hlv_mem)
      | some B₀ =>
        rw [hl, DyadicTree.isDeepestIn_some_iff] at hd
        rcases hd with ⟨hB₀_in, hB₀_v, hB₀_min⟩
        have hle1 : B₀.scale ≤ kMin := by
          have := hB₀_min (leafBox v) hlv_mem hlv_pt
          simpa [leafBox, DyadicBox.cellAt_scale] using this
        have hle2 : kMin ≤ B₀.scale := by
          obtain ⟨o, -, hB₀_o⟩ := Finset.mem_biUnion.mp hB₀_in
          exact hTo_scale o B₀ hB₀_o
        have hsc : B₀.scale = kMin := le_antisymm hle1 hle2
        have heq := DyadicBox.eq_cellAt_of_mem hB₀_v
        rw [hsc] at heq
        exact congrArg some heq
    · have hm := hminVert_spec (leafBox v)
      cases hmv : minVert (leafBox v) with
      | none => rw [hmv] at hm; exact absurd hlv_pt (hm v)
      | some u =>
        rw [hmv] at hm
        dsimp only [ds]
        rw [hmv]
        exact congrArg some (hcell_disj v u hm.1).symm
  have hloc_steps : ∀ x : Point2,
      ds.boxLoc.locateSteps x ≤ 5 * (Nat.log 2 (4 * n + 9) + 1) := by
    intro x
    have h1' := hpl_locSteps x
    have hlog : Nat.log 2 (2 * allNodes.card + 1) ≤ Nat.log 2 (4 * n + 9) :=
      Nat.log_mono_right (by omega)
    have h2' : 2 ^ 2 + 1 = 5 := by norm_num
    change pl.locateSteps x ≤ _
    rw [h2'] at h1'
    exact le_trans h1' (Nat.mul_le_mul_left 5 (by omega))
  refine ⟨ds, ?_, hspace_le, hloc_vert, hloc_steps, fun B v hmv ↦ by
    have hm := hminVert_spec B; dsimp only [ds] at hmv; rw [hmv] at hm; exact hm.1, rfl⟩
  -- Query exactness and step count
  intro S hr
  set ρ := eps * S.halfSide
  have hρ : 0 < ρ := by positivity
  have hk_eq : (Cslib.Query.lowerBoundQ 1 (n + 1)).eval
        (Cslib.Query.ProbeQuery.oracleOf fun m ↦
          decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) = gonzalezIndex P ρ := by
    rw [Cslib.Query.eval_lowerBoundQ]
    exact (gonzalezIndex_eq_lowerBound P ρ _ fun m _ _ ↦ by
      simp [Cslib.Query.ProbeQuery.oracleOf]).symm
  have hbs_le : (Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
        (Cslib.Query.ProbeQuery.oracleOf fun m ↦
          decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) ≤ Nat.log 2 n + 1 := by
    have h := Cslib.Query.countQueries_lowerBoundQ_le
      (Cslib.Query.ProbeQuery.oracleOf fun m ↦
        decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) 1 (n + 1)
    simpa [Nat.add_sub_cancel_right] using h
  have ⟨hk1, hkn, hkrad, hkprev⟩ := gonzalezIndex_spec P hconn hρ
  set k := gonzalezIndex P ρ
  have hquery_eq : ds.query S = gonzalezCandidateSet P eps S := by
    unfold ClusterDS.query
    change (if (Cslib.Query.lowerBoundQ 1 (n + 1)).eval
        (Cslib.Query.ProbeQuery.oracleOf fun m ↦
          decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) ≤ 1 then _ else _) = _
    rw [hk_eq]
    by_cases hle1 : k ≤ 1
    · rw [gonzalezCandidateSet_of_le_one P eps S hle1]
      simp only [hle1, ↓reduceIte, ds]
      have hlen1 : (gonzalezList P 1).length = 1 := gonzalezList_length P 1
      have hpref1 : gonzalezList P 1 <+: gonzalezList P n := gonzalezList_prefix_of_le P hn_pos
      cases hgl1 : gonzalezList P 1 with
      | nil => rw [hgl1] at hlen1; simp at hlen1
      | cons v₀ tail =>
        rw [hgl1] at hlen1 hpref1
        have htail : tail = [] := List.eq_nil_of_length_eq_zero (by
          rw [List.length_cons] at hlen1; omega)
        subst htail
        obtain ⟨rest, hrest⟩ := hpref1
        rw [← hrest, gonzalezCenters_eq_toFinset, hgl1]
        simp
    · simp only [hle1, ↓reduceIte]
      set i := k - 1
      have hki : k = i + 1 := by omega
      have hi_lt_n : i < n := by omega
      set δ := (eps * S.halfSide) / (2 * t)
      have ht_pos : 0 < t := by linarith
      have hsep_i : ∀ v w : V, gonzalezRank P v ≤ i → gonzalezRank P w ≤ i → v ≠ w →
          Real.sqrt 2 * δ ≤ dist (P.pos v) (P.pos w) := by
        intro v w hvi hwi hne
        have hvC : v ∈ gonzalezCenters P i :=
          (mem_gonzalezCenters_iff_rank_le P hconn (by omega) v).mpr hvi
        have hwC : w ∈ gonzalezCenters P i :=
          (mem_gonzalezCenters_iff_rank_le P hconn (by omega) w).mpr hwi
        have hgd := gonzalezCenters_pairwise_ge P (hkprev (by omega)) hvC hwC hne
        have hsp := GeometricGraph.IsSpanner.vertexDist_le P hspan v w
        have hed : (eps / t) * S.halfSide ≤ dist (P.pos v) (P.pos w) := by
          have h1' := (div_le_iff₀ ht_pos).mpr (by linarith : eps * S.halfSide ≤
            dist (P.pos v) (P.pos w) * t)
          simpa [div_mul_eq_mul_div] using h1'
        have hsq2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_iff]; norm_num
        have h2δ : 2 * δ = (eps / t) * S.halfSide := by
          simp only [δ]; field_simp [ht_pos.ne']
        have hδ_pos : 0 < δ := by positivity
        nlinarith
      have hlen_n : (gonzalezList P n).length = n := gonzalezList_length P n
      have hnodup_n : (gonzalezList P n).Nodup := gonzalezList_nodup P hconn le_rfl
      have hextra_eq : (gonzalezList P n)[i]? = some ((gonzalezList P n)[i]' (by omega)) :=
        List.getElem?_eq_getElem (by omega)
      set cExtra : V := (gonzalezList P n)[i]'(by omega)
      have hcExtra_rank : gonzalezRank P cExtra = k := by
        rw [gonzalezRank_eq_idxOf_add_one]
        have hidx_lt : (gonzalezList P n).idxOf cExtra < (gonzalezList P n).length :=
          List.idxOf_lt_length_iff.mpr (List.getElem_mem (by omega))
        have hget_idx : (gonzalezList P n)[(gonzalezList P n).idxOf cExtra]'hidx_lt = cExtra :=
          List.getElem_idxOf hidx_lt
        have h1' : (gonzalezList P n).idxOf cExtra = i :=
          (List.Nodup.getElem_inj_iff hnodup_n).mp hget_idx
        change (gonzalezList P n).idxOf cExtra + 1 = k
        omega
      have hk_gt1 : 1 < gonzalezIndex P (eps * S.halfSide) := by change 1 < k; omega
      ext v
      rw [mem_gonzalezCandidateSet_of_one_lt P eps S hk_gt1]
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion, ds, hextra_eq,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hmem, hvS⟩
        refine ⟨(mem_gonzalezCenters_iff_rank_le P hconn hkn v).mpr ?_, hvS⟩
        rcases hmem with ⟨Q, _, hQv⟩ | rfl
        · have hrank_le : gonzalezRank P v ≤ i := by
            simp only [ClusterDS.queryBox] at hQv
            cases hlocQ : pl.locateBox Q with
            | none =>
              rw [hlocQ] at hQv; dsimp only at hQv
              split_ifs at hQv with hsub
              · exact (collectDFS_sound_and_complete P minVert kMin i δ
                  (To (DyadicBox.orthantOfBox Q)) (hTo_spec _).1 (hTo_scale _)
                  (fun B _ ↦ hminVert_spec B) hcell_disj hsep_i).1 v hQv
              · exact absurd hQv (Finset.notMem_empty _)
            | some W =>
              rw [hlocQ] at hQv; dsimp only at hQv
              have hW_in : W ∈ allNodes := by
                have hspec := hpl_boxLoc Q
                rw [hlocQ, isDeepestContaining_some_iff] at hspec
                exact hspec.1
              obtain ⟨oW, -, hW_o⟩ := Finset.mem_biUnion.mp hW_in
              have hoW_eq : DyadicBox.orthantOfBox W = oW := horth_node oW W hW_o
              obtain ⟨Tw, hTw_lu, hTw_box, hTw_val, -, -, hTw_nodes⟩ :=
                lookupSubtree_spec (hTo_spec oW).1 hW_o
              rw [hoW_eq, hTw_lu] at hQv; dsimp only at hQv
              split_ifs at hQv with hstop
              · exact (collectDFS_sound_and_complete P minVert kMin i δ Tw hTw_val
                  (fun B hB ↦ hTo_scale oW B (hTw_nodes B hB))
                  (fun B _ ↦ hminVert_spec B) hcell_disj hsep_i).1 v hQv
              · cases hfind : Tw.children.find? (fun c ↦ decide (c.box.subbox Q)) with
                | none => rw [hfind] at hQv; exact absurd hQv (Finset.notMem_empty _)
                | some c =>
                  rw [hfind] at hQv; dsimp only at hQv
                  have hc_mem : c ∈ Tw.children := List.mem_of_find?_eq_some hfind
                  exact (collectDFS_sound_and_complete P minVert kMin i δ c
                    (hTw_val.children_valid c hc_mem).2
                    (fun B hB ↦ hTo_scale oW B (hTw_nodes B (by
                      rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c, hc_mem, hB⟩)))
                    (fun B _ ↦ hminVert_spec B) hcell_disj hsep_i).1 v hQv
          omega
        · omega
      · rintro ⟨hvC, hvS⟩
        refine ⟨?_, hvS⟩
        have hv_rk : gonzalezRank P v ≤ k :=
          (mem_gonzalezCenters_iff_rank_le P hconn hkn v).mp hvC
        by_cases hvi : gonzalezRank P v ≤ i
        · left
          have hv_linf : ∀ j : Fin 2, |P.pos v j - S.center j| ≤ 2 * S.halfSide := by
            have hin := (Square2D.mem_toSet_iff (S.scale 2)).mp hvS
            simp only [Square2D.scale_center, Square2D.scale_halfSide] at hin
            intro j; fin_cases j <;> [exact hin.1; exact hin.2]
          obtain ⟨Q, hQcov, hQv⟩ :=
            DyadicBox.mem_canonicalCover_of_linf (show 0 < 2 * S.halfSide by positivity) hv_linf
          refine ⟨Q, hQcov, ?_⟩
          set o := DyadicBox.orthantOfBox Q
          have hlv_orth : DyadicBox.orthantOfBox (leafBox v) = o := by
            have h1' := DyadicBox.orthantOfBox_eq_of_mem (DyadicBox.mem_cellAt kMin (P.pos v))
            have h2' := DyadicBox.orthantOfBox_eq_of_mem hQv
            exact h1'.trans h2'.symm
          have hlv_fam : leafBox v ∈ (To o).famBoxes := by
            rw [(hTo_spec o).2.2.1]
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩, hlv_orth⟩
          have hlv_node : leafBox v ∈ allNodes :=
            Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, famBoxes_subset_treeNodeBoxes hlv_fam⟩
          have hlv_laminar : (leafBox v).subbox Q ∨ Q.subbox (leafBox v) :=
            DyadicBox.laminar (DyadicBox.mem_cellAt kMin (P.pos v)) hQv
          simp only [ClusterDS.queryBox]
          cases hlocQ : pl.locateBox Q with
          | none =>
            have hdeep := hpl_boxLoc Q
            rw [hlocQ, isDeepestContaining_none_iff] at hdeep
            have hroot_in : (To o).box ∈ allNodes := Finset.mem_biUnion.mpr
              ⟨o, Finset.mem_univ _, by rw [mem_treeNodeBoxes_iff]; exact Or.inl rfl⟩
            have hnot_Q_root : ¬ Q.subbox (To o).box := hdeep (To o).box hroot_in
            have hroot_mem : (To o).box.mem (P.pos v) :=
              DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes (hTo_spec o).1 hlv_fam)
                (DyadicBox.mem_cellAt kMin (P.pos v))
            have hroot_sub_Q : (To o).box.subbox Q := by
              rcases DyadicBox.laminar hroot_mem hQv with h | h
              · exact h
              · exact absurd h hnot_Q_root
            change v ∈ if (To o).box.subbox Q then
              collectDFS minVert (gonzalezRank P) i δ (To o) else ∅
            simp only [hroot_sub_Q, ↓reduceIte]
            exact (collectDFS_sound_and_complete P minVert kMin i δ (To o) (hTo_spec o).1
              (hTo_scale o) (fun B _ ↦ hminVert_spec B) hcell_disj hsep_i).2 v hvi hlv_fam
          | some W =>
            have hdeep := hpl_boxLoc Q
            rw [hlocQ, isDeepestContaining_some_iff] at hdeep
            rcases hdeep with ⟨hW_in, hQW, hW_min⟩
            obtain ⟨oW, -, hW_o⟩ := Finset.mem_biUnion.mp hW_in
            have hoW_eq : DyadicBox.orthantOfBox W = oW := horth_node oW W hW_o
            have hoW_o : oW = o := by
              have h1' := DyadicBox.orthantOfBox_eq_of_mem Q.center_mem
              have h2' :=
                DyadicBox.orthantOfBox_eq_of_mem (DyadicBox.mem_of_subbox hQW Q.center_mem)
              rw [← hoW_eq, h2', ← h1']
            rw [hoW_o] at hW_o hoW_eq
            obtain ⟨Tw, hTw_lu, hTw_box, hTw_val, -, hTw_comp, hTw_nodes⟩ :=
              lookupSubtree_spec (hTo_spec o).1 hW_o
            dsimp only
            rw [hoW_eq, hTw_lu]
            dsimp only
            have hlv_sub_W : (leafBox v).subbox W := by
              rcases hlv_laminar with hlvQ | hQlv
              · exact DyadicBox.subbox_trans hlvQ hQW
              · have hle1 : W.scale ≤ (leafBox v).scale := hW_min (leafBox v) hlv_node hQlv
                have hle2 : kMin ≤ W.scale := hTo_scale o W hW_o
                have hsc : W.scale = (leafBox v).scale := by
                  simp only [leafBox, DyadicBox.cellAt_scale] at hle1 ⊢; omega
                have heq : W = leafBox v := by
                  have h1' := DyadicBox.eq_cellAt_of_mem
                    (DyadicBox.mem_of_subbox hQW Q.center_mem)
                  have h2' := DyadicBox.eq_cellAt_of_mem
                    (DyadicBox.mem_of_subbox hQlv Q.center_mem)
                  rw [hsc] at h1'; exact h1'.trans h2'.symm
                rw [heq]; exact DyadicBox.subbox_refl _
            have hlv_Tw : leafBox v ∈ Tw.famBoxes := hTw_comp (leafBox v) hlv_fam hlv_sub_W
            by_cases hstop : W = Q ∨ Tw.children = []
            · simp only [hstop, ↓reduceIte]
              exact (collectDFS_sound_and_complete P minVert kMin i δ Tw hTw_val
                (fun B hB ↦ hTo_scale o B (hTw_nodes B hB))
                (fun B _ ↦ hminVert_spec B) hcell_disj hsep_i).2 v hvi hlv_Tw
            · simp only [hstop, ↓reduceIte]
              have hQstrictW : Q.strictSubbox W :=
                DyadicBox.strictSubbox_of_subbox_of_ne hQW fun heq ↦ hstop (Or.inl heq.symm)
              have hlv_ne_W : leafBox v ≠ Tw.box := by
                have hcs_ne : Tw.children ≠ [] := by push Not at hstop; exact hstop.2
                obtain ⟨c₀, rest, hc₀eq⟩ := List.exists_cons_of_ne_nil hcs_ne
                have hc₀_in : c₀ ∈ Tw.children := by rw [hc₀eq]; exact List.mem_cons_self
                have hc₀_lt := DyadicBox.strictSubbox_scale_lt (hTw_val.children_valid c₀ hc₀_in).1
                have hc₀_ge : kMin ≤ c₀.box.scale := hTo_scale o c₀.box
                  (hTw_nodes c₀.box (by rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c₀, hc₀_in,
                    by rw [mem_treeNodeBoxes_iff]; exact Or.inl rfl⟩))
                intro heq
                have := congrArg DyadicBox.scale heq
                simp only [leafBox, DyadicBox.cellAt_scale] at this
                omega
              rcases DyadicTree.mem_famBoxes_iff.mp hlv_Tw with ⟨_, heq⟩ | ⟨c₀, hc₀, hlv_c₀⟩
              · exact absurd heq hlv_ne_W
              · have hc₀_sub_Q : c₀.box.subbox Q := by
                  have hc₀_mem_v : c₀.box.mem (P.pos v) :=
                    DyadicBox.mem_of_subbox (DyadicTree.mem_of_mem_famBoxes
                      (hTw_val.children_valid c₀ hc₀).2 hlv_c₀)
                      (DyadicBox.mem_cellAt kMin (P.pos v))
                  rcases DyadicBox.laminar hc₀_mem_v hQv with h | h
                  · exact h
                  · exfalso
                    have hc₀_in_all : c₀.box ∈ allNodes := Finset.mem_biUnion.mpr
                      ⟨o, Finset.mem_univ _, hTw_nodes c₀.box (by
                        rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c₀, hc₀,
                          by rw [mem_treeNodeBoxes_iff]; exact Or.inl rfl⟩)⟩
                    have hle := hW_min c₀.box hc₀_in_all h
                    have hlt := DyadicBox.strictSubbox_scale_lt (hTw_val.children_valid c₀ hc₀).1
                    rw [hTw_box] at hlt
                    omega
                have hfind_ne : Tw.children.find? (fun c ↦ decide (c.box.subbox Q)) ≠ none := by
                  intro hnone
                  have := List.find?_eq_none.mp hnone c₀ hc₀
                  simp [hc₀_sub_Q] at this
                obtain ⟨c, hc_find⟩ := Option.ne_none_iff_exists'.mp hfind_ne
                rw [hc_find]
                have hc_mem : c ∈ Tw.children := List.mem_of_find?_eq_some hc_find
                have hc_sub_Q : c.box.subbox Q :=
                  of_decide_eq_true (List.find?_some (p := fun c : DyadicTree 2 ↦
                    decide (c.box.subbox Q)) hc_find)
                have hc_eq_c₀ : c = c₀ := by
                  by_contra hne
                  have hso1 := DyadicBox.subOrthant_eq_of_subbox hc_sub_Q
                    (hTw_box.symm ▸ hQstrictW)
                  have hso2 := DyadicBox.subOrthant_eq_of_subbox hc₀_sub_Q
                    (hTw_box.symm ▸ hQstrictW)
                  have hpw := hTw_val.children_pairwise
                  have hne_so : DyadicBox.subOrthant Tw.box c.box ≠
                      DyadicBox.subOrthant Tw.box c₀.box := by
                    clear hfind_ne hc_find hso1 hso2 hlv_c₀ hlv_ne_W hQstrictW hstop
                    generalize Tw.children = ch at hpw hc_mem hc₀
                    induction hpw with
                    | nil => exact absurd hc_mem List.not_mem_nil
                    | @cons a as hrel _ iha =>
                      rcases List.mem_cons.mp hc_mem with rfl | hca
                      · rcases List.mem_cons.mp hc₀ with rfl | hc₀a
                        · exact absurd rfl hne
                        · exact hrel c₀ hc₀a
                      · rcases List.mem_cons.mp hc₀ with rfl | hc₀a
                        · exact (hrel c hca).symm
                        · exact iha hca hc₀a
                  exact hne_so (hso1.trans hso2.symm)
                subst hc_eq_c₀
                exact (collectDFS_sound_and_complete P minVert kMin i δ c
                  (hTw_val.children_valid c hc_mem).2
                  (fun B hB ↦ hTo_scale o B (hTw_nodes B (by
                    rw [mem_treeNodeBoxes_iff]; exact Or.inr ⟨c, hc_mem, hB⟩)))
                  (fun B _ ↦ hminVert_spec B) hcell_disj hsep_i).2 v hvi hlv_c₀
        · right
          have hv_eq_k : gonzalezRank P v = k := by omega
          have hidx_eq : (gonzalezList P n).idxOf v = i := by
            rw [gonzalezRank_eq_idxOf_add_one] at hv_eq_k
            change (gonzalezList P n).idxOf v + 1 = k at hv_eq_k
            omega
          have hv_memL : v ∈ gonzalezList P n := by
            have := gonzalezCenters_full P hconn
            have hv' : v ∈ gonzalezCenters P n := by rw [this]; exact Finset.mem_univ v
            rw [gonzalezCenters_eq_toFinset, List.mem_toFinset] at hv'
            exact hv'
          have hget := List.getElem_idxOf (xs := gonzalezList P n) (x := v)
            (List.idxOf_lt_length_iff.mpr hv_memL)
          simpa only [cExtra, hidx_eq] using hget.symm
  have ⟨hcard_spec, hcov_spec⟩ := gonzalezCandidateSet_spec P hspan ht h0 h1 S hr
  refine ⟨hquery_eq, hquery_eq ▸ hcard_spec, fun v hvS ↦ hquery_eq ▸ hcov_spec v hvS, ?_⟩
  -- Step count bound
  unfold ClusterDS.querySteps
  change ((if (Cslib.Query.lowerBoundQ 1 (n + 1)).eval
      (Cslib.Query.ProbeQuery.oracleOf fun m ↦
        decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) ≤ 1 then _ else _ : ℕ) : ℝ) ≤ _
  rw [hk_eq]
  have hlog_n_le : Nat.log 2 n ≤ Nat.log 2 (4 * n + 9) := Nat.log_mono_right (by omega)
  have hte_ge1 : (1 : ℝ) ≤ t / eps := by rw [le_div_iff₀ h0]; linarith
  have hte2_ge1 : (1 : ℝ) ≤ (t / eps) ^ 2 := by nlinarith
  by_cases hle1 : k ≤ 1
  · simp only [hle1, ↓reduceIte]
    have h1' : (Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 ≤
        2 * (Nat.log 2 (4 * n + 9) + 1) := by omega
    have h1R : (((Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 : ℕ) : ℝ) ≤
        2 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) := by exact_mod_cast h1'
    have hnn : (0 : ℝ) ≤ ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  · simp only [hle1, ↓reduceIte]
    set δ := (eps * S.halfSide) / (2 * t)
    set cover := DyadicBox.canonicalCover S.center (2 * S.halfSide)
    have hbox_step : ∀ Q ∈ cover,
        (ds.queryBoxSteps δ Q : ℝ) ≤
          5 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) + 10006 * (t / eps) ^ 2 := by
      intro Q hQcov
      have hQside : Q.side ≤ 8 * S.halfSide := by
        have h :=
          (DyadicBox.canonicalCover_side (show 0 < 2 * S.halfSide by positivity) hQcov).2
        linarith
      have hloc_le : pl.locateBoxSteps Q ≤ 5 * (Nat.log 2 (4 * n + 9) + 1) := by
        have h1' := hpl_boxSteps Q
        have hlog : Nat.log 2 (2 * allNodes.card + 1) ≤ Nat.log 2 (4 * n + 9) :=
          Nat.log_mono_right (by omega)
        have h2' : 2 ^ 2 + 1 = 5 := by norm_num
        rw [h2'] at h1'
        exact le_trans h1' (Nat.mul_le_mul_left 5 (by omega))
      have hloc_R : (pl.locateBoxSteps Q : ℝ) ≤ 5 * ((Nat.log 2 (4 * n + 9) : ℝ) + 1) := by
        have h : (pl.locateBoxSteps Q : ℝ) ≤ 5 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) := by
          exact_mod_cast hloc_le
        push_cast at h; exact h
      unfold ClusterDS.queryBoxSteps
      dsimp only [ds]
      cases hlocQ : pl.locateBox Q with
      | none =>
        dsimp only
        split_ifs with hsub
        · push_cast
          have hdfs := collectDFSSteps_bound_in_canonical ht h0 h1 hr hQside (hTo_spec _).1 hsub
          linarith
        · push_cast; linarith
      | some W =>
        dsimp only
        have hW_in : W ∈ allNodes := by
          have hspec := hpl_boxLoc Q
          rw [hlocQ, isDeepestContaining_some_iff] at hspec
          exact hspec.1
        obtain ⟨oW, -, hW_o⟩ := Finset.mem_biUnion.mp hW_in
        have hoW_eq : DyadicBox.orthantOfBox W = oW := horth_node oW W hW_o
        obtain ⟨Tw, hTw_lu, hTw_box, hTw_val, -, -, -⟩ := lookupSubtree_spec (hTo_spec oW).1 hW_o
        rw [hoW_eq, hTw_lu]
        dsimp only
        by_cases hstop : W = Q ∨ Tw.children = []
        · simp only [hstop, ↓reduceIte]
          rcases hstop with rfl | hnil
          · push_cast
            have hdfs := collectDFSSteps_bound_in_canonical ht h0 h1 hr hQside hTw_val
              (hTw_box.symm ▸ DyadicBox.subbox_refl W)
            linarith
          · have hst1 : collectDFSSteps δ Tw = 1 := by
              cases Tw with | node b f cs =>
                rw [DyadicTree.children_node] at hnil
                unfold collectDFSSteps; simp [hnil]
            rw [hst1]; push_cast; linarith
        · simp only [hstop, ↓reduceIte]
          have hch_len : Tw.children.length ≤ 4 := by
            have := DyadicTree.children_length_le hTw_val; norm_num at this; exact this
          cases hfind : Tw.children.find? (fun c ↦ decide (c.box.subbox Q)) with
          | none =>
            have hchR : (Tw.children.length : ℝ) ≤ 4 := by exact_mod_cast hch_len
            push_cast; linarith
          | some c =>
            have hc_mem : c ∈ Tw.children := List.mem_of_find?_eq_some hfind
            have hc_sub : c.box.subbox Q :=
              of_decide_eq_true (List.find?_some (p := fun c : DyadicTree 2 ↦
                decide (c.box.subbox Q)) hfind)
            have hdfs := collectDFSSteps_bound_in_canonical ht h0 h1 hr hQside
              (hTw_val.children_valid c hc_mem).2 hc_sub
            have hchR : (Tw.children.length : ℝ) ≤ 4 := by exact_mod_cast hch_len
            push_cast; linarith
    have hcov_card : cover.card ≤ 4 := by
      have := DyadicBox.card_canonicalCover_le S.center (2 * S.halfSide)
      norm_num at this; exact this
    have hsum_le : (∑ Q ∈ cover, (ds.queryBoxSteps δ Q : ℝ)) ≤
        4 * (5 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) + 10006 * (t / eps) ^ 2) := by
      calc ∑ Q ∈ cover, (ds.queryBoxSteps δ Q : ℝ)
          ≤ ∑ _Q ∈ cover,
              (5 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) + 10006 * (t / eps) ^ 2) :=
            Finset.sum_le_sum fun Q hQ ↦ hbox_step Q hQ
        _ = (cover.card : ℝ) *
              (5 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) + 10006 * (t / eps) ^ 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 4 * (5 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) + 10006 * (t / eps) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcov_card) (by positivity)
    have hbsR : (((Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 : ℕ) : ℝ) ≤
        2 * ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show (Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 ≤
        2 * (Nat.log 2 (4 * n + 9) + 1) by omega)
    have hnn_log : (0 : ℝ) ≤ ((Nat.log 2 (4 * n + 9) + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hcast_eq : (((Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 +
          ∑ Q ∈ cover, ds.queryBoxSteps δ Q : ℕ) : ℝ) =
        (((Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 : ℕ) : ℝ) +
          ∑ Q ∈ cover, (ds.queryBoxSteps δ Q : ℝ) := by push_cast; rfl
    change (((Cslib.Query.lowerBoundQ 1 (n + 1)).countQueries
          (Cslib.Query.ProbeQuery.oracleOf fun m ↦
            decide ((ρ : WithTop ℝ) ≤ gonzalezRadius P m)) + 1 +
          ∑ Q ∈ cover, ds.queryBoxSteps δ Q : ℕ) : ℝ) ≤ _
    rw [hcast_eq]
    linarith

end ClusterDSProofs

end Papers.arxiv_2407_19304

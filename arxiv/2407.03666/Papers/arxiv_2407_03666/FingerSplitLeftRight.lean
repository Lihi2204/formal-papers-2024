module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akash Pareek, "Greedy BST on Permutation
   Initial Tree", arXiv:2407.03666, https://arxiv.org/abs/2407.03666. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_03666.Tree234Underflow
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Log

/-!
# Spine-Localized Finger Splits for Inverted Left and Right 2-3-4 Spines

Given a height-`h` 2-3-4 tree `l` encoded in inverted leftmost-spine form `invertLeft l` and a key
`x` lying strictly inside `l`'s leftmost child `l₀`, `splitInvertLeft_spec` locates the lowest
leftmost-spine subtree `sub` (of height `d + 1`) whose own leftmost child `sub₀` lies strictly to
the left of `x`, splits `sub` in `O(d)` steps, and reattaches the right piece into the upper
`LeftFrame` zipper via at most one `joinLeftAux` and `fixLeftUnderflow_toInvert`. The symmetric
theorem `splitInvertRight_spec` handles `invertRight r` when `x` lies in `r`'s rightmost child.

## Main results

- `Tree234.splitInvertLeft_spec`: localized split of `invertLeft l` with exact `O(d + m)` touched
  nodes and `-3 * m` structural potential credit from underflow cascades.
- `Tree234.splitInvertRight_spec`: symmetric localized split of `invertRight r`.
-/

public section

namespace Papers.arxiv_2407_03666

open Cslib.DataStructure.SearchTree

namespace Tree234

section SpineLocalizedSplit

variable {α : Type*} [LinearOrder α]

private theorem card_pair_le_two_lr (a b : α) : ({a, b} : Finset α).card ≤ 2 := by
  calc
    ({a, b} : Finset α).card ≤ ({b} : Finset α).card + 1 := Finset.card_insert_le a {b}
    _ = 2 := by simp

private theorem mem_left_of_lt' {a x : α} {l r : BinaryTree α}
    (hord : Ordered (.node a l r)) (hx : x ∈ elements (.node a l r)) (hlt : x < a) :
    x ∈ elements l := by
  rcases mem_elements_node.mp hx with rfl | hl | hr
  · exact absurd hlt (lt_irrefl _)
  · exact hl
  · exact absurd (lt_trans hlt (hord.2.2.2 x hr)) (lt_irrefl _)

private theorem mem_right_of_gt' {a x : α} {l r : BinaryTree α}
    (hord : Ordered (.node a l r)) (hx : x ∈ elements (.node a l r)) (hgt : a < x) :
    x ∈ elements r := by
  rcases mem_elements_node.mp hx with rfl | hl | hr
  · exact absurd hgt (lt_irrefl _)
  · exact absurd (lt_trans (hord.2.2.1 x hl) hgt) (lt_irrefl _)
  · exact hr

/-- Leftmost child of a non-leaf `Tree234`. -/
@[expose]
public def leftmostChild : Tree234 α → Tree234 α
  | .leaf => .leaf
  | .node2 _ l _ => l
  | .node3 _ _ l _ _ => l
  | .node4 _ _ _ l _ _ _ => l

/-- Rightmost child of a non-leaf `Tree234`. -/
@[expose]
public def rightmostChild : Tree234 α → Tree234 α
  | .leaf => .leaf
  | .node2 _ _ r => r
  | .node3 _ _ _ _ r => r
  | .node4 _ _ _ _ _ _ r => r

/-- All keys in `leftmostChild t` are strictly smaller than `x` whenever `x` is in `t` and not in
`leftmostChild t`. -/
public theorem lt_of_mem_leftmostChild {t : Tree234 α} {x : α}
    (hord : Ordered t.toBT) (hx : x ∈ elements t.toBT)
    (hnot : x ∉ elements (leftmostChild t).toBT) :
    ∀ u ∈ elements (leftmostChild t).toBT, u < x := by
  cases t with
  | leaf => intro u hu; simp [leftmostChild, elements] at hu
  | node2 a l r =>
    intro u hu
    have hua : u < a := hord.2.2.1 u hu
    rcases mem_elements_node.mp hx with rfl | hl | hr
    · exact hua
    · exact absurd hl hnot
    · exact lt_trans hua (hord.2.2.2 x hr)
  | node3 a b l m r =>
    intro u hu
    have hua : u < a := hord.2.2.1 u hu
    rcases mem_elements_node.mp hx with rfl | hl | hr
    · exact hua
    · exact absurd hl hnot
    · exact lt_trans hua (hord.2.2.2 x hr)
  | node4 a b c l m₁ m₂ r =>
    intro u hu
    have hua : u < a := hord.1.2.2.1 u hu
    have hab : a < b := hord.2.2.1 a (mem_elements_node.mpr (Or.inl rfl))
    rcases mem_elements_node.mp hx with rfl | hl | hr
    · exact lt_trans hua hab
    · rcases mem_elements_node.mp hl with rfl | hll | hlr
      · exact hua
      · exact absurd hll hnot
      · exact lt_trans hua (hord.1.2.2.2 x hlr)
    · exact lt_trans (lt_trans hua hab) (hord.2.2.2 x hr)

/-- All keys in `rightmostChild t` are strictly larger than `x` whenever `x` is in `t` and not in
`rightmostChild t`. -/
public theorem gt_of_mem_rightmostChild {t : Tree234 α} {x : α}
    (hord : Ordered t.toBT) (hx : x ∈ elements t.toBT)
    (hnot : x ∉ elements (rightmostChild t).toBT) :
    ∀ u ∈ elements (rightmostChild t).toBT, x < u := by
  cases t with
  | leaf => intro u hu; simp [rightmostChild, elements] at hu
  | node2 a l r =>
    intro u hu
    have hau : a < u := hord.2.2.2 u hu
    rcases mem_elements_node.mp hx with rfl | hl | hr
    · exact hau
    · exact lt_trans (hord.2.2.1 x hl) hau
    · exact absurd hr hnot
  | node3 a b l m r =>
    intro u hu
    have hbu : b < u := hord.2.1.2.2.2 u hu
    have hab : a < b := hord.2.2.2 b (mem_elements_node.mpr (Or.inl rfl))
    rcases mem_elements_node.mp hx with rfl | hl | hr
    · exact lt_trans hab hbu
    · exact lt_trans (lt_trans (hord.2.2.1 x hl) hab) hbu
    · rcases mem_elements_node.mp hr with rfl | hrl | hrr
      · exact hbu
      · exact lt_trans (hord.2.1.2.2.1 x hrl) hbu
      · exact absurd hrr hnot
  | node4 a b c l m₁ m₂ r =>
    intro u hu
    have hcu : c < u := hord.2.1.2.2.2 u hu
    have hbc : b < c := hord.2.2.2 c (mem_elements_node.mpr (Or.inl rfl))
    rcases mem_elements_node.mp hx with rfl | hl | hr
    · exact lt_trans hbc hcu
    · exact lt_trans (lt_trans (hord.2.2.1 x hl) hbc) hcu
    · rcases mem_elements_node.mp hr with rfl | hrl | hrr
      · exact hcu
      · exact lt_trans (hord.2.1.2.2.1 x hrl) hcu
      · exact absurd hrr hnot

omit [LinearOrder α] in
/-- `leftmostChild` of an `Is234 (h + 1)` tree has height `h`. -/
public theorem is234_leftmostChild {h : ℕ} {t : Tree234 α} (ht : Is234 (h + 1) t) :
    Is234 h (leftmostChild t) := by
  cases t with
  | leaf => simp [Is234] at ht
  | node2 _ l _ => exact ht.1
  | node3 _ _ l _ _ => exact ht.1
  | node4 _ _ _ l _ _ _ => exact ht.1

omit [LinearOrder α] in
/-- `rightmostChild` of an `Is234 (h + 1)` tree has height `h`. -/
public theorem is234_rightmostChild {h : ℕ} {t : Tree234 α} (ht : Is234 (h + 1) t) :
    Is234 h (rightmostChild t) := by
  cases t with
  | leaf => simp [Is234] at ht
  | node2 _ _ r => exact ht.2
  | node3 _ _ _ _ r => exact ht.2.2
  | node4 _ _ _ _ _ _ r => exact ht.2.2.2

/-- Decompose a height-`h` tree `l` along its leftmost spine to find the lowest subtree `sub`
containing `x` whose own leftmost child does not contain `x`. -/
private theorem exists_leftSpine_decomp (h : ℕ) (l : Tree234 α) (x : α)
    (hl : Is234 h l) (hord : Ordered l.toBT) (hx : x ∈ elements l.toBT) :
    ∃ (d : ℕ) (sub : Tree234 α) (fs : List (LeftFrame α)),
      plugLeftZipper sub fs = l ∧
      d + 1 + fs.length = h ∧
      Is234 (d + 1) sub ∧
      LeftZipperIs234 (d + 1) fs ∧
      Ordered sub.toBT ∧
      x ∈ elements sub.toBT ∧
      x ∉ elements (leftmostChild sub).toBT := by
  induction h generalizing l with
  | zero =>
    cases l with
    | leaf => simp [elements] at hx
    | _ => simp [Is234] at hl
  | succ h ih =>
    by_cases hx0 : x ∈ elements (leftmostChild l).toBT
    · cases l with
      | leaf => simp [Is234] at hl
      | node2 a l₀ r =>
        obtain ⟨d, sub, fs, hplug, hlen, hsub, hfs, hsub_ord, hxsub, hnot⟩ :=
          ih l₀ hl.1 hord.1 hx0
        refine ⟨d, sub, fs ++ [.f2 a r], ?_, by simp; omega, hsub, ?_, hsub_ord, hxsub, hnot⟩
        · clear ih
          have h1 : ∀ (u : Tree234 α) (gs : List (LeftFrame α)),
              plugLeftZipper u (gs ++ [.f2 a r]) = .node2 a (plugLeftZipper u gs) r := by
            intro u gs; induction gs generalizing u with
            | nil => rfl
            | cons g gs ihg => simp [ihg]
          rw [h1, hplug]
        · have h2 : ∀ (k : ℕ) (gs : List (LeftFrame α)),
              LeftZipperIs234 k gs → LeftFrame.Is234 (k + gs.length) (.f2 a r) →
              LeftZipperIs234 k (gs ++ [.f2 a r]) := by
            intro k gs; induction gs generalizing k with
            | nil => intro _ hfr; exact ⟨by simpa using hfr, trivial⟩
            | cons g gs ihg =>
              intro hgs hfr
              refine ⟨hgs.1, ihg (k + 1) hgs.2 ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfr
          exact h2 (d + 1) fs hfs (by rw [hlen]; exact hl.2)
      | node3 a b l₀ m r =>
        obtain ⟨d, sub, fs, hplug, hlen, hsub, hfs, hsub_ord, hxsub, hnot⟩ :=
          ih l₀ hl.1 hord.1 hx0
        refine ⟨d, sub, fs ++ [.f3 a b m r], ?_, by simp; omega, hsub, ?_, hsub_ord, hxsub, hnot⟩
        · have h1 : ∀ (u : Tree234 α) (gs : List (LeftFrame α)),
              plugLeftZipper u (gs ++ [.f3 a b m r]) = .node3 a b (plugLeftZipper u gs) m r := by
            intro u gs; induction gs generalizing u with
            | nil => rfl
            | cons g gs ihg => simp [ihg]
          rw [h1, hplug]
        · have h2 : ∀ (k : ℕ) (gs : List (LeftFrame α)),
              LeftZipperIs234 k gs → LeftFrame.Is234 (k + gs.length) (.f3 a b m r) →
              LeftZipperIs234 k (gs ++ [.f3 a b m r]) := by
            intro k gs; induction gs generalizing k with
            | nil => intro _ hfr; exact ⟨by simpa using hfr, trivial⟩
            | cons g gs ihg =>
              intro hgs hfr
              refine ⟨hgs.1, ihg (k + 1) hgs.2 ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfr
          exact h2 (d + 1) fs hfs (by rw [hlen]; exact hl.2)
      | node4 a b c l₀ m₁ m₂ r =>
        obtain ⟨d, sub, fs, hplug, hlen, hsub, hfs, hsub_ord, hxsub, hnot⟩ :=
          ih l₀ hl.1 hord.1.1 hx0
        refine ⟨d, sub, fs ++ [.f4 a b c m₁ m₂ r], ?_, by simp; omega, hsub, ?_,
          hsub_ord, hxsub, hnot⟩
        · have h1 : ∀ (u : Tree234 α) (gs : List (LeftFrame α)),
              plugLeftZipper u (gs ++ [.f4 a b c m₁ m₂ r]) =
                .node4 a b c (plugLeftZipper u gs) m₁ m₂ r := by
            intro u gs; induction gs generalizing u with
            | nil => rfl
            | cons g gs ihg => simp [ihg]
          rw [h1, hplug]
        · have h2 : ∀ (k : ℕ) (gs : List (LeftFrame α)),
              LeftZipperIs234 k gs → LeftFrame.Is234 (k + gs.length) (.f4 a b c m₁ m₂ r) →
              LeftZipperIs234 k (gs ++ [.f4 a b c m₁ m₂ r]) := by
            intro k gs; induction gs generalizing k with
            | nil => intro _ hfr; exact ⟨by simpa using hfr, trivial⟩
            | cons g gs ihg =>
              intro hgs hfr
              refine ⟨hgs.1, ihg (k + 1) hgs.2 ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfr
          exact h2 (d + 1) fs hfs (by rw [hlen]; exact hl.2)
    · exact ⟨h, l, [], rfl, by simp, hl, trivial, hord, hx, hx0⟩

/-- Decompose a height-`h` tree `r` along its rightmost spine to find the lowest subtree `sub`
containing `x` whose own rightmost child does not contain `x`. -/
private theorem exists_rightSpine_decomp (h : ℕ) (r : Tree234 α) (x : α)
    (hr : Is234 h r) (hord : Ordered r.toBT) (hx : x ∈ elements r.toBT) :
    ∃ (d : ℕ) (sub : Tree234 α) (fs : List (RightFrame α)),
      plugRightZipper sub fs = r ∧
      d + 1 + fs.length = h ∧
      Is234 (d + 1) sub ∧
      RightZipperIs234 (d + 1) fs ∧
      Ordered sub.toBT ∧
      x ∈ elements sub.toBT ∧
      x ∉ elements (rightmostChild sub).toBT := by
  induction h generalizing r with
  | zero =>
    cases r with
    | leaf => simp [elements] at hx
    | _ => simp [Is234] at hr
  | succ h ih =>
    by_cases hx0 : x ∈ elements (rightmostChild r).toBT
    · cases r with
      | leaf => simp [Is234] at hr
      | node2 a l r₀ =>
        obtain ⟨d, sub, fs, hplug, hlen, hsub, hfs, hsub_ord, hxsub, hnot⟩ :=
          ih r₀ hr.2 hord.2.1 hx0
        refine ⟨d, sub, fs ++ [.f2 a l], ?_, by simp; omega, hsub, ?_, hsub_ord, hxsub, hnot⟩
        · have h1 : ∀ (u : Tree234 α) (gs : List (RightFrame α)),
              plugRightZipper u (gs ++ [.f2 a l]) = .node2 a l (plugRightZipper u gs) := by
            intro u gs; induction gs generalizing u with
            | nil => rfl
            | cons g gs ihg => simp [ihg]
          rw [h1, hplug]
        · have h2 : ∀ (k : ℕ) (gs : List (RightFrame α)),
              RightZipperIs234 k gs → RightFrame.Is234 (k + gs.length) (.f2 a l) →
              RightZipperIs234 k (gs ++ [.f2 a l]) := by
            intro k gs; induction gs generalizing k with
            | nil => intro _ hfr; exact ⟨by simpa using hfr, trivial⟩
            | cons g gs ihg =>
              intro hgs hfr
              refine ⟨hgs.1, ihg (k + 1) hgs.2 ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfr
          exact h2 (d + 1) fs hfs (by rw [hlen]; exact hr.1)
      | node3 a b l m r₀ =>
        obtain ⟨d, sub, fs, hplug, hlen, hsub, hfs, hsub_ord, hxsub, hnot⟩ :=
          ih r₀ hr.2.2 hord.2.1.2.1 hx0
        refine ⟨d, sub, fs ++ [.f3 a b l m], ?_, by simp; omega, hsub, ?_, hsub_ord, hxsub, hnot⟩
        · have h1 : ∀ (u : Tree234 α) (gs : List (RightFrame α)),
              plugRightZipper u (gs ++ [.f3 a b l m]) = .node3 a b l m (plugRightZipper u gs) := by
            intro u gs; induction gs generalizing u with
            | nil => rfl
            | cons g gs ihg => simp [ihg]
          rw [h1, hplug]
        · have h2 : ∀ (k : ℕ) (gs : List (RightFrame α)),
              RightZipperIs234 k gs → RightFrame.Is234 (k + gs.length) (.f3 a b l m) →
              RightZipperIs234 k (gs ++ [.f3 a b l m]) := by
            intro k gs; induction gs generalizing k with
            | nil => intro _ hfr; exact ⟨by simpa using hfr, trivial⟩
            | cons g gs ihg =>
              intro hgs hfr
              refine ⟨hgs.1, ihg (k + 1) hgs.2 ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfr
          exact h2 (d + 1) fs hfs (by rw [hlen]; exact ⟨hr.1, hr.2.1⟩)
      | node4 a b c l m₁ m₂ r₀ =>
        obtain ⟨d, sub, fs, hplug, hlen, hsub, hfs, hsub_ord, hxsub, hnot⟩ :=
          ih r₀ hr.2.2.2 hord.2.1.2.1 hx0
        refine ⟨d, sub, fs ++ [.f4 a b c l m₁ m₂], ?_, by simp; omega, hsub, ?_,
          hsub_ord, hxsub, hnot⟩
        · have h1 : ∀ (u : Tree234 α) (gs : List (RightFrame α)),
              plugRightZipper u (gs ++ [.f4 a b c l m₁ m₂]) =
                .node4 a b c l m₁ m₂ (plugRightZipper u gs) := by
            intro u gs; induction gs generalizing u with
            | nil => rfl
            | cons g gs ihg => simp [ihg]
          rw [h1, hplug]
        · have h2 : ∀ (k : ℕ) (gs : List (RightFrame α)),
              RightZipperIs234 k gs → RightFrame.Is234 (k + gs.length) (.f4 a b c l m₁ m₂) →
              RightZipperIs234 k (gs ++ [.f4 a b c l m₁ m₂]) := by
            intro k gs; induction gs generalizing k with
            | nil => intro _ hfr; exact ⟨by simpa using hfr, trivial⟩
            | cons g gs ihg =>
              intro hgs hfr
              refine ⟨hgs.1, ihg (k + 1) hgs.2 ?_⟩
              simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hfr
          exact h2 (d + 1) fs hfs (by rw [hlen]; exact ⟨hr.1, hr.2.1, hr.2.2.1⟩)
    · exact ⟨h, r, [], rfl, by simp, hr, trivial, hord, hx, hx0⟩

/-- Reattach a height-`≤ d + 1` tree `subR` into a non-empty `LeftFrame` zipper `f :: fs'`
starting at height `d + 1`. -/
private theorem reattachLeftZipper (d : ℕ) (subR : SizedTree α) (f : LeftFrame α)
    (fs' : List (LeftFrame α))
    (hsubR_h : subR.height ≤ d + 1) (hsubR_234 : Is234 subR.height subR.tree)
    (hf : f.Is234 (d + 1)) (hfs' : LeftZipperIs234 (d + 2) fs')
    (hord : Ordered (encodeRightSpine subR.tree.toBT ((f :: fs').flatMap LeftFrame.pairs))) :
    ∃ (l' : SizedTree α) (m : ℕ),
      Is234 l'.height l'.tree ∧
      (l'.height = d + 2 + fs'.length ∨
        (l'.height = d + 1 + fs'.length ∧ m = fs'.length)) ∧
      (∃ U : Finset α,
        BSTReconfig (encodeRightSpine subR.tree.toBT ((f :: fs').flatMap LeftFrame.pairs))
          (invertLeft l'.tree) U ∧
        U.card ≤ 24 * d + 14 * m + 70) ∧
      l'.tree.psi + 3 * m ≤ subR.tree.psi + leftZipperPsi (f :: fs') + 4 * d + 12 := by
  by_cases hfull : subR.height = d + 1
  · have hsubR' : Is234 (d + 1) subR.tree := hfull ▸ hsubR_234
    have hne_pairs : (f :: fs').flatMap LeftFrame.pairs ≠ [] := by
      cases f <;> simp
    rcases List.exists_cons_of_ne_nil hne_pairs with ⟨⟨b, s⟩, rest, hpeq⟩
    have hord' : Ordered (.node b subR.tree.toBT (encodeRightSpine s rest)) := by
      simpa only [hpeq, encodeRightSpine_nil, encodeRightSpine_cons] using hord
    obtain ⟨U1, hU1, hU1c⟩ :=
      exists_reconfig_left hord' (bstReconfig_toBT_invertLeft hsubR' hord'.1)
    have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft subR.tree) b s rest
      hU1.ordered_dst
    have hplen := peelLeft_length_le hsubR'
    obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ hjoin
    have hU2' : BSTReconfig (encodeRightSpine subR.tree.toBT ((f :: fs').flatMap LeftFrame.pairs))
        (invertLeft (plugLeftZipper subR.tree (f :: fs'))) U2 := by
      simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, peelLeft_plugLeftZipper, hpeq,
        encodeRightSpine_nil, encodeRightSpine_cons] using hU2
    refine ⟨⟨d + 2 + fs'.length, plugLeftZipper subR.tree (f :: fs')⟩, 0, ?_, Or.inl rfl,
      ⟨U2, hU2', by omega⟩, ?_⟩
    · have h234 := is234_plugLeftZipper (fs := f :: fs') hsubR' ⟨hf, hfs'⟩
      rwa [show d + 1 + (List.length _) = d + 2 + fs'.length by simp; omega] at h234
    · rw [psi_plugLeftZipper]; omega
  · have hlt : subR.height ≤ d := by omega
    cases f with
    | f2 a s₁ =>
      simp only [List.flatMap_cons, LeftFrame.pairs_f2,
        List.singleton_append] at hord
      cases hrest : fs'.flatMap LeftFrame.pairs with
      | nil =>
        have hfs'_nil : fs' = [] := by
          cases fs' with
          | nil => rfl
          | cons g gs => cases g <;> simp at hrest
        subst hfs'_nil
        simp only [hrest, encodeRightSpine_nil, encodeRightSpine_cons] at hord
        have hj := joinLeftAux_spec (d + 1 - subR.height) subR.height subR.tree a s₁
          hsubR_234 (by rwa [Nat.add_sub_cancel' (by omega)]) hord
        dsimp only at hj
        obtain ⟨hj234, ⟨Uj, hUj, hUjc⟩, hjpsi⟩ := hj
        cases hres : joinLeftAux (d + 1 - subR.height) subR.tree a s₁ with
        | ok t' =>
          rw [hres] at hj234 hUj hjpsi
          have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
          obtain ⟨Ui, hUi, hUic⟩ := bstReconfig_toBT_invertLeft ht'234 hUj.ordered_dst
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨Uj, hUj, hUjc⟩ ⟨Ui, hUi, hUic⟩
          refine ⟨⟨d + 1, t'⟩, 0, ht'234, Or.inr ⟨rfl, rfl⟩,
            ⟨U, by simpa using hU, by omega⟩, ?_⟩
          simp only [InsRes.psi_ok, leftZipperPsi_nil, leftZipperPsi_cons,
            LeftFrame.psi_f2] at hjpsi ⊢; omega
        | split t₁ k t₂ =>
          rw [hres] at hj234 hUj hjpsi
          have ht234 : Is234 (d + 2) (.node2 k t₁ t₂) :=
            ⟨by have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1,
             by have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2⟩
          obtain ⟨Ui, hUi, hUic⟩ := bstReconfig_toBT_invertLeft ht234 hUj.ordered_dst
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨Uj, hUj, hUjc⟩ ⟨Ui, hUi, hUic⟩
          refine ⟨⟨d + 2, .node2 k t₁ t₂⟩, 0, ht234, Or.inl rfl,
            ⟨U, by simpa using hU, by omega⟩, ?_⟩
          simp only [InsRes.psi_split, leftZipperPsi_nil, leftZipperPsi_cons,
            LeftFrame.psi_f2, psi] at hjpsi ⊢; omega
      | cons hd tl =>
        rcases hd with ⟨b, s₂⟩
        rw [hrest] at hord
        simp only [encodeRightSpine_cons] at hord
        have hrot := bstReconfig_rotRight hord
        have hj := joinLeftAux_spec (d + 1 - subR.height) subR.height subR.tree a s₁
          hsubR_234 (by rwa [Nat.add_sub_cancel' (by omega)]) hrot.ordered_dst.1
        dsimp only at hj
        obtain ⟨hj234, hjrec, hjpsi⟩ := hj
        obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans
          ⟨{a, b}, hrot, card_pair_le_two_lr a b⟩
          (exists_reconfig_left hrot.ordered_dst hjrec)
        cases hres : joinLeftAux (d + 1 - subR.height) subR.tree a s₁ with
        | ok t' =>
          rw [hres] at hj234 hU1 hjpsi
          have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
          have hord_uf : Ordered (encodeRightSpine t'.toBT (fs'.flatMap LeftFrame.pairs)) := by
            simpa only [hrest, encodeRightSpine_nil, encodeRightSpine_cons, InsRes.toBT_ok,
              InsRes.toBT_split] using hU1.ordered_dst
          have huf := fixLeftUnderflow_toInvert (d + 1) t' fs' ht'234 hfs' hord_uf
          dsimp only at huf
          obtain ⟨huf_val, ⟨U2, hU2, hU2c⟩, huf_psi⟩ := huf
          have hU2' : BSTReconfig (.node b t'.toBT (encodeRightSpine s₂ tl))
              (invertLeft (fixLeftUnderflow t' fs').toTree) U2 := by
            simpa only [hrest, encodeRightSpine_nil, encodeRightSpine_cons] using hU2
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U2, hU2', hU2c⟩
          have hU' : BSTReconfig
              (encodeRightSpine subR.tree.toBT ((LeftFrame.f2 a s₁ :: fs').flatMap LeftFrame.pairs))
              (invertLeft (fixLeftUnderflow t' fs').toTree) U := by
            simpa only [List.flatMap_cons, LeftFrame.pairs_f2, LeftFrame.pairs_f3,
              LeftFrame.pairs_f4, List.singleton_append, hrest, encodeRightSpine_nil,
                encodeRightSpine_cons] using hU
          cases hufcall : fixLeftUnderflow t' fs' with
          | done td fsd m =>
            rw [hufcall] at huf_val hU' hUc huf_psi
            simp only [LeftFixRes.steps_done, LeftFixRes.toTree_done] at huf_val hU' hUc huf_psi
            refine ⟨⟨d + 2 + fs'.length, plugLeftZipper td fsd⟩, m, huf_val, Or.inl rfl,
              ⟨U, hU', by omega⟩, ?_⟩
            simp only [InsRes.psi_ok, leftZipperPsi_cons,
              LeftFrame.psi_f2] at hjpsi huf_psi ⊢; omega
          | short td m =>
            rw [hufcall] at huf_val hU' hUc huf_psi
            simp only [LeftFixRes.steps_short,
              LeftFixRes.toTree_short] at huf_val hU' hUc huf_psi
            refine ⟨⟨d + 1 + fs'.length, td⟩, m, huf_val.1, Or.inr ⟨rfl, huf_val.2⟩,
              ⟨U, hU', by omega⟩, ?_⟩
            simp only [InsRes.psi_ok, leftZipperPsi_cons,
              LeftFrame.psi_f2] at hjpsi huf_psi ⊢; omega
        | split t₁ k t₂ =>
          rw [hres] at hj234 hU1 hjpsi
          have ht234 : Is234 (d + 2) (.node2 k t₁ t₂) :=
            ⟨by have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1,
             by have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2⟩
          obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_left hU1.ordered_dst
            (bstReconfig_toBT_invertLeft ht234 hU1.ordered_dst.1)
          have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft (.node2 k t₁ t₂)) b s₂ tl
            hU2.ordered_dst
          have hplen := peelLeft_length_le ht234
          obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3, hU3c⟩
          have hU' : BSTReconfig
              (encodeRightSpine subR.tree.toBT ((LeftFrame.f2 a s₁ :: fs').flatMap LeftFrame.pairs))
              (invertLeft (plugLeftZipper (.node2 k t₁ t₂) fs')) U := by
            simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, peelLeft_plugLeftZipper,
              List.flatMap_cons, LeftFrame.pairs_f2, LeftFrame.pairs_f3, LeftFrame.pairs_f4,
                List.singleton_append, hrest, encodeRightSpine_nil, encodeRightSpine_cons] using hU
          refine ⟨⟨d + 2 + fs'.length, plugLeftZipper (.node2 k t₁ t₂) fs'⟩, 0,
            is234_plugLeftZipper ht234 hfs', Or.inl rfl, ⟨U, hU', by omega⟩, ?_⟩
          rw [psi_plugLeftZipper]
          simp only [InsRes.psi_split, leftZipperPsi_cons,
            LeftFrame.psi_f2, psi] at hjpsi ⊢; omega
    | f3 a b s₁ s₂ =>
      obtain ⟨hs₁234, hs₂234⟩ := hf
      simp only [List.flatMap_cons, LeftFrame.pairs_f3,
        List.cons_append, List.nil_append, encodeRightSpine_cons] at hord
      have hrot := bstReconfig_rotRight hord
      have hj := joinLeftAux_spec (d + 1 - subR.height) subR.height subR.tree a s₁
        hsubR_234 (by rwa [Nat.add_sub_cancel' (by omega)]) hrot.ordered_dst.1
      dsimp only at hj
      obtain ⟨hj234, hjrec, hjpsi⟩ := hj
      obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans
        ⟨{a, b}, hrot, card_pair_le_two_lr a b⟩ (exists_reconfig_left hrot.ordered_dst hjrec)
      cases hres : joinLeftAux (d + 1 - subR.height) subR.tree a s₁ with
      | ok t' =>
        rw [hres] at hj234 hU1 hjpsi
        have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_left hU1.ordered_dst
          (bstReconfig_toBT_invertLeft ht'234 hU1.ordered_dst.1)
        have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft t') b s₂.toBT
          (fs'.flatMap LeftFrame.pairs) hU2.ordered_dst
        have hplen := peelLeft_length_le ht'234
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3, hU3c⟩
        have hU' : BSTReconfig
            (encodeRightSpine subR.tree.toBT
              ((LeftFrame.f3 a b s₁ s₂ :: fs').flatMap LeftFrame.pairs))
            (invertLeft (plugLeftZipper t' (.f2 b s₂ :: fs'))) U := by
          simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, peelLeft_plugLeftZipper,
            List.flatMap_cons, LeftFrame.pairs_f2, LeftFrame.pairs_f3, LeftFrame.pairs_f4,
              List.cons_append, List.nil_append, encodeRightSpine_nil,
                encodeRightSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugLeftZipper t' (.f2 b s₂ :: fs')⟩, 0, ?_, Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        · have h234 := is234_plugLeftZipper (fs := .f2 b s₂ :: fs') ht'234 ⟨hs₂234, hfs'⟩
          rwa [show d + 1 + (List.length _) = d + 2 + fs'.length by simp; omega] at h234
        · rw [psi_plugLeftZipper]
          simp only [InsRes.psi_ok, leftZipperPsi_cons,
            LeftFrame.psi_f2, LeftFrame.psi_f3] at hjpsi ⊢; omega
      | split t₁ k t₂ =>
        rw [hres] at hj234 hU1 hjpsi
        have ht₁234 : Is234 (d + 1) t₁ := by
          have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1
        have ht₂234 : Is234 (d + 1) t₂ := by
          have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2
        have hrotL := bstReconfig_rotLeft hU1.ordered_dst
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩
          ⟨{k, b}, hrotL, card_pair_le_two_lr k b⟩
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_left hU2.ordered_dst
          (bstReconfig_toBT_invertLeft ht₁234 hU2.ordered_dst.1)
        have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft t₁) k t₂.toBT
          ((b, s₂.toBT) :: fs'.flatMap LeftFrame.pairs) hU3.ordered_dst
        have hplen := peelLeft_length_le ht₁234
        obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_trans ⟨U3, hU3, hU3c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ ⟨U4, hU4, hU4c⟩
        have hU' : BSTReconfig
            (encodeRightSpine subR.tree.toBT
              ((LeftFrame.f3 a b s₁ s₂ :: fs').flatMap LeftFrame.pairs))
            (invertLeft (plugLeftZipper (.node3 k b t₁ t₂ s₂) fs')) U := by
          simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, peelLeft_plugLeftZipper,
            peelLeft_leaf, peelLeft_node2, peelLeft_node3, peelLeft_node4, List.flatMap_cons,
              LeftFrame.pairs_f2, LeftFrame.pairs_f3, LeftFrame.pairs_f4, List.cons_append,
                List.nil_append, List.append_assoc, encodeRightSpine_nil,
                  encodeRightSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugLeftZipper (.node3 k b t₁ t₂ s₂) fs'⟩, 0,
          is234_plugLeftZipper ⟨ht₁234, ht₂234, hs₂234⟩ hfs', Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        rw [psi_plugLeftZipper]
        simp only [InsRes.psi_split, leftZipperPsi_cons,
          LeftFrame.psi_f3, psi] at hjpsi ⊢; omega
    | f4 a b c s₁ s₂ s₃ =>
      obtain ⟨hs₁234, hs₂234, hs₃234⟩ := hf
      simp only [List.flatMap_cons, LeftFrame.pairs_f4,
        List.cons_append, List.nil_append, encodeRightSpine_cons] at hord
      have hrot := bstReconfig_rotRight hord
      have hj := joinLeftAux_spec (d + 1 - subR.height) subR.height subR.tree a s₁
        hsubR_234 (by rwa [Nat.add_sub_cancel' (by omega)]) hrot.ordered_dst.1
      dsimp only at hj
      obtain ⟨hj234, hjrec, hjpsi⟩ := hj
      obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans
        ⟨{a, b}, hrot, card_pair_le_two_lr a b⟩ (exists_reconfig_left hrot.ordered_dst hjrec)
      cases hres : joinLeftAux (d + 1 - subR.height) subR.tree a s₁ with
      | ok t' =>
        rw [hres] at hj234 hU1 hjpsi
        have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_left hU1.ordered_dst
          (bstReconfig_toBT_invertLeft ht'234 hU1.ordered_dst.1)
        have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft t') b s₂.toBT
          ((c, s₃.toBT) :: fs'.flatMap LeftFrame.pairs) hU2.ordered_dst
        have hplen := peelLeft_length_le ht'234
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3, hU3c⟩
        have hU' : BSTReconfig
            (encodeRightSpine subR.tree.toBT
              ((LeftFrame.f4 a b c s₁ s₂ s₃ :: fs').flatMap LeftFrame.pairs))
            (invertLeft (plugLeftZipper t' (.f3 b c s₂ s₃ :: fs'))) U := by
          simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, peelLeft_plugLeftZipper,
            List.flatMap_cons, LeftFrame.pairs_f2, LeftFrame.pairs_f3, LeftFrame.pairs_f4,
              List.cons_append, List.nil_append, encodeRightSpine_nil,
                encodeRightSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugLeftZipper t' (.f3 b c s₂ s₃ :: fs')⟩, 0, ?_, Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        · have h234 := is234_plugLeftZipper (fs :=
          .f3 b c s₂ s₃ :: fs') ht'234 ⟨⟨hs₂234, hs₃234⟩, hfs'⟩
          rwa [show d + 1 + (List.length _) = d + 2 + fs'.length by simp; omega] at h234
        · rw [psi_plugLeftZipper]
          simp only [InsRes.psi_ok, leftZipperPsi_cons,
            LeftFrame.psi_f3, LeftFrame.psi_f4] at hjpsi ⊢; omega
      | split t₁ k t₂ =>
        rw [hres] at hj234 hU1 hjpsi
        have ht₁234 : Is234 (d + 1) t₁ := by
          have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1
        have ht₂234 : Is234 (d + 1) t₂ := by
          have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2
        have hrotL := bstReconfig_rotLeft hU1.ordered_dst
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩
          ⟨{k, b}, hrotL, card_pair_le_two_lr k b⟩
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_left hU2.ordered_dst
          (bstReconfig_toBT_invertLeft ht₁234 hU2.ordered_dst.1)
        have hjoin := bstReconfig_encodeRightSpine_join .nil (peelLeft t₁) k t₂.toBT
          ((b, s₂.toBT) :: (c, s₃.toBT) :: fs'.flatMap LeftFrame.pairs) hU3.ordered_dst
        have hplen := peelLeft_length_le ht₁234
        obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_trans ⟨U3, hU3, hU3c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ ⟨U4, hU4, hU4c⟩
        have hU' : BSTReconfig
            (encodeRightSpine subR.tree.toBT
              ((LeftFrame.f4 a b c s₁ s₂ s₃ :: fs').flatMap LeftFrame.pairs))
            (invertLeft (plugLeftZipper (.node4 k b c t₁ t₂ s₂ s₃) fs')) U := by
          simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, peelLeft_plugLeftZipper,
            peelLeft_leaf, peelLeft_node2, peelLeft_node3, peelLeft_node4, List.flatMap_cons,
              LeftFrame.pairs_f2, LeftFrame.pairs_f3, LeftFrame.pairs_f4, List.cons_append,
                List.nil_append, List.append_assoc, encodeRightSpine_nil,
                  encodeRightSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugLeftZipper (.node4 k b c t₁ t₂ s₂ s₃) fs'⟩, 0,
          is234_plugLeftZipper ⟨ht₁234, ht₂234, hs₂234, hs₃234⟩ hfs', Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        rw [psi_plugLeftZipper]
        simp only [InsRes.psi_split, leftZipperPsi_cons,
          LeftFrame.psi_f4, psi] at hjpsi ⊢; omega

/-- Reattach a height-`≤ d + 1` tree `subL` into a non-empty `RightFrame` zipper `f :: fs'`
starting at height `d + 1`. -/
private theorem reattachRightZipper (d : ℕ) (subL : SizedTree α) (f : RightFrame α)
    (fs' : List (RightFrame α))
    (hsubL_h : subL.height ≤ d + 1) (hsubL_234 : Is234 subL.height subL.tree)
    (hf : f.Is234 (d + 1)) (hfs' : RightZipperIs234 (d + 2) fs')
    (hord : Ordered (encodeLeftSpine subL.tree.toBT ((f :: fs').flatMap RightFrame.pairs))) :
    ∃ (r' : SizedTree α) (m : ℕ),
      Is234 r'.height r'.tree ∧
      (r'.height = d + 2 + fs'.length ∨
        (r'.height = d + 1 + fs'.length ∧ m = fs'.length)) ∧
      (∃ U : Finset α,
        BSTReconfig (encodeLeftSpine subL.tree.toBT ((f :: fs').flatMap RightFrame.pairs))
          (invertRight r'.tree) U ∧
        U.card ≤ 24 * d + 17 * m + 75) ∧
      r'.tree.psi + 3 * m ≤ subL.tree.psi + rightZipperPsi (f :: fs') + 4 * d + 12 := by
  by_cases hfull : subL.height = d + 1
  · have hsubL' : Is234 (d + 1) subL.tree := hfull ▸ hsubL_234
    have hne_pairs : (f :: fs').flatMap RightFrame.pairs ≠ [] := by
      cases f <;> simp
    rcases List.exists_cons_of_ne_nil hne_pairs with ⟨⟨s, b⟩, rest, hpeq⟩
    have hord' : Ordered (.node b (encodeLeftSpine s rest) subL.tree.toBT) := by
      simpa only [hpeq, encodeLeftSpine_nil, encodeLeftSpine_cons] using hord
    obtain ⟨U1, hU1, hU1c⟩ :=
      exists_reconfig_right hord' (bstReconfig_toBT_invertRight hsubL' hord'.2.1)
    have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight subL.tree) s b rest
      hU1.ordered_dst
    have hplen := peelRight_length_le hsubL'
    obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ hjoin
    have hU2' : BSTReconfig (encodeLeftSpine subL.tree.toBT ((f :: fs').flatMap RightFrame.pairs))
        (invertRight (plugRightZipper subL.tree (f :: fs'))) U2 := by
      simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, peelRight_plugRightZipper, hpeq,
        encodeLeftSpine_nil, encodeLeftSpine_cons] using hU2
    refine ⟨⟨d + 2 + fs'.length, plugRightZipper subL.tree (f :: fs')⟩, 0, ?_, Or.inl rfl,
      ⟨U2, hU2', by omega⟩, ?_⟩
    · have h234 := is234_plugRightZipper (fs := f :: fs') hsubL' ⟨hf, hfs'⟩
      rwa [show d + 1 + (List.length _) = d + 2 + fs'.length by simp; omega] at h234
    · rw [psi_plugRightZipper]; omega
  · have hlt : subL.height ≤ d := by omega
    cases f with
    | f2 a s₁ =>
      simp only [List.flatMap_cons, RightFrame.pairs_f2,
        List.singleton_append] at hord
      cases hrest : fs'.flatMap RightFrame.pairs with
      | nil =>
        have hfs'_nil : fs' = [] := by
          cases fs' with
          | nil => rfl
          | cons g gs => cases g <;> simp at hrest
        subst hfs'_nil
        simp only [hrest, encodeLeftSpine_nil, encodeLeftSpine_cons] at hord
        have hj := joinRightAux_spec (d + 1 - subL.height) subL.height s₁ a subL.tree
          (by rwa [Nat.add_sub_cancel' (by omega)]) hsubL_234 hord
        dsimp only at hj
        obtain ⟨hj234, ⟨Uj, hUj, hUjc⟩, hjpsi⟩ := hj
        cases hres : joinRightAux (d + 1 - subL.height) s₁ a subL.tree with
        | ok t' =>
          rw [hres] at hj234 hUj hjpsi
          have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
          obtain ⟨Ui, hUi, hUic⟩ := bstReconfig_toBT_invertRight ht'234 hUj.ordered_dst
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨Uj, hUj, hUjc⟩ ⟨Ui, hUi, hUic⟩
          refine ⟨⟨d + 1, t'⟩, 0, ht'234, Or.inr ⟨rfl, rfl⟩,
            ⟨U, by simpa using hU, by omega⟩, ?_⟩
          simp only [InsRes.psi_ok, rightZipperPsi_nil, rightZipperPsi_cons,
            RightFrame.psi_f2] at hjpsi ⊢; omega
        | split t₁ k t₂ =>
          rw [hres] at hj234 hUj hjpsi
          have ht234 : Is234 (d + 2) (.node2 k t₁ t₂) :=
            ⟨by have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1,
             by have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2⟩
          obtain ⟨Ui, hUi, hUic⟩ := bstReconfig_toBT_invertRight ht234 hUj.ordered_dst
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨Uj, hUj, hUjc⟩ ⟨Ui, hUi, hUic⟩
          refine ⟨⟨d + 2, .node2 k t₁ t₂⟩, 0, ht234, Or.inl rfl,
            ⟨U, by simpa using hU, by omega⟩, ?_⟩
          simp only [InsRes.psi_split, rightZipperPsi_nil, rightZipperPsi_cons,
            RightFrame.psi_f2, psi] at hjpsi ⊢; omega
      | cons hd tl =>
        rcases hd with ⟨s₂, b⟩
        rw [hrest] at hord
        simp only [encodeLeftSpine_cons] at hord
        have hrot := bstReconfig_rotLeft hord
        have hj := joinRightAux_spec (d + 1 - subL.height) subL.height s₁ a subL.tree
          (by rwa [Nat.add_sub_cancel' (by omega)]) hsubL_234 hrot.ordered_dst.2.1
        dsimp only at hj
        obtain ⟨hj234, hjrec, hjpsi⟩ := hj
        obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans
          ⟨{b, a}, hrot, card_pair_le_two_lr b a⟩
          (exists_reconfig_right hrot.ordered_dst hjrec)
        cases hres : joinRightAux (d + 1 - subL.height) s₁ a subL.tree with
        | ok t' =>
          rw [hres] at hj234 hU1 hjpsi
          have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
          have hord_uf : Ordered (encodeLeftSpine t'.toBT (fs'.flatMap RightFrame.pairs)) := by
            simpa only [hrest, encodeLeftSpine_nil, encodeLeftSpine_cons, InsRes.toBT_ok,
              InsRes.toBT_split] using hU1.ordered_dst
          have huf := fixRightUnderflow_toInvert (d + 1) t' fs' ht'234 hfs' hord_uf
          dsimp only at huf
          obtain ⟨huf_val, ⟨U2, hU2, hU2c⟩, huf_psi⟩ := huf
          have hU2' : BSTReconfig (.node b (encodeLeftSpine s₂ tl) t'.toBT)
              (invertRight (fixRightUnderflow t' fs').toTree) U2 := by
            simpa only [hrest, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU2
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U2, hU2', hU2c⟩
          have hU' : BSTReconfig
              (encodeLeftSpine subL.tree.toBT
                ((RightFrame.f2 a s₁ :: fs').flatMap RightFrame.pairs))
              (invertRight (fixRightUnderflow t' fs').toTree) U := by
            simpa only [List.flatMap_cons, RightFrame.pairs_f2, RightFrame.pairs_f3,
              RightFrame.pairs_f4, List.singleton_append, hrest, encodeLeftSpine_nil,
                encodeLeftSpine_cons] using hU
          cases hufcall : fixRightUnderflow t' fs' with
          | done td fsd m =>
            rw [hufcall] at huf_val hU' hUc huf_psi
            simp only [RightFixRes.steps_done, RightFixRes.toTree_done] at huf_val hU' hUc huf_psi
            refine ⟨⟨d + 2 + fs'.length, plugRightZipper td fsd⟩, m, huf_val, Or.inl rfl,
              ⟨U, hU', by omega⟩, ?_⟩
            simp only [InsRes.psi_ok, rightZipperPsi_cons,
              RightFrame.psi_f2] at hjpsi huf_psi ⊢; omega
          | short td m =>
            rw [hufcall] at huf_val hU' hUc huf_psi
            simp only [RightFixRes.steps_short,
              RightFixRes.toTree_short] at huf_val hU' hUc huf_psi
            refine ⟨⟨d + 1 + fs'.length, td⟩, m, huf_val.1, Or.inr ⟨rfl, huf_val.2⟩,
              ⟨U, hU', by omega⟩, ?_⟩
            simp only [InsRes.psi_ok, rightZipperPsi_cons,
              RightFrame.psi_f2] at hjpsi huf_psi ⊢; omega
        | split t₁ k t₂ =>
          rw [hres] at hj234 hU1 hjpsi
          have ht234 : Is234 (d + 2) (.node2 k t₁ t₂) :=
            ⟨by have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1,
             by have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2⟩
          obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_right hU1.ordered_dst
            (bstReconfig_toBT_invertRight ht234 hU1.ordered_dst.2.1)
          have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight (.node2 k t₁ t₂)) s₂ b tl
            hU2.ordered_dst
          have hplen := peelRight_length_le ht234
          obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
          obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3, hU3c⟩
          have hU' : BSTReconfig
              (encodeLeftSpine subL.tree.toBT
                ((RightFrame.f2 a s₁ :: fs').flatMap RightFrame.pairs))
              (invertRight (plugRightZipper (.node2 k t₁ t₂) fs')) U := by
            simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, peelRight_plugRightZipper,
              List.flatMap_cons, RightFrame.pairs_f2, RightFrame.pairs_f3, RightFrame.pairs_f4,
                List.singleton_append, hrest, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU
          refine ⟨⟨d + 2 + fs'.length, plugRightZipper (.node2 k t₁ t₂) fs'⟩, 0,
            is234_plugRightZipper ht234 hfs', Or.inl rfl, ⟨U, hU', by omega⟩, ?_⟩
          rw [psi_plugRightZipper]
          simp only [InsRes.psi_split, rightZipperPsi_cons,
            RightFrame.psi_f2, psi] at hjpsi ⊢; omega
    | f3 a b l₁ s₁ =>
      obtain ⟨hl₁234, hs₁234⟩ := hf
      simp only [List.flatMap_cons, RightFrame.pairs_f3,
        List.cons_append, List.nil_append, encodeLeftSpine_cons] at hord
      have hrot := bstReconfig_rotLeft hord
      have hj := joinRightAux_spec (d + 1 - subL.height) subL.height s₁ b subL.tree
        (by rwa [Nat.add_sub_cancel' (by omega)]) hsubL_234 hrot.ordered_dst.2.1
      dsimp only at hj
      obtain ⟨hj234, hjrec, hjpsi⟩ := hj
      obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans
        ⟨{a, b}, hrot, card_pair_le_two_lr a b⟩ (exists_reconfig_right hrot.ordered_dst hjrec)
      cases hres : joinRightAux (d + 1 - subL.height) s₁ b subL.tree with
      | ok t' =>
        rw [hres] at hj234 hU1 hjpsi
        have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_right hU1.ordered_dst
          (bstReconfig_toBT_invertRight ht'234 hU1.ordered_dst.2.1)
        have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight t') l₁.toBT a
          (fs'.flatMap RightFrame.pairs) hU2.ordered_dst
        have hplen := peelRight_length_le ht'234
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3, hU3c⟩
        have hU' : BSTReconfig
            (encodeLeftSpine subL.tree.toBT
              ((RightFrame.f3 a b l₁ s₁ :: fs').flatMap RightFrame.pairs))
            (invertRight (plugRightZipper t' (.f2 a l₁ :: fs'))) U := by
          simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, peelRight_plugRightZipper,
            List.flatMap_cons, RightFrame.pairs_f2, RightFrame.pairs_f3, RightFrame.pairs_f4,
              List.cons_append, List.nil_append, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugRightZipper t' (.f2 a l₁ :: fs')⟩, 0, ?_, Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        · have h234 := is234_plugRightZipper (fs := .f2 a l₁ :: fs') ht'234 ⟨hl₁234, hfs'⟩
          rwa [show d + 1 + (List.length _) = d + 2 + fs'.length by simp; omega] at h234
        · rw [psi_plugRightZipper]
          simp only [InsRes.psi_ok, rightZipperPsi_cons,
            RightFrame.psi_f2, RightFrame.psi_f3] at hjpsi ⊢; omega
      | split t₁ k t₂ =>
        rw [hres] at hj234 hU1 hjpsi
        have ht₁234 : Is234 (d + 1) t₁ := by
          have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1
        have ht₂234 : Is234 (d + 1) t₂ := by
          have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2
        have hrotR := bstReconfig_rotRight hU1.ordered_dst
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩
          ⟨{a, k}, hrotR, card_pair_le_two_lr a k⟩
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_right hU2.ordered_dst
          (bstReconfig_toBT_invertRight ht₂234 hU2.ordered_dst.2.1)
        have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight t₂) t₁.toBT k
          ((l₁.toBT, a) :: fs'.flatMap RightFrame.pairs) hU3.ordered_dst
        have hplen := peelRight_length_le ht₂234
        obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_trans ⟨U3, hU3, hU3c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ ⟨U4, hU4, hU4c⟩
        have hU' : BSTReconfig
            (encodeLeftSpine subL.tree.toBT
              ((RightFrame.f3 a b l₁ s₁ :: fs').flatMap RightFrame.pairs))
            (invertRight (plugRightZipper (.node3 a k l₁ t₁ t₂) fs')) U := by
          simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, peelRight_plugRightZipper,
            peelRight_leaf, peelRight_node2, peelRight_node3, peelRight_node4, List.flatMap_cons,
              RightFrame.pairs_f2, RightFrame.pairs_f3, RightFrame.pairs_f4, List.cons_append,
                List.nil_append, List.append_assoc, encodeLeftSpine_nil,
                  encodeLeftSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugRightZipper (.node3 a k l₁ t₁ t₂) fs'⟩, 0,
          is234_plugRightZipper ⟨hl₁234, ht₁234, ht₂234⟩ hfs', Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        rw [psi_plugRightZipper]
        simp only [InsRes.psi_split, rightZipperPsi_cons,
          RightFrame.psi_f3, psi] at hjpsi ⊢; omega
    | f4 a b c l₁ m₁ s₁ =>
      obtain ⟨hl₁234, hm₁234, hs₁234⟩ := hf
      simp only [List.flatMap_cons, RightFrame.pairs_f4,
        List.cons_append, List.nil_append, encodeLeftSpine_cons] at hord
      have hrot := bstReconfig_rotLeft hord
      have hj := joinRightAux_spec (d + 1 - subL.height) subL.height s₁ c subL.tree
        (by rwa [Nat.add_sub_cancel' (by omega)]) hsubL_234 hrot.ordered_dst.2.1
      dsimp only at hj
      obtain ⟨hj234, hjrec, hjpsi⟩ := hj
      obtain ⟨U1, hU1, hU1c⟩ := exists_reconfig_trans
        ⟨{b, c}, hrot, card_pair_le_two_lr b c⟩ (exists_reconfig_right hrot.ordered_dst hjrec)
      cases hres : joinRightAux (d + 1 - subL.height) s₁ c subL.tree with
      | ok t' =>
        rw [hres] at hj234 hU1 hjpsi
        have ht'234 : Is234 (d + 1) t' := by rwa [Nat.add_sub_cancel' (by omega)] at hj234
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_right hU1.ordered_dst
          (bstReconfig_toBT_invertRight ht'234 hU1.ordered_dst.2.1)
        have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight t') m₁.toBT b
          ((l₁.toBT, a) :: fs'.flatMap RightFrame.pairs) hU2.ordered_dst
        have hplen := peelRight_length_le ht'234
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩ ⟨U3, hU3, hU3c⟩
        have hU' : BSTReconfig
            (encodeLeftSpine subL.tree.toBT
              ((RightFrame.f4 a b c l₁ m₁ s₁ :: fs').flatMap RightFrame.pairs))
            (invertRight (plugRightZipper t' (.f3 a b l₁ m₁ :: fs'))) U := by
          simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, peelRight_plugRightZipper,
            List.flatMap_cons, RightFrame.pairs_f2, RightFrame.pairs_f3, RightFrame.pairs_f4,
              List.cons_append, List.nil_append, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugRightZipper t' (.f3 a b l₁ m₁ :: fs')⟩, 0, ?_, Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        · have h234 := is234_plugRightZipper (fs :=
          .f3 a b l₁ m₁ :: fs') ht'234 ⟨⟨hl₁234, hm₁234⟩, hfs'⟩
          rwa [show d + 1 + (List.length _) = d + 2 + fs'.length by simp; omega] at h234
        · rw [psi_plugRightZipper]
          simp only [InsRes.psi_ok, rightZipperPsi_cons,
            RightFrame.psi_f3, RightFrame.psi_f4] at hjpsi ⊢; omega
      | split t₁ k t₂ =>
        rw [hres] at hj234 hU1 hjpsi
        have ht₁234 : Is234 (d + 1) t₁ := by
          have h1 := hj234.1; rwa [Nat.add_sub_cancel' (by omega)] at h1
        have ht₂234 : Is234 (d + 1) t₂ := by
          have h2 := hj234.2; rwa [Nat.add_sub_cancel' (by omega)] at h2
        have hrotR := bstReconfig_rotRight hU1.ordered_dst
        obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩
          ⟨{b, k}, hrotR, card_pair_le_two_lr b k⟩
        obtain ⟨U3, hU3, hU3c⟩ := exists_reconfig_right hU2.ordered_dst
          (bstReconfig_toBT_invertRight ht₂234 hU2.ordered_dst.2.1)
        have hjoin := bstReconfig_encodeLeftSpine_join .nil (peelRight t₂) t₁.toBT k
          ((m₁.toBT, b) :: (l₁.toBT, a) :: fs'.flatMap RightFrame.pairs) hU3.ordered_dst
        have hplen := peelRight_length_le ht₂234
        obtain ⟨U4, hU4, hU4c⟩ := exists_reconfig_trans ⟨U3, hU3, hU3c⟩ hjoin
        obtain ⟨U, hU, hUc⟩ := exists_reconfig_trans ⟨U2, hU2, hU2c⟩ ⟨U4, hU4, hU4c⟩
        have hU' : BSTReconfig
            (encodeLeftSpine subL.tree.toBT
              ((RightFrame.f4 a b c l₁ m₁ s₁ :: fs').flatMap RightFrame.pairs))
            (invertRight (plugRightZipper (.node4 a b k l₁ m₁ t₁ t₂) fs')) U := by
          simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, peelRight_plugRightZipper,
            peelRight_leaf, peelRight_node2, peelRight_node3, peelRight_node4, List.flatMap_cons,
              RightFrame.pairs_f2, RightFrame.pairs_f3, RightFrame.pairs_f4, List.cons_append,
                List.nil_append, List.append_assoc, encodeLeftSpine_nil,
                  encodeLeftSpine_cons] using hU
        refine ⟨⟨d + 2 + fs'.length, plugRightZipper (.node4 a b k l₁ m₁ t₁ t₂) fs'⟩, 0,
          is234_plugRightZipper ⟨hl₁234, hm₁234, ht₁234, ht₂234⟩ hfs', Or.inl rfl,
          ⟨U, hU', by omega⟩, ?_⟩
        rw [psi_plugRightZipper]
        simp only [InsRes.psi_split, rightZipperPsi_cons,
          RightFrame.psi_f4, psi] at hjpsi ⊢; omega

/-- Spine-localized split of `invertLeft l` when `x` lies in `leftmostChild l`. -/
public theorem splitInvertLeft_spec (h : ℕ) (l : Tree234 α) (x : α)
    (hl : Is234 (h + 1) l) (hord : Ordered l.toBT)
    (hx0 : x ∈ elements (leftmostChild l).toBT) :
    ∃ (tL l' : SizedTree α) (d m : ℕ),
      d ≤ h ∧
      Is234 tL.height tL.tree ∧
      Is234 l'.height l'.tree ∧
      d ≤ Nat.log 2 (tL.tree.size + 1) ∧
      (l'.height = h + 1 ∨ (l'.height = h ∧ h + 1 = d + m + 2)) ∧
      (∃ U : Finset α, x ∈ U ∧
        BSTReconfig (invertLeft l) (.node x tL.tree.toFingerBT (invertLeft l'.tree)) U ∧
        U.card ≤ 100 * d + 14 * m + 160) ∧
      tL.tree.psi + l'.tree.psi + 3 * m ≤ l.psi + 26 * d + 40 := by
  have hx : x ∈ elements l.toBT := by
    cases l with
    | leaf => simp [Is234] at hl
    | node2 _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inl hx0))
    | node3 _ _ _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inl hx0))
    | node4 _ _ _ _ _ _ _ =>
      exact mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl hx0)))))
  obtain ⟨d, sub, fs, hplug, hlen, hsub234, hfs234, hsub_ord, hxsub, hnot0⟩ :=
    exists_leftSpine_decomp (h + 1) l x hl hord hx
  cases hfs_eq : fs with
  | nil =>
    rw [hfs_eq, plugLeftZipper_nil] at hplug
    subst hplug
    exact absurd hx0 hnot0
  | cons f fs' =>
    subst hfs_eq
    have hinv_ord : Ordered (invertLeft l) := (ordered_and_elements_invertLeft hord).1
    have hpeel_eq : peelLeft l = peelLeft sub ++ (f :: fs').flatMap LeftFrame.pairs := by
      rw [← hplug, peelLeft_plugLeftZipper]
    have hne_pairs : (f :: fs').flatMap LeftFrame.pairs ≠ [] := by
      cases f <;> simp
    rcases List.exists_cons_of_ne_nil hne_pairs with ⟨⟨a, s⟩, rest, hpeq⟩
    have hord_split :
        Ordered (encodeRightSpine .nil (peelLeft sub ++ (a, s) :: rest)) := by
      simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, hpeel_eq, hpeq] using hinv_ord
    obtain ⟨U1, hU1, hU1c⟩ :=
      bstReconfig_encodeRightSpine_split .nil (peelLeft sub) a s rest hord_split
    have hplen := peelLeft_length_le hsub234
    have hsub_toBT := bstReconfig_invertLeft_toBT hsub234 hsub_ord
    obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩
      (exists_reconfig_left hU1.ordered_dst hsub_toBT)
    have hsp := split234_spec (d + 1) sub x hsub234 hsub_ord hxsub
    dsimp only at hsp
    set p := split234 (d + 1) sub x
    obtain ⟨hp1h, hp2h, hp1_234, hp2_234, hsp_rec, hsp_psi⟩ := hsp
    obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_left hU2.ordered_dst hsp_rec
    have hrot := bstReconfig_rotLeft hU3.ordered_dst
    obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
      ⟨{x, a}, hrot, card_pair_le_two_lr x a⟩
    obtain ⟨U5, hx5, hU5, hU5c⟩ := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
      (exists_reconfig_left hU4.ordered_dst (bstReconfig_toBT_toFingerBT hp1_234 hU4.ordered_dst.1))
    have hord_reatt : Ordered (encodeRightSpine p.2.tree.toBT ((f :: fs').flatMap LeftFrame.pairs))
      := by
      simpa only [hpeq, encodeRightSpine_nil, encodeRightSpine_cons] using hU5.ordered_dst.2.1
    obtain ⟨l', m, hl'234, hl'h, ⟨U6, hU6, hU6c⟩, hl'psi⟩ :=
      reattachLeftZipper d p.2 f fs' hp2h hp2_234 hfs234.1 hfs234.2 hord_reatt
    have hU6' : BSTReconfig (.node a p.2.tree.toBT (encodeRightSpine s rest))
        (invertLeft l'.tree) U6 := by
      simpa only [hpeq, encodeRightSpine_nil, encodeRightSpine_cons] using hU6
    obtain ⟨U7, hx7, hU7, hU7c⟩ := exists_reconfig_mem_trans ⟨U5, hx5, hU5, hU5c⟩
      (exists_reconfig_right hU5.ordered_dst ⟨U6, hU6', hU6c⟩)
    let U_all := U2 ∪ U7
    have hU_all := hU2.trans hU7
    have hU_all_c : U_all.card ≤ U2.card + U7.card := Finset.card_union_le U2 U7
    have hx_all : x ∈ U_all := Finset.mem_union_right U2 hx7
    have hU_all' : BSTReconfig (invertLeft l)
        (.node x p.1.tree.toFingerBT (invertLeft l'.tree)) U_all := by
      simpa only [invertLeft_eq_encodeRightSpine, invertLeft_leaf, hpeel_eq, hpeq] using hU_all
    have hd_log : d ≤ Nat.log 2 (p.1.tree.size + 1) := by
      have hsub0_234 : Is234 d (leftmostChild sub) := is234_leftmostChild hsub234
      have hsub0_ord : Ordered (leftmostChild sub).toBT := by
        cases sub with
        | leaf => simp [Is234] at hsub234
        | node2 _ _ _ => exact hsub_ord.1
        | node3 _ _ _ _ _ => exact hsub_ord.1
        | node4 _ _ _ _ _ _ _ => exact hsub_ord.1.1
      obtain ⟨_, _, hsp_rec', _⟩ := hsp_rec
      have helL := (elements_split_of_reconfig hsp_rec').1
      have hsub_el : elements (leftmostChild sub).toBT ⊆ elements p.1.tree.toBT := by
        rw [helL]
        intro u hu
        refine Finset.mem_filter.mpr ⟨?_, lt_of_mem_leftmostChild hsub_ord hxsub hnot0 u hu⟩
        cases sub with
        | leaf => simp [Is234] at hsub234
        | node2 _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inl hu))
        | node3 _ _ _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inl hu))
        | node4 _ _ _ _ _ _ _ =>
          exact mem_elements_node.mpr (Or.inr (Or.inl (mem_elements_node.mpr (Or.inr (Or.inl hu)))))
      have hcard_le : (leftmostChild sub).size ≤ p.1.tree.size := by
        rw [← card_elements_toBT hsub0_ord, ← card_elements_toBT hsp_rec'.ordered_dst.1]
        exact Finset.card_le_card hsub_el
      exact (height_le_log hsub0_234).trans (Nat.log_mono_right (by omega))
    have hpsi_plug : l.psi = sub.psi + leftZipperPsi (f :: fs') := by
      rw [← hplug, psi_plugLeftZipper]
    refine ⟨p.1, l', d, m, by simp only [List.length_cons] at hlen; omega,
      hp1_234, hl'234, hd_log, ?_, ⟨U_all, hx_all, hU_all', by omega⟩, by omega⟩
    simp only [List.length_cons] at hlen
    rcases hl'h with h1 | ⟨h2, hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩

/-- Spine-localized split of `invertRight r` when `x` lies in `rightmostChild r`. -/
public theorem splitInvertRight_spec (h : ℕ) (r : Tree234 α) (x : α)
    (hr : Is234 (h + 1) r) (hord : Ordered r.toBT)
    (hx0 : x ∈ elements (rightmostChild r).toBT) :
    ∃ (r' tR : SizedTree α) (d m : ℕ),
      d ≤ h ∧
      Is234 r'.height r'.tree ∧
      Is234 tR.height tR.tree ∧
      d ≤ Nat.log 2 (tR.tree.size + 1) ∧
      (r'.height = h + 1 ∨ (r'.height = h ∧ h + 1 = d + m + 2)) ∧
      (∃ U : Finset α, x ∈ U ∧
        BSTReconfig (invertRight r) (.node x (invertRight r'.tree) tR.tree.toFingerBT) U ∧
        U.card ≤ 100 * d + 17 * m + 165) ∧
      r'.tree.psi + tR.tree.psi + 3 * m ≤ r.psi + 26 * d + 40 := by
  have hx : x ∈ elements r.toBT := by
    cases r with
    | leaf => simp [Is234] at hr
    | node2 _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inr hx0))
    | node3 _ _ _ _ _ =>
      exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hx0)))))
    | node4 _ _ _ _ _ _ _ =>
      exact mem_elements_node.mpr (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hx0)))))
  obtain ⟨d, sub, fs, hplug, hlen, hsub234, hfs234, hsub_ord, hxsub, hnot0⟩ :=
    exists_rightSpine_decomp (h + 1) r x hr hord hx
  cases hfs_eq : fs with
  | nil =>
    rw [hfs_eq, plugRightZipper_nil] at hplug
    subst hplug
    exact absurd hx0 hnot0
  | cons f fs' =>
    subst hfs_eq
    have hinv_ord : Ordered (invertRight r) := (ordered_and_elements_invertRight hord).1
    have hpeel_eq : peelRight r = peelRight sub ++ (f :: fs').flatMap RightFrame.pairs := by
      rw [← hplug, peelRight_plugRightZipper]
    have hne_pairs : (f :: fs').flatMap RightFrame.pairs ≠ [] := by
      cases f <;> simp
    rcases List.exists_cons_of_ne_nil hne_pairs with ⟨⟨s, a⟩, rest, hpeq⟩
    have hord_split :
        Ordered (encodeLeftSpine .nil (peelRight sub ++ (s, a) :: rest)) := by
      simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, hpeel_eq, hpeq] using hinv_ord
    obtain ⟨U1, hU1, hU1c⟩ :=
      bstReconfig_encodeLeftSpine_split .nil (peelRight sub) s a rest hord_split
    have hplen := peelRight_length_le hsub234
    have hsub_toBT := bstReconfig_invertRight_toBT hsub234 hsub_ord
    obtain ⟨U2, hU2, hU2c⟩ := exists_reconfig_trans ⟨U1, hU1, hU1c⟩
      (exists_reconfig_right hU1.ordered_dst hsub_toBT)
    have hsp := split234_spec (d + 1) sub x hsub234 hsub_ord hxsub
    dsimp only at hsp
    set p := split234 (d + 1) sub x
    obtain ⟨hp1h, hp2h, hp1_234, hp2_234, hsp_rec, hsp_psi⟩ := hsp
    obtain ⟨U3, hx3, hU3, hU3c⟩ := exists_reconfig_mem_right hU2.ordered_dst hsp_rec
    have hrot := bstReconfig_rotRight hU3.ordered_dst
    obtain ⟨U4, hx4, hU4, hU4c⟩ := exists_reconfig_mem_trans ⟨U3, hx3, hU3, hU3c⟩
      ⟨{a, x}, hrot, card_pair_le_two_lr a x⟩
    obtain ⟨U5, hx5, hU5, hU5c⟩ := exists_reconfig_mem_trans ⟨U4, hx4, hU4, hU4c⟩
      (exists_reconfig_right hU4.ordered_dst
        (bstReconfig_toBT_toFingerBT hp2_234 hU4.ordered_dst.2.1))
    have hord_reatt :
        Ordered (encodeLeftSpine p.1.tree.toBT ((f :: fs').flatMap RightFrame.pairs)) := by
      simpa only [hpeq, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU5.ordered_dst.1
    obtain ⟨r', m, hr'234, hr'h, ⟨U6, hU6, hU6c⟩, hr'psi⟩ :=
      reattachRightZipper d p.1 f fs' hp1h hp1_234 hfs234.1 hfs234.2 hord_reatt
    have hU6' : BSTReconfig (.node a (encodeLeftSpine s rest) p.1.tree.toBT)
        (invertRight r'.tree) U6 := by
      simpa only [hpeq, encodeLeftSpine_nil, encodeLeftSpine_cons] using hU6
    obtain ⟨U7, hx7, hU7, hU7c⟩ := exists_reconfig_mem_trans ⟨U5, hx5, hU5, hU5c⟩
      (exists_reconfig_left hU5.ordered_dst ⟨U6, hU6', hU6c⟩)
    let U_all := U2 ∪ U7
    have hU_all := hU2.trans hU7
    have hU_all_c : U_all.card ≤ U2.card + U7.card := Finset.card_union_le U2 U7
    have hx_all : x ∈ U_all := Finset.mem_union_right U2 hx7
    have hU_all' : BSTReconfig (invertRight r)
        (.node x (invertRight r'.tree) p.2.tree.toFingerBT) U_all := by
      simpa only [invertRight_eq_encodeLeftSpine, invertRight_leaf, hpeel_eq, hpeq] using hU_all
    have hd_log : d ≤ Nat.log 2 (p.2.tree.size + 1) := by
      have hsub0_234 : Is234 d (rightmostChild sub) := is234_rightmostChild hsub234
      have hsub0_ord : Ordered (rightmostChild sub).toBT := by
        cases sub with
        | leaf => simp [Is234] at hsub234
        | node2 _ _ _ => exact hsub_ord.2.1
        | node3 _ _ _ _ _ => exact hsub_ord.2.1.2.1
        | node4 _ _ _ _ _ _ _ => exact hsub_ord.2.1.2.1
      obtain ⟨_, _, hsp_rec', _⟩ := hsp_rec
      have helR := (elements_split_of_reconfig hsp_rec').2
      have hsub_el : elements (rightmostChild sub).toBT ⊆ elements p.2.tree.toBT := by
        rw [helR]
        intro u hu
        refine Finset.mem_filter.mpr ⟨?_, gt_of_mem_rightmostChild hsub_ord hxsub hnot0 u hu⟩
        cases sub with
        | leaf => simp [Is234] at hsub234
        | node2 _ _ _ => exact mem_elements_node.mpr (Or.inr (Or.inr hu))
        | node3 _ _ _ _ _ =>
          exact mem_elements_node.mpr
            (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hu)))))
        | node4 _ _ _ _ _ _ _ =>
          exact mem_elements_node.mpr
            (Or.inr (Or.inr (mem_elements_node.mpr (Or.inr (Or.inr hu)))))
      have hcard_le : (rightmostChild sub).size ≤ p.2.tree.size := by
        rw [← card_elements_toBT hsub0_ord, ← card_elements_toBT hsp_rec'.ordered_dst.2.1]
        exact Finset.card_le_card hsub_el
      exact (height_le_log hsub0_234).trans (Nat.log_mono_right (by omega))
    have hpsi_plug : r.psi = sub.psi + rightZipperPsi (f :: fs') := by
      rw [← hplug, psi_plugRightZipper]
    refine ⟨r', p.2, d, m, by simp only [List.length_cons] at hlen; omega,
      hr'234, hp2_234, hd_log, ?_, ⟨U_all, hx_all, hU_all', by omega⟩, by omega⟩
    simp only [List.length_cons] at hlen
    rcases hr'h with h1 | ⟨h2, hm⟩
    · exact Or.inl (by omega)
    · exact Or.inr ⟨by omega, by omega⟩

end SpineLocalizedSplit

end Tree234

end Papers.arxiv_2407_03666

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.ParityGames
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.Nodup

/-!
# Safra Trees, Invariants, and Computable Enumeration

This module defines nondeterministic Büchi word automata (`NBA`), deterministic Muller word
automata (`DMA`), raw and valid Safra trees (`RawTree`, `SafraState`), and equips `SafraState n`
with computable `DecidableEq`, `Fintype`, and an explicit equivalence `safraStateEquivFin` to
`Fin (safraStateCount n)` via preorder serialization.

## Main definitions

- `NBA`, `NBA.IsRun`, `NBA.Accepts`: nondeterministic Büchi word automata over `Fin n`.
- `DMA`, `DMA.run`, `DMA.Accepts`: deterministic Muller word automata over `Q`.
- `RawTree`, `SafraState`: raw and valid Safra trees with names in `Fin (2 * n)` and labels in
  `Finset (Fin n)`.
- `instFintypeSafraState`, `safraStateCount`, `safraStateEquivFin`: computable finite enumeration
  of `SafraState n`.
-/

public section

namespace Papers.arxiv_2401_06596

/-! ### Nondeterministic Büchi and deterministic Muller word automata -/

/-- A nondeterministic Büchi word automaton over alphabet `A` with `n` states `Fin n`. -/
structure NBA (A : Type*) (n : ℕ) where
  /-- Set of initial states. -/
  init : Finset (Fin n)
  /-- Nondeterministic transition function returning the finite set of next states. -/
  step : Fin n → A → Finset (Fin n)
  /-- Accepting state predicate. -/
  acc : Fin n → Bool

/-- An infinite sequence `ρ : ℕ → Fin n` is a valid run of `B` on infinite word `w : ℕ → A`. -/
@[expose] def NBA.IsRun {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A) (ρ : ℕ → Fin n) : Prop :=
  ρ 0 ∈ B.init ∧ ∀ k, ρ (k + 1) ∈ B.step (ρ k) (w k)

/-- `B` accepts infinite word `w` iff there is a run visiting accepting states infinitely often. -/
@[expose] def NBA.Accepts {A : Type*} {n : ℕ} (B : NBA A n) (w : ℕ → A) : Prop :=
  ∃ ρ : ℕ → Fin n, B.IsRun w ρ ∧ OccursInfOften (fun k => B.acc (ρ k)) true

/-- A deterministic Muller word automaton over alphabet `A` with state type `Q`. -/
structure DMA (A : Type*) (Q : Type*) where
  /-- Initial state. -/
  init : Q
  /-- Deterministic transition function. -/
  step : Q → A → Q
  /-- Computable acceptance predicate on the set of infinitely-visited states. -/
  acceptsSet : Finset Q → Bool

/-- The unique infinite run of a deterministic Muller automaton `M` on `w : ℕ → A`. -/
@[expose] def DMA.run {A Q : Type*} (M : DMA A Q) (w : ℕ → A) : ℕ → Q
  | 0 => M.init
  | k + 1 => M.step (M.run w k) (w k)

/-- Zero-step equation for `DMA.run`. -/
@[simp] theorem DMA.run_zero {A Q : Type*} (M : DMA A Q) (w : ℕ → A) :
    M.run w 0 = M.init :=
  rfl

/-- Successor-step equation for `DMA.run`. -/
@[simp] theorem DMA.run_succ {A Q : Type*} (M : DMA A Q) (w : ℕ → A) (k : ℕ) :
    M.run w (k + 1) = M.step (M.run w k) (w k) :=
  rfl

/-- `M` accepts `w` iff the finite set of states occurring infinitely often along `M.run w`
satisfies `M.acceptsSet`. -/
@[expose] def DMA.Accepts {A Q : Type*} (M : DMA A Q) (w : ℕ → A) : Prop :=
  ∃ S : Finset Q, (∀ q, q ∈ S ↔ OccursInfOften (M.run w) q) ∧ M.acceptsSet S = true

/-! ### Raw Safra trees, invariants, and lookup -/

/-- Unconstrained ordered tree of subsets of `Fin n` labeled by names in `Fin (2 * n)` and a
green flag, used as the carrier of Safra states. -/
inductive RawTree (n : ℕ) where
  | mk (name : Fin (2 * n)) (label : Finset (Fin n)) (green : Bool)
      (children : List (RawTree n))

/-- Structural induction principle for `RawTree n`. -/
theorem RawTree.ind {n : ℕ} {motive : RawTree n → Prop}
    (h : ∀ name label green children,
      (∀ c ∈ children, motive c) → motive (.mk name label green children)) :
    ∀ t : RawTree n, motive t := by
  intro t
  match t with
  | .mk name label green children =>
    apply h
    intro c hc
    have : sizeOf c < sizeOf (RawTree.mk name label green children) := by
      have h1 : sizeOf c < sizeOf children := List.sizeOf_lt_of_mem hc
      simp only [RawTree.mk.sizeOf_spec]
      omega
    exact RawTree.ind h c
termination_by t => sizeOf t

mutual
  private def rawTreeBeq {n : ℕ} : RawTree n → RawTree n → Bool
    | .mk n₁ l₁ g₁ cs₁, .mk n₂ l₂ g₂ cs₂ =>
        decide (n₁ = n₂) && decide (l₁ = l₂) && (g₁ == g₂) && rawTreeBeqList cs₁ cs₂

  private def rawTreeBeqList {n : ℕ} : List (RawTree n) → List (RawTree n) → Bool
    | [], [] => true
    | x :: xs, y :: ys => rawTreeBeq x y && rawTreeBeqList xs ys
    | _, _ => false
end

private theorem rawTreeBeq_eq_true_iff {n : ℕ} (t₁ t₂ : RawTree n) :
    rawTreeBeq t₁ t₂ = true ↔ t₁ = t₂ := by
  induction t₁ using RawTree.ind generalizing t₂ with
  | h n₁ l₁ g₁ cs₁ ih =>
    cases t₂ with
    | mk n₂ l₂ g₂ cs₂ =>
      have hlist : ∀ (xs ys : List (RawTree n)),
          (∀ x ∈ xs, ∀ y, rawTreeBeq x y = true ↔ x = y) →
          (rawTreeBeqList xs ys = true ↔ xs = ys) := by
        intro xs
        induction xs with
        | nil =>
          intro ys _
          cases ys <;> simp [rawTreeBeqList]
        | cons x xs ihxs =>
          intro ys hxy
          cases ys with
          | nil => simp [rawTreeBeqList]
          | cons y ys =>
            simp only [rawTreeBeqList, Bool.and_eq_true, List.cons.injEq]
            exact and_congr (hxy x (by simp) y) (ihxs ys fun a ha => hxy a (by simp [ha]))
      simp only [rawTreeBeq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, RawTree.mk.injEq]
      rw [hlist cs₁ cs₂ ih]
      tauto

/-- Computable decidable equality helper on `RawTree n`. -/
def decEqRawTree (n : ℕ) : DecidableEq (RawTree n) :=
  fun t₁ t₂ => decidable_of_iff (rawTreeBeq t₁ t₂ = true) (rawTreeBeq_eq_true_iff t₁ t₂)

/-- Computable decidable equality on `RawTree n`. -/
instance instDecidableEqRawTree (n : ℕ) : DecidableEq (RawTree n) :=
  decEqRawTree n

/-- Root name of a `RawTree`. -/
@[expose] def RawTree.name {n : ℕ} : RawTree n → Fin (2 * n)
  | .mk nm _ _ _ => nm

/-- Projection equation for `RawTree.name`. -/
@[simp] theorem RawTree.name_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) : (RawTree.mk nm lbl g cs).name = nm :=
  rfl

/-- Root label of a `RawTree`. -/
@[expose] def RawTree.label {n : ℕ} : RawTree n → Finset (Fin n)
  | .mk _ lbl _ _ => lbl

/-- Projection equation for `RawTree.label`. -/
@[simp] theorem RawTree.label_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) : (RawTree.mk nm lbl g cs).label = lbl :=
  rfl

/-- Root green mark of a `RawTree`. -/
@[expose] def RawTree.green {n : ℕ} : RawTree n → Bool
  | .mk _ _ g _ => g

/-- Projection equation for `RawTree.green`. -/
@[simp] theorem RawTree.green_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) : (RawTree.mk nm lbl g cs).green = g :=
  rfl

/-- Ordered children list of a `RawTree`. -/
@[expose] def RawTree.children {n : ℕ} : RawTree n → List (RawTree n)
  | .mk _ _ _ cs => cs

/-- Projection equation for `RawTree.children`. -/
@[simp] theorem RawTree.children_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) : (RawTree.mk nm lbl g cs).children = cs :=
  rfl

/-- Total number of nodes in a `RawTree`. -/
def RawTree.size {n : ℕ} : RawTree n → ℕ
  | .mk _ _ _ cs => 1 + (cs.map RawTree.size).sum

/-- Unfolding lemma for `RawTree.size`. -/
theorem RawTree.size_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    (RawTree.mk nm lbl g cs).size = 1 + (cs.map RawTree.size).sum := by
  rw [RawTree.size]

/-- Preorder list of all node names in a `RawTree`. -/
def RawTree.names {n : ℕ} : RawTree n → List (Fin (2 * n))
  | .mk nm _ _ cs => nm :: cs.flatMap RawTree.names

/-- Unfolding lemma for `RawTree.names`. -/
theorem RawTree.names_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    (RawTree.mk nm lbl g cs).names = nm :: cs.flatMap RawTree.names := by
  rw [RawTree.names]

/-- Union of root labels of a list of child trees. -/
def childrenUnion {n : ℕ} (cs : List (RawTree n)) : Finset (Fin n) :=
  cs.foldl (fun acc c => acc ∪ c.label) ∅

/-- Membership characterization for `childrenUnion`. -/
theorem mem_childrenUnion {n : ℕ} (cs : List (RawTree n)) (q : Fin n) :
    q ∈ childrenUnion cs ↔ ∃ c ∈ cs, q ∈ c.label := by
  have hfold : ∀ (init : Finset (Fin n)) (l : List (RawTree n)),
      q ∈ l.foldl (fun acc c => acc ∪ c.label) init ↔ q ∈ init ∨ ∃ c ∈ l, q ∈ c.label := by
    intro init l
    induction l generalizing init with
    | nil => simp
    | cons c cs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons, exists_eq_or_imp]
      tauto
  simpa [childrenUnion] using hfold ∅ cs

/-- `childrenUnion` is invariant under mapping a label-preserving function. -/
theorem childrenUnion_map_label {n : ℕ} {f : RawTree n → RawTree n}
    (hf : ∀ c, (f c).label = c.label) (cs : List (RawTree n)) :
    childrenUnion (cs.map f) = childrenUnion cs := by
  ext q
  simp only [mem_childrenUnion, List.mem_map]
  constructor
  · rintro ⟨_, ⟨c, hc, rfl⟩, hq⟩; exact ⟨c, hc, by rwa [hf] at hq⟩
  · rintro ⟨c, hc, hq⟩; exact ⟨f c, ⟨c, hc, rfl⟩, by rwa [hf]⟩

private theorem card_childrenUnion_eq_sum {n : ℕ} {cs : List (RawTree n)}
    (hdisj : cs.Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label) :
    (childrenUnion cs).card = (cs.map fun c => c.label.card).sum := by
  induction cs with
  | nil => simp [childrenUnion]
  | cons c cs ih =>
    rw [List.pairwise_cons] at hdisj
    have hunion : childrenUnion (c :: cs) = c.label ∪ childrenUnion cs := by
      ext q; simp [mem_childrenUnion]
    have hd : Disjoint c.label (childrenUnion cs) := by
      rw [Finset.disjoint_left]
      intro q hqc hqcs
      rcases (mem_childrenUnion cs q).mp hqcs with ⟨c', hc', hqc'⟩
      exact Finset.disjoint_left.mp (hdisj.1 c' hc') hqc hqc'
    rw [hunion, Finset.card_union_of_disjoint hd, List.map_cons, List.sum_cons, ih hdisj.2]

/-- Local Safra tree invariant check: nonempty labels, pairwise disjoint sibling labels, and
strictly smaller union of children's labels at every node. -/
def RawTree.localValid {n : ℕ} : RawTree n → Bool
  | .mk _ lbl _ cs =>
      decide lbl.Nonempty &&
      decide (cs.Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label) &&
      decide (childrenUnion cs ⊂ lbl) &&
      cs.attach.all fun ⟨c, _⟩ => c.localValid

/-- Unfolding characterization of `RawTree.localValid`. -/
theorem RawTree.localValid_eq_true_iff {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n))
    (g : Bool) (cs : List (RawTree n)) :
    (RawTree.mk nm lbl g cs).localValid = true ↔
      lbl.Nonempty ∧
      (cs.Pairwise fun c₁ c₂ => Disjoint c₁.label c₂.label) ∧
      childrenUnion cs ⊂ lbl ∧
      ∀ c ∈ cs, c.localValid = true := by
  rw [RawTree.localValid]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_attach, true_implies,
    Subtype.forall]
  tauto

/-- Computable Boolean check for a valid Safra tree: distinct names plus local invariants. -/
@[expose] def isSafraTreeB {n : ℕ} (t : RawTree n) : Bool :=
  decide t.names.Nodup && t.localValid

/-- Characterization of `isSafraTreeB t = true`. -/
theorem isSafraTreeB_eq_true_iff {n : ℕ} {t : RawTree n} :
    isSafraTreeB t = true ↔ t.names.Nodup ∧ t.localValid = true := by
  simp [isSafraTreeB]

/-- Every locally valid Safra tree has `t.size ≤ t.label.card`. -/
theorem RawTree.size_le_card_label {n : ℕ} {t : RawTree n} (h : t.localValid = true) :
    t.size ≤ t.label.card := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.localValid_eq_true_iff] at h
    rcases h with ⟨_, hdisj, hssub, hall⟩
    have hsum : (cs.map RawTree.size).sum ≤ (cs.map fun c => c.label.card).sum := by
      clear hdisj hssub
      induction cs with
      | nil => simp
      | cons c cs ihcs =>
        simp only [List.map_cons, List.sum_cons]
        have h1 := ih c (by simp) (hall c (by simp))
        have h2 := ihcs (fun x hx => ih x (by simp [hx])) (fun x hx => hall x (by simp [hx]))
        omega
    have hcard_lt : (childrenUnion cs).card < lbl.card := Finset.card_lt_card hssub
    rw [card_childrenUnion_eq_sum hdisj] at hcard_lt
    rw [RawTree.size_mk]
    dsimp only [RawTree.label]
    omega

/-- Every locally valid Safra tree has at most `n` nodes. -/
theorem RawTree.size_le_n {n : ℕ} {t : RawTree n} (h : t.localValid = true) :
    t.size ≤ n := by
  have h1 := t.size_le_card_label h
  have h2 : t.label.card ≤ (Finset.univ : Finset (Fin n)).card :=
    Finset.card_le_card (Finset.subset_univ t.label)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  omega

/-- The length of `t.names` equals `t.size`. -/
theorem RawTree.length_names {n : ℕ} (t : RawTree n) : t.names.length = t.size := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.names_mk, RawTree.size_mk, List.length_cons, List.length_flatMap]
    have hmap : cs.map (fun x => x.names.length) = cs.map RawTree.size :=
      List.map_congr_left fun c hc => ih c hc
    rw [hmap]
    omega

/-- Look up the subtree rooted at node name `v` in `t`. -/
def RawTree.findNode {n : ℕ} (v : Fin (2 * n)) : RawTree n → Option (RawTree n)
  | t@(.mk nm _ _ cs) =>
      if nm = v then some t else cs.attach.findSome? fun ⟨c, _⟩ => c.findNode v

/-- Unfolding lemma for `RawTree.findNode`. -/
theorem RawTree.findNode_mk {n : ℕ} (v nm : Fin (2 * n)) (lbl : Finset (Fin n))
    (g : Bool) (cs : List (RawTree n)) :
    (RawTree.mk nm lbl g cs).findNode v =
      if nm = v then some (.mk nm lbl g cs) else cs.findSome? (RawTree.findNode v) := by
  conv_lhs => unfold RawTree.findNode
  split_ifs with h
  · rfl
  · clear h
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.attach_cons, List.findSome?_cons]
      cases hc : c.findNode v with
      | some u => rfl
      | none =>
        rw [List.findSome?_map]; exact ih

/-- `v` is found in `t` iff `v ∈ t.names`. -/
theorem RawTree.findNode_isSome_iff_mem_names {n : ℕ} (v : Fin (2 * n)) (t : RawTree n) :
    (t.findNode v).isSome = true ↔ v ∈ t.names := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.findNode_mk, RawTree.names_mk]
    by_cases h : nm = v
    · subst h; simp
    · simp only [h, ↓reduceIte, List.mem_cons, eq_comm (a := v), false_or, List.mem_flatMap]
      constructor
      · intro hsome
        rw [Option.isSome_iff_exists] at hsome
        rcases hsome with ⟨u, hu⟩
        rcases List.exists_of_findSome?_eq_some hu with ⟨c, hc, hcu⟩
        exact ⟨c, hc, (ih c hc).mp (by simp [hcu])⟩
      · rintro ⟨c, hc, hv⟩
        have hcs : (c.findNode v).isSome = true := (ih c hc).mpr hv
        rw [Option.isSome_iff_exists] at hcs
        rcases hcs with ⟨u, hu⟩
        have hne : cs.findSome? (RawTree.findNode v) ≠ none := by
          intro hnone
          have := List.findSome?_eq_none_iff.mp hnone c hc
          rw [hu] at this
          cases this
        exact Option.isSome_iff_ne_none.mpr hne

/-- Any subtree returned by `t.findNode v` has root name `v`. -/
theorem RawTree.findNode_name_eq {n : ℕ} {v : Fin (2 * n)} {t u : RawTree n}
    (h : t.findNode v = some u) : u.name = v := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.findNode_mk] at h
    by_cases heq : nm = v
    · subst heq
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h; rfl
    · simp only [heq, ↓reduceIte] at h
      rcases List.exists_of_findSome?_eq_some h with ⟨c, hc, hcu⟩
      exact ih c hc hcu

/-- Any subtree returned by `t.findNode v` inherits `localValid`. -/
theorem RawTree.findNode_localValid {n : ℕ} {v : Fin (2 * n)} {t u : RawTree n}
    (ht : t.localValid = true) (h : t.findNode v = some u) : u.localValid = true := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.findNode_mk] at h
    by_cases heq : nm = v
    · subst heq
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h; exact ht
    · simp only [heq, ↓reduceIte] at h
      rw [RawTree.localValid_eq_true_iff] at ht
      rcases List.exists_of_findSome?_eq_some h with ⟨c, hc, hcu⟩
      exact ih c hc (ht.2.2.2 c hc) hcu

/-- Any subtree returned by `t.findNode v` inherits distinct names. -/
theorem RawTree.findNode_nodup {n : ℕ} {v : Fin (2 * n)} {t u : RawTree n}
    (hnd : t.names.Nodup) (h : t.findNode v = some u) : u.names.Nodup := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [RawTree.findNode_mk] at h
    by_cases heq : nm = v
    · subst heq
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h; exact hnd
    · simp only [heq, ↓reduceIte] at h
      rcases List.exists_of_findSome?_eq_some h with ⟨c, hc, hcu⟩
      rw [RawTree.names_mk, List.nodup_cons] at hnd
      have hcnd : c.names.Nodup := (List.nodup_flatMap.mp hnd.2).1 c hc
      exact ih c hc hcnd hcu

/-- In a tree with distinct names, finding `v` in a child `c ∈ cs` yields the same result at the
parent. -/
theorem RawTree.findNode_eq_some_of_mem_children {n : ℕ} {nm v : Fin (2 * n)}
    {lbl : Finset (Fin n)} {g : Bool} {cs : List (RawTree n)}
    (hnd : (RawTree.mk nm lbl g cs).names.Nodup) {c u : RawTree n}
    (hc : c ∈ cs) (hcu : c.findNode v = some u) :
    (RawTree.mk nm lbl g cs).findNode v = some u := by
  have hv_in_c : v ∈ c.names := (c.findNode_isSome_iff_mem_names v).mp (by simp [hcu])
  rw [RawTree.names_mk, List.nodup_cons] at hnd
  have hne : nm ≠ v := fun heq => hnd.1 (List.mem_flatMap.mpr ⟨c, hc, heq ▸ hv_in_c⟩)
  rw [RawTree.findNode_mk]
  simp only [hne, ↓reduceIte]
  have hpair := (List.nodup_flatMap.mp hnd.2).2
  clear hnd hne
  induction cs with
  | nil => cases hc
  | cons a as ihas =>
    rw [List.pairwise_cons] at hpair
    simp only [List.findSome?_cons]
    rcases List.mem_cons.mp hc with rfl | hcas
    · rw [hcu]
    · have hnot : v ∉ a.names := fun hva => hpair.1 c hcas hva hv_in_c
      have ha_none : a.findNode v = none := by
        cases hfa : a.findNode v with
        | none => rfl
        | some w =>
          exact absurd ((a.findNode_isSome_iff_mem_names v).mp (by simp [hfa])) hnot
      rw [ha_none]
      exact ihas hcas hpair.2

/-! ### Valid Safra states and computable finite enumeration -/

/-- A valid Safra state over `Fin n`: either `none` (empty/dead tree) or `some t` with
`isSafraTreeB t = true`. -/
@[ext]
structure SafraState (n : ℕ) where
  /-- Underlying optional raw Safra tree (`none` = empty/dead tree). -/
  tree : Option (RawTree n)
  /-- Validity invariant on the raw tree when present. -/
  valid : match tree with | none => True | some T => isSafraTreeB T = true

/-- Computable decidable equality on `SafraState n`. -/
instance instDecidableEqSafraState (n : ℕ) : DecidableEq (SafraState n) :=
  fun s₁ s₂ => decidable_of_iff (s₁.tree = s₂.tree)
    ⟨fun h => SafraState.ext h, congrArg SafraState.tree⟩

private abbrev SafraToken (n : ℕ) := Option (Fin (2 * n) × Finset (Fin n) × Bool)

private def encodeRaw {n : ℕ} : RawTree n → List (SafraToken n)
  | .mk nm lbl g cs => some (nm, lbl, g) :: cs.flatMap encodeRaw ++ [none]

private theorem encodeRaw_mk {n : ℕ} (nm : Fin (2 * n)) (lbl : Finset (Fin n)) (g : Bool)
    (cs : List (RawTree n)) :
    encodeRaw (.mk nm lbl g cs) = some (nm, lbl, g) :: cs.flatMap encodeRaw ++ [none] := by
  rw [encodeRaw]

private theorem length_encodeRaw {n : ℕ} (t : RawTree n) : (encodeRaw t).length = 2 * t.size := by
  induction t using RawTree.ind with
  | h nm lbl g cs ih =>
    rw [encodeRaw_mk, RawTree.size_mk]
    simp only [List.cons_append, List.length_cons, List.length_append, List.length_flatMap]
    have hmap : cs.map (fun x => (encodeRaw x).length) = cs.map (fun x => 2 * x.size) :=
      List.map_congr_left fun c hc => ih c hc
    rw [hmap]
    have hsum : (cs.map fun x => 2 * x.size).sum = 2 * (cs.map RawTree.size).sum := by
      clear ih hmap
      induction cs with
      | nil => simp
      | cons c cs ihcs => simp only [List.map_cons, List.sum_cons]; rw [ihcs]; omega
    simp only [List.length_nil]
    omega

private def decodeRaw {n : ℕ} : ℕ → List (SafraToken n) → Option (RawTree n × List (SafraToken n))
  | 0, _ => none
  | fuel + 1, some (nm, lbl, g) :: rest =>
      match decodeRawList fuel rest with
      | some (cs, rest') => some (.mk nm lbl g cs, rest')
      | none => none
  | _ + 1, _ => none
where
  decodeRawList {n : ℕ} : ℕ → List (SafraToken n) → Option (List (RawTree n) × List (SafraToken n))
    | 0, _ => none
    | _ + 1, none :: rest => some ([], rest)
    | fuel + 1, toks =>
        match decodeRaw fuel toks with
        | some (t, rest') =>
            match decodeRawList fuel rest' with
            | some (ts, rest'') => some (t :: ts, rest'')
            | none => none
        | none => none

private theorem decodeRaw_encodeRaw {n : ℕ} (t : RawTree n) (rest : List (SafraToken n))
    (fuel : ℕ) (hfuel : (encodeRaw t).length ≤ fuel) :
    decodeRaw fuel (encodeRaw t ++ rest) = some (t, rest) := by
  induction t using RawTree.ind generalizing rest fuel with
  | h nm lbl g cs ih =>
    have hlen : (encodeRaw (.mk nm lbl g cs)).length = 2 + (cs.flatMap encodeRaw).length := by
      rw [encodeRaw_mk]
      simp [List.length_append]
      omega
    cases fuel with
    | zero => omega
    | succ fuel =>
      rw [encodeRaw_mk]
      simp only [List.cons_append, List.append_assoc, List.nil_append]
      unfold decodeRaw
      suffices hlist : ∀ (l : List (RawTree n)) (r : List (SafraToken n)) (f : ℕ),
          (∀ c ∈ l, ∀ r' f', (encodeRaw c).length ≤ f' →
            decodeRaw f' (encodeRaw c ++ r') = some (c, r')) →
          (l.flatMap encodeRaw).length + 1 ≤ f →
          decodeRaw.decodeRawList f (l.flatMap encodeRaw ++ none :: r) = some (l, r) by
        rw [hlist cs rest fuel ih (by omega)]
      intro l
      induction l with
      | nil =>
        intro r f _ hf
        cases f with
        | zero => omega
        | succ f => rfl
      | cons c cs' ihl =>
        intro r f hc_ih hf
        cases f with
        | zero => simp at hf
        | succ f =>
          simp only [List.flatMap_cons, List.append_assoc]
          cases hhead : encodeRaw c with
          | nil =>
            have hpos := length_encodeRaw c
            rw [hhead, List.length_nil] at hpos
            cases c with
            | mk nc lc gc csc => rw [RawTree.size_mk] at hpos; omega
          | cons tok toks =>
            have htok_ne : tok ≠ none := by
              cases c with
              | mk nc lc gc csc =>
                rw [encodeRaw_mk] at hhead
                cases hhead
                exact Option.some_ne_none _
            cases tok with
            | none => exact absurd rfl htok_ne
            | some x =>
              rw [show (some x :: toks) ++ (cs'.flatMap encodeRaw ++ none :: r) =
                some x :: (toks ++ (cs'.flatMap encodeRaw ++ none :: r)) from rfl]
              unfold decodeRaw.decodeRawList
              have hback : some x :: (toks ++ (cs'.flatMap encodeRaw ++ none :: r)) =
                  encodeRaw c ++ (cs'.flatMap encodeRaw ++ none :: r) := by
                rw [hhead]; rfl
              rw [hback]
              have hclen : (encodeRaw c).length ≤ f := by
                simp only [List.flatMap_cons, List.length_append] at hf
                have hpos : 0 < (encodeRaw c).length := by rw [hhead]; simp
                omega
              rw [hc_ih c (by simp) _ f hclen]
              dsimp only
              have hcpos : 1 ≤ (encodeRaw c).length := by rw [hhead]; simp
              have hrestlen : (cs'.flatMap encodeRaw).length + 1 ≤ f := by
                simp only [List.flatMap_cons, List.length_append] at hf
                omega
              rw [ihl r f (fun a ha => hc_ih a (by simp [ha])) hrestlen]

private def allFinsetsList : (n : ℕ) → List (Finset (Fin n))
  | 0 => [∅]
  | n + 1 =>
      let prev := allFinsetsList n
      let lifted := prev.map fun s => s.map ⟨Fin.succ, Fin.succ_injective n⟩
      lifted ++ lifted.map (insert 0)

private theorem mem_allFinsetsList {n : ℕ} (s : Finset (Fin n)) : s ∈ allFinsetsList n := by
  induction n with
  | zero =>
    have hs : s = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x => Fin.elim0 x
    subst hs; simp [allFinsetsList]
  | succ n ih =>
    let s' : Finset (Fin n) := Finset.univ.filter fun i => i.succ ∈ s
    have hs'_mem : s' ∈ allFinsetsList n := ih s'
    let slift := s'.map ⟨Fin.succ, Fin.succ_injective n⟩
    have hslift_mem : slift ∈ (allFinsetsList n).map
        (fun t => t.map ⟨Fin.succ, Fin.succ_injective n⟩) :=
      List.mem_map.mpr ⟨s', hs'_mem, rfl⟩
    by_cases h0 : (0 : Fin (n + 1)) ∈ s
    · have heq : s = insert 0 slift := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [h0]
        · simp [slift, s', Fin.succ_ne_zero]
      rw [heq]
      dsimp only [allFinsetsList]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨slift, hslift_mem, rfl⟩)
    · have heq : s = slift := by
        ext i
        refine Fin.cases ?_ (fun j => ?_) i
        · simp [slift, h0]
        · simp [slift, s']
      rw [heq]
      dsimp only [allFinsetsList]
      exact List.mem_append_left _ hslift_mem

private def allSafraTokens (n : ℕ) : List (SafraToken n) :=
  none :: (List.finRange (2 * n)).flatMap fun nm =>
    (allFinsetsList n).flatMap fun lbl =>
      [some (nm, lbl, false), some (nm, lbl, true)]

private theorem mem_allSafraTokens {n : ℕ} (tok : SafraToken n) : tok ∈ allSafraTokens n := by
  rcases tok with _ | ⟨nm, lbl, g⟩
  · simp [allSafraTokens]
  · dsimp only [allSafraTokens]
    refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨nm, List.mem_finRange nm,
      List.mem_flatMap.mpr ⟨lbl, mem_allFinsetsList lbl, ?_⟩⟩)
    cases g <;> simp

private def allListsLe {α : Type*} (elems : List α) : ℕ → List (List α)
  | 0 => [[]]
  | k + 1 =>
      let prev := allListsLe elems k
      [] :: prev.flatMap fun l => elems.map (· :: l)

private theorem mem_allListsLe {α : Type*} {elems : List α} (he : ∀ x, x ∈ elems)
    {k : ℕ} {l : List α} (hlen : l.length ≤ k) : l ∈ allListsLe elems k := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp [allListsLe]
    | cons _ _ => simp at hlen
  | succ k ih =>
    cases l with
    | nil => simp [allListsLe]
    | cons x xs =>
      dsimp only [allListsLe]
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨xs, ih (by simp at hlen; omega),
        List.mem_map.mpr ⟨x, he x, rfl⟩⟩)

private def decodeSafraList (n : ℕ) (toks : List (SafraToken n)) : Option (SafraState n) :=
  match decodeRaw (2 * n) toks with
  | some (t, []) =>
      if h : isSafraTreeB t = true then some ⟨some t, h⟩ else none
  | _ => none

private def allSafraStatesList (n : ℕ) : List (SafraState n) :=
  (⟨none, trivial⟩ :: (allListsLe (allSafraTokens n) (2 * n)).filterMap (decodeSafraList n)).dedup

private theorem allSafraStatesList_nodup (n : ℕ) : (allSafraStatesList n).Nodup :=
  List.nodup_dedup _

private theorem mem_allSafraStatesList {n : ℕ} (s : SafraState n) :
    s ∈ allSafraStatesList n := by
  rw [allSafraStatesList, List.mem_dedup]
  rcases s with ⟨t, ht⟩
  cases t with
  | none => exact List.mem_cons_self
  | some T =>
    refine List.mem_cons_of_mem _ (List.mem_filterMap.mpr ⟨encodeRaw T, ?_, ?_⟩)
    · have hloc : T.localValid = true := ((Bool.and_eq_true _ _).mp ht).2
      have hlen : (encodeRaw T).length ≤ 2 * n := by
        rw [length_encodeRaw]
        have := T.size_le_n hloc
        omega
      exact mem_allListsLe mem_allSafraTokens hlen
    · dsimp only [decodeSafraList]
      have hloc : T.localValid = true := ((Bool.and_eq_true _ _).mp ht).2
      have hlen : (encodeRaw T).length ≤ 2 * n := by
        rw [length_encodeRaw]; have := T.size_le_n hloc; omega
      have hdec := decodeRaw_encodeRaw T [] (2 * n) hlen
      rw [List.append_nil] at hdec
      rw [hdec]
      simp only [ht, ↓reduceDIte]

/-- Computable `Fintype` helper on `SafraState n`. -/
@[instance_reducible] def fintypeSafraState (n : ℕ) : Fintype (SafraState n) where
  elems := ⟨allSafraStatesList n, allSafraStatesList_nodup n⟩
  complete := mem_allSafraStatesList

/-- Computable `Fintype` instance on `SafraState n`. -/
instance instFintypeSafraState (n : ℕ) : Fintype (SafraState n) :=
  fintypeSafraState n

/-- Number of valid Safra states over `Fin n`. -/
def safraStateCount (n : ℕ) : ℕ :=
  (allSafraStatesList n).length

/-- Computable equivalence between `SafraState n` and `Fin (safraStateCount n)`. -/
def safraStateEquivFin (n : ℕ) : SafraState n ≃ Fin (safraStateCount n) where
  toFun s :=
    ⟨(allSafraStatesList n).idxOf s, List.idxOf_lt_length_iff.mpr (mem_allSafraStatesList s)⟩
  invFun i := (allSafraStatesList n).get i
  left_inv s := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (mem_allSafraStatesList s))
  right_inv i := by
    apply Fin.ext
    have hnd := allSafraStatesList_nodup n
    have hlt : (allSafraStatesList n).idxOf ((allSafraStatesList n).get i) <
        (allSafraStatesList n).length :=
      List.idxOf_lt_length_iff.mpr (List.get_mem _ i)
    have hget : (allSafraStatesList n)[(allSafraStatesList n).idxOf
        ((allSafraStatesList n).get i)]'hlt = (allSafraStatesList n)[i.val]'i.isLt :=
      List.getElem_idxOf hlt
    exact (List.Nodup.getElem_inj_iff hnd).mp hget

end Papers.arxiv_2401_06596

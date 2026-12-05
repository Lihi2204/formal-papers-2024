module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cass Alexandru, Vikraman Choudhury,
   Jurriaan Rot, Niels van der Weide, "Intrinsically Correct Sorting in Cubical Agda",
   arXiv:2412.08362, https://arxiv.org/abs/2412.08362, DOI:
   https://doi.org/10.1145/3703595.3705873. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08362.TreeSorting

/-!
# Heaps, Heapsort, Heap Insertion, and Heap `deleteMin`

This module formalizes the heap data structure, distributive laws, intrinsically correct heap
insertion and `deleteMin`, and two-step bialgebraic heapsort variants from Section 5 of
*Intrinsically Correct Sorting in Cubical Agda* (`arXiv:2412.08362`).

## Main definitions

- `H`, `H₁`, `HTree`, `inH`, `outH`, `foldH`, `paraH`, `unfoldH`, `apoH`: multiset-indexed min-heap
  base functor, initial algebra, and well-founded final coalgebra (Sections 5.1–5.2).
- `pile`, `heapBuildStep`, `heapInsert`, `heapBuildFold`, `heapBuildUnfold`: Braun-heap building
  distributive law, intrinsically correct heap insertion, and algebraic/coalgebraic heap
  construction (Section 5.3).
- `meld`, `heapDeleteMin`, `flattenFoldH`, `flattenUnfoldH`: heap-flattening distributive law,
  intrinsically correct heap `deleteMin`, and algebraic/coalgebraic heap flattening (Section 5.3).
- `heapSort`, `heapSortFold`, `heapSortUnfoldBuild`, `heapSortUnfoldBoth`: the four two-step
  bialgebraic heapsort variants (Section 5.3).

## Main results

- `foldH_spec`, `foldH_unique`, `unfoldH_spec`, `unfoldH_unique`, `apoH_spec`, `apoH_unique`:
  initial-algebra / final-coalgebra coincidence for `HTree` (Section 5.2).
- `pile_natural`, `meld_natural`: naturality of the heap distributive laws.
- `heapDeleteMin_spec`: intrinsic correctness of `heapDeleteMin` on nonempty heaps.
- `heapSort_correct`, `heapSort_eq_insertSort`: intrinsic correctness and linear-order agreement.
-/

public section

namespace Papers.arxiv_2412_08362

section HeapFunctor

universe u v w

variable {A : Type u}

/-- Base functor `H` for finite-multiset-indexed min-heaps (Section 5.1). Identical to `S`
except that both proof arguments require `All (x ≤ ·)` on the left and right subtrees. -/
inductive H [LE A] (r : Multiset A → Type v) : Multiset A → Type (max u v)
  /-- Leaf layer at multiset `0`. -/
  | leaf : H r 0
  /-- Heap node with root `x` bounded below all elements of both subtrees. -/
  | node {g₁ g₂ : Multiset A} (lt : r g₁) (x : A) (rt : r g₂)
      (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) : H r (x ::ₘ (g₁ + g₂))

/-- Action `H₁` of the heap functor `H` on index-preserving maps. -/
def H₁ [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) : ∀ g, H r g → H s g
  | _, .leaf => .leaf
  | _, .node (g₁ := g₁) (g₂ := g₂) lt x rt hl hr => .node (f g₁ lt) x (f g₂ rt) hl hr

/-- `H₁` on `H.leaf`. -/
@[simp]
theorem H₁_leaf [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) : H₁ f 0 .leaf = .leaf := by
  simp [H₁]

/-- `H₁` on `H.node`. -/
@[simp]
theorem H₁_node [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) {g₁ g₂ : Multiset A} (lt : r g₁) (x : A) (rt : r g₂)
    (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) :
    H₁ f (x ::ₘ (g₁ + g₂)) (.node lt x rt hl hr) = .node (f g₁ lt) x (f g₂ rt) hl hr := by
  simp [H₁]

/-- Functoriality of `H₁` on identity maps. -/
theorem H₁_id [LE A] {r : Multiset A → Type v} (g : Multiset A) (t : H r g) :
    H₁ (fun _ ↦ id) g t = t := by
  cases t <;> rfl

/-- Functoriality of `H₁` on compositions. -/
theorem H₁_comp [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w} {t : Multiset A → Type*}
    (f : ∀ g, r g → s g) (h : ∀ g, s g → t g) (g : Multiset A) (x : H r g) :
    H₁ (fun g y ↦ h g (f g y)) g x = H₁ h g (H₁ f g x) := by
  cases x <;> rfl

/-- `H₁` commutes with multiset index transport. -/
theorem H₁_cast [LE A] {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) {g₁ g₂ : Multiset A} (h : g₁ = g₂) (x : H r g₁) :
    H₁ f g₂ (h ▸ x) = h ▸ H₁ f g₁ x := by
  subst h
  rfl

/-- Element-indexed min-heaps `HTree : Multiset A → Type u` (Section 5.1). -/
inductive HTree [LE A] : Multiset A → Type u
  /-- Empty min-heap at multiset `0`. -/
  | leaf : HTree 0
  /-- Heap node with minimum root `x` and left/right subheaps. -/
  | node {g₁ g₂ : Multiset A} (lt : HTree g₁) (x : A) (rt : HTree g₂)
      (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) : HTree (x ::ₘ (g₁ + g₂))

/-- Initial `H`-algebra structure map `inH : H HTree g → HTree g`. -/
def inH [LE A] : ∀ (g : Multiset A), H HTree g → HTree g
  | _, .leaf => .leaf
  | _, .node lt x rt hl hr => .node lt x rt hl hr

/-- Final `H`-coalgebra structure map `outH : HTree g → H HTree g`. -/
def outH [LE A] : ∀ (g : Multiset A), HTree g → H HTree g
  | _, .leaf => .leaf
  | _, .node lt x rt hl hr => .node lt x rt hl hr

/-- `inH` on `H.leaf`. -/
@[simp]
theorem inH_leaf [LE A] : inH (A := A) 0 .leaf = .leaf := by
  simp [inH]

/-- `inH` on `H.node`. -/
@[simp]
theorem inH_node [LE A] {g₁ g₂ : Multiset A} (lt : HTree g₁) (x : A) (rt : HTree g₂)
    (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) :
    inH (x ::ₘ (g₁ + g₂)) (.node lt x rt hl hr) = .node lt x rt hl hr := by
  simp [inH]

/-- `outH` on `HTree.leaf`. -/
@[simp]
theorem outH_leaf [LE A] : outH (A := A) 0 .leaf = .leaf := by
  simp [outH]

/-- `outH` on `HTree.node`. -/
@[simp]
theorem outH_node [LE A] {g₁ g₂ : Multiset A} (lt : HTree g₁) (x : A) (rt : HTree g₂)
    (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) :
    outH (x ::ₘ (g₁ + g₂)) (.node lt x rt hl hr) = .node lt x rt hl hr := by
  simp [outH]

/-- `inH ∘ outH = id`. -/
@[simp]
theorem inH_outH [LE A] (g : Multiset A) (t : HTree g) : inH g (outH g t) = t := by
  cases t <;> rfl

/-- `outH ∘ inH = id`. -/
@[simp]
theorem outH_inH [LE A] (g : Multiset A) (t : H HTree g) : outH g (inH g t) = t := by
  cases t <;> rfl

/-- Fold (`foldH`) out of the initial `H`-algebra `HTree`. -/
def foldH [LE A] {r : Multiset A → Type v} (alg : ∀ g, H r g → r g) :
    ∀ g, HTree g → r g
  | _, .leaf => alg 0 .leaf
  | _, .node (g₁ := g₁) (g₂ := g₂) lt x rt hl hr =>
    alg (x ::ₘ (g₁ + g₂)) (.node (foldH alg g₁ lt) x (foldH alg g₂ rt) hl hr)

/-- `foldH` on `HTree.leaf`. -/
@[simp]
theorem foldH_leaf [LE A] {r : Multiset A → Type v} (alg : ∀ g, H r g → r g) :
    foldH alg 0 .leaf = alg 0 .leaf := by
  simp [foldH]

/-- `foldH` on `HTree.node`. -/
@[simp]
theorem foldH_node [LE A] {r : Multiset A → Type v} (alg : ∀ g, H r g → r g)
    {g₁ g₂ : Multiset A} (lt : HTree g₁) (x : A) (rt : HTree g₂)
    (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) :
    foldH alg (x ::ₘ (g₁ + g₂)) (.node lt x rt hl hr) =
      alg (x ::ₘ (g₁ + g₂)) (.node (foldH alg g₁ lt) x (foldH alg g₂ rt) hl hr) := by
  simp [foldH]

/-- `foldH alg` is an `H`-algebra homomorphism from `(HTree, inH)` to `(r, alg)`. -/
theorem foldH_spec [LE A] {r : Multiset A → Type v} (alg : ∀ g, H r g → r g)
    (g : Multiset A) (t : H HTree g) :
    foldH alg g (inH g t) = alg g (H₁ (foldH alg) g t) := by
  cases t <;> simp

/-- Initiality of `(HTree, inH)`. -/
theorem foldH_unique [LE A] {r : Multiset A → Type v} (alg : ∀ g, H r g → r g)
    (h : ∀ g, HTree g → r g)
    (hh : ∀ g (t : H HTree g), h g (inH g t) = alg g (H₁ h g t)) :
    ∀ g (t : HTree g), h g t = foldH alg g t := by
  intro g t
  induction t with
  | leaf =>
    simpa using hh 0 .leaf
  | node lt x rt hl hr ihl ihr =>
    simpa [ihl, ihr] using hh _ (.node lt x rt hl hr)

/-- Paramorphism (`paraH`) out of `HTree`. -/
def paraH [LE A] {r : Multiset A → Type v} (alg : ∀ g, H (ProdFam HTree r) g → r g) :
    ∀ g, HTree g → r g
  | _, .leaf => alg 0 .leaf
  | _, .node (g₁ := g₁) (g₂ := g₂) lt x rt hl hr =>
    alg (x ::ₘ (g₁ + g₂)) (.node (lt, paraH alg g₁ lt) x (rt, paraH alg g₂ rt) hl hr)

/-- `paraH` on `HTree.leaf`. -/
@[simp]
theorem paraH_leaf [LE A] {r : Multiset A → Type v} (alg : ∀ g, H (ProdFam HTree r) g → r g) :
    paraH alg 0 .leaf = alg 0 .leaf := by
  simp [paraH]

/-- `paraH` on `HTree.node`. -/
@[simp]
theorem paraH_node [LE A] {r : Multiset A → Type v} (alg : ∀ g, H (ProdFam HTree r) g → r g)
    {g₁ g₂ : Multiset A} (lt : HTree g₁) (x : A) (rt : HTree g₂)
    (hl : All (x ≤ ·) g₁) (hr : All (x ≤ ·) g₂) :
    paraH alg (x ::ₘ (g₁ + g₂)) (.node lt x rt hl hr) =
      alg (x ::ₘ (g₁ + g₂)) (.node (lt, paraH alg g₁ lt) x (rt, paraH alg g₂ rt) hl hr) := by
  simp [paraH]

/-- Universal recursion equation for `paraH`. -/
theorem paraH_spec [LE A] {r : Multiset A → Type v} (alg : ∀ g, H (ProdFam HTree r) g → r g)
    (g : Multiset A) (t : H HTree g) :
    paraH alg g (inH g t) = alg g (H₁ (famPair (fun _ ↦ id) (paraH alg)) g t) := by
  cases t with
  | leaf => simp
  | node lt x rt hl hr =>
    simp only [inH_node, paraH_node, H₁_node, famPair_eq, id_eq]

private def unfoldHStep [LE A] {r : Multiset A → Type v} :
    ∀ {g : Multiset A}, H r g → (∀ y, lengthLt y g → r y → HTree y) → HTree g
  | _, .leaf, _ => .leaf
  | _, .node (g₁ := g₁) (g₂ := g₂) lt x rt p1 p2, ih =>
    .node (ih g₁ (lengthLt_subL x g₁ g₂) lt) x (ih g₂ (lengthLt_subR x g₁ g₂) rt) p1 p2

/-- `unfoldH`: unfold any `H`-coalgebra into `HTree` via well-founded induction on `lengthLt`
(Section 5.2). -/
def unfoldH [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → H r g) :
    ∀ g, r g → HTree g :=
  wf_lengthLt.fix (fun g ih seed ↦ unfoldHStep (grow g seed) ih)

/-- `unfoldH grow` is an `H`-coalgebra homomorphism from `(r, grow)` to `(HTree, outH)`. -/
theorem unfoldH_spec [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → H r g)
    (g : Multiset A) (seed : r g) :
    outH g (unfoldH grow g seed) = H₁ (unfoldH grow) g (grow g seed) := by
  rw [unfoldH, WellFounded.fix_eq]
  cases grow g seed <;> rfl

/-- Finality of `(HTree, outH)`: `unfoldH grow` is the unique `H`-coalgebra homomorphism into
`(HTree, outH)` (Section 5.2). -/
theorem unfoldH_unique [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → H r g)
    (h : ∀ g, r g → HTree g)
    (hh : ∀ g (seed : r g), outH g (h g seed) = H₁ h g (grow g seed)) :
    ∀ g (seed : r g), h g seed = unfoldH grow g seed := by
  intro g
  refine WellFounded.induction wf_lengthLt g
    (C := fun g ↦ ∀ seed : r g, h g seed = unfoldH grow g seed) fun g ih seed ↦ ?_
  rw [← inH_outH g (h g seed), hh g seed, unfoldH, WellFounded.fix_eq]
  generalize grow g seed = step
  cases step with
  | leaf => rfl
  | node lt x rt p1 p2 =>
    simp only [H₁_node, inH_node, unfoldHStep]
    exact congrArg₂ (fun l r ↦ HTree.node l x r p1 p2)
      (ih _ (lengthLt_subL x _ _) lt) (ih _ (lengthLt_subR x _ _) rt)

private def apoHStep [LE A] {r : Multiset A → Type v} :
    ∀ {g : Multiset A}, H (SumFam HTree r) g →
      (∀ y, lengthLt y g → r y → HTree y) → HTree g
  | _, .leaf, _ => .leaf
  | _, .node (g₁ := g₁) (g₂ := g₂) lt x rt p1 p2, ih =>
    let lTree : HTree g₁ := match lt with
      | .inl t => t
      | .inr s => ih g₁ (lengthLt_subL x g₁ g₂) s
    let rTree : HTree g₂ := match rt with
      | .inl t => t
      | .inr s => ih g₂ (lengthLt_subR x g₁ g₂) s
    .node lTree x rTree p1 p2

/-- `apoH`: early-return unfold (apomorphism) into the final `H`-coalgebra `HTree`. -/
def apoH [LE A] {r : Multiset A → Type v} (grow : ∀ g, r g → H (SumFam HTree r) g) :
    ∀ g, r g → HTree g :=
  wf_lengthLt.fix (fun g ih seed ↦ apoHStep (grow g seed) ih)

/-- Universal corecursion equation for `apoH`. -/
theorem apoH_spec [LE A] {r : Multiset A → Type v}
    (grow : ∀ g, r g → H (SumFam HTree r) g) (g : Multiset A) (seed : r g) :
    outH g (apoH grow g seed) = H₁ (famCopair (fun _ ↦ id) (apoH grow)) g (grow g seed) := by
  rw [apoH, WellFounded.fix_eq]
  cases grow g seed with
  | leaf => rfl
  | node lt x rt p1 p2 =>
    cases lt <;> cases rt <;> simp [apoHStep]

/-- Uniqueness of solutions to the `apoH` corecursion equation. -/
theorem apoH_unique [LE A] {r : Multiset A → Type v}
    (grow : ∀ g, r g → H (SumFam HTree r) g) (h : ∀ g, r g → HTree g)
    (hh : ∀ g (seed : r g), outH g (h g seed) = H₁ (famCopair (fun _ ↦ id) h) g (grow g seed)) :
    ∀ g (seed : r g), h g seed = apoH grow g seed := by
  intro g
  refine WellFounded.induction wf_lengthLt g
    (C := fun g ↦ ∀ seed : r g, h g seed = apoH grow g seed) fun g ih seed ↦ ?_
  rw [← inH_outH g (h g seed), hh g seed, apoH, WellFounded.fix_eq]
  generalize grow g seed = step
  cases step with
  | leaf => rfl
  | node lt x rt p1 p2 =>
    cases lt with
    | inl t₁ =>
      cases rt with
      | inl t₂ => simp [apoHStep]
      | inr s₂ =>
        simp only [H₁_node, famCopair_inl, famCopair_inr, id_eq, inH_node, apoHStep]
        exact congrArg (fun r ↦ HTree.node t₁ x r p1 p2) (ih _ (lengthLt_subR x _ _) s₂)
    | inr s₁ =>
      cases rt with
      | inl t₂ =>
        simp only [H₁_node, famCopair_inl, famCopair_inr, id_eq, inH_node, apoHStep]
        exact congrArg (fun l ↦ HTree.node l x t₂ p1 p2) (ih _ (lengthLt_subL x _ _) s₁)
      | inr s₂ =>
        simp only [H₁_node, famCopair_inr, inH_node, apoHStep]
        exact congrArg₂ (fun l r ↦ HTree.node l x r p1 p2)
          (ih _ (lengthLt_subL x _ _) s₁) (ih _ (lengthLt_subR x _ _) s₂)

end HeapFunctor

private theorem ms_pile_leaf {A : Type*} (a : A) :
    a ::ₘ ((0 : Multiset A) + 0) = a ::ₘ 0 := by
  simp

private theorem ms_pile_le {A : Type*} (a b : A) (g₁ g₂ : Multiset A) :
    a ::ₘ (g₂ + (b ::ₘ g₁)) = a ::ₘ (b ::ₘ (g₁ + g₂)) := by
  rw [Multiset.add_cons, add_comm g₂ g₁]

private theorem ms_pile_gt {A : Type*} (a b : A) (g₁ g₂ : Multiset A) :
    b ::ₘ (g₂ + (a ::ₘ g₁)) = a ::ₘ (b ::ₘ (g₁ + g₂)) := by
  rw [Multiset.add_cons, add_comm g₂ g₁, Multiset.cons_swap]

private theorem ms_meld_nil_nil {A : Type*} (a : A) :
    a ::ₘ (0 : Multiset A) = a ::ₘ (0 + 0) := by
  simp

private theorem ms_meld_nil_cons {A : Type*} (a : A) (g₂ : Multiset A) :
    a ::ₘ g₂ = a ::ₘ (0 + g₂) := by
  simp

private theorem ms_meld_cons_nil {A : Type*} (a : A) (g₁ : Multiset A) :
    a ::ₘ g₁ = a ::ₘ (g₁ + 0) := by
  simp

private theorem ms_meld_left {A : Type*} (b c : A) (g₁' g₂' : Multiset A) :
    b ::ₘ (g₁' + (c ::ₘ g₂')) = (b ::ₘ g₁') + (c ::ₘ g₂') := by
  rw [Multiset.cons_add]

private theorem ms_meld_right {A : Type*} (b c : A) (g₁' g₂' : Multiset A) :
    c ::ₘ ((b ::ₘ g₁') + g₂') = (b ::ₘ g₁') + (c ::ₘ g₂') := by
  rw [Multiset.add_cons]

section HeapSorting

universe u v w

variable {A : Type u} [Preorder A] [Std.Total (α := A) (· ≤ ·)] [DecidableLE A]

private def pileCons {r : Multiset A → Type v} (a : A) :
    ∀ {g : Multiset A}, H r g → r g → H (SumFam r (L r)) (a ::ₘ g)
  | _, .leaf, x =>
    ms_pile_leaf a ▸ .node (.inl x) a (.inl x) nilAll nilAll
  | _, .node (g₁ := g₁) (g₂ := g₂) lt b rt p1 p2, _ =>
    if hab : a ≤ b then
      ms_pile_le a b g₁ g₂ ▸
        .node (.inl rt) a (.inr (.cons b lt)) (leToAll hab p2) (leConsAll hab p1)
    else
      have hba : b ≤ a := (Std.Total.total (r := (· ≤ ·)) a b).resolve_left hab
      ms_pile_gt a b g₁ g₂ ▸
        .node (.inl rt) b (.inr (.cons a lt)) p2 (consAll hba p1)

/-- The Braun-heap building distributive law `pile : L (r × H r) g → H (r + L r) g`
(Section 5.3). -/
def pile {r : Multiset A → Type v} :
    ∀ (g : Multiset A), L (ProdFam r (H r)) g → H (SumFam r (L r)) g
  | _, .nil => .leaf
  | _, .cons a (x, h) => pileCons a h x

/-- Naturality of the heap-building distributive law `pile`. -/
theorem pile_natural {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) (g : Multiset A) (t : L (ProdFam r (H r)) g) :
    H₁ (fun g ↦ Sum.map (f g) (L₁ f g)) g (pile g t) =
      pile g (L₁ (fun g p ↦ (f g p.1, H₁ f g p.2)) g t) := by
  cases t with
  | nil => simp [pile]
  | cons a p =>
    rcases p with ⟨x, ht⟩
    cases ht with
    | leaf =>
      simp only [L₁_cons, H₁_leaf, pile, pileCons]
      rfl
    | node lt b rt p1 p2 =>
      by_cases hab : a ≤ b
      · simp only [L₁_cons, H₁_node, pile, pileCons, hab, ↓reduceDIte, H₁_cast, Sum.map_inl,
          Sum.map_inr]
      · simp only [L₁_cons, H₁_node, pile, pileCons, hab, ↓reduceDIte, H₁_cast, Sum.map_inl,
          Sum.map_inr]

/-- Nested heap insertion step: `apoH (pile ∘ L₁ ⟨id, outH⟩)`. -/
def heapBuildStep : ∀ (g : Multiset A), L HTree g → HTree g :=
  apoH (fun g x ↦ pile g (L₁ (famPair (fun _ ↦ id) outH) g x))

/-- Intrinsically correct heap insertion derived from `heapBuildStep` (Section 5). -/
def heapInsert : ∀ {g : Multiset A}, Cons HTree g → HTree g
  | _, .cons a h => heapBuildStep _ (.cons a h)

/-- Algebraic heap construction: `foldL heapBuildStep`. -/
def heapBuildFold {g : Multiset A} (xs : EIList g) : HTree g :=
  foldL heapBuildStep g xs

/-- Coalgebraic heap construction: `unfoldH (paraL (H₁ [id, inL] ∘ pile))`. -/
def heapBuildUnfold {g : Multiset A} (xs : EIList g) : HTree g :=
  unfoldH (paraL (fun g x ↦ H₁ (famCopair (fun _ ↦ id) inL) g (pile g x))) g xs

private def meldNode {r : Multiset A → Type v} {g₁ g₂ : Multiset A}
    (ol : O r g₁) (or_ : O r g₂) (l : r g₁) (a : A) (rt : r g₂)
    (p1 : All (a ≤ ·) g₁) (p2 : All (a ≤ ·) g₂) :
    O (SumFam r (H r)) (a ::ₘ (g₁ + g₂)) :=
  match g₁, g₂, ol, or_, l, rt, p1, p2 with
  | _, _, .nil, .nil, l, _, _, _ =>
    ms_meld_nil_nil a ▸ .cons a (.inl l) nilAll
  | _, _, .nil, .cons _ _ _, _, rt, _, p2 =>
    ms_meld_nil_cons a _ ▸ .cons a (.inl rt) p2
  | _, _, .cons _ _ _, .nil, l, _, p1, _ =>
    ms_meld_cons_nil a _ ▸ .cons a (.inl l) p1
  | _, _, .cons (g := g₁') b l' hb, .cons (g := g₂') c r' hc, l, rt, p1, p2 =>
    if hbc : b ≤ c then
      let merged : H r ((b ::ₘ g₁') + (c ::ₘ g₂')) :=
        ms_meld_left b c g₁' g₂' ▸ .node l' b rt hb (leConsAll hbc hc)
      .cons a (.inr merged) (appendAll p1 p2)
    else
      have hcb : c ≤ b := (Std.Total.total (r := (· ≤ ·)) b c).resolve_left hbc
      let merged : H r ((b ::ₘ g₁') + (c ::ₘ g₂')) :=
        ms_meld_right b c g₁' g₂' ▸ .node l c r' (leConsAll hcb hb) hc
      .cons a (.inr merged) (appendAll p1 p2)

/-- The heap-flattening distributive law `meld : H (r × O r) g → O (r + H r) g` (Section 5.3). -/
def meld {r : Multiset A → Type v} :
    ∀ (g : Multiset A), H (ProdFam r (O r)) g → O (SumFam r (H r)) g
  | _, .leaf => .nil
  | _, .node (l, ol) a (rt, or_) p1 p2 => meldNode ol or_ l a rt p1 p2

/-- Naturality of the heap-flattening distributive law `meld`. -/
theorem meld_natural {r : Multiset A → Type v} {s : Multiset A → Type w}
    (f : ∀ g, r g → s g) (g : Multiset A) (t : H (ProdFam r (O r)) g) :
    O₁ (fun g ↦ Sum.map (f g) (H₁ f g)) g (meld g t) =
      meld g (H₁ (fun g p ↦ (f g p.1, O₁ f g p.2)) g t) := by
  cases t with
  | leaf => simp [meld]
  | node pl a pr p1 p2 =>
    rcases pl with ⟨l, ol⟩
    rcases pr with ⟨rt, or_⟩
    cases ol with
    | nil =>
      cases or_ with
      | nil =>
        simp only [H₁_node, O₁_nil, meld, meldNode]
        exact O₁_cons (r := SumFam r (H r)) _ a (.inl l) nilAll
      | cons c r' hc =>
        simp only [H₁_node, O₁_nil, O₁_cons, meld, meldNode, O₁_cast, Sum.map_inl]
    | cons b l' hb =>
      cases or_ with
      | nil => simp only [H₁_node, O₁_cons, O₁_nil, meld, meldNode, O₁_cast, Sum.map_inl]
      | cons c r' hc =>
        by_cases hbc : b ≤ c
        · simp only [H₁_node, O₁_cons, meld, meldNode, hbc, ↓reduceDIte, Sum.map_inr, H₁_cast]
        · simp only [H₁_node, O₁_cons, meld, meldNode, hbc, ↓reduceDIte, Sum.map_inr, H₁_cast]

/-- Intrinsically correct heap `deleteMin`: `paraH (O₁ [id, inH] ∘ meld)` (Section 5). -/
def heapDeleteMin {g : Multiset A} (h : HTree g) : O HTree g :=
  paraH (fun g x ↦ O₁ (famCopair (fun _ ↦ id) inH) g (meld g x)) g h

/-- `heapDeleteMin` on an empty heap returns `O.nil`. -/
@[simp]
theorem heapDeleteMin_leaf : heapDeleteMin (A := A) .leaf = .nil := by
  simp [heapDeleteMin, meld]

/-- On any nonempty min-heap `h : HTree g` (with `g ≠ 0`), `heapDeleteMin h` extracts a minimum
element `m`, a remaining heap `h' : HTree g'` with `m ::ₘ g' = g`, and a proof
`All (m ≤ ·) g'`. -/
theorem heapDeleteMin_spec {g : Multiset A} (h : HTree g) (hg : g ≠ 0) :
    ∃ (m : A) (g' : Multiset A) (h' : HTree g') (hm : All (m ≤ ·) g') (heq : m ::ₘ g' = g),
      heapDeleteMin h = heq ▸ O.cons m h' hm := by
  cases hd : heapDeleteMin h with
  | nil => exact (hg rfl).elim
  | cons m h' hm => exact ⟨m, _, h', hm, rfl, rfl⟩

/-- Algebraic heap flattening (mergesort-style merge of sorted sublists). -/
def flattenFoldH {g : Multiset A} (h : HTree g) : OEIList g :=
  foldH (apoO (fun g x ↦ meld g (H₁ (famPair (fun _ ↦ id) outO) g x))) g h

/-- Coalgebraic heap flattening (`unfoldO heapDeleteMin`). -/
def flattenUnfoldH {g : Multiset A} (h : HTree g) : OEIList g :=
  unfoldO (fun _ ↦ heapDeleteMin) g h

/-- Intrinsically correct heapsort (algebraic heap build, coalgebraic `deleteMin` flatten;
Section 5). -/
def heapSort {g : Multiset A} (xs : EIList g) : OEIList g :=
  flattenUnfoldH (heapBuildFold xs)

/-- Heapsort variant with algebraic build and algebraic merge-flattening. -/
def heapSortFold {g : Multiset A} (xs : EIList g) : OEIList g :=
  flattenFoldH (heapBuildFold xs)

/-- Heapsort variant with coalgebraic build and algebraic merge-flattening. -/
def heapSortUnfoldBuild {g : Multiset A} (xs : EIList g) : OEIList g :=
  flattenFoldH (heapBuildUnfold xs)

/-- Heapsort variant with coalgebraic build and coalgebraic `deleteMin` flattening. -/
def heapSortUnfoldBoth {g : Multiset A} (xs : EIList g) : OEIList g :=
  flattenUnfoldH (heapBuildUnfold xs)

/-- Extrinsic correctness of `heapSort`. -/
theorem heapSort_correct {g : Multiset A} (xs : EIList g) :
    (heapSort xs).toList.SortedLE ∧ (heapSort xs).toList.Perm xs.toList :=
  sort_toList_perm heapSort xs

/-- Extrinsic correctness of `heapSortFold`. -/
theorem heapSortFold_correct {g : Multiset A} (xs : EIList g) :
    (heapSortFold xs).toList.SortedLE ∧ (heapSortFold xs).toList.Perm xs.toList :=
  sort_toList_perm heapSortFold xs

/-- Extrinsic correctness of `heapSortUnfoldBuild`. -/
theorem heapSortUnfoldBuild_correct {g : Multiset A} (xs : EIList g) :
    (heapSortUnfoldBuild xs).toList.SortedLE ∧ (heapSortUnfoldBuild xs).toList.Perm xs.toList :=
  sort_toList_perm heapSortUnfoldBuild xs

/-- Extrinsic correctness of `heapSortUnfoldBoth`. -/
theorem heapSortUnfoldBoth_correct {g : Multiset A} (xs : EIList g) :
    (heapSortUnfoldBoth xs).toList.SortedLE ∧ (heapSortUnfoldBoth xs).toList.Perm xs.toList :=
  sort_toList_perm heapSortUnfoldBoth xs

end HeapSorting

section HeapLinearOrder

universe u

variable {A : Type u} [LinearOrder A]

/-- On a linearly ordered type, `heapSort` agrees with `insertSort`. -/
theorem heapSort_eq_insertSort {g : Multiset A} (xs : EIList g) :
    heapSort xs = insertSort xs :=
  OEIList.subsingleton_of_linearOrder _ _

/-- Concrete example: `heapSort` on `[5, 2, 4, 1, 3, 2]` yields `[1, 2, 2, 3, 4, 5]`. -/
theorem heapSort_example_six :
    (heapSort (EIList.ofList ([5, 2, 4, 1, 3, 2] : List ℕ))).toList = [1, 2, 2, 3, 4, 5] := by
  rw [OEIList.toList_eq_insertionSort (xs := EIList.ofList ([5, 2, 4, 1, 3, 2] : List ℕ))]
  simp [List.insertionSort_cons, List.insertionSort_nil, List.orderedInsert_cons,
    List.orderedInsert_nil]

end HeapLinearOrder

end Papers.arxiv_2412_08362

end

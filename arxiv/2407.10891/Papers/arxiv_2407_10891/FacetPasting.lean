module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Astra Kolomatskaia, "You Wouldn't
   Permutahedron", arXiv:2407.10891, https://arxiv.org/abs/2407.10891. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10891.Combinatorics
public import Papers.arxiv_2407_10891.PermWitnesses


/-!
# Strict Associative List Products and Permutahedral Facet Pasting

Formalizes the algebraic and pasting infrastructure underlying the all-orders permutahedral
coherence framework of Kolomatskaia, *You Wouldn't Permutahedron* (`arXiv:2407.10891`):

1. `mulList`: strictly associative product along any nonempty list (`mulList_append`,
   `mulList_flatten`), permutation-invariant in any commutative semigroup (`mulList_perm`,
   `mulFinset`, `mulList_mulFinset_blocks`).
2. `restrictTuple`, `facetEval`, and `facetEval_eq_of_refines`: evaluation of an all-orders cube
   family along any permutahedron facet `F : PermFacet n` and boundary-pasting consistency across
   refinements `F.Refines G`.

All theorems are proved under standard Lean axioms.

## Main declarations

* `facet_ne_nil`, `facet_attach_map_ne_nil`.
* `mulList`, `mulList_congr`, `mulList_singleton`, `mulList_pair`, `mulList_cons_of_ne_nil`,
  `mulList_append`, `mulList_flatten`, `mulList_perm`, `mulList_leftProj`, `mulFinset`,
  `mulFinset_def`, `mulList_mulFinset_blocks`.
* `restrictTuple`, `restrictTuple_apply`, `facetEval`, `facetEval_def`,
  `orderIsoOfFin_comp_map_block`, `facetEval_eq_of_refines`.

## Source correspondence

* Interlude (`main.tex`, lines 568–614) and Part II Finale (`main.tex`, lines 752–766):
  strictly associative multi-fold products `mulList` and facet boundary pasting
  `facetEval_eq_of_refines`.
-/

namespace Papers.arxiv_2407_10891

universe u

public noncomputable section

open scoped Topology
open PermFacet

/-- Every permutahedron facet has a nonempty block list. -/
theorem facet_ne_nil {n : ℕ} (F : PermFacet n) : F.1 ≠ [] :=
  List.ne_nil_of_length_pos F.length_pos

/-- Mapping over `F.1.attach` produces a nonempty list. -/
theorem facet_attach_map_ne_nil {n : ℕ} {α : Type*} (F : PermFacet n)
    (f : {B : Finset (Fin (n + 1)) // B ∈ F.1} → α) :
    F.1.attach.map f ≠ [] := by
  intro h
  have hl := congrArg List.length h
  simp only [List.length_map, List.length_attach, List.length_nil] at hl
  exact F.length_pos.ne' hl

/-! ### Section 1: Strictly Associative Nonempty List Multiplication -/

section MulList

variable {X : Type u}

/-- Iterated right-associated product of a nonempty list under `μ : X → X → X`. -/
def mulList (μ : X → X → X) : (l : List X) → l ≠ [] → X
  | [x], _ => x
  | x :: y :: rest, _ => μ x (mulList μ (y :: rest) (List.cons_ne_nil _ _))

/-- Congruence for `mulList` across equal nonempty lists. -/
theorem mulList_congr (μ : X → X → X) {l₁ l₂ : List X} (heq : l₁ = l₂) (h₁ : l₁ ≠ []) :
    mulList μ l₁ h₁ = mulList μ l₂ (heq ▸ h₁) := by
  subst heq; rfl

@[simp] theorem mulList_singleton (μ : X → X → X) (x : X) :
    mulList μ [x] (List.cons_ne_nil _ _) = x := by rfl


/-- Product of a two-element list under `μ`. -/
@[simp] theorem mulList_pair (μ : X → X → X) (x y : X) :
    mulList μ [x, y] (List.cons_ne_nil _ _) = μ x y := by rfl
theorem mulList_cons_of_ne_nil (μ : X → X → X) (x : X) {l : List X} (hl : l ≠ []) :
    mulList μ (x :: l) (List.cons_ne_nil _ _) = μ x (mulList μ l hl) := by
  cases l with
  | nil => exact (hl rfl).elim
  | cons y rest => rfl

/-- Strict associativity of `mulList` over list concatenation. -/
theorem mulList_append (μ : X → X → X) (hassoc : ∀ x y z : X, μ (μ x y) z = μ x (μ y z))
    {l₁ l₂ : List X} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    mulList μ (l₁ ++ l₂) (List.append_ne_nil_of_left_ne_nil h₁ l₂) =
      μ (mulList μ l₁ h₁) (mulList μ l₂ h₂) := by
  induction l₁ with
  | nil => exact (h₁ rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil =>
      exact (mulList_congr μ List.singleton_append _).trans (mulList_cons_of_ne_nil μ x h₂)
    | cons y rest =>
      have hne : y :: rest ≠ [] := List.cons_ne_nil _ _
      have hne' : y :: rest ++ l₂ ≠ [] := List.append_ne_nil_of_left_ne_nil hne l₂
      refine (mulList_congr μ List.cons_append _).trans ?_
      rw [mulList_cons_of_ne_nil μ x hne', ih hne, mulList_cons_of_ne_nil μ x hne, hassoc]

/-- Strict associativity of `mulList` over flattening a nonempty list of nonempty lists. -/
theorem mulList_flatten (μ : X → X → X) (hassoc : ∀ x y z : X, μ (μ x y) z = μ x (μ y z))
    (L : List (List X)) (hL : L ≠ []) (hmem : ∀ l ∈ L, l ≠ []) :
    mulList μ L.flatten (by
      cases L with
      | nil => exact (hL rfl).elim
      | cons l ls =>
        rw [List.flatten_cons]
        exact List.append_ne_nil_of_left_ne_nil (hmem l List.mem_cons_self) _) =
      mulList μ (L.attach.map fun ⟨l, hl⟩ ↦ mulList μ l (hmem l hl)) (by simp [hL]) := by
  induction L with
  | nil => exact (hL rfl).elim
  | cons l ls ih =>
    cases ls with
    | nil =>
      refine (mulList_congr μ (by simp : [l].flatten = l) _).trans ?_
      simp
    | cons l₂ ls' =>
      have hls : l₂ :: ls' ≠ [] := List.cons_ne_nil _ _
      have hmem' : ∀ m ∈ l₂ :: ls', m ≠ [] := fun m hm ↦ hmem m (List.mem_cons_of_mem l hm)
      have hflat : (l₂ :: ls').flatten ≠ [] := by
        rw [List.flatten_cons]
        exact List.append_ne_nil_of_left_ne_nil (hmem' l₂ List.mem_cons_self) _
      refine (mulList_congr μ List.flatten_cons _).trans ?_
      rw [mulList_append μ hassoc (hmem l List.mem_cons_self) hflat, ih hls hmem']
      have hmap : ((l :: l₂ :: ls').attach.map fun ⟨m, hm⟩ ↦ mulList μ m (hmem m hm)) =
          mulList μ l (hmem l List.mem_cons_self) ::
            ((l₂ :: ls').attach.map fun ⟨m, hm⟩ ↦ mulList μ m (hmem' m hm)) := by
        simp [List.attach_cons]
      have hne_tail :
          ((l₂ :: ls').attach.map fun ⟨m, hm⟩ ↦ mulList μ m (hmem' m hm)) ≠ [] := by
        simp
      exact (mulList_cons_of_ne_nil μ _ hne_tail).symm.trans (mulList_congr μ hmap.symm _)

/-- In any commutative semigroup, `mulList (· * ·)` is invariant under list permutations. -/
theorem mulList_perm [CommSemigroup X] {l₁ l₂ : List X} (hp : l₁.Perm l₂) (h₁ : l₁ ≠ []) :
    mulList (· * ·) l₁ h₁ = mulList (· * ·) l₂ (fun h ↦
      h₁ (List.eq_nil_of_length_eq_zero (hp.length_eq.trans (by simp [h])))) := by
  induction hp with
  | nil => exact (h₁ rfl).elim
  | @cons x l₁ l₂ hp ih =>
    cases l₁ with
    | nil =>
      obtain rfl : l₂ = [] := hp.nil_eq.symm
      rfl
    | cons y rest =>
      have h1 : y :: rest ≠ [] := List.cons_ne_nil _ _
      have h2 : l₂ ≠ [] := fun h ↦
        h1 (List.eq_nil_of_length_eq_zero (hp.length_eq.trans (by simp [h])))
      rw [mulList_cons_of_ne_nil _ x h1, mulList_cons_of_ne_nil _ x h2, ih h1]
  | @swap x y l =>
    cases l with
    | nil => exact mul_comm y x
    | cons z rest =>
      have hne : z :: rest ≠ [] := List.cons_ne_nil _ _
      rw [mulList_cons_of_ne_nil _ y (List.cons_ne_nil _ _),
        mulList_cons_of_ne_nil _ x hne,
        mulList_cons_of_ne_nil _ x (List.cons_ne_nil _ _),
        mulList_cons_of_ne_nil _ y hne, mul_left_comm]
  | @trans l₁ l₂ l₃ hp₁ hp₂ ih₁ ih₂ =>
    exact (ih₁ h₁).trans (ih₂ fun h ↦
      h₁ (List.eq_nil_of_length_eq_zero (hp₁.length_eq.trans (by simp [h]))))

/-- For the left-projection semigroup `leftProjMul`, `mulList` returns the head element. -/
@[simp] theorem mulList_leftProj (x : ℝ) (l : List ℝ) :
    mulList leftProjMul (x :: l) (List.cons_ne_nil _ _) = x := by
  cases l with
  | nil => rfl
  | cons y rest => rfl

/-- Ordered product of `v` over a nonempty finite subset `B` of a linearly ordered type in any
commutative semigroup. -/
def mulFinset [CommSemigroup X] {α : Type*} [LinearOrder α] (v : α → X)
    (B : Finset α) (hB : B.Nonempty) : X :=
  mulList (· * ·) ((B.sort (· ≤ ·)).map v) (by
    intro h
    have h0 : B.sort (· ≤ ·) = [] := List.map_eq_nil_iff.1 h
    rcases hB with ⟨a, ha⟩
    have : a ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 ha
    rw [h0] at this; exact List.not_mem_nil this)

/-- Definitional unfolding lemma for `mulFinset`. -/
theorem mulFinset_def [CommSemigroup X] {α : Type*} [LinearOrder α] (v : α → X)
    (B : Finset α) (hB : B.Nonempty) :
    mulFinset v B hB = mulList (· * ·) ((B.sort (· ≤ ·)).map v) (by
      intro h
      have h0 : B.sort (· ≤ ·) = [] := List.map_eq_nil_iff.1 h
      rcases hB with ⟨a, ha⟩
      have : a ∈ B.sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 ha
      rw [h0] at this; exact List.not_mem_nil this) := by rfl

private theorem sort_orderIsoOfFin_eq {n : ℕ} (B : Finset (Fin (n + 1))) (hB : B.Nonempty) :
    (B.sort (· ≤ ·)) =
      (List.finRange ((B.card - 1) + 1)).map
        (fun m ↦ (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1) := by
  have hcard : B.card = (B.card - 1) + 1 := by have := hB.card_pos; omega
  set e : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin hcard
  have hperm : (B.sort (· ≤ ·)).Perm
      ((List.finRange ((B.card - 1) + 1)).map fun m ↦ (e m).1) := by
    refine (List.perm_ext_iff_of_nodup (B.sort_nodup (· ≤ ·)) ?_).2 fun x ↦ ?_
    · exact (List.nodup_finRange _).map fun a b hab ↦ e.injective (Subtype.ext hab)
    · simp only [Finset.mem_sort, List.mem_map, List.mem_finRange, true_and]
      exact ⟨fun hx ↦ ⟨e.symm ⟨x, hx⟩, by simp⟩, fun ⟨m, hm⟩ ↦ hm ▸ (e m).2⟩
  exact hperm.eq_of_pairwise' (B.pairwise_sort (· ≤ ·))
    (by rw [List.pairwise_map]; exact (List.pairwise_lt_finRange _).imp fun h ↦ (e.strictMono h).le)

private theorem getElem_map_attach {α β : Type*} (L : List α)
    (f : {x // x ∈ L} → β) (i : ℕ) (hi : i < (L.attach.map f).length) :
    (L.attach.map f)[i] = f ⟨L[i]'(by simpa using hi), List.getElem_mem _⟩ := by
  rw [List.getElem_map, List.getElem_attach]

/-- In any commutative semigroup, the product of `mulFinset` across the blocks of an ordered
partition `F : PermFacet n` equals `mulFinset v Finset.univ`. -/
theorem mulList_mulFinset_blocks [CommSemigroup X]
    {n : ℕ} (F : PermFacet n) (v : Fin (n + 1) → X) :
    mulList (· * ·)
      (F.1.attach.map fun ⟨B, hB⟩ ↦ mulFinset v B (F.nonempty_of_mem hB))
      (facet_attach_map_ne_nil F _) =
      mulFinset v Finset.univ Finset.univ_nonempty := by
  have hmem : ∀ l ∈ F.1.map (fun B ↦ (B.sort (· ≤ ·)).map v), l ≠ [] := by
    intro l hl
    rcases List.mem_map.1 hl with ⟨B, hB, rfl⟩
    intro h
    have h0 : B.sort (· ≤ ·) = [] := List.map_eq_nil_iff.1 h
    rcases F.nonempty_of_mem hB with ⟨a, ha⟩
    have := (Finset.mem_sort (· ≤ ·)).2 ha
    rw [h0] at this; exact List.not_mem_nil this
  have hLne : F.1.map (fun B ↦ (B.sort (· ≤ ·)).map v) ≠ [] := by
    simp [facet_ne_nil F]
  have hflat_ne : (F.1.map (fun B ↦ (B.sort (· ≤ ·)).map v)).flatten ≠ [] := by
    rcases List.exists_cons_of_ne_nil (facet_ne_nil F) with ⟨B, Bs, hF⟩
    rw [hF, List.map_cons, List.flatten_cons]
    exact List.append_ne_nil_of_left_ne_nil
      (hmem _ (List.mem_map.2 ⟨B, by rw [hF]; exact List.mem_cons_self, rfl⟩)) _
  have hflat_eq :
      mulList (· * ·) (F.1.map (fun B ↦ (B.sort (· ≤ ·)).map v)).flatten hflat_ne =
        mulList (· * ·)
          (F.1.attach.map fun ⟨B, hB⟩ ↦ mulFinset v B (F.nonempty_of_mem hB))
          (facet_attach_map_ne_nil F _) := by
    rw [mulList_flatten (· * ·) mul_assoc _ hLne hmem]
    refine mulList_congr (· * ·) ?_ _
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    simp [mulFinset]
  rw [← hflat_eq, mulFinset]
  have hflat_map :
      (F.1.map (fun B ↦ (B.sort (· ≤ ·)).map v)).flatten =
        (F.1.map (fun B ↦ B.sort (· ≤ ·))).flatten.map v := by
    rw [List.map_flatten, List.map_map]; rfl
  have hperm_idx :
      (F.1.map (fun B ↦ B.sort (· ≤ ·))).flatten.Perm
        ((Finset.univ : Finset (Fin (n + 1))).sort (· ≤ ·)) := by
    have hnodup : (F.1.map (fun B ↦ B.sort (· ≤ ·))).flatten.Nodup := by
      rw [List.nodup_flatten]
      refine ⟨fun l hl ↦ ?_, ?_⟩
      · rcases List.mem_map.1 hl with ⟨B, _, rfl⟩; exact B.sort_nodup (· ≤ ·)
      · rw [List.pairwise_map]
        exact F.pairwise_disjoint.imp fun hdisj x hx₁ hx₂ ↦
          Finset.disjoint_left.1 hdisj ((Finset.mem_sort _).1 hx₁) ((Finset.mem_sort _).1 hx₂)
    refine (List.perm_ext_iff_of_nodup hnodup (Finset.univ.sort_nodup (· ≤ ·))).2 fun x ↦ ?_
    simp only [List.mem_flatten, List.mem_map, Finset.mem_sort, Finset.mem_univ, iff_true]
    exact ⟨F.1[F.blockIdx x].sort (· ≤ ·),
      ⟨F.1[F.blockIdx x], List.getElem_mem _, rfl⟩,
      (Finset.mem_sort _).2 (F.mem_getElem_blockIdx x)⟩
  have hperm :
      (F.1.map (fun B ↦ (B.sort (· ≤ ·)).map v)).flatten.Perm
        (((Finset.univ : Finset (Fin (n + 1))).sort (· ≤ ·)).map v) := by
    rw [hflat_map]; exact hperm_idx.map v
  exact mulList_perm hperm hflat_ne

end MulList

/-! ### Section 2: Facet Evaluation and Boundary-Pasting Consistency -/

/-- Restriction of an `(n + 1)`-tuple of points `v : Fin (n + 1) → X` to a nonempty block
`B : Finset (Fin (n + 1))` in increasing order via `B.orderIsoOfFin`. -/
def restrictTuple {X : Type u} {n : ℕ} (v : Fin (n + 1) → X) {B : Finset (Fin (n + 1))}
    (hB : B.Nonempty) : Fin ((B.card - 1) + 1) → X :=
  fun m ↦ v (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1

@[simp] theorem restrictTuple_apply {X : Type u} {n : ℕ} (v : Fin (n + 1) → X)
    {B : Finset (Fin (n + 1))} (hB : B.Nonempty) (m : Fin ((B.card - 1) + 1)) :
    restrictTuple v hB m = v (B.orderIsoOfFin (by have := hB.card_pos; omega) m).1 := by rfl

section FacetEval

variable {X : Type u} [TopologicalSpace X]

/-- Evaluation of an all-orders cube family `σ` along the blocks of `F : PermFacet n`
at a point `p ∈ F.closedRegion`: take the strictly associative product `mulList μ` of
`σ (B.card - 1) (restrictTuple v hB) (F.blockLocalPoint hB p hp)` over all `B ∈ F.1`. -/
def facetEval (μ : X → X → X) (σ : ∀ k, (Fin (k + 1) → X) → C(MooreCube k, X))
    {n : ℕ} (F : PermFacet n) (v : Fin (n + 1) → X)
    (p : MooreCube n) (hp : p ∈ F.closedRegion) : X :=
  mulList μ
    (F.1.attach.map fun ⟨B, hB⟩ ↦
      σ (B.card - 1) (restrictTuple v (F.nonempty_of_mem hB)) (F.blockLocalPoint hB p hp))
    (facet_attach_map_ne_nil F _)

/-- Unfolding equation for `facetEval`. -/
theorem facetEval_def (μ : X → X → X) (σ : ∀ k, (Fin (k + 1) → X) → C(MooreCube k, X))
    {n : ℕ} (F : PermFacet n) (v : Fin (n + 1) → X)
    (p : MooreCube n) (hp : p ∈ F.closedRegion) :
    facetEval μ σ F v p hp =
      mulList μ
        (F.1.attach.map fun ⟨B, hB⟩ ↦
          σ (B.card - 1) (restrictTuple v (F.nonempty_of_mem hB)) (F.blockLocalPoint hB p hp))
        (facet_attach_map_ne_nil F _) := by rfl

private theorem orderIsoOfFin_val_congr {n : ℕ} {A₁ A₂ : Finset (Fin (n + 1))} (hA : A₁ = A₂)
    (h₁ : A₁.Nonempty) (h₂ : A₂.Nonempty) (m : Fin ((A₁.card - 1) + 1)) :
    (A₁.orderIsoOfFin (k := (A₁.card - 1) + 1) (by have := h₁.card_pos; omega) m).1 =
      (A₂.orderIsoOfFin (k := (A₂.card - 1) + 1) (by have := h₂.card_pos; omega)
        (Fin.cast (by rw [hA]) m)).1 := by
  subst hA; rfl

/-- Order-isomorphism composition along an order-preserving image of a nonempty block `C ⊆ Fin |B|`
into `B ⊆ Fin (n + 1)`. -/
theorem orderIsoOfFin_comp_map_block {n : ℕ} {B : Finset (Fin (n + 1))} (hB : B.Nonempty)
    {C : Finset (Fin ((B.card - 1) + 1))} (hC : C.Nonempty) :
    let eB := B.orderIsoOfFin (by have := hB.card_pos; omega)
    let D : Finset (Fin (n + 1)) :=
      C.map ⟨fun m ↦ (eB m).1, fun a b h ↦ eB.injective (Subtype.ext h)⟩
    ∀ m : Fin ((C.card - 1) + 1),
      (eB (C.orderIsoOfFin (k := (C.card - 1) + 1) (by have := hC.card_pos; omega) m).1).1 =
        (D.orderIsoOfFin (k := (D.card - 1) + 1)
          (by rw [Finset.card_map]; have := hC.card_pos; omega)
          (Fin.cast (m := (D.card - 1) + 1) (by rw [Finset.card_map]) m)).1 := by
  intro eB D
  have hDcard : D.card = C.card := Finset.card_map _
  set eC := C.orderIsoOfFin (k := (C.card - 1) + 1) (by have := hC.card_pos; omega)
  set eD := D.orderIsoOfFin (k := (D.card - 1) + 1) (by rw [hDcard]; have := hC.card_pos; omega)
  let f : Fin ((C.card - 1) + 1) → D := fun m ↦
    ⟨(eB (eC m).1).1, by
      simp only [D, Finset.mem_map]
      exact ⟨(eC m).1, (eC m).2, rfl⟩⟩
  have hstrict : StrictMono f := fun a b hab ↦ eB.strictMono (eC.strictMono hab)
  have hsurj : Function.Surjective f := by
    rintro ⟨x, hx⟩
    simp only [D, Finset.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩
    exact ⟨eC.symm ⟨y, hy⟩, Subtype.ext (by simp [f]; rfl)⟩
  let iso : Fin ((C.card - 1) + 1) ≃o D := hstrict.orderIsoOfSurjective f hsurj
  intro m
  have huniq : iso.trans eD.symm = Fin.castOrderIso (by rw [hDcard]) :=
    Subsingleton.elim _ _
  have h1 := congrArg (fun g : Fin ((C.card - 1) + 1) ≃o Fin ((D.card - 1) + 1) ↦ (eD (g m)).1)
    huniq
  simpa [iso, f, OrderIso.trans_apply] using h1

private theorem map_val_filter_attach {α : Type*} (L : List α) (P : α → Bool) :
    (L.attach.filter fun x ↦ P x.1).map Subtype.val = L.filter P := by
  induction L with
  | nil => rfl
  | cons a as ih =>
    simp only [List.attach_cons, List.filter_cons]
    cases h : P a <;> simp [List.filter_map, Function.comp_def, List.map_map, ih]

private theorem refines_exists_block_subset {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G) :
    ∀ D ∈ F.1, ∃ i : Fin G.1.length, D ⊆ G.1[i.val] := by
  intro D hD
  rcases F.nonempty_of_mem hD with ⟨x, hx⟩
  refine ⟨G.blockIdx x, fun y hy ↦ ?_⟩
  rcases List.getElem_of_mem hD with ⟨r, hr, rfl⟩
  have hFeq : F.blockIdx y = F.blockIdx x := by
    rw [F.blockIdx_eq_of_mem (i := ⟨r, hr⟩) hy, F.blockIdx_eq_of_mem (i := ⟨r, hr⟩) hx]
  exact (G.mem_getElem_iff_eq_blockIdx).2 (hFG.blockIdx_eq_of_eq hFeq)

private theorem refines_flatten_filter_attach {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G) :
    (G.1.attach.map fun ⟨B, _⟩ ↦
      F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).flatten = F.1.attach := by
  have hsub_G := refines_exists_block_subset hFG
  have hmono : ∀ (i₁ i₂ : Fin F.1.length), i₁.val < i₂.val →
      ∀ (j₁ j₂ : Fin G.1.length), F.1[i₁.val] ⊆ G.1[j₁.val] → F.1[i₂.val] ⊆ G.1[j₂.val] →
        j₁.val ≤ j₂.val := by
    intro i₁ i₂ hlt j₁ j₂ h1 h2
    rcases F.nonempty_of_mem (List.getElem_mem i₁.isLt) with ⟨x₁, hx₁⟩
    rcases F.nonempty_of_mem (List.getElem_mem i₂.isLt) with ⟨x₂, hx₂⟩
    have hFlt : (F.blockIdx x₁).val < (F.blockIdx x₂).val := by
      rw [F.blockIdx_eq_of_mem hx₁, F.blockIdx_eq_of_mem hx₂]; exact hlt
    have hG1 : G.blockIdx x₁ = j₁ := G.blockIdx_eq_of_mem (h1 hx₁)
    have hG2 : G.blockIdx x₂ = j₂ := G.blockIdx_eq_of_mem (h2 hx₂)
    have hGle := hFG.blockIdx_le_of_le hFlt.le
    rw [hG1, hG2] at hGle; exact hGle
  let idxOf : {D // D ∈ F.1} → ℕ := fun d ↦
    (F.blockIdx (F.nonempty_of_mem d.2).choose).val
  have hidx_get : ∀ (i : ℕ) (hi : i < F.1.length),
      idxOf ⟨F.1[i], List.getElem_mem hi⟩ = i := fun i hi ↦ by
    simp only [idxOf]
    have := F.blockIdx_eq_of_mem (i := ⟨i, hi⟩)
      (F.nonempty_of_mem (List.getElem_mem hi)).choose_spec
    exact congrArg Fin.val this
  have hidx_inj : Function.Injective idxOf := by
    intro ⟨D₁, hD₁⟩ ⟨D₂, hD₂⟩ h
    rcases List.getElem_of_mem hD₁ with ⟨i₁, hi₁, rfl⟩
    rcases List.getElem_of_mem hD₂ with ⟨i₂, hi₂, rfl⟩
    rw [hidx_get i₁ hi₁, hidx_get i₂ hi₂] at h
    subst h; rfl
  have hsorted_F : F.1.attach.Pairwise (fun a b ↦ idxOf a < idxOf b) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_attach]
    rw [hidx_get i (by simpa using hi), hidx_get j (by simpa using hj)]
    exact hij
  have hsorted_lhs :
      (G.1.attach.map fun ⟨B, _⟩ ↦
        F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).flatten.Pairwise
          (fun a b ↦ idxOf a < idxOf b) := by
    rw [List.pairwise_flatten]
    refine ⟨fun l hl ↦ ?_, ?_⟩
    · rcases List.mem_map.1 hl with ⟨_, _, rfl⟩; exact hsorted_F.filter _
    · rw [List.pairwise_map, List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hij a ha b hb
      simp only [List.getElem_attach] at ha hb
      have hi₁' : i₁ < G.1.length := by simpa using hi₁
      have hi₂' : i₂ < G.1.length := by simpa using hi₂
      have ha_sub : a.1 ⊆ G.1[i₁]'hi₁' := of_decide_eq_true (List.mem_filter.1 ha).2
      have hb_sub : b.1 ⊆ G.1[i₂]'hi₂' := of_decide_eq_true (List.mem_filter.1 hb).2
      rcases List.getElem_of_mem a.2 with ⟨r₁, hr₁, hreq₁⟩
      rcases List.getElem_of_mem b.2 with ⟨r₂, hr₂, hreq₂⟩
      have ha' : a = ⟨F.1[r₁], List.getElem_mem hr₁⟩ := Subtype.ext hreq₁.symm
      have hb' : b = ⟨F.1[r₂], List.getElem_mem hr₂⟩ := Subtype.ext hreq₂.symm
      rw [ha', hb', hidx_get r₁ hr₁, hidx_get r₂ hr₂]
      by_contra hge
      rcases lt_or_eq_of_le (Nat.le_of_not_lt hge) with hlt | heq
      · have hle := hmono ⟨r₂, hr₂⟩ ⟨r₁, hr₁⟩ hlt ⟨i₂, hi₂'⟩ ⟨i₁, hi₁'⟩
          (hreq₂ ▸ hb_sub) (hreq₁ ▸ ha_sub)
        dsimp at hle; omega
      · subst heq
        rcases F.nonempty_of_mem (List.getElem_mem hr₁) with ⟨x, hx⟩
        have hdisj := List.pairwise_iff_getElem.1 G.pairwise_disjoint i₁ i₂ hi₁' hi₂' hij
        exact Finset.disjoint_left.1 hdisj (ha_sub (hreq₁ ▸ hx)) (hb_sub (hreq₂ ▸ hx))
  have hperm_lhs :
      (G.1.attach.map fun ⟨B, _⟩ ↦
        F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).flatten.Perm F.1.attach := by
    refine (List.perm_ext_iff_of_nodup
      (hsorted_lhs.imp fun h heq ↦ (ne_of_lt h) (congrArg idxOf heq))
      (hsorted_F.imp fun h heq ↦ (ne_of_lt h) (congrArg idxOf heq))).2 fun d ↦ ?_
    simp only [List.mem_flatten, List.mem_map, List.mem_attach, true_and, iff_true]
    rcases hsub_G d.1 d.2 with ⟨i, hi⟩
    refine ⟨F.1.attach.filter fun e ↦ decide (e.1 ⊆ G.1[i.val]),
      ⟨⟨G.1[i.val], List.getElem_mem i.isLt⟩, rfl⟩,
      List.mem_filter.2 ⟨List.mem_attach _ d, decide_eq_true hi⟩⟩
  have hmap_idx :
      ((G.1.attach.map fun ⟨B, _⟩ ↦
        F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).flatten).map idxOf =
      F.1.attach.map idxOf :=
    (hperm_lhs.map idxOf).eq_of_pairwise'
      (by rw [List.pairwise_map]; exact hsorted_lhs.imp le_of_lt)
      (by rw [List.pairwise_map]; exact hsorted_F.imp le_of_lt)
  exact List.map_injective_iff.2 hidx_inj hmap_idx

private theorem facetEval_blockList_eq_filter
    (σ : ∀ k, (Fin (k + 1) → X) → C(MooreCube k, X))
    {n : ℕ} {F G : PermFacet n} (hFG : F.Refines G)
    (v : Fin (n + 1) → X) {p : MooreCube n} (hp : p ∈ F.region)
    (hpG : p ∈ G.closedRegion) (B : Finset (Fin (n + 1))) (hB : B ∈ G.1) :
    let hne := G.nonempty_of_mem hB
    let H := F.restrictToBlock hne
    let q := G.blockLocalPoint hB p hpG
    let hq := H.region_subset_closedRegion (blockLocalPoint_mem_restrictToBlock hFG hB hp)
    (H.1.attach.map fun ⟨C, hC⟩ ↦
      σ (C.card - 1) (restrictTuple (restrictTuple v hne) (H.nonempty_of_mem hC))
        (H.blockLocalPoint hC q hq)) =
    (F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).map fun ⟨D, hD⟩ ↦
      σ (D.card - 1) (restrictTuple v (F.nonempty_of_mem hD))
        (F.blockLocalPoint hD p (F.region_subset_closedRegion hp)) := by
  intro hne H q hq
  have hsub_G := refines_exists_block_subset hFG
  set eB : Fin ((B.card - 1) + 1) ≃o B := B.orderIsoOfFin (by have := hne.card_pos; omega)
  have hD_sub_or_disj : ∀ D ∈ F.1, D ⊆ B ∨ Disjoint D B := by
    intro D hD
    rcases hsub_G D hD with ⟨i, hi⟩
    rcases List.getElem_of_mem hB with ⟨j, hj, rfl⟩
    by_cases hij : i.val = j
    · exact Or.inl (hij ▸ hi)
    · right
      have hdisj : Disjoint G.1[i.val] G.1[j] := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact List.pairwise_iff_getElem.1 G.pairwise_disjoint _ _ i.isLt hj hlt
        · exact (List.pairwise_iff_getElem.1 G.pairwise_disjoint _ _ hj i.isLt hlt).symm
      exact hdisj.mono_left hi
  have hH_blocks : H.1 =
      (F.1.filter fun D ↦ decide (D ⊆ B)).map (pullBlock fun m ↦ (eB m).1) := by
    rw [show H = pullFacet (fun m ↦ (eB m).1) F from F.restrictToBlock_def hne, pullFacet_val]
    have hstep : ∀ L : List (Finset (Fin (n + 1))),
        (∀ D ∈ L, D.Nonempty) → (∀ D ∈ L, D ⊆ B ∨ Disjoint D B) →
        ((L.map (pullBlock fun m ↦ (eB m).1)).filter fun C ↦ decide C.Nonempty) =
          (L.filter fun D ↦ decide (D ⊆ B)).map (pullBlock fun m ↦ (eB m).1) := by
      intro L hLne hLs
      induction L with
      | nil => rfl
      | cons D Ds ih =>
        have hDne := hLne D List.mem_cons_self
        have hDsne : ∀ E ∈ Ds, E.Nonempty := fun E hE ↦ hLne E (List.mem_cons_of_mem D hE)
        have hDss : ∀ E ∈ Ds, E ⊆ B ∨ Disjoint E B :=
          fun E hE ↦ hLs E (List.mem_cons_of_mem D hE)
        rcases hLs D List.mem_cons_self with hsub | hdisj
        · have hpre : (pullBlock (fun m ↦ (eB m).1) D).Nonempty := by
            rcases hDne with ⟨x, hx⟩
            exact ⟨eB.symm ⟨x, hsub hx⟩, (mem_pullBlock _ _ _).2 (by simp [hx])⟩
          simp [List.map_cons, hsub, hpre, ih hDsne hDss]
        · have hnot : ¬ D ⊆ B := fun hsub ↦ by
            rcases hDne with ⟨x, hx⟩
            exact Finset.disjoint_left.1 hdisj hx (hsub hx)
          have hpre : ¬ (pullBlock (fun m ↦ (eB m).1) D).Nonempty := by
            rintro ⟨m, hm⟩
            exact Finset.disjoint_left.1 hdisj ((mem_pullBlock _ _ _).1 hm) (eB m).2
          simp [List.map_cons, hnot, hpre, ih hDsne hDss]
    exact hstep F.1 (fun D hD ↦ F.nonempty_of_mem hD) hD_sub_or_disj
  have hfl := map_val_filter_attach F.1 (fun D ↦ decide (D ⊆ B))
  have hlen_eq : H.1.length = (F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).length := by
    rw [hH_blocks, List.length_map, ← hfl, List.length_map]
  refine List.ext_getElem (by simp [hlen_eq]) fun i hi₁ hi₂ ↦ ?_
  have hiH : i < H.1.length := by simpa using hi₁
  have hiF : i < (F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).length := by simpa using hi₂
  rw [getElem_map_attach, List.getElem_map]
  let Dsub := (F.1.attach.filter fun x ↦ decide (x.1 ⊆ B))[i]'hiF
  let D := Dsub.1
  have hDmem : D ∈ F.1 := Dsub.2
  have hDsubB : D ⊆ B := of_decide_eq_true (List.mem_filter.1 (List.getElem_mem hiF)).2
  have hDget : (F.1.filter fun E ↦ decide (E ⊆ B))[i]'(by rw [← hfl, List.length_map]; exact hiF) =
      D := by
    have h1 : ((F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).map Subtype.val)[i]'(by
        rw [List.length_map]; exact hiF) = D := by
      rw [List.getElem_map]
    simpa [hfl] using h1
  let C := H.1[i]'hiH
  have hCmem : C ∈ H.1 := List.getElem_mem hiH
  have hCi_eq : C = pullBlock (fun m ↦ (eB m).1) D := by
    have hHget : C = ((F.1.filter fun E ↦ decide (E ⊆ B)).map
        (pullBlock fun m ↦ (eB m).1))[i]'(by rw [← hH_blocks]; exact hiH) := by
      simp [C, hH_blocks]
    rw [hHget, List.getElem_map, hDget]
  have heB_inj : Function.Injective (fun m ↦ (eB m).1) :=
    fun a b h ↦ eB.injective (Subtype.ext h)
  have hD_map : D = C.map ⟨fun m ↦ (eB m).1, heB_inj⟩ := by
    ext x
    constructor
    · intro hx
      refine Finset.mem_map.2 ⟨eB.symm ⟨x, hDsubB hx⟩, ?_, ?_⟩
      · rw [hCi_eq, mem_pullBlock]; simpa using hx
      · simp
    · intro hx
      rcases Finset.mem_map.1 hx with ⟨m, hm, rfl⟩
      exact (mem_pullBlock _ _ _).1 (hCi_eq ▸ hm)
  have hcard_eq : C.card = D.card := by rw [hD_map, Finset.card_map]
  have hdim_eq : C.card - 1 = D.card - 1 := by omega
  have hcast_eq : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂)
      (w₁ : Fin (k₁ + 1) → X) (w₂ : Fin (k₂ + 1) → X)
      (q₁ : MooreCube k₁) (q₂ : MooreCube k₂),
      (∀ m : Fin (k₁ + 1), w₁ m = w₂ (Fin.cast (by omega) m)) →
      (∀ j : Fin k₁, (q₁ j : ℝ) = (q₂ (Fin.cast hk j) : ℝ)) →
      σ k₁ w₁ q₁ = σ k₂ w₂ q₂ := by
    intro k₁ k₂ hk w₁ w₂ q₁ q₂ hw hq'
    subst hk
    rw [show w₁ = w₂ from funext hw, show q₁ = q₂ from funext fun j ↦ MooreInterval.ext (hq' j)]
  refine hcast_eq (C.card - 1) (D.card - 1) hdim_eq _ _ _ _ ?_ ?_
  · intro m
    simp only [restrictTuple_apply]
    have hord := orderIsoOfFin_comp_map_block hne (H.nonempty_of_mem hCmem) m
    have hcongr := orderIsoOfFin_val_congr hD_map.symm
      (H.nonempty_of_mem hCmem).map (F.nonempty_of_mem hDmem)
      (Fin.cast (by rw [Finset.card_map]) m)
    exact congrArg v (hord.trans (hcongr.trans (by congr 2)))
  · intro j
    simp only [coe_blockLocalPoint, q]
    set k_H := H.blockCoordIdx hCmem j
    set j_G := G.blockCoordIdx hB k_H
    set j_F := F.blockCoordIdx hDmem (Fin.cast hdim_eq j)
    have hcoord : j_G = j_F := by
      have hlet : letterOfCoord n j_G = letterOfCoord n j_F := by
        rw [G.letterOfCoord_blockCoordIdx hB k_H, H.letterOfCoord_blockCoordIdx hCmem j,
          F.letterOfCoord_blockCoordIdx hDmem (Fin.cast hdim_eq j)]
        have hord := orderIsoOfFin_comp_map_block hne (H.nonempty_of_mem hCmem)
          (letterOfCoord (C.card - 1) j)
        have hcongr := orderIsoOfFin_val_congr hD_map.symm
          (H.nonempty_of_mem hCmem).map (F.nonempty_of_mem hDmem)
          (Fin.cast (by rw [Finset.card_map]) (letterOfCoord (C.card - 1) j))
        refine hord.trans (hcongr.trans ?_)
        congr 2; ext; simp [letterOfCoord_val, hcard_eq]
      have hval := congrArg Fin.val hlet
      simp only [letterOfCoord_val] at hval
      exact Fin.ext (by omega)
    have hleft : F.leftCount j_F = G.leftCount j_G + H.leftCount k_H := by
      rw [← hcoord, leftCount_eq_card_filter, leftCount_eq_card_filter, leftCount_eq_card_filter]
      set a := letterOfCoord n j_G
      have ha_eq : a = (eB (letterOfCoord (B.card - 1) k_H)).1 :=
        G.letterOfCoord_blockCoordIdx hB k_H
      rcases List.getElem_of_mem hB with ⟨iB, hiB, rfl⟩
      have hGidx_a : G.blockIdx a = ⟨iB, hiB⟩ :=
        G.blockIdx_eq_of_mem (ha_eq ▸ (eB (letterOfCoord (G.1[iB].card - 1) k_H)).2)
      have hdisj : Disjoint
          (Finset.univ.filter fun x : Fin (n + 1) ↦
            a < x ∧ (G.blockIdx x).val < (G.blockIdx a).val)
          (Finset.univ.filter fun x : Fin (n + 1) ↦
            x ∈ G.1[iB] ∧ a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val) := by
        rw [Finset.disjoint_filter]; intro x _ h1 h2
        have hGx := (G.blockIdx_eq_of_mem (i := ⟨iB, hiB⟩) h2.1).trans hGidx_a.symm
        rw [hGx] at h1; exact lt_irrefl _ h1.2
      have hunion : (Finset.univ.filter fun x : Fin (n + 1) ↦
            a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val) =
          (Finset.univ.filter fun x : Fin (n + 1) ↦
            a < x ∧ (G.blockIdx x).val < (G.blockIdx a).val) ∪
          (Finset.univ.filter fun x : Fin (n + 1) ↦
            x ∈ G.1[iB] ∧ a < x ∧ (F.blockIdx x).val < (F.blockIdx a).val) := by
        ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun ⟨hax, hlt⟩ ↦ ?_,
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨h1, PermFacet.refines_iff.1 hFG x a h2⟩) fun h ↦ h.2⟩
        rcases lt_or_eq_of_le (hFG.blockIdx_le_of_le hlt.le) with hGlt | hGeq
        · exact Or.inl ⟨hax, hGlt⟩
        · exact Or.inr ⟨(G.mem_getElem_iff_eq_blockIdx (i := ⟨iB, hiB⟩)).2
            ((Fin.ext hGeq).trans hGidx_a), hax, hlt⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj]
      congr 1
      refine Finset.card_bij (fun x hx ↦ eB.symm ⟨x, (Finset.mem_filter.1 hx).2.1⟩) ?_ ?_ ?_
      · intro x hx
        rcases (Finset.mem_filter.1 hx).2 with ⟨hxB, hax, hlt⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩
        · have : (eB (letterOfCoord (G.1[iB].card - 1) k_H)).1 <
              (eB (eB.symm ⟨x, hxB⟩)).1 := by simpa [ha_eq] using hax
          exact eB.lt_iff_lt.1 this
        · rw [show H = pullFacet (fun m ↦ (eB m).1) F from F.restrictToBlock_def hne,
            blockIdx_lt_pullFacet_iff]
          simpa [ha_eq] using hlt
      · intro x₁ _ x₂ _ h
        exact congrArg (fun m ↦ (eB m).1) h |> fun h' ↦ by simpa using h'
      · intro m hm
        rcases (Finset.mem_filter.1 hm).2 with ⟨hm1, hm2⟩
        refine ⟨(eB m).1, Finset.mem_filter.2 ⟨Finset.mem_univ _, (eB m).2, ?_, ?_⟩, by simp⟩
        · rw [ha_eq]; exact eB.strictMono hm1
        · rw [show H = pullFacet (fun m ↦ (eB m).1) F from F.restrictToBlock_def hne,
            blockIdx_lt_pullFacet_iff] at hm2
          simpa [ha_eq] using hm2
    rw [hleft, hcoord]; push_cast; ring

/-- **Boundary-pasting consistency**: if a cube family `σ` satisfies the facet-product equations at
all lower dimensions `< n`, then for any strict refinement `F.Refines G` (`G ≠ top n`) and any
interior point `p ∈ F.region`, evaluating `σ` along `G` agrees with evaluating `σ` along `F`. -/
theorem facetEval_eq_of_refines (μ : X → X → X) [IsStrictlyAssociativeMul X μ]
    (σ : ∀ k, (Fin (k + 1) → X) → C(MooreCube k, X))
    {n : ℕ}
    (hσ : ∀ {k : ℕ}, k < n → ∀ (H : PermFacet k) (w : Fin (k + 1) → X) (q : MooreCube k)
      (hq : q ∈ H.closedRegion), σ k w q = facetEval μ σ H w q hq)
    {F G : PermFacet n} (hG : G ≠ PermFacet.top n) (hFG : F.Refines G)
    (v : Fin (n + 1) → X) {p : MooreCube n} (hp : p ∈ F.region) :
    facetEval μ σ G v p (closedRegion_subset_of_refines hFG (F.region_subset_closedRegion hp)) =
      facetEval μ σ F v p (F.region_subset_closedRegion hp) := by
  have hpG : p ∈ G.closedRegion :=
    closedRegion_subset_of_refines hFG (F.region_subset_closedRegion hp)
  have hB_lt : ∀ B ∈ G.1, B.card - 1 < n := by
    intro B hB
    by_contra hge
    have hcard : B.card = n + 1 := by
      have hle : B.card ≤ n + 1 := by simpa using Finset.card_le_univ B
      have hpos := (G.nonempty_of_mem hB).card_pos
      omega
    have hBuniv : B = Finset.univ := Finset.eq_univ_of_card B (by simpa using hcard)
    rcases List.getElem_of_mem hB with ⟨i, hi, rfl⟩
    have hlen1 : G.1.length = 1 := by
      by_contra hne
      have hgt : 1 < G.1.length := by have := G.length_pos; omega
      have hex : ∃ j : Fin G.1.length, j.val ≠ i := by
        by_cases hi0 : i = 0
        · exact ⟨⟨1, hgt⟩, by dsimp; omega⟩
        · exact ⟨⟨0, G.length_pos⟩, by dsimp; omega⟩
      rcases hex with ⟨j, hj⟩
      rcases G.nonempty_of_mem (List.getElem_mem j.isLt) with ⟨x, hx⟩
      have hdisj : Disjoint G.1[i] G.1[j.val] := by
        rcases lt_or_gt_of_ne hj with hlt | hlt
        · exact (List.pairwise_iff_getElem.1 G.pairwise_disjoint _ _ j.isLt hi hlt).symm
        · exact List.pairwise_iff_getElem.1 G.pairwise_disjoint _ _ hi j.isLt hlt
      exact Finset.disjoint_left.1 hdisj (by rw [hBuniv]; exact Finset.mem_univ x) hx
    exact hG (G.eq_top_of_length_eq_one hlen1)
  let blockList : ∀ B : {B // B ∈ G.1}, List X := fun ⟨B, hB⟩ ↦
    let hne := G.nonempty_of_mem hB
    let H := F.restrictToBlock hne
    let q := G.blockLocalPoint hB p hpG
    let hq := H.region_subset_closedRegion (blockLocalPoint_mem_restrictToBlock hFG hB hp)
    H.1.attach.map fun ⟨C, hC⟩ ↦
      σ (C.card - 1) (restrictTuple (restrictTuple v hne) (H.nonempty_of_mem hC))
        (H.blockLocalPoint hC q hq)
  have hbl_ne : ∀ b : {B // B ∈ G.1}, blockList b ≠ [] := fun ⟨B, hB⟩ ↦
    facet_attach_map_ne_nil (F.restrictToBlock (G.nonempty_of_mem hB)) _
  have hflat_ne : (G.1.attach.map blockList).flatten ≠ [] := by
    have hne : G.1.attach.map blockList ≠ [] := facet_attach_map_ne_nil G blockList
    rcases List.exists_cons_of_ne_nil hne with ⟨l, ls, hL⟩
    rw [hL, List.flatten_cons]
    have hl_mem : l ∈ G.1.attach.map blockList := by rw [hL]; exact List.mem_cons_self
    rcases List.mem_map.1 hl_mem with ⟨b, _, rfl⟩
    exact List.append_ne_nil_of_left_ne_nil (hbl_ne b) _
  have hG_eq_flat :
      facetEval μ σ G v p hpG = mulList μ (G.1.attach.map blockList).flatten hflat_ne := by
    symm
    rw [mulList_flatten μ IsStrictlyAssociativeMul.assoc (G.1.attach.map blockList)
      (facet_attach_map_ne_nil G blockList)
      (fun l hl ↦ by rcases List.mem_map.1 hl with ⟨b, _, rfl⟩; exact hbl_ne b)]
    dsimp only [facetEval]
    refine mulList_congr μ ?_ _
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ ↦ ?_
    conv_lhs => rw [getElem_map_attach]
    conv_rhs => rw [getElem_map_attach]
    have hiG : i < G.1.length := by simpa using hi₂
    have hstep := hσ (hB_lt G.1[i] (List.getElem_mem hiG))
      (F.restrictToBlock (G.nonempty_of_mem (List.getElem_mem hiG)))
      (restrictTuple v (G.nonempty_of_mem (List.getElem_mem hiG)))
      (G.blockLocalPoint (List.getElem_mem hiG) p hpG)
      ((F.restrictToBlock _).region_subset_closedRegion
        (blockLocalPoint_mem_restrictToBlock hFG (List.getElem_mem hiG) hp))
    have hbl_get : (G.1.attach.map blockList)[i]'(by simpa using hi₁) =
        blockList ⟨G.1[i]'hiG, List.getElem_mem hiG⟩ := getElem_map_attach G.1 blockList i _
    exact (mulList_congr μ hbl_get _).trans hstep.symm
  rw [hG_eq_flat]
  dsimp only [facetEval]
  refine mulList_congr μ ?_ hflat_ne
  have hstep_map :
      (G.1.attach.map blockList).flatten =
        ((G.1.attach.map fun ⟨B, _⟩ ↦
          F.1.attach.filter fun x ↦ decide (x.1 ⊆ B)).flatten).map fun ⟨D, hD⟩ ↦
            σ (D.card - 1) (restrictTuple v (F.nonempty_of_mem hD))
              (F.blockLocalPoint hD p (F.region_subset_closedRegion hp)) := by
    rw [List.map_flatten, List.map_map]
    congr 1; apply List.map_congr_left
    rintro ⟨B, hB⟩ _; exact facetEval_blockList_eq_filter σ hFG v hp hpG B hB
  rw [hstep_map, refines_flatten_filter_attach hFG]

end FacetEval

end

end Papers.arxiv_2407_10891

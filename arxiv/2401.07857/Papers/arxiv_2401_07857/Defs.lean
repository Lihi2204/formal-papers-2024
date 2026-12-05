module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Borobia, Roberto Canogar, "A
   simplification of the C-realizability criterion for the Nonnegative Inverse Eigenvalue
   Problem for integers", arXiv:2401.07857 (v1), https://arxiv.org/abs/2401.07857v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Order.Group.Abs

/-!
# Integer Tuple States, Positions, and Dominance

Ordered integer-tuple states $\Phi \in \mathbb{Z}^{n,p}$, position lookup and entry updates,
component-tuple containment, dominance in tuples and states, initial/single-tuple states, and
the Section 3 $\mathbb{Z}^{12,3}$ example from Borobia and Canogar (`arXiv:2401.07857v1`).

## Main declarations

* `Papers.arxiv_2401_07857.IntTupleState`, `Papers.arxiv_2401_07857.IsDominantInList`
* `Papers.arxiv_2401_07857.IntTupleState.numTuples`,
  `Papers.arxiv_2401_07857.IntTupleState.sizes`,
  `Papers.arxiv_2401_07857.IntTupleState.flatten`,
  `Papers.arxiv_2401_07857.IntTupleState.totalLen`,
  `Papers.arxiv_2401_07857.IntTupleState.InZnp`,
  `Papers.arxiv_2401_07857.IntTupleState.entry`,
  `Papers.arxiv_2401_07857.IntTupleState.ofSizesFlat`,
  `Papers.arxiv_2401_07857.IntTupleState.ext_sizes_flatten`,
  `Papers.arxiv_2401_07857.IntTupleState.ext_sizes_entry`,
  `Papers.arxiv_2401_07857.IntTupleState.setEntry`,
  `Papers.arxiv_2401_07857.IntTupleState.updateEntries`,
  `Papers.arxiv_2401_07857.IntTupleState.tupleIdx`,
  `Papers.arxiv_2401_07857.IntTupleState.SameTuple`,
  `Papers.arxiv_2401_07857.IntTupleState.IsDominantPos`
* `Papers.arxiv_2401_07857.initialState`, `Papers.arxiv_2401_07857.singleTupleState`,
  `Papers.arxiv_2401_07857.exampleState12_inZnp`,
  `Papers.arxiv_2401_07857.exampleState12_isDominantPos_iff`

## Source correspondence

* Section 3 (, Definition 13):
  `IntTupleState`, `IntTupleState.InZnp`, `IntTupleState.flatten`, `IntTupleState.entry`,
  `IsDominantInList`, `IntTupleState.IsDominantPos`, `exampleState12_inZnp`,
  `exampleState12_isDominantPos_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_07857

/-- An integer-tuple state: an ordered tuple of ordered tuples of integers. -/
@[ext] structure IntTupleState where
  /-- The ordered list of integer tuples making up the state. -/
  tuples : List (List ℤ)
  deriving Repr

/-- Decidable equality for `IntTupleState`. -/
@[expose] def IntTupleState.decEq (Φ₁ Φ₂ : IntTupleState) : Decidable (Φ₁ = Φ₂) :=
  match Φ₁, Φ₂ with
  | ⟨t₁⟩, ⟨t₂⟩ => decidable_of_iff (t₁ = t₂) (by simp)

instance : DecidableEq IntTupleState := IntTupleState.decEq

/-- Entry `i` (0-indexed) of `l : List ℤ` is dominant if `i < l.length` and `∀ x ∈ l, |x| ≤ l[i]`.
-/
@[expose] def IsDominantInList (l : List ℤ) (i : ℕ) : Prop :=
  ∃ hi : i < l.length, ∀ x ∈ l, |x| ≤ l[i]

theorem isDominantInList_def (l : List ℤ) (i : ℕ) :
    IsDominantInList l i ↔ ∃ hi : i < l.length, ∀ x ∈ l, |x| ≤ l[i] := by rfl

@[simp, grind =] theorem isDominantInList_iff (l : List ℤ) (i : ℕ) :
    IsDominantInList l i ↔ ∃ hi : i < l.length, ∀ x ∈ l, |x| ≤ l[i] := by rfl

/-- Decidability of `IsDominantInList`. -/
instance instDecidableIsDominantInList (l : List ℤ) (i : ℕ) :
    Decidable (IsDominantInList l i) :=
  decidable_of_iff (∃ hi : i < l.length, ∀ x ∈ l, |x| ≤ l[i]) (isDominantInList_def l i).symm

namespace IsDominantInList

theorem lt {l : List ℤ} {i : ℕ} (h : IsDominantInList l i) : i < l.length :=
  (isDominantInList_def l i).mp h |>.1

theorem abs_le {l : List ℤ} {i : ℕ} (h : IsDominantInList l i) {x : ℤ} (hx : x ∈ l) :
    |x| ≤ l[i]'h.lt :=
  ((isDominantInList_def l i).mp h).2 x hx

theorem le {l : List ℤ} {i : ℕ} (h : IsDominantInList l i) {x : ℤ} (hx : x ∈ l) :
    x ≤ l[i]'h.lt :=
  (le_abs_self x).trans (h.abs_le hx)

/-- Any dominant entry of a list is nonnegative. -/
theorem nonneg {l : List ℤ} {i : ℕ} (h : IsDominantInList l i) : 0 ≤ l[i]'h.lt :=
  (abs_nonneg (l[i]'h.lt)).trans (h.abs_le (List.getElem_mem h.lt))

end IsDominantInList

theorem isDominantInList_singleton_iff (a : ℤ) (i : ℕ) :
    IsDominantInList [a] i ↔ i = 0 ∧ 0 ≤ a := by
  rw [isDominantInList_def]
  refine ⟨fun ⟨hi, hall⟩ ↦ ?_, fun ⟨hi, ha⟩ ↦ ⟨by simp [hi], fun x hx ↦ ?_⟩⟩
  · have hi0 : i = 0 := by simp only [List.length_singleton] at hi; omega
    subst hi0; exact ⟨rfl, (abs_nonneg a).trans (hall a (by simp))⟩
  · subst hi; simp only [List.mem_singleton] at hx; subst hx; simp [abs_of_nonneg ha]

namespace IntTupleState

/-- Number of component tuples in `Φ`. -/
@[expose] def numTuples (Φ : IntTupleState) : ℕ := Φ.tuples.length

theorem numTuples_def (Φ : IntTupleState) : Φ.numTuples = Φ.tuples.length := by rfl

@[simp, grind =] theorem numTuples_mk (ts : List (List ℤ)) :
    (⟨ts⟩ : IntTupleState).numTuples = ts.length := by rfl

/-- Lengths of the component tuples of `Φ`. -/
@[expose] def sizes (Φ : IntTupleState) : List ℕ := Φ.tuples.map List.length

theorem sizes_def (Φ : IntTupleState) : Φ.sizes = Φ.tuples.map List.length := by rfl

@[simp, grind =] theorem sizes_mk (ts : List (List ℤ)) :
    (⟨ts⟩ : IntTupleState).sizes = ts.map List.length := by rfl

/-- Flattened list `Φ*` of all integer entries of `Φ` in order. -/
@[expose] def flatten (Φ : IntTupleState) : List ℤ := Φ.tuples.flatten

theorem flatten_def (Φ : IntTupleState) : Φ.flatten = Φ.tuples.flatten := by rfl

@[simp, grind =] theorem flatten_mk (ts : List (List ℤ)) :
    (⟨ts⟩ : IntTupleState).flatten = ts.flatten := by rfl

/-- Total number of integer positions in `Φ`. -/
@[expose] def totalLen (Φ : IntTupleState) : ℕ := Φ.flatten.length

theorem totalLen_def (Φ : IntTupleState) : Φ.totalLen = Φ.flatten.length := by rfl

@[simp, grind =] theorem totalLen_mk (ts : List (List ℤ)) :
    (⟨ts⟩ : IntTupleState).totalLen = ts.flatten.length := by rfl

@[simp, grind =] theorem sizes_length (Φ : IntTupleState) : Φ.sizes.length = Φ.numTuples := by
  simp [sizes, numTuples]

@[simp, grind =] theorem sizes_sum (Φ : IntTupleState) : Φ.sizes.sum = Φ.totalLen := by
  simp [sizes, totalLen, flatten, List.length_flatten]

/-- Membership of `Φ` in $\mathbb{Z}^{n,p}$: `1 ≤ p ≤ n`, `p` nonempty tuples, `n` entries total. -/
@[expose] def InZnp (n p : ℕ) (Φ : IntTupleState) : Prop :=
  1 ≤ p ∧ p ≤ n ∧ Φ.tuples.length = p ∧ (∀ t ∈ Φ.tuples, t ≠ []) ∧ Φ.tuples.flatten.length = n

theorem inZnp_def (n p : ℕ) (Φ : IntTupleState) :
    Φ.InZnp n p ↔ 1 ≤ p ∧ p ≤ n ∧ Φ.tuples.length = p ∧ (∀ t ∈ Φ.tuples, t ≠ []) ∧
      Φ.tuples.flatten.length = n := by rfl

/-- Decidability of `InZnp`. -/
instance instDecidableInZnp (n p : ℕ) (Φ : IntTupleState) : Decidable (Φ.InZnp n p) :=
  decidable_of_iff (1 ≤ p ∧ p ≤ n ∧ Φ.tuples.length = p ∧
    (∀ t ∈ Φ.tuples, t ≠ []) ∧ Φ.tuples.flatten.length = n) (inZnp_def n p Φ).symm

theorem InZnp.pos_p {n p : ℕ} {Φ : IntTupleState} (h : Φ.InZnp n p) : 1 ≤ p := h.1
theorem InZnp.le_n {n p : ℕ} {Φ : IntTupleState} (h : Φ.InZnp n p) : p ≤ n := h.2.1
theorem InZnp.numTuples_eq {n p : ℕ} {Φ : IntTupleState} (h : Φ.InZnp n p) : Φ.numTuples = p :=
  h.2.2.1
theorem InZnp.tuples_ne_nil {n p : ℕ} {Φ : IntTupleState} (h : Φ.InZnp n p)
    {t : List ℤ} (ht : t ∈ Φ.tuples) : t ≠ [] := h.2.2.2.1 t ht
theorem InZnp.totalLen_eq {n p : ℕ} {Φ : IntTupleState} (h : Φ.InZnp n p) : Φ.totalLen = n :=
  h.2.2.2.2

/-- Value at 0-indexed global position `k` of `Φ` (defaulting to `0` out of bounds). -/
@[expose] def entry (Φ : IntTupleState) (k : ℕ) : ℤ := Φ.flatten.getD k 0

theorem entry_def (Φ : IntTupleState) (k : ℕ) : Φ.entry k = Φ.flatten.getD k 0 := by rfl

@[simp, grind =] theorem entry_eq_getElem {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    Φ.entry k = Φ.flatten[k]'hk := by
  have hk' : k < Φ.flatten.length := hk
  simp only [entry, List.getD, List.getElem?_eq_getElem hk', Option.getD_some]; rfl

theorem entry_eq_zero_of_le {Φ : IntTupleState} {k : ℕ} (hk : Φ.totalLen ≤ k) :
    Φ.entry k = 0 := by
  have hk' : Φ.flatten.length ≤ k := hk
  simp [entry, List.getD, List.getElem?_eq_none hk']

theorem entry_eq_of_flatten_eq {Φ₁ Φ₂ : IntTupleState}
    (hf : Φ₁.flatten = Φ₂.flatten) (k : ℕ) : Φ₁.entry k = Φ₂.entry k := by
  simp [entry, hf]

/-- Reconstruct an `IntTupleState` by splitting `flat` into chunks of lengths `sizes`. -/
@[expose] def ofSizesFlat : List ℕ → List ℤ → IntTupleState
  | [], _ => ⟨[]⟩
  | s :: ss, flat => ⟨flat.take s :: (ofSizesFlat ss (flat.drop s)).tuples⟩

@[simp] theorem ofSizesFlat_nil (flat : List ℤ) : ofSizesFlat [] flat = ⟨[]⟩ := by rfl

@[simp] theorem ofSizesFlat_cons (s : ℕ) (ss : List ℕ) (flat : List ℤ) :
    ofSizesFlat (s :: ss) flat = ⟨flat.take s :: (ofSizesFlat ss (flat.drop s)).tuples⟩ := by rfl

@[simp, grind =] theorem ofSizesFlat_sizes_flatten (Φ : IntTupleState) :
    ofSizesFlat Φ.sizes Φ.flatten = Φ := by
  obtain ⟨ts⟩ := Φ; induction ts with
  | nil => rfl
  | cons t ts ih =>
    ext1; simp only [sizes, flatten, List.map_cons, List.flatten_cons, ofSizesFlat_cons]
    rw [List.take_left, List.drop_left]; exact congrArg (t :: ·) (congrArg IntTupleState.tuples ih)

@[simp, grind =] theorem sizes_ofSizesFlat {sizes : List ℕ} {flat : List ℤ}
    (h : sizes.sum = flat.length) : (ofSizesFlat sizes flat).sizes = sizes := by
  induction sizes generalizing flat with
  | nil => rfl
  | cons s ss ih =>
    rw [List.sum_cons] at h; have hs : s ≤ flat.length := by omega
    have hdrop : ss.sum = (flat.drop s).length := by simp [List.length_drop]; omega
    rw [sizes_def, ofSizesFlat_cons, List.map_cons, List.length_take_of_le hs, ← sizes_def,
      ih hdrop]

@[simp, grind =] theorem flatten_ofSizesFlat {sizes : List ℕ} {flat : List ℤ}
    (h : sizes.sum = flat.length) : (ofSizesFlat sizes flat).flatten = flat := by
  induction sizes generalizing flat with
  | nil => simp only [List.sum_nil, eq_comm, List.length_eq_zero_iff] at h; subst h; rfl
  | cons s ss ih =>
    rw [List.sum_cons] at h
    have hdrop : ss.sum = (flat.drop s).length := by simp [List.length_drop]; omega
    rw [flatten_def, ofSizesFlat_cons, List.flatten_cons, ← flatten_def, ih hdrop,
      List.take_append_drop]

/-- Two states with identical tuple-size profiles and identical flattened entries are equal. -/
theorem ext_sizes_flatten {Φ₁ Φ₂ : IntTupleState}
    (hs : Φ₁.sizes = Φ₂.sizes) (hf : Φ₁.flatten = Φ₂.flatten) : Φ₁ = Φ₂ := by
  rw [← ofSizesFlat_sizes_flatten Φ₁, ← ofSizesFlat_sizes_flatten Φ₂, hs, hf]

/-- Two states with identical tuple-size profiles and equal entries at all in-bounds positions are
equal. -/
theorem ext_sizes_entry {Φ₁ Φ₂ : IntTupleState} (hs : Φ₁.sizes = Φ₂.sizes)
    (he : ∀ k < Φ₁.totalLen, Φ₁.entry k = Φ₂.entry k) : Φ₁ = Φ₂ := by
  have htot : Φ₁.totalLen = Φ₂.totalLen := by rw [← sizes_sum, ← sizes_sum, hs]
  refine ext_sizes_flatten hs (List.ext_getElem htot fun k hk₁ hk₂ ↦ ?_)
  have h := he k hk₁; rwa [entry_eq_getElem hk₁, entry_eq_getElem hk₂] at h

theorem inZnp_of_sizes_eq {n p : ℕ} {Φ₁ Φ₂ : IntTupleState} (hs : Φ₁.sizes = Φ₂.sizes) :
    Φ₁.InZnp n p ↔ Φ₂.InZnp n p := by
  have hlen : Φ₁.tuples.length = Φ₂.tuples.length := by
    simpa [sizes] using congrArg List.length hs
  have hflat : Φ₁.tuples.flatten.length = Φ₂.tuples.flatten.length := by
    simpa [sizes, totalLen, flatten] using congrArg List.sum hs
  have h0 (Φ : IntTupleState) : (∀ t ∈ Φ.tuples, t ≠ []) ↔ 0 ∉ Φ.sizes := by
    rw [sizes_def, List.mem_map]
    exact ⟨fun h ⟨t, ht, h0⟩ ↦ h t ht (List.length_eq_zero_iff.mp h0),
      fun h t ht hnil ↦ h ⟨t, ht, by simp [hnil]⟩⟩
  have hne : (∀ t ∈ Φ₁.tuples, t ≠ []) ↔ (∀ t ∈ Φ₂.tuples, t ≠ []) := by rw [h0, h0, hs]
  simp [InZnp, hlen, hflat, hne]

/-- Update global position `k` of `Φ` to `v`, preserving the tuple partition `Φ.sizes`. -/
@[expose] def setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) : IntTupleState :=
  ofSizesFlat Φ.sizes (Φ.flatten.set k v)

theorem setEntry_def (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    Φ.setEntry k v = ofSizesFlat Φ.sizes (Φ.flatten.set k v) := by rfl

@[simp, grind =] theorem sizes_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    (Φ.setEntry k v).sizes = Φ.sizes := sizes_ofSizesFlat (by simp [← totalLen_def])

@[simp, grind =] theorem numTuples_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    (Φ.setEntry k v).numTuples = Φ.numTuples := by
  rw [← sizes_length, sizes_setEntry, sizes_length]

@[simp, grind =] theorem flatten_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    (Φ.setEntry k v).flatten = Φ.flatten.set k v := flatten_ofSizesFlat (by simp [← totalLen_def])

@[simp, grind =] theorem totalLen_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    (Φ.setEntry k v).totalLen = Φ.totalLen := by simp [totalLen]

@[simp, grind =] theorem inZnp_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) (n p : ℕ) :
    (Φ.setEntry k v).InZnp n p ↔ Φ.InZnp n p := inZnp_of_sizes_eq (sizes_setEntry Φ k v)

@[simp, grind =] theorem entry_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) (i : ℕ) :
    (Φ.setEntry k v).entry i = if i = k ∧ k < Φ.totalLen then v else Φ.entry i := by
  by_cases hi : i < Φ.totalLen
  · rw [entry_def, entry_def, flatten_setEntry]
    have hi1 : i < (Φ.flatten.set k v).length := by simp [← totalLen_def, hi]
    have hi2 : i < Φ.flatten.length := hi
    simp only [List.getD, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
      Option.getD_some, List.getElem_set]
    by_cases hik : i = k
    · subst hik; simp [hi]
    · simp [hik, Ne.symm hik]
  · rw [entry_eq_zero_of_le (by simp; omega), entry_eq_zero_of_le (by omega)]
    split_ifs with h <;> omega

theorem entry_setEntry_self {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) (v : ℤ) :
    (Φ.setEntry k v).entry k = v := by simp [hk]

theorem entry_setEntry_of_ne (Φ : IntTupleState) {k i : ℕ} (v : ℤ) (hne : i ≠ k) :
    (Φ.setEntry k v).entry i = Φ.entry i := by simp [hne]

theorem setEntry_of_le {Φ : IntTupleState} {k : ℕ} (hk : Φ.totalLen ≤ k) (v : ℤ) :
    Φ.setEntry k v = Φ :=
  ext_sizes_flatten (sizes_setEntry Φ k v) (by rw [flatten_setEntry, List.set_eq_of_length_le hk])

@[simp] theorem setEntry_entry_self (Φ : IntTupleState) (k : ℕ) :
    Φ.setEntry k (Φ.entry k) = Φ := by
  by_cases hk : k < Φ.totalLen
  · apply ext_sizes_flatten (sizes_setEntry _ _ _)
    rw [flatten_setEntry, entry_eq_getElem hk]; exact List.set_getElem_self hk
  · exact setEntry_of_le (by omega) _

theorem setEntry_comm (Φ : IntTupleState) {i j : ℕ} (hij : i ≠ j) (u v : ℤ) :
    (Φ.setEntry i u).setEntry j v = (Φ.setEntry j v).setEntry i u := by
  apply ext_sizes_flatten (by simp); simp [List.set_comm u v hij]

@[simp] theorem setEntry_setEntry_same (Φ : IntTupleState) (k : ℕ) (u v : ℤ) :
    (Φ.setEntry k u).setEntry k v = Φ.setEntry k v := by apply ext_sizes_flatten (by simp); simp

/-- Update entries of `Φ` pointwise via `f : ℕ → ℤ → ℤ`, preserving `Φ.sizes`. -/
def updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) : IntTupleState :=
  ofSizesFlat Φ.sizes (Φ.flatten.mapIdx f)

theorem updateEntries_def (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) :
    Φ.updateEntries f = ofSizesFlat Φ.sizes (Φ.flatten.mapIdx f) := by rfl

@[simp, grind =] theorem sizes_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) :
    (Φ.updateEntries f).sizes = Φ.sizes := sizes_ofSizesFlat (by simp [← totalLen_def])

@[simp, grind =] theorem numTuples_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) :
    (Φ.updateEntries f).numTuples = Φ.numTuples := by
  rw [← sizes_length, sizes_updateEntries, sizes_length]

@[simp, grind =] theorem flatten_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) :
    (Φ.updateEntries f).flatten = Φ.flatten.mapIdx f :=
  flatten_ofSizesFlat (by simp [← totalLen_def])

@[simp, grind =] theorem totalLen_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) :
    (Φ.updateEntries f).totalLen = Φ.totalLen := by simp [totalLen]

@[simp, grind =] theorem inZnp_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) (n p : ℕ) :
    (Φ.updateEntries f).InZnp n p ↔ Φ.InZnp n p :=
  inZnp_of_sizes_eq (sizes_updateEntries Φ f)

@[grind =] theorem entry_updateEntries {Φ : IntTupleState} (f : ℕ → ℤ → ℤ) {k : ℕ}
    (hk : k < Φ.totalLen) : (Φ.updateEntries f).entry k = f k (Φ.entry k) := by
  rw [entry_def, entry_def, flatten_updateEntries]
  have hk1 : k < (Φ.flatten.mapIdx f).length := by simp [← totalLen_def, hk]
  have hk2 : k < Φ.flatten.length := hk
  simp [List.getD, List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk2]

/-- Locate the chunk index in `sizes : List ℕ` containing 0-indexed offset `k`. -/
@[expose] def chunkIdx : List ℕ → ℕ → ℕ
  | [], _ => 0
  | s :: ss, k => if k < s then 0 else chunkIdx ss (k - s) + 1

private theorem chunkIdx_lt {sizes : List ℕ} {k : ℕ} (hk : k < sizes.sum) :
    chunkIdx sizes k < sizes.length := by
  induction sizes generalizing k with
  | nil => simp at hk
  | cons s ss ih =>
    simp only [List.sum_cons] at hk; simp only [chunkIdx, List.length_cons]
    split_ifs with h
    · omega
    · exact Nat.succ_lt_succ (ih (by omega))

private theorem chunkIdx_bounds {sizes : List ℕ} {k : ℕ} (hk : k < sizes.sum) :
    (sizes.take (chunkIdx sizes k)).sum ≤ k ∧ k < (sizes.take (chunkIdx sizes k + 1)).sum := by
  induction sizes generalizing k with
  | nil => simp at hk
  | cons s ss ih =>
    simp only [List.sum_cons] at hk; simp only [chunkIdx]
    split_ifs with h
    · simp [h]
    · obtain ⟨h1, h2⟩ := ih (k := k - s) (by omega)
      simp only [List.take_succ_cons, List.sum_cons]; omega

private theorem chunkIdx_eq_iff {sizes : List ℕ} {k m : ℕ} (hk : k < sizes.sum)
    (hm : m < sizes.length) :
    chunkIdx sizes k = m ↔ (sizes.take m).sum ≤ k ∧ k < (sizes.take (m + 1)).sum := by
  refine ⟨by rintro rfl; exact chunkIdx_bounds hk, ?_⟩
  obtain ⟨h1, h2⟩ := chunkIdx_bounds hk; rintro ⟨g1, g2⟩; by_contra hne
  have hmono {a b : ℕ} (hab : a ≤ b) : (sizes.take a).sum ≤ (sizes.take b).sum := by
    have ht : sizes.take b = sizes.take a ++ (sizes.drop a).take (b - a) := by
      rw [← List.take_add, Nat.add_sub_of_le hab]
    rw [ht, List.sum_append]; omega
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono (by omega : chunkIdx sizes k + 1 ≤ m); omega
  · have := hmono (by omega : m + 1 ≤ chunkIdx sizes k); omega

/-- Index `m < Φ.numTuples` of the component tuple containing global position `k`. -/
@[expose] def tupleIdx (Φ : IntTupleState) (k : ℕ) : ℕ := chunkIdx Φ.sizes k

theorem tupleIdx_def (Φ : IntTupleState) (k : ℕ) : Φ.tupleIdx k = chunkIdx Φ.sizes k := by rfl

theorem tupleIdx_lt {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    Φ.tupleIdx k < Φ.numTuples := by
  rw [tupleIdx, ← sizes_length]; exact chunkIdx_lt (by rwa [sizes_sum])

theorem tupleIdx_lt_length {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    Φ.tupleIdx k < Φ.tuples.length := tupleIdx_lt hk

theorem tupleIdx_bounds {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    (Φ.sizes.take (Φ.tupleIdx k)).sum ≤ k ∧ k < (Φ.sizes.take (Φ.tupleIdx k + 1)).sum := by
  rw [tupleIdx_def]; exact chunkIdx_bounds (by rwa [sizes_sum])

theorem tupleIdx_eq_iff {Φ : IntTupleState} {k m : ℕ} (hk : k < Φ.totalLen) (hm : m < Φ.numTuples) :
    Φ.tupleIdx k = m ↔ (Φ.sizes.take m).sum ≤ k ∧ k < (Φ.sizes.take (m + 1)).sum := by
  rw [tupleIdx_def]; exact chunkIdx_eq_iff (by rwa [sizes_sum]) (by rwa [sizes_length])

theorem tupleIdx_eq_of_sizes_eq {Φ₁ Φ₂ : IntTupleState} (hs : Φ₁.sizes = Φ₂.sizes) (k : ℕ) :
    Φ₁.tupleIdx k = Φ₂.tupleIdx k := by rw [tupleIdx, tupleIdx, hs]

@[simp, grind =] theorem tupleIdx_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) (i : ℕ) :
    (Φ.setEntry k v).tupleIdx i = Φ.tupleIdx i := tupleIdx_eq_of_sizes_eq (sizes_setEntry Φ k v) i

@[simp, grind =] theorem tupleIdx_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) (i : ℕ) :
    (Φ.updateEntries f).tupleIdx i = Φ.tupleIdx i :=
  tupleIdx_eq_of_sizes_eq (sizes_updateEntries Φ f) i

private theorem take_sizes_succ (Φ : IntTupleState) {m : ℕ} (hm : m < Φ.tuples.length) :
    Φ.sizes.take (m + 1) = Φ.sizes.take m ++ [(Φ.tuples[m]'hm).length] := by
  have hm' : m < Φ.sizes.length := by simpa [sizes] using hm
  rw [List.take_add_one, List.getElem?_eq_getElem hm', Option.toList_some]; simp [sizes]

theorem tupleOffset_lt {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    k - (Φ.sizes.take (Φ.tupleIdx k)).sum <
      (Φ.tuples[Φ.tupleIdx k]'(tupleIdx_lt_length hk)).length := by
  have hb := tupleIdx_bounds hk
  rw [take_sizes_succ Φ (tupleIdx_lt_length hk), List.sum_append, List.sum_singleton] at hb; omega

private theorem getElem_flatten_eq_tuple_offset :
    ∀ (ts : List (List ℤ)) (k : ℕ) (hk : k < ts.flatten.length),
      let Φ : IntTupleState := ⟨ts⟩
      ts.flatten[k]'hk = (ts[Φ.tupleIdx k]'(tupleIdx_lt_length (Φ := Φ) hk))[
        k - (Φ.sizes.take (Φ.tupleIdx k)).sum]'(tupleOffset_lt (Φ := Φ) hk)
  | [], k, hk => by simp at hk
  | t :: ts, k, hk => by
    simp only [List.flatten_cons, List.length_append] at hk
    by_cases hkt : k < t.length
    · simp [tupleIdx, sizes, chunkIdx, hkt, List.getElem_append_left hkt]
    · have ih := getElem_flatten_eq_tuple_offset ts (k - t.length) (by omega)
      simp only [List.flatten_cons]; rw [List.getElem_append_right (by omega), ih]
      simp only [tupleIdx, sizes, List.map_cons, chunkIdx, hkt, ↓reduceIte,
        List.take_succ_cons, List.sum_cons, List.getElem_cons_succ]; congr 1; omega

theorem entry_eq_tuple_getElem {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    Φ.entry k = (Φ.tuples[Φ.tupleIdx k]'(tupleIdx_lt_length hk))[
      k - (Φ.sizes.take (Φ.tupleIdx k)).sum]'(tupleOffset_lt hk) := by
  rw [entry_eq_getElem hk]; exact getElem_flatten_eq_tuple_offset Φ.tuples k hk

theorem entry_mem_tuple {Φ : IntTupleState} {k : ℕ} (hk : k < Φ.totalLen) :
    Φ.entry k ∈ Φ.tuples[Φ.tupleIdx k]'(tupleIdx_lt_length hk) := by
  rw [entry_eq_tuple_getElem hk]; exact List.getElem_mem _

theorem forall_mem_tuple_iff {Φ : IntTupleState} {m : ℕ} (hm : m < Φ.tuples.length) (P : ℤ → Prop) :
    (∀ x ∈ Φ.tuples[m]'hm, P x) ↔ ∀ j < Φ.totalLen, Φ.tupleIdx j = m → P (Φ.entry j) := by
  refine ⟨fun h j hj hjm ↦ ?_, fun h x hx ↦ ?_⟩
  · have hmem := entry_mem_tuple hj
    have heq_tup : Φ.tuples[Φ.tupleIdx j]'(tupleIdx_lt_length hj) = Φ.tuples[m]'hm := by congr 1
    rw [heq_tup] at hmem; exact h _ hmem
  · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hx
    let base := (Φ.sizes.take m).sum; have htake := take_sizes_succ Φ hm
    have hle_tot : (Φ.sizes.take (m + 1)).sum ≤ Φ.totalLen := by
      have hsplit := List.take_append_drop (m + 1) Φ.sizes
      calc (Φ.sizes.take (m + 1)).sum
          ≤ (Φ.sizes.take (m + 1)).sum + (Φ.sizes.drop (m + 1)).sum := Nat.le_add_right _ _
        _ = Φ.totalLen := by rw [← List.sum_append, hsplit, sizes_sum]
    have hj : base + r < Φ.totalLen := by
      rw [htake, List.sum_append, List.sum_singleton] at hle_tot; omega
    have hjm : Φ.tupleIdx (base + r) = m := by
      rw [tupleIdx_eq_iff hj hm, htake, List.sum_append, List.sum_singleton]
      exact ⟨by omega, by omega⟩
    have hres := h (base + r) hj hjm; rw [entry_eq_tuple_getElem hj] at hres
    have hcongr : ∀ {m₁ m₂ r₁ r₂ : ℕ} (hm₁ : m₁ < Φ.tuples.length) (hm₂ : m₂ < Φ.tuples.length)
        (hr₁ : r₁ < (Φ.tuples[m₁]'hm₁).length) (hr₂ : r₂ < (Φ.tuples[m₂]'hm₂).length),
        m₁ = m₂ → r₁ = r₂ → (Φ.tuples[m₁]'hm₁)[r₁]'hr₁ = (Φ.tuples[m₂]'hm₂)[r₂]'hr₂ := by
      rintro _ _ _ _ _ _ _ _ rfl rfl; rfl
    rwa [hcongr (tupleIdx_lt_length hj) hm (tupleOffset_lt hj) hr hjm
      (by rw [hjm]; dsimp [base]; omega)] at hres

private theorem list_sum_set {l : List ℤ} {k : ℕ} (hk : k < l.length) (v : ℤ) :
    (l.set k v).sum = l.sum - l[k] + v := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp; omega
    | succ k =>
      simp only [List.length_cons] at hk
      simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ,
        ih (k := k) (by omega)]; omega

private def setInTuples : List (List ℤ) → ℕ → ℤ → List (List ℤ)
  | [], _, _ => []
  | t :: ts, k, v => if k < t.length then t.set k v :: ts else t :: setInTuples ts (k - t.length) v

private theorem setInTuples_sizes : ∀ (ts : List (List ℤ)) (k : ℕ) (v : ℤ),
    (setInTuples ts k v).map List.length = ts.map List.length
  | [], _, _ => rfl
  | t :: ts, k, v => by simp only [setInTuples]; split_ifs <;> simp [setInTuples_sizes ts]

private theorem setInTuples_flatten :
    ∀ (ts : List (List ℤ)) (k : ℕ) (v : ℤ), (setInTuples ts k v).flatten = ts.flatten.set k v
  | [], _, _ => rfl
  | t :: ts, k, v => by
    simp only [setInTuples, List.flatten_cons]; split_ifs with hk
    · simp [List.set_append_left _ _ hk]
    · simp [setInTuples_flatten ts, List.set_append_right _ _ (Nat.le_of_not_lt hk)]

private theorem tuples_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) :
    (Φ.setEntry k v).tuples = setInTuples Φ.tuples k v := by
  refine congrArg IntTupleState.tuples (ext_sizes_flatten ?_ ?_)
  · rw [sizes_setEntry, sizes_def]; exact (setInTuples_sizes _ _ _).symm
  · rw [flatten_setEntry, flatten_def]; exact (setInTuples_flatten _ _ _).symm

private theorem setInTuples_length (ts : List (List ℤ)) (k : ℕ) (v : ℤ) :
    (setInTuples ts k v).length = ts.length := by
  simpa using congrArg List.length (setInTuples_sizes ts k v)

private theorem sum_getElem_setInTuples :
    ∀ (ts : List (List ℤ)) (k : ℕ) (_hk : k < ts.flatten.length) (v : ℤ)
      (m : ℕ) (hm : m < ts.length),
      ((setInTuples ts k v)[m]'(by rw [setInTuples_length]; exact hm)).sum =
        if m = chunkIdx (ts.map List.length) k then
          (ts[m]'hm).sum - ts.flatten.getD k 0 + v else (ts[m]'hm).sum
  | [], _, hk, _, _, _ => by simp at hk
  | t :: ts, k, hk, v, m, hm => by
    have hk_tot : k < t.length + ts.flatten.length := by simpa [List.flatten_cons] using hk
    by_cases hkt : k < t.length
    · have hgd : (t ++ ts.flatten).getD k 0 = t[k] := by
        have hk_app : k < (t ++ ts.flatten).length := by rw [List.length_append]; omega
        simp [List.getD, List.getElem?_eq_getElem hk_app, List.getElem_append_left hkt]
      cases m with
      | zero =>
        simp only [setInTuples, hkt, ↓reduceIte, List.getElem_cons_zero, List.map_cons,
          chunkIdx, List.flatten_cons, hgd, list_sum_set hkt]
      | succ m => simp [setInTuples, hkt, chunkIdx]
    · cases m with
      | zero => simp [setInTuples, hkt, chunkIdx]
      | succ m =>
        simp only [List.length_cons] at hm
        have hk_sub : k - t.length < ts.flatten.length := by omega
        have hgd : (t ++ ts.flatten).getD k 0 = ts.flatten.getD (k - t.length) 0 := by
          have hk_app : k < (t ++ ts.flatten).length := by rw [List.length_append]; omega
          simp [List.getD, List.getElem?_eq_getElem hk_app, List.getElem?_eq_getElem hk_sub,
            List.getElem_append_right (Nat.le_of_not_lt hkt)]
        have ih := sum_getElem_setInTuples ts (k - t.length) hk_sub v m (by omega)
        simp only [setInTuples, hkt, ↓reduceIte, List.getElem_cons_succ, List.map_cons,
          chunkIdx, Nat.add_right_cancel_iff, List.flatten_cons, hgd, ih]

/-- Updating position `k` to `v` changes the sum of component tuple `Φ.tupleIdx k` by
`v - Φ.entry k` and leaves all other component-tuple sums unchanged. -/
theorem sum_tuple_setEntry {Φ : IntTupleState} {k m : ℕ} (hk : k < Φ.totalLen) (v : ℤ)
    (hm : m < Φ.tuples.length) :
    ((Φ.setEntry k v).tuples[m]'(by
        rw [← numTuples_def, numTuples_setEntry, numTuples_def]; exact hm)).sum =
      if m = Φ.tupleIdx k then (Φ.tuples[m]'hm).sum - Φ.entry k + v
      else (Φ.tuples[m]'hm).sum := by
  have hcongr : ((Φ.setEntry k v).tuples[m]'(by
      rw [← numTuples_def, numTuples_setEntry, numTuples_def]; exact hm)) =
      (setInTuples Φ.tuples k v)[m]'(by rw [setInTuples_length]; exact hm) := by
    congr 1; exact tuples_setEntry Φ k v
  rw [hcongr, sum_getElem_setInTuples Φ.tuples k hk v m hm]; rfl

/-- Two global positions `i` and `j` lie in bounds and belong to the same component tuple of `Φ`. -/
@[expose] def SameTuple (Φ : IntTupleState) (i j : ℕ) : Prop :=
  i < Φ.totalLen ∧ j < Φ.totalLen ∧ Φ.tupleIdx i = Φ.tupleIdx j

theorem sameTuple_def (Φ : IntTupleState) (i j : ℕ) :
    Φ.SameTuple i j ↔ i < Φ.totalLen ∧ j < Φ.totalLen ∧ Φ.tupleIdx i = Φ.tupleIdx j := by rfl

/-- Decidability of `SameTuple`. -/
instance instDecidableSameTuple (Φ : IntTupleState) (i j : ℕ) :
    Decidable (Φ.SameTuple i j) :=
  decidable_of_iff (i < Φ.totalLen ∧ j < Φ.totalLen ∧ Φ.tupleIdx i = Φ.tupleIdx j)
    (sameTuple_def Φ i j).symm

theorem SameTuple.left_lt {Φ : IntTupleState} {i j : ℕ} (h : Φ.SameTuple i j) : i < Φ.totalLen :=
  h.1

theorem SameTuple.right_lt {Φ : IntTupleState} {i j : ℕ} (h : Φ.SameTuple i j) : j < Φ.totalLen :=
  h.2.1

theorem SameTuple.tupleIdx_eq {Φ : IntTupleState} {i j : ℕ} (h : Φ.SameTuple i j) :
    Φ.tupleIdx i = Φ.tupleIdx j := h.2.2

theorem SameTuple.symm {Φ : IntTupleState} {i j : ℕ} (h : Φ.SameTuple i j) : Φ.SameTuple j i :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

theorem SameTuple.trans {Φ : IntTupleState} {i j k : ℕ}
    (hij : Φ.SameTuple i j) (hjk : Φ.SameTuple j k) : Φ.SameTuple i k :=
  ⟨hij.1, hjk.2.1, hij.2.2.trans hjk.2.2⟩

@[simp, grind =] theorem sameTuple_self_iff {Φ : IntTupleState} {i : ℕ} :
    Φ.SameTuple i i ↔ i < Φ.totalLen := ⟨fun h ↦ h.1, fun h ↦ ⟨h, h, rfl⟩⟩

theorem sameTuple_of_sizes_eq {Φ₁ Φ₂ : IntTupleState} (hs : Φ₁.sizes = Φ₂.sizes) (i j : ℕ) :
    Φ₁.SameTuple i j ↔ Φ₂.SameTuple i j := by
  have htot : Φ₁.totalLen = Φ₂.totalLen := by rw [← sizes_sum, ← sizes_sum, hs]
  simp [SameTuple, htot, tupleIdx_eq_of_sizes_eq hs]

@[simp, grind =] theorem sameTuple_setEntry (Φ : IntTupleState) (k : ℕ) (v : ℤ) (i j : ℕ) :
    (Φ.setEntry k v).SameTuple i j ↔ Φ.SameTuple i j :=
  sameTuple_of_sizes_eq (sizes_setEntry Φ k v) i j

@[simp, grind =] theorem sameTuple_updateEntries (Φ : IntTupleState) (f : ℕ → ℤ → ℤ) (i j : ℕ) :
    (Φ.updateEntries f).SameTuple i j ↔ Φ.SameTuple i j :=
  sameTuple_of_sizes_eq (sizes_updateEntries Φ f) i j

/-- Global position `i` is dominant in `Φ` if `i < Φ.totalLen` and `Φ.entry i` is dominant in its
component tuple. -/
@[expose] def IsDominantPos (Φ : IntTupleState) (i : ℕ) : Prop :=
  ∃ hi : i < Φ.totalLen, IsDominantInList (Φ.tuples[Φ.tupleIdx i]'(tupleIdx_lt_length hi))
    (i - (Φ.sizes.take (Φ.tupleIdx i)).sum)

theorem isDominantPos_def (Φ : IntTupleState) (i : ℕ) :
    Φ.IsDominantPos i ↔ ∃ hi : i < Φ.totalLen,
      IsDominantInList (Φ.tuples[Φ.tupleIdx i]'(tupleIdx_lt_length hi))
        (i - (Φ.sizes.take (Φ.tupleIdx i)).sum) := by rfl

/-- Decidability of `IsDominantPos`. -/
instance instDecidableIsDominantPos (Φ : IntTupleState) (i : ℕ) :
    Decidable (Φ.IsDominantPos i) :=
  decidable_of_iff
    (∃ hi : i < Φ.totalLen, IsDominantInList (Φ.tuples[Φ.tupleIdx i]'(tupleIdx_lt_length hi))
      (i - (Φ.sizes.take (Φ.tupleIdx i)).sum))
    (isDominantPos_def Φ i).symm

@[simp, grind =] theorem isDominantPos_iff {Φ : IntTupleState} {i : ℕ} :
    Φ.IsDominantPos i ↔ i < Φ.totalLen ∧ ∀ j, Φ.SameTuple i j → |Φ.entry j| ≤ Φ.entry i := by
  refine ⟨fun ⟨hi, _, hall⟩ ↦ ⟨hi, fun j hij ↦ ?_⟩, fun ⟨hi, hall⟩ ↦ ⟨hi, tupleOffset_lt hi, ?_⟩⟩
  · rw [entry_eq_tuple_getElem hi]; have hmem := entry_mem_tuple hij.right_lt
    have heq_tup : Φ.tuples[Φ.tupleIdx j]'(tupleIdx_lt_length hij.right_lt) =
        Φ.tuples[Φ.tupleIdx i]'(tupleIdx_lt_length hi) := by congr 1; exact hij.tupleIdx_eq.symm
    rw [heq_tup] at hmem; exact hall _ hmem
  · rw [← entry_eq_tuple_getElem hi, forall_mem_tuple_iff (tupleIdx_lt_length hi)]
    exact fun j hj hji ↦ hall j ⟨hi, hj, hji.symm⟩

theorem IsDominantPos.lt {Φ : IntTupleState} {i : ℕ} (h : Φ.IsDominantPos i) : i < Φ.totalLen :=
  (isDominantPos_iff.mp h).1

theorem IsDominantPos.abs_le {Φ : IntTupleState} {i j : ℕ}
    (h : Φ.IsDominantPos i) (hij : Φ.SameTuple i j) : |Φ.entry j| ≤ Φ.entry i :=
  (isDominantPos_iff.mp h).2 j hij

theorem IsDominantPos.nonneg {Φ : IntTupleState} {i : ℕ} (h : Φ.IsDominantPos i) :
    0 ≤ Φ.entry i :=
  (abs_nonneg (Φ.entry i)).trans (h.abs_le (sameTuple_self_iff.mpr h.lt))

theorem IsDominantPos.le {Φ : IntTupleState} {i j : ℕ}
    (h : Φ.IsDominantPos i) (hij : Φ.SameTuple i j) : Φ.entry j ≤ Φ.entry i :=
  (le_abs_self (Φ.entry j)).trans (h.abs_le hij)

theorem IsDominantPos.eq_of_sameTuple {Φ : IntTupleState} {i j : ℕ}
    (hi : Φ.IsDominantPos i) (hj : Φ.IsDominantPos j) (hij : Φ.SameTuple i j) :
    Φ.entry i = Φ.entry j := le_antisymm (hj.le hij.symm) (hi.le hij)

end IntTupleState

/-- The initial $n$-tuple state $((0), \dots, (0))$ consisting of `n` singleton zero tuples. -/
@[expose] def initialState (n : ℕ) : IntTupleState := ⟨List.replicate n [0]⟩

theorem initialState_def (n : ℕ) : initialState n = ⟨List.replicate n [0]⟩ := by rfl

@[simp, grind =] theorem initialState_tuples (n : ℕ) :
    (initialState n).tuples = List.replicate n [0] := by rfl

@[simp, grind =] theorem initialState_numTuples (n : ℕ) : (initialState n).numTuples = n := by
  simp [initialState, IntTupleState.numTuples]

@[simp, grind =] theorem initialState_sizes (n : ℕ) :
    (initialState n).sizes = List.replicate n 1 := by simp [initialState, IntTupleState.sizes]

@[simp, grind =] theorem initialState_flatten (n : ℕ) :
    (initialState n).flatten = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [initialState, IntTupleState.flatten, List.replicate_succ] at ih ⊢

@[simp, grind =] theorem initialState_totalLen (n : ℕ) : (initialState n).totalLen = n := by
  simp [IntTupleState.totalLen]

@[simp, grind =] theorem initialState_entry (n k : ℕ) : (initialState n).entry k = 0 := by
  by_cases hk : k < n
  · rw [IntTupleState.entry_eq_getElem (by simpa using hk)]; simp
  · exact IntTupleState.entry_eq_zero_of_le (by simp; omega)

theorem initialState_inZnp {n : ℕ} (hn : 1 ≤ n) : (initialState n).InZnp n n := by
  refine ⟨hn, le_rfl, by simp, ?_, by simp⟩
  intro t ht; rw [initialState_tuples, List.mem_replicate] at ht; rcases ht with ⟨_, rfl⟩; simp

@[simp, grind =] theorem tupleIdx_initialState {n k : ℕ} (hk : k < n) :
    (initialState n).tupleIdx k = k := by
  rw [IntTupleState.tupleIdx_eq_iff (by simpa using hk) (by simpa using hk)]
  simp [Nat.min_eq_left (le_of_lt hk), Nat.min_eq_left (Nat.succ_le_of_lt hk)]

@[simp, grind =] theorem sameTuple_initialState_iff {n i j : ℕ} :
    (initialState n).SameTuple i j ↔ i < n ∧ i = j := by
  refine ⟨fun ⟨hi, hj, heq⟩ ↦ ?_, fun ⟨hi, rfl⟩ ↦ IntTupleState.sameTuple_self_iff.mpr (by simpa)⟩
  simp only [initialState_totalLen] at hi hj
  rw [tupleIdx_initialState hi, tupleIdx_initialState hj] at heq; exact ⟨hi, heq⟩

@[grind =] theorem isDominantPos_initialState_iff {n i : ℕ} :
    (initialState n).IsDominantPos i ↔ i < n := by rw [IntTupleState.isDominantPos_iff]; simp

/-- The single-tuple state `(l)` in $\mathbb{Z}^{|l|, 1}$ formed by a list `l : List ℤ`. -/
@[expose] def singleTupleState (l : List ℤ) : IntTupleState := ⟨[l]⟩

theorem singleTupleState_def (l : List ℤ) : singleTupleState l = ⟨[l]⟩ := by rfl

@[simp, grind =] theorem singleTupleState_tuples (l : List ℤ) :
    (singleTupleState l).tuples = [l] := by rfl

@[simp, grind =] theorem singleTupleState_numTuples (l : List ℤ) :
    (singleTupleState l).numTuples = 1 := by rfl

@[simp, grind =] theorem singleTupleState_sizes (l : List ℤ) :
    (singleTupleState l).sizes = [l.length] := by rfl

@[simp, grind =] theorem singleTupleState_flatten (l : List ℤ) :
    (singleTupleState l).flatten = l := by simp [singleTupleState, IntTupleState.flatten]

@[simp, grind =] theorem singleTupleState_totalLen (l : List ℤ) :
    (singleTupleState l).totalLen = l.length := by simp [IntTupleState.totalLen]

@[simp, grind =] theorem singleTupleState_entry (l : List ℤ) (k : ℕ) :
    (singleTupleState l).entry k = l.getD k 0 := by simp [IntTupleState.entry]

theorem singleTupleState_inZnp {l : List ℤ} (hl : l ≠ []) :
    (singleTupleState l).InZnp l.length 1 := by
  refine ⟨le_rfl, List.length_pos_iff.mpr hl, rfl, ?_, by simp⟩
  intro t ht; simp only [singleTupleState_tuples, List.mem_singleton] at ht; rwa [ht]

@[simp, grind =] theorem tupleIdx_singleTupleState {l : List ℤ} {k : ℕ} (hk : k < l.length) :
    (singleTupleState l).tupleIdx k = 0 := by
  rw [IntTupleState.tupleIdx_eq_iff (by simpa using hk) (by simp)]; simp [hk]

@[simp, grind =] theorem sameTuple_singleTupleState_iff {l : List ℤ} {i j : ℕ} :
    (singleTupleState l).SameTuple i j ↔ i < l.length ∧ j < l.length :=
  ⟨fun ⟨hi, hj, _⟩ ↦ ⟨by simpa using hi, by simpa using hj⟩,
    fun ⟨hi, hj⟩ ↦ ⟨by simpa using hi, by simpa using hj, by simp [hi, hj]⟩⟩

/-- Concrete 12-position 3-tuple state `((8,-2,8,1,-4), (-1,5,-6), (2,-3,5,-5))`. -/
def exampleState12 : IntTupleState := ⟨[[8, -2, 8, 1, -4], [-1, 5, -6], [2, -3, 5, -5]]⟩

/-- Verification that `exampleState12` belongs to $\mathbb{Z}^{12, 3}$. -/
theorem exampleState12_inZnp : exampleState12.InZnp 12 3 := by decide

/-- Dominant positions of `exampleState12` (0-indexed) within bounds: `0`, `2`, and `10`. -/
theorem exampleState12_isDominantPos_iff :
    ∀ i < 12, exampleState12.IsDominantPos i ↔ i = 0 ∨ i = 2 ∨ i = 10 := by
  have h : ∀ k ∈ List.range 12,
      (exampleState12.IsDominantPos k ↔ k = 0 ∨ k = 2 ∨ k = 10) := by decide
  intro i hi; exact h i (List.mem_range.mpr hi)

/-- Dominant positions of `exampleState12` (0-indexed) over all natural numbers: `0`, `2`, `10`. -/
theorem exampleState12_isDominantPos_nat_iff (i : ℕ) :
    exampleState12.IsDominantPos i ↔ i = 0 ∨ i = 2 ∨ i = 10 := by
  by_cases hi : i < 12
  · exact exampleState12_isDominantPos_iff i hi
  · exact ⟨fun h ↦ absurd h.lt hi, by rintro (rfl | rfl | rfl) <;> omega⟩

end Papers.arxiv_2401_07857

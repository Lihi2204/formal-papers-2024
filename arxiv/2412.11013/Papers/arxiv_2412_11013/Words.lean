module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, "A Hopf algebra
   generalization of the symmetric functions in partially commutative variables",
   arXiv:2412.11013, https://arxiv.org/abs/2412.11013. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Shortlex

/-!
# Words, Sentences, and Refinement

Foundational combinatorial objects for Spencer Daugherty's paper
*A Hopf algebra generalization of the symmetric functions in partially commutative variables*
(`arXiv:2412.11013v1`), covering nonempty colored words, graded lexicographic order, sentences,
operations on sentences (concatenation, near-concatenation, reversal, complement), and refinement.

## Main declarations

- **Nonempty words & graded lexicographic order**: `NonemptyWord`, `NonemptyWord.size`,
  `NonemptyWord.append`, `NonemptyWord.mapColors`, `grlexLT`, `grlexLE`, and the graded
  lexicographic `LinearOrder (NonemptyWord A)` instance.
- **Sentences & operations**: `Sentence`, `WeakSentence`, `Sentence.size`, `Sentence.length`,
  `Sentence.maxWord`, `Sentence.concatWords`, `Sentence.wordLengths`,
  `Sentence.ofWordComposition`, `Sentence.equivWordSigmaComposition`, `Sentence.nearConcat`,
  `Sentence.reverse`, `Sentence.complement`, `Sentence.Refines`, `Sentence.refinesFinset`,
  `Sentence.coarsensFinset`, and size-fiber `Fintype`/`Finite` instances for `Sentence A`.

## Source correspondence

- Section 2.4: `NonemptyWord`, `Sentence`, `WeakSentence`, `grlexLT`,
  `Sentence.size`, `Sentence.length`, `Sentence.maxWord`, `Sentence.wordLengths`,
  `Sentence.Refines`, `Sentence.nearConcat`, `Sentence.reverse`, `Sentence.complement`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2412_11013

lemma list_map_pmap {α β γ : Type*} {p : α → Prop} (g : β → γ)
    (f : ∀ a, p a → β) (l : List α) (hl : ∀ a ∈ l, p a) :
    (l.pmap f hl).map g = l.pmap (fun a ha ↦ g (f a ha)) hl := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.pmap_cons, List.map_cons, ih]

/-! ### Nonempty Words -/

section NonemptyWords

variable {A B C : Type*}

/-- A nonempty finite word over an alphabet of colors `A`. -/
@[ext]
structure NonemptyWord (A : Type*) where
  /-- The underlying list of colors. -/
  val : List A
  /-- Proof that the word is nonempty. -/
  ne_nil : val ≠ []
  deriving DecidableEq

namespace NonemptyWord

/-- Construct a `NonemptyWord` from a single color `a`. -/
def singleton (a : A) : NonemptyWord A := ⟨[a], List.cons_ne_nil a []⟩

/-- The size (number of colors) of a nonempty word. -/
def size (w : NonemptyWord A) : ℕ := w.val.length

theorem size_def (w : NonemptyWord A) : w.size = w.val.length := rfl

@[simp, grind =]
theorem val_singleton (a : A) : (singleton a).val = [a] := rfl

@[simp, grind =]
theorem size_singleton (a : A) : (singleton a).size = 1 := rfl

/-- Every nonempty word has positive size. -/
theorem size_pos (w : NonemptyWord A) : 0 < w.size := List.length_pos_of_ne_nil w.ne_nil

@[simp]
theorem one_le_size (w : NonemptyWord A) : 1 ≤ w.size := w.size_pos

/-- Concatenation of two nonempty words. -/
def append (w v : NonemptyWord A) : NonemptyWord A :=
  ⟨w.val ++ v.val, List.append_ne_nil_of_left_ne_nil w.ne_nil v.val⟩

instance : Append (NonemptyWord A) := ⟨append⟩

theorem append_def (w v : NonemptyWord A) : w ++ v = append w v := rfl

@[simp, grind =]
theorem val_append (w v : NonemptyWord A) : (w ++ v).val = w.val ++ v.val := rfl

@[simp, grind =]
theorem size_append (w v : NonemptyWord A) : (w ++ v).size = w.size + v.size :=
  List.length_append

theorem append_assoc (u v w : NonemptyWord A) : u ++ v ++ w = u ++ (v ++ w) :=
  NonemptyWord.ext (List.append_assoc u.val v.val w.val)

theorem append_left_cancel {u v w : NonemptyWord A} (h : u ++ v = u ++ w) : v = w :=
  NonemptyWord.ext (List.append_cancel_left (congrArg NonemptyWord.val h))

theorem append_right_cancel {u v w : NonemptyWord A} (h : u ++ w = v ++ w) : u = v :=
  NonemptyWord.ext (List.append_cancel_right (congrArg NonemptyWord.val h))

/-- Replicate a single color `n` times (requires `0 < n`). -/
def replicate (a : A) (n : ℕ) (hn : 0 < n) : NonemptyWord A :=
  ⟨List.replicate n a, by simp [hn.ne']⟩

@[simp, grind =]
theorem val_replicate (a : A) (n : ℕ) (hn : 0 < n) :
    (replicate a n hn).val = List.replicate n a := rfl

@[simp, grind =]
theorem size_replicate (a : A) (n : ℕ) (hn : 0 < n) : (replicate a n hn).size = n :=
  List.length_replicate

/-- Map every color in a nonempty word via `f : A → B`. -/
def mapColors (f : A → B) (w : NonemptyWord A) : NonemptyWord B :=
  ⟨w.val.map f, fun h ↦ w.ne_nil (List.map_eq_nil_iff.mp h)⟩

theorem mapColors_def (f : A → B) (w : NonemptyWord A) :
    w.mapColors f = ⟨w.val.map f, fun h ↦ w.ne_nil (List.map_eq_nil_iff.mp h)⟩ := rfl

@[simp, grind =]
theorem val_mapColors (f : A → B) (w : NonemptyWord A) : (w.mapColors f).val = w.val.map f := rfl

@[simp, grind =]
theorem size_mapColors (f : A → B) (w : NonemptyWord A) : (w.mapColors f).size = w.size :=
  List.length_map f

@[simp]
theorem mapColors_id (w : NonemptyWord A) : w.mapColors id = w :=
  NonemptyWord.ext (List.map_id w.val)

theorem mapColors_comp (g : B → C) (f : A → B) (w : NonemptyWord A) :
    w.mapColors (g ∘ f) = (w.mapColors f).mapColors g :=
  NonemptyWord.ext (List.map_map).symm

@[simp]
theorem mapColors_append (f : A → B) (w v : NonemptyWord A) :
    (w ++ v).mapColors f = w.mapColors f ++ v.mapColors f :=
  NonemptyWord.ext List.map_append

@[simp]
theorem mapColors_singleton (f : A → B) (a : A) :
    (singleton a).mapColors f = singleton (f a) := rfl

theorem size_injective [Unique A] : Function.Injective (size (A := A)) := by
  intro w v h
  ext1
  exact List.ext_getElem h fun _ _ _ ↦ Subsingleton.elim _ _

/-- Equivalence between nonempty words of size `n` and `Fin n → A` when `0 < n`. -/
def subtypeSizeEquivFun (n : ℕ) (hn : 0 < n) :
    {w : NonemptyWord A // w.size = n} ≃ (Fin n → A) where
  toFun w i := w.1.val[i.1]'(by rw [← size_def, w.2]; exact i.2)
  invFun f := ⟨⟨List.ofFn f, fun h ↦ by
    have := congrArg List.length h
    simp only [List.length_ofFn, List.length_nil] at this
    omega⟩, List.length_ofFn⟩
  left_inv w := Subtype.ext <| NonemptyWord.ext <| by
    apply List.ext_getElem
    · rw [List.length_ofFn]; exact w.2.symm
    · intro i _ _
      simp
  right_inv f := funext fun i ↦ by simp

@[simp]
theorem subtypeSizeEquivFun_apply (n : ℕ) (hn : 0 < n) (w : {w : NonemptyWord A // w.size = n})
    (i : Fin n) :
    subtypeSizeEquivFun n hn w i = w.1.val[i.1]'(by rw [← size_def, w.2]; exact i.2) := rfl

@[simp]
theorem subtypeSizeEquivFun_symm_val (n : ℕ) (hn : 0 < n) (f : Fin n → A) :
    ((subtypeSizeEquivFun n hn).symm f).1.val = List.ofFn f := rfl

instance instFintypeSubtypeSize [Fintype A] (n : ℕ) :
    Fintype {w : NonemptyWord A // w.size = n} :=
  if hn : 0 < n then Fintype.ofEquiv (Fin n → A) (subtypeSizeEquivFun n hn).symm
  else ⟨∅, fun w ↦ absurd (w.2 ▸ w.1.size_pos) hn⟩

instance instFiniteSubtypeSize [Finite A] (n : ℕ) :
    Finite {w : NonemptyWord A // w.size = n} := by
  by_cases hn : 0 < n
  · exact Finite.of_equiv (Fin n → A) (subtypeSizeEquivFun n hn).symm
  · refine Finite.of_equiv Empty ⟨fun e ↦ e.elim, fun w ↦ absurd (w.2 ▸ w.1.size_pos) hn,
      fun e ↦ e.elim, fun w ↦ absurd (w.2 ▸ w.1.size_pos) hn⟩

end NonemptyWord

end NonemptyWords

/-! ### Graded Lexicographic Order -/

section GrlexOrder

variable {A : Type*}

/-- Strict graded lexicographic order on `List A`: shorter words come first, and equal-length
words are ordered lexicographically by `List.Lex (· < ·)`. -/
def grlexLT [LT A] (v w : List A) : Prop :=
  v.length < w.length ∨ (v.length = w.length ∧ List.Lex (· < ·) v w)

/-- Non-strict graded lexicographic order on `List A`. -/
def grlexLE [LT A] (v w : List A) : Prop :=
  v = w ∨ grlexLT v w

theorem grlexLT_def [LT A] (v w : List A) :
    grlexLT v w = (v.length < w.length ∨ (v.length = w.length ∧ List.Lex (· < ·) v w)) := rfl

theorem grlexLE_def [LT A] (v w : List A) :
    grlexLE v w = (v = w ∨ grlexLT v w) := rfl

@[simp, grind =]
theorem grlexLT_iff [LT A] {v w : List A} :
    grlexLT v w ↔ v.length < w.length ∨ (v.length = w.length ∧ List.Lex (· < ·) v w) :=
  Iff.rfl

@[simp, grind =]
theorem grlexLE_iff [LT A] {v w : List A} :
    grlexLE v w ↔ v = w ∨ grlexLT v w := Iff.rfl

theorem grlexLT_iff_shortlex [LT A] {v w : List A} :
    grlexLT v w ↔ List.Shortlex (· < ·) v w :=
  List.shortlex_def.symm

section Linear

variable [LinearOrder A]

instance instDecidableRelGrlexLT : DecidableRel (grlexLT (A := A)) := fun v w ↦
  inferInstanceAs (Decidable (v.length < w.length ∨ (v.length = w.length ∧ List.Lex (· < ·) v w)))

instance instDecidableRelGrlexLE : DecidableRel (grlexLE (A := A)) := fun v w ↦
  inferInstanceAs (Decidable (v = w ∨ grlexLT v w))

theorem grlexLT_irrefl (v : List A) : ¬ grlexLT v v := by
  rw [grlexLT_iff_shortlex]
  have ha : Std.Asymm (List.Shortlex (· < ·) (α := A)) := inferInstance
  exact fun h ↦ ha.asymm v v h h

theorem grlexLT_asymm {v w : List A} (hvw : grlexLT v w) : ¬ grlexLT w v := by
  rw [grlexLT_iff_shortlex] at hvw ⊢
  have ha : Std.Asymm (List.Shortlex (· < ·) (α := A)) := inferInstance
  exact ha.asymm v w hvw

theorem grlexLT_trans {u v w : List A} (huv : grlexLT u v) (hvw : grlexLT v w) :
    grlexLT u w := by
  rcases huv with huv_len | ⟨huv_eq, huv_lex⟩
  · rcases hvw with hvw_len | ⟨hvw_eq, _⟩
    · exact Or.inl (huv_len.trans hvw_len)
    · exact Or.inl (hvw_eq ▸ huv_len)
  · rcases hvw with hvw_len | ⟨hvw_eq, hvw_lex⟩
    · exact Or.inl (huv_eq ▸ hvw_len)
    · exact Or.inr ⟨huv_eq.trans hvw_eq, lt_trans (α := List A) huv_lex hvw_lex⟩

theorem grlexLT_trichotomous (v w : List A) : grlexLT v w ∨ v = w ∨ grlexLT w v := by
  rcases Nat.lt_trichotomy v.length w.length with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (α := List A) v w with hl | rfl | hl
    · exact Or.inl (Or.inr ⟨h, hl⟩)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨h.symm, hl⟩))
  · exact Or.inr (Or.inr (Or.inl h))

instance instIsStrictTotalOrderGrlexLT : IsStrictTotalOrder (List A) grlexLT where
  irrefl := grlexLT_irrefl
  trans _ _ _ := grlexLT_trans
  trichotomous _ _ hab hba := (grlexLT_trichotomous _ _).resolve_left hab |>.resolve_right hba

theorem grlexLE_refl (v : List A) : grlexLE v v := Or.inl rfl

theorem grlexLE_trans {u v w : List A} (huv : grlexLE u v) (hvw : grlexLE v w) :
    grlexLE u w := by
  rcases huv with rfl | huv
  · exact hvw
  · rcases hvw with rfl | hvw
    · exact Or.inr huv
    · exact Or.inr (grlexLT_trans huv hvw)

theorem grlexLE_antisymm {v w : List A} (hvw : grlexLE v w) (hwv : grlexLE w v) : v = w := by
  rcases hvw with rfl | hvw
  · rfl
  · rcases hwv with rfl | hwv
    · rfl
    · exact False.elim (grlexLT_asymm hvw hwv)

theorem grlexLE_total (v w : List A) : grlexLE v w ∨ grlexLE w v := by
  rcases grlexLT_trichotomous v w with h | rfl | h
  · exact Or.inl (Or.inr h)
  · exact Or.inl (Or.inl rfl)
  · exact Or.inr (Or.inr h)

theorem grlexLT_iff_grlexLE_and_not_ge {v w : List A} :
    grlexLT v w ↔ grlexLE v w ∧ ¬ grlexLE w v := by
  constructor
  · intro h
    refine ⟨Or.inr h, ?_⟩
    rintro (heq | hwv)
    · rw [heq] at h; exact grlexLT_irrefl _ h
    · exact grlexLT_asymm h hwv
  · rintro ⟨heq | h, hn⟩
    · rw [heq] at hn; exact absurd (grlexLE_refl _) hn
    · exact h

/-- Graded lexicographic linear order on `NonemptyWord A`. -/
instance instLinearOrderNonemptyWord : LinearOrder (NonemptyWord A) where
  le w₁ w₂ := grlexLE w₁.val w₂.val
  lt w₁ w₂ := grlexLT w₁.val w₂.val
  le_refl w := grlexLE_refl w.val
  le_trans _ _ _ := grlexLE_trans
  le_antisymm _ _ h₁ h₂ := NonemptyWord.ext (grlexLE_antisymm h₁ h₂)
  le_total w₁ w₂ := grlexLE_total w₁.val w₂.val
  lt_iff_le_not_ge _ _ := grlexLT_iff_grlexLE_and_not_ge
  toDecidableLE w₁ w₂ := inferInstanceAs (Decidable (grlexLE w₁.val w₂.val))
  toDecidableLT w₁ w₂ := inferInstanceAs (Decidable (grlexLT w₁.val w₂.val))
  toDecidableEq := inferInstance

theorem NonemptyWord.le_iff_grlex {w₁ w₂ : NonemptyWord A} :
    w₁ ≤ w₂ ↔
      w₁ = w₂ ∨ w₁.size < w₂.size ∨ (w₁.size = w₂.size ∧ List.Lex (· < ·) w₁.val w₂.val) := by
  change grlexLE w₁.val w₂.val ↔ _
  simp [grlexLE, grlexLT, NonemptyWord.size, NonemptyWord.ext_iff]

theorem NonemptyWord.lt_iff_grlex {w₁ w₂ : NonemptyWord A} :
    w₁ < w₂ ↔ w₁.size < w₂.size ∨ (w₁.size = w₂.size ∧ List.Lex (· < ·) w₁.val w₂.val) :=
  Iff.rfl

theorem NonemptyWord.size_le_of_le {w₁ w₂ : NonemptyWord A} (h : w₁ ≤ w₂) : w₁.size ≤ w₂.size := by
  rcases NonemptyWord.le_iff_grlex.mp h with rfl | hlt | ⟨heq, _⟩
  · exact le_rfl
  · exact hlt.le
  · exact heq.le

theorem NonemptyWord.lt_of_size_lt {w₁ w₂ : NonemptyWord A} (h : w₁.size < w₂.size) : w₁ < w₂ :=
  Or.inl h

end Linear

end GrlexOrder

/-! ### Sentences and Operations -/

section Sentences

variable {A B : Type*}

/-- A sentence over an alphabet `A` is a finite sequence of nonempty words. -/
abbrev Sentence (A : Type*) := List (NonemptyWord A)

/-- A weak sentence over an alphabet `A` is a finite sequence of (possibly empty) words. -/
abbrev WeakSentence (A : Type*) := List (List A)

namespace Sentence

/-- The total number of colors in a sentence `I`. -/
def size (I : Sentence A) : ℕ := (I.map NonemptyWord.size).sum

theorem size_def (I : Sentence A) : I.size = (I.map NonemptyWord.size).sum := rfl

/-- The number of words in a sentence `I`. -/
def length (I : Sentence A) : ℕ := List.length I

theorem length_def (I : Sentence A) : Sentence.length I = List.length I := rfl

@[simp, grind =]
theorem size_nil : Sentence.size ([] : Sentence A) = 0 := rfl

@[simp, grind =]
theorem size_cons (w : NonemptyWord A) (I : Sentence A) :
    Sentence.size (w :: I) = w.size + Sentence.size I := rfl

@[grind =]
theorem size_singleton (w : NonemptyWord A) : Sentence.size [w] = w.size := by simp [size]

@[simp, grind =]
theorem size_append (I J : Sentence A) :
    Sentence.size (I ++ J) = Sentence.size I + Sentence.size J := by
  simp [size]

@[simp]
theorem length_eq_list_length (I : Sentence A) : Sentence.length I = List.length I := rfl

/-- The maximal word `w(I)` formed by concatenating all words in `I`. -/
def maxWord (I : Sentence A) : List A := (I.map NonemptyWord.val).flatten

theorem maxWord_def (I : Sentence A) : I.maxWord = (I.map NonemptyWord.val).flatten := rfl

@[simp, grind =]
theorem maxWord_nil : Sentence.maxWord ([] : Sentence A) = [] := rfl

@[simp, grind =]
theorem maxWord_cons (w : NonemptyWord A) (I : Sentence A) :
    Sentence.maxWord (w :: I) = w.val ++ Sentence.maxWord I := rfl

@[grind =]
theorem maxWord_singleton (w : NonemptyWord A) : Sentence.maxWord [w] = w.val := by simp [maxWord]

@[simp, grind =]
theorem maxWord_append (I J : Sentence A) :
    Sentence.maxWord (I ++ J) = Sentence.maxWord I ++ Sentence.maxWord J := by
  simp [maxWord]

@[simp, grind =]
theorem length_maxWord (I : Sentence A) : I.maxWord.length = I.size := by
  induction I with
  | nil => rfl
  | cons w I ih => simp [ih, NonemptyWord.size]

theorem size_eq_zero_iff {I : Sentence A} : Sentence.size I = 0 ↔ I = [] := by
  cases I with
  | nil => simp
  | cons w I =>
    have hw : 0 < w.size := w.size_pos
    simp only [size_cons, List.cons_ne_nil, iff_false]
    omega

/-- Concatenate all words of a nonempty sentence into a single `NonemptyWord`. -/
def concatWords (I : Sentence A) (hI : I ≠ []) : NonemptyWord A :=
  ⟨I.maxWord, fun h ↦ by
    apply hI
    rw [← size_eq_zero_iff, ← length_maxWord, h, List.length_nil]⟩

@[simp, grind =]
theorem val_concatWords (I : Sentence A) (hI : I ≠ []) :
    (concatWords I hI).val = I.maxWord := rfl

@[simp, grind =]
theorem size_concatWords (I : Sentence A) (hI : I ≠ []) :
    (concatWords I hI).size = I.size := length_maxWord I

/-- The composition `wℓ(I)` of word lengths of a sentence `I`. -/
def wordLengths (I : Sentence A) : Composition I.size where
  blocks := I.map NonemptyWord.size
  blocks_pos := by
    intro i hi
    rcases List.mem_map.mp hi with ⟨w, _, rfl⟩
    exact w.size_pos
  blocks_sum := rfl

@[simp, grind =]
theorem wordLengths_blocks (I : Sentence A) : I.wordLengths.blocks = I.map NonemptyWord.size := rfl

@[simp, grind =]
theorem wordLengths_length (I : Sentence A) : I.wordLengths.length = List.length I := by
  simp [Composition.length]

/-- Reconstruct a sentence from a word `w` and a composition `c` of `w.length`. -/
def ofWordComposition (w : List A) (c : Composition w.length) : Sentence A :=
  (w.splitWrtComposition c).pmap (fun l hl ↦ ⟨l, hl⟩) fun _ hl ↦
    List.ne_nil_of_length_pos (List.length_pos_of_mem_splitWrtComposition hl)

@[grind =]
theorem length_ofWordComposition (w : List A) (c : Composition w.length) :
    (ofWordComposition w c).length = c.length := by
  simp [ofWordComposition]

@[simp, grind =]
theorem map_val_ofWordComposition (w : List A) (c : Composition w.length) :
    (ofWordComposition w c).map NonemptyWord.val = w.splitWrtComposition c := by
  rw [ofWordComposition, list_map_pmap]
  simp

@[simp, grind =]
theorem maxWord_ofWordComposition (w : List A) (c : Composition w.length) :
    (ofWordComposition w c).maxWord = w := by
  rw [maxWord_def, map_val_ofWordComposition, List.flatten_splitWrtComposition]

@[simp, grind =]
theorem size_ofWordComposition (w : List A) (c : Composition w.length) :
    (ofWordComposition w c).size = w.length := by
  rw [← length_maxWord, maxWord_ofWordComposition]

@[simp, grind =]
theorem map_size_ofWordComposition (w : List A) (c : Composition w.length) :
    (ofWordComposition w c).map NonemptyWord.size = c.blocks := by
  have hs : (ofWordComposition w c).map NonemptyWord.size =
      ((ofWordComposition w c).map NonemptyWord.val).map List.length := by
    rw [List.map_map]
    rfl
  rw [hs, map_val_ofWordComposition, List.map_length_splitWrtComposition]

theorem wordLengths_blocks_ofWordComposition (w : List A) (c : Composition w.length) :
    (ofWordComposition w c).wordLengths.blocks = c.blocks := by
  simp

@[simp]
theorem ofWordComposition_wordLengths (I : Sentence A) :
    ofWordComposition I.maxWord (I.wordLengths.cast I.length_maxWord.symm) = I := by
  apply (List.map_injective_iff.mpr fun _ _ h ↦ NonemptyWord.ext h).eq_iff.mp
  rw [map_val_ofWordComposition]
  apply List.splitWrtComposition_flatten
  rw [List.map_map]
  rfl

theorem ofWordComposition_injective (w : List A) :
    Function.Injective (ofWordComposition w) := by
  intro c₁ c₂ h
  ext1
  have hb := congrArg (fun I : Sentence A ↦ I.wordLengths.blocks) h
  simpa using hb

/-- Equivalence between `Sentence A` and pairs `(w, c)` with `w : List A` and
`c : Composition w.length`. -/
def equivWordSigmaComposition : Sentence A ≃ Σ w : List A, Composition w.length where
  toFun I := ⟨I.maxWord, I.wordLengths.cast I.length_maxWord.symm⟩
  invFun wc := ofWordComposition wc.1 wc.2
  left_inv := ofWordComposition_wordLengths
  right_inv wc := by
    rcases wc with ⟨w, c⟩
    have hmax : (ofWordComposition w c).maxWord = w := maxWord_ofWordComposition w c
    refine Sigma.ext hmax ?_
    dsimp only
    have h1 : (ofWordComposition w c).wordLengths.cast
        (length_maxWord (ofWordComposition w c)).symm =
        c.cast (congrArg List.length hmax.symm) := by
      ext1
      simp
    change (ofWordComposition w c).wordLengths.cast
      (length_maxWord (ofWordComposition w c)).symm ≍ c
    rw [h1]
    exact Composition.cast_heq c _

/-- Near-concatenation `I ⊙ J` of two sentences: concatenates the last word of `I` with the
first word of `J` when both are nonempty. -/
def nearConcat : Sentence A → Sentence A → Sentence A
  | [], J => J
  | [w], [] => [w]
  | [w], v :: J => (w ++ v) :: J
  | u :: v :: I, J => u :: nearConcat (v :: I) J

@[simp, grind =]
theorem nearConcat_nil_left (J : Sentence A) : nearConcat ([] : Sentence A) J = J := rfl

@[simp, grind =]
theorem nearConcat_nil_right : ∀ I : Sentence A, nearConcat I [] = I
  | [] => rfl
  | [_] => rfl
  | u :: v :: I => congrArg (u :: ·) (nearConcat_nil_right (v :: I))

@[simp, grind =]
theorem nearConcat_singleton_cons (w v : NonemptyWord A) (J : Sentence A) :
    nearConcat [w] (v :: J) = (w ++ v) :: J := rfl

@[simp]
theorem nearConcat_cons_cons (u v : NonemptyWord A) (I J : Sentence A) :
    nearConcat (u :: v :: I) J = u :: nearConcat (v :: I) J := rfl

private lemma nearConcat_cons_left (u : NonemptyWord A) : ∀ (I J : Sentence A),
    I ≠ [] → nearConcat (u :: I) J = u :: nearConcat I J
  | [], _, h => absurd rfl h
  | _ :: _, _, _ => rfl

private lemma nearConcat_cons_ne_nil (u : NonemptyWord A) (I J : Sentence A) :
    nearConcat (u :: I) J ≠ [] := by
  cases I <;> cases J <;> simp

@[simp, grind =]
theorem maxWord_nearConcat : ∀ I J : Sentence A,
    (I.nearConcat J).maxWord = I.maxWord ++ J.maxWord
  | [], _ => by simp
  | [w], [] => by simp
  | [w], v :: J => by simp [List.append_assoc]
  | u :: v :: I, J => by
    have ih := maxWord_nearConcat (v :: I) J
    rw [nearConcat_cons_cons, maxWord_cons, ih, maxWord_cons, maxWord_cons]
    simp [List.append_assoc]

@[simp, grind =]
theorem size_nearConcat (I J : Sentence A) :
    (I.nearConcat J).size = I.size + J.size := by
  rw [← length_maxWord, ← length_maxWord I, ← length_maxWord J, maxWord_nearConcat,
    List.length_append]

theorem length_nearConcat {I J : Sentence A} (hI : I ≠ []) (hJ : J ≠ []) :
    (I.nearConcat J).length = List.length I + List.length J - 1 := by
  match I with
  | [] => exact absurd rfl hI
  | [_] =>
    cases J with
    | nil => exact absurd rfl hJ
    | cons _ _ => simp
  | u :: v :: I =>
    have ih := length_nearConcat (I := v :: I) (J := J) (List.cons_ne_nil _ _) hJ
    rw [nearConcat_cons_cons, length_def, List.length_cons, ← length_def, ih]
    simp only [List.length_cons]
    omega

theorem nearConcat_assoc : ∀ I J K : Sentence A,
    (I.nearConcat J).nearConcat K = I.nearConcat (J.nearConcat K)
  | [], _, _ => by simp
  | [w], [], _ => by simp
  | [w], [v], [] => by simp
  | [w], [v], u :: K => by simp [NonemptyWord.append_assoc]
  | [w], v₁ :: v₂ :: J, K => by simp
  | u₁ :: u₂ :: I, J, K => by
    have ih := nearConcat_assoc (u₂ :: I) J K
    rw [nearConcat_cons_cons, nearConcat_cons_left u₁ _ K (nearConcat_cons_ne_nil u₂ I J), ih,
      nearConcat_cons_left u₁ _ _ (by cases J <;> cases K <;> simp)]

/-- Reversal `I^r` of a sentence `I` (reverses the list of words). -/
def reverse (I : Sentence A) : Sentence A := List.reverse I

theorem reverse_def (I : Sentence A) : I.reverse = List.reverse I := rfl

@[simp, grind =]
theorem reverse_nil : Sentence.reverse ([] : Sentence A) = [] := rfl

@[simp, grind =]
theorem reverse_singleton (w : NonemptyWord A) : Sentence.reverse [w] = [w] := rfl

@[simp, grind =]
theorem reverse_reverse (I : Sentence A) : I.reverse.reverse = I := List.reverse_reverse I

theorem reverse_append (I J : Sentence A) : (I ++ J).reverse = J.reverse ++ I.reverse :=
  List.reverse_append

@[simp, grind =]
theorem size_reverse (I : Sentence A) : I.reverse.size = I.size := by
  simp [size, reverse]

@[grind =]
theorem length_reverse (I : Sentence A) : I.reverse.length = I.length := List.length_reverse

/-- Complement of a composition `c : Composition n` via boundary complementation. -/
def compComplement {n : ℕ} (c : Composition n) : Composition n :=
  (compositionEquiv n).symm
    { boundaries := insert 0 (insert (Fin.last n) (Finset.univ \ c.boundaries))
      zero_mem := Finset.mem_insert_self _ _
      getLast_mem := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _) }

theorem mem_boundaries_compComplement {n : ℕ} (c : Composition n) {i : Fin (n + 1)}
    (hi0 : i ≠ 0) (hil : i ≠ Fin.last n) :
    i ∈ (compComplement c).boundaries ↔ i ∉ c.boundaries := by
  simp [compComplement, compositionEquiv, hi0, hil]

@[simp]
theorem compComplement_compComplement {n : ℕ} (c : Composition n) :
    compComplement (compComplement c) = c := by
  apply (compositionEquiv n).injective
  ext i
  change i ∈ (compComplement (compComplement c)).boundaries ↔ i ∈ c.boundaries
  by_cases hi0 : i = 0
  · subst hi0
    exact iff_of_true (compComplement (compComplement c)).toCompositionAsSet.zero_mem
      c.toCompositionAsSet.zero_mem
  · by_cases hil : i = Fin.last n
    · subst hil
      exact iff_of_true (compComplement (compComplement c)).toCompositionAsSet.getLast_mem
        c.toCompositionAsSet.getLast_mem
    · rw [mem_boundaries_compComplement (compComplement c) hi0 hil,
        mem_boundaries_compComplement c hi0 hil, not_not]

@[simp]
theorem compComplement_zero (c : Composition 0) : compComplement c = c := by
  apply (compositionEquiv 0).injective
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  exact iff_of_true (compComplement c).toCompositionAsSet.zero_mem c.toCompositionAsSet.zero_mem

private lemma ofWordComposition_eq {w₁ w₂ : List A} (hw : w₁ = w₂)
    {c₁ : Composition w₁.length} {c₂ : Composition w₂.length} (hb : c₁.blocks = c₂.blocks) :
    ofWordComposition w₁ c₁ = ofWordComposition w₂ c₂ := by
  subst hw
  rw [Composition.ext hb]

/-- The complement `I^c` of a sentence `I`: the unique sentence with the same maximal word
splitting at exactly the interior positions where `I` does not split. -/
def complement (I : Sentence A) : Sentence A :=
  ofWordComposition I.maxWord (compComplement (I.wordLengths.cast I.length_maxWord.symm))

@[simp, grind =]
theorem maxWord_complement (I : Sentence A) : I.complement.maxWord = I.maxWord := by
  simp [complement]

@[simp, grind =]
theorem size_complement (I : Sentence A) : I.complement.size = I.size := by
  simp [complement]

@[simp, grind =]
theorem complement_nil : Sentence.complement ([] : Sentence A) = [] :=
  size_eq_zero_iff.mp (by simp)

@[simp]
theorem complement_complement (I : Sentence A) : I.complement.complement = I := by
  have hm : I.complement.maxWord.length = I.maxWord.length :=
    congrArg List.length (maxWord_complement I)
  have hcast : (I.complement.wordLengths.cast I.complement.length_maxWord.symm).blocks =
      ((compComplement (I.wordLengths.cast I.length_maxWord.symm)).cast hm.symm).blocks := by
    simp only [Composition.cast_blocks, wordLengths_blocks]
    exact map_size_ofWordComposition I.maxWord
      (compComplement (I.wordLengths.cast I.length_maxWord.symm))
  have hcomp_cast : ∀ {m n : ℕ} (h : m = n) (c : Composition m),
      compComplement (c.cast h) = (compComplement c).cast h := by
    intro m n h c; subst h; rfl
  have hce : I.complement.wordLengths.cast I.complement.length_maxWord.symm =
      (compComplement (I.wordLengths.cast I.length_maxWord.symm)).cast hm.symm :=
    Composition.ext hcast
  have hblocks : (compComplement (I.complement.wordLengths.cast
      I.complement.length_maxWord.symm)).blocks =
      (I.wordLengths.cast I.length_maxWord.symm).blocks := by
    rw [hce, hcomp_cast hm.symm, compComplement_compComplement]
    rfl
  rw [complement]
  exact (ofWordComposition_eq (maxWord_complement I) hblocks).trans
    (ofWordComposition_wordLengths I)

/-! ### Sentence Refinement -/

/-- Refinement relation `c₁ ≤ c₂` on compositions of `n`: `c₂`'s block boundaries are contained
in `c₁`'s block boundaries (`c₁` is a refinement of `c₂`). -/
def CompRefines {n : ℕ} (c₁ c₂ : Composition n) : Prop :=
  c₂.boundaries ⊆ c₁.boundaries

/-- Refinement partial order on compositions of `n`. -/
scoped instance instPartialOrderComposition (n : ℕ) : PartialOrder (Composition n) where
  le := CompRefines
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm c₁ c₂ h₁ h₂ :=
    (compositionEquiv n).injective (CompositionAsSet.ext (Finset.Subset.antisymm h₂ h₁))

private lemma compRefines_iff {n : ℕ} {c₁ c₂ : Composition n} :
    c₁ ≤ c₂ ↔ c₂.boundaries ⊆ c₁.boundaries := Iff.rfl

/-- Decidable refinement ordering on compositions of a fixed size `n`. -/
scoped instance instDecidableRelCompRefines (n : ℕ) :
    DecidableRel (fun c₁ c₂ : Composition n ↦ c₁ ≤ c₂) := fun c₁ c₂ ↦
  inferInstanceAs (Decidable (c₂.boundaries ⊆ c₁.boundaries))

/-- Sentence refinement `I ⪯ J`: `I` and `J` have the same maximal word and `I`'s split
positions include all of `J`'s split positions. -/
def Refines (I J : Sentence A) : Prop :=
  ∃ h : I.size = J.size, I.maxWord = J.maxWord ∧ I.wordLengths.cast h ≤ J.wordLengths

theorem refines_def (I J : Sentence A) :
    I.Refines J =
      (∃ h : I.size = J.size, I.maxWord = J.maxWord ∧ I.wordLengths.cast h ≤ J.wordLengths) := rfl

/-- Boundary points `I.wordLengths.boundaries` in `Fin (I.size + 1)`. -/
def splitPoints (I : Sentence A) : Finset (Fin (I.size + 1)) :=
  I.wordLengths.boundaries

theorem mem_splitPoints_iff (I : Sentence A) {k : Fin (I.size + 1)} :
    k ∈ I.splitPoints ↔ ∃ j : Fin (I.length + 1), (I.wordLengths.sizeUpTo j : ℕ) = k.1 := by
  simp only [splitPoints, Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Fin.ext_iff, Composition.boundary]
  exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by simpa using j.2⟩, hj⟩,
    fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by simpa using j.2⟩, hj⟩⟩

private lemma mem_cast_boundaries_iff {m n : ℕ} (h : m = n) (c : Composition m)
    {x : Fin (n + 1)} :
    x ∈ (c.cast h).boundaries ↔ ⟨x.1, by omega⟩ ∈ c.boundaries := by
  subst h; rfl

theorem refines_iff_splitPoints (I J : Sentence A) :
    I.Refines J ↔ ∃ h : I.size = J.size,
      I.maxWord = J.maxWord ∧
        ∀ k ∈ J.splitPoints, (⟨k.1, by omega⟩ : Fin (I.size + 1)) ∈ I.splitPoints := by
  constructor
  · rintro ⟨h, hm, hle⟩
    exact ⟨h, hm, fun k hk ↦ (mem_cast_boundaries_iff h I.wordLengths).mp (hle hk)⟩
  · rintro ⟨h, hm, hsub⟩
    exact ⟨h, hm, fun k hk ↦ (mem_cast_boundaries_iff h I.wordLengths).mpr (hsub k hk)⟩

private lemma mem_splitPoints_iff_mem_cast_boundaries (J : Sentence A) {k : Fin (J.size + 1)} :
    k ∈ J.splitPoints ↔
      (⟨k.1, by rw [J.length_maxWord]; exact k.2⟩ : Fin (J.maxWord.length + 1)) ∈
        (J.wordLengths.cast J.length_maxWord.symm).boundaries := by
  have hk := mem_cast_boundaries_iff J.length_maxWord.symm J.wordLengths
    (x := ⟨k.1, by rw [J.length_maxWord]; exact k.2⟩)
  simpa only [splitPoints] using hk.symm

/-- At every interior boundary `0 < k < I.size`, `I^c` splits iff `I` does not split
(`main.tex` L396). -/
theorem mem_splitPoints_complement_iff (I : Sentence A) {k : Fin (I.complement.size + 1)}
    (hk0 : k.1 ≠ 0) (hkl : k.1 ≠ I.size) :
    k ∈ I.complement.splitPoints ↔
      (⟨k.1, by simpa [size_complement] using k.2⟩ : Fin (I.size + 1)) ∉ I.splitPoints := by
  have hk_size : k.1 < I.size + 1 := by simpa [size_complement] using k.2
  let c₀ : Composition I.maxWord.length := I.wordLengths.cast I.length_maxWord.symm
  let c₁ : Composition I.complement.maxWord.length :=
    I.complement.wordLengths.cast I.complement.length_maxWord.symm
  have hm : I.complement.maxWord.length = I.maxWord.length :=
    congrArg List.length (maxWord_complement I)
  have hcast : c₁.blocks = ((compComplement c₀).cast hm.symm).blocks := by
    simp only [c₁, Composition.cast_blocks, wordLengths_blocks]
    rw [complement]
    exact map_size_ofWordComposition I.maxWord (compComplement c₀)
  have hc1 : c₁ = (compComplement c₀).cast hm.symm := Composition.ext hcast
  have h1 : k ∈ I.complement.splitPoints ↔
      (⟨k.1, by rw [I.complement.length_maxWord]; exact k.2⟩ :
        Fin (I.complement.maxWord.length + 1)) ∈ c₁.boundaries :=
    mem_splitPoints_iff_mem_cast_boundaries I.complement
  have h0 : (⟨k.1, hk_size⟩ : Fin (I.size + 1)) ∈ I.splitPoints ↔
      (⟨k.1, by rw [I.length_maxWord]; exact hk_size⟩ :
        Fin (I.maxWord.length + 1)) ∈ c₀.boundaries :=
    mem_splitPoints_iff_mem_cast_boundaries I
  rw [h1, h0, hc1, mem_cast_boundaries_iff]
  exact mem_boundaries_compComplement c₀
    (fun h ↦ hk0 (congrArg Fin.val h))
    (fun h ↦ hkl ((congrArg Fin.val h).trans I.length_maxWord))

/-- Uniqueness characterization of sentence complement (`main.tex` L396): `J = I^c` iff
`w(J) = w(I)` and `J` splits at interior positions iff `I` does not. -/
theorem eq_complement_iff {I J : Sentence A} :
    J = I.complement ↔
      ∃ h : J.size = I.size, J.maxWord = I.maxWord ∧
        ∀ k : Fin (I.size + 1), k.1 ≠ 0 → k.1 ≠ I.size →
          ((⟨k.1, by omega⟩ : Fin (J.size + 1)) ∈ J.splitPoints ↔ k ∉ I.splitPoints) := by
  constructor
  · rintro rfl
    refine ⟨size_complement I, maxWord_complement I, fun k hk0 hkl ↦ ?_⟩
    exact mem_splitPoints_complement_iff I
      (k := ⟨k.1, by rw [size_complement]; exact k.2⟩) hk0 hkl
  · rintro ⟨hs, hm, hsp⟩
    have hs' : J.size = I.complement.size := hs.trans (size_complement I).symm
    have hcomp : J.wordLengths.cast hs' = I.complement.wordLengths := by
      apply (compositionEquiv I.complement.size).injective
      ext x
      change x ∈ (J.wordLengths.cast hs').boundaries ↔ x ∈ I.complement.wordLengths.boundaries
      by_cases hx0 : x = 0
      · subst hx0
        exact iff_of_true (J.wordLengths.cast hs').toCompositionAsSet.zero_mem
          I.complement.wordLengths.toCompositionAsSet.zero_mem
      · by_cases hxl : x = Fin.last I.complement.size
        · subst hxl
          exact iff_of_true (J.wordLengths.cast hs').toCompositionAsSet.getLast_mem
            I.complement.wordLengths.toCompositionAsSet.getLast_mem
        · have hx0' : x.1 ≠ 0 := fun h ↦ hx0 (Fin.ext h)
          have hxl' : x.1 ≠ I.size := fun h ↦
            hxl (Fin.ext (h.trans (size_complement I).symm))
          have hx_sz : x.1 < I.size + 1 := by simpa [size_complement] using x.2
          have hx_J : x.1 < J.size + 1 := by omega
          rw [mem_cast_boundaries_iff]
          change (⟨x.1, hx_J⟩ : Fin (J.size + 1)) ∈ J.splitPoints ↔
            x ∈ I.complement.splitPoints
          rw [mem_splitPoints_complement_iff I hx0' hxl']
          simpa only using hsp ⟨x.1, hx_sz⟩ hx0' hxl'
    have hm' : J.maxWord = I.complement.maxWord := hm.trans (maxWord_complement I).symm
    have hblocks : (J.wordLengths.cast J.length_maxWord.symm).blocks =
        (I.complement.wordLengths.cast I.complement.length_maxWord.symm).blocks := by
      rw [Composition.cast_blocks, Composition.cast_blocks]
      have hcb := congrArg Composition.blocks hcomp
      rw [Composition.cast_blocks] at hcb
      exact hcb
    rw [← ofWordComposition_wordLengths J, ← ofWordComposition_wordLengths I.complement]
    exact ofWordComposition_eq hm' hblocks

theorem refines_refl (I : Sentence A) : I.Refines I := ⟨rfl, rfl, le_rfl⟩

theorem refines_antisymm {I J : Sentence A} (hIJ : I.Refines J) (hJI : J.Refines I) : I = J := by
  rcases hIJ with ⟨hs, hm, hle⟩
  rcases hJI with ⟨hs', _, hge⟩
  have hwl : I.wordLengths.cast hs = J.wordLengths := by
    apply le_antisymm hle
    intro x hx
    have hx_i : (⟨x.1, by omega⟩ : Fin (I.size + 1)) ∈ I.wordLengths.boundaries :=
      (mem_cast_boundaries_iff hs I.wordLengths (x := x)).mp hx
    have hge_x := hge hx_i
    rw [mem_cast_boundaries_iff hs' J.wordLengths] at hge_x
    exact hge_x
  have hblocks : I.wordLengths.blocks = J.wordLengths.blocks := by
    simpa using congrArg Composition.blocks hwl
  have hlen : (I.map NonemptyWord.val).map List.length =
      (J.map NonemptyWord.val).map List.length := by
    rw [List.map_map, List.map_map]
    exact hblocks
  exact (List.map_injective_iff.mpr fun _ _ h ↦ NonemptyWord.ext h)
    (List.eq_iff_flatten_eq.mpr ⟨hm, hlen⟩)

theorem refines_trans {I J K : Sentence A} (hIJ : I.Refines J) (hJK : J.Refines K) :
    I.Refines K := by
  rcases hIJ with ⟨hs1, hm1, hle1⟩
  rcases hJK with ⟨hs2, hm2, hle2⟩
  refine ⟨hs1.trans hs2, hm1.trans hm2, fun x hx ↦ ?_⟩
  rw [mem_cast_boundaries_iff]
  have hx1 : (⟨x.1, by omega⟩ : Fin (J.size + 1)) ∈ J.wordLengths.boundaries :=
    (mem_cast_boundaries_iff hs2 J.wordLengths).mp (hle2 hx)
  exact (mem_cast_boundaries_iff hs1 I.wordLengths).mp (hle1 hx1)

theorem Refines.size_eq {I J : Sentence A} (h : I.Refines J) : I.size = J.size := h.1

theorem Refines.maxWord_eq {I J : Sentence A} (h : I.Refines J) : I.maxWord = J.maxWord := h.2.1

theorem Refines.length_ge {I J : Sentence A} (h : I.Refines J) : J.length ≤ I.length := by
  rcases h with ⟨hs, _, hle⟩
  have hcard := Finset.card_le_card hle
  rw [Composition.card_boundaries_eq_succ_length,
    Composition.card_boundaries_eq_succ_length] at hcard
  have h1 : (I.wordLengths.cast hs).length = I.length := by
    simp [Composition.length]
  have h2 : J.wordLengths.length = J.length := by
    simp [Composition.length]
  omega

instance instDecidableRelRefines [DecidableEq A] : DecidableRel (Refines (A := A)) := fun I J ↦
  if hs : I.size = J.size then
    decidable_of_iff (I.maxWord = J.maxWord ∧ I.wordLengths.cast hs ≤ J.wordLengths)
      ⟨fun h ↦ ⟨hs, h⟩, fun ⟨_, h⟩ ↦ h⟩
  else
    isFalse (fun h ↦ hs h.1)

theorem refines_ofWordComposition_iff {w : List A} {c₁ c₂ : Composition w.length} :
    (ofWordComposition w c₁).Refines (ofWordComposition w c₂) ↔ c₁ ≤ c₂ := by
  have hwl (c : Composition w.length) :
      (ofWordComposition w c).wordLengths = c.cast (size_ofWordComposition w c).symm :=
    Composition.ext (by simp)
  constructor
  · rintro ⟨hs, _, hle⟩ x hx
    have hx' : (⟨x.1, by simp [size_ofWordComposition]⟩ :
        Fin ((ofWordComposition w c₂).size + 1)) ∈
        (ofWordComposition w c₂).wordLengths.boundaries := by
      rw [hwl c₂, mem_cast_boundaries_iff]
      exact hx
    have h1 := hle hx'
    rw [mem_cast_boundaries_iff, hwl c₁, mem_cast_boundaries_iff] at h1
    exact h1
  · intro hle
    refine ⟨by simp, by simp, fun x hx ↦ ?_⟩
    rw [mem_cast_boundaries_iff, hwl c₁, mem_cast_boundaries_iff]
    rw [hwl c₂, mem_cast_boundaries_iff] at hx
    exact hle hx

private lemma size_take_wordLengths {u : Sentence A} (k : ℕ) :
    Sentence.size (u.take k) = u.wordLengths.sizeUpTo k := by
  simp [size, Composition.sizeUpTo, wordLengths, List.map_take]

private lemma refines_split_step {u : Sentence A} {w : NonemptyWord A} {v : Sentence A}
    (hus : u.size = Sentence.size (w :: v)) (hum : u.maxWord = Sentence.maxWord (w :: v))
    (hsub : ∀ k ∈ (Sentence.wordLengths (w :: v)).boundaries,
      (⟨k.1, by omega⟩ : Fin (u.size + 1)) ∈ u.wordLengths.boundaries) :
    ∃ j : ℕ, ∃ (h1 : Sentence.size (u.take j) = w.size) (h2 : Sentence.size (u.drop j) = v.size),
      Sentence.maxWord (u.take j) = w.val ∧ Sentence.maxWord (u.drop j) = v.maxWord ∧
      u.take j ≠ [] ∧
      concatWords (u.take j) (fun h0 ↦ by
        have : Sentence.size (u.take j) = 0 := by rw [h0]; rfl
        have := w.size_pos; omega) = w ∧
      (∀ k ∈ v.wordLengths.boundaries,
        (⟨k.1, by omega⟩ : Fin (Sentence.size (u.drop j) + 1)) ∈
          (Sentence.wordLengths (u.drop j)).boundaries) := by
  have hw_le : w.size ≤ Sentence.size (w :: v) := by rw [size_cons]; omega
  have hmem_v : (⟨w.size, Nat.lt_succ_of_le hw_le⟩ : Fin (Sentence.size (w :: v) + 1)) ∈
      (Sentence.wordLengths (w :: v)).boundaries := by
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff]
    refine ⟨⟨1, by simp only [wordLengths_length, List.length_cons]; omega⟩, ?_⟩
    change (Composition.sizeUpTo (wordLengths (w :: v)) 1 : ℕ) = w.size
    simp [Composition.sizeUpTo, wordLengths]
  have hmem_u := hsub ⟨w.size, Nat.lt_succ_of_le hw_le⟩ hmem_v
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff] at hmem_u
  rcases hmem_u with ⟨j, hj⟩
  change u.wordLengths.sizeUpTo j.1 = w.size at hj
  let u₁ : Sentence A := u.take j.1
  let u₂ : Sentence A := u.drop j.1
  have hu_eq : u₁ ++ u₂ = u := List.take_append_drop j.1 u
  have hu₁_size : u₁.size = w.size := (size_take_wordLengths j.1).trans hj
  have hu₂_size : u₂.size = v.size := by
    have := congrArg Sentence.size hu_eq
    rw [size_append, hu₁_size] at this
    rw [size_cons] at hus
    omega
  have hum' : u₁.maxWord ++ u₂.maxWord = w.val ++ v.maxWord := by
    rw [← maxWord_append, hu_eq]; exact hum
  have hu₁_max : u₁.maxWord = w.val :=
    List.append_inj_left hum' (by rw [length_maxWord, hu₁_size, NonemptyWord.size_def])
  have hu₂_max : u₂.maxWord = v.maxWord :=
    List.append_inj_right hum' (by rw [length_maxWord, hu₁_size, NonemptyWord.size_def])
  have hu₁_ne : u₁ ≠ [] := fun h0 ↦ by
    have := w.size_pos
    rw [h0, size_nil] at hu₁_size
    omega
  refine ⟨j.1, hu₁_size, hu₂_size, hu₁_max, hu₂_max, hu₁_ne, NonemptyWord.ext hu₁_max, ?_⟩
  intro k hk
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff] at hk ⊢
  rcases hk with ⟨m, hm⟩
  change v.wordLengths.sizeUpTo m.1 = k.1 at hm
  have hk_le : w.size + k.1 ≤ Sentence.size (w :: v) := by
    rw [size_cons]
    have := Nat.lt_succ_iff.mp k.2
    omega
  have hm_mem : (⟨w.size + k.1, Nat.lt_succ_of_le hk_le⟩ : Fin (Sentence.size (w :: v) + 1)) ∈
      (Sentence.wordLengths (w :: v)).boundaries := by
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff]
    refine ⟨⟨m.1 + 1, by
      have hm2 := m.2
      simp only [wordLengths_length] at hm2
      simp only [wordLengths_length, List.length_cons]
      omega⟩, ?_⟩
    change (wordLengths (w :: v)).sizeUpTo (m.1 + 1) = w.size + k.1
    rw [← hm, ← size_take_wordLengths, List.take_succ_cons, size_cons, size_take_wordLengths]
  have hk_u := hsub ⟨w.size + k.1, Nat.lt_succ_of_le hk_le⟩ hm_mem
  simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
    RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff] at hk_u
  rcases hk_u with ⟨p, hp⟩
  change u.wordLengths.sizeUpTo p.1 = w.size + k.1 at hp
  have hj_le_len : j.1 ≤ u.wordLengths.length := Nat.lt_succ_iff.mp j.2
  have hp_le_len : p.1 ≤ u.wordLengths.length := Nat.lt_succ_iff.mp p.2
  have hp_ge : j.1 ≤ p.1 := by
    by_contra hlt
    have hlt_len : p.1 < u.wordLengths.length := Nat.lt_of_lt_of_le (by omega) hj_le_len
    have hmono : u.wordLengths.sizeUpTo p.1 < u.wordLengths.sizeUpTo j.1 :=
      (u.wordLengths.sizeUpTo_strict_mono hlt_len).trans_le
        (u.wordLengths.monotone_sizeUpTo (by omega))
    omega
  have hpj_lt : p.1 - j.1 < (Sentence.wordLengths (u.drop j.1)).length + 1 := by
    have h1 : (Sentence.wordLengths (u.drop j.1)).length = List.length (u.drop j.1) :=
      wordLengths_length _
    have h2 : u.wordLengths.length = List.length u := wordLengths_length u
    have h3 : List.length (u.drop j.1) = List.length u - j.1 := List.length_drop
    omega
  refine ⟨⟨p.1 - j.1, hpj_lt⟩, ?_⟩
  change (Sentence.wordLengths (u.drop j.1)).sizeUpTo (p.1 - j.1) = k.1
  have htake_eq : u.take p.1 = u.take j.1 ++ (u.drop j.1).take (p.1 - j.1) := by
    have := List.take_append_drop j.1 (u.take p.1)
    rw [List.take_take, min_eq_left hp_ge, List.drop_take] at this
    exact this.symm
  have hsum := congrArg Sentence.size htake_eq
  rw [size_append, size_take_wordLengths, size_take_wordLengths, size_take_wordLengths] at hsum
  omega

private lemma blocks_maxWord_and_boundaries (L : List (Sentence A)) (hL : ∀ B ∈ L, B ≠ []) :
    Sentence.maxWord (L.pmap concatWords hL) = Sentence.maxWord L.flatten ∧
      (∀ x : Fin (Sentence.size (L.pmap concatWords hL) + 1),
        x ∈ (Sentence.wordLengths (L.pmap concatWords hL)).boundaries →
        ∃ m : Fin (L.flatten.length + 1), (Sentence.wordLengths L.flatten).sizeUpTo m.1 = x.1) := by
  induction L with
  | nil =>
    refine ⟨rfl, fun x _ ↦ ⟨⟨0, by simp⟩, ?_⟩⟩
    have hx := x.2
    simp only [List.pmap_nil, size_nil, zero_add] at hx
    simp only [List.flatten_nil, Composition.sizeUpTo_zero]
    omega
  | cons B L ih =>
    have hBne := hL B List.mem_cons_self
    have hLne : ∀ B' ∈ L, B' ≠ [] := fun B' hB' ↦ hL B' (List.mem_cons_of_mem _ hB')
    obtain ⟨ih_max, ih_bd⟩ := ih hLne
    refine ⟨by simp only [List.pmap_cons, maxWord_cons, val_concatWords, List.flatten_cons,
        maxWord_append, ih_max], fun x hx ↦ ?_⟩
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff] at hx
    rcases hx with ⟨j, hj⟩
    change (Sentence.wordLengths (concatWords B hBne :: L.pmap concatWords hLne)).sizeUpTo j.1 = x.1
      at hj
    rcases Nat.eq_zero_or_pos j.1 with hj0 | hj_pos
    · refine ⟨⟨0, by simp⟩, ?_⟩
      change (Sentence.wordLengths (B :: L).flatten).sizeUpTo 0 = x.1
      rw [hj0, Composition.sizeUpTo_zero] at hj
      rw [Composition.sizeUpTo_zero, hj]
    · have hj_lt : j.1 < (B :: L).length + 1 := by
        have hj2 := j.2
        simp only [wordLengths_length, List.length_pmap] at hj2
        exact hj2
      let j' : Fin ((Sentence.wordLengths (L.pmap concatWords hLne)).length + 1) :=
        ⟨j.1 - 1, by
          simp only [wordLengths_length, List.length_pmap, List.length_cons] at hj_lt ⊢
          omega⟩
      have htake : (concatWords B hBne :: L.pmap concatWords hLne).take j.1 =
          concatWords B hBne :: (L.pmap concatWords hLne).take j'.1 := by
        rw [show j.1 = j'.1 + 1 by simp [j']; omega, List.take_succ_cons]
      have hx_eq : B.size +
          (Sentence.wordLengths (L.pmap concatWords hLne)).sizeUpTo j'.1 = x.1 := by
        rw [← size_take_wordLengths, htake, size_cons, size_concatWords,
          size_take_wordLengths] at hj
        exact hj
      have hsz_cons : Sentence.size ((B :: L).pmap concatWords hL) =
          B.size + Sentence.size (L.pmap concatWords hLne) := by
        rw [List.pmap_cons, size_cons, size_concatWords]
      have hx_lt : x.1 - B.size < Sentence.size (L.pmap concatWords hLne) + 1 := by
        have hx2 := x.2
        omega
      have hmem' : (⟨x.1 - B.size, hx_lt⟩ : Fin (Sentence.size (L.pmap concatWords hLne) + 1)) ∈
          (Sentence.wordLengths (L.pmap concatWords hLne)).boundaries := by
        simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff]
        refine ⟨j', ?_⟩
        change (Sentence.wordLengths (L.pmap concatWords hLne)).sizeUpTo j'.1 = x.1 - B.size
        omega
      rcases ih_bd ⟨x.1 - B.size, hx_lt⟩ hmem' with ⟨m, hm⟩
      have hm_lt : m.1 < L.flatten.length + 1 := m.2
      have hm_idx : B.length + m.1 < (B :: L).flatten.length + 1 := by
        rw [List.flatten_cons, List.length_append]
        change B.length + m.1 < B.length + (L.flatten.length + 1)
        exact Nat.add_lt_add_left hm_lt B.length
      refine ⟨⟨B.length + m.1, hm_idx⟩, ?_⟩
      change (Sentence.wordLengths (B :: L).flatten).sizeUpTo (B.length + m.1) = x.1
      have htake_flat : (B :: L).flatten.take (B.length + m.1) = B ++ L.flatten.take m.1 := by
        rw [List.flatten_cons, List.take_add, List.take_left' (by rfl), List.drop_left' (by rfl)]
      rw [← size_take_wordLengths, htake_flat, size_append, size_take_wordLengths, hm]
      change B.size + (x.1 - B.size) = x.1
      have hle_x : B.size ≤ x.1 := by omega
      omega

/-- Block-splitting characterization of `Refines`: `I ⪯ J` iff `J` arises by concatenating the
blocks of a nonempty-sentence decomposition `L` whose flattening is `I`. -/
theorem refines_iff_exists_blocks (I J : Sentence A) :
    I.Refines J ↔ ∃ (L : List (Sentence A)) (hL : ∀ B ∈ L, B ≠ []),
      L.flatten = I ∧ J = L.pmap concatWords hL := by
  constructor
  · rintro ⟨hs, hm, hle⟩
    have hsplit : ∀ (u v : Sentence A) (hus : u.size = v.size),
        u.maxWord = v.maxWord →
        (∀ k ∈ v.wordLengths.boundaries,
          (⟨k.1, by omega⟩ : Fin (u.size + 1)) ∈ u.wordLengths.boundaries) →
        ∃ (L : List (Sentence A)) (hL : ∀ B ∈ L, B ≠ []),
          L.flatten = u ∧ v = L.pmap concatWords hL := by
      intro u v
      induction v generalizing u with
      | nil =>
        intro hus _ _
        exact ⟨[], by simp, (size_eq_zero_iff.mp hus).symm, rfl⟩
      | cons w v ih =>
        intro hus hum hsub
        obtain ⟨j, _, hu₂s, _, hu₂m, hu₁ne, hu₁c, hsub₂⟩ := refines_split_step hus hum hsub
        obtain ⟨L₂, hL₂ne, hL₂f, hL₂v⟩ := ih (u.drop j) hu₂s hu₂m hsub₂
        refine ⟨u.take j :: L₂, fun B hB ↦ ?_, by simp [hL₂f], ?_⟩
        · rcases List.mem_cons.mp hB with rfl | hB₂
          · exact hu₁ne
          · exact hL₂ne B hB₂
        · simp [List.pmap_cons, hu₁c, ← hL₂v]
    refine hsplit I J hs hm fun k hk ↦ ?_
    exact (mem_cast_boundaries_iff hs I.wordLengths).mp (hle hk)
  · rintro ⟨L, hLne, rfl, rfl⟩
    obtain ⟨hm, hbd⟩ := blocks_maxWord_and_boundaries L hLne
    have hs : Sentence.size L.flatten = Sentence.size (L.pmap concatWords hLne) := by
      rw [← length_maxWord, ← length_maxWord (L.pmap concatWords hLne), hm]
    refine ⟨hs, hm.symm, fun x hx ↦ ?_⟩
    obtain ⟨m, hm'⟩ := hbd x hx
    rw [mem_cast_boundaries_iff]
    simp only [Composition.boundaries, Finset.mem_map, Finset.mem_univ, true_and,
      RelEmbedding.coe_toEmbedding, Composition.boundary, Fin.ext_iff]
    exact ⟨⟨m.1, by simpa using m.2⟩, hm'⟩

/-- Finite set of all refinements `I ⪯ J` of a sentence `J`. -/
def refinesFinset (J : Sentence A) : Finset (Sentence A) :=
  (Finset.univ.filter (fun c : Composition J.size ↦ c ≤ J.wordLengths)).map
    ⟨fun c ↦ ofWordComposition J.maxWord (c.cast J.length_maxWord.symm),
      fun c₁ c₂ h ↦ by
        have h' : (c₁.cast J.length_maxWord.symm) = (c₂.cast J.length_maxWord.symm) :=
          ofWordComposition_injective J.maxWord h
        exact Composition.ext (by simpa using congrArg Composition.blocks h')⟩

@[simp, grind =]
theorem mem_refinesFinset_iff {I J : Sentence A} : I ∈ refinesFinset J ↔ I.Refines J := by
  simp only [refinesFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    let K := ofWordComposition J.maxWord (c.cast J.length_maxWord.symm)
    have hsz : K.size = J.size := by rw [size_ofWordComposition, J.length_maxWord]
    refine ⟨hsz, maxWord_ofWordComposition _ _, fun x hx ↦ ?_⟩
    have hx' : (⟨x.1, by simp⟩ : Fin (J.size + 1)) ∈ J.wordLengths.boundaries := by
      simpa using hx
    have h1 := hc hx'
    have hwl : K.wordLengths = c.cast hsz.symm := Composition.ext (by simp [K])
    change x ∈ (K.wordLengths.cast hsz).boundaries
    rw [mem_cast_boundaries_iff, hwl, mem_cast_boundaries_iff]
    exact h1
  · rintro ⟨hs, hm, hle⟩
    refine ⟨I.wordLengths.cast hs, hle, ?_⟩
    exact (ofWordComposition_eq hm.symm (by simp)).trans (ofWordComposition_wordLengths I)

/-- Finite set of all coarsenings `J` with `I ⪯ J` of a sentence `I`. -/
def coarsensFinset (I : Sentence A) : Finset (Sentence A) :=
  (Finset.univ.filter (fun c : Composition I.size ↦ I.wordLengths ≤ c)).map
    ⟨fun c ↦ ofWordComposition I.maxWord (c.cast I.length_maxWord.symm),
      fun c₁ c₂ h ↦ by
        have h' : (c₁.cast I.length_maxWord.symm) = (c₂.cast I.length_maxWord.symm) :=
          ofWordComposition_injective I.maxWord h
        exact Composition.ext (by simpa using congrArg Composition.blocks h')⟩

@[simp, grind =]
theorem mem_coarsensFinset_iff {I J : Sentence A} : J ∈ coarsensFinset I ↔ I.Refines J := by
  simp only [coarsensFinset, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨c, hc, rfl⟩
    let K := ofWordComposition I.maxWord (c.cast I.length_maxWord.symm)
    have hsz : I.size = K.size := by rw [size_ofWordComposition, I.length_maxWord]
    refine ⟨hsz, (maxWord_ofWordComposition _ _).symm, fun x hx ↦ ?_⟩
    have hwl : K.wordLengths = c.cast hsz := Composition.ext (by simp [K])
    change x ∈ K.wordLengths.boundaries at hx
    rw [hwl, mem_cast_boundaries_iff] at hx
    rw [mem_cast_boundaries_iff]
    exact hc hx
  · rintro ⟨hs, hm, hle⟩
    refine ⟨J.wordLengths.cast hs.symm, fun x hx ↦ ?_, ?_⟩
    · rw [mem_cast_boundaries_iff] at hx
      exact (mem_cast_boundaries_iff hs I.wordLengths).mp (hle hx)
    · exact (ofWordComposition_eq hm (by simp)).trans (ofWordComposition_wordLengths J)

theorem refines_reverse_iff (I J : Sentence A) : I.reverse.Refines J.reverse ↔
    ∃ h : I.size = J.size, I.reverse.maxWord = J.reverse.maxWord ∧
      I.wordLengths.reverse.cast h ≤ J.wordLengths.reverse := by
  have hrev (K : Sentence A) : K.reverse.wordLengths = K.wordLengths.reverse.cast (by simp) := by
    ext1
    change List.map NonemptyWord.size K.reverse = (List.map NonemptyWord.size K).reverse
    rw [reverse, List.map_reverse]
  have hrev_b (K : Sentence A) (x : Fin (K.reverse.size + 1)) :
      x ∈ K.reverse.wordLengths.boundaries ↔
        (⟨x.1, by have hK := size_reverse K; omega⟩ :
          Fin (K.size + 1)) ∈ K.wordLengths.reverse.boundaries := by
    rw [hrev K, mem_cast_boundaries_iff]
  simp only [refines_def]
  constructor
  · rintro ⟨hr, hm, hle⟩
    have h : I.size = J.size := by simpa using hr
    refine ⟨h, hm, fun x hx ↦ ?_⟩
    have hJ := size_reverse J
    have hx' : (⟨x.1, by omega⟩ : Fin (J.reverse.size + 1)) ∈
        J.reverse.wordLengths.boundaries :=
      (hrev_b J _).mpr hx
    have h1 := (mem_cast_boundaries_iff hr I.reverse.wordLengths).mp (hle hx')
    have h1' := (hrev_b I _).mp h1
    exact (mem_cast_boundaries_iff h I.wordLengths.reverse).mpr h1'
  · rintro ⟨h, hm, hle⟩
    have hr : I.reverse.size = J.reverse.size := by simp [h]
    refine ⟨hr, hm, fun x hx ↦ ?_⟩
    have hx' := (hrev_b J x).mp hx
    have h1 := (mem_cast_boundaries_iff h I.wordLengths.reverse).mp (hle hx')
    have h1' : (⟨x.1, by omega⟩ : Fin (I.reverse.size + 1)) ∈
        I.reverse.wordLengths.boundaries :=
      (hrev_b I ⟨x.1, by omega⟩).mpr h1
    exact (mem_cast_boundaries_iff hr I.reverse.wordLengths).mpr h1'

/-! ### Size-Fiber Finiteness for Sentences -/

/-- Equivalence between sentences of size `n` and `(Fin n → A) × Composition n`. -/
def subtypeSizeEquivFunProdComposition (n : ℕ) :
    {I : Sentence A // I.size = n} ≃ (Fin n → A) × Composition n where
  toFun I :=
    (fun i ↦ I.1.maxWord[i.1]'(by rw [I.1.length_maxWord, I.2]; exact i.2),
     I.1.wordLengths.cast I.2)
  invFun fc := ⟨ofWordComposition (List.ofFn fc.1) (fc.2.cast (by simp)), by simp⟩
  left_inv I := by
    ext1
    have h1 : List.ofFn (fun i : Fin n ↦ I.1.maxWord[i.1]'(by
        rw [I.1.length_maxWord, I.2]; exact i.2)) = I.1.maxWord := by
      apply List.ext_getElem (by simp [I.2])
      intro i _ _
      simp
    have h2 : ∀ (w₁ w₂ : List A) (hw : w₁ = w₂) (c₁ : Composition w₁.length)
        (c₂ : Composition w₂.length), c₁.blocks = c₂.blocks →
        ofWordComposition w₁ c₁ = ofWordComposition w₂ c₂ := by
      intro w₁ w₂ hw c₁ c₂ hc
      subst hw
      have : c₁ = c₂ := Composition.ext hc
      subst this
      rfl
    exact (h2 _ I.1.maxWord h1 _ (I.1.wordLengths.cast I.1.length_maxWord.symm) (by simp)).trans
      (ofWordComposition_wordLengths I.1)
  right_inv fc := by
    rcases fc with ⟨f, c⟩
    ext1
    · funext i
      simp
    · ext1
      simp

instance instFintypeSubtypeSize [Fintype A] (n : ℕ) : Fintype {I : Sentence A // I.size = n} :=
  Fintype.ofEquiv ((Fin n → A) × Composition n) (subtypeSizeEquivFunProdComposition n).symm

instance instFiniteSubtypeSize [Finite A] (n : ℕ) : Finite {I : Sentence A // I.size = n} :=
  Finite.of_equiv ((Fin n → A) × Composition n) (subtypeSizeEquivFunProdComposition n).symm

end Sentence

end Sentences

end Papers.arxiv_2412_11013
